/* =========================================================================
   planner.js — shared logic for every cohort's planner pages.
   Per-cohort pages only supply:  window.PLANNER_CONFIG = { csvUrl: "..." }
   and <body data-page="specs"> or <body data-page="courses">.
   ========================================================================= */
const PLANNER_CONFIG = window.PLANNER_CONFIG || {};
const CSV_URL = PLANNER_CONFIG.csvUrl || "electives.csv";

/* =========================================================================
   DATA
   Everything about the catalog (sets, courses, specializations, S1/S2 tags,
   required courses) is loaded at runtime from the CSV at CSV_URL, with
   columns: set, course, specialization, strategy_type, course_required.
   Nothing about the catalog is embedded in this file.
   ========================================================================= */
function deriveSpecs(setsData){
  const found = new Set();
  setsData.forEach(([, opts]) => opts.forEach(([, , specs]) => {
    Object.keys(specs).forEach(s => found.add(s));
  }));
  return Array.from(found).sort();
}

let SETS = [];              // [[setName, [[rid, courseName, {spec: strategyType}], ...]], ...]
let SPECS = [];             // specialization names, derived from SETS
let MANDATORY_COURSES = {}; // spec -> [courseName, ...], derived from course_required = Y
let DATA_READY = false;

const REQUIRED_COURSES = 4;
const ENUM_CAP = 3000; // safety cap on enumeration

// Program policy the CSV doesn't carry: HOW MANY courses of each
// strategy_type a specialization needs. The CSV says WHICH courses are S1/S2.
// Each specialization maps to a LIST of acceptable mixes (alternatives); meeting
// ANY one of them satisfies it. Strategy: 3 S1 + 1 S2, OR 4 S1.
const SPECIAL_TYPE_RULES = {
  "Strategy": [ { "S1": 3, "S2": 1 }, { "S1": 4 } ]
};
// every strategy_type that appears in any alternative of a spec's rule
function ruleTypes(spec){
  const alts = SPECIAL_TYPE_RULES[spec] || [];
  return [...new Set(alts.flatMap(a => Object.keys(a)))];
}
// highest count of a given type any single alternative allows
function ruleMaxFor(spec, typ){
  return Math.max(0, ...(SPECIAL_TYPE_RULES[spec] || []).map(a => a[typ] || 0));
}
// cartesian product of the alternatives of every target spec that has a rule
function ruleAlternativeChoices(targetSpecs){
  let combos = [{}];
  for(const spec of targetSpecs){
    const alts = SPECIAL_TYPE_RULES[spec];
    if(!alts) continue;
    const next = [];
    combos.forEach(c => alts.forEach(a => next.push({...c, [spec]: a})));
    combos = next;
  }
  return combos;
}

/* =========================================================================
   FEASIBILITY CHECK (max-flow — fast, used for reference tables & quick checks)
   ========================================================================= */
class FlowGraph {
  constructor(){ this.adj = new Map(); }
  node(id){ if(!this.adj.has(id)) this.adj.set(id, []); return this.adj.get(id); }
  addEdge(u,v,cap){
    const e = {to:v, cap, flow:0};
    const r = {to:u, cap:0, flow:0};
    e.rev = r; r.rev = e;
    this.node(u).push(e);
    this.node(v).push(r);
    return e;
  }
  bfsPath(s,t){
    const parent = new Map();
    const visited = new Set([s]);
    const q=[s]; let qi=0;
    while(qi<q.length){
      const u=q[qi++];
      if(u===t) break;
      for(const e of this.node(u)){
        if(e.cap-e.flow>0 && !visited.has(e.to)){
          visited.add(e.to);
          parent.set(e.to,{edge:e, from:u});
          q.push(e.to);
        }
      }
    }
    if(!visited.has(t)) return null;
    const path=[]; let cur=t;
    while(cur!==s){ const {edge,from}=parent.get(cur); path.push(edge); cur=from; }
    return path.reverse();
  }
  maxflow(s,t){
    let total=0, path;
    while((path=this.bfsPath(s,t))!==null){
      const bn=Math.min(...path.map(e=>e.cap-e.flow));
      for(const e of path){ e.flow+=bn; e.rev.flow-=bn; }
      total+=bn;
    }
    return total;
  }
}

// courseName -> [rid, rid, ...] across every set it appears in
function buildCourseOccurrences(setsData){
  const map = new Map();
  setsData.forEach(([, opts]) => opts.forEach(([rid, cname]) => {
    if(!map.has(cname)) map.set(cname, []);
    map.get(cname).push(rid);
  }));
  return map;
}

// wires one target spec's total demand into the graph — plain / type-ruled / mandatory-course-ruled
function wireSpecDemand(g, spec, typeRule){
  const mandRule = MANDATORY_COURSES[spec];
  if(mandRule){
    g.addEdge("MANDATORY_"+spec, "SPEC_"+spec, mandRule.length);
    g.addEdge("GENERAL_"+spec, "SPEC_"+spec, REQUIRED_COURSES - mandRule.length);
  } else if(typeRule){
    Object.entries(typeRule).forEach(([typ, n]) => g.addEdge("TYPE_"+spec+"_"+typ, "SPEC_"+spec, n));
  }
  g.addEdge("SPEC_"+spec, "SINK", REQUIRED_COURSES);
}

// routes a course's shared-identity node onward to the right edge for one target spec
function routeCourseToSpec(g, courseNode, courseName, spec, typ, typeRule){
  const mandRule = MANDATORY_COURSES[spec];
  if(mandRule){
    if(mandRule.includes(courseName)) g.addEdge(courseNode, "MANDATORY_"+spec, 1);
    else g.addEdge(courseNode, "GENERAL_"+spec, 1);
  } else if(typeRule){
    // only types the chosen alternative uses can count; others can't be credited here
    if(typ in typeRule) g.addEdge(courseNode, "TYPE_"+spec+"_"+typ, 1);
  } else {
    g.addEdge(courseNode, "SPEC_"+spec, 1);
  }
}

// feasible if ANY combination of per-spec alternatives can be satisfied
function isFeasible(targetSpecsArr, pins={}){
  return ruleAlternativeChoices(targetSpecsArr).some(choice => isFeasibleWith(targetSpecsArr, choice, pins));
}

function isFeasibleWith(targetSpecsArr, altChoice, pins={}){
  const targetSpecs = new Set(targetSpecsArr);
  const g = new FlowGraph();
  const SRC="SRC", SINK="SINK";

  for(const [setName, opts] of SETS){
    const setNode = "SET_"+setName;
    g.addEdge(SRC, setNode, 1);
    for(const [rid, cname] of opts){
      if(pins[setName] && pins[setName] !== rid) continue; // respect pinned course for this set
      const optNode = "OPT_"+rid;
      g.addEdge(setNode, optNode, 1);
      // every occurrence of a course name — even across different sets — funnels through
      // one shared node with capacity 1, so the same physical course can never be
      // credited twice even if it's schedulable from more than one elective set
      g.addEdge(optNode, "COURSE_"+cname, 1);
    }
  }

  const courseOcc = buildCourseOccurrences(SETS);
  for(const [cname] of courseOcc.entries()){
    let specsForCourse = null;
    for(const [, opts] of SETS){
      const found = opts.find(o=>o[1]===cname);
      if(found){ specsForCourse = found[2]; break; }
    }
    if(!specsForCourse) continue;
    for(const [spec, typ] of Object.entries(specsForCourse)){
      if(!targetSpecs.has(spec)) continue;
      routeCourseToSpec(g, "COURSE_"+cname, cname, spec, typ, altChoice[spec]);
    }
  }

  for(const spec of targetSpecs) wireSpecDemand(g, spec, altChoice[spec]);
  const flow = g.maxflow(SRC, SINK);
  return flow === REQUIRED_COURSES * targetSpecs.size;
}

/* =========================================================================
   FULL ENUMERATION — every distinct valid course combination
   ========================================================================= */
function enumerateAll(targetSpecsArr, pins={}, cap = ENUM_CAP){
  const targetSpecs = targetSpecsArr;
  const relevantSets = SETS.filter(([name, opts]) =>
    opts.some(([rid, cname, specs]) => Object.keys(specs).some(s => targetSpecs.includes(s)))
  );

  const results = [];
  const counts = {};
  const typeCounts = {}; // "spec|type" -> count, for specs with a SPECIAL_TYPE_RULES entry
  const mandatoryTaken = {}; // spec -> bool, for specs with a MANDATORY_COURSES entry
  targetSpecs.forEach(s => {
    counts[s] = 0;
    ruleTypes(s).forEach(t => typeCounts[s+"|"+t] = 0);
    if(MANDATORY_COURSES[s]) mandatoryTaken[s] = false;
  });

  // shared course identity: a course name can be used at most once total,
  // even if it's schedulable from more than one elective set
  const usedCourseNames = new Set();

  function candidatesFor(set){
    const [name, opts] = set;
    const cands = [{ type:'skip' }];
    for(const [rid, cname, specs] of opts){
      if(pins[name] && pins[name] !== rid) continue; // respect pinned course for this set
      for(const [spec, typ] of Object.entries(specs)){
        if(targetSpecs.includes(spec)) cands.push({type:'take', cname, spec, typ, setName:name});
      }
    }
    return cands;
  }

  function typeRuleSatisfied(spec){
    const alts = SPECIAL_TYPE_RULES[spec];
    if(!alts) return true;
    const types = ruleTypes(spec);
    // satisfied if the counts match at least one alternative exactly (unlisted type = 0)
    return alts.some(a => types.every(t => typeCounts[spec+"|"+t] === (a[t] || 0)));
  }
  function mandatoryRuleSatisfied(spec){
    if(!MANDATORY_COURSES[spec]) return true;
    return mandatoryTaken[spec] === true;
  }

  function backtrack(idx, chosen){
    if(results.length >= cap) return;
    if(idx === relevantSets.length){
      const ok = targetSpecs.every(s => counts[s] === REQUIRED_COURSES && typeRuleSatisfied(s) && mandatoryRuleSatisfied(s));
      if(ok) results.push(chosen.slice());
      return;
    }
    for(const c of candidatesFor(relevantSets[idx])){
      if(c.type === 'skip'){
        backtrack(idx+1, chosen);
      } else {
        if(usedCourseNames.has(c.cname)) continue; // already used from a different set in this combination
        if(counts[c.spec] >= REQUIRED_COURSES) continue;
        const typed = !!SPECIAL_TYPE_RULES[c.spec];
        // a course whose type no alternative uses can't count; one over every alternative's max can't either
        if(typed && (ruleMaxFor(c.spec, c.typ) === 0 || typeCounts[c.spec+"|"+c.typ] >= ruleMaxFor(c.spec, c.typ))) continue;
        const mand = MANDATORY_COURSES[c.spec];
        const isMandatoryCourse = mand && mand.includes(c.cname);
        if(mand && !isMandatoryCourse){
          const generalSoFar = counts[c.spec] - (mandatoryTaken[c.spec] ? mand.length : 0);
          if(generalSoFar >= REQUIRED_COURSES - mand.length) continue;
        }

        usedCourseNames.add(c.cname);
        counts[c.spec]++;
        if(typed) typeCounts[c.spec+"|"+c.typ]++;
        if(isMandatoryCourse) mandatoryTaken[c.spec] = true;

        chosen.push({ setName:c.setName, courseName:c.cname, credited:c.spec });
        backtrack(idx+1, chosen);
        chosen.pop();

        usedCourseNames.delete(c.cname);
        counts[c.spec]--;
        if(typed) typeCounts[c.spec+"|"+c.typ]--;
        if(isMandatoryCourse) mandatoryTaken[c.spec] = false;
      }
      if(results.length >= cap) return;
    }
  }

  backtrack(0, []);
  return results;
}

function combinations(arr,k){
  const result=[];
  function bt(start,combo){
    if(combo.length===k){ result.push(combo.slice()); return; }
    for(let i=start;i<arr.length;i++){ combo.push(arr[i]); bt(i+1,combo); combo.pop(); }
  }
  bt(0,[]);
  return result;
}
/* =========================================================================
   SHARED UI
   ========================================================================= */
const COLORS = ["#57068C","#404040","#ab82c5","#000000","#6d6d6d","#702b9d","#330662"];
function colorFor(spec, orderArr){ return COLORS[orderArr.indexOf(spec) % COLORS.length]; }

function renderPlanTable(plan, orderArr){
  let rows = "";
  for(const step of plan){
    if(step.credited){
      const c = colorFor(step.credited, orderArr);
      rows += `<tr>
        <td class="setname">${step.setName}</td>
        <td>${step.courseName}</td>
        <td><span class="credit-tag"><span class="dot" style="background:${c}"></span>${step.credited}</span></td>
      </tr>`;
    } else {
      rows += `<tr>
        <td class="setname">${step.setName}</td>
        <td>${step.courseName}</td>
        <td><span class="free-elective">not required — free choice</span></td>
      </tr>`;
    }
  }
  return `<table class="plan">
    <thead><tr><th>Elective Set</th><th>Course</th><th>Credited To</th></tr></thead>
    <tbody>${rows}</tbody>
  </table>`;
}

// computes which page numbers / ellipses to show around `current` out of `total`
function paginationWindow(current, total){
  const delta = 2;
  const keep = new Set();
  keep.add(1); keep.add(total);
  for(let i=current-delta; i<=current+delta; i++){
    if(i>=1 && i<=total) keep.add(i);
  }
  const sorted = Array.from(keep).sort((a,b)=>a-b);
  const out = [];
  let prev = null;
  for(const n of sorted){
    if(prev !== null && n - prev > 1) out.push("...");
    out.push(n);
    prev = n;
  }
  return out;
}

// shows ONE combo at a time in a fixed-shape display box, with page-number navigation below it
function renderPaginatedCombos(combos, orderArr, mountEl){
  let current = 1;
  const total = combos.length;

  function draw(){
    let html = `<div class="combo-display">
      <div class="combo-display-header">Combination ${current} of ${total}</div>
      ${renderPlanTable(combos[current-1], orderArr)}
    </div>`;

    if(total > 1){
      html += `<div class="pagination">`;
      html += `<button class="page-btn" data-nav="prev" ${current===1?'disabled':''}>&lsaquo;</button>`;
      for(const item of paginationWindow(current, total)){
        html += (item === "...")
          ? `<span class="page-ellipsis">&hellip;</span>`
          : `<button class="page-btn ${item===current?'active':''}" data-page="${item}">${item}</button>`;
      }
      html += `<button class="page-btn" data-nav="next" ${current===total?'disabled':''}>&rsaquo;</button>`;
      html += `</div>`;
    }

    mountEl.innerHTML = html;
    mountEl.querySelectorAll('[data-page]').forEach(btn=>{
      btn.addEventListener('click', ()=>{ current = parseInt(btn.dataset.page, 10); draw(); });
    });
    const prevBtn = mountEl.querySelector('[data-nav="prev"]');
    if(prevBtn) prevBtn.addEventListener('click', ()=>{ if(current>1){ current--; draw(); } });
    const nextBtn = mountEl.querySelector('[data-nav="next"]');
    if(nextBtn) nextBtn.addEventListener('click', ()=>{ if(current<total){ current++; draw(); } });
  }
  draw();
}

function renderCombosSection(combos, orderArr, containerId){
  const container = document.getElementById(containerId);
  const countLine = combos.length > 1
    ? `<strong>${combos.length}</strong> different valid combinations of courses satisfy this — step through them below.`
    : `This is the <strong>only</strong> way to satisfy this combination.`;
  container.innerHTML = `<p class="combo-count-line">${countLine}</p><div id="${containerId}_pager"></div>`;
  renderPaginatedCombos(combos, orderArr, document.getElementById(containerId+"_pager"));
}

// renders a list of expandable spec-combo items; each lazily computes and

// Program-policy + catalog summary text shown on the page (subtitle counts, footer)
function renderProgramText(){
  document.querySelectorAll(".n-specs").forEach(el=> el.textContent = SPECS.length);
  document.querySelectorAll(".n-sets").forEach(el=> el.textContent = SETS.length);
  const parts = [`Built from the program's course catalog. One course per elective set; each specialization needs ${REQUIRED_COURSES} courses; a course counts toward at most one specialization.`];
  Object.entries(SPECIAL_TYPE_RULES).forEach(([spec, alts])=>{
    if(!SPECS.includes(spec)) return;
    const mixes = alts.map(a => Object.entries(a).map(([t,n])=>`${n} ${t}-type`).join(" and "));
    parts.push(`${spec} requires ` + mixes.join(", or ") + " courses.");
  });
  const mand = Object.entries(MANDATORY_COURSES).sort(([a],[b])=>a.localeCompare(b));
  if(mand.length){
    parts.push("Required courses: " + mand.map(([spec, courses])=>`${courses.join(" and ")} (${spec})`).join("; ") + ".");
  }
  document.getElementById("footerRules").textContent = parts.join(" ");
}

/* =========================================================================
   DATA LOADING — parses the CSV (set, course, specialization, strategy_type,
   course_required) into SETS + MANDATORY_COURSES. The page shows nothing
   until this succeeds, and shows a clear error if it fails.
   ========================================================================= */
const REQUIRED_COLUMNS = ["set","course","specialization","strategy_type","course_required"];

function isYes(v){ return /^(y|yes|true|1)$/i.test((v || "").trim()); }

function buildDataFromRows(rows){
  const setOrder = [];
  const setMap = new Map(); // setName -> Map(courseName -> {spec:strategyType})
  const mandatory = {};     // spec -> [courseName, ...]
  rows.forEach(r=>{
    const setName = (r.set || "").trim();
    const course = (r.course || "").trim().replace(/\*+\s*$/,'').trim(); // strip optional trailing "*" marker
    if(!setName || !course) return; // skip malformed/blank rows
    const spec = (r.specialization || "").trim();
    const typ = ((r.strategy_type || "").trim() || "N").toUpperCase();
    if(!setMap.has(setName)){ setMap.set(setName, new Map()); setOrder.push(setName); }
    const courseMap = setMap.get(setName);
    if(!courseMap.has(course)) courseMap.set(course, {});
    if(spec){
      courseMap.get(course)[spec] = typ;
      if(isYes(r.course_required)){
        mandatory[spec] = mandatory[spec] || [];
        if(!mandatory[spec].includes(course)) mandatory[spec].push(course);
      }
    }
  });
  const sets = [];
  setOrder.forEach((setName, si)=>{
    const opts = [];
    let oi = 0;
    setMap.get(setName).forEach((specs, courseName)=>{ opts.push([`R${si}_${oi}`, courseName, specs]); oi++; });
    sets.push([setName, opts]);
  });
  return { sets, mandatory };
}

// catches CSV content the solver can't handle correctly, instead of silently giving wrong answers
function validateData(sets, mandatory){
  const problems = [];
  if(sets.length === 0) problems.push("no usable rows were found");
  sets.forEach(([, opts])=>opts.forEach(([, cname, specs])=>{
    Object.entries(specs).forEach(([spec, typ])=>{
      if(SPECIAL_TYPE_RULES[spec] && !ruleTypes(spec).includes(typ)){
        problems.push(`"${cname}" has strategy_type "${typ}" for ${spec}, but ${spec} only accepts ${ruleTypes(spec).join(" or ")}`);
      }
    });
  }));
  Object.entries(mandatory).forEach(([spec, courses])=>{
    if(courses.length > REQUIRED_COURSES){
      problems.push(`${spec} has ${courses.length} required courses, more than its ${REQUIRED_COURSES} slots`);
    }
    if(SPECIAL_TYPE_RULES[spec]){
      problems.push(`${spec} has a required course (${courses.join(", ")}), which can't be combined with its ${ruleTypes(spec).join("/")} rule`);
    }
  });
  return problems;
}

function setStatus(state, text){
  document.getElementById("statusDot").className = "status-dot " + state;
  document.getElementById("statusText").textContent = text;
}

function setButtonsEnabled(on){
  ["generateBtn","clearBtn"].forEach(id=>{ document.getElementById(id).disabled = !on; });
}

function showLoadError(msg){
  setStatus("error", msg);
  const box = document.createElement("div");
  box.className = "placeholder load-error";
  box.textContent = msg;
  document.getElementById("results").replaceChildren(box);
  if(!DATA_READY){
    document.getElementById(PAGE.catalogId).replaceChildren(box.cloneNode(true));
    setButtonsEnabled(false);
  }
}

function loadFromCsvText(text, sourceLabel){
  let parsed;
  try{
    parsed = Papa.parse(text, { header:true, skipEmptyLines:true, transformHeader:h=>h.trim().toLowerCase() });
  } catch(err){
    showLoadError(`Couldn't read the course catalog (${err.message}).`);
    return;
  }
  const fields = parsed.meta.fields || [];
  const missing = REQUIRED_COLUMNS.filter(c=>!fields.includes(c));
  if(missing.length){
    showLoadError(`The course catalog is missing required column(s): ${missing.join(", ")}. Expected columns: ${REQUIRED_COLUMNS.join(", ")}.`);
    return;
  }
  const { sets, mandatory } = buildDataFromRows(parsed.data);
  const problems = validateData(sets, mandatory);
  if(problems.length){
    showLoadError("The course catalog has problems: " + problems.join("; ") + ".");
    return;
  }
  applyNewData(sets, mandatory);
  const courseCount = sets.reduce((sum,[,opts])=>sum+opts.length, 0);
  setStatus("ok", `Loaded ${courseCount} courses across ${sets.length} elective sets — ${sourceLabel}.`);
}

function tryAutoFetch(){
  setStatus("loading", "Loading from published course catalog…");
  fetch(CSV_URL, { cache:"no-store" })
    .then(res=>{
      if(!res.ok) throw new Error("HTTP "+res.status);
      return res.text();
    })
    .then(text=> loadFromCsvText(text, "auto-loaded from published catalog"))
    .catch(err=> showLoadError(`Couldn't load the course catalog from ${CSV_URL} (${err.message}).`));
}

/* =========================================================================
   PAGE: courses  (course-preferences grid -> feasible pairs and triples)
   ========================================================================= */
function termOf(setName){
  if(setName.indexOf("Fall")===0) return "Fall";
  if(setName.indexOf("Spring")===0) return "Spring";
  if(setName.indexOf("Summer")===0) return "Summer";
  return "Other";
}

function tagsForOption(specs, cname){
  const entries = Object.entries(specs);
  if(entries.length===0) return "no specialization credit";
  return entries.map(([s,t]) => {
    let label = (t && t!=="N") ? `${s} (${t})` : s;
    if((MANDATORY_COURSES[s] || []).includes(cname)) label += " (required)";
    return label;
  }).join(", ");
}

function buildScheduleGrid(){
  const container = document.getElementById("scheduleGrid");
  container.innerHTML = ""; // clear previous render (grid can rebuild on reload/upload)

  const preferredOrder = ["Fall","Spring","Summer"];
  const termsPresent = Array.from(new Set(SETS.map(([name])=>termOf(name))));
  const orderedTerms = preferredOrder.filter(t=>termsPresent.includes(t))
    .concat(termsPresent.filter(t=>!preferredOrder.includes(t)));

  orderedTerms.forEach(term=>{
    const col = document.createElement("div");
    col.className = "term-col";
    col.innerHTML = `<h4>${term}</h4>`;
    SETS.filter(([name])=>termOf(name)===term).forEach(([name, opts])=>{
      const setCard = document.createElement("div");
      setCard.className = "set-card";
      const groupName = "set_"+name.replace(/\W+/g,'_');
      let optsHtml = "";
      opts.forEach(([rid, cname, specs])=>{
        optsHtml += `
          <label class="course-option">
            <input type="radio" name="${groupName}" value="${rid}" data-setname="${name}">
            <span>
              <span class="course-label">${cname}</span>
              <span class="course-tags">${tagsForOption(specs, cname)}</span>
            </span>
          </label>`;
      });
      setCard.innerHTML = `
        <div class="set-title-row">
          <span class="set-title">${name}</span>
          <button type="button" class="clear-pin">clear</button>
        </div>
        ${optsHtml}
      `;
      col.appendChild(setCard);
    });
    container.appendChild(col);
  });

  container.querySelectorAll('input[type=radio]').forEach(r=>{
    r.addEventListener('change', ()=>{
      r.closest('.set-card').classList.add('pinned');
    });
  });
  container.querySelectorAll('.clear-pin').forEach(btn=>{
    btn.addEventListener('click', ()=>{
      const card = btn.closest('.set-card');
      card.querySelectorAll('input[type=radio]').forEach(r=> r.checked=false);
      card.classList.remove('pinned');
    });
  });
}

function getPins(){
  const pins = {};
  document.querySelectorAll('#scheduleGrid input[type=radio]:checked').forEach(r=>{
    pins[r.dataset.setname] = r.value;
  });
  return pins;
}

function courseNameForPin(setName, rid){
  const set = SETS.find(([name])=>name===setName);
  if(!set) return rid;
  const opt = set[1].find(o=>o[0]===rid);
  return opt ? opt[1] : rid;
}

function pinnedSummaryHtml(pins){
  const entries = Object.entries(pins);
  if(entries.length===0) return "";
  const items = entries.map(([setName, rid]) => `${setName}: ${courseNameForPin(setName, rid)}`);
  return `<p class="pinned-summary"><strong>Locked-in courses:</strong> ${items.join(" &nbsp;&middot;&nbsp; ")}</p>`;
}

function renderComboList(specCombos, containerId, pins){
  const container = document.getElementById(containerId);
  if(specCombos.length===0){
    container.innerHTML = `<p class="result-sub">None achievable.</p>`;
    return;
  }
  container.innerHTML = "";
  specCombos.forEach((specCombo, i)=>{
    const wrapper = document.createElement("details");
    wrapper.className = "alt-option";
    const summary = document.createElement("summary");
    summary.textContent = specCombo.join(" + ");
    wrapper.appendChild(summary);
    const body = document.createElement("div");
    body.className = "alt-body";
    const mountId = containerId+"_combo_"+i;
    body.innerHTML = `<div id="${mountId}"></div>`;
    wrapper.appendChild(body);
    container.appendChild(wrapper);

    let loaded = false;
    wrapper.addEventListener("toggle", ()=>{
      if(wrapper.open && !loaded){
        loaded = true;
        const combos = enumerateAll(specCombo, pins);
        renderCombosSection(combos, specCombo, mountId);
      }
    });
  });
}

function renderCourseResults(){
  if(!DATA_READY) return;
  const pins = getPins();
  const resultsEl = document.getElementById("results");
  const pinHtml = pinnedSummaryHtml(pins);
  const hasPins = Object.keys(pins).length > 0;

  const pairs = combinations(SPECS,2).filter(c=>isFeasible(c,pins));
  const triples = combinations(SPECS,3).filter(c=>isFeasible(c,pins));

  if(pairs.length===0 && triples.length===0){
    resultsEl.innerHTML = `
      ${pinHtml}
      <div class="stamp infeasible">No combinations</div>
      <p class="result-sub">No pair or triple of specializations is achievable${hasPins?' with your current course pins':''}. Try clearing a pinned course.</p>
    `;
    return;
  }

  resultsEl.innerHTML = `
    ${pinHtml}
    <div class="stamp feasible">${pairs.length + triples.length} combinations</div>
    <p class="result-sub">${hasPins ? 'Given your locked-in courses, these' : 'These'} specialization combinations are achievable. Click any one to see every valid course-by-course way to complete it.</p>
    <h3 class="result-heading">Feasible Pairs <span class="count-inline">${pairs.length} of ${combinations(SPECS,2).length}</span></h3>
    <div id="pairsResultList" style="margin-bottom:26px;"></div>
    <h3 class="result-heading">Feasible Triples <span class="count-inline">${triples.length} of ${combinations(SPECS,3).length}</span></h3>
    <div id="triplesResultList"></div>
  `;

  renderComboList(pairs, "pairsResultList", pins);
  renderComboList(triples, "triplesResultList", pins);
}

/* =========================================================================
   PAGE: specs  (pick specializations -> every valid course plan)
   ========================================================================= */
function poolSize(spec){
  let n=0;
  for(const [,opts] of SETS) for(const [,,specs] of opts) if(spec in specs) n++;
  return n;
}

function buildSpecList(){
  const container = document.getElementById("specList");
  container.innerHTML = ""; // clear previous render (rebuilds on reload/upload)
  SPECS.forEach(spec=>{
    const row = document.createElement("div");
    row.className = "spec-row";
    const safeId = "cb_"+spec.replace(/\W+/g,'_');
    row.innerHTML = `
      <label for="${safeId}">
        <input type="checkbox" value="${spec}" id="${safeId}">
        <span>${spec}</span>
      </label>
      <span class="pool-badge">${poolSize(spec)} courses</span>
    `;
    container.appendChild(row);
  });
}

function getSelected(){
  return SPECS.filter(s=>{
    const el = document.getElementById("cb_"+s.replace(/\W+/g,'_'));
    return el && el.checked;
  });
}

function findBestAchievableSubset(selected){
  for(let size=selected.length; size>=1; size--){
    const combosOfSpecs = combinations(selected, size);
    const feasibleOnes = [];
    for(const specCombo of combosOfSpecs){
      if(isFeasible(specCombo)) feasibleOnes.push(specCombo);
      if(feasibleOnes.length >= 4) break;
    }
    if(feasibleOnes.length > 0) return { size, options: feasibleOnes };
  }
  return { size:0, options:[] };
}

function renderSpecResults(){
  if(!DATA_READY) return;
  const selected = getSelected();
  const resultsEl = document.getElementById("results");
  if(selected.length===0){
    resultsEl.innerHTML = `<div class="placeholder">Select one or more specializations on the left, then click "Find My Plans."</div>`;
    return;
  }

  const feasible = isFeasible(selected);

  if(feasible){
    const allCombos = enumerateAll(selected);
    resultsEl.innerHTML = `
      <div class="stamp feasible">Feasible</div>
      <h3 class="result-heading">${selected.join(" + ")}</h3>
      <p class="result-sub">All ${selected.length} specialization${selected.length>1?'s':''} can be completed together.</p>
      <div id="mainCombos"></div>
    `;
    renderCombosSection(allCombos, selected, "mainCombos");
    return;
  }

  // infeasible — find largest achievable subset(s) of the selection
  const best = findBestAchievableSubset(selected);
  let html = `
    <div class="stamp infeasible">Not feasible</div>
    <h3 class="result-heading">${selected.join(" + ")}</h3>
    <p class="result-sub">These ${selected.length} specializations can't all be completed together — they compete for the same elective sets.</p>
  `;

  if(best.size>0){
    html += `<div class="alt-block">
      <p class="result-sub" style="margin-bottom:12px;"><strong>Largest achievable combination from your selection: ${best.size} of ${selected.length}.</strong> ${best.options.length>1?'Here are your options:':''}</p>`;
    resultsEl.innerHTML = html + `<div id="altContainer"></div></div>`;

    const altContainer = document.getElementById("altContainer");
    best.options.forEach((specCombo, i)=>{
      const wrapper = document.createElement("details");
      wrapper.className = "alt-option";
      wrapper.open = (i===0);
      const summary = document.createElement("summary");
      summary.textContent = specCombo.join(" + ");
      wrapper.appendChild(summary);
      const body = document.createElement("div");
      body.className = "alt-body";
      const comboMount = document.createElement("div");
      comboMount.id = "alt_combos_"+i;
      body.appendChild(comboMount);
      wrapper.appendChild(body);
      altContainer.appendChild(wrapper);
      const combos = enumerateAll(specCombo);
      renderCombosSection(combos, specCombo, comboMount.id);
    });
  } else {
    html += `<p class="result-sub">No combination from your selection is achievable — try selecting specializations individually.</p>`;
    resultsEl.innerHTML = html;
  }
}

/* ---------- reference tables ---------- */
function buildReference(){
  const any4 = combinations(SPECS,4).some(c=>isFeasible(c));
  document.getElementById("refNote").textContent = "Computed the same way as above — every pair and every 3-way combination, checked exhaustively. " +
    (any4 ? "Some 4-way combinations are also achievable." : "No 4-way combination is achievable under this program's structure.");
  const pairs = combinations(SPECS,2);
  const infeasiblePairs = pairs.filter(c=>!isFeasible(c));
  document.getElementById("pairCount").textContent = `${infeasiblePairs.length} of ${pairs.length} pairs blocked`;
  document.getElementById("pairList").innerHTML = infeasiblePairs.map(c=>
    `<li><span class="combo">${c[0]} + ${c[1]}</span><span class="x">BLOCKED</span></li>`
  ).join("");

  const triples = combinations(SPECS,3);
  const feasibleTriples = triples.filter(c=>isFeasible(c));
  document.getElementById("tripleCount").textContent = `${feasibleTriples.length} of ${triples.length} triples achievable` + (!any4 && feasibleTriples.length ? " — this is the practical ceiling" : "");
  document.getElementById("tripleList").innerHTML = feasibleTriples.map(c=>
    `<li><span class="combo">${c.join(" + ")}</span></li>`
  ).join("");
}

/* =========================================================================
   PAGE WIRING
   ========================================================================= */
const PAGES = {
  courses: {
    catalogId: "scheduleGrid",
    placeholder: 'Optionally pin courses above, then click "Find Feasible Specializations" to see every achievable pair and triple.',
    onData(){ buildScheduleGrid(); },
    generate: renderCourseResults,
    clear(){
      document.querySelectorAll('#scheduleGrid input[type=radio]').forEach(r=> r.checked=false);
      document.querySelectorAll('#scheduleGrid .set-card.pinned').forEach(c=> c.classList.remove('pinned'));
    }
  },
  specs: {
    catalogId: "specList",
    placeholder: 'Select one or more specializations on the left, then click "Find My Plans."',
    onData(){ buildSpecList(); buildReference(); },
    generate: renderSpecResults,
    clear(){
      SPECS.forEach(s=>{
        const el = document.getElementById("cb_"+s.replace(/\W+/g,'_'));
        if(el) el.checked=false;
      });
    }
  }
};
const PAGE = PAGES[document.body.dataset.page];
if(!PAGE) throw new Error('planner.js: <body> needs data-page="specs" or data-page="courses"');

function applyNewData(sets, mandatory){
  SETS = sets;
  SPECS = deriveSpecs(sets);
  MANDATORY_COURSES = mandatory;
  DATA_READY = true;
  renderProgramText();
  PAGE.onData();
  document.getElementById("results").innerHTML = `<div class="placeholder">${PAGE.placeholder}</div>`;
  setButtonsEnabled(true);
}

document.getElementById("generateBtn").addEventListener("click", PAGE.generate);
document.getElementById("clearBtn").addEventListener("click", ()=>{
  if(!DATA_READY) return;
  PAGE.clear();
  document.getElementById("results").innerHTML = `<div class="placeholder">${PAGE.placeholder}</div>`;
});

tryAutoFetch(); // nothing renders until the catalog loads
