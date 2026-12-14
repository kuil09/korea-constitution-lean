(function () {
  "use strict";
  const $ = id => document.getElementById(id);
  const values = value => Array.isArray(value) ? value : Object.values(value || {});
  const state = { catalog: null, procedures: null, engine: null, selected: "main-1", topic: "", view: "explore", procedure: "assembly-general", result: null };
  const nf = new Intl.NumberFormat("ko-KR");
  const classNames = { A: "규칙 모델", B: "권한과 구조", C: "개방적 규범" };
  const statuses = { present: "대상 확인", missing_in_snapshot: "이 판본에 대상 없음", unresolved: "해석 미확정", out_of_scope: "수록 범위 밖" };
  let toastTimer;

  function el(tag, cls, text) {
    const node = document.createElement(tag);
    if (cls) node.className = cls;
    if (text !== undefined && text !== null) node.textContent = String(text);
    return node;
  }
  function link(href, text, cls) {
    const node = el("a", cls, text);
    if (typeof href !== "string" || !href.trim()) return node;
    try {
      const url = new URL(href, location.href);
      if (["https:", "http:"].includes(url.protocol)) node.href = url.href;
    } catch (_) { /* An unknown link is displayed as text. */ }
    return node;
  }
  function button(text, cls, action) {
    const node = el("button", cls, text);
    node.type = "button";
    node.addEventListener("click", action);
    return node;
  }
  function para(text, cls) { return el("p", cls || "", text); }
  function list(items, cls) {
    const ul = el("ul", cls);
    items.forEach(item => ul.append(el("li", "", typeof item === "string" ? item : item.message || item.text || item.description || JSON.stringify(item))));
    return ul;
  }
  function toast(message) {
    $("toast").textContent = message;
    $("toast").hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => { $("toast").hidden = true; }, 4500);
  }
  async function copy(text, filename = "constitution-evidence.json", message = "판본과 검증 범위를 포함한 근거를 복사했습니다.") {
    try {
      if (!navigator.clipboard) throw new Error("clipboard unavailable");
      await navigator.clipboard.writeText(text);
      toast(message);
    } catch (_) {
      download(text, filename);
      toast("클립보드를 사용할 수 없어 파일로 내려받았습니다.");
    }
  }
  function download(text, filename) {
    const url = URL.createObjectURL(new Blob([text], { type: "application/json;charset=utf-8" }));
    const a = document.createElement("a");
    a.href = url; a.download = filename;
    document.body.append(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 2000);
  }
  function hash(write) {
    if (write) {
      const params = new URLSearchParams({ view: state.view, article: state.selected });
      if (state.view === "calculator") params.set("procedure", state.procedure);
      history.replaceState(null, "", "#" + params.toString());
      return;
    }
    const params = new URLSearchParams(location.hash.slice(1));
    if (["explore", "calculator", "agents"].includes(params.get("view"))) state.view = params.get("view");
    if (state.catalog.articles.some(a => a.id === params.get("article")) || params.get("article") === "preamble") state.selected = params.get("article");
    if (state.engine.list().some(p => p.id === params.get("procedure"))) state.procedure = params.get("procedure");
  }
  function changeView(view, write = true) {
    state.view = view;
    ["explore", "calculator", "agents"].forEach(name => { $(name + "-view").hidden = name !== view; });
    document.querySelectorAll("[data-view]").forEach(node => {
      const active = node.dataset.view === view;
      node.classList.toggle("active", active);
      if (active) node.setAttribute("aria-current", "page");
      else node.removeAttribute("aria-current");
    });
    if (write) hash(true);
  }
  function article(id) { return state.catalog.articles.find(a => a.id === id); }
  function topicIds(topic) { return topic.articleIds || topic.articles || []; }
  function selectedArticle() { return article(state.selected); }
  function sourceRefLabel(ref) {
    if (!ref) return "";
    return (ref.part === "addenda" ? "부칙 " : "") + "제" + ref.article + "조" +
      (ref.paragraph ? " 제" + ref.paragraph + "항" : "") + (ref.item ? " 제" + ref.item + "호" : "");
  }
  function quoteShort(text, max = 45) { return text.length > max ? text.slice(0, max) + "…" : text; }
  function canonicalText(a) {
    return a.paragraphs.map(p => (p.num ? String.fromCodePoint(0x2460 + p.num - 1) : "") + p.text +
      (p.items.length ? "\n" + p.items.map(i => i.num + ". " + i.text).join("\n") : "")).join("\n");
  }
  function setupTopics() {
    const topics = values(state.catalog.topics);
    const target = $("topics");
    target.replaceChildren();
    topics.forEach(t => {
      const b = button(t.label || t.title || t.name, "chip" + (state.topic === t.id ? " active" : ""), () => {
        state.topic = state.topic === t.id ? "" : t.id;
        $("search").value = ""; $("chapter-filter").value = "";
        setupTopics(); renderList();
        if (state.topic && topicIds(t).length) selectArticle(topicIds(t)[0]);
      });
      b.setAttribute("aria-pressed", String(state.topic === t.id));
      target.append(b);
    });
    $("clear-filter").hidden = !state.topic && !$("search").value && !$("chapter-filter").value;
  }
  function setupChapters() {
    const groups = new Map();
    state.catalog.articles.forEach(a => {
      const key = a.part === "addenda" ? "addenda" : String(a.chapter);
      if (!groups.has(key)) groups.set(key, { name: a.chapterTitle || (key === "addenda" ? "부칙" : "제" + key + "장"), articles: [] });
      groups.get(key).articles.push(a);
    });
    for (const [key, group] of groups) {
      const option = el("option", "", group.name); option.value = key; $("chapter-filter").append(option);
      const panel = el("div", "chapter-tile");
      const heading = el("div", "chapter-tile-heading");
      heading.append(el("strong", "", group.name), el("span", "", group.articles.length + "개 조문"));
      const numbers = el("div", "article-numbers");
      group.articles.forEach(a => {
        const b = button(a.num, "article-number type-" + a.classification.code, () => {
          state.topic = ""; $("search").value = ""; $("chapter-filter").value = key; setupTopics(); selectArticle(a.id);
          $("article-detail").scrollIntoView({ behavior: "smooth", block: "start" });
        });
        b.title = a.label + " · " + classNames[a.classification.code];
        b.setAttribute("aria-label", b.title);
        numbers.append(b);
      });
      panel.append(heading, numbers); $("chapter-tiles").append(panel);
    }
  }
  function filteredArticles() {
    const query = $("search").value.trim().normalize("NFC");
    const chapter = $("chapter-filter").value;
    const topic = values(state.catalog.topics).find(t => t.id === state.topic);
    const numeric = query.match(/^(부칙\s*)?(?:제\s*)?(\d+)\s*(?:조)?$/);
    return state.catalog.articles.filter(a => {
      if (chapter && (a.part === "addenda" ? "addenda" : String(a.chapter)) !== chapter) return false;
      if (topic && !topicIds(topic).includes(a.id)) return false;
      if (!query) return true;
      if (numeric) return a.num === Number(numeric[2]) && (numeric[1] ? a.part === "addenda" : true);
      return (a.label + " " + a.text + " " + a.chapterTitle).includes(query);
    });
  }
  function renderList() {
    const matches = filteredArticles();
    $("result-count").textContent = nf.format(matches.length) + "개 조문";
    const container = $("article-list"); container.replaceChildren();
    if (!$("search").value && !$("chapter-filter").value && !state.topic) {
      const p = button("", "article-list-item" + (state.selected === "preamble" ? " selected" : ""), () => selectArticle("preamble"));
      p.append(el("strong", "", "전문"), el("span", "", "헌법의 목적과 역사적 배경")); container.append(p);
    }
    matches.forEach(a => {
      const b = button("", "article-list-item" + (a.id === state.selected ? " selected" : ""), () => selectArticle(a.id));
      if (a.id === state.selected) b.setAttribute("aria-current", "true");
      const top = el("span", "article-list-top");
      top.append(el("strong", "", a.label), el("span", "type-letter type-" + a.classification.code, a.classification.code));
      b.append(top, el("span", "article-preview", quoteShort(a.paragraphs[0].text, 43))); container.append(b);
    });
    if (!matches.length) container.append(para("일치하는 조문이 없습니다. 다른 단어나 조문 번호로 검색하십시오.", "empty-state"));
    setupTopics();
  }
  function evidenceBundle(a) {
    const c = state.catalog;
    return { schemaVersion: c.schemaVersion, source: c.source, build: c.build, article: a,
      references: c.references.filter(r => r.fromArticle === a.id || r.toArticle === a.id),
      delegations: c.delegations.filter(d => (d.fromArticle || d.articleId) === a.id),
      reviews: values(c.reviews).filter(r => (a.reviewIds || []).includes(r.id)),
      topics: values(c.topics).filter(t => (a.topicIds || []).includes(t.id)), limitations: c.limitations };
  }
  function selectArticle(id, write = true) {
    state.selected = id; renderList(); renderArticle(); renderRelations(); renderReviews();
    if (write) hash(true);
  }
  function renderArticle() {
    const target = $("article-detail"); target.replaceChildren();
    const a = selectedArticle();
    if (!a) {
      const p = state.catalog.preamble;
      target.append(para("대한민국헌법", "eyebrow"), el("h2", "article-title", "전문"),
        para(typeof p === "string" ? p : p.text, "preamble-text"), link(state.catalog.source.officialUrl, "공식 원문 ↗", "source-link"));
      return;
    }
    const head = el("div", "article-heading");
    const names = el("div");
    names.append(para(a.chapterTitle, "eyebrow"), el("h2", "article-title", a.label));
    head.append(names, el("span", "classification type-" + a.classification.code, a.classification.code + " · " + classNames[a.classification.code]));
    const action = el("div", "article-actions");
    action.append(link(a.sourceUrl || state.catalog.source.officialUrl, "공식 원문 ↗"), button("근거 복사", "text-button", () => copy(JSON.stringify(evidenceBundle(a), null, 2))),
      link("api/v1/articles/" + a.id + ".json", "JSON ↗"), button("링크 복사", "text-button", () => copy(location.href, "constitution-link.txt", "조문 링크를 복사했습니다.")));
    target.append(head, action);
    const text = el("div", "constitution-text");
    a.paragraphs.forEach(p => {
      const block = el("div", "paragraph"); block.id = "paragraph-" + p.num;
      const number = el("span", "paragraph-number", p.num ? String.fromCodePoint(0x2460 + p.num - 1) : "—");
      const content = el("div");
      content.append(para(p.text));
      if (p.items.length) {
        const items = el("ol", "constitution-items");
        p.items.forEach(item => { const li = el("li", "", item.text); li.value = item.num; items.append(li); }); content.append(items);
      }
      block.append(number, content); text.append(block);
    });
    target.append(text);
    const scope = el("div", "scope-box");
    scope.append(el("strong", "", "이 조문을 읽을 때"), para(a.classification.description || "원문과 모델의 분류를 함께 확인하십시오."));
    const related = state.engine.list().filter(p => p.sourceRefs.some(r => (r.article === a.num || r.articleId === a.id) && a.part === "main"));
    if (related.length) {
      const actions = el("div", "procedure-shortcuts");
      related.forEach(p => actions.append(button((p.title || p.label) + " 계산 →", "procedure-shortcut", () => { state.procedure = p.id; renderProcedure(); changeView("calculator"); })));
      scope.append(actions);
    }
    target.append(scope);
    const formal = el("details", "formal-details");
    formal.append(el("summary", "", "모델과 증명의 근거 확인"));
    const f = a.formalization;
    formal.append(para("Lean 빌드의 통과는 형식화한 명제의 증명입니다. 이 조문의 모든 법적 의미를 확정하지 않습니다.", "fine-print"));
    if (f && f.url) formal.append(link(f.url, "이 조문의 Lean 모델 ↗"));
    const theorems = f ? f.theorems || [] : [];
    if (theorems.length) {
      const ul = el("ul", "theorem-list");
      theorems.forEach(t => { const li = el("li"); li.append(link(t.url, t.name)); ul.append(li); }); formal.append(ul);
    } else formal.append(para("이 화면에서 자동 연결한 개별 정리는 없습니다. 장 전체의 모델과 검토 기록을 확인하십시오.", "fine-print"));
    target.append(formal);
  }
  function svgElement(tag, attributes, text) {
    const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
    Object.entries(attributes || {}).forEach(([k, v]) => node.setAttribute(k, String(v)));
    if (text) node.textContent = text;
    return node;
  }
  function renderFocusMap(a) {
    const target = $("focus-map"); target.replaceChildren();
    const topics = values(state.catalog.topics).filter(t => topicIds(t).includes(a.id));
    const related = [...new Set(topics.flatMap(topicIds))].filter(id => id !== a.id).slice(0, 4).map(article).filter(Boolean);
    if (!related.length) return;
    const svg = svgElement("svg", { viewBox: "0 0 300 184", role: "img", "aria-label": a.label + "의 주제별 관련 조문. 편집자가 구성한 탐색 연결입니다." });
    const positions = [[72, 30], [228, 30], [72, 151], [228, 151]];
    related.forEach((node, i) => {
      const [x, y] = positions[i];
      svg.append(svgElement("path", { d: "M150 91 Q150 " + y + " " + x + " " + y, fill: "none", stroke: "#b5b0cd", "stroke-width": 1.4, "stroke-dasharray": "4 4" }));
      const group = svgElement("a", { href: "#view=explore&article=" + node.id, "aria-label": node.label + "으로 이동" });
      group.append(svgElement("rect", { x: x - 43, y: y - 16, width: 86, height: 32, rx: 5, fill: "#fff", stroke: "#d3d0df" }),
        svgElement("text", { x, y: y + 4, "text-anchor": "middle", fill: "#4f4967", "font-size": 12 }, node.label));
      group.addEventListener("click", event => { event.preventDefault(); selectArticle(node.id); });
      svg.append(group);
    });
    svg.append(svgElement("rect", { x: 103, y: 72, width: 94, height: 38, rx: 5, fill: "#203c38" }),
      svgElement("text", { x: 150, y: 96, "text-anchor": "middle", fill: "white", "font-size": 14, "font-weight": 600 }, a.label));
    target.append(svg, para("점선: 주제 연결 · 편집자가 구성한 탐색 경로", "graph-caption"));
  }
  function renderRelations() {
    const target = $("relations"); target.replaceChildren();
    const a = selectedArticle();
    if (!a) { $("focus-map").replaceChildren(); target.append(para("전문은 헌법의 제정 목적과 역사적 배경을 담습니다.", "fine-print")); return; }
    renderFocusMap(a);
    const references = state.catalog.references.filter(r => r.fromArticle === a.id);
    const delegations = state.catalog.delegations.filter(d => (d.fromArticle || d.articleId) === a.id || (a.delegationIds || []).includes(d.id));
    target.append(el("h3", "minor-heading", "원문에 적힌 참조"));
    if (!references.length) target.append(para("이 조문에서 추출한 번호·상대 참조가 없습니다. 주제 연결과 원문 참조는 서로 다른 관계입니다.", "fine-print"));
    references.forEach(r => {
      const block = el("div", "relation-record");
      block.append(el("span", "relation-status " + (r.status === "present" ? "present" : "pending"), statuses[r.status] || r.status),
        para("“" + r.quote + "”"), para(sourceRefLabel(r.from) + (r.to ? " → " + sourceRefLabel(r.to) : ""), "fine-print"),
        para(r.reason, "fine-print"));
      if (r.to && r.toArticle === a.id && r.to.paragraph) block.append(button("대상 항 보기", "text-button", () => { const p = $("paragraph-" + r.to.paragraph); if (p) { p.scrollIntoView({ behavior: "smooth", block: "center" }); p.classList.add("highlight"); setTimeout(() => p.classList.remove("highlight"), 2500); } }));
      target.append(block);
    });
    if (references.length) target.append(para("참조 검사는 이 판본을 대상으로 하는 프로그램 검사입니다. 법적 오류 판정이나 별도의 Lean 증명이 아닙니다.", "fine-print"));
    const delegated = el("details", "delegation-details");
    delegated.append(el("summary", "", "다른 법령·규범에 맡긴 사항 " + delegations.length + "곳"));
    if (delegations.length) {
      delegated.append(para("위임 상대 법령은 아직 연결하지 않았습니다. 아래 기록은 수록 범위의 공백을 표시합니다.", "fine-print"));
      delegations.forEach(d => delegated.append(para("“" + d.quote + "”", "delegation-quote")));
    } else delegated.append(para("이 조문에서 분류한 위임 문구가 없습니다.", "fine-print"));
    target.append(delegated);
  }
  function renderReviews() {
    const a = selectedArticle(), target = $("review-list"); target.replaceChildren();
    const reviews = a ? values(state.catalog.reviews).filter(r => (a.reviewIds || []).includes(r.id)) : [];
    $("review-count").textContent = reviews.length;
    if (!reviews.length) { target.append(para("연결된 검토 기록이 없습니다. 해석이 확정되었다는 뜻은 아닙니다.", "fine-print")); return; }
    reviews.forEach(r => {
      const d = el("details", "review-card");
      d.append(el("summary", "", r.title));
      const sections = r.sections || {};
      const question = r.question || sections["검토자 질문"] || sections["질문"];
      const assumption = r.assumptions || r.assumption || r.currentChoice || sections["현재 선택/가정"];
      const alternative = r.alternatives || r.alternative || sections["대안 해석"];
      if (question) d.append(para(question));
      if (assumption) d.append(el("strong", "small-label", "현재 모델의 선택"), para(assumption, "fine-print"));
      if (alternative) d.append(el("strong", "small-label", "다른 읽기"), para(alternative, "fine-print"));
      const url = r.url || r.issueUrl || r.discussionUrl || r.sourceUrl;
      if (url) d.append(link(url, "원래 검토 기록 ↗"));
      d.append(para("기록의 분류와 내용은 저장소 스냅샷입니다.", "fine-print")); target.append(d);
    });
  }
  function renderProcedure() {
    state.result = null; $("procedure-result").replaceChildren();
    const definitions = state.engine.list();
    const p = definitions.find(x => x.id === state.procedure) || definitions[0]; state.procedure = p.id;
    $("procedure-list").replaceChildren();
    definitions.forEach(item => {
      const b = button("", "procedure-option" + (item.id === p.id ? " selected" : ""), () => { state.procedure = item.id; renderProcedure(); hash(true); });
      b.append(el("strong", "", item.title || item.label), el("small", "", item.sourceRefs.map(r => r.label || sourceRefLabel(r)).join(" · ")));
      b.setAttribute("aria-pressed", String(item.id === p.id)); $("procedure-list").append(b);
    });
    const description = $("procedure-description"); description.replaceChildren();
    description.append(para(p.sourceRefs.map(r => r.label || sourceRefLabel(r)).join(" · "), "eyebrow"), el("h2", "", p.title || p.label), para(p.description || p.scope, "procedure-description"));
    const fields = $("procedure-fields"); fields.replaceChildren();
    p.fields.forEach(f => {
      const label = el("label", "input-field"); label.append(el("span", "", f.label));
      const input = document.createElement("input"); input.type = "number"; input.name = f.name; input.id = "input-" + f.name; input.inputMode = "numeric"; input.step = "1";
      if (f.min != null) input.min = String(f.min); if (f.max != null) input.max = String(f.max);
      input.placeholder = f.example == null ? "숫자 입력" : "예: " + f.example;
      label.append(input); if (f.help || f.description) label.append(el("small", "", f.help || f.description));
      fields.append(label);
    });
    const scope = el("details", "procedure-scope");
    scope.open = true; scope.append(el("summary", "", "계산의 전제와 다루지 않는 것"));
    scope.append(el("h3", "minor-heading", "전제"), list(p.assumptions, "scope-list"), el("h3", "minor-heading", "제외 범위"), list(p.exclusions, "scope-list"));
    description.append(scope);
  }
  function runProcedure(event) {
    if (event) event.preventDefault();
    const p = state.engine.list().find(x => x.id === state.procedure), inputs = {};
    p.fields.forEach(f => { const raw = $("input-" + f.name).value.trim(); if (raw !== "") inputs[f.name] = Number(raw); });
    const result = state.engine.evaluate(p.id, inputs);
    state.result = { ...result, provenance: { source: state.catalog.source, build: state.catalog.build, procedureId: p.id } };
    const target = $("procedure-result"); target.replaceChildren();
    const valid = ["threshold_met", "threshold_not_met"].includes(result.status);
    const block = el("div", "calculation-result " + (valid ? result.status === "threshold_met" ? "met" : "unmet" : "invalid"));
    block.append(para("수적 조건에 대한 결과", "eyebrow"), el("h3", "", result.message || result.status));
    if (result.issues && result.issues.length) block.append(list(result.issues, "scope-list"));
    if (result.checks && result.checks.length) {
      const table = el("table", "result-table"), head = el("thead"), hr = el("tr");
      ["조건", "입력", "최소 필요", "충족"].forEach(label => hr.append(el("th", "", label))); head.append(hr); table.append(head);
      const body = el("tbody");
      result.checks.forEach(c => { const row = el("tr"); [c.label, nf.format(c.actual), nf.format(c.minimum), c.met ? "충족" : "미충족"].forEach(v => row.append(el("td", "", v))); body.append(row); });
      table.append(body); block.append(table);
    }
    block.append(para("이 결과는 입력값에 대한 정수 계산입니다. 연결된 Lean 모델과 계산식의 일치를 검증하더라도, 브라우저에서 실행한 결과 자체가 Lean 증명은 아닙니다.", "fine-print"));
    const actions = el("div", "result-actions");
    actions.append(button("결과와 근거 복사", "button outline", () => copy(JSON.stringify(state.result, null, 2))),
      button("JSON 내려받기", "text-button", () => download(JSON.stringify(state.result, null, 2), "constitution-" + p.id + ".json")));
    block.append(actions);
    const proof = el("details", "formal-details"); proof.append(el("summary", "", "이 계산과 연결된 Lean 선언"));
    if (p.leanBridge && state.catalog.build.commit && state.catalog.build.sourceFingerprintMatches === true) proof.append(link("https://github.com/" + state.catalog.build.repository + "/blob/" + state.catalog.build.commit + "/" + p.leanBridge.path, "공유 계산식과 모델의 동치 정리 ↗"));
    (p.leanLinks || []).forEach(l => {
      const commit = state.catalog.build.sourceFingerprintMatches === true ? state.catalog.build.commit : null;
      const url = commit && l.path ? "https://github.com/kuil09/korea-constitution-lean/blob/" + commit + "/" + l.path + (l.line ? "#L" + l.line : "") : l.url;
      proof.append(link(url, l.declaration || l.name || l.label || l.path));
    });
    block.append(proof); target.append(block);
  }
  async function getJSON(path) {
    const response = await fetch(path);
    if (!response.ok) throw new Error(path + ": " + response.status);
    return response.json();
  }
  async function init() {
    const [catalog, procedures] = await Promise.all([getJSON("api/v1/constitution.json"), getJSON("api/v1/procedures.json")]);
    state.catalog = catalog; state.procedures = procedures;
    state.engine = ConstitutionProcedures.create(procedures);
    const verified = catalog.build.verification === "verified";
    $("build-indicator").textContent = verified ? "Lean 모델 빌드·공리 감사 통과 ↗" : "이 화면의 빌드 근거 미확인 · 검증 기록 ↗";
    $("build-indicator").classList.toggle("unverified", !verified);
    $("article-count").textContent = catalog.articles.filter(a => a.part === "main").length;
    hash(false); setupChapters(); setupTopics(); selectArticle(state.selected, false); renderProcedure(); changeView(state.view, false);
    $("search").addEventListener("input", renderList);
    $("chapter-filter").addEventListener("change", renderList);
    $("clear-filter").addEventListener("click", () => { state.topic = ""; $("search").value = ""; $("chapter-filter").value = ""; renderList(); });
    $("map-toggle").addEventListener("click", () => { $("chapter-map").hidden = !$("chapter-map").hidden; $("map-toggle").setAttribute("aria-expanded", String(!$("chapter-map").hidden)); });
    document.querySelectorAll("[data-view]").forEach(b => b.addEventListener("click", () => changeView(b.dataset.view)));
    $("procedure-form").noValidate = true;
    $("procedure-form").addEventListener("submit", runProcedure);
    $("example-inputs").addEventListener("click", () => { const p = state.engine.list().find(x => x.id === state.procedure); p.fields.forEach(f => { $("input-" + f.name).value = f.example == null ? "" : String(f.example); }); state.result = null; $("procedure-result").replaceChildren(para("예시값을 입력했습니다. ‘조건 확인’을 누르면 수적 조건을 계산합니다.", "fine-print")); });
    $("procedure-form").addEventListener("input", () => { if (state.result) { state.result = null; $("procedure-result").replaceChildren(para("입력값이 바뀌었습니다. 조건을 다시 확인하십시오.", "fine-print")); } });
    window.addEventListener("hashchange", () => { hash(false); selectArticle(state.selected, false); renderProcedure(); changeView(state.view, false); });
    document.addEventListener("keydown", event => { if (event.key === "/" && !["INPUT", "TEXTAREA", "SELECT"].includes(document.activeElement.tagName)) { event.preventDefault(); changeView("explore"); $("search").focus(); } });
  }
  init().catch(error => { $("load-error").hidden = false; $("build-indicator").textContent = "데이터 로드 실패"; console.error("헌법 근거 지도:", error); });
})();
