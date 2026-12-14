(function () {
  const number = new Intl.NumberFormat("ko-KR");
  const percent = new Intl.NumberFormat("ko-KR", {
    style: "percent",
    minimumFractionDigits: 1,
    maximumFractionDigits: 1,
  });
  const when = new Intl.DateTimeFormat("ko-KR", {
    dateStyle: "long",
    timeStyle: "short",
    timeZone: "Asia/Seoul",
  });

  function text(id, value) {
    const node = document.getElementById(id);
    if (node) node.textContent = value;
  }

  function figure(label, value, hint) {
    const block = document.createElement("div");
    block.className = "figure";
    const name = document.createElement("span");
    name.className = "label";
    name.textContent = label;
    const strong = document.createElement("strong");
    strong.textContent = value;
    block.append(name, strong);
    if (hint) {
      const small = document.createElement("small");
      small.textContent = hint;
      block.append(small);
    }
    return block;
  }

  function rangeLabel(row) {
    const span = "제" + number.format(row.first) + "–" + number.format(row.last) + "조";
    return row.kind === "addenda" ? "부칙 " + span : span;
  }

  function fill(stats) {
    const ok = stats.ci.build === "success" && stats.ci.axiomAudit === "ok" && stats.audit.ok;
    text("build-state", ok ? "통과" : stats.ci.build === "not_run" ? "미검증 미리보기" : "실패");
    text("audit-state", stats.audit.ok ? "통과" : stats.ci.axiomAudit === "not_run" ? "미실행" : "실패");
    document.getElementById("build-state").className = ok ? "ok" : "bad";
    document.getElementById("audit-state").className = stats.audit.ok ? "ok" : "bad";

    const buildLink = document.getElementById("build-link");
    if (stats.runUrl) buildLink.href = stats.runUrl;
    else buildLink.removeAttribute("href");

    const commit = document.getElementById("commit-link");
    commit.textContent = stats.commitShort || "로컬 미검증";
    if (stats.repository && stats.commit) {
      commit.href = "https://github.com/" + stats.repository + "/commit/" + stats.commit;
    }

    text("built-at", when.format(new Date(stats.builtAt)));
    text("lean-version", stats.leanVersion);
    text("audit-line", stats.audit.line);

    const repo = document.getElementById("repo-link");
    if (stats.repository) {
      repo.href = "https://github.com/" + stats.repository;
      repo.textContent = stats.repository;
    }

    const classes = stats.articles.classes;
    const main = stats.articles.main;
    const order = ["A", "B", "C"];
    const names = { A: "A 증명", B: "B 구조", C: "C 술어" };
    const figures = document.getElementById("class-figures");
    const bar = document.getElementById("class-bar");
    order.forEach(function (key) {
      figures.append(figure(names[key], number.format(classes[key]), percent.format(classes[key] / main)));
      const segment = document.createElement("span");
      segment.className = "seg seg-" + key;
      segment.style.flexGrow = String(classes[key]);
      bar.append(segment);
    });
    figures.append(figure("본문", number.format(main), "부칙 " + number.format(stats.articles.addenda)));
    text(
      "class-caption",
      "부칙 분류는 A " + number.format(stats.articles.addendaClasses.A) +
      ", B " + number.format(stats.articles.addendaClasses.B) +
      ", C " + number.format(stats.articles.addendaClasses.C) + "이다."
    );

    const before = stats.articles.classesBefore;
    const body = document.getElementById("reclass-body");
    order.forEach(function (key) {
      const row = document.createElement("tr");
      [names[key], number.format(before[key]) + " (" + percent.format(before[key] / main) + ")", number.format(classes[key]) + " (" + percent.format(classes[key] / main) + ")"].forEach(function (cell) {
        const td = document.createElement("td");
        td.textContent = cell;
        row.append(td);
      });
      body.append(row);
    });
    const reclass = stats.reclassification;
    text(
      "reclass-note",
      "제안 " + number.format(reclass.proposals) + "건 가운데 채택 " + number.format(reclass.adopted) + "건, 기각 " + number.format(reclass.rejected) + "건."
    );

    const decl = stats.declarations;
    const declBox = document.getElementById("decl-figures");
    declBox.append(
      figure("정리", number.format(decl.theorems), "Core " + number.format(decl.theoremsByArea.Core) + " · Text " + number.format(decl.theoremsByArea.Text) + " · 장 " + number.format(decl.theoremsByArea.Chapters) + " · 정합 " + number.format(decl.theoremsByArea.Consistency) + " · 조건 " + number.format(decl.theoremsByArea.Conditional) + " · 계산식 연결 " + number.format(decl.theoremsByArea.Interface || 0)),
      figure("example", number.format(decl.examples), "선언 줄의 decide " + number.format(decl.examplesDecideOnDeclaration)),
      figure("example 안의 decide", number.format(decl.examplesUsingDecide), "증명 본문에 decide가 있는 example"),
      figure("#guard", number.format(decl.guards)),
      figure("OpenNorm", number.format(decl.openNorms), "이름이 붙은 정의"),
      figure("Delegated", number.format(decl.delegated), "이름이 붙은 정의")
    );
    text("decl-note", "작업 단위 파일 " + number.format(stats.units) + "개. 하위 파일이 있는 장의 정리는 그 파일들을 합친 값이다.");
    const review = stats.review;
    const reviewNote = document.getElementById("review-note");
    if (review && review.openUnreviewed != null) {
      reviewNote.textContent = "미검토로 열린 검토 이슈 " + number.format(review.openUnreviewed) + "건.";
      if (review.queryUrl) {
        const link = document.createElement("a");
        link.href = review.queryUrl;
        link.textContent = " 목록";
        reviewNote.append(link);
      }
    } else if (review && review.unavailable) {
      reviewNote.textContent = "검토 이슈 수는 이 빌드에서 세지 못했다.";
    }

    const gen = stats.generated;
    const genBox = document.getElementById("gen-figures");
    genBox.append(
      figure("위임 자리", number.format(gen.delegationSites)),
      figure("위임이 아닌 언급", number.format(gen.statuteMentions)),
      figure("항", number.format(gen.paragraphs), "항 번호가 없는 조는 하나로 센다"),
      figure("호", number.format(gen.items)),
      figure("본문 글자", number.format(gen.mainCharacters), "공백과 줄바꿈을 포함한다")
    );

    const chapters = document.getElementById("chapter-body");
    stats.articles.chapters.forEach(function (row) {
      chapters.append(chapterRow(row));
    });
    chapters.append(chapterRow({
      name: "부칙",
      kind: "addenda",
      first: stats.articles.addendaFirst,
      last: stats.articles.addendaLast,
      A: stats.articles.addendaClasses.A,
      B: stats.articles.addendaClasses.B,
      C: stats.articles.addendaClasses.C,
      total: stats.articles.addenda,
      theorems: stats.addendaTheorems,
    }));
  }

  function chapterRow(row) {
    const tr = document.createElement("tr");
    [row.name, rangeLabel(row), row.A, row.B, row.C, row.total, row.theorems].forEach(function (cell, index) {
      const td = document.createElement("td");
      td.textContent = index < 2 ? String(cell) : number.format(cell);
      tr.append(td);
    });
    return tr;
  }

  fetch("stats.json")
    .then(function (response) {
      if (!response.ok) throw new Error("stats");
      return response.json();
    })
    .then(fill)
    .catch(function () {
      document.getElementById("error").hidden = false;
    });
})();
