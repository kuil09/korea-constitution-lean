#!/usr/bin/env python3
"""Generate the Lean text layer from source/constitution.txt and source/classification.csv.

Usage: python3 scripts/gen_text.py          # write KoreaConstitution/Text/Data.lean etc.
       python3 scripts/gen_text.py --check  # fail if the generated files differ from what is on disk
"""
import csv, json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "source" / "constitution.txt"
CLS = ROOT / "source" / "classification.csv"
OUT = ROOT / "KoreaConstitution" / "Text"

CIRCLED = {chr(0x2460 + i): i + 1 for i in range(20)}

def lstr(s: str) -> str:
    out = []
    for ch in s:
        if ch == '"': out.append('\\"')
        elif ch == '\\': out.append('\\\\')
        elif ch == '\n': out.append('\\n')
        else: out.append(ch)
    return '"' + ''.join(out) + '"'

def parse():
    lines = [l.strip() for l in SRC.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert lines[0] == "대한민국헌법", lines[0]
    enforcement = lines[1]
    i = lines.index("전문")
    preamble = lines[i + 1]
    preamble_date = lines[i + 2]
    divisions = []           # (chapter, section, subsection, title)
    articles = []            # dicts
    part = "main"; chap = sec = sub = 0
    addenda_header = None
    cur = None
    for l in lines[i + 3:]:
        m = re.match(r"^제(\d+)장 (.+)$", l)
        if m:
            chap, sec, sub = int(m[1]), 0, 0
            divisions.append((chap, 0, 0, m[2])); continue
        m = re.match(r"^제(\d+)절 (.+)$", l)
        if m:
            sec, sub = int(m[1]), 0
            divisions.append((chap, sec, 0, m[2])); continue
        m = re.match(r"^제(\d+)관 (.+)$", l)
        if m:
            sub = int(m[1])
            divisions.append((chap, sec, sub, m[2])); continue
        if l.startswith("부칙"):
            part = "addenda"; chap = sec = sub = 0
            addenda_header = l; continue
        m = re.match(r"^제(\d+)조(?:\s+(.*))?$", l)
        if m:
            cur = dict(part=part, num=int(m[1]), chapter=chap, section=sec, subsection=sub, paras=[])
            articles.append(cur)
            rest = m[2]
            if rest:
                add_line(cur, rest)
            continue
        assert cur is not None, l
        add_line(cur, l)
    return enforcement, preamble, preamble_date, divisions, articles, addenda_header

def add_line(art, l):
    if l[0] in CIRCLED:
        art["paras"].append(dict(num=CIRCLED[l[0]], text=l[1:].strip(), items=[])); return
    m = re.match(r"^(\d+)\.\s+(.*)$", l)
    if m and art["paras"]:
        art["paras"][-1]["items"].append((int(m[1]), m[2])); return
    if not art["paras"]:
        art["paras"].append(dict(num=0, text=l, items=[])); return
    # continuation line (e.g. the oath in 제69조)
    p = art["paras"][-1]
    p["text"] = p["text"] + "\n" + l

def load_classes():
    m = {}
    with CLS.open(encoding="utf-8") as f:
        for row in csv.DictReader(f):
            m[int(row["조"])] = {"A": "provable", "B": "structureOnly", "C": "predicateOnly"}[row["분류"]]
    return m

# 부칙 classification (not in the earlier analysis): dates and terms are provable, the rest structure-only.
# 부칙 제4조~제6조는 승계·존속·공백 없음이 증명되어 provable. 이유는 부칙 재분류 이슈.
ADDENDA_CLASSES = {1: "provable", 2: "provable", 3: "provable", 4: "provable", 5: "provable", 6: "provable"}

# Every occurrence of an anchor word must be claimed by exactly one pattern below (checked at generation).
# Delegation patterns hand a matter to a statute, decree, rules or international law.
# Mention patterns name 법률 without delegating (they are listed separately, not as delegation sites).
ANCHORS = r"법률|대통령령|총리령|부령"

DELEG = [
    ("internationalLaw", r"국제법과 조약이 정하는 바에 의하여"),
    ("byStatute", r"법률로 정한다|법률로 정하되"),
    ("asStatuteProvides", r"법률이 정하는 바에 의(?:하여|한다)"),
    ("statuteDefined", r"법률이 정(?:하는|한)(?! 바에)"),
    ("byStatuteMeans", r"법률로써|법률에 의하지 아니하고는|법률과 적법한 절차에 의하지 아니하고는"
                       r"|(?<!행위시의 )(?<!헌법과 )(?<!헌법이나 )법률에 의(?:하여|한)"),
    ("presidentialDecree", r"대통령령을 발할"),
    ("ministerialOrdinance", r"총리령|부령"),
    ("internalRules", r"규칙을 제정할 수 있다|규칙을 제정할 수 있으며"),
]

MENTION = [
    # 13①: 형벌법규 법률주의. 어떤 법률이 범죄를 정하는지(행위 당시의 법률)를 정할 뿐, 입법자에게 채울 내용을 맡기지 않는다.
    ("legality", r"행위시의 법률에 의하여"),
    # 103: 법관이 무엇에 따라 심판하는가 (구속력)
    ("bindingLaw", r"헌법과 법률에 의하여"),
    # 49: 다른 정함이 없을 때의 기본 규칙 (판단: 위임이 아니라 예외 유보)
    ("exceptionClause", r"헌법 또는 법률에 특별한 규정이 없는 한"),
    # 하위 규범이 법률에 어긋나면 안 된다 (64①, 108, 113②, 117①)
    ("subordination", r"법률에 저촉되지 아니하는 범위|법령의 범위"),
    # 75, 95: 명령 제정권의 근거로서의 법률
    ("delegationSource", r"법률에서 구체적으로 범위를 정하여 위임받은|법률을 집행하기 위하여|법률이나 대통령령의 위임"),
    # 그 밖에 법률을 대상·이름으로만 가리키는 자리
    ("reference", r"법률안|대통령령안|법률로서|법률의|법률은|법률상|법률이|법률을|법률과|법률에"
                  r"|헌법이나 법률에 의하여"),
]

def classify(txt):
    """Returns (delegations, mentions, unclaimed) for one paragraph or item text."""
    anchors = [m.start() for m in re.finditer(ANCHORS, txt)]
    # 총리령/부령 overlap check: '부령' never occurs inside another anchor word in this text
    claimed = {}
    dele, ment = [], []
    def claim(kind, mm, out):
        hits = [a for a in anchors if mm.start() <= a < mm.end()]
        if any(a in claimed for a in hits):
            return
        for a in hits:
            claimed[a] = kind
        out.append((kind, mm.group(0), mm.start()))
    for kind, pat in DELEG:
        for mm in re.finditer(pat, txt):
            claim(kind, mm, dele)
    for kind, pat in MENTION:
        for mm in re.finditer(pat, txt):
            claim(kind, mm, ment)
    dele.sort(key=lambda x: x[2]); ment.sort(key=lambda x: x[2])
    # drop zero-anchor mention matches (e.g. 법령의 범위 has no 법률 anchor but is still a subordination clause)
    unclaimed = [txt[max(0, a - 12):a + 14] for a in anchors if a not in claimed]
    return dele, ment, unclaimed

def render(enforcement, preamble, preamble_date, divisions, articles, addenda_header):
    main = [a for a in articles if a["part"] == "main"]
    add = [a for a in articles if a["part"] == "addenda"]
    def art_lean(a):
        paras = []
        for p in a["paras"]:
            items = ", ".join("{ num := %d, text := %s }" % (n, lstr(t)) for n, t in p["items"])
            paras.append("{ num := %d, text := %s, items := [%s] }" % (p["num"], lstr(p["text"]), items))
        return ("  { part := .%s, num := %d, chapter := %d, sec := %d, subsec := %d,\n    paragraphs := [\n      %s] }"
                % (a["part"], a["num"], a["chapter"], a["section"], a["subsection"], ",\n      ".join(paras)))
    n_para = sum(len(a["paras"]) for a in main)
    n_item = sum(len(p["items"]) for a in main for p in a["paras"])
    data = []
    data.append("-- GENERATED by scripts/gen_text.py from source/constitution.txt. Do not edit by hand.")
    data.append("import KoreaConstitution.Text.Types\n")
    data.append("namespace KoreaConstitution.Text\n")
    data.append("/-- 시행·공포 정보 -/\ndef enforcement : String := %s\n" % lstr(enforcement))
    data.append("/-- 전문 -/\ndef preamble : Preamble := { text := %s, date := %s }\n" % (lstr(preamble), lstr(preamble_date)))
    data.append("/-- 장·절·관 제목 -/\ndef divisions : List Division := [\n%s]\n" % ",\n".join(
        "  { chapter := %d, sec := %d, subsec := %d, title := %s }" % (c, s, u, lstr(t)) for c, s, u, t in divisions))
    data.append("/-- 본문 조문 (제1조~제130조) -/\ndef mainArticles : List Article := [\n%s]\n" % ",\n".join(art_lean(a) for a in main))
    data.append("/-- 부칙 머리 -/\ndef addendaHeader : String := %s\n" % lstr(addenda_header))
    data.append("/-- 부칙 조문 -/\ndef addenda : List Article := [\n%s]\n" % ",\n".join(art_lean(a) for a in add))
    data.append("/-- 생성 시점에 센 본문 항 수 (항 번호 없는 조는 1개 항으로 센다) -/\ndef expectedParagraphs : Nat := %d\n" % n_para)
    data.append("/-- 생성 시점에 센 본문 호 수 -/\ndef expectedItems : Nat := %d\n" % n_item)
    data.append("end KoreaConstitution.Text\n")

    classes = load_classes()
    assert sorted(classes) == list(range(1, 131)), "classification.csv must list 1..130"
    cl = []
    cl.append("-- GENERATED by scripts/gen_text.py from source/classification.csv. Do not edit by hand.")
    cl.append("import KoreaConstitution.Text.Types\n")
    cl.append("namespace KoreaConstitution.Text\n")
    cl.append("/-- 본문 조문 분류 (조 번호, 장, 분류) -/\ndef mainClasses : List (Nat × Nat × ArticleClass) := [\n%s]\n" % ",\n".join(
        "  (%d, %d, .%s)" % (a["num"], a["chapter"], classes[a["num"]]) for a in main))
    cl.append("/-- 부칙 조문 분류 -/\ndef addendaClasses : List (Nat × ArticleClass) := [\n%s]\n" % ",\n".join(
        "  (%d, .%s)" % (a["num"], ADDENDA_CLASSES[a["num"]]) for a in add))
    cl.append("end KoreaConstitution.Text\n")

    dl = []
    dl.append("-- GENERATED by scripts/gen_text.py: every delegation phrase found in the text. Do not edit by hand.")
    dl.append("import KoreaConstitution.Text.Types\n")
    dl.append("namespace KoreaConstitution.Text\n")
    rows, mrows, unclaimed = [], [], []
    for a in articles:
        for p in a["paras"]:
            for loc_item, txt in [(0, p["text"])] + [(n, t) for n, t in p["items"]]:
                dele, ment, un = classify(txt)
                for kind, phrase, _ in dele:
                    rows.append("  { part := .%s, article := %d, paragraph := %d, item := %d, kind := .%s, phrase := %s }"
                                % (a["part"], a["num"], p["num"], loc_item, kind, lstr(phrase)))
                for kind, phrase, _ in ment:
                    mrows.append("  { part := .%s, article := %d, paragraph := %d, item := %d, kind := .%s, phrase := %s }"
                                 % (a["part"], a["num"], p["num"], loc_item, kind, lstr(phrase)))
                for u in un:
                    unclaimed.append("%s %d-%d-%d: …%s…" % (a["part"], a["num"], p["num"], loc_item, u))
    if unclaimed:
        print("UNCLAIMED anchor occurrences (add a pattern):", *unclaimed, sep="\n  ")
        sys.exit(2)
    dl.append("/-- 위임 문구가 나온 자리 전부 (생성) -/\ndef delegationSites : List DelegationSite := [\n%s]\n" % ",\n".join(rows))
    dl.append("/-- 위임이 아닌 '법률'·'대통령령' 언급 자리 전부 (생성). 본문의 이 낱말은 모두 위 두 목록 중 정확히 하나에 잡힌다. -/\n"
              "def statuteMentions : List StatuteMention := [\n%s]\n" % ",\n".join(mrows))
    dl.append("end KoreaConstitution.Text\n")
    return {"Data.lean": "\n".join(data), "Classification.lean": "\n".join(cl), "Delegations.lean": "\n".join(dl)}, len(main), len(add), n_para, n_item, (len(rows), len(mrows))

def main():
    files, nm, na, np_, ni, nd = render(*parse())
    check = "--check" in sys.argv
    bad = False
    for name, txt in files.items():
        path = OUT / name
        if check:
            if not path.exists() or path.read_text(encoding="utf-8") != txt:
                print("out of date:", path); bad = True
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(txt, encoding="utf-8")
    print(f"articles={nm} addenda={na} paragraphs={np_} items={ni} delegation_sites={nd[0]} statute_mentions={nd[1]}")
    if bad: sys.exit(1)

if __name__ == "__main__":
    main()
