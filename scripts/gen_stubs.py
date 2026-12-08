#!/usr/bin/env python3
"""Generate one stub file per chapter (and 부칙). Never overwrites an existing file."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_text as G

ROOT = G.ROOT
CH = ROOT / "KoreaConstitution" / "Chapters"
UNITS = [
    (1, "Ch01General", "제1장 총강"),
    (2, "Ch02Rights", "제2장 국민의 권리와 의무"),
    (3, "Ch03Assembly", "제3장 국회"),
    (4, "Ch04Executive", "제4장 정부"),
    (5, "Ch05Courts", "제5장 법원"),
    (6, "Ch06ConstitutionalCourt", "제6장 헌법재판소"),
    (7, "Ch07Elections", "제7장 선거관리"),
    (8, "Ch08LocalAutonomy", "제8장 지방자치"),
    (9, "Ch09Economy", "제9장 경제"),
    (10, "Ch10Amendment", "제10장 헌법개정"),
    (0, "Addenda", "부칙"),
]
KO = {"provable": "증명", "structureOnly": "구조", "predicateOnly": "술어"}
BT = chr(96)

def main():
    enforcement, preamble, pdate, divisions, articles, ah = G.parse()
    classes = G.load_classes()
    CH.mkdir(parents=True, exist_ok=True)
    for chap, mod, title in UNITS:
        path = CH / f"{mod}.lean"
        if path.exists():
            print("exists, skipped:", path.name); continue
        if chap == 0:
            arts = [a for a in articles if a["part"] == "addenda"]
            cls = {a["num"]: G.ADDENDA_CLASSES[a["num"]] for a in arts}
            check = "Text.addendaClasses"
            pref = "부칙 제"
        else:
            arts = [a for a in articles if a["part"] == "main" and a["chapter"] == chap]
            cls = {a["num"]: classes[a["num"]] for a in arts}
            check = f"Text.classesOfChapter {chap}"
            pref = "제"
        mix = {k: sum(1 for v in cls.values() if v == k) for k in KO}
        L = []
        L.append("import KoreaConstitution.Core")
        L.append("import KoreaConstitution.Text.Checks")
        L.append("/-!")
        L.append(f"# {title}")
        L.append("")
        L.append(f"작업 단위: {len(arts)}개조 (증명 {mix['provable']}, 구조 {mix['structureOnly']}, 술어 {mix['predicateOnly']}).")
        L.append(f"규칙은 CONTRIBUTING.md. 조문 원문은 {BT}KoreaConstitution.Text{BT}에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.")
        L.append("-/")
        L.append(f"namespace KoreaConstitution.{mod}")
        L.append("")
        L.append("open KoreaConstitution")
        L.append("")
        L.append("/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/")
        L.append("def workList : List (Nat × Text.ArticleClass) := [")
        L.append(",\n".join(f"  ({a['num']}, .{cls[a['num']]})" for a in arts) + "]")
        L.append("")
        L.append(f"theorem workList_matches : workList = {check} := by decide +kernel")
        L.append("")
        L.append("/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/")
        L.append("def done : List Nat := []")
        L.append("")
        for a in arts:
            L.append("/-!")
            L.append(f"## {pref}{a['num']}조 [{KO[cls[a['num']]]}]")
            L.append("")
            for p in a["paras"]:
                head = "" if p["num"] == 0 else chr(0x2460 + p["num"] - 1)
                L.append(f"{head}{p['text']}")
                for n, t in p["items"]:
                    L.append(f"  {n}. {t}")
            L.append("-/")
            L.append("")
        L.append("-- PORTED")
        L.append("")
        L.append(f"end KoreaConstitution.{mod}")
        path.write_text("\n".join(L) + "\n", encoding="utf-8")
        print("wrote", path.name, len(arts), mix)

if __name__ == "__main__":
    main()
