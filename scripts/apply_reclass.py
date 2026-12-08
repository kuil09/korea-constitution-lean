"""Apply accepted decisions in source/reclassification.csv to source/classification.csv (edits only the 분류 field, keeps formatting)."""
import csv, pathlib, re
from collections import Counter
root = pathlib.Path(__file__).resolve().parent.parent
cls = root / "source" / "classification.csv"
rec = root / "source" / "reclassification.csv"
changes = {int(r["조"]): r["새 분류"] for r in csv.DictReader(rec.open(encoding="utf-8")) if r["결정"] == "채택"}
out = []
for line in cls.read_text(encoding="utf-8").splitlines(keepends=True):
    m = re.match(r"^(\d+),([^,]*),([ABC]),", line)
    if m and int(m.group(1)) in changes:
        line = "%s,%s,%s,%s" % (m.group(1), m.group(2), changes[int(m.group(1))], line[m.end():])
    out.append(line)
cls.write_text("".join(out), encoding="utf-8")
rows = list(csv.DictReader(cls.open(encoding="utf-8")))
c = Counter(r["분류"] for r in rows)
print(dict(sorted(c.items())), {k: round(100 * v / len(rows), 1) for k, v in sorted(c.items())})
