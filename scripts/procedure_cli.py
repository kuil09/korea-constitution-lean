#!/usr/bin/env python3
"""Read-only constitutional numerical checks using the shared declarative catalog.

    python3 scripts/procedure_cli.py list
    python3 scripts/procedure_cli.py check assembly-general --input '{"seated":300,"present":151,"yes":76}'
    printf '%s' '{"seated":299,"present":150,"yes":150}' | python3 scripts/procedure_cli.py check martial-law-lift

Exit 0 means a calculation completed, including threshold_not_met. Invalid or
incomplete input exits 2. Output is one JSON document, never a legal conclusion.
"""

from __future__ import annotations

import argparse
import copy
import json
import math
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
CATALOG_PATH = ROOT / "source" / "procedures.json"
MAX_SAFE_INTEGER = 9007199254740991


def is_integer(value: object) -> bool:
    """The same numeric domain as JavaScript Number.isSafeInteger (no booleans)."""
    if type(value) is int:
        return abs(value) <= MAX_SAFE_INTEGER
    return type(value) is float and math.isfinite(value) and value.is_integer() and abs(value) <= MAX_SAFE_INTEGER


def validate_catalog(catalog: dict) -> None:
    def require(condition: bool, message: str) -> None:
        if not condition:
            raise ValueError("Invalid procedure catalog: " + message)

    require(isinstance(catalog, dict) and catalog.get("schemaVersion") == "1.0", "schemaVersion")
    require(isinstance(catalog.get("source"), dict) and isinstance(catalog.get("verification"), dict), "provenance")
    require(catalog["verification"].get("runtimeProof") is False, "runtimeProof must stay false")
    require(isinstance(catalog.get("procedures"), list) and bool(catalog["procedures"]), "procedures")
    ids = set()
    for p in catalog["procedures"]:
        require(isinstance(p, dict) and isinstance(p.get("id"), str) and bool(re.fullmatch(r"[a-z][a-z0-9-]*", p["id"])), "procedure ID")
        require(p["id"] not in ids, "duplicate procedure ID")
        ids.add(p["id"])
        require(isinstance(p.get("title"), str) and isinstance(p.get("resultLabels"), dict), p["id"] + " labels")
        require(isinstance(p.get("fields"), list) and bool(p["fields"]), p["id"] + " fields")
        names = set()
        for field in p["fields"]:
            require(isinstance(field, dict) and isinstance(field.get("name"), str) and bool(re.fullmatch(r"[a-z][a-zA-Z0-9_]*", field["name"])), "field name")
            require(field["name"] not in names, "duplicate field")
            names.add(field["name"])
            require(field.get("type") == "integer" and field.get("required") is True, "integer required fields only")
            require(isinstance(field.get("label"), str), "field label")
            require(is_integer(field.get("min")) and is_integer(field.get("max")) and 0 <= field["min"] <= field["max"] <= MAX_SAFE_INTEGER, "field range")
        require(isinstance(p.get("checks"), list) and bool(p["checks"]), p["id"] + " checks")
        check_ids = set()
        for check in p["checks"]:
            require(isinstance(check, dict) and isinstance(check.get("id"), str) and check["id"] not in check_ids, "check ID")
            check_ids.add(check["id"])
            require(check.get("field") in names and isinstance(check.get("threshold"), dict), "check field")
            require(isinstance(check.get("label"), str), "check label")
            t = check["threshold"]
            if t.get("op") == "atLeast":
                require(is_integer(t.get("value")) and 0 <= t["value"], "absolute threshold")
            else:
                require(t.get("op") in ("gt", "ge"), "threshold operator")
                require(t.get("base") in names, "threshold base")
                require(is_integer(t.get("numerator")) and is_integer(t.get("denominator")) and 0 < t["numerator"] < t["denominator"] <= 1000, "fraction threshold")
        require(isinstance(p.get("constraints"), list), p["id"] + " constraints")
        for constraint in p["constraints"]:
            require(isinstance(constraint, dict) and constraint.get("lower") in names and constraint.get("upper") in names, "constraint field")
        for key in ("sourceRefs", "assumptions", "exclusions", "leanLinks"):
            require(isinstance(p.get(key), list), p["id"] + " " + key)
        require(bool(p["sourceRefs"]) and bool(p["leanLinks"]) and bool(p["assumptions"]) and bool(p["exclusions"]), "evidence context")
        require(isinstance(p["resultLabels"].get("threshold_met"), str) and isinstance(p["resultLabels"].get("threshold_not_met"), str), "result labels")


def load_catalog(path: Path = CATALOG_PATH) -> dict:
    catalog = json.loads(path.read_text(encoding="utf-8"))
    validate_catalog(catalog)
    return catalog


def _calculate(check: dict, inputs: dict) -> dict:
    actual = inputs[check["field"]]
    t = check["threshold"]
    if t["op"] == "atLeast":
        minimum = int(t["value"])
        met = actual >= minimum
        formula = f"{actual} ≥ {minimum}"
    else:
        numerator, denominator = int(t["numerator"]), int(t["denominator"])
        base = inputs[t["base"]]
        target = numerator * base
        minimum = target // denominator + 1 if t["op"] == "gt" else (target + denominator - 1) // denominator
        met = denominator * actual > target if t["op"] == "gt" else denominator * actual >= target
        comparator = "<" if t["op"] == "gt" else "≤"
        formula = f"{numerator} × {base} {comparator} {denominator} × {actual}"
    return {"id": check["id"], "label": check["label"], "field": check["field"], "actual": actual, "minimum": minimum, "met": met, "formula": formula}


def evaluate(procedure_id: str, inputs: object, catalog: dict | None = None) -> dict:
    if catalog is None:
        catalog = load_catalog()
    else:
        validate_catalog(catalog)
    p = next((p for p in catalog["procedures"] if p["id"] == procedure_id), None)
    result = {
        "schemaVersion": "1.0", "procedureId": procedure_id if isinstance(procedure_id, str) else None,
        "title": p["title"] if p else None, "scope": p["scope"] if p else None,
        "status": "invalid_input", "legalConclusion": None, "message": "입력값을 확인해야 한다.",
        "inputs": {}, "issues": [], "checks": [], "source": copy.deepcopy(catalog["source"]),
        "sourceRefs": copy.deepcopy(p["sourceRefs"]) if p else [],
        "assumptions": copy.deepcopy(p["assumptions"]) if p else [],
        "exclusions": copy.deepcopy(p["exclusions"]) if p else [],
        "leanLinks": copy.deepcopy(p["leanLinks"]) if p else [],
        "leanBridge": copy.deepcopy(p["leanBridge"]) if p else None,
        "verification": copy.deepcopy(catalog["verification"]),
    }
    if p is None:
        result["issues"].append({"field": "procedureId", "code": "unknown_procedure", "message": "알 수 없는 절차 ID다."})
        return result
    if not isinstance(inputs, dict):
        result["issues"].append({"field": "inputs", "code": "invalid_object", "message": "입력값은 JSON 객체여야 한다."})
        return result
    names = {field["name"] for field in p["fields"]}
    for name in sorted(inputs, key=str):
        if name not in names:
            result["issues"].append({"field": str(name), "code": "unknown_field", "message": "이 절차에서 사용하지 않는 입력 항목이다."})
    for field in p["fields"]:
        name, value = field["name"], inputs.get(field["name"])
        if name not in inputs or value is None or value == "":
            result["issues"].append({"field": name, "code": "missing_field", "message": field["label"] + "를 입력해야 한다."})
        elif not is_integer(value) or not field["min"] <= value <= field["max"]:
            result["issues"].append({"field": name, "code": "invalid_integer", "message": f'{field["label"]}는 {field["min"]} 이상 {field["max"]} 이하의 정수여야 한다.'})
        else:
            result["inputs"][name] = int(value)
    for constraint in p["constraints"]:
        lower, upper = constraint["lower"], constraint["upper"]
        if lower in result["inputs"] and upper in result["inputs"] and result["inputs"][lower] > result["inputs"][upper]:
            result["issues"].append({"field": lower, "code": "inconsistent_counts", "message": constraint["message"]})
    if result["issues"]:
        if all(issue["code"] == "missing_field" for issue in result["issues"]):
            result["status"], result["message"] = "insufficient_input", "필요한 입력값이 부족하다."
        return result
    result["checks"] = [_calculate(check, result["inputs"]) for check in p["checks"]]
    result["status"] = "threshold_met" if all(check["met"] for check in result["checks"]) else "threshold_not_met"
    result["message"] = p["resultLabels"][result["status"]]
    return result


def _unique_pairs(pairs: list) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("JSON 객체에 중복된 항목이 있다: " + key)
        result[key] = value
    return result


def _invalid_constant(value: str) -> None:
    raise ValueError("JSON 숫자는 유한한 값이어야 한다: " + value)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--catalog", type=Path, default=CATALOG_PATH)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list", help="List procedures and input fields as JSON")
    checker = commands.add_parser("check", help="Calculate one numerical scenario")
    checker.add_argument("procedure_id")
    checker.add_argument("--input", help="JSON object; omit to read standard input")
    args = parser.parse_args(argv)
    try:
        catalog = load_catalog(args.catalog)
        if args.command == "list":
            result = catalog
        else:
            raw = args.input if args.input is not None else sys.stdin.read()
            inputs = json.loads(raw, object_pairs_hook=_unique_pairs, parse_constant=_invalid_constant)
            result = evaluate(args.procedure_id, inputs, catalog)
    except (ValueError, OSError) as exc:
        result = {"schemaVersion": "1.0", "status": "invalid_input", "message": str(exc), "checks": [], "verification": {"method": "integer_arithmetic", "runtimeProof": False}}
        print(json.dumps(result, ensure_ascii=False, allow_nan=False))
        return 2
    print(json.dumps(result, ensure_ascii=False, allow_nan=False, indent=2))
    return 2 if result.get("status") in ("invalid_input", "insufficient_input") else 0


if __name__ == "__main__":
    raise SystemExit(main())
