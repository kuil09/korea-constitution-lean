/* Integer-only scenario calculations. The shared JSON supplies every threshold.
 * The Lean bridge verifies the formulas; this JavaScript execution is not a proof.
 */
(function (root, factory) {
  const api = factory();
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.ConstitutionProcedures = api;
})(typeof globalThis !== "undefined" ? globalThis : this, function () {
  "use strict";

  const MAX = Number.MAX_SAFE_INTEGER;
  const own = (object, key) => Object.prototype.hasOwnProperty.call(object, key);
  const copy = (value) => JSON.parse(JSON.stringify(value));
  const object = (value) => value !== null && typeof value === "object" && !Array.isArray(value);
  const integer = (value) => typeof value === "number" && Number.isSafeInteger(value);

  function validateCatalog(catalog) {
    function require(condition, message) {
      if (!condition) throw new Error("Invalid procedure catalog: " + message);
    }
    require(object(catalog) && catalog.schemaVersion === "1.0", "schemaVersion");
    require(object(catalog.source) && object(catalog.verification), "provenance");
    require(catalog.verification.runtimeProof === false, "runtimeProof must stay false");
    require(Array.isArray(catalog.procedures) && catalog.procedures.length > 0, "procedures");
    const ids = new Set();
    catalog.procedures.forEach((p) => {
      require(object(p) && typeof p.id === "string" && /^[a-z][a-z0-9-]*$/.test(p.id), "procedure ID");
      require(!ids.has(p.id), "duplicate procedure ID");
      ids.add(p.id);
      require(typeof p.title === "string" && object(p.resultLabels), p.id + " labels");
      require(Array.isArray(p.fields) && p.fields.length > 0, p.id + " fields");
      const names = new Set();
      p.fields.forEach((field) => {
        require(object(field) && typeof field.name === "string" && /^[a-z][a-zA-Z0-9_]*$/.test(field.name), "field name");
        require(!names.has(field.name), "duplicate field");
        names.add(field.name);
        require(field.type === "integer" && field.required === true, "integer required fields only");
        require(typeof field.label === "string", "field label");
        require(integer(field.min) && integer(field.max) && 0 <= field.min && field.min <= field.max && field.max <= MAX, "field range");
      });
      require(Array.isArray(p.checks) && p.checks.length > 0, p.id + " checks");
      const checkIds = new Set();
      p.checks.forEach((check) => {
        require(object(check) && typeof check.id === "string" && !checkIds.has(check.id), "check ID");
        checkIds.add(check.id);
        require(names.has(check.field) && object(check.threshold), "check field");
        require(typeof check.label === "string", "check label");
        const t = check.threshold;
        if (t.op === "atLeast") {
          require(integer(t.value) && 0 <= t.value, "absolute threshold");
        } else {
          require(t.op === "gt" || t.op === "ge", "threshold operator");
          require(names.has(t.base), "threshold base");
          require(integer(t.numerator) && integer(t.denominator) &&
            0 < t.numerator && t.numerator < t.denominator && t.denominator <= 1000, "fraction threshold");
        }
      });
      require(Array.isArray(p.constraints), p.id + " constraints");
      p.constraints.forEach((c) => require(object(c) && names.has(c.lower) && names.has(c.upper), "constraint field"));
      ["sourceRefs", "assumptions", "exclusions", "leanLinks"].forEach((key) => require(Array.isArray(p[key]), p.id + " " + key));
      require(p.sourceRefs.length > 0 && p.leanLinks.length > 0 && p.assumptions.length > 0 && p.exclusions.length > 0, "evidence context");
      require(typeof p.resultLabels.threshold_met === "string" && typeof p.resultLabels.threshold_not_met === "string", "result labels");
    });
  }

  function calculate(check, inputs) {
    const actual = BigInt(inputs[check.field]);
    const t = check.threshold;
    let minimum, met, formula;
    if (t.op === "atLeast") {
      minimum = BigInt(t.value);
      met = actual >= minimum;
      formula = actual.toString() + " ≥ " + minimum.toString();
    } else {
      const numerator = BigInt(t.numerator);
      const denominator = BigInt(t.denominator);
      const base = BigInt(inputs[t.base]);
      const target = numerator * base;
      const weightedActual = denominator * actual;
      minimum = t.op === "gt" ? target / denominator + 1n : (target + denominator - 1n) / denominator;
      met = t.op === "gt" ? weightedActual > target : weightedActual >= target;
      formula = numerator.toString() + " × " + base.toString() +
        (t.op === "gt" ? " < " : " ≤ ") + denominator.toString() + " × " + actual.toString();
    }
    return {
      id: check.id,
      label: check.label,
      field: check.field,
      actual: Number(actual),
      minimum: Number(minimum),
      met,
      formula,
    };
  }

  function create(inputCatalog) {
    // Validate before serializing: JSON would otherwise turn NaN/Infinity into null.
    validateCatalog(inputCatalog);
    const catalog = copy(inputCatalog);
    const index = new Map(catalog.procedures.map((p) => [p.id, p]));

    function evaluate(id, inputs) {
      const p = index.get(id);
      const result = {
        schemaVersion: "1.0",
        procedureId: typeof id === "string" ? id : null,
        title: p ? p.title : null,
        scope: p ? p.scope : null,
        status: "invalid_input",
        legalConclusion: null,
        message: "입력값을 확인해야 한다.",
        inputs: {},
        issues: [],
        checks: [],
        source: copy(catalog.source),
        sourceRefs: p ? copy(p.sourceRefs) : [],
        assumptions: p ? copy(p.assumptions) : [],
        exclusions: p ? copy(p.exclusions) : [],
        leanLinks: p ? copy(p.leanLinks) : [],
        leanBridge: p ? copy(p.leanBridge) : null,
        verification: copy(catalog.verification),
      };
      if (!p) {
        result.issues.push({ field: "procedureId", code: "unknown_procedure", message: "알 수 없는 절차 ID다." });
        return result;
      }
      if (!object(inputs)) {
        result.issues.push({ field: "inputs", code: "invalid_object", message: "입력값은 JSON 객체여야 한다." });
        return result;
      }
      const names = new Set(p.fields.map((field) => field.name));
      Object.keys(inputs).sort().forEach((name) => {
        if (!names.has(name)) result.issues.push({ field: name, code: "unknown_field", message: "이 절차에서 사용하지 않는 입력 항목이다." });
      });
      p.fields.forEach((field) => {
        const value = inputs[field.name];
        if (!own(inputs, field.name) || value === null || value === "") {
          result.issues.push({ field: field.name, code: "missing_field", message: field.label + "를 입력해야 한다." });
        } else if (!integer(value) || value < field.min || value > field.max) {
          result.issues.push({ field: field.name, code: "invalid_integer", message: field.label + "는 " + field.min + " 이상 " + field.max + " 이하의 정수여야 한다." });
        } else {
          result.inputs[field.name] = value === 0 ? 0 : value;
        }
      });
      p.constraints.forEach((constraint) => {
        if (own(result.inputs, constraint.lower) && own(result.inputs, constraint.upper) &&
          result.inputs[constraint.lower] > result.inputs[constraint.upper]) {
          result.issues.push({ field: constraint.lower, code: "inconsistent_counts", message: constraint.message });
        }
      });
      if (result.issues.length) {
        if (result.issues.every((issue) => issue.code === "missing_field")) {
          result.status = "insufficient_input";
          result.message = "필요한 입력값이 부족하다.";
        }
        return result;
      }
      result.checks = p.checks.map((check) => calculate(check, result.inputs));
      result.status = result.checks.every((check) => check.met) ? "threshold_met" : "threshold_not_met";
      result.message = p.resultLabels[result.status];
      return result;
    }

    return Object.freeze({
      list: () => copy(catalog.procedures),
      evaluate,
    });
  }

  return Object.freeze({ create });
});
