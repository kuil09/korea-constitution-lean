# Contributing: formalizing 대한민국헌법 in Lean 4

This repo formalizes the whole Constitution of the Republic of Korea (헌법 제10호, 1987-10-29, in force 1988-02-25)
in Lean 4.36.0, core only (no Mathlib). The shared core and the text layer are done. The chapter work is split into
11 units that can run in parallel.

## Build

```
export PATH=$HOME/.elan/bin:$PATH   # elan installs Lean here
lake build                          # builds everything, including the axiom audit
scripts/check.sh                    # what must pass before every commit
```

`scripts/check.sh` does five things: checks the generated text layer is current, greps for banned tokens,
checks `opaque` is used only in the core, checks every chapter file is imported by `Audit.lean`, and runs
`lake build`. The build ends with `KoreaConstitution/Audit.lean`, which walks every constant under
`KoreaConstitution` and fails the build if any depends on an axiom other than `propext`, `Quot.sound` or
`Classical.choice` (so `sorry`, `native_decide` and any added axiom fail even if they slip past grep).

## Layout

| Path | What | Who edits |
|---|---|---|
| `source/constitution.txt` | official text from law.go.kr (lsiSeq=61603), cleaned | core owner only |
| `source/lsInfoR_61603.html` | raw page the text was cut from | nobody |
| `source/classification.csv` | class of each of the 130 articles | core owner only |
| `scripts/gen_text.py` | generates `KoreaConstitution/Text/{Data,Classification,Delegations}.lean` | core owner only |
| `scripts/gen_stubs.py` | generated the chapter stubs once; never overwrites | nobody |
| `KoreaConstitution/Core/*` | shared types | core owner only (see "Core requests") |
| `KoreaConstitution/Text/*` | 전문, every 조·항·호, 장·절·관 titles, classification, 100 delegation sites, checks | generated; `Checks.lean` core owner only |
| `KoreaConstitution/Chapters/<Unit>.lean` | one work unit each | that unit's worker only |
| `KoreaConstitution/Audit.lean` | kernel axiom audit | core owner only |

A worker may split a unit into more files under `KoreaConstitution/Chapters/<Unit>/`; the unit's main file
must import them, so `Audit.lean` still sees them.

## Work units

| Unit file | Scope | Articles | provable / structureOnly / predicateOnly |
|---|---|---:|---|
| `Ch01General` | 제1장 총강, 제1~9조 | 9 | 0 / 3 / 6 |
| `Ch02Rights` | 제2장 국민의 권리와 의무, 제10~39조 | 30 | 4 / 10 / 16 |
| `Ch03Assembly` | 제3장 국회, 제40~65조 | 26 | 13 / 12 / 1 |
| `Ch04Executive` | 제4장 정부, 제66~100조 (제1절 대통령, 제2절 행정부) | 35 | 9 / 24 / 2 |
| `Ch05Courts` | 제5장 법원, 제101~110조 | 10 | 1 / 8 / 1 |
| `Ch06ConstitutionalCourt` | 제6장 헌법재판소, 제111~113조 | 3 | 3 / 0 / 0 |
| `Ch07Elections` | 제7장 선거관리, 제114~116조 | 3 | 1 / 2 / 0 |
| `Ch08LocalAutonomy` | 제8장 지방자치, 제117~118조 | 2 | 0 / 2 / 0 |
| `Ch09Economy` | 제9장 경제, 제119~127조 | 9 | 0 / 1 / 8 |
| `Ch10Amendment` | 제10장 헌법개정, 제128~130조 | 3 | 3 / 0 / 0 |
| `Addenda` | 부칙 제1~6조 | 6 | 3 / 3 / 0 |

Each unit file already has: `workList` (articles and classes, checked against the generated table by
`workList_matches`), an empty `done` list, and a comment block with the original text of every article.
Ch03, Ch04, Ch06 and Ch10 also start with the theorems ported from the prototype.

Suggested grouping when there are fewer agents than units: {Ch06, Ch07, Ch08, Ch10, Addenda} together;
Ch04 is the largest and can be split by 절 (제66~85조 / 제86~100조) into `Chapters/Ch04Executive/` files.

## Imports between units

Units import `KoreaConstitution.Core` and `KoreaConstitution.Text.Checks`. Imports between units are allowed only
along this list, which must stay acyclic. Ask the core owner to add an edge.

- `Ch10Amendment` → `Ch03Assembly` (uses `overrideQuorum`, `expulsionQuorum`, `impeachRule`, `seatCount` and their lemmas)
- `Ch06ConstitutionalCourt` → `Ch03Assembly` (uses `impeachRule`, `impeachPresidentRule`, `impeachOtherRule` for 제65조 ② 소추)

Names another unit imports are frozen. Do not rename or change their meaning:
`Ch03Assembly.generalQuorum`, `generalQuorum_passes`, `overrideQuorum`, `overrideQuorum_passes`,
`expulsionQuorum`, `expulsionQuorum_passes`, `ImpeachTarget`, `impeachRule`, `impeachPresidentRule`,
`impeachOtherRule`, `seatCount`, `seatCount_respects_iff`.

## Shared vocabulary (added after the parallel phase)

- Powers and duties: `Actor` (= `Bearer`; `organ`, `office`, `holder`), `Modality`
  (power, vests, duty, effortDuty, prohibition, immunity, entitlement, guarantee) and `Competence`
  (= `Allocation`) in `Core/Allocation.lean`. Unit aliases such as `Power`, `Provision`, `Duty` are
  abbreviations of `Competence`.
- Delegation-site checks: `Text.SiteKey`, `Text.siteKey`, `Text.sitesOf`, `Text.sitesIn`, `Text.siteCount`
  in `Text/Checks.lean`. Prove `delegationKeys = Text.sitesIn lo hi` with `decide +kernel`.
- Statute mentions that are not delegations are in `Text.statuteMentions` (kinds: legality, bindingLaw,
  exceptionClause, subordination, delegationSource, reference). Do not make a `Delegated` value for them.
- Time: `Within`, `AtLeastAfter`, `NoLaterThanBefore` are decidable in core; `Date.le_iff`, `Date.lt_iff`,
  `CivilDate.toDate`, `BeforeSwitch`/`FromSwitch`/`Handover`, `Renewal.MayServeAgain`, `Term.MayServeAgain`.
- `OpenNorm.promptly r` for "지체없이"; `Restriction.PermittedWith` for article-specific bans on top of 제37조 ②;
  `MilitaryStatus` in `Core/Organs.lean`.
- Reclassification decisions are in `source/reclassification.csv`; `scripts/apply_reclass.py` applies accepted ones.

## Core design choices every unit must follow

1. **References.** Every definition that encodes a rule names its article: a `ref : Ref` field when the type
   has one (`Quorum`, `Term`, `Delegated`, `OpenNorm`, `Right`), and otherwise a doc comment that starts
   with the article, e.g. `/-- 제53조 ⑤: ... -/`. Build refs with `art 53 5`, `art 89 0 16` (호 of an article
   without 항), `addendum 2 1`.
2. **Thresholds.** Write quorums as `Threshold` / `Quorum` / `MotionRule` values, never as a hand-written
   inequality inside a definition. `gt ⟨1,2⟩` is 과반수, `ge ⟨2,3⟩` is 3분의 2 이상, `atLeast k` is "k인 이상".
   For each quorum, prove an `*_passes` lemma that rewrites `Passes` to `Majority`/`TwoThirds`/`OneThird`
   (pattern: `simp [q, Quorum.Passes, Base.of]`), then prove theorems with `simp only [...]; omega`.
3. **Decidable instances in term mode.** Write them with `inferInstanceAs` or a `match` that returns
   instances. Tactic-built instances (`by cases ...; infer_instance`, `by unfold ...`) insert casts that make
   `decide` get stuck.
4. **Concrete checks.** Use `decide` for small examples and `decide +kernel` for large data. Use `#guard` only
   for string checks the kernel cannot reduce (see `Text.quotes`); it is a build-time check, not a theorem.
5. **Time.** Use `Date` (day index), `Span` (days/months/years), `Term`, `Renewal`. Day-only arithmetic can
   use `Date.addDays`. Anything with months or years, or with where a period starts and ends (초일불산입 etc.),
   takes a `Calendar` parameter and proves the statement for every calendar. `Calendar.naive` is only for
   examples.
6. **Delegation to 법률.** A matter the text leaves to 법률 is a `Delegated α` value, where `α` is what the
   statute has to supply and `constraint` is any condition the Constitution itself puts on it (e.g. 제41조 ②
   "200인 이상"). Theorems take `(s : Statute d)` as an argument; never fix a statute value inside a theorem
   statement. `Text.delegationSites` lists all 100 phrase occurrences (filter by `article`) to work from.
7. **Open-textured norms and rights.** Define `OpenNorm` and `Right` values in your own unit, with `text`
   quoted exactly from the article and checked with `#guard Text.quotes n.ref n.text`. Do not state anything
   about `OpenNorm.Holds` except as a hypothesis. If you want to use a 헌재 decision or a doctrine, take an
   `Interpretation n` parameter and cite its `source`. Never add `opaque` (the core already has `Situation`
   and `OpenNorm.Holds`).
8. **Organs and offices.** Use `Organ` and `Office` from the core. If one is missing, file a core request;
   do not create a parallel enum.
9. **Readings.** When the text admits more than one reading (inclusive or exclusive bound, 재적 or 출석 basis,
   whether one period may overlap another), write the chosen reading in the doc comment as `Reading: ...`. If two
   readings are plausible, define both and prove what holds under each.
10. **No legal conclusions without the text.** A theorem may only use the article texts as encoded plus explicit
    hypotheses. Facts about the world (seat counts, dates of real events) appear only in `example`s with a comment
    that they are illustrative.

## What "done" means

An article goes into the unit's `done` list only when all of these hold for its class.

**provable**
- Every number, period, term and procedure step in the article is a definition with its `Ref`.
- At least one theorem per rule-bearing 항 (what the rule implies, or how it relates to another rule).
- For each threshold or period: an `*_passes` (or equivalent) lemma, and `decide` examples just meeting and just
  failing it.

**structureOnly**
- Who holds which power or duty is data (organ or office, what, and on whose proposal or consent), with `Ref`s.
- Every delegation site of the article in `Text.delegationSites` has a matching `Delegated` value, and a
  `decide` check that the count matches the site count for that article.
- Cross-references to other articles are `Ref` values that `Text.refExists` accepts (`decide +kernel`).

**predicateOnly**
- Every open-textured phrase in the article is an `OpenNorm` or `Right` value whose `text` passes
  `#guard Text.quotes`.
- Whatever parts of the article are decidable (e.g. 제37조 ② "법률로써" and the three purposes) are encoded and
  used, like `Restriction.Permitted` in `Core/Rights.lean`.

Every class: `scripts/check.sh` passes.

## Naming

- Namespace: `KoreaConstitution.<Unit>` (already set in each file).
- Definitions: `lowerCamelCase` nouns (`overrideQuorum`, `presidentTerm`, `budgetDeadline`).
- Theorems: `snake_case`, starting with the article for new work: `art54_budget_deadline_before_fiscal_year`.
  The ported theorems keep their names.
- `*_passes` for the lemma that unfolds a quorum; `*_iff` for other unfolding lemmas.
- Comments and docs may be Korean; identifiers are ASCII.

## Banned

`sorry`, `admit`, `axiom`, `native_decide`, `decide +native`, `implemented_by`, `@[extern]`, `unsafe`,
`set_option debug.skipKernelTC`, `opaque` outside `Core/OpenTexture.lean`, editing generated files,
editing another unit's files. Allowed axioms are only `propext`, `Quot.sound` and `Classical.choice`.

## Core requests

The core is frozen during the parallel phase so units do not collide. If you need a change, add a line at the top
of your unit file as `-- CORE-REQUEST: <what and why>` and work around it locally for now (a local definition
in your namespace). The core owner collects requests between rounds.

## Git

Commit only your own unit's files, with a message starting with the unit name (`Ch03Assembly: 제54조 예산 기한`).
Run `scripts/check.sh` first. Do not push, force-push or rewrite history.
