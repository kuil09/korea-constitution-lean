import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
import KoreaConstitution.Chapters.Ch01General
import KoreaConstitution.Chapters.Ch02Rights
import KoreaConstitution.Chapters.Ch03Assembly
import KoreaConstitution.Chapters.Ch04Executive
import KoreaConstitution.Chapters.Ch05Courts
import KoreaConstitution.Chapters.Ch06ConstitutionalCourt
import KoreaConstitution.Chapters.Ch07Elections
import KoreaConstitution.Chapters.Ch08LocalAutonomy
import KoreaConstitution.Chapters.Ch09Economy
import KoreaConstitution.Chapters.Ch10Amendment
import KoreaConstitution.Chapters.Addenda
import KoreaConstitution.Consistency
import KoreaConstitution.Conditional
import Lean
import KoreaConstitution.Interface.Procedures
/-!
# 공리 감사

`KoreaConstitution` 이름공간의 모든 상수가 Lean 표준 공리(propext, Quot.sound, Classical.choice)에만
기대는지 확인한다. 하나라도 다른 공리(sorryAx, Lean.ofReduceBool 등)에 기대면 빌드가 실패한다.
-/
open Lean Elab Command

elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, _) in env.constants.toList do
    if (`KoreaConstitution).isPrefixOf n && !n.isInternal then
      checked := checked + 1
      let axs ← collectAxioms n
      for a in axs do
        if !allowed.contains a then bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"axiom audit ok: {checked} constants, only standard axioms"
  else
    throwError m!"axiom audit failed: {bad.toList}"

#audit_axioms
