import KoreaConstitution.Core.Refs
/-!
# 비율과 정족수 문턱

"과반수", "3분의 2 이상", "3분의 1 이상" 같은 문턱을 하나의 타입 `Threshold`로 표현한다.
나눗셈 없이 곱셈 비교로 정의해서 `omega`가 그대로 다룰 수 있다.

* `gt ⟨a, b⟩`: x/n > a/b ⇔ a·n < b·x  ("과반수"는 `gt ⟨1, 2⟩`)
* `ge ⟨a, b⟩`: x/n ≥ a/b ⇔ a·n ≤ b·x  ("3분의 2 이상"은 `ge ⟨2, 3⟩`)
* `atLeast k`: x ≥ k (재판관 "6인 이상"처럼 절대 수)
-/
namespace KoreaConstitution

/-- 분수 a/b. 분모 0은 쓰지 않는다 (정리에서 필요하면 가정으로 둔다). -/
structure Fraction where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 정족수 문턱 -/
inductive Threshold
  /-- 비율 초과 -/
  | gt (f : Fraction)
  /-- 비율 이상 -/
  | ge (f : Fraction)
  /-- 절대 수 이상 -/
  | atLeast (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- x 가 n 에 대해 문턱을 넘는가 -/
def Threshold.Holds : Threshold → Nat → Nat → Prop
  | .gt f, x, n => f.num * n < f.den * x
  | .ge f, x, n => f.num * n ≤ f.den * x
  | .atLeast k, x, _ => k ≤ x

instance Threshold.decHolds : (t : Threshold) → (x n : Nat) → Decidable (t.Holds x n)
  | .gt f, x, n => inferInstanceAs (Decidable (f.num * n < f.den * x))
  | .ge f, x, n => inferInstanceAs (Decidable (f.num * n ≤ f.den * x))
  | .atLeast k, x, _ => inferInstanceAs (Decidable (k ≤ x))

namespace Threshold
/-- 과반수 -/
-- REVIEW: #43
def majority : Threshold := .gt ⟨1, 2⟩
/-- 3분의 2 이상 -/
-- REVIEW: #43
def twoThirds : Threshold := .ge ⟨2, 3⟩
/-- 3분의 1 이상 -/
def oneThird : Threshold := .ge ⟨1, 3⟩
/-- 4분의 1 이상 (제47조 ① 임시회 집회 요구) -/
def oneQuarter : Threshold := .ge ⟨1, 4⟩
end Threshold

/-- 과반수: n < 2x -/
abbrev Majority (x n : Nat) : Prop := n < 2 * x
/-- 3분의 2 이상: 2n ≤ 3x -/
abbrev TwoThirds (x n : Nat) : Prop := 2 * n ≤ 3 * x
/-- 3분의 1 이상: n ≤ 3x -/
abbrev OneThird (x n : Nat) : Prop := n ≤ 3 * x
/-- 4분의 1 이상: n ≤ 4x -/
abbrev OneQuarter (x n : Nat) : Prop := n ≤ 4 * x

@[simp] theorem Threshold.majority_holds (x n : Nat) : majority.Holds x n ↔ Majority x n := by
  simp only [majority, Holds, Majority]; omega
@[simp] theorem Threshold.twoThirds_holds (x n : Nat) : twoThirds.Holds x n ↔ TwoThirds x n := by
  simp only [twoThirds, Holds, TwoThirds]
@[simp] theorem Threshold.oneThird_holds (x n : Nat) : oneThird.Holds x n ↔ OneThird x n := by
  simp only [oneThird, Holds, OneThird]; omega
@[simp] theorem Threshold.oneQuarter_holds (x n : Nat) : oneQuarter.Holds x n ↔ OneQuarter x n := by
  simp only [oneQuarter, Holds, OneQuarter]; omega
@[simp] theorem Threshold.atLeast_holds (k x n : Nat) : (atLeast k).Holds x n ↔ k ≤ x := Iff.rfl

/-- 3분의 2 이상이면 (n > 0 일 때) 과반수 -/
theorem twoThirds_majority {x n : Nat} (hn : 0 < n) (h : TwoThirds x n) : Majority x n := by
  simp only [TwoThirds, Majority] at *; omega

/-- 과반수면 3분의 1 이상 -/
theorem majority_oneThird {x n : Nat} (h : Majority x n) : OneThird x n := by
  simp only [Majority, OneThird] at *; omega

end KoreaConstitution
