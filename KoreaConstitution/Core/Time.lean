import KoreaConstitution.Core.Refs
/-!
# 시간: 날짜, 기간, 임기, 기한

설계:
* `Date`는 어떤 기준일부터 센 일수(`Nat`)다. 달력 날짜와의 변환은 헌법이 정하지 않으므로 넣지 않는다.
* 헌법의 기간은 일·월·년 단위가 섞여 있다(`Span`). "일" 단위는 `Date.addDays`로 바로 계산되지만
  "월"·"년"과 기간의 시작·만료 규칙(초일불산입 등)은 민법 제157조 이하 같은 법률 계층의 일이다.
  그래서 그런 계산은 매개변수 `Calendar`를 받는다. `Calendar`의 필드는 공리가 아니라 구조의 필드라서,
  정리는 "모든 달력에 대해" 성립하는 것만 증명된다.
* 헌법 문구 "N일 이내", "N일 이상", "N일 전까지" 등은 `Within`, `AtLeastAfter`, `NoLaterThanBefore`로 적는다.
  경계 포함 여부는 해석이 필요하므로 각 정의의 주석에 적은 읽기를 따르고, 다른 읽기가 필요하면 별도 정의를 만든다.
-/
namespace KoreaConstitution

/-- 기준일부터 센 일수 -/
structure Date where
  day : Nat
  deriving DecidableEq, Repr, Inhabited

instance : LE Date := ⟨fun a b => a.day ≤ b.day⟩
instance : LT Date := ⟨fun a b => a.day < b.day⟩
instance (a b : Date) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.day ≤ b.day))
instance (a b : Date) : Decidable (a < b) := inferInstanceAs (Decidable (a.day < b.day))

def Date.addDays (d : Date) (n : Nat) : Date := ⟨d.day + n⟩
/-- a 부터 b 까지 지난 일수 (b < a 면 0) -/
def Date.daysSince (b a : Date) : Nat := b.day - a.day

/-- 헌법에 나오는 기간 단위 -/
inductive Span
  | days (n : Nat)
  | months (n : Nat)
  | years (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- 기간 계산 규칙. 법률 계층(민법 기간 규정 등)이 채운다. 필드에 대한 가정은 `mono` 하나뿐이다. -/
structure Calendar where
  /-- 기산일 d 에 기간 s 를 더한 만료일 -/
  add : Date → Span → Date
  /-- 일 단위 기간은 그냥 더한다 -/
  add_days : ∀ d n, add d (.days n) = d.addDays n
  /-- 기간을 더하면 뒤로 가지 않는다 -/
  mono : ∀ d s, d ≤ add d s

/-- 가장 단순한 달력: 일은 그대로, 1월 = 30일, 1년 = 365일. 예시와 테스트용이며 법적 계산이 아니다. -/
def Calendar.naive : Calendar where
  add d s := match s with
    | .days n => d.addDays n
    | .months n => d.addDays (30 * n)
    | .years n => d.addDays (365 * n)
  add_days _ _ := rfl
  mono d s := by cases s <;> exact Nat.le_add_right _ _

/-- "기산일부터 s 이내": anchor ≤ t ≤ anchor + s -/
def Within (cal : Calendar) (anchor : Date) (s : Span) (t : Date) : Prop :=
  anchor ≤ t ∧ t ≤ cal.add anchor s

/-- "s 이상의 기간": start 부터 stop 까지가 s 이상 -/
def AtLeastAfter (cal : Calendar) (start : Date) (s : Span) (stop : Date) : Prop :=
  cal.add start s ≤ stop

/-- "기준일 s 전까지": t + s ≤ deadline -/
def NoLaterThanBefore (cal : Calendar) (t : Date) (s : Span) (deadline : Date) : Prop :=
  cal.add t s ≤ deadline

/-- 연임·중임 규칙 -/
inductive Renewal
  /-- "중임할 수 없다" -/
  | none
  /-- "1차에 한하여 중임할 수 있다" -/
  | once
  /-- "연임할 수 있다" (횟수 제한 없음) -/
  | unlimited
  /-- 헌법이 정하지 않음 -/
  | unspecified
  deriving DecidableEq, Repr, Inhabited

/-- 임기 -/
structure Term where
  length : Span
  renewal : Renewal
  ref : Ref
  deriving DecidableEq, Repr, Inhabited

/-- 연임 횟수 한도: 처음 임기 포함 최대 몇 번 맡을 수 있나 (`none`이면 한도 없음 또는 미정) -/
def Renewal.maxTerms : Renewal → Option Nat
  | .none => some 1
  | .once => some 2
  | .unlimited => Option.none
  | .unspecified => Option.none

end KoreaConstitution
