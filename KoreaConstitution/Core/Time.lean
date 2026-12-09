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

@[simp] theorem Date.le_iff (a b : Date) : a ≤ b ↔ a.day ≤ b.day := Iff.rfl
@[simp] theorem Date.lt_iff (a b : Date) : a < b ↔ a.day < b.day := Iff.rfl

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
-- REVIEW: #83
structure Calendar where
  /-- 기산일 d 에 기간 s 를 더한 만료일 -/
  add : Date → Span → Date
  /-- 일 단위 기간은 그냥 더한다 -/
  add_days : ∀ d n, add d (.days n) = d.addDays n
  /-- 기간을 더하면 뒤로 가지 않는다 -/
  mono : ∀ d s, d ≤ add d s

/-- 가장 단순한 달력: 일은 그대로, 1월 = 30일, 1년 = 365일. 예시와 테스트용이며 법적 계산이 아니다. -/
-- REVIEW: #83
def Calendar.naive : Calendar where
  add d s := match s with
    | .days n => d.addDays n
    | .months n => d.addDays (30 * n)
    | .years n => d.addDays (365 * n)
  add_days _ _ := rfl
  mono d s := by cases s <;> exact Nat.le_add_right _ _

/-- "기산일부터 s 이내": anchor ≤ t ≤ anchor + s -/
-- REVIEW: #44
def Within (cal : Calendar) (anchor : Date) (s : Span) (t : Date) : Prop :=
  anchor ≤ t ∧ t ≤ cal.add anchor s

/-- "s 이상의 기간": start 부터 stop 까지가 s 이상 -/
-- REVIEW: #44
def AtLeastAfter (cal : Calendar) (start : Date) (s : Span) (stop : Date) : Prop :=
  cal.add start s ≤ stop

/-- "기준일 s 전까지": t + s ≤ deadline -/
-- REVIEW: #44
def NoLaterThanBefore (cal : Calendar) (t : Date) (s : Span) (deadline : Date) : Prop :=
  cal.add t s ≤ deadline

instance decWithin (cal : Calendar) (a : Date) (s : Span) (t : Date) : Decidable (Within cal a s t) :=
  inferInstanceAs (Decidable (a ≤ t ∧ t ≤ cal.add a s))
instance decAtLeastAfter (cal : Calendar) (start : Date) (s : Span) (stop : Date) :
    Decidable (AtLeastAfter cal start s stop) :=
  inferInstanceAs (Decidable (cal.add start s ≤ stop))
instance decNoLaterThanBefore (cal : Calendar) (t : Date) (s : Span) (d : Date) :
    Decidable (NoLaterThanBefore cal t s d) :=
  inferInstanceAs (Decidable (cal.add t s ≤ d))

/-- 일 단위 기간이면 달력과 상관없이 산술로 판정된다. -/
theorem within_days_iff (cal : Calendar) (a t : Date) (n : Nat) :
    Within cal a (.days n) t ↔ a.day ≤ t.day ∧ t.day ≤ a.day + n := by
  simp [Within, cal.add_days, Date.addDays]

/-- 그레고리력 달력 날짜. 법적 기간 계산이 아니라 날짜를 일수로 옮기는 산술만 한다. -/
structure CivilDate where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 0000년 3월 1일부터 센 일수로 바꾼다 (days-from-civil, 역산 그레고리력). 월·일 범위는 검사하지 않는다. -/
def CivilDate.toDate (c : CivilDate) : Date :=
  let y := if c.month ≤ 2 then c.year - 1 else c.year
  let era := y / 400
  let yoe := y - era * 400
  let mp := (c.month + 9) % 12
  let doy := (153 * mp + 2) / 5 + c.day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  ⟨era * 146097 + doe⟩

-- 산술 점검: 1988년은 윤년이라 2월 28일과 3월 1일 사이가 2일, 1987년 10월 29일부터 1988년 2월 25일까지 119일.
example : (CivilDate.toDate ⟨1988, 3, 1⟩).day - (CivilDate.toDate ⟨1988, 2, 28⟩).day = 2 := by decide
example : (CivilDate.toDate ⟨1987, 3, 1⟩).day - (CivilDate.toDate ⟨1987, 2, 28⟩).day = 1 := by decide
example : (CivilDate.toDate ⟨1988, 2, 25⟩).day - (CivilDate.toDate ⟨1987, 10, 29⟩).day = 119 := by decide

/-- 교체일 s 앞: 종전 주체가 직무를 행한다 (s 전일까지) -/
def BeforeSwitch (s t : Date) : Prop := t < s
/-- 교체일 s 부터: 새 주체가 직무를 행한다 -/
def FromSwitch (s t : Date) : Prop := s ≤ t

instance decBeforeSwitch (s t : Date) : Decidable (BeforeSwitch s t) := inferInstanceAs (Decidable (t < s))
instance decFromSwitch (s t : Date) : Decidable (FromSwitch s t) := inferInstanceAs (Decidable (s ≤ t))

/-- 어느 날이든 종전 주체와 새 주체 가운데 정확히 하나만 직무를 행한다 -/
theorem switch_exclusive (s t : Date) : BeforeSwitch s t ↔ ¬ FromSwitch s t := by
  simp only [BeforeSwitch, FromSwitch, Date.lt_iff, Date.le_iff]; omega

/-- 인계: 교체일 전에는 outgoing, 교체일부터는 incoming 이 직무를 행한다 (부칙 제3조 ②, 제4조 ①, 제6조) -/
structure Handover (α : Type) where
  switch : Date
  outgoing : α
  incoming : α
  ref : Ref
  deriving Repr

def Handover.actor {α : Type} (h : Handover α) (t : Date) : α :=
  if t < h.switch then h.outgoing else h.incoming

theorem Handover.actor_before {α : Type} (h : Handover α) (t : Date) (ht : BeforeSwitch h.switch t) :
    h.actor t = h.outgoing := by
  simp [Handover.actor, BeforeSwitch] at *; omega

theorem Handover.actor_from {α : Type} (h : Handover α) (t : Date) (ht : FromSwitch h.switch t) :
    h.actor t = h.incoming := by
  simp only [Handover.actor, FromSwitch, Date.le_iff, Date.lt_iff] at *
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega)]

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

/-- 임기 규칙에 따라 이미 n 번 맡은 사람이 한 번 더 맡을 수 있는가 (제70조, 제98조, 제105조, 제112조) -/
def Renewal.MayServeAgain (r : Renewal) (n : Nat) : Prop :=
  match r.maxTerms with
  | some m => n + 1 ≤ m
  | Option.none => True

instance Renewal.decMayServeAgain : (r : Renewal) → (n : Nat) → Decidable (r.MayServeAgain n)
  | .none, n => inferInstanceAs (Decidable (n + 1 ≤ 1))
  | .once, n => inferInstanceAs (Decidable (n + 1 ≤ 2))
  | .unlimited, _ => instDecidableTrue
  | .unspecified, _ => instDecidableTrue

@[simp] theorem Renewal.mayServeAgain_none (n : Nat) : Renewal.none.MayServeAgain n ↔ n = 0 := by
  simp only [Renewal.MayServeAgain, Renewal.maxTerms]; omega
@[simp] theorem Renewal.mayServeAgain_once (n : Nat) : Renewal.once.MayServeAgain n ↔ n ≤ 1 := by
  simp only [Renewal.MayServeAgain, Renewal.maxTerms]; omega
@[simp] theorem Renewal.mayServeAgain_unlimited (n : Nat) : Renewal.unlimited.MayServeAgain n := by
  simp [Renewal.MayServeAgain, Renewal.maxTerms]
@[simp] theorem Renewal.mayServeAgain_unspecified (n : Nat) : Renewal.unspecified.MayServeAgain n := by
  simp [Renewal.MayServeAgain, Renewal.maxTerms]

/-- 임기 값에 대한 같은 규칙 -/
def Term.MayServeAgain (t : Term) (n : Nat) : Prop := t.renewal.MayServeAgain n

instance Term.decMayServeAgain (t : Term) (n : Nat) : Decidable (t.MayServeAgain n) :=
  Renewal.decMayServeAgain t.renewal n

@[simp] theorem Term.mayServeAgain_iff (t : Term) (n : Nat) : t.MayServeAgain n ↔ t.renewal.MayServeAgain n := Iff.rfl

end KoreaConstitution
