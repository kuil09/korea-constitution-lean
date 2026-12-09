import KoreaConstitution.Core.Fraction
/-!
# 표결과 정족수

`Vote`는 합의체 표결 한 건(재적·출석·찬성), `Ballot`은 국민투표·선거 한 건(선거권자·투표자·찬성).
`Quorum`은 "재적 X의 출석과 출석 Y의 찬성" 같은 조합을 데이터로 적는다.
조문별 정족수는 장 파일에서 `Quorum` 값으로 정의하고, 정리는 `Quorum.Passes`를 펼쳐 `omega`로 증명한다.
-/
namespace KoreaConstitution

/-- 합의체 표결 한 건 -/
structure Vote where
  /-- 재적 -/
  seated : Nat
  /-- 출석 -/
  present : Nat
  /-- 찬성 -/
  yes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 사실관계 제약: 찬성 ≤ 출석 ≤ 재적 -/
abbrev Vote.WellFormed (v : Vote) : Prop := v.yes ≤ v.present ∧ v.present ≤ v.seated

/-- 국민투표·선거 한 건 -/
structure Ballot where
  /-- 선거권자 총수 -/
  eligible : Nat
  /-- 투표자 수 -/
  turnout : Nat
  /-- 찬성(또는 득표) 수 -/
  yes : Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Ballot.WellFormed (b : Ballot) : Prop := b.yes ≤ b.turnout ∧ b.turnout ≤ b.eligible

/-- 찬성 문턱의 분모 -/
-- REVIEW: #45
inductive Base
  /-- 재적 기준 ("재적의원 3분의 2 이상의 찬성") -/
  | seated
  /-- 출석 기준 ("출석의원 과반수의 찬성") -/
  | present
  deriving DecidableEq, Repr, Inhabited

def Base.of : Base → Vote → Nat
  | .seated, v => v.seated
  | .present, v => v.present

/-- 의결 정족수. `attendance`는 재적 대비 출석 문턱(없으면 출석 요건 없음). -/
structure Quorum where
  attendance : Option Threshold
  approval : Threshold
  base : Base
  /-- 근거 조문 -/
  ref : Ref
  deriving DecidableEq, Repr, Inhabited

/-- 출석 요건 (없으면 참) -/
def AttendanceOk : Option Threshold → Vote → Prop
  | none, _ => True
  | some t, v => t.Holds v.present v.seated

instance decAttendanceOk : (a : Option Threshold) → (v : Vote) → Decidable (AttendanceOk a v)
  | none, _ => instDecidableTrue
  | some t, v => Threshold.decHolds t v.present v.seated

@[simp] theorem attendanceOk_none (v : Vote) : AttendanceOk none v ↔ True := Iff.rfl
@[simp] theorem attendanceOk_some (t : Threshold) (v : Vote) :
    AttendanceOk (some t) v ↔ t.Holds v.present v.seated := Iff.rfl

/-- 표결이 정족수를 채우는가 -/
def Quorum.Passes (q : Quorum) (v : Vote) : Prop :=
  AttendanceOk q.attendance v ∧ q.approval.Holds v.yes (q.base.of v)

instance (q : Quorum) (v : Vote) : Decidable (q.Passes v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 발의 정족수 + 의결 정족수 (해임건의·탄핵소추·헌법개정 발의 등) -/
structure MotionRule where
  /-- 발의에 필요한 문턱 (재적 기준) -/
  motion : Threshold
  /-- 의결 정족수 -/
  resolution : Quorum
  deriving DecidableEq, Repr, Inhabited

/-- 발의 의원 수와 표결이 규칙을 채우는가 -/
def MotionRule.Passes (r : MotionRule) (sponsors : Nat) (v : Vote) : Prop :=
  r.motion.Holds sponsors v.seated ∧ r.resolution.Passes v

instance (r : MotionRule) (s : Nat) (v : Vote) : Decidable (r.Passes s v) :=
  inferInstanceAs (Decidable (_ ∧ _))

end KoreaConstitution
