import KoreaConstitution.Chapters.Ch03Assembly
import KoreaConstitution.Chapters.Ch04Executive
import KoreaConstitution.Chapters.Ch06ConstitutionalCourt
import KoreaConstitution.Chapters.Ch10Amendment
/-!
# 조문 사이 정합

정족수 위계, 기한의 동시 만족, 임명 그래프의 비순환, 제71조 승계, 그리고 한 상태에서
두 조문이 양립하지 않는 결과가 나오는지를 본다. 양립하지 않는 경우는 숨기지 않고 정리로 적는다.
-/
namespace KoreaConstitution.Consistency

open KoreaConstitution
open KoreaConstitution.Ch03Assembly
open KoreaConstitution.Ch04Executive
open KoreaConstitution.Ch06ConstitutionalCourt
open KoreaConstitution.Ch10Amendment

/-! ## 정족수 위계 -/

/-- 재적 과반 찬성은, 표결이 잘 형성되면 제49조 일반 의결도 통과한다. -/
theorem seatedMajority_implies_general (v : Vote) (hw : v.WellFormed) (h : Majority v.yes v.seated) :
    generalQuorum.Passes v := by
  rw [generalQuorum_passes]
  rcases hw with ⟨hyes, hpresent⟩
  refine ⟨?_, ?_⟩
  · simp only [Majority] at *; omega
  · simp only [Majority] at *; omega

/-- 재적 3분의 2 이상 찬성은 재적이 0이 아니면 일반 의결을 통과한다. -/
theorem seatedTwoThirds_implies_general (v : Vote) (hw : v.WellFormed) (hs : 0 < v.seated)
    (h : TwoThirds v.yes v.seated) : generalQuorum.Passes v :=
  seatedMajority_implies_general v hw (twoThirds_majority hs h)

theorem expulsion_implies_general (v : Vote) (hw : v.WellFormed) (hs : 0 < v.seated)
    (h : expulsionQuorum.Passes v) : generalQuorum.Passes v :=
  art64_expulsion_implies_general v hw hs h

theorem impeach_president_implies_general (s : Nat) (v : Vote) (hw : v.WellFormed) (hs : 0 < v.seated)
    (h : (impeachRule .president).Passes s v) : generalQuorum.Passes v := by
  rw [impeach_president_passes] at h
  exact seatedTwoThirds_implies_general v hw hs h.2

theorem impeach_other_implies_general (s : Nat) (v : Vote) (hw : v.WellFormed)
    (h : (impeachRule .other).Passes s v) : generalQuorum.Passes v := by
  rw [impeach_other_passes] at h
  exact seatedMajority_implies_general v hw h.2

theorem dismissal_vote_implies_general (s : Nat) (v : Vote) (hw : v.WellFormed)
    (h : dismissalRule.Passes s v) : generalQuorum.Passes v :=
  impeach_other_implies_general s v hw ((dismissal_eq_impeach_other s v).mp h)

theorem martial_lift_implies_general (v : Vote) (hw : v.WellFormed)
    (h : martialLawLiftQuorum.Passes v) : generalQuorum.Passes v := by
  rw [martialLawLiftQuorum_passes] at h
  exact seatedMajority_implies_general v hw h

/-- 개헌 의결은 재의결을 통과하고, 재의결은 일반 의결을 통과한다. -/
theorem amendment_implies_general (v : Vote) (hw : v.WellFormed) (hs : 0 < v.seated)
    (h : assemblyQuorum.Passes v) : generalQuorum.Passes v :=
  override_implies_general v (amendment_vote_implies_override v hw hs h)

theorem sample_amendment_confirmed : sample.Confirmed ∧ sample.ConfirmedA := by
  decide

/-! ## 기한 -/

/-- 법률안 이송, 공포, 예산 제출, 예산 의결을 한 달력 위에 같이 놓을 수 있다. -/
structure JointTimeline where
  transfer : Date
  promulgate : Date
  budgetSubmit : Date
  budgetPass : Date
  fiscalYear : Date
  deriving DecidableEq, Repr

def sampleTimeline : JointTimeline :=
  { transfer := ⟨0⟩, promulgate := ⟨10⟩, budgetSubmit := ⟨100⟩, budgetPass := ⟨160⟩, fiscalYear := ⟨190⟩ }

theorem sample_timeline_meets_deadlines :
    WithinPromulgationPeriod Calendar.naive sampleTimeline.transfer sampleTimeline.promulgate ∧
      SubmittedInTime Calendar.naive sampleTimeline.budgetSubmit sampleTimeline.fiscalYear ∧
      PassedInTime Calendar.naive sampleTimeline.budgetPass sampleTimeline.fiscalYear := by
  decide

/-- 기간 안의 재의 요구와, 그 뒤의 재의결 정족수는 함께 성립한다. -/
theorem return_then_override_possible :
    ReturnValid Calendar.naive ⟨0⟩ ⟨15⟩ .wholeBill ∧ overrideQuorum.Passes ⟨300, 200, 134⟩ := by
  decide

/-! ## 제71조 승계 -/

theorem succession_unique (s : Statute actingOrderLaw) (able : ActingCandidate → Bool)
    (c₁ c₂ : ActingCandidate) (h1 : actingHolder s able = some c₁) (h2 : actingHolder s able = some c₂) :
    c₁ = c₂ := by
  rw [h1] at h2
  exact Option.some.inj h2

theorem succession_prime_minister_heads (s : Statute actingOrderLaw) :
    (actingOrder s).head? = some .primeMinister := by
  simp [actingOrder]

/-! ## 임명 그래프 -/

/-- 임명·동의·제청의 당사자. 간선은 조문이 말한 방향만 담는다. -/
inductive AppointNode
  | people | assembly | president | primeMinister | stateCouncilMember | ministryHead
  | chiefJustice | supremeJustice | justicesConference | lowerJudge
  | auditChair | auditCommissioner | ccJustice | ccPresident | necMember | necChair
  deriving DecidableEq, Repr

/-- 사람이 뽑거나 동의하는 쪽에서 시작해, 그 다음 직으로 갈수록 순위가 오른다.
    국민은 국회보다 앞이고, 국회는 대통령보다 앞이다. 대통령 결선은 국회가 고른다. -/
def rank : AppointNode → Nat
  | .people => 0
  | .assembly => 1
  | .president => 2
  | .primeMinister | .chiefJustice | .auditChair => 3
  | .stateCouncilMember | .supremeJustice | .justicesConference | .auditCommissioner
  | .ccJustice | .necMember => 4
  | .ministryHead | .lowerJudge | .ccPresident | .necChair => 5

-- REVIEW: #112
structure AppointmentEdge where
  src : AppointNode
  dst : AppointNode
  ref : Ref
  deriving DecidableEq, Repr

def appointmentEdges : List AppointmentEdge := [
  ⟨.people, .president, art 67⟩,
  ⟨.assembly, .president, art 67⟩,
  ⟨.people, .assembly, art 41⟩,
  ⟨.assembly, .primeMinister, art 86⟩,
  ⟨.president, .primeMinister, art 86⟩,
  ⟨.primeMinister, .stateCouncilMember, art 87⟩,
  ⟨.president, .stateCouncilMember, art 87⟩,
  ⟨.primeMinister, .ministryHead, art 94⟩,
  ⟨.stateCouncilMember, .ministryHead, art 94⟩,
  ⟨.president, .ministryHead, art 94⟩,
  ⟨.assembly, .chiefJustice, art 104⟩,
  ⟨.president, .chiefJustice, art 104⟩,
  ⟨.chiefJustice, .supremeJustice, art 104⟩,
  ⟨.assembly, .supremeJustice, art 104⟩,
  ⟨.president, .supremeJustice, art 104⟩,
  ⟨.chiefJustice, .lowerJudge, art 104⟩,
  ⟨.justicesConference, .lowerJudge, art 104⟩,
  ⟨.president, .lowerJudge, art 104⟩,
  ⟨.assembly, .auditChair, art 98⟩,
  ⟨.president, .auditChair, art 98⟩,
  ⟨.auditChair, .auditCommissioner, art 98⟩,
  ⟨.president, .auditCommissioner, art 98⟩,
  ⟨.president, .ccJustice, art 111⟩,
  ⟨.assembly, .ccJustice, art 111⟩,
  ⟨.chiefJustice, .ccJustice, art 111⟩,
  ⟨.president, .ccPresident, art 111⟩,
  ⟨.assembly, .ccPresident, art 111⟩,
  ⟨.ccJustice, .ccPresident, art 111⟩,
  ⟨.president, .necMember, art 114⟩,
  ⟨.assembly, .necMember, art 114⟩,
  ⟨.chiefJustice, .necMember, art 114⟩,
  ⟨.necMember, .necChair, art 114⟩]

def Precedes (a b : AppointNode) : Bool :=
  appointmentEdges.any fun e => e.src == a && e.dst == b

theorem appointment_edges_increase_rank :
    appointmentEdges.all (fun e => decide (rank e.src < rank e.dst)) = true := by
  decide

theorem precedes_increases_rank (a b : AppointNode) (h : Precedes a b = true) : rank a < rank b := by
  have hAll := appointment_edges_increase_rank
  simp only [List.all_eq_true, decide_eq_true_eq] at hAll
  simp only [Precedes, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, hab⟩ := h
  obtain ⟨hs, hd⟩ := hab
  exact hs ▸ hd ▸ hAll e he

inductive Path : AppointNode → AppointNode → Prop where
  | edge {a b : AppointNode} : Precedes a b = true → Path a b
  | cons {a b c : AppointNode} : Precedes a b = true → Path b c → Path a c

theorem path_increases (a c : AppointNode) (p : Path a c) : rank a < rank c := by
  induction p with
  | edge h => exact precedes_increases_rank _ _ h
  | cons h _ ih =>
    have h1 := precedes_increases_rank _ _ h
    omega

theorem appointment_graph_acyclic (a : AppointNode) : ¬ Path a a := by
  intro p
  have := path_increases a a p
  omega

theorem appointment_no_two_cycle (a b : AppointNode) (h : Precedes a b = true)
    (h2 : Precedes b a = true) : False := by
  have h1 := precedes_increases_rank a b h
  have h3 := precedes_increases_rank b a h2
  omega

/-! ## 제65조와 제113조 -/

/-- 재판관 9인 가운데 직무가 정지된 인원과, 남은 재판관의 찬성 수.
    이 구조는 "정지는 재판 의결에도 미친다"는 읽기다. 정지된 재판관도 의결할 수 있다는 읽기는 여기 없다. -/
-- REVIEW: #111
structure ImpeachmentBench where
  suspended : Nat
  yes : Nat
  deriving DecidableEq, Repr

def ImpeachmentBench.seated (b : ImpeachmentBench) : Nat := 9 - b.suspended

def ImpeachmentBench.Reading (b : ImpeachmentBench) : Prop :=
  b.suspended ≤ 9 ∧ b.yes ≤ b.seated

instance (b : ImpeachmentBench) : Decidable b.Reading := by
  unfold ImpeachmentBench.Reading ImpeachmentBench.seated
  infer_instance

-- REVIEW: #111
theorem four_suspended_justices_cannot_be_removed (b : ImpeachmentBench) (h : b.Reading)
    (hs : 4 ≤ b.suspended) :
    ¬ upholdQuorum.Passes ⟨b.seated, b.seated, b.yes⟩ := by
  have hw : Vote.WellFormed ⟨b.seated, b.seated, b.yes⟩ := ⟨h.2, Nat.le_refl _⟩
  have hseat : b.seated ≤ 5 := by
    unfold ImpeachmentBench.seated
    omega
  exact five_sitting_impossible ⟨b.seated, b.seated, b.yes⟩ hw hseat

theorem three_suspended_seated : (⟨3, 6⟩ : ImpeachmentBench).seated = 6 := rfl

theorem three_suspended_can_be_removed :
    (⟨3, 6⟩ : ImpeachmentBench).Reading ∧ upholdQuorum.Passes ⟨6, 6, 6⟩ := by
  decide

theorem assembly_can_impeach_other_bloc : (impeachRule .other).Passes 150 ⟨300, 300, 151⟩ := by
  decide

/-- 국회는 재판관이 아닌 공직자 정족수로 소추할 수 있고, 그 결과 남은 5인으로는 제113조 인용을 할 수 없다. -/
theorem impeachment_stages_diverge :
    (impeachRule .other).Passes 150 ⟨300, 300, 151⟩ ∧ ¬ upholdQuorum.Passes ⟨5, 5, 5⟩ := by
  decide

/-! ## 제59조와 제76조 -/

/-- 긴급명령이 제59조의 "법률"에 들어가는지는 문언이 정하지 않는다. 두 읽기를 적고, 모순이라고 증명하지는 않는다.
    토론 #113. -/
inductive EmergencyTaxReading | orderCountsAsStatute | orderIsNotStatute
  deriving DecidableEq, Repr

inductive TaxSetter | statute | emergencyOrder
  deriving DecidableEq, Repr

def TaxSetter.Allowed : EmergencyTaxReading → TaxSetter → Bool
  | .orderCountsAsStatute, _ => true
  | .orderIsNotStatute, .statute => true
  | .orderIsNotStatute, .emergencyOrder => false

theorem tax_order_blocked_if_not_statute :
    TaxSetter.Allowed .orderIsNotStatute .emergencyOrder = false := rfl

theorem tax_order_allowed_if_counts :
    TaxSetter.Allowed .orderCountsAsStatute .emergencyOrder = true := rfl

end KoreaConstitution.Consistency
