import KoreaConstitution.Chapters.Ch04Executive.Common
/-!
# 제4장 제1절 대통령 (1): 제66조~제71조
-/
namespace KoreaConstitution.Ch04Executive

open KoreaConstitution

/-! ## 제66조 [술어] 국가원수, 책무, 행정권 -/

/-- 제66조 ① 국가의 원수 -/
-- REVIEW: #5
def headOfState : OpenNorm :=
  { ref := art 66 1, name := "국가의 원수", text := "대통령은 국가의 원수이며" }
/-- 제66조 ① 외국에 대한 국가 대표 -/
-- REVIEW: #5
def representsState : OpenNorm :=
  { ref := art 66 1, name := "외국에 대하여 국가를 대표", text := "외국에 대하여 국가를 대표한다" }
/-- 제66조 ② 수호 책무 -/
-- REVIEW: #5
def guardianDuty : OpenNorm :=
  { ref := art 66 2, name := "국가의 독립ㆍ영토의 보전ㆍ국가의 계속성과 헌법을 수호할 책무",
    text := "국가의 독립ㆍ영토의 보전ㆍ국가의 계속성과 헌법을 수호할 책무를 진다" }
/-- 제66조 ③ 평화적 통일 의무 -/
-- REVIEW: #5
def unificationDuty : OpenNorm :=
  { ref := art 66 3, name := "평화적 통일을 위한 성실한 의무",
    text := "조국의 평화적 통일을 위한 성실한 의무를 진다" }
/-- 제66조 ④ 행정권의 귀속 -/
-- REVIEW: #5
def executivePowerNorm : OpenNorm :=
  { ref := art 66 4, name := "행정권", text := "행정권은 대통령을 수반으로 하는 정부에 속한다" }

def art66Norms : List OpenNorm := [headOfState, representsState, guardianDuty, unificationDuty, executivePowerNorm]

#guard art66Norms.all (fun n => Text.quotes n.ref n.text)

/-- 제66조 ④ 판정 가능한 부분: 행정권이 속하는 기관과 그 수반 -/
structure ExecutiveVesting where
  ref : Ref
  vestedIn : Organ
  head : Office
  deriving DecidableEq, Repr

def executiveVesting : ExecutiveVesting := { ref := art 66 4, vestedIn := .government, head := .president }

/-- 제66조 ④: 행정권은 정부에 속하고 그 수반은 대통령이다. -/
theorem art66_executive_power_in_government :
    executiveVesting.vestedIn = .government ∧ executiveVesting.head = .president := ⟨rfl, rfl⟩

/-- 제66조의 책무(②③)는 대통령에게 지워진 의무다 (데이터). -/
def art66Duties : List Power := [
  { ref := art 66 2, holder := .office .president, what := "국가의 독립ㆍ영토의 보전ㆍ국가의 계속성과 헌법을 수호", modality := .duty },
  { ref := art 66 3, holder := .office .president, what := "조국의 평화적 통일을 위한 성실한 의무", modality := .duty }]

theorem art66_duties_are_mandatory : art66Duties.all (·.mandatory) = true := by decide

/-! ## 제67조 [증명] 대통령 선거 -/

/-- 제67조 ① 선거 원칙 -/
inductive ElectionPrinciple | universal | equal | direct | secret
  deriving DecidableEq, Repr, Inhabited

/-- 제67조 ① 대통령 선거의 원칙: 보통ㆍ평등ㆍ직접ㆍ비밀 -/
def presidentialPrinciples : List ElectionPrinciple := [.universal, .equal, .direct, .secret]

/-- 제67조 ① 선거 방식 한 건 (각 원칙을 따르는지) -/
structure ElectionMethod where
  follows : ElectionPrinciple → Bool

/-- 제67조 ①: 네 원칙을 모두 따르는 선거 -/
def ElectionMethod.Valid (m : ElectionMethod) : Prop := presidentialPrinciples.all m.follows = true

instance (m : ElectionMethod) : Decidable m.Valid := inferInstanceAs (Decidable (_ = _))

/-- 제67조 ①: 간접선거(직접 원칙 위반)는 허용되지 않는다. -/
theorem art67_indirect_election_invalid (m : ElectionMethod) (h : m.follows .direct = false) : ¬ m.Valid := by
  intro hv
  simp [ElectionMethod.Valid, presidentialPrinciples, h] at hv

/-! ### 제67조 ② 최고득표자 동수, ③ 단독후보 -/

/-- 후보별 득표 (목록 위치가 후보 번호). 위치 밖은 0표. -/
abbrev Tally := List Nat

/-- 후보 i 가 최고득표자인가 (동수 포함) -/
def TopScore (v : Tally) (i : Nat) : Prop :=
  i < v.length ∧ ∀ j, j < v.length → v.getD j 0 ≤ v.getD i 0

instance (v : Tally) (i : Nat) : Decidable (TopScore v i) := inferInstanceAs (Decidable (_ ∧ _))

/-- 후보 i 가 혼자서 가장 많이 얻었는가 (다른 모든 후보보다 많음).
    Reading: "다수표를 얻은 자"는 상대다수, 동수 없이 가장 많은 표를 얻은 한 사람. -/
-- REVIEW: #64
def SoleLeader (v : Tally) (i : Nat) : Prop :=
  i < v.length ∧ ∀ j, j < v.length → j ≠ i → v.getD j 0 < v.getD i 0

instance (v : Tally) (i : Nat) : Decidable (SoleLeader v i) := inferInstanceAs (Decidable (_ ∧ _))

/-- 제67조 ② "최고득표자가 2인 이상인 때" -/
def TieAtTop (v : Tally) : Prop :=
  ∃ i, i < v.length ∧ ∃ j, j < v.length ∧ (i ≠ j ∧ TopScore v i ∧ TopScore v j)

instance (v : Tally) : Decidable (TieAtTop v) := inferInstanceAs (Decidable (∃ i, i < v.length ∧ _))

/-- 혼자 가장 많이 얻은 후보가 있으면 최고득표자 동수는 없다. -/
theorem art67_sole_leader_no_tie (v : Tally) (i : Nat) (h : SoleLeader v i) : ¬ TieAtTop v := by
  rintro ⟨a, ha, b, hb, hab, ⟨_, hta⟩, ⟨_, htb⟩⟩
  have hi := h.1
  by_cases hai : a = i
  · subst hai
    have h1 := h.2 b hb (Ne.symm hab)
    have h2 := htb a ha
    omega
  · have h1 := h.2 a ha hai
    have h2 := hta i hi
    omega

/-- 혼자 가장 많이 얻은 후보는 한 사람뿐이다. -/
theorem art67_sole_leader_unique (v : Tally) (i j : Nat) (hi : SoleLeader v i) (hj : SoleLeader v j) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have h1 := hi.2 j hj.1 (Ne.symm hij)
    have h2 := hj.2 i hi.1 hij
    omega

/-- 제67조 ③ 단독후보 당선 문턱: 선거권자 총수의 3분의 1 이상 -/
def singleCandidateThreshold : Threshold := .oneThird

/-- 제67조 ③: 단독후보의 득표가 문턱을 넘는가 -/
def SingleCandidatePasses (b : Ballot) : Prop := singleCandidateThreshold.Holds b.yes b.eligible

instance (b : Ballot) : Decidable (SingleCandidatePasses b) :=
  inferInstanceAs (Decidable (singleCandidateThreshold.Holds b.yes b.eligible))

theorem singleCandidate_passes (b : Ballot) : SingleCandidatePasses b ↔ OneThird b.yes b.eligible := by
  simp [SingleCandidatePasses, singleCandidateThreshold]

example : SingleCandidatePasses ⟨300, 200, 100⟩ ∧ ¬ SingleCandidatePasses ⟨300, 200, 99⟩ := by decide
example : SingleCandidatePasses ⟨301, 200, 101⟩ ∧ ¬ SingleCandidatePasses ⟨301, 200, 100⟩ := by decide

/-- 제67조 ③: 단독후보가 당선되려면 투표율도 선거권자의 3분의 1 이상이어야 한다. -/
theorem art67_single_candidate_needs_turnout (b : Ballot) (hw : b.WellFormed)
    (h : SingleCandidatePasses b) : OneThird b.turnout b.eligible := by
  rw [singleCandidate_passes] at h
  simp only [OneThird] at *; omega

/-- 국민 선거 단계에서 후보 i 가 당선되는가 (제67조 ①③).
    후보가 1인이면 제3항의 문턱, 2인 이상이면 혼자 최고득표. -/
def ElectedByPeople (v : Tally) (eligible : Nat) (i : Nat) : Prop :=
  if v.length = 1 then i = 0 ∧ OneThird (v.getD 0 0) eligible else SoleLeader v i

instance (v : Tally) (e i : Nat) : Decidable (ElectedByPeople v e i) := by
  unfold ElectedByPeople; exact inferInstance

/-- 제67조 ②: 최고득표자가 2인 이상이면 국민 선거 단계에서 당선자는 없다(국회로 넘어간다). -/
theorem art67_tie_no_popular_winner (v : Tally) (e i : Nat) (ht : TieAtTop v) : ¬ ElectedByPeople v e i := by
  unfold ElectedByPeople
  split
  · obtain ⟨a, ha, b, hb, hab, _⟩ := ht
    omega
  · exact fun h => art67_sole_leader_no_tie v i h ht

/-- 제67조 ③: 단독후보가 선거권자 3분의 1 미만을 얻으면 당선될 수 없다. -/
theorem art67_single_candidate_below_third (n e : Nat) (h : 3 * n < e) : ¬ ElectedByPeople [n] e 0 := by
  simp [ElectedByPeople, OneThird]; omega

/-- 국민 선거 당선자는 많아야 한 사람 -/
theorem art67_popular_winner_unique (v : Tally) (e i j : Nat)
    (hi : ElectedByPeople v e i) (hj : ElectedByPeople v e j) : i = j := by
  unfold ElectedByPeople at hi hj
  split at hi <;> split at hj
  · omega
  · contradiction
  · contradiction
  · exact art67_sole_leader_unique v i j hi hj

example : ElectedByPeople [100, 99] 1000 0 ∧ ¬ ElectedByPeople [100, 100] 1000 0 := by decide
example : TieAtTop [100, 100, 3] ∧ ¬ TieAtTop [101, 100, 3] := by decide

/-- 제67조 ② 국회 결선: 재적의원 과반수 출석 -/
def runoffAttendance : Threshold := .majority

/-- 제67조 ② 국회 결선 한 건 -/
structure Runoff where
  seated : Nat
  present : Nat
  /-- 공개회의인가 -/
  openSession : Bool
  /-- 결선에서 후보별 득표 -/
  tally : Tally

/-- 제67조 ②: 후보 i 가 국회 결선에서 당선된다.
    Reading: "다수표"는 상대다수 (다른 후보보다 많은 표), 동수면 당선자 없음. -/
-- REVIEW: #64
def Runoff.Elects (r : Runoff) (i : Nat) : Prop :=
  runoffAttendance.Holds r.present r.seated ∧ r.openSession = true ∧ SoleLeader r.tally i

instance (r : Runoff) (i : Nat) : Decidable (r.Elects i) := inferInstanceAs (Decidable (_ ∧ _))

theorem runoff_passes (r : Runoff) (i : Nat) :
    r.Elects i ↔ Majority r.present r.seated ∧ r.openSession = true ∧ SoleLeader r.tally i := by
  simp [Runoff.Elects, runoffAttendance]

/-- 제67조 ②: 비공개 회의의 결선은 당선자를 내지 못한다. -/
theorem art67_runoff_must_be_open (r : Runoff) (i : Nat) (h : r.openSession = false) : ¬ r.Elects i := by
  intro he; rw [he.2.1] at h; exact Bool.noConfusion h

example : (Runoff.mk 300 151 true [151, 0]).Elects 0 ∧ ¬ (Runoff.mk 300 150 true [150, 0]).Elects 0 := by decide

/-- 제67조 ①②: 대통령을 뽑는 기관. 최고득표 동수면 국회, 아니면 국민. -/
def electingBody (v : Tally) : Organ := if TieAtTop v then .nationalAssembly else .people

theorem art67_people_elect_unless_tie (v : Tally) (h : ¬ TieAtTop v) : electingBody v = .people := by
  simp [electingBody, h]

/-! ### 제67조 ④ 피선거권, ⑤ 법률 위임 -/

/-- 후보자에 관한 사실 -/
structure Candidate where
  birth : Date
  /-- 국회의원 피선거권 (그 요건은 제41조 ③에 따라 법률이 정함. 이 단위 밖이므로 사실로 받는다) -/
  assemblyEligible : Bool
  /-- 국내 거주 연수. 헌법 요건이 아니고 법률(제⑤항)이 쓸 수 있는 사실이다. -/
  residentYears : Nat
  deriving DecidableEq, Repr

/-- 제67조 ④ 연령 요건 -/
def presidentialMinAge : Span := .years 40

/-- 제67조 ④: 선거일 현재 피선거권이 있는가.
    Reading: "40세에 달하여야" = 출생일에 40년을 더한 날(만료일 계산은 달력, 즉 법률 계층)이 선거일 이전. -/
-- REVIEW: #64
def Eligible (cal : Calendar) (c : Candidate) (electionDay : Date) : Prop :=
  c.assemblyEligible = true ∧ cal.add c.birth presidentialMinAge ≤ electionDay

instance (cal : Calendar) (c : Candidate) (e : Date) : Decidable (Eligible cal c e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 제67조 ④: 국회의원 피선거권이 없으면 대통령 피선거권도 없다. -/
theorem art67_requires_assembly_eligibility (cal : Calendar) (c : Candidate) (e : Date)
    (h : c.assemblyEligible = false) : ¬ Eligible cal c e := by
  intro he; rw [he.1] at h; exact Bool.noConfusion h

/-- 제67조 ④: 어느 달력에서나, 선거일이 늦어져도 피선거권은 사라지지 않는다. -/
theorem art67_eligibility_monotone (cal : Calendar) (c : Candidate) (e e' : Date)
    (h : Eligible cal c e) (hle : e ≤ e') : Eligible cal c e' :=
  ⟨h.1, Nat.le_trans h.2 hle⟩

/-- 제67조 ④: 어느 달력에서나 피선거권자는 선거일 전에 태어났다. -/
theorem art67_born_before_election (cal : Calendar) (c : Candidate) (e : Date) (h : Eligible cal c e) :
    c.birth ≤ e :=
  Nat.le_trans (cal.mono c.birth presidentialMinAge) h.2

/-- 예시 달력(1년 = 365일)에서 정확히 40년째 되는 날 충족, 하루 전은 미달. -/
example : Eligible .naive ⟨⟨0⟩, true, 0⟩ ⟨14600⟩ ∧ ¬ Eligible .naive ⟨⟨0⟩, true, 0⟩ ⟨14599⟩ := by decide

/-- 제67조 ⑤ 대통령 선거에 관한 사항. 법률이 채우는 값: 헌법 요건에 덧붙는 피선거권 요건.
    헌법이 이 위임에 직접 거는 조건은 없다 (제①항 원칙과의 관계는 해석 문제). -/
-- REVIEW: #17
def electionLaw : Delegated (Candidate → Bool) :=
  { ref := art 67 5, phrase := .byStatute, matter := "대통령의 선거에 관한 사항" }

/-- 헌법 요건과 법률 요건을 모두 갖춘 후보 -/
def FullyEligible (cal : Calendar) (s : Statute electionLaw) (c : Candidate) (e : Date) : Prop :=
  Eligible cal c e ∧ s.value c = true

instance (cal : Calendar) (s : Statute electionLaw) (c : Candidate) (e : Date) :
    Decidable (FullyEligible cal s c e) := inferInstanceAs (Decidable (_ ∧ _))

/-- 어떤 선거법이 오더라도 법률 요건은 헌법 요건을 덜어낼 수 없다: 완전한 피선거권은 헌법 요건을 함의한다. -/
theorem art67_statute_only_adds (cal : Calendar) (s : Statute electionLaw) (c : Candidate) (e : Date)
    (h : FullyEligible cal s c e) : Eligible cal c e := h.1

/-- 예시(illustrative): 공직선거법 제16조 ①의 "5년 이상 국내 거주" 요건을 가진 법률 값. -/
-- REVIEW: #24
def residenceStatuteExample : Statute electionLaw :=
  { value := fun c => decide (5 ≤ c.residentYears), source := "공직선거법 제16조 ① (예시)" }

example : ¬ FullyEligible .naive residenceStatuteExample ⟨⟨0⟩, true, 4⟩ ⟨20000⟩ := by
  simp [FullyEligible, residenceStatuteExample]
example : FullyEligible .naive residenceStatuteExample ⟨⟨0⟩, true, 5⟩ ⟨20000⟩ := by decide

/-! ## 제68조 [증명] 선거 시기 -/

/-- 제68조 ① 정기 선거 창: 만료 70일 전부터 40일 전까지 -/
def regularEarliest : Span := .days 70
def regularLatest : Span := .days 40

/-- 제68조 ①: 선거일 e 가 임기만료일 expiry 의 "70일 내지 40일 전"에 드는가.
    Reading: e + 40일 ≤ 만료일 ≤ e + 70일 (양 끝 포함). 초일 산입 여부는 법률 계층 문제다. -/
-- REVIEW: #65
def RegularElectionOk (cal : Calendar) (expiry e : Date) : Prop :=
  NoLaterThanBefore cal e regularLatest expiry ∧ expiry ≤ cal.add e regularEarliest

instance (cal : Calendar) (x e : Date) : Decidable (RegularElectionOk cal x e) :=
  inferInstanceAs (Decidable (cal.add e regularLatest ≤ x ∧ x ≤ cal.add e regularEarliest))

theorem regularElection_iff (cal : Calendar) (x e : Date) :
    RegularElectionOk cal x e ↔ e.day + 40 ≤ x.day ∧ x.day ≤ e.day + 70 := by
  simp only [RegularElectionOk, NoLaterThanBefore, regularLatest, regularEarliest, cal.add_days]
  exact Iff.rfl

/-- 제68조 ①: 어느 달력에서나 정기 선거는 임기 만료보다 최소 40일 앞선다. -/
theorem art68_regular_before_expiry (cal : Calendar) (x e : Date) (h : RegularElectionOk cal x e) :
    e.day + 40 ≤ x.day := ((regularElection_iff cal x e).1 h).1

/-- 제68조 ①: 만료일이 70일 이후면 정기 선거일은 정확히 [만료 70일 전, 만료 40일 전] 구간이다 (31일). -/
theorem art68_regular_window (cal : Calendar) (x e : Date) (hx : 70 ≤ x.day) :
    RegularElectionOk cal x e ↔ x.day - 70 ≤ e.day ∧ e.day ≤ x.day - 40 := by
  rw [regularElection_iff]; omega

/-- 제68조 ①: 정기 선거 창의 첫날과 마지막 날 사이는 30일 -/
theorem art68_window_width : (match regularEarliest, regularLatest with
    | .days a, .days b => a - b | _, _ => 0) = 30 := rfl

example : RegularElectionOk .naive ⟨1000⟩ ⟨930⟩ ∧ RegularElectionOk .naive ⟨1000⟩ ⟨960⟩ := by decide
example : ¬ RegularElectionOk .naive ⟨1000⟩ ⟨929⟩ ∧ ¬ RegularElectionOk .naive ⟨1000⟩ ⟨961⟩ := by decide

/-- 제68조 ② 보궐 선거의 사유 -/
inductive VacancyCause
  /-- 대통령이 궐위된 때 -/
  | presidentVacant
  /-- 대통령 당선자가 사망한 때 -/
  | electDied
  /-- 대통령 당선자가 판결 기타의 사유로 자격을 상실한 때 -/
  | electDisqualified
  deriving DecidableEq, Repr

/-- 제68조 ② 기한 -/
def vacancyDeadline : Span := .days 60

/-- 제68조 ②: 사유 발생일 t 부터 60일 이내에 선거.
    Reading: 사유 발생일 ≤ 선거일 ≤ 사유 발생일 + 60일 (양 끝 포함). -/
-- REVIEW: #65
def VacancyElectionOk (cal : Calendar) (t e : Date) : Prop := Within cal t vacancyDeadline e

instance (cal : Calendar) (t e : Date) : Decidable (VacancyElectionOk cal t e) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem vacancyElection_iff (cal : Calendar) (t e : Date) :
    VacancyElectionOk cal t e ↔ t.day ≤ e.day ∧ e.day ≤ t.day + 60 := by
  simp only [VacancyElectionOk, Within, vacancyDeadline, cal.add_days]; exact Iff.rfl

/-- 다른 읽기: 사유 발생 당일은 선거일이 될 수 없다 (초일불산입처럼 읽음). 이 읽기도 원래 읽기를 함의한다. -/
def VacancyElectionOkStrict (cal : Calendar) (t e : Date) : Prop := t < e ∧ e ≤ cal.add t vacancyDeadline

theorem art68_strict_reading_implies (cal : Calendar) (t e : Date) (h : VacancyElectionOkStrict cal t e) :
    VacancyElectionOk cal t e := ⟨Nat.le_of_lt h.1, h.2⟩

/-- 제68조 ②: 어느 사유든, 어느 달력에서나 선거는 사유 발생 후 60일 안에 있다. -/
theorem art68_vacancy_within_60 (_c : VacancyCause) (cal : Calendar) (t e : Date)
    (h : VacancyElectionOk cal t e) : e.day - t.day ≤ 60 := by
  have := (vacancyElection_iff cal t e).1 h; omega

example : VacancyElectionOk .naive ⟨100⟩ ⟨160⟩ ∧ ¬ VacancyElectionOk .naive ⟨100⟩ ⟨161⟩ := by decide

/-! ## 제70조 [증명] 임기 5년, 중임 금지 -/

/-- 제70조 대통령 임기 -/
def presidentTerm : Term := { length := .years 5, renewal := .none, ref := art 70 }

/-- 이미 n 번 대통령 임기를 마친 사람이 다시 대통령이 될 수 있는가 (제70조) -/
abbrev MayServeAgain (n : Nat) : Prop := presidentTerm.MayServeAgain n

theorem mayServeAgain_iff (n : Nat) : MayServeAgain n ↔ n = 0 := by
  simp [MayServeAgain, presidentTerm]

/-- 제70조 "중임할 수 없다": 한 번 대통령을 지낸 사람은 다시 대통령이 될 수 없다. -/
theorem art70_no_second_term (n : Nat) (h : 1 ≤ n) : ¬ MayServeAgain n := by
  rw [mayServeAgain_iff]; omega

example : MayServeAgain 0 ∧ ¬ MayServeAgain 1 := by decide

/-- 제70조: 임기 만료일 -/
def termEnd (cal : Calendar) (start : Date) : Date := cal.add start presidentTerm.length

/-- 제70조: 어느 달력에서나 임기는 취임일 이후에 끝난다. -/
theorem art70_term_ends_after_start (cal : Calendar) (s : Date) : s ≤ termEnd cal s := cal.mono _ _

/-- 제68조 ①과 제70조: 예시 달력에서 정기 선거 창은 임기 안에 있다 (1825일 임기, 만료 70~40일 전). -/
example : RegularElectionOk .naive (termEnd .naive ⟨0⟩) ⟨1755⟩ ∧ RegularElectionOk .naive (termEnd .naive ⟨0⟩) ⟨1785⟩ := by
  decide

/-! ## 제69조 [구조] 취임 선서 -/

/-- 제69조 선서문 -/
def oathText : String :=
  "나는 헌법을 준수하고 국가를 보위하며 조국의 평화적 통일과 국민의 자유와 복리의 증진 및 민족문화의 창달에 노력하여 대통령으로서의 직책을 성실히 수행할 것을 국민 앞에 엄숙히 선서합니다."

#guard Text.quotes (art 69) oathText

/-- 제69조: 대통령은 취임에 즈음하여 선서한다 (의무) -/
def art69Powers : List Power := [
  { ref := art 69, holder := .office .president, what := "취임에 즈음하여 선서", modality := .duty }]

/-! ## 제71조 [구조] 권한대행 -/

/-- 제71조 대행 사유 -/
inductive ActingCause
  /-- 궐위 -/
  | vacant
  /-- 사고로 직무를 수행할 수 없음 -/
  | incapacitated
  deriving DecidableEq, Repr

/-- 권한대행 후보 -/
inductive ActingCandidate
  | primeMinister
  /-- 국무위원 (법률이 정한 순서의 한 자리, 소관 이름) -/
  | minister (portfolio : String)
  deriving DecidableEq, Repr

/-- 제71조 "법률이 정한 국무위원의 순서". 법률이 채우는 값: 국무위원 소관의 순서 -/
-- REVIEW: #17
def actingOrderLaw : Delegated (List String) :=
  { ref := art 71, phrase := .statuteDefined, matter := "권한대행 국무위원의 순서" }

/-- 제71조: 대행 순서. 국무총리가 맨 앞, 그다음 법률이 정한 국무위원 순서. -/
def actingOrder (s : Statute actingOrderLaw) : List ActingCandidate :=
  .primeMinister :: s.value.map .minister

/-- 제71조: 실제로 대행하는 사람은 순서에서 직무를 수행할 수 있는 첫 사람 -/
def actingHolder (s : Statute actingOrderLaw) (able : ActingCandidate → Bool) : Option ActingCandidate :=
  (actingOrder s).find? able

/-- 제71조: 어떤 법률이 오더라도 국무총리가 직무를 수행할 수 있으면 국무총리가 대행한다. -/
theorem art71_prime_minister_first (s : Statute actingOrderLaw) (able : ActingCandidate → Bool)
    (h : able .primeMinister = true) : actingHolder s able = some .primeMinister := by
  simp [actingHolder, actingOrder, h]

/-- 제71조: 국무총리가 할 수 없으면 법률 순서의 첫 가능한 국무위원이 대행한다. -/
theorem art71_then_statutory_order (s : Statute actingOrderLaw) (able : ActingCandidate → Bool)
    (h : able .primeMinister = false) :
    actingHolder s able = (s.value.map ActingCandidate.minister).find? able := by
  simp [actingHolder, actingOrder, h]

/-- 제71조: 대행 순서의 후보 수는 법률이 정한 국무위원 수보다 하나 많다 (국무총리). -/
theorem art71_order_length (s : Statute actingOrderLaw) : (actingOrder s).length = s.value.length + 1 := by
  simp [actingOrder]

def art71Powers : List Power := [
  { ref := art 71, holder := .office .primeMinister, what := "대통령 권한대행 (1순위)", modality := .duty },
  { ref := art 71, holder := .office .stateCouncilMember, what := "대통령 권한대행 (법률이 정한 순서)", modality := .duty }]

end KoreaConstitution.Ch04Executive
