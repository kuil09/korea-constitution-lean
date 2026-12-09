import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
import KoreaConstitution.Chapters.Ch03Assembly
/-!
# 제10장 헌법개정

작업 단위: 3개조 (증명 3, 구조 0, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch10Amendment

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (128, .provable),
  (129, .provable),
  (130, .provable)]

theorem workList_matches : workList = Text.classesOfChapter 10 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [128, 129, 130]

/-!
## 제128조 [증명]

①헌법개정은 국회재적의원 과반수 또는 대통령의 발의로 제안된다.
②대통령의 임기연장 또는 중임변경을 위한 헌법개정은 그 헌법개정 제안 당시의 대통령에 대하여는 효력이 없다.
-/

/-!
## 제129조 [증명]

제안된 헌법개정안은 대통령이 20일 이상의 기간 이를 공고하여야 한다.
-/

/-!
## 제130조 [증명]

①국회는 헌법개정안이 공고된 날로부터 60일 이내에 의결하여야 하며, 국회의 의결은 재적의원 3분의 2 이상의 찬성을 얻어야 한다.
②헌법개정안은 국회가 의결한 후 30일 이내에 국민투표에 붙여 국회의원선거권자 과반수의 투표와 투표자 과반수의 찬성을 얻어야 한다.
③헌법개정안이 제2항의 찬성을 얻은 때에는 헌법개정은 확정되며, 대통령은 즉시 이를 공포하여야 한다.
-/

/-! ## 형식화: 제128조~제130조 (이전 시제품에서 옮김) -/

/-- 제128조 ① 발의 주체 -/
inductive Proposer where
  | assembly (sponsors seated : Nat)
  | president
  deriving Repr

def Proposer.Valid : Proposer → Prop
  | .assembly s n => Majority s n
  | .president => True

instance : DecidablePred Proposer.Valid := fun p =>
  match p with
  | .assembly s n => inferInstanceAs (Decidable (Majority s n))
  | .president => inferInstanceAs (Decidable True)

/-- 제130조 ① 국회 의결: 재적 3분의 2 이상 찬성 -/
def assemblyQuorum : Quorum :=
  { attendance := none, approval := .twoThirds, base := .seated, ref := art 130 1 }

/-- 제130조 ② 국민투표: 선거권자 과반수 투표, 투표자 과반수 찬성 -/
def ReferendumPasses (b : Ballot) : Prop := Majority b.turnout b.eligible ∧ Majority b.yes b.turnout

instance (b : Ballot) : Decidable (ReferendumPasses b) := inferInstanceAs (Decidable (_ ∧ _))

/-- 개정 절차 한 건. 날짜 간격은 일 단위. -/
structure Amendment where
  proposer : Proposer
  /-- 제129조 공고 기간 -/
  noticeDays : Nat
  /-- 제130조 ① 공고된 날부터 국회 의결까지 -/
  voteAfterNotice : Nat
  assembly : Vote
  /-- 제130조 ② 국회 의결 후 국민투표까지 -/
  refAfterVote : Nat
  referendum : Ballot
  deriving Repr

/-- 제130조 ③ 확정 조건 -/
def Amendment.Confirmed (a : Amendment) : Prop :=
  a.proposer.Valid ∧ 20 ≤ a.noticeDays ∧ a.voteAfterNotice ≤ 60 ∧ assemblyQuorum.Passes a.assembly
  ∧ a.refAfterVote ≤ 30 ∧ ReferendumPasses a.referendum

instance (a : Amendment) : Decidable a.Confirmed := inferInstanceAs (Decidable (_ ∧ _))

theorem assemblyQuorum_passes (v : Vote) : assemblyQuorum.Passes v ↔ TwoThirds v.yes v.seated := by
  simp [assemblyQuorum, Quorum.Passes, Base.of]

/-- 개헌이 확정됐다면 국회 재적 3분의 2 이상, 선거권자 과반수 투표, 투표자 과반수 찬성이 있었다 -/
theorem amendment_requires (a : Amendment) (h : a.Confirmed) :
    TwoThirds a.assembly.yes a.assembly.seated
    ∧ Majority a.referendum.turnout a.referendum.eligible
    ∧ Majority a.referendum.yes a.referendum.turnout := by
  obtain ⟨_, _, _, h1, _, h2, h3⟩ := h
  exact ⟨(assemblyQuorum_passes _).mp h1, h2, h3⟩

/-- 국민투표 찬성표는 선거권자 총수의 4분의 1을 반드시 넘는다 -/
theorem amendment_yes_over_quarter (a : Amendment) (h : a.Confirmed) :
    a.referendum.eligible < 4 * a.referendum.yes := by
  obtain ⟨_, _, _, _, _, h2, h3⟩ := h
  simp only [Majority] at h2 h3; omega

/-- 공고일부터 국민투표까지 최대 90일 -/
theorem amendment_within_90 (a : Amendment) (h : a.Confirmed) : a.voteAfterNotice + a.refAfterVote ≤ 90 := by
  obtain ⟨_, _, h1, _, h2, _⟩ := h; omega

/-- 개헌 의결을 통과하는 표결은 법률안 재의결(제53조 ④)도 통과한다 -/
theorem amendment_vote_implies_override (v : Vote) (hw : v.WellFormed) (hpos : 0 < v.seated)
    (h : assemblyQuorum.Passes v) : Ch03Assembly.overrideQuorum.Passes v := by
  rw [assemblyQuorum_passes] at h; rw [Ch03Assembly.overrideQuorum_passes]
  simp only [Vote.WellFormed, Majority, TwoThirds] at *; omega

example : Ch03Assembly.overrideQuorum.Passes ⟨300, 151, 101⟩ ∧ ¬ assemblyQuorum.Passes ⟨300, 151, 101⟩ := by decide
example : assemblyQuorum.Passes ⟨300, 300, 200⟩ ∧ ¬ assemblyQuorum.Passes ⟨300, 300, 199⟩ := by decide

/-- 제128조 ② 개정의 종류 -/
inductive AmendKind | termExtension | reelectionChange | other
  deriving Repr, DecidableEq

def appliesToIncumbent : AmendKind → Bool
  | .other => true
  | _ => false

/-- 임기연장·중임변경 개헌은 제안 당시 대통령에게 효력이 없다 -/
theorem incumbent_no_benefit (k : AmendKind) (h : k ≠ .other) : appliesToIncumbent k = false := by
  cases k <;> simp_all [appliesToIncumbent]

/-- 가상의 숫자로 만든 예시 -/
def sample : Amendment :=
  { proposer := .assembly 151 300, noticeDays := 20, voteAfterNotice := 30,
    assembly := ⟨300, 290, 210⟩, refAfterVote := 25,
    referendum := ⟨10000000, 6000000, 4000000⟩ }

example : sample.Confirmed := by decide

/-! ## 보강: 제128조 -/

/-- 제128조 ① 국회 발의 문턱: 재적 과반수 -/
def proposalThreshold : Threshold := .majority

theorem proposer_assembly_passes (s n : Nat) : (Proposer.assembly s n).Valid ↔ Majority s n := Iff.rfl

theorem proposer_assembly_threshold (s n : Nat) : (Proposer.assembly s n).Valid ↔ proposalThreshold.Holds s n := by
  simp [Proposer.Valid, proposalThreshold]

example : (Proposer.assembly 151 300).Valid ∧ ¬ (Proposer.assembly 150 300).Valid := by decide

/-- 제128조 ①·제130조 ①: 국회에서 의결된 개정안의 찬성 의원 수만으로도 국회 발의 요건을 채운다 -/
theorem art128_130_passing_vote_could_propose (v : Vote) (hpos : 0 < v.seated) (h : assemblyQuorum.Passes v) :
    (Proposer.assembly v.yes v.seated).Valid := by
  rw [assemblyQuorum_passes] at h; rw [proposer_assembly_passes]; simp only [TwoThirds, Majority] at *; omega

/-- 제128조 ②: 대통령 한 사람에게 개정이 효력이 있는가 (incumbentAtProposal: 제안 당시의 대통령인가) -/
def effectiveFor (k : AmendKind) (incumbentAtProposal : Bool) : Bool := !incumbentAtProposal || appliesToIncumbent k

/-- 제128조 ②는 제안 당시의 대통령에게만 적용된다: 이후 대통령에게는 어떤 개정도 효력이 있다 -/
theorem art128_later_presidents (k : AmendKind) : effectiveFor k false = true := by
  cases k <;> rfl

/-- 임기연장·중임변경 개정은 제안 당시 대통령에게 효력이 없다 -/
theorem art128_incumbent_excluded (k : AmendKind) (h : k ≠ .other) : effectiveFor k true = false := by
  simp [effectiveFor, incumbent_no_benefit k h]

/-- 제128조 ② "위한": 개정의 목적 판단은 개방적이다 -/
-- REVIEW: #11
def forTermChange : OpenNorm :=
  { ref := art 128 2, name := "임기연장·중임변경을 위한 개정", text := "대통령의 임기연장 또는 중임변경을 위한 헌법개정" }

/-! ## 보강: 제129조 -/

/-- 제129조 공고 기간 -/
def noticePeriod : Span := .days 20

/-- 제129조: 공고가 start 부터 stop 까지 20일 이상인가 -/
def NoticeLongEnough (cal : Calendar) (start stop : Date) : Prop := AtLeastAfter cal start noticePeriod stop

instance (cal : Calendar) (a b : Date) : Decidable (NoticeLongEnough cal a b) := inferInstanceAs (Decidable (_ ≤ _))

theorem noticeLongEnough_iff (cal : Calendar) (start stop : Date) :
    NoticeLongEnough cal start stop ↔ start.day + 20 ≤ stop.day := by
  unfold NoticeLongEnough AtLeastAfter noticePeriod; rw [cal.add_days]; exact Iff.rfl

example : NoticeLongEnough Calendar.naive ⟨0⟩ ⟨20⟩ ∧ ¬ NoticeLongEnough Calendar.naive ⟨0⟩ ⟨19⟩ := by decide

/-- 날짜 모형과 일수 모형(`Amendment.noticeDays`)이 일치한다 -/
theorem art129_days_model (cal : Calendar) (start : Date) (a : Amendment) :
    NoticeLongEnough cal start (start.addDays a.noticeDays) ↔ 20 ≤ a.noticeDays := by
  rw [noticeLongEnough_iff]; simp only [Date.addDays]; omega

theorem art129_confirmed_notice (a : Amendment) (h : a.Confirmed) : 20 ≤ a.noticeDays := h.2.1

def art129Duty : Competence :=
  { holder := .organ .president, modality := .duty, what := "제안된 헌법개정안을 20일 이상의 기간 공고", ref := art 129 }

/-! ## 보강: 제130조 -/

/-- 제130조 ① 국회 의결 기간 -/
def assemblyVoteWindow : Span := .days 60
/-- 제130조 ② 국민투표 기간 -/
def referendumWindow : Span := .days 30

/-- 제130조 ①: 공고된 날부터 60일 이내 의결. Reading: 공고 첫날이 기산점, 경계 포함. -/
-- REVIEW: #78
def VoteInTime (cal : Calendar) (noticed vote : Date) : Prop := Within cal noticed assemblyVoteWindow vote
/-- 제130조 ②: 국회 의결 후 30일 이내 국민투표 -/
-- REVIEW: #78
def ReferendumInTime (cal : Calendar) (vote ref : Date) : Prop := Within cal vote referendumWindow ref

instance (cal : Calendar) (a b : Date) : Decidable (VoteInTime cal a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (cal : Calendar) (a b : Date) : Decidable (ReferendumInTime cal a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem voteInTime_iff (cal : Calendar) (n v : Date) : VoteInTime cal n v ↔ n.day ≤ v.day ∧ v.day ≤ n.day + 60 := by
  unfold VoteInTime Within assemblyVoteWindow; rw [cal.add_days]; exact Iff.rfl
theorem referendumInTime_iff (cal : Calendar) (v r : Date) :
    ReferendumInTime cal v r ↔ v.day ≤ r.day ∧ r.day ≤ v.day + 30 := by
  unfold ReferendumInTime Within referendumWindow; rw [cal.add_days]; exact Iff.rfl

example : VoteInTime Calendar.naive ⟨0⟩ ⟨60⟩ ∧ ¬ VoteInTime Calendar.naive ⟨0⟩ ⟨61⟩ := by decide
example : ReferendumInTime Calendar.naive ⟨60⟩ ⟨90⟩ ∧ ¬ ReferendumInTime Calendar.naive ⟨60⟩ ⟨91⟩ := by decide

/-- 날짜로 적은 개헌 일정은 공고 첫날부터 국민투표까지 90일을 넘지 않는다 -/
theorem art130_calendar_within_90 (cal : Calendar) (n v r : Date) (hv : VoteInTime cal n v)
    (hr : ReferendumInTime cal v r) : r.day ≤ n.day + 90 := by
  rw [voteInTime_iff] at hv; rw [referendumInTime_iff] at hr; omega

/-- 제130조 ② 국민투표: 투표율 문턱과 찬성 문턱 -/
theorem referendum_passes_iff (b : Ballot) :
    ReferendumPasses b ↔ Majority b.turnout b.eligible ∧ Majority b.yes b.turnout := Iff.rfl

example : ReferendumPasses ⟨100, 51, 26⟩ ∧ ¬ ReferendumPasses ⟨100, 50, 26⟩ ∧ ¬ ReferendumPasses ⟨100, 51, 25⟩ := by
  decide

/-- 제129조·제130조 ①을 함께 읽는 두 방법.
    Reading A: 국회는 20일 공고 기간이 끝난 뒤에야 의결한다 (noticeDays ≤ voteAfterNotice).
    Reading B: 두 기간의 선후를 헌법이 정하지 않는다 (`Amendment.Confirmed` 그대로). -/
-- REVIEW: #77
def Amendment.ConfirmedA (a : Amendment) : Prop := a.Confirmed ∧ a.noticeDays ≤ a.voteAfterNotice

instance (a : Amendment) : Decidable a.ConfirmedA := inferInstanceAs (Decidable (_ ∧ _))

/-- 읽기 A에서 국회 의결은 공고일부터 20일에서 60일 사이에 있어야 한다 -/
theorem art129_130_readingA_window (a : Amendment) (h : a.ConfirmedA) :
    20 ≤ a.voteAfterNotice ∧ a.voteAfterNotice ≤ 60 := by
  obtain ⟨⟨_, hn, hv, _⟩, hle⟩ := h; omega

/-- 읽기 A가 가능하려면 공고 기간은 60일을 넘을 수 없다 -/
theorem art129_130_readingA_notice_cap (a : Amendment) (h : a.ConfirmedA) : a.noticeDays ≤ 60 := by
  obtain ⟨⟨_, _, hv, _⟩, hle⟩ := h; omega

/-- 두 읽기가 갈리는 예: 공고 5일째 의결 (가상의 숫자) -/
def earlyVote : Amendment := { sample with voteAfterNotice := 5 }
example : earlyVote.Confirmed ∧ ¬ earlyVote.ConfirmedA := by decide

/-- 제130조 ① + 제41조 ②: 재적이 법률상 정수와 같으면 개헌안 의결에는 134인 이상 찬성 -/
theorem art130_41_floor (st : Statute Ch03Assembly.seatCount) (hs : st.Respects) (v : Vote) (hv : v.seated = st.value)
    (h : assemblyQuorum.Passes v) : 134 ≤ v.yes := by
  rw [assemblyQuorum_passes] at h; rw [Ch03Assembly.seatCount_respects_iff] at hs; simp only [TwoThirds] at h; omega

/-- 제130조 ① 개헌안 의결 정족수는 대통령 탄핵소추 의결(제65조 ② 단서)·의원 제명(제64조 ③)과 같다 -/
theorem art130_65_64_same_threshold (v : Vote) :
    (assemblyQuorum.Passes v ↔ (Ch03Assembly.impeachRule .president).resolution.Passes v) ∧
    (assemblyQuorum.Passes v ↔ Ch03Assembly.expulsionQuorum.Passes v) := by
  rw [assemblyQuorum_passes, Ch03Assembly.expulsionQuorum_passes]
  simp [Ch03Assembly.impeachRule, Ch03Assembly.impeachPresidentRule, Quorum.Passes, Base.of]

/-- 제130조 ③ "즉시" -/
-- REVIEW: #11
def promptPromulgation : OpenNorm :=
  { ref := art 130 3, name := "즉시 공포", text := "대통령은 즉시 이를 공포하여야 한다" }

/-- 제130조 ③: 확정과 공포 의무는 확정 조건(`Amendment.Confirmed`)에만 달려 있다 -/
def art130Duty : Competence :=
  { holder := .organ .president, modality := .duty, what := "확정된 헌법개정을 즉시 공포", ref := art 130 3 }

def art128Proposal : List Competence :=
  [{ holder := .organ .nationalAssembly, modality := .power, what := "헌법개정 발의 (재적의원 과반수)", ref := art 128 1 },
   { holder := .organ .president, modality := .power, what := "헌법개정 발의", ref := art 128 1 }]

/-! # 단위 점검 -/

theorem refs_exist :
    ((art128Proposal ++ [art129Duty, art130Duty]).map (·.ref) ++ [assemblyQuorum.ref, art 53 4, art 64 3, art 65 2, art 41 2]).all
      Text.refExists = true := by decide +kernel

/-- 제128~130조에는 법률 위임 자리가 없다 -/
theorem no_delegation_sites :
    (Text.delegationSites.filter (fun d => d.part == .main && 128 ≤ d.article && d.article ≤ 130)).length = 0 := by
  decide +kernel

def openNorms : List OpenNorm := [forTermChange, promptPromulgation]

#guard openNorms.all (fun n => Text.quotes n.ref n.text)

theorem done_complete : done = workList.map (·.1) := by decide

end KoreaConstitution.Ch10Amendment
