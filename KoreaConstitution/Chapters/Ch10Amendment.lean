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
def done : List Nat := []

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


end KoreaConstitution.Ch10Amendment
