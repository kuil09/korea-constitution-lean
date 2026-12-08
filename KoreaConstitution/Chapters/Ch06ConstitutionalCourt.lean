-- CORE-REQUEST: 단위 간 import 간선 Ch06ConstitutionalCourt → Ch03Assembly 를 추가해 달라 (제65조 소추와 제111·113조 심판을 잇는 정리). 지금은 제65조 ② 정족수의 지역 사본 prosecutionMirror 를 쓴다.
-- CORE-REQUEST: Core 권한 데이터 타입(Actor/Modality/Competence; Ch03Assembly 의 요청과 같음). 지금은 이 파일의 지역 사본.
-- CORE-REQUEST: Organ 또는 Core 에 정당(제8조, 제111조 ① 3호, 제114조 ①)을 추가해 달라. 지금은 PendingActor.politicalParty.
import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제6장 헌법재판소

작업 단위: 3개조 (증명 3, 구조 0, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch06ConstitutionalCourt

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (111, .provable),
  (112, .provable),
  (113, .provable)]

theorem workList_matches : workList = Text.classesOfChapter 6 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [111, 112, 113]

/-!
## 제111조 [증명]

①헌법재판소는 다음 사항을 관장한다.
  1. 법원의 제청에 의한 법률의 위헌여부 심판
  2. 탄핵의 심판
  3. 정당의 해산 심판
  4. 국가기관 상호간, 국가기관과 지방자치단체간 및 지방자치단체 상호간의 권한쟁의에 관한 심판
  5. 법률이 정하는 헌법소원에 관한 심판
②헌법재판소는 법관의 자격을 가진 9인의 재판관으로 구성하며, 재판관은 대통령이 임명한다.
③제2항의 재판관중 3인은 국회에서 선출하는 자를, 3인은 대법원장이 지명하는 자를 임명한다.
④헌법재판소의 장은 국회의 동의를 얻어 재판관 중에서 대통령이 임명한다.
-/

/-!
## 제112조 [증명]

①헌법재판소 재판관의 임기는 6년으로 하며, 법률이 정하는 바에 의하여 연임할 수 있다.
②헌법재판소 재판관은 정당에 가입하거나 정치에 관여할 수 없다.
③헌법재판소 재판관은 탄핵 또는 금고 이상의 형의 선고에 의하지 아니하고는 파면되지 아니한다.
-/

/-!
## 제113조 [증명]

①헌법재판소에서 법률의 위헌결정, 탄핵의 결정, 정당해산의 결정 또는 헌법소원에 관한 인용결정을 할 때에는 재판관 6인 이상의 찬성이 있어야 한다.
②헌법재판소는 법률에 저촉되지 아니하는 범위 안에서 심판에 관한 절차, 내부규율과 사무처리에 관한 규칙을 제정할 수 있다.
③헌법재판소의 조직과 운영 기타 필요한 사항은 법률로 정한다.
-/

/-! ## 형식화: 제113조 ① (이전 시제품에서 옮김) -/

/-- 제113조 ①: 위헌·탄핵·정당해산·헌법소원 인용은 재판관 6인 이상 찬성. Vote.seated 는 심판에 참여한 재판관 수. -/
def upholdQuorum : Quorum :=
  { attendance := none, approval := .atLeast 6, base := .seated, ref := art 113 1 }

/-- 재판관이 6명뿐이면 인용 결정은 만장일치일 때만 가능 -/
theorem six_sitting_needs_unanimity (v : Vote) (hw : v.WellFormed) (hs : v.seated = 6)
    (h : upholdQuorum.Passes v) : v.yes = 6 := by
  simp [upholdQuorum, Quorum.Passes] at h; omega

/-- 재판관이 5명 이하면 인용 결정은 불가능 -/
theorem five_sitting_impossible (v : Vote) (hw : v.WellFormed) (hs : v.seated ≤ 5) :
    ¬ upholdQuorum.Passes v := by
  simp [upholdQuorum, Quorum.Passes]; omega

/-! ## 지역 대체 (CORE-REQUEST 참조) -/

/-- CORE-REQUEST 지역 대체: core 의 Organ·Office 에 없는 주체 -/
inductive PendingActor
  /-- 정당 (제111조 ① 3호 정당해산의 상대방) -/
  | politicalParty
  deriving DecidableEq, Repr

/-- CORE-REQUEST 지역 대체: 권한·의무의 주체 (Ch03Assembly.Actor 와 같은 모양) -/
inductive Actor
  | organ (o : Organ)
  | office (o : Office)
  | pending (p : PendingActor)
  deriving DecidableEq, Repr

/-- CORE-REQUEST 지역 대체: 조문 문구의 양태 -/
inductive Modality | power | duty | prohibition | immunity
  deriving DecidableEq, Repr

/-- CORE-REQUEST 지역 대체: Ch03Assembly.Competence 와 같은 모양 -/
structure Competence where
  holder : Actor
  modality : Modality
  what : String
  toward : Option Actor := none
  onProposalOf : Option Actor := none
  consentOf : Option Actor := none
  ref : Ref
  deriving DecidableEq, Repr

/-! ## 제111조 -/

/-- 제111조 ① 관장 사항 -/
inductive Jurisdiction
  /-- 1. 법원의 제청에 의한 법률의 위헌여부 심판 -/
  | lawReviewOnReferral
  /-- 2. 탄핵의 심판 -/
  | impeachment
  /-- 3. 정당의 해산 심판 -/
  | partyDissolution
  /-- 4. 권한쟁의에 관한 심판 -/
  | competenceDispute
  /-- 5. 법률이 정하는 헌법소원에 관한 심판 -/
  | constitutionalComplaint
  deriving DecidableEq, Repr

def Jurisdiction.ref : Jurisdiction → Ref
  | .lawReviewOnReferral => art 111 1 1
  | .impeachment => art 111 1 2
  | .partyDissolution => art 111 1 3
  | .competenceDispute => art 111 1 4
  | .constitutionalComplaint => art 111 1 5

def allJurisdictions : List Jurisdiction :=
  [.lawReviewOnReferral, .impeachment, .partyDissolution, .competenceDispute, .constitutionalComplaint]

theorem art111_five_matters : allJurisdictions.length = 5 := rfl

/-- 제111조 ① 5호: 헌법소원의 범위는 법률이 정한다 -/
def complaintScope : Delegated Unit :=
  { ref := art 111 1 5, phrase := .statuteDefined, matter := "헌법소원 (심판 대상이 되는 범위)" }

/-- 위헌법률심판 청구 -/
structure LawReviewPetition where
  /-- 법원의 제청인가 -/
  referredByCourt : Bool
  deriving DecidableEq, Repr

/-- 제111조 ① 1호: 법원의 제청이 있어야 1호의 관할이다 -/
def LawReviewPetition.UnderItem1 (p : LawReviewPetition) : Prop := p.referredByCourt = true

theorem art111_item1_needs_referral : ¬ (LawReviewPetition.mk false).UnderItem1 := Bool.noConfusion

/-- 제111조 ② 재판관 수 -/
def justiceCount : Nat := 9

/-- 재판관을 고르는 쪽 -/
inductive Selector
  /-- 국회에서 선출 (제111조 ③) -/
  | assembly
  /-- 대법원장이 지명 (제111조 ③) -/
  | chiefJustice
  /-- 대통령이 스스로 고름. Reading: ②는 9인 모두를 대통령이 임명하고, ③의 6인을 뺀 3인은 대통령 몫이다. -/
  | president
  deriving DecidableEq, Repr

/-- 제111조 ③ 고정 몫 -/
def fixedShare : Selector → Option Nat
  | .assembly => some 3
  | .chiefJustice => some 3
  | .president => none

/-- 재판관 구성(각 재판관을 고른 쪽 목록) -/
def countSel (l : List Selector) (s : Selector) : Nat := (l.filter (· == s)).length

/-- 제111조 ②·③: 9인이고 국회 선출 3인, 대법원장 지명 3인 -/
def ValidBench (l : List Selector) : Prop :=
  l.length = justiceCount ∧ countSel l .assembly = 3 ∧ countSel l .chiefJustice = 3

instance (l : List Selector) : Decidable (ValidBench l) := inferInstanceAs (Decidable (_ ∧ _))

theorem length_eq_counts (l : List Selector) :
    l.length = countSel l .assembly + countSel l .chiefJustice + countSel l .president := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [countSel, List.filter_cons, List.length_cons] at * <;> simp <;> omega

/-- 제111조 ②·③: 적법한 구성에서 대통령이 스스로 고른 재판관은 3인 -/
theorem art111_president_picks_three (l : List Selector) (h : ValidBench l) : countSel l .president = 3 := by
  have := length_eq_counts l; obtain ⟨h1, h2, h3⟩ := h; simp only [justiceCount] at h1; omega

/-- 제111조 ③ + 제113조 ①: 어느 한쪽이 고른 재판관만으로는 6인 찬성에 이르지 못한다 -/
theorem art111_113_no_single_bloc (l : List Selector) (h : ValidBench l) (s : Selector) : countSel l s < 6 := by
  have := art111_president_picks_three l h; obtain ⟨_, h2, h3⟩ := h; cases s <;> omega

/-- 두 쪽이 고른 재판관이 모두 찬성하면 6인에 이른다 -/
theorem art111_113_two_blocs_reach_six (l : List Selector) (h : ValidBench l) (s t : Selector) (hst : s ≠ t) :
    6 ≤ countSel l s + countSel l t := by
  have := art111_president_picks_three l h; obtain ⟨_, h2, h3⟩ := h
  cases s <;> cases t <;> simp_all

example : ValidBench [.assembly, .assembly, .assembly, .chiefJustice, .chiefJustice, .chiefJustice,
    .president, .president, .president] ∧
    ¬ ValidBench [.assembly, .assembly, .assembly, .assembly, .chiefJustice, .chiefJustice,
    .president, .president, .president] := by decide

/-- 제111조 ④ 헌법재판소장 임명 -/
structure CcPresidentAppointment where
  /-- 재판관 중에서 -/
  fromAmongJustices : Bool
  /-- 국회의 동의 (Reading: 동의 의결 정족수는 제49조 일반 정족수; Ch03 간선 요청 참조) -/
  assemblyConsent : Bool
  deriving DecidableEq, Repr

def CcPresidentAppointment.Valid (a : CcPresidentAppointment) : Prop :=
  a.fromAmongJustices = true ∧ a.assemblyConsent = true

instance (a : CcPresidentAppointment) : Decidable a.Valid := inferInstanceAs (Decidable (_ ∧ _))

example : (CcPresidentAppointment.mk true true).Valid ∧ ¬ (CcPresidentAppointment.mk false true).Valid ∧
    ¬ (CcPresidentAppointment.mk true false).Valid := by decide

def art111 : List Competence :=
  [{ holder := .organ .constitutionalCourt, modality := .power, what := "제111조 ① 각 호의 심판", ref := art 111 1 },
   { holder := .organ .president, modality := .power, what := "재판관 임명 (법관의 자격을 가진 자)", ref := art 111 2 },
   { holder := .organ .nationalAssembly, modality := .power, what := "재판관 3인 선출", ref := art 111 3 },
   { holder := .office .chiefJustice, modality := .power, what := "재판관 3인 지명", ref := art 111 3 },
   { holder := .organ .president, modality := .power, what := "헌법재판소의 장 임명 (재판관 중에서)",
     consentOf := some (.organ .nationalAssembly), ref := art 111 4 }]

/-! ## 제112조 -/

/-- 제112조 ① 임기 6년. Reading: 연임 횟수의 헌법상 한도는 없고, 조건은 법률이 정한다. -/
def ccTerm : Term := { length := .years 6, renewal := .unlimited, ref := art 112 1 }

def reappointment : Delegated Unit :=
  { ref := art 112 1, phrase := .asStatuteProvides, matter := "헌법재판소 재판관의 연임" }

theorem art112_no_constitutional_cap : ccTerm.renewal.maxTerms = none := rfl

/-- 임기 중인가. Reading: 시작일 포함, 만료일 불포함. -/
def InTerm (cal : Calendar) (start t : Date) : Prop := start ≤ t ∧ t < cal.add start ccTerm.length

instance (cal : Calendar) (s t : Date) : Decidable (InTerm cal s t) := inferInstanceAs (Decidable (_ ∧ _))

example : InTerm Calendar.naive ⟨0⟩ ⟨2189⟩ ∧ ¬ InTerm Calendar.naive ⟨0⟩ ⟨2190⟩ := by decide

/-- 제112조 ② "정치에 관여" -/
def politicalInvolvement : OpenNorm :=
  { ref := art 112 2, name := "정치 관여 금지", text := "정당에 가입하거나 정치에 관여할 수 없다" }

/-- 재판관의 행위 -/
structure JusticeConduct where
  joinedParty : Bool
  situation : Situation

/-- 제112조 ② 위반. 정당 가입은 판정 가능하고, "정치에 관여"는 개방적이다. -/
def JusticeConduct.Violates (c : JusticeConduct) : Prop :=
  c.joinedParty = true ∨ politicalInvolvement.Holds c.situation

/-- 정당 가입만으로 제112조 ② 위반이다 (해석이 필요 없다) -/
theorem art112_party_membership_violates (c : JusticeConduct) (h : c.joinedParty = true) : c.Violates := Or.inl h

/-- 제112조 ③ 파면 사유 -/
inductive RemovalGround
  | impeachment
  /-- 금고 이상의 형의 선고. Reading: 형의 경중은 형법이 정하므로 그 분류는 입력으로 받는다. -/
  | sentenceGeumgoOrHeavier
  | other
  deriving DecidableEq, Repr

def removable : RemovalGround → Bool
  | .other => false
  | _ => true

/-- 제112조 ③: 파면 사유는 두 가지뿐이다 -/
theorem art112_only_two_grounds (g : RemovalGround) (h : removable g = true) :
    g = .impeachment ∨ g = .sentenceGeumgoOrHeavier := by
  cases g <;> simp_all [removable]

/-! ## 제113조 -/

theorem upholdQuorum_passes (v : Vote) : upholdQuorum.Passes v ↔ 6 ≤ v.yes := by
  simp [upholdQuorum, Quorum.Passes]

example : upholdQuorum.Passes ⟨9, 9, 6⟩ ∧ ¬ upholdQuorum.Passes ⟨9, 9, 5⟩ := by decide

/-- 제113조 ①의 결정 종류 -/
inductive DecisionKind
  | lawUnconstitutional | impeachmentUpheld | partyDissolved | complaintUpheld
  /-- 권한쟁의 결정 (제113조 ①에 없음) -/
  | competenceDispute
  /-- 기각·각하 등 그 밖의 결정 -/
  | other
  deriving DecidableEq, Repr

/-- 제113조 ①: 6인 이상 찬성이 헌법상 필요한 결정 -/
def requiresSix : DecisionKind → Bool
  | .lawUnconstitutional | .impeachmentUpheld | .partyDissolved | .complaintUpheld => true
  | _ => false

/-- 결정이 속한 제111조 ①의 관할 -/
def DecisionKind.jurisdiction : DecisionKind → Option Jurisdiction
  | .lawUnconstitutional => some .lawReviewOnReferral
  | .impeachmentUpheld => some .impeachment
  | .partyDissolved => some .partyDissolution
  | .complaintUpheld => some .constitutionalComplaint
  | .competenceDispute => some .competenceDispute
  | .other => none

/-- 제111조 ① 4호 권한쟁의만 제113조 ①의 6인 요건 밖이다 (정족수는 제113조 ③의 법률에 맡겨진다) -/
theorem art111_113_only_dispute_unlisted :
    allJurisdictions.filter (fun j => !([DecisionKind.lawUnconstitutional, .impeachmentUpheld, .partyDissolved,
      .complaintUpheld].any (fun d => d.jurisdiction == some j))) = [.competenceDispute] := by decide

/-- 9인 전원이 심리하면 6인은 3분의 2 -/
theorem art113_full_bench_two_thirds (v : Vote) (hs : v.seated = 9) (h : upholdQuorum.Passes v) :
    TwoThirds v.yes v.seated := by
  rw [upholdQuorum_passes] at h; simp only [TwoThirds]; omega

/-- 9인 중 4인이 반대하면(찬성하지 않으면) 인용할 수 없다 -/
theorem art113_four_dissents_block (v : Vote) (hs : v.seated = 9) (hd : 4 ≤ v.seated - v.yes) :
    ¬ upholdQuorum.Passes v := by
  rw [upholdQuorum_passes]; omega

/-- 제113조 ② 규칙 제정권 -/
def ccRules : Delegated Unit :=
  { ref := art 113 2, phrase := .internalRules, matter := "심판에 관한 절차, 내부규율과 사무처리에 관한 규칙" }
/-- 제113조 ③ -/
def ccOrganization : Delegated Unit :=
  { ref := art 113 3, phrase := .byStatute, matter := "헌법재판소의 조직과 운영 기타 필요한 사항" }

/-! ## 제65조 · 제111조 · 제113조: 탄핵 전 과정 -/

/-- CORE-REQUEST 지역 대체: Ch03Assembly.impeachRule (제65조 ②)의 사본. Ch06 → Ch03 간선이 생기면 지운다. -/
def prosecutionMirror : Bool → MotionRule
  | true => { motion := .majority, resolution := { attendance := none, approval := .twoThirds, base := .seated, ref := art 65 2 } }
  | false => { motion := .oneThird, resolution := { attendance := none, approval := .majority, base := .seated, ref := art 65 2 } }

/-- 탄핵 사건 한 건 -/
structure ImpeachmentCase where
  /-- 대통령에 대한 탄핵인가 -/
  president : Bool
  sponsors : Nat
  /-- 국회 소추 표결 -/
  prosecution : Vote
  /-- 헌법재판소 표결 (seated = 심리 재판관 수) -/
  bench : Vote
  deriving DecidableEq, Repr

/-- 제65조 ②, 제111조 ① 2호, 제113조 ①, 제65조 ④: 파면에 이르는가 -/
def ImpeachmentCase.Removed (c : ImpeachmentCase) : Prop :=
  (prosecutionMirror c.president).Passes c.sponsors c.prosecution ∧ upholdQuorum.Passes c.bench

instance (c : ImpeachmentCase) : Decidable c.Removed := inferInstanceAs (Decidable (_ ∧ _))

/-- 대통령이 파면되었다면: 국회 재적 과반수 발의, 재적 3분의 2 이상 소추 찬성, 재판관 6인 이상 찬성 -/
theorem art65_113_president_removal_requires (c : ImpeachmentCase) (hp : c.president = true) (h : c.Removed) :
    Majority c.sponsors c.prosecution.seated ∧ TwoThirds c.prosecution.yes c.prosecution.seated ∧ 6 ≤ c.bench.yes := by
  obtain ⟨h1, h2⟩ := h; rw [hp] at h1; rw [upholdQuorum_passes] at h2
  simp [prosecutionMirror, MotionRule.Passes, Quorum.Passes, Base.of] at h1
  exact ⟨by simp only [Majority]; omega, by simp only [TwoThirds]; omega, h2⟩

/-- 그 밖의 공무원이 파면되었다면: 재적 3분의 1 이상 발의, 재적 과반수 소추 찬성, 재판관 6인 이상 찬성 -/
theorem art65_113_other_removal_requires (c : ImpeachmentCase) (hp : c.president = false) (h : c.Removed) :
    OneThird c.sponsors c.prosecution.seated ∧ Majority c.prosecution.yes c.prosecution.seated ∧ 6 ≤ c.bench.yes := by
  obtain ⟨h1, h2⟩ := h; rw [hp] at h1; rw [upholdQuorum_passes] at h2
  simp [prosecutionMirror, MotionRule.Passes, Quorum.Passes, Base.of] at h1
  exact ⟨by simp only [OneThird]; omega, by simp only [Majority]; omega, h2⟩

/-- 국회가 만장일치로 소추해도 재판관 4인이 찬성하지 않으면 파면되지 않는다 -/
theorem art65_113_court_can_block (c : ImpeachmentCase) (hs : c.bench.seated = 9)
    (hd : 4 ≤ c.bench.seated - c.bench.yes) : ¬ c.Removed :=
  fun h => art113_four_dissents_block c.bench hs hd h.2

/-- 재판관이 5인 이하로 심리하면 어떤 소추도 파면에 이르지 못한다 -/
theorem art65_113_short_bench_no_removal (c : ImpeachmentCase) (hw : c.bench.WellFormed) (hs : c.bench.seated ≤ 5) :
    ¬ c.Removed := fun h => five_sitting_impossible c.bench hw hs h.2

example : ImpeachmentCase.Removed ⟨true, 151, ⟨300, 300, 200⟩, ⟨9, 9, 6⟩⟩ ∧
    ¬ ImpeachmentCase.Removed ⟨true, 151, ⟨300, 300, 199⟩, ⟨9, 9, 9⟩⟩ ∧
    ¬ ImpeachmentCase.Removed ⟨true, 151, ⟨300, 300, 300⟩, ⟨9, 9, 5⟩⟩ := by decide

/-! # 단위 점검 -/

def delegations : List Ref := [complaintScope.ref, reappointment.ref, ccRules.ref, ccOrganization.ref]

theorem delegations_match_sites :
    delegations.map (fun r => (r.art, r.para, r.item)) =
      (Text.delegationSites.filter (fun d => d.part == .main && 111 ≤ d.article && d.article ≤ 113)).map
        (fun d => (d.article, d.paragraph, d.item)) := by decide +kernel

theorem refs_exist :
    List.all (art111.map (·.ref) ++ allJurisdictions.map (·.ref) ++ delegations ++
      [ccTerm.ref, upholdQuorum.ref, art 65 2, art 65 4]) Text.refExists = true := by decide +kernel

#guard [politicalInvolvement].all (fun n => Text.quotes n.ref n.text)

theorem done_complete : done = workList.map (·.1) := by decide

end KoreaConstitution.Ch06ConstitutionalCourt
