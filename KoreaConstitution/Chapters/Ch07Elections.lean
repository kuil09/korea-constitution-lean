-- CORE-REQUEST: Core 권한 데이터 타입(Actor/Modality/Competence; Ch03Assembly 의 요청과 같음). 지금은 이 파일의 지역 사본.
-- CORE-REQUEST: Organ 에 관계 행정기관(제115조), 정당(제114조 ①·제116조 ②), 후보자(제116조 ②)를 둘 자리. 지금은 PendingActor.
import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제7장 선거관리

작업 단위: 3개조 (증명 1, 구조 2, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch07Elections

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (114, .provable),
  (115, .structureOnly),
  (116, .structureOnly)]

theorem workList_matches : workList = Text.classesOfChapter 7 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [114, 115, 116]

/-!
## 제114조 [증명]

①선거와 국민투표의 공정한 관리 및 정당에 관한 사무를 처리하기 위하여 선거관리위원회를 둔다.
②중앙선거관리위원회는 대통령이 임명하는 3인, 국회에서 선출하는 3인과 대법원장이 지명하는 3인의 위원으로 구성한다. 위원장은 위원 중에서 호선한다.
③위원의 임기는 6년으로 한다.
④위원은 정당에 가입하거나 정치에 관여할 수 없다.
⑤위원은 탄핵 또는 금고 이상의 형의 선고에 의하지 아니하고는 파면되지 아니한다.
⑥중앙선거관리위원회는 법령의 범위 안에서 선거관리ㆍ국민투표관리 또는 정당사무에 관한 규칙을 제정할 수 있으며, 법률에 저촉되지 아니하는 범위 안에서 내부규율에 관한 규칙을 제정할 수 있다.
⑦각급 선거관리위원회의 조직ㆍ직무범위 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제115조 [구조]

①각급 선거관리위원회는 선거인명부의 작성 등 선거사무와 국민투표사무에 관하여 관계 행정기관에 필요한 지시를 할 수 있다.
②제1항의 지시를 받은 당해 행정기관은 이에 응하여야 한다.
-/

/-!
## 제116조 [구조]

①선거운동은 각급 선거관리위원회의 관리하에 법률이 정하는 범위 안에서 하되, 균등한 기회가 보장되어야 한다.
②선거에 관한 경비는 법률이 정하는 경우를 제외하고는 정당 또는 후보자에게 부담시킬 수 없다.
-/

/-! ## 지역 대체 (CORE-REQUEST 참조) -/

/-- CORE-REQUEST 지역 대체: core 의 Organ·Office 에 없는 주체 -/
inductive PendingActor
  /-- 관계 행정기관 (제115조) -/
  | relevantAgency
  /-- 정당 (제114조 ①, 제116조 ②) -/
  | politicalParty
  /-- 후보자 (제116조 ②) -/
  | candidate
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

/-! ## 제114조 [증명] -/

/-- 제114조 ① 선거관리위원회의 사무 -/
inductive NecAffair | elections | referenda | partyAffairs
  deriving DecidableEq, Repr

/-- 제114조 ① "공정한 관리" -/
def fairManagement : OpenNorm :=
  { ref := art 114 1, name := "공정한 관리", text := "선거와 국민투표의 공정한 관리" }

/-- 중앙선거관리위원회 위원을 고르는 쪽과 방식 -/
inductive NecSelector
  /-- 대통령이 임명 -/
  | president
  /-- 국회에서 선출 -/
  | assembly
  /-- 대법원장이 지명 -/
  | chiefJustice
  deriving DecidableEq, Repr

/-- 제114조 ② 몫 -/
def necShare : NecSelector → Nat
  | .president => 3
  | .assembly => 3
  | .chiefJustice => 3

def necSelectors : List NecSelector := [.president, .assembly, .chiefJustice]

/-- 제114조 ② 위원 수 -/
def necSize : Nat := (necSelectors.map necShare).sum

theorem art114_nine_members : necSize = 9 := rfl

/-- 제114조 ②: 어느 한쪽이 고른 위원도 과반수가 되지 못한다 -/
theorem art114_no_bloc_majority (s : NecSelector) : ¬ Majority (necShare s) necSize := by
  cases s <;> decide

/-- 제114조 ②: 서로 다른 두 쪽이 고른 위원을 합치면 과반수다 -/
theorem art114_two_blocs_majority (s t : NecSelector) (h : s ≠ t) : Majority (necShare s + necShare t) necSize := by
  cases s <;> cases t <;> simp_all <;> decide

-- 9인 중 과반수 문턱: 5는 넘고 4는 못 넘는다
example : Majority 5 necSize ∧ ¬ Majority 4 necSize := by decide

/-- 제114조 ② 후단: 위원장은 위원 중에서 호선 -/
structure ChairElection where
  chairIsMember : Bool
  electedByMembers : Bool
  deriving DecidableEq, Repr

def ChairElection.Valid (c : ChairElection) : Prop := c.chairIsMember = true ∧ c.electedByMembers = true

instance (c : ChairElection) : Decidable c.Valid := inferInstanceAs (Decidable (_ ∧ _))

example : (ChairElection.mk true true).Valid ∧ ¬ (ChairElection.mk false true).Valid := by decide

/-- 위원장은 위원이므로, 위원장도 제114조 ③~⑤의 적용을 받는다 -/
theorem art114_chair_is_member (c : ChairElection) (h : c.Valid) : c.chairIsMember = true := h.1

/-- 제114조 ③ 위원 임기 6년. Reading: 연임에 관해 헌법은 말하지 않는다. -/
def necTerm : Term := { length := .years 6, renewal := .unspecified, ref := art 114 3 }

def InTerm (cal : Calendar) (start t : Date) : Prop := start ≤ t ∧ t < cal.add start necTerm.length

instance (cal : Calendar) (s t : Date) : Decidable (InTerm cal s t) := inferInstanceAs (Decidable (_ ∧ _))

theorem art114_term_end_not_before_start (cal : Calendar) (s : Date) : s ≤ cal.add s necTerm.length := cal.mono _ _

example : InTerm Calendar.naive ⟨0⟩ ⟨2189⟩ ∧ ¬ InTerm Calendar.naive ⟨0⟩ ⟨2190⟩ := by decide

/-- 제114조 ④ "정치에 관여" -/
def politicalInvolvement : OpenNorm :=
  { ref := art 114 4, name := "정치 관여 금지", text := "위원은 정당에 가입하거나 정치에 관여할 수 없다" }

structure MemberConduct where
  joinedParty : Bool
  situation : Situation

def MemberConduct.Violates (c : MemberConduct) : Prop := c.joinedParty = true ∨ politicalInvolvement.Holds c.situation

theorem art114_party_membership_violates (c : MemberConduct) (h : c.joinedParty = true) : c.Violates := Or.inl h

/-- 제114조 ⑤ 파면 사유. Reading: "금고 이상의 형"의 분류는 형법이 정하므로 입력으로 받는다. -/
inductive RemovalGround | impeachment | sentenceGeumgoOrHeavier | other
  deriving DecidableEq, Repr

def removable : RemovalGround → Bool
  | .other => false
  | _ => true

theorem art114_only_two_grounds (g : RemovalGround) (h : removable g = true) :
    g = .impeachment ∨ g = .sentenceGeumgoOrHeavier := by
  cases g <;> simp_all [removable]

/-- 제114조 ⑥ 규칙의 한계 -/
inductive RuleBound
  /-- "법령의 범위 안에서" (선거관리·국민투표관리·정당사무 규칙) -/
  | withinLawsAndDecrees
  /-- "법률에 저촉되지 아니하는 범위 안에서" (내부규율 규칙) -/
  | notContraryToStatute
  deriving DecidableEq, Repr

/-- 규칙이 넘지 말아야 할 상위 규범: 법률만인가(false), 대통령령 등 명령까지인가(true) -/
def RuleBound.includesDecrees : RuleBound → Bool
  | .withinLawsAndDecrees => true
  | .notContraryToStatute => false

/-- 제114조 ⑥: 대외 규칙은 법률뿐 아니라 명령에도 묶이고, 내부규율 규칙은 법률에만 묶인다 -/
theorem art114_rule_bounds_differ :
    RuleBound.withinLawsAndDecrees.includesDecrees = true ∧ RuleBound.notContraryToStatute.includesDecrees = false :=
  ⟨rfl, rfl⟩

def managementRules : Delegated RuleBound :=
  { ref := art 114 6, phrase := .internalRules, matter := "선거관리ㆍ국민투표관리 또는 정당사무에 관한 규칙",
    constraint := fun b => b = .withinLawsAndDecrees }
def internalRules : Delegated RuleBound :=
  { ref := art 114 6, phrase := .internalRules, matter := "내부규율에 관한 규칙",
    constraint := fun b => b = .notContraryToStatute }

/-- 제114조 ⑦ -/
def lowerCommissions : Delegated Unit :=
  { ref := art 114 7, phrase := .byStatute, matter := "각급 선거관리위원회의 조직ㆍ직무범위 기타 필요한 사항" }

def art114 : List Competence :=
  [{ holder := .organ .necCentral, modality := .power, what := "선거와 국민투표의 관리 및 정당에 관한 사무", ref := art 114 1 },
   { holder := .organ .president, modality := .power, what := "위원 3인 임명", ref := art 114 2 },
   { holder := .organ .nationalAssembly, modality := .power, what := "위원 3인 선출", ref := art 114 2 },
   { holder := .office .chiefJustice, modality := .power, what := "위원 3인 지명", ref := art 114 2 },
   { holder := .office .necMember, modality := .power, what := "위원장 호선", ref := art 114 2 },
   { holder := .office .necMember, modality := .prohibition, what := "정당 가입, 정치 관여", ref := art 114 4 },
   { holder := .organ .necCentral, modality := .power, what := "규칙 제정", ref := art 114 6 }]

/-! ## 제115조 [구조] -/

/-- 제115조 ① 지시의 대상 사무 -/
inductive InstructionScope
  /-- 선거인명부의 작성 등 선거사무 -/
  | electionAffairs
  /-- 국민투표사무 -/
  | referendumAffairs
  | other
  deriving DecidableEq, Repr

/-- 제115조 ②: 지시를 받은 행정기관이 응하여야 하는가 -/
def mustComply : InstructionScope → Bool
  | .other => false
  | _ => true

theorem art115_binding (s : InstructionScope) (h : s ≠ .other) : mustComply s = true := by
  cases s <;> simp_all [mustComply]

def art115 : List Competence :=
  [{ holder := .organ .necLower, modality := .power, what := "선거사무와 국민투표사무에 관한 필요한 지시",
     toward := some (.pending .relevantAgency), ref := art 115 1 },
   { holder := .pending .relevantAgency, modality := .duty, what := "지시에 응함",
     onProposalOf := some (.organ .necLower), ref := art 115 2 }]

/-! ## 제116조 [구조] -/

def campaignRange : Delegated Unit :=
  { ref := art 116 1, phrase := .statuteDefined, matter := "선거운동의 범위" }

/-- 제116조 ① "균등한 기회" -/
def equalOpportunity : OpenNorm :=
  { ref := art 116 1, name := "선거운동의 균등한 기회", text := "균등한 기회가 보장되어야 한다" }

/-- 제116조 ②: 정당·후보자에게 경비를 부담시킬 수 있는 경우 (법률이 정함) -/
def costExceptions : Delegated (List String) :=
  { ref := art 116 2, phrase := .statuteDefined, matter := "정당 또는 후보자에게 부담시킬 수 있는 선거 경비" }

def MayCharge (s : Statute costExceptions) (item : String) : Prop := item ∈ s.value

instance (s : Statute costExceptions) (i : String) : Decidable (MayCharge s i) := inferInstanceAs (Decidable (i ∈ s.value))

/-- 법률이 정하지 않은 경비는 부담시킬 수 없다 -/
theorem art116_default_no_charge (s : Statute costExceptions) (i : String) (h : i ∉ s.value) : ¬ MayCharge s i := h

example : ¬ MayCharge ⟨[], "예시"⟩ "기탁금" ∧ MayCharge ⟨["기탁금"], "예시"⟩ "기탁금" := by decide

def art116 : List Competence :=
  [{ holder := .organ .necLower, modality := .power, what := "선거운동의 관리", ref := art 116 1 },
   { holder := .organ .government, modality := .prohibition,
     what := "법률이 정하는 경우 외에 선거 경비를 정당 또는 후보자에게 부담시킴",
     toward := some (.pending .candidate), ref := art 116 2 }]

/-! # 단위 점검 -/

def delegations : List Ref := [managementRules.ref, internalRules.ref, lowerCommissions.ref, campaignRange.ref, costExceptions.ref]

theorem delegations_match_sites :
    delegations.map (fun r => (r.art, r.para, r.item)) =
      (Text.delegationSites.filter (fun d => d.part == .main && 114 ≤ d.article && d.article ≤ 116)).map
        (fun d => (d.article, d.paragraph, d.item)) := by decide +kernel

def competences : List Competence := art114 ++ art115 ++ art116

theorem refs_exist :
    List.all (competences.map (·.ref) ++ delegations ++ [necTerm.ref]) Text.refExists = true := by decide +kernel

theorem structure_articles_have_competences :
    [115, 116].all (fun a => competences.any (·.ref.art == a)) = true := by decide

#guard [fairManagement, politicalInvolvement, equalOpportunity].all (fun n => Text.quotes n.ref n.text)

theorem done_complete : done = workList.map (·.1) := by decide

end KoreaConstitution.Ch07Elections
