-- CORE-REQUEST: Core 권한 데이터 타입(Actor/Modality/Competence; Ch03Assembly 의 요청과 같음). 지금은 이 파일의 지역 사본.
-- CORE-REQUEST: Office 에 지방자치단체의 장(제118조 ②)을 추가해 달라. 지금은 PendingActor.localHead.
import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제8장 지방자치

작업 단위: 2개조 (증명 0, 구조 2, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch08LocalAutonomy

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (117, .structureOnly),
  (118, .structureOnly)]

theorem workList_matches : workList = Text.classesOfChapter 8 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [117, 118]

/-!
## 제117조 [구조]

①지방자치단체는 주민의 복리에 관한 사무를 처리하고 재산을 관리하며, 법령의 범위 안에서 자치에 관한 규정을 제정할 수 있다.
②지방자치단체의 종류는 법률로 정한다.
-/

/-!
## 제118조 [구조]

①지방자치단체에 의회를 둔다.
②지방의회의 조직ㆍ권한ㆍ의원선거와 지방자치단체의 장의 선임방법 기타 지방자치단체의 조직과 운영에 관한 사항은 법률로 정한다.
-/

/-! ## 지역 대체 (CORE-REQUEST 참조) -/

/-- CORE-REQUEST 지역 대체: core 의 Organ·Office 에 없는 주체 -/
inductive PendingActor
  /-- 지방자치단체의 장 (제118조 ②) -/
  | localHead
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

/-! ## 제117조 [구조] -/

def art117 : List Competence :=
  [{ holder := .organ .localGovernment, modality := .power, what := "주민의 복리에 관한 사무 처리", ref := art 117 1 },
   { holder := .organ .localGovernment, modality := .power, what := "재산 관리", ref := art 117 1 },
   { holder := .organ .localGovernment, modality := .power, what := "법령의 범위 안에서 자치에 관한 규정 제정",
     ref := art 117 1 }]

/-- 제117조 ① "주민의 복리에 관한 사무" -/
def residentWelfare : OpenNorm :=
  { ref := art 117 1, name := "주민의 복리에 관한 사무", text := "주민의 복리에 관한 사무를 처리하고" }

/-- 자치 규정 한 건 -/
structure LocalRegulation where
  /-- 법률 또는 명령(법령)에 어긋나는가 -/
  conflictsWithLawsOrDecrees : Bool
  deriving DecidableEq, Repr

/-- 제117조 ①: 법령의 범위 안의 자치 규정인가 -/
def LocalRegulation.WithinScope (r : LocalRegulation) : Prop := r.conflictsWithLawsOrDecrees = false

instance (r : LocalRegulation) : Decidable r.WithinScope := inferInstanceAs (Decidable (_ = _))

theorem art117_conflicting_regulation_outside (r : LocalRegulation) (h : r.conflictsWithLawsOrDecrees = true) :
    ¬ r.WithinScope := by
  intro h'; rw [LocalRegulation.WithinScope, h] at h'; exact Bool.noConfusion h'

/-- 제117조 ② -/
def localKinds : Delegated (List String) :=
  { ref := art 117 2, phrase := .byStatute, matter := "지방자치단체의 종류" }

/-! ## 제118조 [구조] -/

/-- 제118조 ②가 법률에 맡긴 사항 -/
inductive LocalMatter | councilOrganization | councilPowers | councilElection | headSelection | otherOrganization
  deriving DecidableEq, Repr

def localMatters : List LocalMatter :=
  [.councilOrganization, .councilPowers, .councilElection, .headSelection, .otherOrganization]

/-- 제118조 ②: 하나의 위임 문구가 다섯 사항을 맡긴다 -/
def localOrganization : Delegated (LocalMatter → String) :=
  { ref := art 118 2, phrase := .byStatute,
    matter := "지방의회의 조직ㆍ권한ㆍ의원선거와 지방자치단체의 장의 선임방법 기타 조직과 운영에 관한 사항" }

/-- 헌법은 제118조 ②의 법률 내용에 조건을 걸지 않는다 (예: 장의 선임방법) -/
theorem art118_statute_unconstrained (s : Statute localOrganization) : s.Respects := trivial

/-- 지방자치단체 한 곳의 구성 -/
structure LocalSetup where
  hasCouncil : Bool
  deriving DecidableEq, Repr

/-- 제118조 ①: 의회를 둔다 -/
def LocalSetup.Valid (l : LocalSetup) : Prop := l.hasCouncil = true

instance (l : LocalSetup) : Decidable l.Valid := inferInstanceAs (Decidable (_ = _))

/-- 제118조 ①은 법률로도 바꿀 수 없다: 의회 없는 구성은 어떤 위임 법률 아래서도 위헌 -/
theorem art118_council_mandatory (_s : Statute localOrganization) (l : LocalSetup) (h : l.hasCouncil = false) :
    ¬ l.Valid := by
  intro h'; rw [LocalSetup.Valid, h] at h'; exact Bool.noConfusion h'

def art118 : List Competence :=
  [{ holder := .organ .localGovernment, modality := .duty, what := "의회를 둠", ref := art 118 1 },
   { holder := .pending .localHead, modality := .power, what := "지방자치단체의 장 (선임방법은 법률)", ref := art 118 2 }]

/-! # 단위 점검 -/

def delegations : List Ref := [localKinds.ref, localOrganization.ref]

theorem delegations_match_sites :
    delegations.map (fun r => (r.art, r.para, r.item)) =
      (Text.delegationSites.filter (fun d => d.part == .main && 117 ≤ d.article && d.article ≤ 118)).map
        (fun d => (d.article, d.paragraph, d.item)) := by decide +kernel

def competences : List Competence := art117 ++ art118

theorem refs_exist : List.all (competences.map (·.ref) ++ delegations) Text.refExists = true := by decide +kernel

theorem structure_articles_have_competences :
    [117, 118].all (fun a => competences.any (·.ref.art == a)) = true := by decide

#guard [residentWelfare].all (fun n => Text.quotes n.ref n.text)

theorem done_complete : done = workList.map (·.1) := by decide

end KoreaConstitution.Ch08LocalAutonomy
