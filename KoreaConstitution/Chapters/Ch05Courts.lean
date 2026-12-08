import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
-- CORE-REQUEST: Organ.lowerCourts (각급법원, 제101조 ②, 제102조 ③). Stand-in: Ch05Courts.Actor.lowerCourts.
-- CORE-REQUEST: Organ.justicesConference (대법관회의, 제104조 ③). Stand-in: Ch05Courts.Actor.justicesConference.
-- CORE-REQUEST: Office.lowerJudge ("대법원장과 대법관이 아닌 법관", 제104조 ③, 제105조 ③). Stand-in: Ch05Courts.JudgeRank.lowerJudge, which maps to Office.judge.
-- CORE-REQUEST: shared Actor / Modality / Provision types ("who holds which power or duty" as data). Stand-in: Ch05Courts.Actor, Modality, Provision.
-- CORE-REQUEST: Decidable instances for Within, AtLeastAfter, NoLaterThanBefore (Core/Time.lean). Stand-in: local instances in Ch05Courts.
-- CORE-REQUEST: a delegation-site counting helper (Text.delegationSitesOf : Part → Nat → List (Nat × Nat)). Stand-in: Ch05Courts.sitesOf.
/-!
# 제5장 법원

작업 단위: 10개조 (증명 1, 구조 8, 술어 1).
규칙은 CONTRIBUTING.md. 조문 원문은 'KoreaConstitution.Text'에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.

구성
* 지역 어휘: 'Actor', 'Modality', 'Provision', 'JudgeRank' (core에 없는 기관·직위의 임시 대역)
* 제101~103조: 사법권의 귀속, 조직, 심판의 독립 (구조와 술어)
* 제104조: 임명 연쇄 (제청 → 동의 → 임명), 순서와 행위자를 정리로 증명
* 제105조: 임기와 정년 (증명 조): 임기, 연임 한도, 정년 위임, 달력에 대한 임기 창
* 제106조: 신분 보장 (파면·불리한 처분의 사유 표)
* 제107조: 위헌 심사 권한 배분과 행정심판
* 제108조: 대법원 규칙 제정권과 한계
* 제109조: 재판 공개와 비공개 결정
* 제110조: 군사법원, 비상계엄 단심의 두 읽기
-/
namespace KoreaConstitution.Ch05Courts

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (101, .structureOnly),
  (102, .structureOnly),
  (103, .predicateOnly),
  (104, .structureOnly),
  (105, .provable),
  (106, .structureOnly),
  (107, .structureOnly),
  (108, .structureOnly),
  (109, .structureOnly),
  (110, .structureOnly)]

theorem workList_matches : workList = Text.classesOfChapter 5 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [101, 102, 103, 104, 105, 106, 107, 108, 109, 110]

/-! ## 지역 어휘 (core 요청 전까지의 대역) -/

/-- 행위자: core의 'Organ'과 'Office'를 감싸고, core에 없는 둘만 더한다. -/
inductive Actor
  | organ (o : Organ)
  | office (o : Office)
  /-- 각급법원 (제101조 ②) -/
  | lowerCourts
  /-- 대법관회의 (제104조 ③) -/
  | justicesConference
  deriving DecidableEq, Repr

/-- 권한·의무의 양태 -/
inductive Modality
  /-- "속한다", "가진다" -/
  | holds
  /-- "~한다", "~하여야 한다" -/
  | must
  /-- "~할 수 있다", "둘 수 있다" -/
  | may
  /-- "~할 수 없다" -/
  | mustNot
  deriving DecidableEq, Repr

/-- 누가 무엇을 하는가 하나 -/
structure Provision where
  ref : Ref
  subject : Actor
  modality : Modality
  what : String
  deriving DecidableEq, Repr

/-- 사람 번호 (법률이 자격·퇴직 요건을 정할 때 쓰는 술어의 인자). 사람 타입은 core에 없다. -/
abbrev PersonId := Nat

/-- 법관의 직급. core의 'Office'에는 "대법원장과 대법관이 아닌 법관"이 따로 없어서
    'lowerJudge'를 'Office.judge'로 대응시킨다. -/
inductive JudgeRank
  | chiefJustice
  | justice
  | lowerJudge
  deriving DecidableEq, Repr, Inhabited

def JudgeRank.office : JudgeRank → Office
  | .chiefJustice => .chiefJustice
  | .justice => .supremeJustice
  | .lowerJudge => .judge

def JudgeRank.all : List JudgeRank := [.chiefJustice, .justice, .lowerJudge]

theorem JudgeRank.mem_all (r : JudgeRank) : r ∈ JudgeRank.all := by cases r <;> decide

/-- 모든 직급은 법관이므로 소속 기관은 대법원 또는 법원이다 (core의 'Office.organ'). -/
theorem JudgeRank.office_organ_is_court (r : JudgeRank) :
    r.office.organ = some Organ.supremeCourt ∨ r.office.organ = some Organ.courts := by
  cases r <;> decide

/-- 위임 자리 점검용: 이 조에 대해 생성된 위임 자리의 (항, 호) 목록 (본문만) -/
def sitesOf (n : Nat) : List (Nat × Nat) :=
  (Text.delegationSites.filter (fun s => s.part == Part.main && s.article == n)).map
    (fun s => (s.paragraph, s.item))

/-- 'Within', 'AtLeastAfter', 'NoLaterThanBefore'의 판정 가능성 (core 요청 전까지의 대역) -/
instance (cal : Calendar) (a : Date) (s : Span) (t : Date) : Decidable (Within cal a s t) :=
  inferInstanceAs (Decidable (a ≤ t ∧ t ≤ cal.add a s))

/-! ## 제101조 [구조] -/

/-- 제101조 ① 사법권의 귀속과 ② 조직 -/
def art101Provisions : List Provision := [
  ⟨art 101 1, .organ .courts, .holds, "사법권"⟩,
  ⟨art 101 2, .organ .courts, .must, "최고법원인 대법원과 각급법원으로 조직된다"⟩]

/-- 제101조 ②: 법원의 층위. 첫째가 최고법원이다. -/
def courtTiers : List Actor := [.organ .supremeCourt, .lowerCourts]

/-- 제101조 ①: 법원은 법관으로 구성된다. -/
structure Composition where
  ref : Ref
  body : Organ
  members : List Office
  deriving DecidableEq, Repr

def judicialPowerBody : Composition := ⟨art 101 1, .courts, [.judge]⟩

/-- 제101조 ③: 법관의 자격은 법률로 정한다. 법률은 직급별로 사람이 자격을 갖추는지 정한다. -/
def judgeQualification : Delegated (JudgeRank → PersonId → Prop) :=
  { ref := art 101 3, phrase := .byStatute, matter := "법관의 자격" }

/-- 제101조 ①: 사법권은 법원에 속하고 법원의 구성원은 법관뿐이다. -/
theorem art101_judicial_power_held_by_courts :
    (art101Provisions.head?.map (·.subject)) = some (Actor.organ .courts) := by decide

theorem art101_courts_composed_of_judges :
    ∀ o ∈ judicialPowerBody.members, o.organ = some judicialPowerBody.body := by decide

/-- 제101조 ②: 최고법원은 대법원이고 그 아래가 각급법원이다. -/
theorem art101_supreme_court_is_top : courtTiers.head? = some (Actor.organ .supremeCourt) := by decide

/-- 제101조 ③: 어떤 법률이 와도 헌법은 자격의 내용을 정하지 않는다 (제약이 없으므로 항상 'Respects'). -/
theorem art101_qualification_left_to_statute (s : Statute judgeQualification) : s.Respects := trivial

/-! ## 제102조 [구조] -/

def art102Provisions : List Provision := [
  ⟨art 102 1, .organ .supremeCourt, .may, "부를 둘 수 있다"⟩,
  ⟨art 102 2, .organ .supremeCourt, .must, "대법관을 둔다"⟩,
  ⟨art 102 2, .organ .supremeCourt, .may, "법률이 정하는 바에 의하여 대법관이 아닌 법관을 둘 수 있다"⟩]

/-- 제102조 ②: 법률이 정하는 바에 의하여 대법원에 두는 대법관 아닌 법관의 수 (0이면 두지 않음) -/
def nonJusticeJudgesOnSupremeCourt : Delegated Nat :=
  { ref := art 102 2, phrase := .asStatuteProvides, matter := "대법원에 두는 대법관이 아닌 법관" }

/-- 제102조 ③: 대법원과 각급법원의 조직 (법률이 정하는 조직 단위 이름) -/
structure CourtOrg where
  units : List String
  deriving DecidableEq, Repr

def courtOrganization : Delegated (Actor → CourtOrg) :=
  { ref := art 102 3, phrase := .byStatute, matter := "대법원과 각급법원의 조직" }

/-- 제102조 ②: 대법관을 두는 것은 의무이고 대법관 아닌 법관은 임의다. -/
theorem art102_justices_required_others_optional :
    (art102Provisions.filter (fun p => p.ref.para == 2)).map (·.modality) = [Modality.must, Modality.may] := by decide

/-- 제102조 ①: 부는 임의다. -/
theorem art102_chambers_optional : (art102Provisions.head?.map (·.modality)) = some Modality.may := by decide

/-! ## 제103조 [술어] -/

def lawBound : OpenNorm :=
  { ref := art 103, name := "헌법과 법률에 의한 심판", text := "헌법과 법률에 의하여" }
def conscience : OpenNorm :=
  { ref := art 103, name := "양심에 따른 심판", text := "그 양심에 따라" }
def independence : OpenNorm :=
  { ref := art 103, name := "독립한 심판", text := "독립하여" }

def art103Norms : List OpenNorm := [lawBound, conscience, independence]

/-- 제103조: 법관이 헌법과 법률에 구속되는 점에서 법률이 채울 자리 (심판의 기준이 되는 법률의 이름) -/
def adjudicationLaw : Delegated (List String) :=
  { ref := art 103, phrase := .byStatuteMeans, matter := "심판의 기준이 되는 법률" }

/-- 제103조: 이 조의 의무자는 모든 직급의 법관이다 (판정 가능한 부분). -/
def art103Binds : JudgeRank → Bool := fun _ => true

/-- 제103조가 요구하는 것: 세 규범이 같은 상황에서 모두 충족된다 (가정으로만 쓴다). -/
def AdjudicatesProperly (s : Situation) : Prop :=
  lawBound.Holds s ∧ conscience.Holds s ∧ independence.Holds s

theorem art103_binds_every_rank : ∀ r : JudgeRank, art103Binds r = true := by intro r; rfl

theorem art103_requires_each_norm (s : Situation) (h : AdjudicatesProperly s) :
    lawBound.Holds s ∧ conscience.Holds s ∧ independence.Holds s := h

/-- 제103조: 세 규범 가운데 하나라도 충족되지 않으면 올바른 심판이 아니다. -/
theorem art103_fails_if_independence_fails (s : Situation) (h : ¬ independence.Holds s) :
    ¬ AdjudicatesProperly s := fun hp => h hp.2.2

/-! ## 제104조 [구조] 임명 연쇄 -/

inductive Act
  | propose
  | consent
  | appoint
  deriving DecidableEq, Repr

/-- 연쇄 안의 순서: 제청 < 동의 < 임명 -/
def Act.rank : Act → Nat
  | .propose => 0
  | .consent => 1
  | .appoint => 2

structure Step where
  act : Act
  who : Actor
  deriving DecidableEq, Repr

structure AppointmentChain where
  ref : Ref
  rank : JudgeRank
  steps : List Step
  deriving DecidableEq, Repr

/-- 제104조: 직급별 임명 연쇄
    ① 대법원장: 국회의 동의 → 대통령 임명
    ② 대법관: 대법원장 제청 → 국회의 동의 → 대통령 임명
    ③ 그 밖의 법관: 대법관회의의 동의 → 대법원장 임명 -/
def chain : JudgeRank → AppointmentChain
  | .chiefJustice =>
    { ref := art 104 1
      rank := .chiefJustice
      steps := [⟨.consent, .organ .nationalAssembly⟩, ⟨.appoint, .organ .president⟩] }
  | .justice =>
    { ref := art 104 2
      rank := .justice
      steps := [⟨.propose, .office .chiefJustice⟩, ⟨.consent, .organ .nationalAssembly⟩,
                ⟨.appoint, .organ .president⟩] }
  | .lowerJudge =>
    { ref := art 104 3
      rank := .lowerJudge
      steps := [⟨.consent, .justicesConference⟩, ⟨.appoint, .office .chiefJustice⟩] }

def strictlyIncreasing : List Nat → Bool
  | a :: b :: t => decide (a < b) && strictlyIncreasing (b :: t)
  | _ => true

/-- 단계의 순서가 제청, 동의, 임명 순이고 같은 단계는 한 번뿐인가 -/
def AppointmentChain.ordered (c : AppointmentChain) : Bool :=
  strictlyIncreasing (c.steps.map (·.act.rank))

def AppointmentChain.actorsFor (c : AppointmentChain) (a : Act) : List Actor :=
  (c.steps.filter (fun s => s.act == a)).map (·.who)

/-- 연쇄의 모든 단계가 이루어졌는가 -/
def AppointmentChain.Completed (c : AppointmentChain) (done : List Step) : Prop :=
  ∀ s ∈ c.steps, s ∈ done

theorem art104_chains_ordered : ∀ r : JudgeRank, (chain r).ordered = true := by
  intro r; cases r <;> decide

theorem art104_exactly_one_appointer :
    ∀ r : JudgeRank, ((chain r).actorsFor .appoint).length = 1 := by
  intro r; cases r <;> decide

theorem art104_president_appoints_top_two :
    (chain .chiefJustice).actorsFor .appoint = [Actor.organ .president] ∧
    (chain .justice).actorsFor .appoint = [Actor.organ .president] := by decide

theorem art104_chief_justice_appoints_lower_judges :
    (chain .lowerJudge).actorsFor .appoint = [Actor.office .chiefJustice] := by decide

/-- 제104조: 국회의 동의가 필요한 직급은 대법원장과 대법관뿐이다. -/
theorem art104_assembly_consent_iff (r : JudgeRank) :
    Actor.organ .nationalAssembly ∈ (chain r).actorsFor .consent ↔ r ≠ .lowerJudge := by
  cases r <;> decide

/-- 제104조 ②: 대법관은 대법원장의 제청이 있어야 하고, 대법원장 자신은 제청 없이 임명된다. -/
theorem art104_only_justices_need_proposal :
    ∀ r : JudgeRank, ((chain r).actorsFor .propose ≠ []) ↔ r = .justice := by
  intro r; cases r <;> decide

theorem art104_proposer_is_chief_justice :
    (chain .justice).actorsFor .propose = [Actor.office .chiefJustice] := by decide

/-- 제104조 ②: 제청자(대법원장)는 대법원 소속이다 (core의 'Office.organ'). -/
theorem art104_proposer_belongs_to_supreme_court :
    Office.organ .chiefJustice = some Organ.supremeCourt := by decide

/-- 제104조: 연쇄는 동의 없이 완료되지 않는다 (국회 동의 단계가 빠지면 대법원장·대법관 임명이 안 된다). -/
theorem art104_top_two_not_complete_without_assembly (r : JudgeRank) (hr : r ≠ .lowerJudge)
    (done : List Step) (h : ⟨Act.consent, Actor.organ .nationalAssembly⟩ ∉ done) :
    ¬ (chain r).Completed done := by
  intro hc
  apply h
  apply hc
  cases r
  · decide
  · decide
  · exact absurd rfl hr

/-- 제104조 ③: 대법관회의의 동의 없이는 그 밖의 법관 임명이 완료되지 않는다. -/
theorem art104_lower_judges_not_complete_without_conference (done : List Step)
    (h : ⟨Act.consent, Actor.justicesConference⟩ ∉ done) :
    ¬ (chain .lowerJudge).Completed done := by
  intro hc; exact h (hc _ (by decide))

/-! ## 제105조 [증명] 임기와 정년 -/

/-- 제105조 ①: 대법원장 임기 6년, 중임 불가 -/
def chiefJusticeTerm : Term := { length := .years 6, renewal := .none, ref := art 105 1 }

/-- 제105조 ②: 대법관 임기 6년, 법률이 정하는 바에 따라 연임 가능.
    Reading: 헌법은 연임 횟수의 상한을 정하지 않는다 ('Renewal.unlimited'). 상한과 조건은 아래 위임에서 법률이 채운다. -/
def justiceTerm : Term := { length := .years 6, renewal := .unlimited, ref := art 105 2 }

/-- 제105조 ③: 그 밖의 법관 임기 10년, 법률이 정하는 바에 따라 연임 가능 -/
def lowerJudgeTerm : Term := { length := .years 10, renewal := .unlimited, ref := art 105 3 }

def termOf : JudgeRank → Term
  | .chiefJustice => chiefJusticeTerm
  | .justice => justiceTerm
  | .lowerJudge => lowerJudgeTerm

/-- 연임 조건의 위임. 법률이 채우는 값은 연속으로 맡을 수 있는 임기의 최대 횟수(처음 임기 포함, 'none'은 상한 없음).
    Reading A (strict = true): "연임할 수 있다"이므로 상한이 있더라도 2 이상이어야 한다.
    Reading B (strict = false): 헌법은 상한에 제약을 두지 않는다. -/
def renewalRule (r : Ref) (strict : Bool) : Delegated (Option Nat) :=
  { ref := r, phrase := .asStatuteProvides, matter := "연임의 조건 (연속 임기 횟수의 상한)",
    constraint := fun c => strict = true → ∀ k, c = some k → 2 ≤ k }

/-- 제105조 ②: 대법관 연임 위임 (읽기 A) -/
def justiceRenewal : Delegated (Option Nat) := renewalRule (art 105 2) true
/-- 제105조 ③: 그 밖의 법관 연임 위임 (읽기 A) -/
def lowerJudgeRenewal : Delegated (Option Nat) := renewalRule (art 105 3) true
/-- 읽기 B: 같은 자리에 헌법이 제약을 두지 않는 경우 -/
def justiceRenewalFree : Delegated (Option Nat) := renewalRule (art 105 2) false

/-- 제105조 ④: 법관의 정년 (직급별 나이). 헌법은 값에 제약을 두지 않는다. -/
def retirementAge : Delegated (JudgeRank → Nat) :=
  { ref := art 105 4, phrase := .byStatute, matter := "법관의 정년" }

def termYears? (t : Term) : Option Nat :=
  match t.length with
  | .years n => some n
  | _ => none

/-- 한 번의 임기 연수 (제105조의 임기는 모두 연 단위) -/
def termYears (r : JudgeRank) : Nat :=
  match termYears? (termOf r) with
  | some n => n
  | none => 0

/-- 연속으로 맡을 수 있는 임기 횟수의 상한. 헌법이 정한 경우는 법률과 무관하고, 아닌 경우는 법률의 상한을 따른다. -/
def consecutiveCap (t : Term) (statuteCap : Option Nat) : Option Nat :=
  match t.renewal with
  | .none => some 1
  | .once => some 2
  | .unlimited => statuteCap
  | .unspecified => statuteCap

/-- 연속 재직 연수의 상한 -/
def maxTenureYears (r : JudgeRank) (statuteCap : Option Nat) : Option Nat :=
  match consecutiveCap (termOf r) statuteCap with
  | some k => some (termYears r * k)
  | none => none

/-- 임기 창: 'Within'. 어떤 달력에서든 이 정의로 읽는다. -/
def InTerm (cal : Calendar) (start : Date) (r : JudgeRank) (t : Date) : Prop :=
  Within cal start (termOf r).length t

instance (cal : Calendar) (s : Date) (r : JudgeRank) (t : Date) : Decidable (InTerm cal s r t) :=
  inferInstanceAs (Decidable (Within cal s (termOf r).length t))

/-- 정년 도달 시점이 임기 만료보다 앞서면 정년에, 아니면 임기 만료에 직이 끝난다.
    Reading: 임기와 정년은 각각 상한이고 직은 둘 중 먼저 오는 쪽에서 끝난다. -/
def tenureEnd (termEnd retireDate : Date) : Date := ⟨min termEnd.day retireDate.day⟩

/-- 나이로 계산한 첫 임기 재직 연수: 임기 연수와 (정년 - 임명 당시 나이) 중 작은 쪽 -/
def firstTermTenure (age : Nat) (r : JudgeRank) (retire : JudgeRank → Nat) : Nat :=
  min (termYears r) (retire r - age)

-- 제105조 ①~③ 임기의 값
theorem art105_chief_justice_term_values :
    chiefJusticeTerm.length = .years 6 ∧ chiefJusticeTerm.renewal = .none := by decide

theorem art105_justice_term_values :
    justiceTerm.length = .years 6 ∧ justiceTerm.renewal = .unlimited := by decide

theorem art105_lower_judge_term_values :
    lowerJudgeTerm.length = .years 10 ∧ lowerJudgeTerm.renewal = .unlimited := by decide

/-- 제105조 ①: 대법원장은 중임할 수 없다: 처음 임기 포함 한 번뿐이다 (core의 'Renewal.maxTerms'). -/
theorem art105_chief_justice_single_term : chiefJusticeTerm.renewal.maxTerms = some 1 := by decide

/-- 제105조 ①: 대법원장의 재직 상한은 어떤 법률이 와도 6년이다. -/
theorem art105_chief_justice_tenure_cap_any_statute (cap : Option Nat) :
    maxTenureYears .chiefJustice cap = some 6 := by
  cases cap <;> rfl

/-- 제105조 ②: 대법관의 연임 상한은 법률이 정한다 (헌법은 정하지 않는다). -/
theorem art105_justice_tenure_cap_follows_statute (cap : Option Nat) :
    maxTenureYears .justice cap = cap.map (6 * ·) := by
  cases cap <;> rfl

/-- 제105조 ②③: 임기 연수는 대법원장·대법관 6년, 그 밖의 법관 10년이라 그 밖의 법관 쪽이 길다. -/
theorem art105_lower_term_longer_than_supreme :
    termYears .chiefJustice = 6 ∧ termYears .justice = 6 ∧ termYears .lowerJudge = 10 ∧
    termYears .chiefJustice < termYears .lowerJudge := by decide

/-- 읽기 A: 법률이 상한 k를 정하면 k는 2 이상이므로 대법관은 최소 12년까지 재직할 수 있다. -/
theorem art105_readingA_justice_tenure_at_least_twelve (s : Statute justiceRenewal) (h : s.Respects)
    (k : Nat) (hk : s.value = some k) : 12 ≤ (maxTenureYears .justice s.value).getD 0 := by
  have h2 : 2 ≤ k := h rfl k hk
  simp only [maxTenureYears, consecutiveCap, termOf, justiceTerm, termYears, termYears?, hk,
    Option.getD_some]
  omega

/-- 읽기 A에서 대법관은 대법원장보다 오래 재직할 수 있다. -/
theorem art105_readingA_justice_can_outlast_chief (s : Statute justiceRenewal) (h : s.Respects)
    (k : Nat) (hk : s.value = some k) :
    (maxTenureYears .chiefJustice s.value).getD 0 < (maxTenureYears .justice s.value).getD 0 := by
  have h2 : 2 ≤ k := h rfl k hk
  simp only [maxTenureYears, consecutiveCap, termOf, justiceTerm, chiefJusticeTerm, termYears,
    termYears?, hk, Option.getD_some]
  omega

/-- 읽기 A와 B의 차이: 읽기 B에서는 상한 1을 정하는 법률이 헌법에 맞지만, 읽기 A에서는 맞지 않는다. -/
theorem art105_reading_difference :
    (∃ s : Statute justiceRenewalFree, s.Respects ∧ s.value = some 1) ∧
    (∀ s : Statute justiceRenewal, s.value = some 1 → ¬ s.Respects) := by
  refine ⟨⟨⟨some 1, "예시"⟩, fun h => Bool.noConfusion h, rfl⟩, ?_⟩
  intro s hs hr
  have := hr rfl 1 hs
  omega

/-- 상한 없음(none)은 두 읽기 모두에서 헌법에 맞는다. -/
theorem art105_unlimited_cap_respects_both (s : Statute justiceRenewal) (h : s.value = none) :
    s.Respects := by
  intro _ k hk; rw [h] at hk; cases hk

/-- 임기 창의 정의 풀이 (어떤 달력에서든) -/
theorem art105_inTerm_iff (cal : Calendar) (start : Date) (r : JudgeRank) (t : Date) :
    InTerm cal start r t ↔ start ≤ t ∧ t ≤ cal.add start (termOf r).length := Iff.rfl

/-- 어떤 달력에서든 임기 만료일은 시작일 이후이고 만료일 자체가 임기 창 안에 있다. -/
theorem art105_term_end_in_window (cal : Calendar) (start : Date) (r : JudgeRank) :
    start ≤ cal.add start (termOf r).length ∧ InTerm cal start r (cal.add start (termOf r).length) :=
  ⟨cal.mono _ _, cal.mono _ _, Nat.le_refl _⟩

theorem art105_term_start_in_window (cal : Calendar) (start : Date) (r : JudgeRank) :
    InTerm cal start r start := ⟨Nat.le_refl _, cal.mono _ _⟩

/-- 임기 창은 시작 전에는 닫혀 있다. -/
theorem art105_not_in_term_before_start (cal : Calendar) (start t : Date) (r : JudgeRank)
    (h : t < start) : ¬ InTerm cal start r t := by
  intro hw
  exact absurd hw.1 (Nat.not_le.mpr h)

/-- 단순 달력에서의 임기 창 풀이 ('*_passes'에 해당): 대법원장·대법관은 6 × 365일, 그 밖의 법관은 10 × 365일 -/
theorem art105_inTerm_naive_chief (start t : Date) :
    InTerm Calendar.naive start .chiefJustice t ↔ start.day ≤ t.day ∧ t.day ≤ start.day + 2190 := Iff.rfl

theorem art105_inTerm_naive_lower (start t : Date) :
    InTerm Calendar.naive start .lowerJudge t ↔ start.day ≤ t.day ∧ t.day ≤ start.day + 3650 := Iff.rfl

-- 예시: 막 충족하는 날과 막 어긋나는 날 (단순 달력, 예시용이며 법적 계산이 아니다)
example : InTerm Calendar.naive ⟨0⟩ .chiefJustice ⟨2190⟩ := by decide
example : ¬ InTerm Calendar.naive ⟨0⟩ .chiefJustice ⟨2191⟩ := by decide
example : InTerm Calendar.naive ⟨10⟩ .justice ⟨2200⟩ := by decide
example : ¬ InTerm Calendar.naive ⟨10⟩ .justice ⟨2201⟩ := by decide
example : InTerm Calendar.naive ⟨100⟩ .lowerJudge ⟨3750⟩ := by decide
example : ¬ InTerm Calendar.naive ⟨100⟩ .lowerJudge ⟨3751⟩ := by decide

/-- 제105조 ④: 정년은 법률이 직급별로 정하고, 헌법은 값을 정하지 않으므로 어떤 값이든 'Respects'. -/
theorem art105_retirement_age_left_to_statute (s : Statute retirementAge) : s.Respects := trivial

/-- 첫 임기 재직 연수는 어떤 법률이 와도 임기 연수를 넘지 않는다. -/
theorem art105_first_term_tenure_le_term (s : Statute retirementAge) (age : Nat) (r : JudgeRank) :
    firstTermTenure age r s.value ≤ termYears r := Nat.min_le_left _ _

/-- 첫 임기 재직 연수는 어떤 법률이 와도 정년까지 남은 햇수를 넘지 않는다. -/
theorem art105_first_term_tenure_le_until_retirement (s : Statute retirementAge) (age : Nat)
    (r : JudgeRank) : firstTermTenure age r s.value ≤ s.value r - age := Nat.min_le_right _ _

/-- 임명 당시 이미 정년 이상이면 재직 연수는 0이다. -/
theorem art105_no_tenure_past_retirement_age (s : Statute retirementAge) (age : Nat) (r : JudgeRank)
    (h : s.value r ≤ age) : firstTermTenure age r s.value = 0 := by
  simp only [firstTermTenure]
  have : s.value r - age = 0 := Nat.sub_eq_zero_of_le h
  omega

/-- 직이 끝나는 날은 임기 만료일과 정년일 어느 쪽보다도 늦지 않다. -/
theorem art105_tenure_end_not_after_either (termEnd retireDate : Date) :
    tenureEnd termEnd retireDate ≤ termEnd ∧ tenureEnd termEnd retireDate ≤ retireDate :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- 임기가 정년보다 먼저 끝나면 임기 만료일에 끝난다. -/
theorem art105_term_first (termEnd retireDate : Date) (h : termEnd ≤ retireDate) :
    tenureEnd termEnd retireDate = termEnd := by
  simp only [tenureEnd]
  have : min termEnd.day retireDate.day = termEnd.day := Nat.min_eq_left h
  rw [this]

-- 예시 (법원조직법 제45조 ④가 대법원장·대법관 70세, 그 밖의 법관 65세라고 알고 있으나 여기서는 예시값일 뿐이다)
def illustrativeRetirement : Statute retirementAge :=
  ⟨fun | .chiefJustice => 70 | .justice => 70 | .lowerJudge => 65, "법원조직법 제45조 ④ (예시값)"⟩

example : firstTermTenure 50 .lowerJudge illustrativeRetirement.value = 10 := by decide
example : firstTermTenure 55 .lowerJudge illustrativeRetirement.value = 10 := by decide
example : firstTermTenure 56 .lowerJudge illustrativeRetirement.value = 9 := by decide
example : firstTermTenure 64 .lowerJudge illustrativeRetirement.value = 1 := by decide
example : firstTermTenure 65 .lowerJudge illustrativeRetirement.value = 0 := by decide
example : firstTermTenure 62 .chiefJustice illustrativeRetirement.value = 6 := by decide
example : firstTermTenure 65 .chiefJustice illustrativeRetirement.value = 5 := by decide

/-! ## 제106조 [구조] 신분 보장 -/

inductive Measure
  | dismissal              -- 파면
  | suspension             -- 정직
  | salaryCut              -- 감봉
  | otherDisadvantage      -- 기타 불리한 처분
  | retirementForDisability -- 중대한 심신상의 장해로 인한 퇴직
  deriving DecidableEq, Repr

inductive Ground
  | impeachment                       -- 탄핵
  | sentenceOfImprisonmentOrHeavier   -- 금고 이상의 형의 선고
  | disciplinary                      -- 징계처분
  | severeDisability                  -- 중대한 심신상의 장해로 직무를 수행할 수 없음
  deriving DecidableEq, Repr

/-- 제106조 ① ②: 처분과 사유의 허용 표 -/
def Permissible : Measure → Ground → Bool
  | .dismissal, .impeachment => true
  | .dismissal, .sentenceOfImprisonmentOrHeavier => true
  | .suspension, .disciplinary => true
  | .salaryCut, .disciplinary => true
  | .otherDisadvantage, .disciplinary => true
  | .retirementForDisability, .severeDisability => true
  | _, _ => false

/-- 제106조 ②: 법률이 정하는 바에 의하여 퇴직하게 하는 요건 (어떤 사람에게 해당하는가) -/
def disabilityRetirement : Delegated (PersonId → Prop) :=
  { ref := art 106 2, phrase := .asStatuteProvides, matter := "중대한 심신상의 장해로 인한 퇴직 요건" }

/-- 제106조 ②: 장해 퇴직이 허용되려면 사유가 장해이고 법률이 정한 요건에 해당해야 한다. -/
def DisabilityRetirementAllowed (s : Statute disabilityRetirement) (p : PersonId) (g : Ground) : Prop :=
  Permissible .retirementForDisability g = true ∧ s.value p

def art106Provisions : List Provision := [
  ⟨art 106 1, .office .judge, .mustNot, "탄핵 또는 금고 이상의 형의 선고에 의하지 아니하고는 파면되지 아니한다"⟩,
  ⟨art 106 1, .office .judge, .mustNot, "징계처분에 의하지 아니하고는 정직ㆍ감봉 기타 불리한 처분을 받지 아니한다"⟩,
  ⟨art 106 2, .office .judge, .may, "중대한 심신상의 장해로 직무를 수행할 수 없을 때에는 법률이 정하는 바에 의하여 퇴직하게 할 수 있다"⟩]

theorem art106_dismissal_iff (g : Ground) :
    Permissible .dismissal g = true ↔ g = .impeachment ∨ g = .sentenceOfImprisonmentOrHeavier := by
  cases g <;> decide

theorem art106_no_dismissal_by_discipline : Permissible .dismissal .disciplinary = false := by decide

theorem art106_adverse_measure_iff (m : Measure) (hm : m = .suspension ∨ m = .salaryCut ∨ m = .otherDisadvantage)
    (g : Ground) : Permissible m g = true ↔ g = .disciplinary := by
  rcases hm with rfl | rfl | rfl <;> cases g <;> decide

/-- 제106조 ①: 탄핵으로는 정직·감봉 같은 불리한 처분을 할 수 없다. 징계만이 사유다. -/
theorem art106_impeachment_is_only_for_dismissal (m : Measure) (h : Permissible m .impeachment = true) :
    m = .dismissal := by
  cases m <;> simp_all [Permissible]

theorem art106_disability_retirement_only_by_disability (m : Measure) (g : Ground)
    (h : Permissible m g = true) (hm : m = .retirementForDisability) : g = .severeDisability := by
  subst hm; cases g <;> simp_all [Permissible]

/-- 제106조 ②: 법률이 정한 요건에 해당하지 않는 사람은 장해 퇴직 대상이 아니다. -/
theorem art106_disability_retirement_needs_statute (s : Statute disabilityRetirement) (p : PersonId)
    (g : Ground) (h : ¬ s.value p) : ¬ DisabilityRetirementAllowed s p g := fun hp => h hp.2

/-- 제106조 ②: 징계 사유로는 장해 퇴직을 시킬 수 없다. -/
theorem art106_no_disability_retirement_by_discipline (s : Statute disabilityRetirement) (p : PersonId) :
    ¬ DisabilityRetirementAllowed s p .disciplinary := fun hp => by
  have := hp.1; revert this; decide

/-! ## 제107조 [구조] -/

inductive ReviewTarget
  | statute          -- 법률
  | decree           -- 명령
  | rule             -- 규칙
  | disposition      -- 처분
  deriving DecidableEq, Repr

/-- 제107조 ① ②: 재판의 전제가 된 경우의 최종 심사 기관 -/
def finalReviewer : ReviewTarget → Actor
  | .statute => .organ .constitutionalCourt
  | _ => .organ .supremeCourt

/-- 제107조 ①: 법원이 헌법재판소에 제청해야 하는 대상은 법률뿐이다. -/
def mustRefer : ReviewTarget → Bool
  | .statute => true
  | _ => false

/-- 제107조 ③ 행정심판의 절차는 법률로 정하되 사법절차가 준용되어야 한다. -/
structure AdminAppealProcedure where
  appliesJudicialProcedure : Bool
  deriving DecidableEq, Repr

/-- 제107조 ③: 행정심판 절차의 위임. 생성된 위임 자리 목록(법률로 정하되)에는 없지만 문언상 위임이라 따로 적는다.
    헌법의 조건: 사법절차 준용. -/
def adminAppealProcedure : Delegated AdminAppealProcedure :=
  { ref := art 107 3, phrase := .byStatute, matter := "행정심판의 절차",
    constraint := fun p => p.appliesJudicialProcedure = true }

def art107Provisions : List Provision := [
  ⟨art 107 1, .organ .courts, .must, "법률의 위헌 여부가 재판의 전제가 된 경우 헌법재판소에 제청하여 그 심판에 의하여 재판한다"⟩,
  ⟨art 107 2, .organ .supremeCourt, .holds, "명령ㆍ규칙 또는 처분의 위헌ㆍ위법 여부를 최종적으로 심사할 권한"⟩,
  ⟨art 107 3, .organ .government, .may, "재판의 전심절차로서 행정심판"⟩]

/-- 제107조 ① ②의 근거가 되는 다른 조: 헌법재판소의 위헌법률심판 (제111조 ① 1호) -/
def art107CrossRef : Ref := art 111 1 1

theorem art107_statutes_go_to_constitutional_court :
    finalReviewer .statute = Actor.organ .constitutionalCourt := by decide

theorem art107_others_final_review_by_supreme_court (t : ReviewTarget) (h : t ≠ .statute) :
    finalReviewer t = Actor.organ .supremeCourt := by cases t <;> simp_all [finalReviewer]

theorem art107_referral_iff (t : ReviewTarget) : mustRefer t = true ↔ t = .statute := by
  cases t <;> decide

/-- 제107조: 법원이 제청해야 하는 대상의 최종 심사 기관은 대법원이 아니다. -/
theorem art107_referred_matters_leave_supreme_court (t : ReviewTarget) (h : mustRefer t = true) :
    finalReviewer t ≠ Actor.organ .supremeCourt := by
  cases t <;> simp_all [mustRefer, finalReviewer]

/-- 제107조 ③: 어떤 법률이 와도 헌법 조건을 지키면 사법절차가 준용된다. -/
theorem art107_admin_appeal_uses_judicial_procedure (s : Statute adminAppealProcedure) (h : s.Respects) :
    s.value.appliesJudicialProcedure = true := h

/-! ## 제108조 [구조] -/

inductive RuleTopic
  | litigationProcedure   -- 소송에 관한 절차
  | internalDiscipline    -- 법원의 내부규율
  | administration        -- 사무처리
  deriving DecidableEq, Repr

structure CourtRule where
  topic : RuleTopic
  contradictsStatute : Bool
  deriving DecidableEq, Repr

/-- 제108조: 대법원은 법률에 저촉되지 아니하는 범위 안에서 규칙을 제정할 수 있다. -/
def supremeCourtRules : Delegated CourtRule :=
  { ref := art 108, phrase := .internalRules, matter := "소송에 관한 절차, 법원의 내부규율과 사무처리에 관한 규칙",
    constraint := fun r => r.contradictsStatute = false }

def art108Provisions : List Provision := [
  ⟨art 108, .organ .supremeCourt, .may, "소송에 관한 절차, 법원의 내부규율과 사무처리에 관한 규칙을 제정할 수 있다"⟩]

theorem art108_rule_never_contradicts_statute (s : Statute supremeCourtRules) (h : s.Respects) :
    s.value.contradictsStatute = false := h

theorem art108_rule_conflicting_with_statute_is_outside (s : Statute supremeCourtRules)
    (h : s.value.contradictsStatute = true) : ¬ s.Respects := by
  intro hr; have := hr; simp only [Statute.Respects, supremeCourtRules] at this; rw [h] at this; cases this

theorem art108_topics_exhaustive :
    ∀ t : RuleTopic, t = .litigationProcedure ∨ t = .internalDiscipline ∨ t = .administration := by
  intro t; cases t <;> simp

/-! ## 제109조 [구조] -/

inductive Stage
  | hearing   -- 심리
  | judgment  -- 판결
  deriving DecidableEq, Repr

inductive ClosureGround
  | nationalSecurity   -- 국가의 안전보장
  | publicOrder        -- 안녕질서
  | publicMorals       -- 선량한 풍속
  deriving DecidableEq, Repr

def nationalSecurityNorm : OpenNorm :=
  { ref := art 109, name := "국가의 안전보장을 방해할 염려", text := "국가의 안전보장" }
def publicOrderNorm : OpenNorm :=
  { ref := art 109, name := "안녕질서를 방해할 염려", text := "안녕질서를 방해" }
def publicMoralsNorm : OpenNorm :=
  { ref := art 109, name := "선량한 풍속을 해할 염려", text := "선량한 풍속을 해할 염려" }

def closureNorm : ClosureGround → OpenNorm
  | .nationalSecurity => nationalSecurityNorm
  | .publicOrder => publicOrderNorm
  | .publicMorals => publicMoralsNorm

/-- 비공개 결정 한 건 -/
structure ClosureDecision where
  stage : Stage
  byCourtDecision : Bool
  ground : Option ClosureGround
  situation : Situation

/-- 제109조: 비공개가 허용되려면 심리 단계이고, 법원의 결정이 있고, 세 사유 가운데 하나가 충족되어야 한다.
    사유의 충족은 불투명 술어라 해석 없이는 증명할 수 없다. -/
def ClosureDecision.Permitted (c : ClosureDecision) : Prop :=
  c.stage = .hearing ∧ c.byCourtDecision = true ∧ ∃ g, c.ground = some g ∧ (closureNorm g).Holds c.situation

def art109Provisions : List Provision := [
  ⟨art 109, .organ .courts, .must, "재판의 심리와 판결은 공개한다"⟩,
  ⟨art 109, .organ .courts, .may, "심리는 법원의 결정으로 공개하지 아니할 수 있다"⟩]

theorem art109_judgment_never_closed (c : ClosureDecision) (h : c.stage = .judgment) : ¬ c.Permitted := by
  intro hp; have := hp.1; rw [h] at this; cases this

theorem art109_closure_needs_court_decision (c : ClosureDecision) (h : c.byCourtDecision = false) :
    ¬ c.Permitted := by
  intro hp; have := hp.2.1; rw [h] at this; cases this

theorem art109_closure_needs_ground (c : ClosureDecision) (h : c.ground = none) : ¬ c.Permitted := by
  intro hp; obtain ⟨_, _, g, hg, _⟩ := hp; rw [h] at hg; cases hg

/-- 제109조: 비공개가 허용되면 세 사유 가운데 정확히 해당하는 규범이 충족된다 (가정이 아니라 정의에서 나오는 분해). -/
theorem art109_permitted_implies_some_ground_norm (c : ClosureDecision) (h : c.Permitted) :
    nationalSecurityNorm.Holds c.situation ∨ publicOrderNorm.Holds c.situation ∨
      publicMoralsNorm.Holds c.situation := by
  obtain ⟨_, _, g, _, hh⟩ := h
  cases g
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr hh)

/-! ## 제110조 [구조] -/

inductive Offense
  | militaryPersonnelCrime   -- 군인ㆍ군무원의 범죄
  | militaryEspionage        -- 군사에 관한 간첩죄
  | sentinel                 -- 초병에 관한 죄
  | sentryPost               -- 초소에 관한 죄
  | poisonousFoodSupply      -- 유독음식물공급에 관한 죄
  | prisonerOfWar            -- 포로에 관한 죄
  | other
  deriving DecidableEq, Repr

structure MilitaryTrial where
  emergencyMartialLaw : Bool
  offense : Offense
  deathSentence : Bool
  deriving DecidableEq, Repr

/-- 제110조 ③: 군사법원의 조직ㆍ권한 -/
def militaryCourtOrganization : Delegated CourtOrg :=
  { ref := art 110 3, phrase := .byStatute, matter := "군사법원의 조직ㆍ권한" }

/-- 제110조 ③: 군사재판관의 자격 -/
def militaryJudgeQualification : Delegated (PersonId → Prop) :=
  { ref := art 110 3, phrase := .byStatute, matter := "군사법원 재판관의 자격" }

/-- 제110조 ④: 법률이 정한 경우 (초병ㆍ초소ㆍ유독음식물공급ㆍ포로에 관한 죄 중 단심으로 할 수 있는 죄).
    헌법의 조건: 열거되지 않은 죄('other')는 지정할 수 없다. -/
def singleInstanceOffenses : Delegated (Offense → Bool) :=
  { ref := art 110 4, phrase := .statuteDefined, matter := "비상계엄하 단심 군사재판의 대상이 되는 초병ㆍ초소ㆍ유독음식물공급ㆍ포로에 관한 죄",
    constraint := fun f => f .other = false }

/-- 읽기 A: "법률이 정한 경우"는 뒤의 네 종류(초병ㆍ초소ㆍ유독음식물공급ㆍ포로)에만 걸린다.
    군인ㆍ군무원의 범죄와 군사에 관한 간첩죄는 법률 지정 없이 단심이 가능하다. -/
def singleInstanceA (designated : Offense → Bool) (t : MilitaryTrial) : Bool :=
  t.emergencyMartialLaw && !t.deathSentence &&
    (match t.offense with
     | .militaryPersonnelCrime => true
     | .militaryEspionage => true
     | .sentinel => designated .sentinel
     | .sentryPost => designated .sentryPost
     | .poisonousFoodSupply => designated .poisonousFoodSupply
     | .prisonerOfWar => designated .prisonerOfWar
     | .other => false)

/-- 읽기 B: "법률이 정한 경우"가 여섯 종류 전체에 걸린다. -/
def singleInstanceB (designated : Offense → Bool) (t : MilitaryTrial) : Bool :=
  t.emergencyMartialLaw && !t.deathSentence && decide (t.offense ≠ .other) && designated t.offense

def art110Provisions : List Provision := [
  ⟨art 110 1, .organ .militaryCourts, .may, "군사재판을 관할하기 위하여 특별법원으로서 군사법원을 둘 수 있다"⟩,
  ⟨art 110 2, .organ .supremeCourt, .holds, "군사법원의 상고심"⟩,
  ⟨art 110 4, .organ .militaryCourts, .may, "비상계엄하의 군사재판을 단심으로 할 수 있다 (열거된 죄에 한하고 사형 선고는 제외)"⟩]

theorem art110_supreme_court_hears_appeals :
    (art110Provisions.filter (fun p => p.ref.para == 2)).map (·.subject) = [Actor.organ .supremeCourt] := by decide

theorem art110_military_courts_optional :
    (art110Provisions.head?.map (·.modality)) = some Modality.may := by decide

/-- 읽기 A: 사형을 선고한 경우는 어떤 법률이 와도 단심이 아니다. -/
theorem art110_A_death_sentence_never_single_instance (s : Statute singleInstanceOffenses)
    (t : MilitaryTrial) (h : t.deathSentence = true) : singleInstanceA s.value t = false := by
  simp [singleInstanceA, h]

theorem art110_B_death_sentence_never_single_instance (s : Statute singleInstanceOffenses)
    (t : MilitaryTrial) (h : t.deathSentence = true) : singleInstanceB s.value t = false := by
  simp [singleInstanceB, h]

/-- 비상계엄이 아니면 단심이 아니다 (두 읽기 모두). -/
theorem art110_no_single_instance_without_martial_law (s : Statute singleInstanceOffenses)
    (t : MilitaryTrial) (h : t.emergencyMartialLaw = false) :
    singleInstanceA s.value t = false ∧ singleInstanceB s.value t = false := by
  simp [singleInstanceA, singleInstanceB, h]

/-- 열거되지 않은 죄는 어떤 법률이 와도 단심이 아니다 (두 읽기 모두). -/
theorem art110_other_offense_never_single_instance (s : Statute singleInstanceOffenses)
    (t : MilitaryTrial) (h : t.offense = .other) :
    singleInstanceA s.value t = false ∧ singleInstanceB s.value t = false := by
  simp [singleInstanceA, singleInstanceB, h]

/-- 읽기 A: 군인ㆍ군무원의 범죄는 법률의 지정 없이도 (비상계엄, 사형 아님이면) 단심이다. -/
theorem art110_A_military_personnel_needs_no_designation (s : Statute singleInstanceOffenses)
    (t : MilitaryTrial) (h : t.offense = .militaryPersonnelCrime) (hm : t.emergencyMartialLaw = true)
    (hd : t.deathSentence = false) : singleInstanceA s.value t = true := by
  simp [singleInstanceA, h, hm, hd]

/-- 읽기 A: 초병에 관한 죄는 법률이 지정하지 않으면 단심이 아니다. -/
theorem art110_A_sentinel_needs_designation (s : Statute singleInstanceOffenses) (t : MilitaryTrial)
    (h : t.offense = .sentinel) (hs : s.value .sentinel = false) : singleInstanceA s.value t = false := by
  simp [singleInstanceA, h, hs]

/-- 두 읽기의 관계: 읽기 B가 단심을 허용하면 읽기 A도 허용한다 (B가 더 좁다). -/
theorem art110_B_implies_A (s : Statute singleInstanceOffenses) (t : MilitaryTrial)
    (h : singleInstanceB s.value t = true) : singleInstanceA s.value t = true := by
  rcases t with ⟨e, o, d⟩
  cases o <;> simp_all [singleInstanceA, singleInstanceB]

/-- 두 읽기가 갈리는 경우: 군인ㆍ군무원의 범죄를 법률이 지정하지 않으면 A는 허용하고 B는 허용하지 않는다. -/
theorem art110_readings_differ (s : Statute singleInstanceOffenses)
    (hs : s.value .militaryPersonnelCrime = false) :
    singleInstanceA s.value ⟨true, .militaryPersonnelCrime, false⟩ = true ∧
    singleInstanceB s.value ⟨true, .militaryPersonnelCrime, false⟩ = false := by
  simp [singleInstanceA, singleInstanceB, hs]

/-! ## 점검 -/

/-- 이 단위에서 만든 위임 값의 근거 (생성된 위임 자리와 같은 순서). 제107조 ③은 생성된 자리에 없어 따로 센다. -/
def delegationRefs : List Ref := [
  judgeQualification.ref, nonJusticeJudgesOnSupremeCourt.ref, courtOrganization.ref, adjudicationLaw.ref,
  justiceRenewal.ref, lowerJudgeRenewal.ref, retirementAge.ref, disabilityRetirement.ref,
  supremeCourtRules.ref, militaryCourtOrganization.ref, singleInstanceOffenses.ref]

/-- 제107조 ③의 위임 (생성된 위임 자리에 없다) -/
def extraDelegationRefs : List Ref := [adminAppealProcedure.ref]

/-- 제110조 ③은 한 자리에 두 사항(조직ㆍ권한, 재판관의 자격)이 있어 값이 둘이다. -/
def secondaryDelegationRefs : List Ref := [militaryJudgeQualification.ref]

def refKeys (rs : List Ref) : List (Nat × Nat × Nat) := rs.map (fun r => (r.art, r.para, r.item))

def siteKeys : List (Nat × Nat × Nat) :=
  (Text.delegationSites.filter (fun s => s.part == Part.main && 101 ≤ s.article && s.article ≤ 110)).map
    (fun s => (s.article, s.paragraph, s.item))

/-- 제101~110조의 생성된 위임 자리 11곳과 이 단위의 위임 값이 정확히 일치한다. -/
theorem delegation_sites_matched : siteKeys = refKeys delegationRefs := by decide +kernel

theorem delegation_site_count : siteKeys.length = 11 := by decide +kernel

/-- 조별 개수 (제101조 1, 제102조 2, 제103조 1, 제105조 3, 제106조 1, 제108조 1, 제110조 2, 그 밖은 0) -/
theorem delegation_counts_per_article :
    [101, 102, 103, 104, 105, 106, 107, 108, 109, 110].map (fun n => (sitesOf n).length) =
      [1, 2, 1, 0, 3, 1, 0, 1, 0, 2] := by decide +kernel

theorem extra_delegations_not_in_sites : sitesOf 107 = [] := by decide +kernel

/-- 이 단위가 참조하는 모든 조·항·호 -/
def allRefs : List Ref :=
  art101Provisions.map (·.ref) ++ art102Provisions.map (·.ref) ++ art106Provisions.map (·.ref) ++
  art107Provisions.map (·.ref) ++ art108Provisions.map (·.ref) ++ art109Provisions.map (·.ref) ++
  art110Provisions.map (·.ref) ++ delegationRefs ++ extraDelegationRefs ++ secondaryDelegationRefs ++
  (JudgeRank.all.map (fun r => (chain r).ref)) ++ (JudgeRank.all.map (fun r => (termOf r).ref)) ++
  art103Norms.map (·.ref) ++
  [art107CrossRef, art 65 1, art 111 1 2, art 77 1, judicialPowerBody.ref,
   nationalSecurityNorm.ref, publicOrderNorm.ref, publicMoralsNorm.ref]

theorem refs_exist : allRefs.all Text.refExists = true := by decide +kernel

/-- 제105조 ①~③ 임기의 근거는 제105조의 해당 항이다. -/
theorem art105_term_refs :
    JudgeRank.all.map (fun r => (termOf r).ref) = [art 105 1, art 105 2, art 105 3] := by decide

def allNorms : List OpenNorm :=
  art103Norms ++ [nationalSecurityNorm, publicOrderNorm, publicMoralsNorm]

-- 모든 개방 규범의 인용은 원문 그대로다
#guard allNorms.all (fun n => Text.quotes n.ref n.text)

end KoreaConstitution.Ch05Courts
