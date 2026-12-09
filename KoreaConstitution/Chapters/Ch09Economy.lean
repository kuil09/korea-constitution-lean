import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제9장 경제

작업 단위: 9개조 (증명 1, 구조 0, 술어 8).
규칙은 CONTRIBUTING.md. 조문 원문은 'KoreaConstitution.Text'에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.

방침
* 개방적 문언은 'OpenNorm' 값으로 적고 원문 인용은 '#guard Text.quotes'로 점검한다 (파일 끝).
* 판정 가능한 부분(목적의 열거, 법률 근거, 금지, 절차 조건)은 데이터로 적고 정리에 쓴다.
* 'OpenNorm.Holds'에 대해서는 가정으로만 말한다.
-/
namespace KoreaConstitution.Ch09Economy

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
-- REVIEW: #109
def workList : List (Nat × Text.ArticleClass) := [
  (119, .predicateOnly),
  (120, .predicateOnly),
  (121, .predicateOnly),
  (122, .predicateOnly),
  (123, .predicateOnly),
  (124, .predicateOnly),
  (125, .predicateOnly),
  (126, .provable),
  (127, .predicateOnly)]

theorem workList_matches : workList = Text.classesOfChapter 9 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [119, 120, 121, 122, 123, 124, 125, 126, 127]

/-! ## 공통 어휘

주체·양태·배분은 core 의 `Actor`(=`Bearer`), `Modality`, `Competence`. "국가"는 `.organ .state`. -/

/-- 누가 무엇을 해야 하는가/할 수 있는가 하나 (core `Competence`) -/
abbrev Duty := Competence

/-- 위임 자리 점검용: 이 조에 대해 생성된 위임 자리의 (항, 호) 목록 (본문만) -/
def sitesOf (n : Nat) : List (Nat × Nat) := (Text.sitesOf .main n).map (fun k => (k.para, k.item))

/-! ## 제119조 [술어] -/

/-- 제119조 ①: 개인과 기업의 경제상의 자유와 창의 -/
def economicFreedom : Right :=
  { ref := art 119 1, name := "경제상의 자유와 창의", holder := .specific "개인과 기업",
    text := "개인과 기업의 경제상의 자유와 창의를 존중함을 기본으로 한다" }

-- REVIEW: #10
def economicOrderBasis : OpenNorm :=
  { ref := art 119 1, name := "경제상의 자유와 창의 존중", text := "개인과 기업의 경제상의 자유와 창의를 존중함을 기본으로 한다" }

/-- 제119조 ②에 열거된 규제·조정의 목적 -/
inductive EconPurpose
  | balancedGrowthAndStability     -- 균형있는 국민경제의 성장 및 안정
  | appropriateIncomeDistribution  -- 적정한 소득의 분배
  | preventMarketDominance         -- 시장의 지배와 경제력의 남용 방지
  | economicDemocratization        -- 경제주체간의 조화를 통한 경제의 민주화
  deriving DecidableEq, Repr

def EconPurpose.all : List EconPurpose :=
  [.balancedGrowthAndStability, .appropriateIncomeDistribution, .preventMarketDominance, .economicDemocratization]

def purposeNorm : EconPurpose → OpenNorm
  | .balancedGrowthAndStability =>
    { ref := art 119 2, name := "균형있는 국민경제의 성장 및 안정", text := "균형있는 국민경제의 성장 및 안정" }
  | .appropriateIncomeDistribution =>
    { ref := art 119 2, name := "적정한 소득의 분배", text := "적정한 소득의 분배" }
  | .preventMarketDominance =>
    { ref := art 119 2, name := "시장의 지배와 경제력의 남용 방지", text := "시장의 지배와 경제력의 남용" }
  | .economicDemocratization =>
    { ref := art 119 2, name := "경제주체간의 조화를 통한 경제의 민주화", text := "경제주체간의 조화를 통한 경제의 민주화" }

/-- 제119조 ②에 따라 국가가 하는 규제·조정 한 건 -/
structure EconRegulation where
  /-- 표방한 목적 (없으면 none) -/
  purpose : Option EconPurpose
  situation : Situation

/-- 제119조 ②가 허용하는 규제·조정: 열거된 목적 가운데 하나를 표방하고 그 목적 규범이 충족된다.
    Reading: 이 항 자체는 법률 근거를 요구하지 않는다 (법률유보는 제37조 ②의 일반 도식이 따로 요구한다). -/
-- REVIEW: #74
def EconRegulation.Permitted (r : EconRegulation) : Prop :=
  ∃ p, r.purpose = some p ∧ (purposeNorm p).Holds r.situation

def art119Duties : List Duty := [
  .simple (art 119 2) (.organ .state) .power "경제에 관한 규제와 조정을 할 수 있다"]

theorem art119_no_purpose_no_regulation (r : EconRegulation) (h : r.purpose = none) : ¬ r.Permitted := by
  intro ⟨p, hp, _⟩; rw [h] at hp; cases hp

/-- 허용된 규제·조정은 네 목적 가운데 하나의 규범이 충족된다. -/
theorem art119_permitted_implies_some_purpose_norm (r : EconRegulation) (h : r.Permitted) :
    ∃ p ∈ EconPurpose.all, (purposeNorm p).Holds r.situation := by
  obtain ⟨p, _, hh⟩ := h
  refine ⟨p, ?_, hh⟩
  cases p <;> decide

theorem art119_four_purposes : EconPurpose.all.length = 4 := by decide

/-- 목적 규범은 서로 다른 인용이다 (네 목적이 따로따로 적혔다). -/
theorem art119_purpose_norms_distinct :
    (EconPurpose.all.map (fun p => (purposeNorm p).text)).Nodup := by decide

/-! ## 제120조 [술어] -/

inductive Resource
  | mineral                 -- 광물
  | otherImportantUnderground -- 기타 중요한 지하자원
  | fishery                 -- 수산자원
  | waterPower              -- 수력
  | usableNaturalForce      -- 경제상 이용할 수 있는 자연력
  deriving DecidableEq, Repr

inductive ConcessionActivity
  | extraction   -- 채취
  | development  -- 개발
  | utilization  -- 이용
  deriving DecidableEq, Repr

/-- 제120조 ①: 법률이 정하는 특허의 틀. 'period'는 특허 기간 (none이면 기한 없음). -/
structure ConcessionRule where
  period : Option Span

/-- 제120조 ①: 특허는 법률이 정하는 바에 의하여 일정한 기간에 한한다. 헌법의 조건: 기간이 정해져 있어야 한다.
    Reading: 'Span'은 모두 유한한 기간이라 'some'이면 "일정한 기간"을 만족한다. -/
-- REVIEW: #22
-- REVIEW: #75
def concessionRule : Delegated ConcessionRule :=
  { ref := art 120 1, phrase := .asStatuteProvides, matter := "자원 이용 특허의 요건과 기간",
    constraint := fun r => r.period.isSome = true }

-- REVIEW: #10
def importantResource : OpenNorm :=
  { ref := art 120 1, name := "중요한 지하자원", text := "중요한 지하자원" }
-- REVIEW: #10
def usableNaturalForce : OpenNorm :=
  { ref := art 120 1, name := "경제상 이용할 수 있는 자연력", text := "경제상 이용할 수 있는 자연력" }
-- REVIEW: #10
def protectedByState : OpenNorm :=
  { ref := art 120 2, name := "국가의 보호", text := "국가의 보호를 받으며" }
-- REVIEW: #10
def balancedDevelopment : OpenNorm :=
  { ref := art 120 2, name := "균형있는 개발과 이용", text := "균형있는 개발과 이용" }
-- REVIEW: #10
def necessaryPlan : OpenNorm :=
  { ref := art 120 2, name := "필요한 계획", text := "필요한 계획을 수립한다" }

def art120Duties : List Duty := [
  .simple (art 120 1) (.organ .state) .power "법률이 정하는 바에 의하여 일정한 기간 채취ㆍ개발 또는 이용을 특허할 수 있다",
  .simple (art 120 2) (.organ .state) .duty "국토와 자원의 균형있는 개발과 이용을 위하여 필요한 계획을 수립한다"]

/-- 제120조 ①: 헌법 조건을 지키는 법률은 기한 없는 특허를 정하지 않는다. -/
theorem art120_concession_has_period (s : Statute concessionRule) (h : s.Respects) :
    s.value.period ≠ none := by
  intro hn; have := h; simp only [Statute.Respects, concessionRule, hn] at this; cases this

theorem art120_indefinite_concession_violates (s : Statute concessionRule) (h : s.value.period = none) :
    ¬ s.Respects := by
  intro hr; exact art120_concession_has_period s hr h

/-- 제120조 ①: 기간이 정해진 법률이면 헌법 조건을 지킨다 (조건은 기간 유무뿐이다). -/
theorem art120_period_given_respects (s : Statute concessionRule) (p : Span) (h : s.value.period = some p) :
    s.Respects := by
  show s.value.period.isSome = true
  rw [h]; rfl

example : (⟨⟨some (.years 20)⟩, "예시"⟩ : Statute concessionRule).Respects := by
  show (some (Span.years 20)).isSome = true
  rfl

example : ¬ (⟨⟨none⟩, "예시"⟩ : Statute concessionRule).Respects := by
  intro h; cases h

/-- 제120조 ②: 계획 수립은 국가의 의무이고 특허는 임의다. -/
theorem art120_plan_is_duty_concession_is_option :
    art120Duties.map (·.modality) = [Modality.power, Modality.duty] := by decide

/-! ## 제121조 [술어] -/

inductive FarmlandArrangement
  | tenancy         -- 소작제도
  | lease           -- 임대차
  | consignedFarming -- 위탁경영
  deriving DecidableEq, Repr

/-- 제121조 ②가 열거한 사유 -/
inductive FarmlandReason
  | productivity  -- 농업생산성의 제고
  | rationalUse   -- 농지의 합리적인 이용
  | unavoidable   -- 불가피한 사정
  deriving DecidableEq, Repr

/-- 제121조 ②: 임대차와 위탁경영을 인정하는 사유의 범위는 법률이 정한다. 헌법의 조건: 소작은 어떤 사유로도 인정할 수 없다.
    Reading: 소작제도(제1항)와 임대차ㆍ위탁경영(제2항)은 다른 범주로 본다. -/
-- REVIEW: #22
-- REVIEW: #76
def farmlandRecognition : Delegated (FarmlandArrangement → FarmlandReason → Bool) :=
  { ref := art 121 2, phrase := .asStatuteProvides, matter := "농지의 임대차와 위탁경영을 인정하는 범위",
    constraint := fun f => ∀ r, f .tenancy r = false }

/-- 제121조에서 농지 임대차ㆍ위탁경영이 허용되는가: 법률이 해당 사유로 인정해야 한다. -/
def FarmlandAllowed (s : Statute farmlandRecognition) (a : FarmlandArrangement) (r : FarmlandReason) : Bool :=
  match a with
  | .tenancy => false
  | _ => s.value a r

-- REVIEW: #10
def landToTiller : OpenNorm :=
  { ref := art 121 1, name := "경자유전의 원칙", text := "경자유전의 원칙이 달성될 수 있도록 노력하여야" }
-- REVIEW: #10
def productivityGoal : OpenNorm :=
  { ref := art 121 2, name := "농업생산성의 제고", text := "농업생산성의 제고" }
-- REVIEW: #10
def rationalFarmlandUse : OpenNorm :=
  { ref := art 121 2, name := "농지의 합리적인 이용", text := "농지의 합리적인 이용" }
-- REVIEW: #10
def unavoidableCircumstance : OpenNorm :=
  { ref := art 121 2, name := "불가피한 사정", text := "불가피한 사정" }

def farmlandReasonNorm : FarmlandReason → OpenNorm
  | .productivity => productivityGoal
  | .rationalUse => rationalFarmlandUse
  | .unavoidable => unavoidableCircumstance

def art121Duties : List Duty := [
  .simple (art 121 1) (.organ .state) .duty "농지에 관하여 경자유전의 원칙이 달성될 수 있도록 노력하여야 한다",
  .simple (art 121 1) (.organ .state) .prohibition "농지의 소작제도는 금지된다",
  .simple (art 121 2) (.organ .state) .guarantee "법률이 정하는 바에 의하여 농지의 임대차와 위탁경영이 인정된다"]

/-- 제121조 ①: 소작은 어떤 법률, 어떤 사유로도 허용되지 않는다. -/
theorem art121_tenancy_never_allowed (s : Statute farmlandRecognition) (r : FarmlandReason) :
    FarmlandAllowed s .tenancy r = false := rfl

/-- 제121조 ②: 헌법 조건을 지키는 법률은 소작을 인정하는 값을 갖지 않는다. -/
theorem art121_statute_never_recognizes_tenancy (s : Statute farmlandRecognition) (h : s.Respects)
    (r : FarmlandReason) : s.value .tenancy r = false := h r

/-- 제121조 ②: 임대차ㆍ위탁경영은 법률이 인정할 때만 허용된다. -/
theorem art121_lease_needs_statute (s : Statute farmlandRecognition) (a : FarmlandArrangement)
    (ha : a ≠ .tenancy) (r : FarmlandReason) (h : s.value a r = false) : FarmlandAllowed s a r = false := by
  cases a <;> simp_all [FarmlandAllowed]

theorem art121_allowed_implies_not_tenancy (s : Statute farmlandRecognition) (a : FarmlandArrangement)
    (r : FarmlandReason) (h : FarmlandAllowed s a r = true) : a ≠ .tenancy := by
  intro ha; subst ha; cases h

/-- 제121조 ②: 사유가 세 가지로 열거되어 있다. -/
theorem art121_reasons_exhaustive :
    ∀ r : FarmlandReason, r = .productivity ∨ r = .rationalUse ∨ r = .unavoidable := by
  intro r; cases r <;> simp

/-! ## 제122조 [술어] -/

inductive LandMeasureKind
  | limitation   -- 제한
  | obligation   -- 의무
  deriving DecidableEq, Repr

/-- 제122조: 국토의 이용ㆍ개발과 보전을 위한 제한과 의무는 법률이 정하는 바에 의하여 과한다. 값은 법률이 정한 종류 -/
-- REVIEW: #22
def landUseMeasures : Delegated (LandMeasureKind → Bool) :=
  { ref := art 122, phrase := .asStatuteProvides, matter := "국토의 이용ㆍ개발과 보전을 위한 제한과 의무" }

-- REVIEW: #10
def landUsePurpose : OpenNorm :=
  { ref := art 122, name := "국토의 효율적이고 균형있는 이용ㆍ개발과 보전", text := "효율적이고 균형있는 이용ㆍ개발과 보전" }
-- REVIEW: #10
def landUseNecessity : OpenNorm :=
  { ref := art 122, name := "필요한 제한과 의무", text := "필요한 제한과 의무" }
-- REVIEW: #10
def landIsBasis : OpenNorm :=
  { ref := art 122, name := "생산 및 생활의 기반이 되는 국토", text := "생산 및 생활의 기반이 되는 국토" }

/-- 제122조가 허용하는 제한ㆍ의무: 법률이 정한 종류이고 목적과 필요성 규범이 충족된다. -/
def LandMeasurePermitted (s : Statute landUseMeasures) (k : LandMeasureKind) (sit : Situation) : Prop :=
  s.value k = true ∧ landUsePurpose.Holds sit ∧ landUseNecessity.Holds sit

def art122Duties : List Duty := [
  .simple (art 122) (.organ .state) .power "법률이 정하는 바에 의하여 국토의 이용ㆍ개발과 보전에 필요한 제한과 의무를 과할 수 있다"]

theorem art122_no_statute_no_measure (s : Statute landUseMeasures) (k : LandMeasureKind) (sit : Situation)
    (h : s.value k = false) : ¬ LandMeasurePermitted s k sit := by
  intro hp; have := hp.1; rw [h] at this; cases this

theorem art122_permitted_needs_both_norms (s : Statute landUseMeasures) (k : LandMeasureKind) (sit : Situation)
    (h : LandMeasurePermitted s k sit) : landUsePurpose.Holds sit ∧ landUseNecessity.Holds sit :=
  ⟨h.2.1, h.2.2⟩

theorem art122_fails_without_purpose (s : Statute landUseMeasures) (k : LandMeasureKind) (sit : Situation)
    (h : ¬ landUsePurpose.Holds sit) : ¬ LandMeasurePermitted s k sit := fun hp => h hp.2.1

/-! ## 제123조 [술어] -/

/-- 제123조의 보호ㆍ육성 대상 -/
inductive Beneficiary
  | farmers       -- 농민
  | fishers       -- 어민
  | regions       -- 지역
  | smallBusiness -- 중소기업
  deriving DecidableEq, Repr

/-- 제123조 ①~⑤: 국가의 의무와 그 대상 (항 번호, 대상 목록) -/
def art123Beneficiaries : List (Nat × List Beneficiary) := [
  (1, [.farmers, .fishers]),
  (2, [.regions]),
  (3, [.smallBusiness]),
  (4, [.farmers, .fishers]),
  (5, [.farmers, .fishers, .smallBusiness])]

-- REVIEW: #10
def ruralDevelopmentPlan : OpenNorm :=
  { ref := art 123 1, name := "농ㆍ어촌종합개발과 그 지원등 필요한 계획", text := "농ㆍ어촌종합개발과 그 지원등 필요한 계획을 수립ㆍ시행하여야 한다" }
-- REVIEW: #10
def regionalBalance : OpenNorm :=
  { ref := art 123 2, name := "지역간의 균형있는 발전", text := "지역간의 균형있는 발전을 위하여 지역경제를 육성할 의무를 진다" }
-- REVIEW: #10
def smeProtection : OpenNorm :=
  { ref := art 123 3, name := "중소기업의 보호ㆍ육성", text := "중소기업을 보호ㆍ육성하여야 한다" }
-- REVIEW: #10
def supplyBalance : OpenNorm :=
  { ref := art 123 4, name := "수급균형과 유통구조의 개선", text := "농수산물의 수급균형과 유통구조의 개선에 노력하여" }
-- REVIEW: #10
def priceStability : OpenNorm :=
  { ref := art 123 4, name := "가격안정", text := "가격안정을 도모함으로써" }
-- REVIEW: #10
def selfHelpOrganizations : OpenNorm :=
  { ref := art 123 5, name := "자조조직의 육성과 자율적 활동 보장", text := "자조조직을 육성하여야 하며, 그 자율적 활동과 발전을 보장한다" }

def art123Duties : List Duty := [
  .simple (art 123 1) (.organ .state) .duty "농업 및 어업의 보호ㆍ육성을 위한 필요한 계획을 수립ㆍ시행하여야 한다",
  .simple (art 123 2) (.organ .state) .duty "지역경제를 육성할 의무를 진다",
  .simple (art 123 3) (.organ .state) .duty "중소기업을 보호ㆍ육성하여야 한다",
  .simple (art 123 4) (.organ .state) .duty "농수산물의 수급균형과 유통구조의 개선에 노력하여 가격안정을 도모한다",
  .simple (art 123 5) (.organ .state) .duty "농ㆍ어민과 중소기업의 자조조직을 육성하여야 한다"]

/-- 제123조: 다섯 항 모두 국가의 의무다. -/
theorem art123_all_paragraphs_are_state_duties :
    art123Duties.all (fun d => d.bearer == Actor.organ .state && d.modality == Modality.duty) = true := by decide

/-- 제123조 ③: 중소기업 보호ㆍ육성의 대상은 중소기업뿐이다. -/
theorem art123_para3_beneficiary : art123Beneficiaries.lookup 3 = some [Beneficiary.smallBusiness] := by decide

/-- 제123조 ⑤: 자조조직 육성은 농민, 어민, 중소기업 모두를 대상으로 한다. -/
theorem art123_para5_covers_all_three :
    ∀ b ∈ [Beneficiary.farmers, .fishers, .smallBusiness],
      b ∈ (art123Beneficiaries.lookup 5).getD [] := by decide

/-! ## 제124조 [술어] -/

/-- 제124조: 소비자보호운동의 보장 방식은 법률이 정한다 (법률이 정하는 보장 수단의 이름) -/
-- REVIEW: #22
def consumerProtectionGuarantee : Delegated (List String) :=
  { ref := art 124, phrase := .asStatuteProvides, matter := "소비자보호운동의 보장" }

-- REVIEW: #10
def wholesomeConsumption : OpenNorm :=
  { ref := art 124, name := "건전한 소비행위의 계도", text := "건전한 소비행위를 계도" }
-- REVIEW: #10
def productQuality : OpenNorm :=
  { ref := art 124, name := "생산품의 품질향상 촉구", text := "생산품의 품질향상을 촉구" }

def art124Duties : List Duty := [
  .simple (art 124) (.organ .state) .guarantee "법률이 정하는 바에 의하여 소비자보호운동을 보장한다"]

/-- 제124조: 보장의 수단은 법률이 채우며 헌법은 조건을 두지 않는다. -/
theorem art124_means_left_to_statute (s : Statute consumerProtectionGuarantee) : s.Respects := trivial

theorem art124_is_guarantee : art124Duties.map (·.modality) = [Modality.guarantee] := by decide

/-! ## 제125조 [술어] -/

inductive TradeAction
  | foster     -- 육성
  | regulate   -- 규제
  | coordinate -- 조정
  deriving DecidableEq, Repr

/-- 제125조: 육성은 의무 (한다), 규제ㆍ조정은 재량 (할 수 있다) -/
def tradeModality : TradeAction → Modality
  | .foster => .duty
  | .regulate => .power
  | .coordinate => .power

-- REVIEW: #10
def foreignTradeFostering : OpenNorm :=
  { ref := art 125, name := "대외무역의 육성", text := "대외무역을 육성" }

def art125Duties : List Duty := [
  .simple (art 125) (.organ .state) .duty "대외무역을 육성한다",
  .simple (art 125) (.organ .state) .power "대외무역을 규제ㆍ조정할 수 있다"]

theorem art125_fostering_is_duty_regulation_is_option :
    tradeModality .foster = .duty ∧ tradeModality .regulate = .power ∧ tradeModality .coordinate = .power := by
  decide

theorem art125_duties_match_table :
    art125Duties.map (·.modality) = [tradeModality .foster, tradeModality .regulate] := by decide

/-! ## 제126조 [증명] -/

inductive EnterpriseMeasure
  | transferToState   -- 국유로 이전
  | transferToPublic  -- 공유로 이전
  | controlManagement -- 경영의 통제
  | manage            -- 경영의 관리
  deriving DecidableEq, Repr

inductive PressingGround
  | defense          -- 국방상
  | nationalEconomy  -- 국민경제상
  deriving DecidableEq, Repr

/-- 제126조: 법률이 정하는 경우 (조치와 사유의 짝 중 법률이 허용한 것) -/
-- REVIEW: #22
def privateEnterpriseCases : Delegated (EnterpriseMeasure → PressingGround → Bool) :=
  { ref := art 126, phrase := .statuteDefined, matter := "사영기업의 국유ㆍ공유 이전과 경영 통제ㆍ관리를 할 수 있는 경우" }

-- REVIEW: #10
def pressingNeed : OpenNorm :=
  { ref := art 126, name := "국방상 또는 국민경제상 긴절한 필요", text := "국방상 또는 국민경제상 긴절한 필요로 인하여" }

/-- 제126조가 허용하는 조치: 법률이 정한 경우이고 사유가 있고 긴절한 필요가 충족된다.
    사유가 없거나 법률이 정한 경우가 아니면 금지가 그대로 남는다. -/
def EnterpriseMeasurePermitted (s : Statute privateEnterpriseCases) (m : EnterpriseMeasure)
    (g : Option PressingGround) (sit : Situation) : Prop :=
  ∃ g', g = some g' ∧ s.value m g' = true ∧ pressingNeed.Holds sit

def art126Duties : List Duty := [
  .simple (art 126) (.organ .state) .prohibition "사영기업을 국유 또는 공유로 이전하거나 그 경영을 통제 또는 관리할 수 없다 (법률이 정하는 경우는 제외)"]

theorem art126_prohibition_is_default : art126Duties.map (·.modality) = [Modality.prohibition] := by decide

theorem art126_no_ground_no_measure (s : Statute privateEnterpriseCases) (m : EnterpriseMeasure)
    (sit : Situation) : ¬ EnterpriseMeasurePermitted s m none sit := by
  intro ⟨_, hg, _⟩; cases hg

theorem art126_no_statute_no_measure (s : Statute privateEnterpriseCases) (m : EnterpriseMeasure)
    (g : PressingGround) (sit : Situation) (h : s.value m g = false) :
    ¬ EnterpriseMeasurePermitted s m (some g) sit := by
  intro ⟨g', hg, hs, _⟩
  cases hg
  rw [h] at hs; cases hs

theorem art126_fails_without_pressing_need (s : Statute privateEnterpriseCases) (m : EnterpriseMeasure)
    (g : Option PressingGround) (sit : Situation) (h : ¬ pressingNeed.Holds sit) :
    ¬ EnterpriseMeasurePermitted s m g sit := fun ⟨_, _, _, hn⟩ => h hn

theorem art126_two_grounds : ∀ g : PressingGround, g = .defense ∨ g = .nationalEconomy := by
  intro g; cases g <;> simp

/-! ## 제127조 [술어] -/

-- REVIEW: #10
def scienceTechInnovation : OpenNorm :=
  { ref := art 127 1, name := "과학기술의 혁신과 정보 및 인력의 개발", text := "과학기술의 혁신과 정보 및 인력의 개발을 통하여 국민경제의 발전에 노력하여야 한다" }
-- REVIEW: #10
def nationalStandards : OpenNorm :=
  { ref := art 127 2, name := "국가표준제도의 확립", text := "국가표준제도를 확립한다" }
-- REVIEW: #10
def necessaryAdvisoryBody : OpenNorm :=
  { ref := art 127 3, name := "필요한 자문기구", text := "필요한 자문기구를 둘 수 있다" }

/-- 제127조 ③: 대통령이 두는 자문기구 한 건. 'purpose'는 설치 목적이 되는 조항 -/
structure AdvisoryBody where
  purpose : Ref
  situation : Situation

/-- 제127조 ③이 허용하는 자문기구: 목적이 제1항이고 그 목적에 필요하다. -/
def AdvisoryBody.Permitted (b : AdvisoryBody) : Prop :=
  b.purpose = art 127 1 ∧ necessaryAdvisoryBody.Holds b.situation

def art127Duties : List Duty := [
  .simple (art 127 1) (.organ .state) .duty "과학기술의 혁신과 정보 및 인력의 개발을 통하여 국민경제의 발전에 노력하여야 한다",
  .simple (art 127 2) (.organ .state) .duty "국가표준제도를 확립한다",
  .simple (art 127 3) (.office .president) .power "제1항의 목적을 달성하기 위하여 필요한 자문기구를 둘 수 있다"]

theorem art127_advisory_body_only_for_para1_purpose (b : AdvisoryBody) (h : b.purpose ≠ art 127 1) :
    ¬ b.Permitted := fun hp => h hp.1

theorem art127_advisory_body_needs_necessity (b : AdvisoryBody) (h : ¬ necessaryAdvisoryBody.Holds b.situation) :
    ¬ b.Permitted := fun hp => h hp.2

theorem art127_only_president_may_set_up :
    (art127Duties.filter (fun d => d.modality == Modality.power)).map (·.bearer) = [Actor.office .president] := by
  decide

theorem art127_state_duties_are_para1_and_2 :
    (art127Duties.filter (fun d => d.bearer == Actor.organ .state)).map (·.ref.para) = [1, 2] := by decide

/-! ## 점검 -/

/-- 이 단위의 위임 값의 근거. 생성된 위임 자리 (제120~126조 5곳)와 같은 순서다. -/
def delegationRefs : List Ref := [
  concessionRule.ref, farmlandRecognition.ref, landUseMeasures.ref,
  consumerProtectionGuarantee.ref, privateEnterpriseCases.ref]

def refKeys (rs : List Ref) : List (Nat × Nat × Nat) := rs.map (fun r => (r.art, r.para, r.item))

def siteKeys : List (Nat × Nat × Nat) :=
  (Text.delegationSites.filter (fun s => s.part == Part.main && 119 ≤ s.article && s.article ≤ 127)).map
    (fun s => (s.article, s.paragraph, s.item))

theorem delegation_sites_matched : siteKeys = refKeys delegationRefs := by decide +kernel

/-- 위임 값이 생성된 위임 자리와 문구 종류까지 맞는다 -/
theorem delegation_kinds_matched :
    [Text.siteKey concessionRule, Text.siteKey farmlandRecognition, Text.siteKey landUseMeasures,
      Text.siteKey consumerProtectionGuarantee, Text.siteKey privateEnterpriseCases] = Text.sitesIn 119 127 := by
  decide +kernel

theorem delegation_counts_per_article :
    [119, 120, 121, 122, 123, 124, 125, 126, 127].map (fun n => (sitesOf n).length) =
      [0, 1, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel

/-- 개방 규범 전부 -/
def allNorms : List OpenNorm :=
  [economicOrderBasis] ++ EconPurpose.all.map purposeNorm ++
  [importantResource, usableNaturalForce, protectedByState, balancedDevelopment, necessaryPlan,
   landToTiller, productivityGoal, rationalFarmlandUse, unavoidableCircumstance,
   landUsePurpose, landUseNecessity, landIsBasis,
   ruralDevelopmentPlan, regionalBalance, smeProtection, supplyBalance, priceStability, selfHelpOrganizations,
   wholesomeConsumption, productQuality, foreignTradeFostering, pressingNeed,
   scienceTechInnovation, nationalStandards, necessaryAdvisoryBody]

/-- 이 단위가 참조하는 모든 조·항 -/
def allRefs : List Ref :=
  allNorms.map (·.ref) ++ [economicFreedom.ref] ++
  (art119Duties ++ art120Duties ++ art121Duties ++ art122Duties ++ art123Duties ++ art124Duties ++
    art125Duties ++ art126Duties ++ art127Duties).map (·.ref) ++
  delegationRefs ++ art123Beneficiaries.map (fun (n, _) => art 123 n)

theorem refs_exist : allRefs.all Text.refExists = true := by decide +kernel

-- 모든 개방 규범과 권리의 인용은 원문 그대로다
#guard allNorms.all (fun n => Text.quotes n.ref n.text)
#guard Text.quotes economicFreedom.ref economicFreedom.text

/-- 제119~127조의 모든 조는 개방 규범을 하나 이상 가진다 (제126조는 구조, 나머지는 술어). -/
theorem every_article_has_a_norm :
    [119, 120, 121, 122, 123, 124, 125, 126, 127].all (fun n => allNorms.any (fun o => o.ref.art == n)) = true := by
  decide +kernel

end KoreaConstitution.Ch09Economy
