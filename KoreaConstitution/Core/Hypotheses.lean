import KoreaConstitution.Core.Rights
/-!
# 조건 증명의 가설

개방적 문구의 뜻은 여기서 고르지 않는다. 각 구조는 토론 #88–#101의 한 읽기를 매개변수로 받을 뿐이고,
`Restriction.Permitted`와 `OpenNorm.Holds`의 기본 정의는 바꾸지 않는다. 구조는 공리가 아니다.
토론 #101의 기본 설계(opaque)는 `OpenTexture.lean`에 그대로 있다.
-/
namespace KoreaConstitution

/-- 토론 #90 후보 2, 토론 #100 후보 2. 과잉금지원칙의 네 갈래. 넷이 성립하면 `necessity`로 넘어간다는 다리는 필드로 받는다. -/
structure ProportionalityTest where
  legitimatePurpose : Situation → Prop
  suitableMeans : Situation → Prop
  leastRestrictive : Situation → Prop
  balancedInterests : Situation → Prop
  bridges : ∀ s, legitimatePurpose s → suitableMeans s → leastRestrictive s → balancedInterests s →
    OpenNorm.necessity.Holds s

def ProportionalityTest.All (t : ProportionalityTest) (s : Situation) : Prop :=
  t.legitimatePurpose s ∧ t.suitableMeans s ∧ t.leastRestrictive s ∧ t.balancedInterests s

theorem proportionality_bridges (t : ProportionalityTest) (s : Situation) (h : t.All s) :
    OpenNorm.necessity.Holds s :=
  t.bridges s h.1 h.2.1 h.2.2.1 h.2.2.2

/-- 네 갈래를 받아들이는 해석에서는, 법률과 목적과 본질 유지가 있으면 제한이 허용된다. -/
theorem restriction_permitted_under_proportionality (t : ProportionalityTest) (r : Restriction)
    (hstat : r.byStatute = true) (hpur : r.purpose.isSome) (hall : t.All r.situation)
    (hess : OpenNorm.essenceIntact.Holds r.situation) : r.Permitted :=
  ⟨hstat, hpur, proportionality_bridges t r.situation hall, hess⟩

/-- 토론 #100 후보 2. 네 갈래 레코드를 기존 `Interpretation` 안에 넣는다. 공리를 추가하지 않는다. -/
def proportionalityAsInterpretation (t : ProportionalityTest) : Interpretation OpenNorm.necessity where
  source := "토론 #90 후보 2. 사건번호는 붙이지 않는다. 판례 확인 필요."
  sufficient := fun p => ∀ s, p s → t.All s
  sound := fun _ hp s hs => proportionality_bridges t s (hp s hs)

/-- 토론 #88 후보 2. 존엄이 성립하는 상황에서는 제한이 허용되지 않는다는 읽기. 채택하지 않는다. -/
structure HumanDignityHyp where
  blocks : ∀ r : Restriction, OpenNorm.dignity.Holds r.situation → ¬ r.Permitted

theorem dignity_blocks_restriction (h : HumanDignityHyp) (r : Restriction)
    (hd : OpenNorm.dignity.Holds r.situation) : ¬ r.Permitted :=
  h.blocks r hd

/-- 토론 #89 후보 2·3. 공공복리를 열거된 목적과 별개의 개방 기준으로 읽고, 재산권 조항과 이어 볼 수 있다. 기본 정의는 후보 1이다. -/
structure PublicWelfareHyp (propertyBond : OpenNorm) where
  openStandard : Situation → Prop
  bridgesNecessity : ∀ s, openStandard s → OpenNorm.necessity.Holds s
  sameAsProperty : ∀ s, propertyBond.Holds s → openStandard s

theorem public_welfare_follows_property (h : PublicWelfareHyp propertyBond) (s : Situation)
    (hp : propertyBond.Holds s) : OpenNorm.necessity.Holds s :=
  h.bridgesNecessity s (h.sameAsProperty s hp)

/-- 토론 #91. 본질 침해 금지를 비례 심사에 흡수하지 않는 읽기. -/
structure EssenceSeparateHyp where
  notAbsorbed : ∀ (t : ProportionalityTest) (r : Restriction),
    t.All r.situation → ¬ OpenNorm.essenceIntact.Holds r.situation → ¬ r.Permitted

theorem essence_separate_blocks (h : EssenceSeparateHyp) (t : ProportionalityTest) (r : Restriction)
    (hall : t.All r.situation) (hess : ¬ OpenNorm.essenceIntact.Holds r.situation) : ¬ r.Permitted :=
  h.notAbsorbed t r hall hess

/-- 지금 `Restriction.Permitted`는 본질을 비례와 따로 둔다. 이것이 토론 #91의 결론은 아니다. -/
theorem essenceSeparate_of_definition : EssenceSeparateHyp where
  notAbsorbed := fun _ _ _ hess hp => hess hp.2.2.2

/-- 토론 #92. 엄격 심사와 완화된 심사를 모두 충분조건으로 둘 수 있다. 어느 심사가 적용되는지는 정하지 않는다. -/
structure EqualityReviewHyp (eq : OpenNorm) where
  strict : Situation → Prop
  relaxed : Situation → Prop
  strictSufficient : ∀ s, strict s → eq.Holds s
  relaxedSufficient : ∀ s, relaxed s → eq.Holds s

theorem equality_if_strict (h : EqualityReviewHyp eq) (s : Situation) (hs : h.strict s) : eq.Holds s :=
  h.strictSufficient s hs

theorem equality_if_relaxed (h : EqualityReviewHyp eq) (s : Situation) (hs : h.relaxed s) : eq.Holds s :=
  h.relaxedSufficient s hs

/-- 토론 #93. 최소 수준이 보장되면 생활 관련 개방 규범이 충족된다는 읽기. -/
structure DecentLivingHyp (livelihood : OpenNorm) where
  minimum : Situation → Prop
  covers : ∀ s, minimum s → livelihood.Holds s

theorem decent_living_if_minimum (h : DecentLivingHyp livelihood) (s : Situation) (hm : h.minimum s) :
    livelihood.Holds s :=
  h.covers s hm

/-- 토론 #94. 위임 범위가 구체적이면 포괄위임 금지 문구가 충족된다는 읽기. -/
structure DelegationSpecificityHyp (delegation : OpenNorm) where
  specific : Situation → Prop
  holdsIfSpecific : ∀ s, specific s → delegation.Holds s

theorem specific_delegation_suffices (h : DelegationSpecificityHyp delegation) (s : Situation)
    (hs : h.specific s) : delegation.Holds s :=
  h.holdsIfSpecific s hs

/-- 토론 #95. 성장과 안정이 함께 있으면 경제질서 문구가 충족된다는 읽기. -/
structure EconomicBalanceHyp (order : OpenNorm) where
  growth : Situation → Prop
  stability : Situation → Prop
  both : ∀ s, growth s → stability s → order.Holds s

theorem economic_balance_if_both (h : EconomicBalanceHyp order) (s : Situation)
    (hg : h.growth s) (hs : h.stability s) : order.Holds s :=
  h.both s hg hs

/-- 토론 #96. 자유민주적 기본질서와 민주적 기본질서를 하나의 규범으로 합치지 않는 읽기. -/
structure DemocraticOrderHyp (liberal basic : OpenNorm) where
  distinct : liberal ≠ basic
  liberalSufficient : (Situation → Prop) → Prop
  basicSufficient : (Situation → Prop) → Prop
  liberalSound : ∀ p, liberalSufficient p → ∀ s, p s → liberal.Holds s
  basicSound : ∀ p, basicSufficient p → ∀ s, p s → basic.Holds s

theorem democratic_orders_stay_distinct (h : DemocraticOrderHyp liberal basic) : liberal ≠ basic :=
  h.distinct

theorem liberal_order_if (h : DemocraticOrderHyp liberal basic) (p : Situation → Prop)
    (hp : h.liberalSufficient p) (s : Situation) (hs : p s) : liberal.Holds s :=
  h.liberalSound p hp s hs

/-- 토론 #97. 수호 책무가 어떤 상황에서 이행되는지는 가설로만 받는다. -/
structure GuardianDutyHyp (duty : OpenNorm) where
  protects : Situation → Prop
  covers : ∀ s, protects s → duty.Holds s

theorem guardian_duty_if_protects (h : GuardianDutyHyp duty) (s : Situation) (hp : h.protects s) :
    duty.Holds s :=
  h.covers s hp

/-- 토론 #98. "지체없이"를 조문마다 다른 기간으로 읽지 않고 하나의 판단으로 두는 읽기. -/
structure PromptlyOneNormHyp where
  same : ∀ r₁ r₂ s, (OpenNorm.promptly r₁).Holds s ↔ (OpenNorm.promptly r₂).Holds s

theorem promptly_uniform (h : PromptlyOneNormHyp) (r₁ r₂ : Ref) (s : Situation) :
    (OpenNorm.promptly r₁).Holds s ↔ (OpenNorm.promptly r₂).Holds s :=
  h.same r₁ r₂ s

/-- 토론 #99 후보 1. 관습은 영토 문언을 바꾸지 않고, 이 구조는 수도를 정하지 않는다. -/
structure CustomaryNormHyp (territory : OpenNorm) where
  textFixed : territory.text = "대한민국의 영토는 한반도와 그 부속도서로 한다"
  capitalUndecided : True

theorem custom_does_not_rewrite_territory (h : CustomaryNormHyp territory) :
    territory.text = "대한민국의 영토는 한반도와 그 부속도서로 한다" :=
  h.textFixed

end KoreaConstitution
