import KoreaConstitution.Chapters.Ch01General
import KoreaConstitution.Chapters.Ch02Rights
import KoreaConstitution.Chapters.Ch04Executive
import KoreaConstitution.Chapters.Ch09Economy
/-!
# 장 규범에 건 조건 정리

가설 구조의 정의는 `Core/Hypotheses.lean`에 있다. 여기의 정리는 그 가설을 장의 `OpenNorm`에 연결한다.
어느 토론의 후보를 헌법의 뜻으로 고르지는 않는다. 토론 번호는 #88–#101이다.
-/
namespace KoreaConstitution.Conditional

open KoreaConstitution
open KoreaConstitution.Ch01General
open KoreaConstitution.Ch02Rights
open KoreaConstitution.Ch04Executive
open KoreaConstitution.Ch09Economy

/-- 토론 #92. `discrimination`에 두 심사를 모두 달 수 있다. -/
abbrev DiscriminationReview := EqualityReviewHyp discrimination

theorem discrimination_if_strict (h : DiscriminationReview) (s : Situation) (hs : h.strict s) :
    discrimination.Holds s :=
  equality_if_strict h s hs

theorem discrimination_if_relaxed (h : DiscriminationReview) (s : Situation) (hs : h.relaxed s) :
    discrimination.Holds s :=
  equality_if_relaxed h s hs

/-- 토론 #89. 재산권의 공공복리 적합과 제37조의 필요를 잇는 읽기. -/
abbrev PropertyWelfare := PublicWelfareHyp propertySocialBond

theorem property_bond_yields_necessity (h : PropertyWelfare) (s : Situation)
    (hp : propertySocialBond.Holds s) : OpenNorm.necessity.Holds s :=
  public_welfare_follows_property h s hp

/-- 토론 #93. 제34조 ①은 `Right`라서 충족 판정이 없다. 가설은 제34조 ②의 개방 규범에 건다. -/
abbrev SocialSecurityFloor := DecentLivingHyp socialSecurity

theorem social_security_if_minimum (h : SocialSecurityFloor) (s : Situation) (hm : h.minimum s) :
    socialSecurity.Holds s :=
  decent_living_if_minimum h s hm

/-- 토론 #94. -/
abbrev SpecificDelegationReading := DelegationSpecificityHyp specificDelegation

theorem delegation_if_specific (h : SpecificDelegationReading) (s : Situation) (hs : h.specific s) :
    specificDelegation.Holds s :=
  specific_delegation_suffices h s hs

/-- 토론 #95. -/
abbrev EconomicOrderReading := EconomicBalanceHyp economicOrderBasis

theorem economy_if_balanced (h : EconomicOrderReading) (s : Situation) (hg : h.growth s)
    (hs : h.stability s) : economicOrderBasis.Holds s :=
  economic_balance_if_both h s hg hs

/-- 토론 #96. 두 질서 선언은 이미 다르고, 가설도 그 다름을 유지한다. 충분한 조건의 내용은 비워 둔다. -/
def separateOrders : DemocraticOrderHyp liberalDemocraticOrder democraticBasicOrder where
  distinct := art4_art8_orders_distinct
  liberalSufficient := fun _ => False
  basicSufficient := fun _ => False
  liberalSound := by intro _ hp _ _; exact False.elim hp
  basicSound := by intro _ hp _ _; exact False.elim hp

theorem separate_orders_stay_distinct : liberalDemocraticOrder ≠ democraticBasicOrder :=
  democratic_orders_stay_distinct separateOrders

/-- 토론 #97. -/
abbrev GuardianReading := GuardianDutyHyp guardianDuty

theorem guardian_if_protects (h : GuardianReading) (s : Situation) (hp : h.protects s) :
    guardianDuty.Holds s :=
  guardian_duty_if_protects h s hp

/-- 토론 #99. 영토 문언은 관습으로 바꾸지 않고, 수도를 서울로 정하는 선언은 만들지 않는다. -/
theorem territoryUnchanged : CustomaryNormHyp territory where
  textFixed := rfl
  capitalUndecided := trivial

theorem territory_text_stays : territory.text = "대한민국의 영토는 한반도와 그 부속도서로 한다" :=
  custom_does_not_rewrite_territory territoryUnchanged

end KoreaConstitution.Conditional
