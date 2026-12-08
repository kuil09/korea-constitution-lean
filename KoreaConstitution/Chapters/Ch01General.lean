-- CORE-REQUEST: Organ.state (국가 전체). 제2조 ②, 제8조 ③, 제9조 등 "국가는 …"의 의무 주체가 Organ에 없다. 지금은 국소 Bearer.state 로 대신한다.
-- CORE-REQUEST: Organ.politicalParty 또는 별도 타입 (정당). 제8조 ④ 해산 심판의 피청구인. 지금은 국소 Bearer.party.
-- CORE-REQUEST: DelegationPhrase.internationalLaw ("국제법과 조약이 정하는 바에 의하여", 제6조 ②). 법률 위임이 아니라 국제법 위임이라 Delegated 에 맞는 문구 종류가 없다. 지금은 국소 IntlDelegated.
-- CORE-REQUEST: 공통 "권한·의무 배분" 레코드 (주체, 양태, 내용, 제안·동의·상대 기관). Ch01·Ch02 가 각자 Allocation 을 따로 정의하고 있다.
import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제1장 총강

작업 단위: 9개조 (증명 0, 구조 3, 술어 6).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch01General

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (1, .predicateOnly),
  (2, .structureOnly),
  (3, .predicateOnly),
  (4, .predicateOnly),
  (5, .predicateOnly),
  (6, .structureOnly),
  (7, .predicateOnly),
  (8, .structureOnly),
  (9, .predicateOnly)]

theorem workList_matches : workList = Text.classesOfChapter 1 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem done_eq_workList : done = workList.map (·.1) := by decide

/-! ## 국소 보조 정의 (core 요청이 받아들여지면 대체) -/

/-- 권한·의무의 주체. core 의 `Organ`/`Office`를 감싸고, core 에 없는 주체만 국소로 둔다 (CORE-REQUEST 참고). -/
inductive Bearer
  | organ (o : Organ)
  | office (o : Office)
  /-- 국가 (CORE-REQUEST: Organ.state) -/
  | state
  /-- 정당 (CORE-REQUEST) -/
  | party
  deriving DecidableEq, Repr, Inhabited

/-- 배분의 양태 -/
inductive Modality
  /-- 할 수 있다 (권한) -/
  | power
  /-- 하여야 한다 / 의무를 진다 -/
  | duty
  /-- 받는다 / 보장된다 -/
  | entitlement
  deriving DecidableEq, Repr, Inhabited

/-- 권한·의무 한 건: 누가, 어떤 양태로, 무엇을, 누구에게(상대 기관) -/
structure Allocation where
  ref : Ref
  bearer : Bearer
  modality : Modality
  what : String
  /-- 상대 기관 (제소를 받는 기관 등) -/
  toward : Option Bearer := none
  deriving DecidableEq, Repr, Inhabited

/-- 위임 문구 종류를 텍스트 계층의 분류로 옮긴다 (위임 자리 대조용) -/
def phraseKind : DelegationPhrase → Text.DelegationKind
  | .byStatute => .byStatute
  | .asStatuteProvides => .asStatuteProvides
  | .statuteDefined => .statuteDefined
  | .byStatuteMeans => .byStatuteMeans
  | .presidentialDecree => .presidentialDecree
  | .ministerialOrdinance => .ministerialOrdinance
  | .internalRules => .internalRules

/-- 위임 자리 대조용 요약: (조, 항, 호, 종류) -/
structure SiteKey where
  art : Nat
  para : Nat
  item : Nat
  kind : Text.DelegationKind
  deriving DecidableEq, Repr

def siteKey {α : Type} (d : Delegated α) : SiteKey :=
  { art := d.ref.art, para := d.ref.para, item := d.ref.item, kind := phraseKind d.phrase }

def textSiteKey (s : Text.DelegationSite) : SiteKey :=
  { art := s.article, para := s.paragraph, item := s.item, kind := s.kind }

/-- 이 단위(제1~9조)의 본문 위임 자리 -/
def unitSites : List SiteKey :=
  (Text.delegationSites.filter (fun s => s.part == .main && decide (1 ≤ s.article) && decide (s.article ≤ 9))).map textSiteKey

/-!
## 제1조 [술어]

①대한민국은 민주공화국이다.
②대한민국의 주권은 국민에게 있고, 모든 권력은 국민으로부터 나온다.
-/

/-- 제1조 ① 민주공화국 -/
def democraticRepublic : OpenNorm :=
  { ref := art 1 1, name := "민주공화국", text := "대한민국은 민주공화국이다" }
/-- 제1조 ② 국민주권 -/
def popularSovereignty : OpenNorm :=
  { ref := art 1 2, name := "국민주권", text := "대한민국의 주권은 국민에게 있고" }
/-- 제1조 ② 모든 권력은 국민으로부터 -/
def powerFromPeople : OpenNorm :=
  { ref := art 1 2, name := "모든 권력은 국민으로부터", text := "모든 권력은 국민으로부터 나온다" }

/-- 제1조 ②: 주권자는 국민(`Organ.people`)이다. 판정 가능한 부분은 주체뿐이다. -/
def sovereign : Organ := .people

/-!
## 제2조 [구조]

①대한민국의 국민이 되는 요건은 법률로 정한다.
②국가는 법률이 정하는 바에 의하여 재외국민을 보호할 의무를 진다.
-/

/-- 제2조 ①: 국민이 되는 요건. 법률이 줄 것은 "어떤 사람(사실관계)이 국민인가"라는 판정이다. -/
def nationalityRequirements : Delegated (Situation → Prop) :=
  { ref := art 2 1, phrase := .byStatute, matter := "대한민국의 국민이 되는 요건" }

/-- 제2조 ②: 재외국민 보호의 내용과 방법 -/
def overseasNationalsProtection : Delegated Situation :=
  { ref := art 2 2, phrase := .asStatuteProvides, matter := "재외국민 보호의 내용과 방법" }

/-- 제2조 ②: 국가의 재외국민 보호 의무 -/
def art2_duty : Allocation :=
  { ref := art 2 2, bearer := .state, modality := .duty, what := "재외국민을 보호할 의무" }

/-- 제2조 ①: 국민 요건은 헌법이 조건을 걸지 않은 위임이므로 어떤 법률 값도 헌법 조건을 지킨다. -/
theorem art2_1_any_statute_respects (s : Statute nationalityRequirements) : s.Respects := trivial

/-!
## 제3조 [술어]

대한민국의 영토는 한반도와 그 부속도서로 한다.
-/

/-- 제3조 영토 조항. "한반도와 그 부속도서"의 범위는 헌법 문언만으로 정해지지 않는다. -/
def territory : OpenNorm :=
  { ref := art 3, name := "영토", text := "대한민국의 영토는 한반도와 그 부속도서로 한다" }

/-!
## 제4조 [술어]

대한민국은 통일을 지향하며, 자유민주적 기본질서에 입각한 평화적 통일정책을 수립하고 이를 추진한다.
-/

/-- 제4조 통일 지향 -/
def unification : OpenNorm :=
  { ref := art 4, name := "통일 지향", text := "대한민국은 통일을 지향하며" }
/-- 제4조 자유민주적 기본질서 -/
def liberalDemocraticOrder : OpenNorm :=
  { ref := art 4, name := "자유민주적 기본질서", text := "자유민주적 기본질서" }
/-- 제4조 평화적 통일정책 -/
def peacefulUnificationPolicy : OpenNorm :=
  { ref := art 4, name := "평화적 통일정책", text := "평화적 통일정책을 수립하고 이를 추진한다" }

/-!
## 제5조 [술어]

①대한민국은 국제평화의 유지에 노력하고 침략적 전쟁을 부인한다.
②국군은 국가의 안전보장과 국토방위의 신성한 의무를 수행함을 사명으로 하며, 그 정치적 중립성은 준수된다.
-/

/-- 제5조 ① 국제평화 유지 노력 -/
def internationalPeace : OpenNorm :=
  { ref := art 5 1, name := "국제평화 유지 노력", text := "국제평화의 유지에 노력하고" }
/-- 제5조 ① 침략적 전쟁 부인 -/
def aggressiveWarRenounced : OpenNorm :=
  { ref := art 5 1, name := "침략적 전쟁 부인", text := "침략적 전쟁을 부인한다" }
/-- 제5조 ② 국군의 사명 -/
def armedForcesMission : OpenNorm :=
  { ref := art 5 2, name := "국군의 사명", text := "국가의 안전보장과 국토방위의 신성한 의무를 수행함을 사명으로 하며" }
/-- 제5조 ② 국군의 정치적 중립성 -/
def armedForcesNeutrality : OpenNorm :=
  { ref := art 5 2, name := "국군의 정치적 중립성", text := "그 정치적 중립성은 준수된다" }

/-- 제5조 ②: 사명과 중립 의무의 주체는 국군 -/
def art5_duty : Allocation :=
  { ref := art 5 2, bearer := .organ .armedForces, modality := .duty, what := "안전보장과 국토방위의 의무 수행, 정치적 중립성 준수" }

/-!
## 제6조 [구조]

①헌법에 의하여 체결ㆍ공포된 조약과 일반적으로 승인된 국제법규는 국내법과 같은 효력을 가진다.
②외국인은 국제법과 조약이 정하는 바에 의하여 그 지위가 보장된다.
-/

/-- 조약 한 건에 대한 사실. -/
structure Treaty where
  /-- 헌법이 정한 절차로 체결되었는가 (제73조 대통령 체결, 제60조 ① 국회 동의가 필요한 경우 그 동의 포함) -/
  concludedPerConstitution : Bool
  /-- 공포되었는가 -/
  promulgated : Bool
  deriving DecidableEq, Repr

/-- 제6조 ① 조약 부분이 적용되는가: 헌법에 의하여 체결되고 공포된 조약.
    Reading: "체결ㆍ공포"를 두 요건의 연언으로 읽는다. -/
def art6_1_treatyClause (t : Treaty) : Prop :=
  t.concludedPerConstitution = true ∧ t.promulgated = true

instance (t : Treaty) : Decidable (art6_1_treatyClause t) := inferInstanceAs (Decidable (_ ∧ _))

/-- 제6조 ①: 국내법과 같은 효력 (조항이 주는 법적 효과의 이름) -/
inductive DomesticEffect | sameAsDomesticLaw
  deriving DecidableEq, Repr

/-- 제6조 ①: 일반적으로 승인된 국제법규. 어떤 규범이 여기에 해당하는지는 개방적이다. -/
def generallyRecognizedIntlLaw : OpenNorm :=
  { ref := art 6 1, name := "일반적으로 승인된 국제법규", text := "일반적으로 승인된 국제법규" }

/-- 제6조 ①의 조약 부분 요건은 두 가지가 다 필요하다: 공포되지 않은 조약에는 이 조항이 적용되지 않는다.
    (적용되지 않는다는 것이지, 다른 근거로 효력이 없다고 말하지는 않는다.) -/
theorem art6_1_needs_promulgation (t : Treaty) (h : t.promulgated = false) :
    ¬ art6_1_treatyClause t := by
  intro ⟨_, hp⟩; rw [hp] at h; exact Bool.noConfusion h

theorem art6_1_needs_conclusion (t : Treaty) (h : t.concludedPerConstitution = false) :
    ¬ art6_1_treatyClause t := by
  intro ⟨hc, _⟩; rw [hc] at h; exact Bool.noConfusion h

example : art6_1_treatyClause ⟨true, true⟩ := by decide
example : ¬ art6_1_treatyClause ⟨true, false⟩ := by decide

/-- 제6조 ② "국제법과 조약이 정하는 바에 의하여": 법률이 아니라 국제법에 맡긴 사항.
    core 의 `Delegated`는 법률 위임용 문구만 있어서 국소 구조로 둔다 (CORE-REQUEST). -/
structure IntlDelegated where
  ref : Ref
  matter : String
  deriving DecidableEq, Repr

/-- 제6조 ②: 외국인의 지위 -/
def foreignersStatus : IntlDelegated :=
  { ref := art 6 2, matter := "외국인의 지위 보장의 내용" }

/-- 제6조 ②: 외국인의 지위 보장 (주체 문구) -/
def foreignersRight : Right :=
  { ref := art 6 2, name := "외국인의 지위 보장", holder := .foreigners, text := "외국인은 국제법과 조약이 정하는 바에 의하여 그 지위가 보장된다" }

/-- 제6조 ① 교차 참조: 조약 체결(제73조), 국회 동의(제60조 ①), 공포(제53조 이하는 법률이라 해당 없음) -/
def art6_crossRefs : List Ref := [art 73, art 60 1]

/-!
## 제7조 [술어]

①공무원은 국민전체에 대한 봉사자이며, 국민에 대하여 책임을 진다.
②공무원의 신분과 정치적 중립성은 법률이 정하는 바에 의하여 보장된다.
-/

/-- 제7조 ① 국민전체에 대한 봉사자 -/
def servantOfWholePeople : OpenNorm :=
  { ref := art 7 1, name := "국민전체에 대한 봉사자", text := "공무원은 국민전체에 대한 봉사자이며" }
/-- 제7조 ① 국민에 대한 책임 -/
def accountableToPeople : OpenNorm :=
  { ref := art 7 1, name := "국민에 대한 책임", text := "국민에 대하여 책임을 진다" }
/-- 제7조 ② 공무원의 정치적 중립성 -/
def officialNeutrality : OpenNorm :=
  { ref := art 7 2, name := "공무원의 정치적 중립성", text := "공무원의 신분과 정치적 중립성은" }

/-- 제7조 ②: 공무원의 신분과 정치적 중립성 보장의 내용. 법률 내용이 중립성을 보장해야 한다는 조건을 단다
    (법률 내용 자체를 사실관계로 보고 개방 술어로 판정). -/
def civilServiceGuarantee : Delegated Situation :=
  { ref := art 7 2, phrase := .asStatuteProvides, matter := "공무원의 신분과 정치적 중립성 보장",
    constraint := fun s => officialNeutrality.Holds s }

/-- 제7조 ② 법률이 헌법 조건을 지킨다는 것은 정확히 중립성 규범이 그 법률 내용에서 충족된다는 뜻이다. -/
theorem art7_2_respects_iff (s : Statute civilServiceGuarantee) :
    s.Respects ↔ officialNeutrality.Holds s.value := Iff.rfl

/-- 제7조: 주체는 공무원 일반 -/
def art7_duty : Allocation :=
  { ref := art 7 1, bearer := .office .publicOfficial, modality := .duty, what := "국민전체에 대한 봉사, 국민에 대한 책임" }

/-!
## 제8조 [구조]

①정당의 설립은 자유이며, 복수정당제는 보장된다.
②정당은 그 목적ㆍ조직과 활동이 민주적이어야 하며, 국민의 정치적 의사형성에 참여하는데 필요한 조직을 가져야 한다.
③정당은 법률이 정하는 바에 의하여 국가의 보호를 받으며, 국가는 법률이 정하는 바에 의하여 정당운영에 필요한 자금을 보조할 수 있다.
④정당의 목적이나 활동이 민주적 기본질서에 위배될 때에는 정부는 헌법재판소에 그 해산을 제소할 수 있고, 정당은 헌법재판소의 심판에 의하여 해산된다.
-/

/-- 제8조 ① 정당 설립의 자유 -/
def partyFormationFreedom : Right :=
  { ref := art 8 1, name := "정당 설립의 자유", holder := .allCitizens, text := "정당의 설립은 자유이며" }

/-- 법률이 둔 정당 수의 상한 (없으면 none). 법률 계층의 사실이다. -/
structure PartyLaw where
  maxParties : Option Nat
  deriving DecidableEq, Repr

/-- 제8조 ① "복수정당제는 보장된다". Reading: 정당 수를 1 이하로 묶는 법률 상한은 복수정당제와 양립할 수 없다.
    상한이 2 이상이면 이 조항 문언만으로는 위반이 아니다(설립의 자유와의 관계는 제37조 ② 심사의 몫). -/
def MultiPartyCompatible (l : PartyLaw) : Prop :=
  match l.maxParties with
  | none => True
  | some k => 2 ≤ k

instance (l : PartyLaw) : Decidable (MultiPartyCompatible l) :=
  match l with
  | ⟨none⟩ => instDecidableTrue
  | ⟨some k⟩ => inferInstanceAs (Decidable (2 ≤ k))

/-- 제8조 ①: 일당제 상한은 복수정당제와 양립하지 않는다 -/
theorem art8_1_single_party_cap_incompatible (k : Nat) (hk : k ≤ 1) :
    ¬ MultiPartyCompatible ⟨some k⟩ := by
  simp only [MultiPartyCompatible]; omega

example : MultiPartyCompatible ⟨some 2⟩ := by decide
example : ¬ MultiPartyCompatible ⟨some 1⟩ := by decide
example : MultiPartyCompatible ⟨none⟩ := by decide

/-- 제8조 ② 정당의 목적·조직·활동의 민주성 -/
def partyInternalDemocracy : OpenNorm :=
  { ref := art 8 2, name := "정당의 민주성", text := "정당은 그 목적ㆍ조직과 활동이 민주적이어야 하며" }
/-- 제8조 ② 필요한 조직 -/
def partyNecessaryOrganization : OpenNorm :=
  { ref := art 8 2, name := "정당의 필요한 조직", text := "국민의 정치적 의사형성에 참여하는데 필요한 조직을 가져야 한다" }

/-- 제8조 ③ 첫째 자리: 정당이 받는 국가 보호의 내용 -/
def partyProtection : Delegated Situation :=
  { ref := art 8 3, phrase := .asStatuteProvides, matter := "정당에 대한 국가의 보호" }
/-- 제8조 ③ 둘째 자리: 정당운영자금 보조 -/
def partySubsidy : Delegated Situation :=
  { ref := art 8 3, phrase := .asStatuteProvides, matter := "정당운영에 필요한 자금의 보조" }

/-- 제8조 ③: 국가는 보조"할 수 있다" (의무가 아니라 권한) -/
def art8_3_subsidy : Allocation :=
  { ref := art 8 3, bearer := .state, modality := .power, what := "정당운영에 필요한 자금 보조" }
/-- 제8조 ③: 정당은 보호를 받는다 -/
def art8_3_protection : Allocation :=
  { ref := art 8 3, bearer := .party, modality := .entitlement, what := "법률이 정하는 국가의 보호" }

/-- 제8조 ④ 해산 사유. 제4조의 "자유민주적 기본질서"와 문구가 다르므로 다른 규범으로 둔다. -/
def democraticBasicOrder : OpenNorm :=
  { ref := art 8 4, name := "민주적 기본질서", text := "정당의 목적이나 활동이 민주적 기본질서에 위배될 때에는" }

/-- 제8조 ④: 정부의 해산 제소 권한, 상대는 헌법재판소 -/
def art8_4_petition : Allocation :=
  { ref := art 8 4, bearer := .organ .government, modality := .power, what := "정당해산의 제소",
    toward := some (.organ .constitutionalCourt) }

/-- 제8조 ④ 교차 참조: 헌재 관장(제111조 ① 3호), 인용 정족수(제113조 ①), 국무회의 심의(제89조 14호) -/
def art8_crossRefs : List Ref := [art 111 1 3, art 113 1, art 89 0 14]

/-- 정당해산 절차의 사실관계 -/
structure DissolutionCase where
  /-- 제소한 주체 (제소가 없으면 none) -/
  petitioner : Option Bearer
  /-- 헌법재판소의 해산 결정이 있었는가 -/
  ccDecision : Bool
  /-- 사실관계 -/
  situation : Situation

/-- 제8조 ④ 제소 요건: 제소 주체는 정부이고 해산 사유가 있을 때.
    Reading: "정부는 … 제소할 수 있고"를 제소권자를 정부로 한정하는 규정으로 읽는다. -/
def PetitionValid (c : DissolutionCase) : Prop :=
  c.petitioner = some (.organ .government) ∧ democraticBasicOrder.Holds c.situation

/-- 제8조 ④ 해산: 적법한 제소와 헌법재판소의 해산 결정. Reading: 해산의 유일한 경로로 읽는다
    ("정당은 헌법재판소의 심판에 의하여 해산된다"). 정족수(제113조 ①)는 제6장이 다룬다. -/
def Dissolved (c : DissolutionCase) : Prop :=
  PetitionValid c ∧ c.ccDecision = true

/-- 제8조 ④: 헌법재판소 결정 없이는 해산되지 않는다 (예: 정부·국회의 처분만으로는 불가) -/
theorem art8_4_no_dissolution_without_cc (c : DissolutionCase) (h : c.ccDecision = false) :
    ¬ Dissolved c := by
  intro ⟨_, hd⟩; rw [hd] at h; exact Bool.noConfusion h

/-- 제8조 ④: 정부가 아닌 주체의 제소로는 해산되지 않는다 -/
theorem art8_4_only_government_petitions (c : DissolutionCase) (b : Bearer)
    (hb : b ≠ .organ .government) (h : c.petitioner = some b) : ¬ Dissolved c := by
  intro ⟨⟨hp, _⟩, _⟩; rw [h] at hp; exact hb (Option.some.inj hp)

/-- 제8조 ④: 제소가 없으면 해산되지 않는다 -/
theorem art8_4_no_dissolution_without_petition (c : DissolutionCase) (h : c.petitioner = none) :
    ¬ Dissolved c := by
  intro ⟨⟨hp, _⟩, _⟩; rw [h] at hp; cases hp

/-- 제8조 ④: 해산되었다면 해산 사유(민주적 기본질서 위배)가 있었다 (필요조건) -/
theorem art8_4_dissolved_implies_ground (c : DissolutionCase) (h : Dissolved c) :
    democraticBasicOrder.Holds c.situation := h.1.2

/-- 제4조와 제8조 ④는 서로 다른 문구다 ("자유민주적 기본질서" ≠ "민주적 기본질서") -/
theorem art4_art8_orders_distinct : liberalDemocraticOrder ≠ democraticBasicOrder := by decide

/-!
## 제9조 [술어]

국가는 전통문화의 계승ㆍ발전과 민족문화의 창달에 노력하여야 한다.
-/

/-- 제9조 문화국가 -/
def culturalHeritage : OpenNorm :=
  { ref := art 9, name := "전통문화의 계승·발전과 민족문화의 창달", text := "국가는 전통문화의 계승ㆍ발전과 민족문화의 창달에 노력하여야 한다" }

def art9_duty : Allocation :=
  { ref := art 9, bearer := .state, modality := .duty, what := "전통문화 계승·발전, 민족문화 창달 노력" }

/-! ## 단위 점검 -/

/-- 이 단위의 개방적 규범 전부 -/
def openNorms : List OpenNorm :=
  [democraticRepublic, popularSovereignty, powerFromPeople, territory, unification, liberalDemocraticOrder,
   peacefulUnificationPolicy, internationalPeace, aggressiveWarRenounced, armedForcesMission,
   armedForcesNeutrality, generallyRecognizedIntlLaw, servantOfWholePeople, accountableToPeople,
   officialNeutrality, partyInternalDemocracy, partyNecessaryOrganization, democraticBasicOrder, culturalHeritage]

/-- 이 단위의 기본권 값 -/
def rights : List Right := [foreignersRight, partyFormationFreedom]

/-- 권한·의무 배분 -/
def allocations : List Allocation :=
  [art2_duty, art5_duty, art7_duty, art8_3_subsidy, art8_3_protection, art8_4_petition, art9_duty]

/-- 위임 값 (텍스트 계층 순서대로) -/
def delegationKeys : List SiteKey :=
  [siteKey nationalityRequirements, siteKey overseasNationalsProtection, siteKey civilServiceGuarantee,
   siteKey partyProtection, siteKey partySubsidy]

-- 인용문은 원문 그대로다
#guard openNorms.all (fun n => Text.quotes n.ref n.text)
#guard rights.all (fun r => Text.quotes r.ref r.text)

/-- 위임 자리 5곳이 모두 (조·항·종류까지) 대응하는 `Delegated` 값을 가진다 -/
theorem delegations_match_sites : delegationKeys = unitSites := by decide +kernel

/-- 조별 위임 자리 수가 맞는다 (제2조 2, 제7조 1, 제8조 2, 나머지 0) -/
theorem delegation_counts :
    (List.range' 1 9).all (fun n => (delegationKeys.filter (·.art == n)).length ==
      (Text.delegationSites.filter (fun s => s.part == .main && s.article == n)).length) = true := by
  decide +kernel

/-- 참조가 모두 실제 조·항·호를 가리킨다 -/
def allRefs : List Ref :=
  openNorms.map (·.ref) ++ rights.map (·.ref) ++ allocations.map (·.ref) ++ art6_crossRefs ++ art8_crossRefs ++
  [nationalityRequirements.ref, overseasNationalsProtection.ref, civilServiceGuarantee.ref, partyProtection.ref,
   partySubsidy.ref, foreignersStatus.ref]

theorem refs_exist : allRefs.all Text.refExists = true := by decide +kernel

/-- 모든 규범·권리가 이 단위의 조문을 가리킨다 -/
theorem refs_in_unit :
    (openNorms.map (·.ref) ++ rights.map (·.ref) ++ allocations.map (·.ref)).all
      (fun r => decide (1 ≤ r.art) && decide (r.art ≤ 9)) = true := by decide

end KoreaConstitution.Ch01General
