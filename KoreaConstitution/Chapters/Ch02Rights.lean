import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제2장 국민의 권리와 의무

작업 단위: 30개조 (증명 11, 구조 3, 술어 16). 재분류 근거는 source/reclassification.csv.
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.

설계 메모
* 기본권은 `Right` 값, 개방적 문구는 `OpenNorm` 값이다. 인용문은 모두 `#guard Text.quotes`로 원문과 대조한다.
* 판정 가능한 부분(영장 요건, 군사법원 관할, 형사보상 요건, 소급입법 금지 등)은 사실관계 구조와 술어로 적고,
  개방적 요건은 `OpenNorm.Holds`를 가정·연언으로만 쓴다.
* 제37조 ②는 core 의 `Restriction.Permitted`로 연결한다. 개별 조문이 더하는 금지(제21조 ②, 제13조 ②, 제23조 ③)는
  `Permitted` 위에 연언으로 얹는다.
-/
namespace KoreaConstitution.Ch02Rights

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
-- REVIEW: #103
def workList : List (Nat × Text.ArticleClass) := [
  (10, .predicateOnly),
  (11, .predicateOnly),  -- REVIEW: #38
  (12, .provable),  -- REVIEW: #26
  (13, .provable),  -- REVIEW: #27
  (14, .predicateOnly),
  (15, .predicateOnly),
  (16, .provable),  -- REVIEW: #39
  (17, .predicateOnly),
  (18, .predicateOnly),
  (19, .predicateOnly),
  (20, .predicateOnly),
  (21, .predicateOnly),
  (22, .predicateOnly),
  (23, .predicateOnly),
  (24, .structureOnly),
  (25, .structureOnly),
  (26, .provable),
  (27, .provable),  -- REVIEW: #28
  (28, .provable),  -- REVIEW: #29
  (29, .provable),
  (30, .provable),
  (31, .provable),  -- REVIEW: #40
  (32, .predicateOnly),
  (33, .provable),
  (34, .predicateOnly),
  (35, .predicateOnly),
  (36, .predicateOnly),
  (37, .predicateOnly),  -- REVIEW: #41
  (38, .structureOnly),
  (39, .provable)]

theorem workList_matches : workList = Text.classesOfChapter 2 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := (List.range' 10 30)

theorem done_eq_workList : done = workList.map (·.1) := by decide

/-! ## 공통 타입

권한·의무 배분은 core 의 `Actor`(=`Bearer`), `Modality`, `Competence`(=`Allocation`)를 쓴다.
국가는 `.organ .state`, 공공단체는 `.organ .publicEntity`. 위임 자리 대조 도구는 `Text.Checks`. -/

open KoreaConstitution.Text (SiteKey siteKey textSiteKey)

/-- 이 단위(제10~39조)의 본문 위임 자리 -/
def unitSites : List SiteKey := Text.sitesIn 10 39

/-- 제37조 ② 도식에 기본권 하나를 넣은 제한 -/
def restrictionOf (r : Right) (byStatute : Bool) (p : Option RestrictionPurpose) (s : Situation) : Restriction :=
  { right := r, byStatute := byStatute, purpose := p, situation := s }

/-!
## 제10조 [술어]

모든 국민은 인간으로서의 존엄과 가치를 가지며, 행복을 추구할 권리를 가진다. 국가는 개인이 가지는 불가침의 기본적 인권을 확인하고 이를 보장할 의무를 진다.
-/

/-- 제10조 인간으로서의 존엄과 가치 (core 의 `OpenNorm.dignity`를 권리 값으로도 둔다) -/
def dignityRight : Right :=
  { ref := art 10, name := "인간으로서의 존엄과 가치", holder := .allCitizens, text := "인간으로서의 존엄과 가치를 가지며" }
/-- 제10조 행복추구권 -/
def pursuitOfHappiness : Right :=
  { ref := art 10, name := "행복추구권", holder := .allCitizens, text := "행복을 추구할 권리를 가진다" }
/-- 제10조 불가침의 기본적 인권 -/
-- REVIEW: #3
def inviolableHumanRights : OpenNorm :=
  { ref := art 10, name := "불가침의 기본적 인권", text := "개인이 가지는 불가침의 기본적 인권을 확인하고 이를 보장할 의무를 진다" }
/-- 제10조: 국가의 기본권 확인·보장 의무 -/
def art10_duty : Allocation :=
  { ref := art 10, holder := .organ .state, modality := .duty, what := "불가침의 기본적 인권을 확인하고 보장할 의무" }

/-- 제10조 + 제37조 ②: 행복추구권도 법률 근거 없이 제한할 수 없다 -/
theorem art10_happiness_needs_statute (p : Option RestrictionPurpose) (s : Situation) :
    ¬ (restrictionOf pursuitOfHappiness false p s).Permitted :=
  Restriction.not_permitted_without_statute _ rfl

/-- 제10조: core 의 존엄 규범과 이 단위의 권리 값은 같은 조, 같은 문구를 가리킨다 -/
theorem art10_dignity_ref_agrees : dignityRight.ref = OpenNorm.dignity.ref := rfl

/-!
## 제11조 [술어]

①모든 국민은 법 앞에 평등하다. 누구든지 성별ㆍ종교 또는 사회적 신분에 의하여 정치적ㆍ경제적ㆍ사회적ㆍ문화적 생활의 모든 영역에 있어서 차별을 받지 아니한다.
②사회적 특수계급의 제도는 인정되지 아니하며, 어떠한 형태로도 이를 창설할 수 없다.
③훈장등의 영전은 이를 받은 자에게만 효력이 있고, 어떠한 특권도 이에 따르지 아니한다.
-/

/-- 제11조 ① 법 앞의 평등 -/
def equality : Right :=
  { ref := art 11 1, name := "법 앞의 평등", holder := .allCitizens, text := "모든 국민은 법 앞에 평등하다" }
/-- 제11조 ① 차별받지 아니할 권리 -/
def nonDiscrimination : Right :=
  { ref := art 11 1, name := "차별받지 아니할 권리", holder := .anyone,
    text := "누구든지 성별ㆍ종교 또는 사회적 신분에 의하여 정치적ㆍ경제적ㆍ사회적ㆍ문화적 생활의 모든 영역에 있어서 차별을 받지 아니한다" }
/-- 제11조 ① "차별" 해당 여부 (합리적 차별과의 구별은 해석 문제) -/
-- REVIEW: #3
def discrimination : OpenNorm :=
  { ref := art 11 1, name := "차별", text := "차별을 받지 아니한다" }
/-- 제11조 ② 사회적 특수계급 -/
-- REVIEW: #3
def specialSocialClass : OpenNorm :=
  { ref := art 11 2, name := "사회적 특수계급", text := "사회적 특수계급의 제도는 인정되지 아니하며" }

/-- 제11조 ① 차별 금지 사유 (열거) -/
inductive DiscriminationGround | sex | religion | socialStatus
  deriving DecidableEq, Repr
/-- 제11조 ① 생활 영역 -/
inductive LifeSphere | political | economic | social | cultural
  deriving DecidableEq, Repr

def listedGrounds : List DiscriminationGround := [.sex, .religion, .socialStatus]
def listedSpheres : List LifeSphere := [.political, .economic, .social, .cultural]

/-- 제11조 ①: 열거된 사유와 영역의 조합은 모두 차별 금지의 범위에 든다 ("모든 영역에 있어서").
    Reading: 열거된 사유는 예시인지 한정인지 다툼이 있다. 이 정의는 열거된 것이 "적어도" 포함된다는 것만 적는다. -/
-- REVIEW: #50
def ExplicitlyCovered (g : DiscriminationGround) (sp : LifeSphere) : Prop := g ∈ listedGrounds ∧ sp ∈ listedSpheres

instance (g : DiscriminationGround) (sp : LifeSphere) : Decidable (ExplicitlyCovered g sp) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 제11조 ①: 세 사유 × 네 영역, 열두 조합 전부가 명시적으로 포함된다 -/
theorem art11_1_all_combinations_covered (g : DiscriminationGround) (sp : LifeSphere) : ExplicitlyCovered g sp := by
  cases g <;> cases sp <;> decide

/-- 제11조 ③ 영전 한 건 -/
structure Honor where
  /-- 받은 사람 -/
  recipient : Nat
  /-- 영전에 붙은 특권 (없어야 한다) -/
  privileges : List String
  deriving DecidableEq, Repr

/-- 제11조 ③: 영전은 받은 자에게만 효력이 있다 -/
def Honor.EffectiveFor (h : Honor) (person : Nat) : Prop := person = h.recipient
/-- 제11조 ③: 어떠한 특권도 따르지 아니한다 -/
def Honor.Conforms (h : Honor) : Prop := h.privileges = []

instance (h : Honor) : Decidable h.Conforms := inferInstanceAs (Decidable (h.privileges = []))

/-- 제11조 ③: 영전은 상속·이전되지 않는다 (받은 자 아닌 사람에게 효력 없음) -/
theorem art11_3_not_transferable (h : Honor) (p : Nat) (hp : p ≠ h.recipient) : ¬ h.EffectiveFor p := hp

/-- 제11조 ③: 특권이 하나라도 붙은 영전은 이 조항에 어긋난다 -/
theorem art11_3_privilege_violates (h : Honor) (x : String) (hx : x ∈ h.privileges) : ¬ h.Conforms := by
  intro hc; rw [Honor.Conforms] at hc; rw [hc] at hx; cases hx

example : (Honor.mk 1 []).Conforms := by decide
example : ¬ (Honor.mk 1 ["연금"]).Conforms := by decide

/-!
## 제12조 [증명]

①모든 국민은 신체의 자유를 가진다. 누구든지 법률에 의하지 아니하고는 체포ㆍ구속ㆍ압수ㆍ수색 또는 심문을 받지 아니하며, 법률과 적법한 절차에 의하지 아니하고는 처벌ㆍ보안처분 또는 강제노역을 받지 아니한다.
②모든 국민은 고문을 받지 아니하며, 형사상 자기에게 불리한 진술을 강요당하지 아니한다.
③체포ㆍ구속ㆍ압수 또는 수색을 할 때에는 적법한 절차에 따라 검사의 신청에 의하여 법관이 발부한 영장을 제시하여야 한다. 다만, 현행범인인 경우와 장기 3년 이상의 형에 해당하는 죄를 범하고 도피 또는 증거인멸의 염려가 있을 때에는 사후에 영장을 청구할 수 있다.
④누구든지 체포 또는 구속을 당한 때에는 즉시 변호인의 조력을 받을 권리를 가진다. 다만, 형사피고인이 스스로 변호인을 구할 수 없을 때에는 법률이 정하는 바에 의하여 국가가 변호인을 붙인다.
⑤누구든지 체포 또는 구속의 이유와 변호인의 조력을 받을 권리가 있음을 고지받지 아니하고는 체포 또는 구속을 당하지 아니한다. 체포 또는 구속을 당한 자의 가족등 법률이 정하는 자에게는 그 이유와 일시ㆍ장소가 지체없이 통지되어야 한다.
⑥누구든지 체포 또는 구속을 당한 때에는 적부의 심사를 법원에 청구할 권리를 가진다.
⑦피고인의 자백이 고문ㆍ폭행ㆍ협박ㆍ구속의 부당한 장기화 또는 기망 기타의 방법에 의하여 자의로 진술된 것이 아니라고 인정될 때 또는 정식재판에 있어서 피고인의 자백이 그에게 불리한 유일한 증거일 때에는 이를 유죄의 증거로 삼거나 이를 이유로 처벌할 수 없다.
-/

/-- 제12조 ① 신체의 자유 -/
def personalLiberty : Right :=
  { ref := art 12 1, name := "신체의 자유", holder := .allCitizens, text := "모든 국민은 신체의 자유를 가진다" }
/-- 제12조 ① 적법한 절차 -/
-- REVIEW: #3
def dueProcess : OpenNorm :=
  { ref := art 12 1, name := "적법한 절차", text := "법률과 적법한 절차에 의하지 아니하고는" }
/-- 제12조 ② 고문 금지, 진술거부권 -/
def noTorture : Right :=
  { ref := art 12 2, name := "고문을 받지 아니할 권리", holder := .allCitizens, text := "모든 국민은 고문을 받지 아니하며" }
def noSelfIncrimination : Right :=
  { ref := art 12 2, name := "진술거부권", holder := .allCitizens, text := "형사상 자기에게 불리한 진술을 강요당하지 아니한다" }
/-- 제12조 ④ 변호인의 조력을 받을 권리 -/
def counselRight : Right :=
  { ref := art 12 4, name := "변호인의 조력을 받을 권리", holder := .anyone, text := "즉시 변호인의 조력을 받을 권리를 가진다" }
/-- 제12조 ⑥ 체포·구속 적부심사 청구권 -/
def habeasReview : Right :=
  { ref := art 12 6, name := "적부심사 청구권", holder := .anyone, text := "적부의 심사를 법원에 청구할 권리를 가진다" }

/-- 제12조 ① 신체에 대한 강제 처분의 종류 -/
inductive CoerciveMeasure
  | arrest | detention | seizure | search | interrogation
  | punishment | securityMeasure | forcedLabor
  deriving DecidableEq, Repr

/-- 제12조 ① 둘째 문장 뒤쪽: 처벌·보안처분·강제노역 (적법한 절차까지 요구) -/
def CoerciveMeasure.isSanction : CoerciveMeasure → Bool
  | .punishment | .securityMeasure | .forcedLabor => true
  | _ => false

/-- 강제 처분 한 건 -/
structure CoerciveAction where
  measure : CoerciveMeasure
  /-- 법률 근거가 있는가 -/
  statutoryBasis : Bool
  situation : Situation

/-- 제12조 ①: 모든 처분은 법률에 의하여야 하고, 제재(처벌·보안처분·강제노역)는 적법한 절차까지 거쳐야 한다. -/
def Art12_1Ok (a : CoerciveAction) : Prop :=
  a.statutoryBasis = true ∧ (a.measure.isSanction = true → dueProcess.Holds a.situation)

/-- 제12조 ① 첫째 위임: "법률에 의하지 아니하고는" 체포·구속·압수·수색·심문을 받지 아니한다 -/
-- REVIEW: #15
def arrestByStatute : Delegated Situation :=
  { ref := art 12 1, phrase := .byStatuteMeans, matter := "체포·구속·압수·수색·심문의 요건 (법률유보)" }
/-- 제12조 ① 둘째 위임: "법률과 적법한 절차에 의하지 아니하고는" 처벌·보안처분·강제노역을 받지 아니한다 -/
-- REVIEW: #15
def sanctionByStatuteAndDueProcess : Delegated Situation :=
  { ref := art 12 1, phrase := .byStatuteMeans, matter := "처벌·보안처분·강제노역의 요건과 절차",
    constraint := fun s => dueProcess.Holds s }

/-- 제12조 ①: 법률 근거 없는 체포·구속·압수·수색·심문·처벌은 허용되지 않는다 -/
theorem art12_1_needs_statute (a : CoerciveAction) (h : a.statutoryBasis = false) : ¬ Art12_1Ok a := by
  intro ⟨hs, _⟩; rw [hs] at h; exact Bool.noConfusion h

/-- 제12조 ①: 제재가 아닌 처분(체포 등)에는 이 항이 법률 근거만 요구한다 (적법절차는 제12조 ③이 영장 절차로 따로 건다) -/
theorem art12_1_non_sanction_iff (a : CoerciveAction) (h : a.measure.isSanction = false) :
    Art12_1Ok a ↔ a.statutoryBasis = true := by
  constructor
  · exact fun hp => hp.1
  · intro hs; exact ⟨hs, fun h' => by rw [h] at h'; exact Bool.noConfusion h'⟩

/-- 영장주의 규칙: 누가 신청하고 누가 발부하는가, 사후 영장 예외가 있는가 -/
structure WarrantRule where
  ref : Ref
  applicant : Office
  issuer : Office
  /-- 적용 대상 처분 -/
  measures : List CoerciveMeasure
  /-- 문언에 사후 영장 예외가 있는가 -/
  hasExPostException : Bool
  deriving DecidableEq, Repr

/-- 제12조 ③: 체포·구속·압수·수색, 검사의 신청, 법관의 발부, 단서에 사후 영장 예외 -/
def art12_3_warrant : WarrantRule :=
  { ref := art 12 3, applicant := .prosecutor, issuer := .judge,
    measures := [.arrest, .detention, .seizure, .search], hasExPostException := true }

/-- 제12조 ③ 영장 발부·신청의 배분 -/
def art12_3_allocation : Allocation :=
  { ref := art 12 3, holder := .office .judge, modality := .power, what := "체포·구속·압수·수색 영장의 발부",
    onApplicationOf := some (.office .prosecutor) }

/-- 제12조 ③ 단서의 "장기 3년 이상의 형": 법정형 장기(년)의 문턱.
    Reading: "장기"는 법정형의 상한, "이상"은 3년을 포함한다. -/
-- REVIEW: #51
def exPostSentence : Threshold := .atLeast 3

theorem exPostSentence_passes (y : Nat) : exPostSentence.Holds y 0 ↔ 3 ≤ y := Iff.rfl

example : exPostSentence.Holds 3 0 := by decide
example : ¬ exPostSentence.Holds 2 0 := by decide

/-- 제12조 ③ "도피 또는 증거인멸의 염려" -/
-- REVIEW: #3
def fleeOrDestroyRisk : OpenNorm :=
  { ref := art 12 3, name := "도피 또는 증거인멸의 염려", text := "도피 또는 증거인멸의 염려가 있을 때에는" }

/-- 영장 없이 먼저 한 처분의 사실관계 -/
structure WarrantlessCase where
  /-- 현행범인인가 -/
  flagrante : Bool
  /-- 해당 죄의 법정형 장기(년) -/
  maxYears : Nat
  situation : Situation

/-- 제12조 ③ 단서: 사후에 영장을 청구할 수 있는 경우 -/
def ExPostAllowed (c : WarrantlessCase) : Prop :=
  c.flagrante = true ∨ (exPostSentence.Holds c.maxYears 0 ∧ fleeOrDestroyRisk.Holds c.situation)

/-- 제12조 ③: 현행범인이면 사후 영장이 허용된다 -/
theorem art12_3_flagrante_ex_post (c : WarrantlessCase) (h : c.flagrante = true) : ExPostAllowed c := Or.inl h

/-- 제12조 ③: 현행범인이 아니고 법정형 장기가 3년 미만이면, 염려가 있어도 사전 영장이 필요하다 -/
theorem art12_3_prior_warrant_required (c : WarrantlessCase) (hf : c.flagrante = false) (hy : c.maxYears < 3) :
    ¬ ExPostAllowed c := by
  intro h
  rcases h with h | ⟨h, _⟩
  · rw [hf] at h; exact Bool.noConfusion h
  · rw [exPostSentence_passes] at h; omega

/-- 제12조 ③: 장기 3년 이상이고 염려가 있으면(해석으로 인정되면) 사후 영장이 허용된다 -/
theorem art12_3_serious_crime_ex_post (c : WarrantlessCase) (hy : 3 ≤ c.maxYears)
    (hr : fleeOrDestroyRisk.Holds c.situation) : ExPostAllowed c :=
  Or.inr ⟨(exPostSentence_passes _).mpr hy, hr⟩

/-- 제12조 ③: 장기 3년 이상이라도 염려가 없으면 현행범이 아닌 한 사후 영장 사유가 아니다 (필요조건) -/
theorem art12_3_ex_post_needs_risk (c : WarrantlessCase) (hf : c.flagrante = false) (h : ExPostAllowed c) :
    fleeOrDestroyRisk.Holds c.situation := by
  rcases h with h | ⟨_, h⟩
  · rw [hf] at h; exact Bool.noConfusion h
  · exact h

/-- 제12조 ④ 단서: 형사피고인을 위한 국선변호 -/
-- REVIEW: #15
def publicDefender : Delegated Situation :=
  { ref := art 12 4, phrase := .asStatuteProvides, matter := "스스로 변호인을 구할 수 없는 형사피고인에게 국가가 변호인을 붙이는 요건과 절차" }
def art12_4_allocation : Allocation :=
  { ref := art 12 4, holder := .organ .state, modality := .duty, what := "스스로 변호인을 구할 수 없는 형사피고인에게 변호인을 붙인다" }

/-- 제12조 ⑤ 둘째 문장: 통지받을 사람(가족 등) -/
-- REVIEW: #15
def notifiedPersons : Delegated (List String) :=
  { ref := art 12 5, phrase := .statuteDefined, matter := "체포·구속 사실을 통지받을 가족등 법률이 정하는 자" }

/-- 제12조 ⑤ 첫째 문장의 고지 -/
structure ArrestNotice where
  reasonGiven : Bool
  counselRightGiven : Bool
  deriving DecidableEq, Repr

/-- 제12조 ⑤: 이유와 변호인 조력권을 모두 고지받아야 체포·구속할 수 있다 -/
def Art12_5Ok (n : ArrestNotice) : Prop := n.reasonGiven = true ∧ n.counselRightGiven = true

instance (n : ArrestNotice) : Decidable (Art12_5Ok n) := inferInstanceAs (Decidable (_ ∧ _))

theorem art12_5_both_required (n : ArrestNotice) : Art12_5Ok n ↔ n = ⟨true, true⟩ := by
  cases n with | mk a b => cases a <;> cases b <;> decide

example : ¬ Art12_5Ok ⟨true, false⟩ := by decide

/-- 제12조 ⑥: 적부심사 청구의 상대는 법원 -/
def art12_6_allocation : Allocation :=
  { ref := art 12 6, holder := .holder .anyone, modality := .entitlement, what := "체포·구속 적부심사 청구",
    toward := some (.organ .courts) }

/-- 제12조 ⑦ "자의로 진술된 것이 아니라고 인정될 때" -/
-- REVIEW: #3
def involuntaryConfession : OpenNorm :=
  { ref := art 12 7, name := "자의로 진술된 것이 아님",
    text := "고문ㆍ폭행ㆍ협박ㆍ구속의 부당한 장기화 또는 기망 기타의 방법에 의하여 자의로 진술된 것이 아니라고 인정될 때" }

/-- 자백 한 건 -/
structure Confession where
  /-- 정식재판인가 -/
  formalTrial : Bool
  /-- 피고인에게 불리한 유일한 증거인가 -/
  soleEvidence : Bool
  situation : Situation

/-- 제12조 ⑦: 유죄의 증거로 삼을 수 없는 자백 -/
def Confession.Excluded (c : Confession) : Prop :=
  involuntaryConfession.Holds c.situation ∨ (c.formalTrial = true ∧ c.soleEvidence = true)

/-- 제12조 ⑦: 정식재판에서 유일한 불리한 증거인 자백은 임의성이 인정되어도 유죄의 근거가 될 수 없다 -/
theorem art12_7_sole_confession_excluded (c : Confession) (h1 : c.formalTrial = true) (h2 : c.soleEvidence = true) :
    c.Excluded := Or.inr ⟨h1, h2⟩

/-- 제12조 ⑦: 임의성이 없다고 인정된 자백은 재판 종류와 상관없이 배제된다 -/
theorem art12_7_involuntary_excluded (c : Confession) (h : involuntaryConfession.Holds c.situation) :
    c.Excluded := Or.inl h

/-- 제12조 ⑦: 보강증거가 있으면(유일한 증거가 아니면) 둘째 사유는 적용되지 않는다. 이때 배제는 임의성 문제로만 남는다 -/
theorem art12_7_corroborated_iff (c : Confession) (h : c.soleEvidence = false) :
    c.Excluded ↔ involuntaryConfession.Holds c.situation := by
  constructor
  · intro hx; rcases hx with hx | ⟨_, hs⟩
    · exact hx
    · rw [h] at hs; exact Bool.noConfusion hs
  · exact Or.inl

/-!
## 제13조 [증명]

①모든 국민은 행위시의 법률에 의하여 범죄를 구성하지 아니하는 행위로 소추되지 아니하며, 동일한 범죄에 대하여 거듭 처벌받지 아니한다.
②모든 국민은 소급입법에 의하여 참정권의 제한을 받거나 재산권을 박탈당하지 아니한다.
③모든 국민은 자기의 행위가 아닌 친족의 행위로 인하여 불이익한 처우를 받지 아니한다.
-/

/-- 제13조 ① 형벌불소급·일사부재리 -/
def noRetroactivePunishment : Right :=
  { ref := art 13 1, name := "형벌불소급", holder := .allCitizens, text := "행위시의 법률에 의하여 범죄를 구성하지 아니하는 행위로 소추되지 아니하며" }
def doubleJeopardy : Right :=
  { ref := art 13 1, name := "일사부재리", holder := .allCitizens, text := "동일한 범죄에 대하여 거듭 처벌받지 아니한다" }
def noRetroactiveDeprivation : Right :=
  { ref := art 13 2, name := "소급입법에 의한 참정권 제한·재산권 박탈 금지", holder := .allCitizens,
    text := "소급입법에 의하여 참정권의 제한을 받거나 재산권을 박탈당하지 아니한다" }
def noGuiltByAssociation : Right :=
  { ref := art 13 3, name := "연좌제 금지", holder := .allCitizens, text := "자기의 행위가 아닌 친족의 행위로 인하여 불이익한 처우를 받지 아니한다" }

/-- 제13조 ① "행위시의 법률에 의하여": 범죄 구성 여부는 행위 당시의 법률이 정한다 (형벌법규 법률주의).
    입법자에게 채울 사항을 맡기는 위임이 아니라 어떤 법률을 적용하는가에 대한 제약이므로,
    텍스트 계층은 이 자리를 위임 자리가 아닌 `StatuteMentionKind.legality`로 분류한다. -/
-- REVIEW: #47
def crimeByLawAtTimeRef : Ref := art 13 1

theorem art13_1_tagged_legality :
    Text.statuteMentions.any (fun m => m.article == 13 && m.paragraph == 1 && m.kind == .legality) = true ∧
    Text.sitesOf .main 13 = [] := by decide +kernel

/-- 형벌 법규 한 건: 시행일, 폐지일, 어떤 행위 유형을 범죄로 하는가 -/
structure PenalLaw where
  effective : Date
  repealed : Option Date
  covers : Nat → Bool

/-- 법규가 날짜 t 에 시행 중인가. Reading: 시행일 포함, 폐지일 불포함. -/
-- REVIEW: #52
def PenalLaw.InForceAt (l : PenalLaw) (t : Date) : Prop :=
  l.effective.day ≤ t.day ∧ ∀ r, l.repealed = some r → t.day < r.day

/-- 행위 한 건 -/
structure Act where
  date : Date
  kind : Nat
  deriving DecidableEq, Repr

/-- 제13조 ①: 행위시의 법률에 의하여 범죄를 구성하는가 (소추의 필요조건) -/
def ConstitutesCrimeAtTime (laws : List PenalLaw) (a : Act) : Prop :=
  ∃ l ∈ laws, l.InForceAt a.date ∧ l.covers a.kind = true

/-- 제13조 ①: 행위 뒤에 시행된 법률을 더해도 행위시 범죄 성립 여부는 바뀌지 않는다 (사후입법 무력) -/
theorem art13_1_ex_post_law_irrelevant (laws : List PenalLaw) (l : PenalLaw) (a : Act)
    (h : a.date.day < l.effective.day) :
    ConstitutesCrimeAtTime (laws ++ [l]) a ↔ ConstitutesCrimeAtTime laws a := by
  constructor
  · intro ⟨l', hl', hin, hc⟩
    rcases List.mem_append.mp hl' with h1 | h1
    · exact ⟨l', h1, hin, hc⟩
    · have he : l' = l := by simpa using h1
      rw [he] at hin
      have := hin.1
      omega
  · intro ⟨l', hl', hin, hc⟩
    exact ⟨l', List.mem_append.mpr (Or.inl hl'), hin, hc⟩

/-- 제13조 ①: 행위 당시 시행 중인 형벌 법규가 없으면 소추할 수 없다 -/
theorem art13_1_no_law_no_crime (laws : List PenalLaw) (a : Act)
    (h : ∀ l ∈ laws, ¬ l.InForceAt a.date) : ¬ ConstitutesCrimeAtTime laws a := by
  intro ⟨l, hl, hin, _⟩; exact h l hl hin

/-- 제13조 ①: 행위 전에 폐지된 법규로는 소추할 수 없다 -/
theorem art13_1_repealed_before_act (l : PenalLaw) (a : Act) (r : Date) (hr : l.repealed = some r)
    (h : r.day ≤ a.date.day) : ¬ l.InForceAt a.date := by
  intro ⟨_, h2⟩; have := h2 r hr; omega

/-- 제13조 ① 일사부재리: 같은 범죄(식별자)에 대한 처벌이 두 번 이상 없어야 한다.
    Reading: "동일한 범죄"의 동일성 판단은 식별자 부여에서 끝난 것으로 둔다 (동일성 자체는 해석 문제). -/
-- REVIEW: #52
def NoDoublePunishment (punished : List Nat) : Prop := punished.Nodup

theorem art13_1_twice_violates (c : Nat) (rest : List Nat) : ¬ NoDoublePunishment (c :: c :: rest) := by
  simp [NoDoublePunishment]

/-- 제13조 ② 소급입법의 대상 -/
inductive RetroTarget
  /-- 참정권의 제한 -/
  | politicalRightsRestriction
  /-- 재산권의 박탈 -/
  | propertyDeprivation
  | other
  deriving DecidableEq, Repr

/-- 입법 한 건 -/
structure Enactment where
  enacted : Date
  /-- 효과가 미치기 시작하는 날 -/
  appliesFrom : Date
  target : RetroTarget
  deriving DecidableEq, Repr

/-- 소급입법: 효과가 제정일 전으로 미친다. Reading: 진정소급만 잡는다 (부진정소급은 해석 문제). -/
-- REVIEW: #52
def Enactment.Retroactive (e : Enactment) : Prop := e.appliesFrom.day < e.enacted.day

instance (e : Enactment) : Decidable e.Retroactive := inferInstanceAs (Decidable (e.appliesFrom.day < e.enacted.day))

/-- 제13조 ②: 금지되는 소급입법 -/
def Art13_2Prohibited (e : Enactment) : Prop :=
  e.Retroactive ∧ (e.target = .politicalRightsRestriction ∨ e.target = .propertyDeprivation)

instance (e : Enactment) : Decidable (Art13_2Prohibited e) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

example : Art13_2Prohibited ⟨⟨10⟩, ⟨9⟩, .propertyDeprivation⟩ := by decide
example : ¬ Art13_2Prohibited ⟨⟨10⟩, ⟨10⟩, .propertyDeprivation⟩ := by decide
example : ¬ Art13_2Prohibited ⟨⟨10⟩, ⟨9⟩, .other⟩ := by decide

/-- 제13조 ②와 제37조 ②: 제37조 ②의 요건을 다 갖춘 제한이라도 제13조 ②가 금지하는 소급입법이면 허용되지 않는다 -/
def PermittedNonRetro (r : Restriction) (e : Enactment) : Prop := r.PermittedWith (¬ Art13_2Prohibited e)

theorem art13_2_overrides_37_2 (r : Restriction) (e : Enactment) (h : Art13_2Prohibited e) :
    ¬ PermittedNonRetro r e := fun ⟨_, h'⟩ => h' h

/-- 제13조 ②: 장래효 입법은 이 항에 걸리지 않는다 -/
theorem art13_2_prospective_ok (e : Enactment) (h : e.enacted.day ≤ e.appliesFrom.day) : ¬ Art13_2Prohibited e := by
  intro ⟨hr, _⟩; unfold Enactment.Retroactive at hr; omega

/-- 제13조 ② 참정권의 교차 참조: 선거권(제24조), 공무담임권(제25조), 국민투표권(제72조, 제130조 ②) -/
def politicalRightsRefs : List Ref := [art 24, art 25, art 72, art 130 2]

/-- 제13조: 권리의 주체와 내용 -/
def art13_allocations : List Allocation :=
  [{ ref := art 13 1, holder := .holder .allCitizens, modality := .entitlement, what := "행위시법에 의하지 않은 소추·이중처벌을 받지 않음" },
   { ref := art 13 2, holder := .holder .allCitizens, modality := .entitlement, what := "소급입법에 의한 참정권 제한·재산권 박탈을 받지 않음" },
   { ref := art 13 3, holder := .holder .allCitizens, modality := .entitlement, what := "친족의 행위로 인한 불이익 처우를 받지 않음" }]

/-- 제13조 ③ 불이익한 처우의 근거 -/
inductive TreatmentBasis | ownAct | relativesAct | other
  deriving DecidableEq, Repr

/-- 제13조 ③: 친족의 행위를 이유로 한 불이익 처우 금지 -/
def Art13_3Prohibited (b : TreatmentBasis) (disadvantageous : Bool) : Prop :=
  b = .relativesAct ∧ disadvantageous = true

instance (b : TreatmentBasis) (d : Bool) : Decidable (Art13_3Prohibited b d) := inferInstanceAs (Decidable (_ ∧ _))

theorem art13_3_own_act_not_covered (d : Bool) : ¬ Art13_3Prohibited .ownAct d := by
  intro ⟨h, _⟩; cases h
example : Art13_3Prohibited .relativesAct true := by decide

/-!
## 제14조 [술어]

모든 국민은 거주ㆍ이전의 자유를 가진다.
-/

/-- 제14조 거주·이전의 자유 -/
def residenceMovement : Right :=
  { ref := art 14, name := "거주·이전의 자유", holder := .allCitizens, text := "거주ㆍ이전의 자유를 가진다" }

/-!
## 제15조 [술어]

모든 국민은 직업선택의 자유를 가진다.
-/

/-- 제15조 직업선택의 자유 -/
def occupationChoice : Right :=
  { ref := art 15, name := "직업선택의 자유", holder := .allCitizens, text := "직업선택의 자유를 가진다" }

/-- 제15조 + 제37조 ②: 목적(국가안전보장·질서유지·공공복리) 없는 직업 제한은 허용되지 않는다 -/
theorem art15_restriction_needs_purpose (s : Situation) :
    ¬ (restrictionOf occupationChoice true none s).Permitted :=
  Restriction.not_permitted_without_purpose _ rfl

/-!
## 제16조 [증명]

모든 국민은 주거의 자유를 침해받지 아니한다. 주거에 대한 압수나 수색을 할 때에는 검사의 신청에 의하여 법관이 발부한 영장을 제시하여야 한다.
-/

/-- 제16조 주거의 자유 -/
def residenceInviolability : Right :=
  { ref := art 16, name := "주거의 자유", holder := .allCitizens, text := "모든 국민은 주거의 자유를 침해받지 아니한다" }

/-- 제16조 둘째 문장: 주거 압수·수색 영장. 문언에 사후 영장 단서가 없다. -/
def art16_warrant : WarrantRule :=
  { ref := art 16, applicant := .prosecutor, issuer := .judge, measures := [.seizure, .search], hasExPostException := false }

/-- 제12조 ③과 제16조는 같은 신청권자(검사)와 발부권자(법관)를 둔다 -/
theorem art12_art16_same_authorities :
    art12_3_warrant.applicant = art16_warrant.applicant ∧ art12_3_warrant.issuer = art16_warrant.issuer := ⟨rfl, rfl⟩

/-- 제16조의 처분은 제12조 ③의 처분에 포함된다 (압수·수색) -/
theorem art16_measures_subset_art12 : art16_warrant.measures.all (· ∈ art12_3_warrant.measures) = true := by decide

/-- 제16조 문언 자체에는 사후 영장 예외가 없다 (예외 인정 여부는 해석 문제로 남는다) -/
theorem art16_no_textual_exception : art16_warrant.hasExPostException = false := rfl

/-- 제16조 둘째 문장: 주거 압수·수색은 검사의 신청, 법관의 영장, 제시가 모두 있어야 적법하다. -/
structure HomeSearch where
  prosecutorRequest : Bool
  judgeWarrant : Bool
  presented : Bool
  deriving DecidableEq, Repr

def HomeSearch.Lawful (s : HomeSearch) : Prop :=
  s.prosecutorRequest = true ∧ s.judgeWarrant = true ∧ s.presented = true

theorem homeSearch_needs_request (s : HomeSearch) (h : s.prosecutorRequest = false) : ¬ s.Lawful := by
  intro hl; simp only [HomeSearch.Lawful] at hl; rw [h] at hl; exact Bool.noConfusion hl.1

theorem homeSearch_needs_warrant (s : HomeSearch) (h : s.judgeWarrant = false) : ¬ s.Lawful := by
  intro hl; simp only [HomeSearch.Lawful] at hl; rw [h] at hl; exact Bool.noConfusion hl.2.1

theorem homeSearch_needs_presentation (s : HomeSearch) (h : s.presented = false) : ¬ s.Lawful := by
  intro hl; simp only [HomeSearch.Lawful] at hl; rw [h] at hl; exact Bool.noConfusion hl.2.2

/-!
## 제17조 [술어]

모든 국민은 사생활의 비밀과 자유를 침해받지 아니한다.
-/

/-- 제17조 사생활의 비밀과 자유 -/
def privacy : Right :=
  { ref := art 17, name := "사생활의 비밀과 자유", holder := .allCitizens, text := "사생활의 비밀과 자유를 침해받지 아니한다" }

/-!
## 제18조 [술어]

모든 국민은 통신의 비밀을 침해받지 아니한다.
-/

/-- 제18조 통신의 비밀 -/
def communicationSecrecy : Right :=
  { ref := art 18, name := "통신의 비밀", holder := .allCitizens, text := "통신의 비밀을 침해받지 아니한다" }

/-!
## 제19조 [술어]

모든 국민은 양심의 자유를 가진다.
-/

/-- 제19조 양심의 자유 -/
def conscience : Right :=
  { ref := art 19, name := "양심의 자유", holder := .allCitizens, text := "양심의 자유를 가진다" }

/-!
## 제20조 [술어]

①모든 국민은 종교의 자유를 가진다.
②국교는 인정되지 아니하며, 종교와 정치는 분리된다.
-/

/-- 제20조 ① 종교의 자유 -/
def religion : Right :=
  { ref := art 20 1, name := "종교의 자유", holder := .allCitizens, text := "종교의 자유를 가진다" }
/-- 제20조 ② 정교분리 -/
-- REVIEW: #3
def churchStateSeparation : OpenNorm :=
  { ref := art 20 2, name := "정교분리", text := "종교와 정치는 분리된다" }

/-- 제20조 ② 첫째 부분: 국교 지정 여부 (법률 계층의 사실) -/
structure ReligionLaw where
  stateReligion : Option String
  deriving DecidableEq, Repr

/-- 제20조 ② "국교는 인정되지 아니하며" -/
def Art20_2Ok (l : ReligionLaw) : Prop := l.stateReligion = none

instance (l : ReligionLaw) : Decidable (Art20_2Ok l) := inferInstanceAs (Decidable (l.stateReligion = none))

theorem art20_2_no_state_religion (x : String) : ¬ Art20_2Ok ⟨some x⟩ := by
  intro h; cases h
example : Art20_2Ok ⟨none⟩ := by decide

/-!
## 제21조 [술어]

①모든 국민은 언론ㆍ출판의 자유와 집회ㆍ결사의 자유를 가진다.
②언론ㆍ출판에 대한 허가나 검열과 집회ㆍ결사에 대한 허가는 인정되지 아니한다.
③통신ㆍ방송의 시설기준과 신문의 기능을 보장하기 위하여 필요한 사항은 법률로 정한다.
④언론ㆍ출판은 타인의 명예나 권리 또는 공중도덕이나 사회윤리를 침해하여서는 아니된다. 언론ㆍ출판이 타인의 명예나 권리를 침해한 때에는 피해자는 이에 대한 피해의 배상을 청구할 수 있다.
-/

/-- 제21조 ① 언론·출판, 집회·결사의 자유 -/
def speechPress : Right :=
  { ref := art 21 1, name := "언론·출판의 자유", holder := .allCitizens, text := "언론ㆍ출판의 자유" }
def assemblyAssociation : Right :=
  { ref := art 21 1, name := "집회·결사의 자유", holder := .allCitizens, text := "집회ㆍ결사의 자유를 가진다" }
/-- 제21조 ④ 언론·출판의 한계 -/
-- REVIEW: #3
def speechLimits : OpenNorm :=
  { ref := art 21 4, name := "언론·출판의 한계", text := "타인의 명예나 권리 또는 공중도덕이나 사회윤리를 침해하여서는 아니된다" }

/-- 제21조 ③: 통신·방송 시설기준과 신문 기능 보장에 필요한 사항 -/
-- REVIEW: #15
def mediaStandards : Delegated Situation :=
  { ref := art 21 3, phrase := .byStatute, matter := "통신·방송의 시설기준과 신문의 기능을 보장하기 위하여 필요한 사항" }

/-- 제21조 ④ 둘째 문장: 피해자의 배상 청구 -/
def art21_4_allocation : Allocation :=
  { ref := art 21 4, holder := .holder (.specific "언론·출판으로 명예나 권리를 침해당한 피해자"), modality := .entitlement,
    what := "피해의 배상 청구" }

/-- 표현 제한의 수단 -/
inductive SpeechMeasure | licensing | censorship | subsequentSanction | other
  deriving DecidableEq, Repr

/-- 제21조 ②의 두 영역 -/
inductive ExpressionDomain | speechPress | assemblyAssociation
  deriving DecidableEq, Repr

/-- 제21조 ②: 언론·출판에는 허가와 검열, 집회·결사에는 허가가 금지된다 -/
def Art21_2Banned : SpeechMeasure → ExpressionDomain → Bool
  | .licensing, _ => true
  | .censorship, .speechPress => true
  | _, _ => false

/-- 제21조 ② + 제37조 ②: 표현 제한이 허용되려면 제37조 ②를 채우고 제21조 ②의 금지 수단이 아니어야 한다 -/
def SpeechRestrictionPermitted (r : Restriction) (m : SpeechMeasure) (d : ExpressionDomain) : Prop :=
  r.PermittedWith (Art21_2Banned m d = false)

/-- 제21조 ②: 허가제는 제37조 ② 요건을 다 갖춰도 허용되지 않는다 -/
theorem art21_2_licensing_never (r : Restriction) (d : ExpressionDomain) :
    ¬ SpeechRestrictionPermitted r .licensing d := by
  intro ⟨_, h⟩; cases d <;> exact Bool.noConfusion h

/-- 제21조 ②: 언론·출판 검열도 마찬가지 -/
theorem art21_2_censorship_never (r : Restriction) : ¬ SpeechRestrictionPermitted r .censorship .speechPress := by
  intro ⟨_, h⟩; exact Bool.noConfusion h

/-- 제21조 ②의 문언은 집회·결사에 대해 "검열"을 따로 적지 않는다 (금지 여부는 이 항 문언만으로 나오지 않는다) -/
theorem art21_2_assembly_censorship_not_listed : Art21_2Banned .censorship .assemblyAssociation = false := rfl

/-- 사후 제재는 제21조 ②가 아니라 제37조 ②의 심사만 받는다 -/
theorem art21_2_subsequent_reduces (r : Restriction) (d : ExpressionDomain) :
    SpeechRestrictionPermitted r .subsequentSanction d ↔ r.Permitted := by
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by cases d <;> rfl⟩

/-!
## 제22조 [술어]

①모든 국민은 학문과 예술의 자유를 가진다.
②저작자ㆍ발명가ㆍ과학기술자와 예술가의 권리는 법률로써 보호한다.
-/

/-- 제22조 ① 학문과 예술의 자유 -/
def scholarshipArts : Right :=
  { ref := art 22 1, name := "학문과 예술의 자유", holder := .allCitizens, text := "학문과 예술의 자유를 가진다" }
/-- 제22조 ② 저작자 등의 권리 -/
def intellectualProperty : Right :=
  { ref := art 22 2, name := "저작자·발명가·과학기술자와 예술가의 권리", holder := .specific "저작자ㆍ발명가ㆍ과학기술자와 예술가",
    text := "저작자ㆍ발명가ㆍ과학기술자와 예술가의 권리는 법률로써 보호한다" }
-- REVIEW: #15
def ipProtection : Delegated Situation :=
  { ref := art 22 2, phrase := .byStatuteMeans, matter := "저작자·발명가·과학기술자와 예술가의 권리 보호" }

/-!
## 제23조 [술어]

①모든 국민의 재산권은 보장된다. 그 내용과 한계는 법률로 정한다.
②재산권의 행사는 공공복리에 적합하도록 하여야 한다.
③공공필요에 의한 재산권의 수용ㆍ사용 또는 제한 및 그에 대한 보상은 법률로써 하되, 정당한 보상을 지급하여야 한다.
-/

/-- 제23조 ① 재산권 -/
def property : Right :=
  { ref := art 23 1, name := "재산권", holder := .allCitizens, text := "모든 국민의 재산권은 보장된다" }
/-- 제23조 ①: 재산권의 내용과 한계 -/
-- REVIEW: #15
def propertyContent : Delegated Situation :=
  { ref := art 23 1, phrase := .byStatute, matter := "재산권의 내용과 한계" }
/-- 제23조 ② 공공복리 적합 의무 -/
-- REVIEW: #3
def propertySocialBond : OpenNorm :=
  { ref := art 23 2, name := "재산권 행사의 공공복리 적합성", text := "재산권의 행사는 공공복리에 적합하도록 하여야 한다" }
/-- 제23조 ③ 공공필요 -/
-- REVIEW: #3
def publicNecessity : OpenNorm :=
  { ref := art 23 3, name := "공공필요", text := "공공필요에 의한 재산권의 수용ㆍ사용 또는 제한" }
/-- 제23조 ③ 정당한 보상 -/
-- REVIEW: #3
def justCompensation : OpenNorm :=
  { ref := art 23 3, name := "정당한 보상", text := "정당한 보상을 지급하여야 한다" }
/-- 제23조 ③: 수용·사용·제한과 보상은 법률로써 -/
-- REVIEW: #15
def expropriationLaw : Delegated Situation :=
  { ref := art 23 3, phrase := .byStatuteMeans, matter := "공공필요에 의한 재산권의 수용·사용·제한과 그 보상" }

/-- 공용침해 한 건 -/
structure Expropriation where
  byStatute : Bool
  /-- 보상 규정이 있는가 -/
  compensationProvided : Bool
  situation : Situation

/-- 제23조 ③: 법률로써, 공공필요에 의하여, 정당한 보상과 함께 -/
def Expropriation.Permitted (e : Expropriation) : Prop :=
  e.byStatute = true ∧ publicNecessity.Holds e.situation ∧ e.compensationProvided = true ∧ justCompensation.Holds e.situation

/-- 제23조 ③: 보상 없는 수용은 허용되지 않는다 -/
theorem art23_3_no_compensation (e : Expropriation) (h : e.compensationProvided = false) : ¬ e.Permitted := by
  intro ⟨_, _, hc, _⟩; rw [hc] at h; exact Bool.noConfusion h

/-- 제23조 ③: 법률 근거 없는 수용은 허용되지 않는다 -/
theorem art23_3_no_statute (e : Expropriation) (h : e.byStatute = false) : ¬ e.Permitted := by
  intro ⟨hs, _⟩; rw [hs] at h; exact Bool.noConfusion h

/-- 제23조 ③: 허용된 수용에는 공공필요가 있다 (필요조건) -/
theorem art23_3_needs_public_necessity (e : Expropriation) (h : e.Permitted) : publicNecessity.Holds e.situation := h.2.1

/-!
## 제24조 [구조]

모든 국민은 법률이 정하는 바에 의하여 선거권을 가진다.
-/

/-- 제24조 선거권 -/
def suffrage : Right :=
  { ref := art 24, name := "선거권", holder := .allCitizens, text := "모든 국민은 법률이 정하는 바에 의하여 선거권을 가진다" }
/-- 제24조: 선거권의 요건과 행사 방법. 법률이 줄 것은 "누가 선거권을 가지는가"의 판정이다. -/
-- REVIEW: #15
def suffrageLaw : Delegated (Situation → Prop) :=
  { ref := art 24, phrase := .asStatuteProvides, matter := "선거권의 요건과 행사" }
def art24_allocation : Allocation :=
  { ref := art 24, holder := .holder .allCitizens, modality := .entitlement, what := "선거권" }
/-- 제24조 교차 참조: 대통령 선거(제67조 ①), 국회의원 선거(제41조 ①), 선거 연령은 헌법이 정하지 않음 -/
def art24_crossRefs : List Ref := [art 67 1, art 41 1]

/-!
## 제25조 [구조]

모든 국민은 법률이 정하는 바에 의하여 공무담임권을 가진다.
-/

/-- 제25조 공무담임권 -/
def publicOffice : Right :=
  { ref := art 25, name := "공무담임권", holder := .allCitizens, text := "모든 국민은 법률이 정하는 바에 의하여 공무담임권을 가진다" }
-- REVIEW: #15
def publicOfficeLaw : Delegated (Situation → Prop) :=
  { ref := art 25, phrase := .asStatuteProvides, matter := "공무담임권의 요건과 내용" }
def art25_allocation : Allocation :=
  { ref := art 25, holder := .holder .allCitizens, modality := .entitlement, what := "공무담임권" }
/-- 제25조 교차 참조: 대통령 피선거 연령(제67조 ④) -/
def art25_crossRefs : List Ref := [art 67 4]

/-!
## 제26조 [증명]

①모든 국민은 법률이 정하는 바에 의하여 국가기관에 문서로 청원할 권리를 가진다.
②국가는 청원에 대하여 심사할 의무를 진다.
-/

/-- 제26조 ① 청원권 -/
def petition : Right :=
  { ref := art 26 1, name := "청원권", holder := .allCitizens, text := "국가기관에 문서로 청원할 권리를 가진다" }
-- REVIEW: #15
def petitionLaw : Delegated Situation :=
  { ref := art 26 1, phrase := .asStatuteProvides, matter := "청원의 절차와 방법" }
def art26_1_allocation : Allocation :=
  { ref := art 26 1, holder := .holder .allCitizens, modality := .entitlement, what := "문서로 청원",
    toward := some (.organ .state) }
/-- 제26조 ②: 국가의 심사 의무 -/
def art26_2_allocation : Allocation :=
  { ref := art 26 2, holder := .organ .state, modality := .duty, what := "청원 심사" }
/-- 제26조 교차 참조: 정부 정책 관련 청원은 국무회의 심의(제89조 15호) -/
def art26_crossRefs : List Ref := [art 89 0 15]

inductive PetitionForm | written | oral
  deriving DecidableEq, Repr

/-- 제26조 ①이 보장하는 청원: 국가기관에 문서로. Reading: 구두 청원을 금지하는 것은 아니고, 이 항의 보장 범위 밖일 뿐이다. -/
-- REVIEW: #53
def Art26Covered (f : PetitionForm) : Prop := f = .written

instance (f : PetitionForm) : Decidable (Art26Covered f) := inferInstanceAs (Decidable (f = .written))

theorem art26_oral_not_covered : ¬ Art26Covered .oral := by decide

/-- 제26조: 청원권(국민)과 심사 의무(국가)는 서로 맞물린다: 청원의 상대와 심사 의무의 주체가 같다 -/
theorem art26_petition_meets_duty : art26_1_allocation.toward = some art26_2_allocation.holder := rfl

/-!
## 제27조 [증명]

①모든 국민은 헌법과 법률이 정한 법관에 의하여 법률에 의한 재판을 받을 권리를 가진다.
②군인 또는 군무원이 아닌 국민은 대한민국의 영역 안에서는 중대한 군사상 기밀ㆍ초병ㆍ초소ㆍ유독음식물공급ㆍ포로ㆍ군용물에 관한 죄중 법률이 정한 경우와 비상계엄이 선포된 경우를 제외하고는 군사법원의 재판을 받지 아니한다.
③모든 국민은 신속한 재판을 받을 권리를 가진다. 형사피고인은 상당한 이유가 없는 한 지체없이 공개재판을 받을 권리를 가진다.
④형사피고인은 유죄의 판결이 확정될 때까지는 무죄로 추정된다.
⑤형사피해자는 법률이 정하는 바에 의하여 당해 사건의 재판절차에서 진술할 수 있다.
-/

/-- 제27조 ① 재판을 받을 권리 -/
def fairTrial : Right :=
  { ref := art 27 1, name := "재판을 받을 권리", holder := .allCitizens, text := "헌법과 법률이 정한 법관에 의하여 법률에 의한 재판을 받을 권리를 가진다" }
/-- 제27조 ①: 법관의 자격 (제101조 ③도 법률에 맡긴다) -/
-- REVIEW: #15
def judgeQualification : Delegated Situation :=
  { ref := art 27 1, phrase := .statuteDefined, matter := "재판할 법관 (헌법과 법률이 정한 법관)" }
/-- 제27조 ①: 재판의 근거 법률 -/
-- REVIEW: #15
def trialByLaw : Delegated Situation :=
  { ref := art 27 1, phrase := .byStatuteMeans, matter := "재판의 근거가 되는 법률" }

/-- 제27조 ② 군사법원 재판 예외로 열거된 죄 -/
inductive MilitaryOffense
  | militarySecrets | sentinel | guardPost | poisonedFood | prisonersOfWar | militaryProperty
  /-- 열거되지 않은 죄 -/
  | other
  deriving DecidableEq, Repr

def listedMilitaryOffenses : List MilitaryOffense :=
  [.militarySecrets, .sentinel, .guardPost, .poisonedFood, .prisonersOfWar, .militaryProperty]

/-- 제27조 ②: "…에 관한 죄중 법률이 정한 경우". 헌법 조건: 법률은 열거된 죄 안에서만 고를 수 있다. -/
-- REVIEW: #15
def militaryCourtCases : Delegated (List MilitaryOffense) :=
  { ref := art 27 2, phrase := .statuteDefined, matter := "민간인이 군사법원 재판을 받는 죄의 범위",
    constraint := fun l => ∀ o ∈ l, o ∈ listedMilitaryOffenses }

/-- 재판 사건의 사실관계 -/
structure TrialCase where
  /-- 군인 또는 군무원이 아닌 국민인가 -/
  civilian : Bool
  /-- 대한민국 영역 안인가 -/
  inTerritory : Bool
  /-- 비상계엄이 선포되었는가 (제77조) -/
  martialLaw : Bool
  offense : MilitaryOffense
  deriving DecidableEq, Repr

/-- 제27조 ②가 군사법원 재판을 막지 않는 경우 -/
def Art27_2Allows (s : Statute militaryCourtCases) (c : TrialCase) : Prop :=
  c.civilian = false ∨ c.inTerritory = false ∨ c.martialLaw = true ∨ c.offense ∈ s.value

/-- 제27조 ②: 영역 안의 민간인은 비상계엄이 아니면 열거되지 않은 죄로 군사법원 재판을 받지 않는다 (어떤 합헌 법률이 와도) -/
theorem art27_2_unlisted_offense (s : Statute militaryCourtCases) (hs : s.Respects) (c : TrialCase)
    (h1 : c.civilian = true) (h2 : c.inTerritory = true) (h3 : c.martialLaw = false) (h4 : c.offense = .other) :
    ¬ Art27_2Allows s c := by
  intro h
  rcases h with h | h | h | h
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h2] at h; exact Bool.noConfusion h
  · rw [h3] at h; exact Bool.noConfusion h
  · have hm : c.offense ∈ listedMilitaryOffenses := hs c.offense h
    rw [h4] at hm; simp [listedMilitaryOffenses] at hm

/-- 제27조 ②: 법률이 정하지 않은 죄라면 열거된 죄라도 (평시) 민간인을 군사법원에 세울 수 없다 -/
theorem art27_2_needs_statute (s : Statute militaryCourtCases) (c : TrialCase)
    (h1 : c.civilian = true) (h2 : c.inTerritory = true) (h3 : c.martialLaw = false) (h4 : c.offense ∉ s.value) :
    ¬ Art27_2Allows s c := by
  intro h
  rcases h with h | h | h | h
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h2] at h; exact Bool.noConfusion h
  · rw [h3] at h; exact Bool.noConfusion h
  · exact h4 h

/-- 제27조 ②: 비상계엄 중에는 이 항이 군사법원 재판을 막지 않는다 -/
theorem art27_2_martial_law (s : Statute militaryCourtCases) (c : TrialCase) (h : c.martialLaw = true) :
    Art27_2Allows s c := Or.inr (Or.inr (Or.inl h))

/-- 제27조 ② 교차 참조: 비상계엄(제77조 ①·③), 군사법원(제110조 ①), 비상계엄하 단심(제110조 ④) -/
def art27_crossRefs : List Ref := [art 77 1, art 77 3, art 110 1, art 110 4]

/-- 제27조 ②: 민간인 재판권의 예외적 주체는 군사법원 -/
def art27_2_allocation : Allocation :=
  { ref := art 27 2, holder := .organ .militaryCourts, modality := .power,
    what := "군인·군무원이 아닌 국민에 대한 재판 (열거된 죄 중 법률이 정한 경우와 비상계엄 시에 한함)" }

/-- 제27조 ③ 신속한 재판, 공개재판 -/
def speedyTrial : Right :=
  { ref := art 27 3, name := "신속한 재판을 받을 권리", holder := .allCitizens, text := "모든 국민은 신속한 재판을 받을 권리를 가진다" }
def publicTrial : Right :=
  { ref := art 27 3, name := "공개재판을 받을 권리", holder := .specific "형사피고인",
    text := "형사피고인은 상당한 이유가 없는 한 지체없이 공개재판을 받을 권리를 가진다" }
-- REVIEW: #3
def publicTrialException : OpenNorm :=
  { ref := art 27 3, name := "상당한 이유", text := "상당한 이유가 없는 한" }

/-- 제27조 ④ 무죄추정 -/
def presumptionOfInnocence : Right :=
  { ref := art 27 4, name := "무죄추정", holder := .specific "형사피고인", text := "형사피고인은 유죄의 판결이 확정될 때까지는 무죄로 추정된다" }

inductive Verdict | none | convictedNonFinal | convictedFinal | acquitted
  deriving DecidableEq, Repr

/-- 제27조 ④: 무죄로 추정되는가 -/
def presumedInnocent : Verdict → Bool
  | .convictedFinal => false
  | _ => true

/-- 제27조 ④: 추정이 깨지는 것은 유죄 판결이 확정된 때뿐이다 (1심 유죄로는 깨지지 않는다) -/
theorem art27_4_only_final_conviction (v : Verdict) : presumedInnocent v = false ↔ v = .convictedFinal := by
  cases v <;> decide

/-- 제27조 ⑤ 형사피해자의 진술권 -/
-- REVIEW: #15
def victimStatement : Delegated Situation :=
  { ref := art 27 5, phrase := .asStatuteProvides, matter := "형사피해자의 재판절차 진술" }
def victimStatementRight : Right :=
  { ref := art 27 5, name := "형사피해자의 재판절차진술권", holder := .specific "형사피해자",
    text := "형사피해자는 법률이 정하는 바에 의하여 당해 사건의 재판절차에서 진술할 수 있다" }

/-!
## 제28조 [증명]

형사피의자 또는 형사피고인으로서 구금되었던 자가 법률이 정하는 불기소처분을 받거나 무죄판결을 받은 때에는 법률이 정하는 바에 의하여 국가에 정당한 보상을 청구할 수 있다.
-/

/-- 제28조 형사보상청구권 -/
def criminalCompensation : Right :=
  { ref := art 28, name := "형사보상청구권", holder := .specific "구금되었던 형사피의자 또는 형사피고인",
    text := "국가에 정당한 보상을 청구할 수 있다" }
/-- 제28조: 청구 절차 (텍스트 계층 순서상 첫째 자리) -/
-- REVIEW: #15
def criminalCompensationProcedure : Delegated Situation :=
  { ref := art 28, phrase := .asStatuteProvides, matter := "형사보상 청구의 절차와 보상의 내용" }
/-- 제28조: 보상 대상인 불기소처분의 종류 (식별자 목록) -/
-- REVIEW: #15
def compensableNonProsecution : Delegated (List Nat) :=
  { ref := art 28, phrase := .statuteDefined, matter := "보상 대상인 불기소처분" }
-- REVIEW: #3
def criminalJustCompensation : OpenNorm :=
  { ref := art 28, name := "형사보상의 정당한 보상", text := "국가에 정당한 보상을 청구할 수 있다" }

def art28_allocation : Allocation :=
  { ref := art 28, holder := .holder criminalCompensation.holder, modality := .entitlement, what := "정당한 보상 청구",
    toward := some (.organ .state) }

inductive Disposition
  /-- 불기소처분 (종류 식별자) -/
  | nonProsecution (kind : Nat)
  | acquittal
  | conviction
  | pending
  deriving DecidableEq, Repr

structure DetentionCase where
  /-- 형사피의자 또는 형사피고인으로서 구금되었는가 -/
  detained : Bool
  disposition : Disposition
  deriving DecidableEq, Repr

/-- 제28조: 형사보상 청구 요건 -/
def Art28Claim (s : Statute compensableNonProsecution) (c : DetentionCase) : Prop :=
  c.detained = true ∧
  (match c.disposition with
   | .acquittal => True
   | .nonProsecution k => k ∈ s.value
   | _ => False)

/-- 제28조: 구금되지 않았으면 청구할 수 없다 -/
theorem art28_needs_detention (s : Statute compensableNonProsecution) (c : DetentionCase) (h : c.detained = false) :
    ¬ Art28Claim s c := by
  intro ⟨hd, _⟩; rw [hd] at h; exact Bool.noConfusion h

/-- 제28조: 유죄 판결이면 청구할 수 없다 -/
theorem art28_conviction_excluded (s : Statute compensableNonProsecution) (c : DetentionCase)
    (h : c.disposition = .conviction) : ¬ Art28Claim s c := by
  intro ⟨_, hm⟩; rw [h] at hm; exact hm

/-- 제28조: 구금되었다가 무죄판결을 받으면 어떤 법률이 와도 청구 요건을 채운다 -/
theorem art28_acquittal_claims (s : Statute compensableNonProsecution) (c : DetentionCase)
    (h1 : c.detained = true) (h2 : c.disposition = .acquittal) : Art28Claim s c := by
  refine ⟨h1, ?_⟩; rw [h2]; trivial

/-!
## 제29조 [증명]

①공무원의 직무상 불법행위로 손해를 받은 국민은 법률이 정하는 바에 의하여 국가 또는 공공단체에 정당한 배상을 청구할 수 있다. 이 경우 공무원 자신의 책임은 면제되지 아니한다.
②군인ㆍ군무원ㆍ경찰공무원 기타 법률이 정하는 자가 전투ㆍ훈련등 직무집행과 관련하여 받은 손해에 대하여는 법률이 정하는 보상 외에 국가 또는 공공단체에 공무원의 직무상 불법행위로 인한 배상은 청구할 수 없다.
-/

/-- 제29조 ① 국가배상청구권 -/
def stateLiability : Right :=
  { ref := art 29 1, name := "국가배상청구권", holder := .specific "공무원의 직무상 불법행위로 손해를 받은 국민",
    text := "국가 또는 공공단체에 정당한 배상을 청구할 수 있다" }
-- REVIEW: #15
def stateLiabilityLaw : Delegated Situation :=
  { ref := art 29 1, phrase := .asStatuteProvides, matter := "국가배상 청구의 요건과 절차" }
def art29_1_allocation : Allocation :=
  { ref := art 29 1, holder := .holder (.specific "공무원의 직무상 불법행위로 손해를 받은 국민"), modality := .entitlement,
    what := "정당한 배상 청구", toward := some (.organ .state) }
def art29_1_allocationPublic : Allocation :=
  { ref := art 29 1, holder := .holder (.specific "공무원의 직무상 불법행위로 손해를 받은 국민"), modality := .entitlement,
    what := "정당한 배상 청구", toward := some (.organ .publicEntity) }
/-- 제29조 ① 둘째 문장: 공무원 자신의 책임은 면제되지 않는다 -/
def officialPersonalLiability : Allocation :=
  { ref := art 29 1, holder := .office .publicOfficial, modality := .duty, what := "직무상 불법행위에 대한 자신의 책임 (면제되지 아니함)" }

/-- 제29조 ②: "기타 법률이 정하는 자" (식별자 목록) -/
-- REVIEW: #15
def otherExcludedClaimants : Delegated (List Nat) :=
  { ref := art 29 2, phrase := .statuteDefined, matter := "이중배상이 금지되는 기타 법률이 정하는 자" }
/-- 제29조 ②: "법률이 정하는 보상" -/
-- REVIEW: #15
def statutoryMilitaryCompensation : Delegated Situation :=
  { ref := art 29 2, phrase := .statuteDefined, matter := "군인 등이 받는 법률이 정하는 보상" }

inductive Claimant | soldier | militaryCivilian | police | other (id : Nat)
  deriving DecidableEq, Repr

/-- 제29조 ②의 세 신분을 core 직위(`Office.soldier` 등)로 옮긴다. 법률이 더하는 "기타" 신분은 직위가 아니다. -/
def Claimant.office? : Claimant → Option Office
  | .soldier => some .soldier
  | .militaryCivilian => some .militaryCivilian
  | .police => some .policeOfficer
  | .other _ => none

/-- 제29조 ②: 이중배상 금지 대상인가 -/
def Excluded29 (s : Statute otherExcludedClaimants) : Claimant → Prop
  | .other i => i ∈ s.value
  | _ => True

/-- 제29조 ②: 직무상 불법행위로 인한 배상(법률이 정하는 보상 외)을 청구할 수 있는가.
    Reading: "전투ㆍ훈련등 직무집행과 관련하여"는 사실관계 쪽 Bool 로 둔다. -/
-- REVIEW: #54
def TortClaimAvailable (s : Statute otherExcludedClaimants) (c : Claimant) (dutyRelated : Bool) : Prop :=
  ¬ (Excluded29 s c ∧ dutyRelated = true)

/-- 제29조 ②: 군인·군무원·경찰공무원은 직무 관련 손해에 대해 어떤 법률이 와도 배상을 청구할 수 없다 -/
theorem art29_2_soldier_barred (s : Statute otherExcludedClaimants) : ¬ TortClaimAvailable s .soldier true :=
  fun h => h ⟨trivial, rfl⟩
theorem art29_2_police_barred (s : Statute otherExcludedClaimants) : ¬ TortClaimAvailable s .police true :=
  fun h => h ⟨trivial, rfl⟩

/-- 제29조 ②: 직무와 관련 없는 손해는 이 항에 걸리지 않는다 -/
theorem art29_2_off_duty_ok (s : Statute otherExcludedClaimants) (c : Claimant) : TortClaimAvailable s c false := by
  intro ⟨_, h⟩; exact Bool.noConfusion h

/-- 제29조 ②: 법률이 지정하지 않은 일반 국민은 이 항에 걸리지 않는다 -/
theorem art29_2_unlisted_ok (s : Statute otherExcludedClaimants) (i : Nat) (h : i ∉ s.value) (d : Bool) :
    TortClaimAvailable s (.other i) d := fun ⟨hx, _⟩ => h hx

/-!
## 제30조 [증명]

타인의 범죄행위로 인하여 생명ㆍ신체에 대한 피해를 받은 국민은 법률이 정하는 바에 의하여 국가로부터 구조를 받을 수 있다.
-/

/-- 제30조 범죄피해자구조청구권 -/
def crimeVictimAid : Right :=
  { ref := art 30, name := "범죄피해자구조청구권", holder := .specific "타인의 범죄행위로 생명ㆍ신체에 대한 피해를 받은 국민",
    text := "타인의 범죄행위로 인하여 생명ㆍ신체에 대한 피해를 받은 국민은 법률이 정하는 바에 의하여 국가로부터 구조를 받을 수 있다" }
-- REVIEW: #15
def crimeVictimAidLaw : Delegated Situation :=
  { ref := art 30, phrase := .asStatuteProvides, matter := "범죄피해자 구조의 요건과 내용" }
def art30_allocation : Allocation :=
  { ref := art 30, holder := .holder crimeVictimAid.holder, modality := .entitlement, what := "국가로부터 구조", toward := some (.organ .state) }

inductive HarmKind | lifeOrBody | propertyOnly
  deriving DecidableEq, Repr
inductive HarmCause | othersCrime | ownAct | accident
  deriving DecidableEq, Repr

/-- 제30조가 구조 대상으로 삼는 피해 -/
def Art30Covered (k : HarmKind) (c : HarmCause) : Prop := k = .lifeOrBody ∧ c = .othersCrime

instance (k : HarmKind) (c : HarmCause) : Decidable (Art30Covered k c) := inferInstanceAs (Decidable (_ ∧ _))

/-- 제30조: 재산 피해만 있는 경우와 범죄 아닌 원인은 이 조의 대상이 아니다 -/
theorem art30_property_not_covered (c : HarmCause) : ¬ Art30Covered .propertyOnly c := by
  intro ⟨h, _⟩; cases h
theorem art30_needs_crime (k : HarmKind) : ¬ Art30Covered k .accident := by
  intro ⟨_, h⟩; cases h
example : Art30Covered .lifeOrBody .othersCrime := by decide

/-!
## 제31조 [증명]

①모든 국민은 능력에 따라 균등하게 교육을 받을 권리를 가진다.
②모든 국민은 그 보호하는 자녀에게 적어도 초등교육과 법률이 정하는 교육을 받게 할 의무를 진다.
③의무교육은 무상으로 한다.
④교육의 자주성ㆍ전문성ㆍ정치적 중립성 및 대학의 자율성은 법률이 정하는 바에 의하여 보장된다.
⑤국가는 평생교육을 진흥하여야 한다.
⑥학교교육 및 평생교육을 포함한 교육제도와 그 운영, 교육재정 및 교원의 지위에 관한 기본적인 사항은 법률로 정한다.
-/

/-- 제31조 ① 교육을 받을 권리 -/
def education : Right :=
  { ref := art 31 1, name := "교육을 받을 권리", holder := .allCitizens, text := "능력에 따라 균등하게 교육을 받을 권리를 가진다" }
-- REVIEW: #3
def equalEducation : OpenNorm :=
  { ref := art 31 1, name := "능력에 따른 균등한 교육", text := "능력에 따라 균등하게" }
/-- 제31조 ④ 교육의 자주성 등 -/
-- REVIEW: #3
def educationAutonomy : OpenNorm :=
  { ref := art 31 4, name := "교육의 자주성·전문성·정치적 중립성 및 대학의 자율성",
    text := "교육의 자주성ㆍ전문성ㆍ정치적 중립성 및 대학의 자율성은" }
-- REVIEW: #15
def educationAutonomyLaw : Delegated Situation :=
  { ref := art 31 4, phrase := .asStatuteProvides, matter := "교육의 자주성·전문성·정치적 중립성 및 대학의 자율성 보장",
    constraint := fun s => educationAutonomy.Holds s }
/-- 제31조 ⑤ 평생교육 진흥 -/
-- REVIEW: #3
def lifelongEducation : OpenNorm :=
  { ref := art 31 5, name := "평생교육 진흥", text := "국가는 평생교육을 진흥하여야 한다" }
def art31_5_allocation : Allocation :=
  { ref := art 31 5, holder := .organ .state, modality := .duty, what := "평생교육 진흥" }
/-- 제31조 ⑥ 교육제도 법정주의 -/
-- REVIEW: #15
def educationSystemLaw : Delegated Situation :=
  { ref := art 31 6, phrase := .byStatute, matter := "교육제도와 그 운영, 교육재정 및 교원의 지위에 관한 기본적인 사항" }

inductive EduLevel | primary | middle | high | other (n : Nat)
  deriving DecidableEq, Repr

/-- 제31조 ②: 초등교육 외에 법률이 정하는 의무교육 -/
-- REVIEW: #15
def compulsoryEducationLaw : Delegated (List EduLevel) :=
  { ref := art 31 2, phrase := .statuteDefined, matter := "초등교육 외에 받게 할 의무가 있는 교육" }

/-- 제31조 ②: 보호자가 받게 할 의무가 있는 교육 = 초등교육 + 법률이 정하는 교육 -/
def compulsoryLevels (s : Statute compulsoryEducationLaw) : List EduLevel := .primary :: s.value

def art31_2_allocation : Allocation :=
  { ref := art 31 2, holder := .holder .allCitizens, modality := .duty, what := "보호하는 자녀에게 의무교육을 받게 할 의무" }

/-- 제31조 ③: 무상이어야 하는 교육. Reading: "무상"의 범위(수업료만인지 등)는 해석 문제로 두고 대상만 정한다. -/
-- REVIEW: #55
def MustBeFree (s : Statute compulsoryEducationLaw) (l : EduLevel) : Prop := l ∈ compulsoryLevels s

/-- 제31조 ②: 어떤 법률이 와도 초등교육은 의무교육이다 (법률로 뺄 수 없다) -/
theorem art31_2_primary_always (s : Statute compulsoryEducationLaw) : EduLevel.primary ∈ compulsoryLevels s :=
  List.mem_cons_self

/-- 제31조 ②·③: 따라서 초등교육은 언제나 무상이다 -/
theorem art31_3_primary_free (s : Statute compulsoryEducationLaw) : MustBeFree s .primary :=
  art31_2_primary_always s

/-- 제31조 ②·③: 법률이 의무교육으로 정한 모든 단계도 무상이어야 한다 -/
theorem art31_3_statutory_free (s : Statute compulsoryEducationLaw) (l : EduLevel) (h : l ∈ s.value) :
    MustBeFree s l := List.mem_cons_of_mem _ h

/-!
## 제32조 [술어]

①모든 국민은 근로의 권리를 가진다. 국가는 사회적ㆍ경제적 방법으로 근로자의 고용의 증진과 적정임금의 보장에 노력하여야 하며, 법률이 정하는 바에 의하여 최저임금제를 시행하여야 한다.
②모든 국민은 근로의 의무를 진다. 국가는 근로의 의무의 내용과 조건을 민주주의원칙에 따라 법률로 정한다.
③근로조건의 기준은 인간의 존엄성을 보장하도록 법률로 정한다.
④여자의 근로는 특별한 보호를 받으며, 고용ㆍ임금 및 근로조건에 있어서 부당한 차별을 받지 아니한다.
⑤연소자의 근로는 특별한 보호를 받는다.
⑥국가유공자ㆍ상이군경 및 전몰군경의 유가족은 법률이 정하는 바에 의하여 우선적으로 근로의 기회를 부여받는다.
-/

/-- 제32조 ① 근로의 권리 -/
def work : Right :=
  { ref := art 32 1, name := "근로의 권리", holder := .allCitizens, text := "모든 국민은 근로의 권리를 가진다" }
-- REVIEW: #3
def employmentPromotion : OpenNorm :=
  { ref := art 32 1, name := "고용 증진과 적정임금 보장 노력", text := "근로자의 고용의 증진과 적정임금의 보장에 노력하여야 하며" }
/-- 제32조 ①: 최저임금제 (국가의 의무) -/
-- REVIEW: #15
def minimumWageLaw : Delegated Situation :=
  { ref := art 32 1, phrase := .asStatuteProvides, matter := "최저임금제의 시행" }
def art32_1_minimumWage : Allocation :=
  { ref := art 32 1, holder := .organ .state, modality := .duty, what := "최저임금제 시행" }
def art32_1_employment : Allocation :=
  { ref := art 32 1, holder := .organ .state, modality := .effortDuty, what := "고용 증진과 적정임금 보장" }
/-- 제32조 ② 근로의 의무, 민주주의원칙 -/
-- REVIEW: #3
def democraticPrinciple : OpenNorm :=
  { ref := art 32 2, name := "민주주의원칙", text := "민주주의원칙에 따라" }
-- REVIEW: #15
def workDutyLaw : Delegated Situation :=
  { ref := art 32 2, phrase := .byStatute, matter := "근로의 의무의 내용과 조건", constraint := fun s => democraticPrinciple.Holds s }
def art32_2_allocation : Allocation :=
  { ref := art 32 2, holder := .holder .allCitizens, modality := .duty, what := "근로의 의무" }
/-- 제32조 ③ 근로조건 기준과 인간의 존엄성 -/
-- REVIEW: #3
def laborDignity : OpenNorm :=
  { ref := art 32 3, name := "인간의 존엄성을 보장하는 근로조건", text := "근로조건의 기준은 인간의 존엄성을 보장하도록" }
-- REVIEW: #15
def laborStandardsLaw : Delegated Situation :=
  { ref := art 32 3, phrase := .byStatute, matter := "근로조건의 기준", constraint := fun s => laborDignity.Holds s }
/-- 제32조 ④·⑤ -/
-- REVIEW: #3
def womenWorkProtection : OpenNorm :=
  { ref := art 32 4, name := "여자 근로의 보호와 차별 금지", text := "여자의 근로는 특별한 보호를 받으며, 고용ㆍ임금 및 근로조건에 있어서 부당한 차별을 받지 아니한다" }
-- REVIEW: #3
def minorWorkProtection : OpenNorm :=
  { ref := art 32 5, name := "연소자 근로의 보호", text := "연소자의 근로는 특별한 보호를 받는다" }
/-- 제32조 ⑥ 국가유공자 등의 우선 근로 기회 -/
-- REVIEW: #15
def veteransPriorityLaw : Delegated Situation :=
  { ref := art 32 6, phrase := .asStatuteProvides, matter := "국가유공자·상이군경·전몰군경 유가족의 우선적 근로 기회" }
def veteransPriority : Right :=
  { ref := art 32 6, name := "우선적 근로 기회", holder := .specific "국가유공자ㆍ상이군경 및 전몰군경의 유가족",
    text := "우선적으로 근로의 기회를 부여받는다" }

/-- 제32조 ③: 근로기준 법률이 헌법 조건을 지킨다는 것은 정확히 그 내용이 인간의 존엄성을 보장한다는 것이다 -/
theorem art32_3_respects_iff (s : Statute laborStandardsLaw) : s.Respects ↔ laborDignity.Holds s.value := Iff.rfl

/-- 제32조 ①: 최저임금제는 "시행하여야 한다"(의무)이고 고용 증진은 "노력하여야"(노력 의무)다 -/
theorem art32_1_modalities_differ : art32_1_minimumWage.modality ≠ art32_1_employment.modality := by decide

/-- 제32조 ②와 ③은 서로 다른 헌법 조건을 단다 -/
theorem art32_2_3_norms_distinct : democraticPrinciple ≠ laborDignity := by decide

/-!
## 제33조 [증명]

①근로자는 근로조건의 향상을 위하여 자주적인 단결권ㆍ단체교섭권 및 단체행동권을 가진다.
②공무원인 근로자는 법률이 정하는 자에 한하여 단결권ㆍ단체교섭권 및 단체행동권을 가진다.
③법률이 정하는 주요방위산업체에 종사하는 근로자의 단체행동권은 법률이 정하는 바에 의하여 이를 제한하거나 인정하지 아니할 수 있다.
-/

/-- 제33조 ① 근로3권 -/
def laborThreeRights : Right :=
  { ref := art 33 1, name := "근로3권", holder := .specific "근로자",
    text := "근로자는 근로조건의 향상을 위하여 자주적인 단결권ㆍ단체교섭권 및 단체행동권을 가진다" }

/-- 제33조 ②: 근로3권을 가지는 공무원인 근로자 (식별자 목록). "…에 한하여"이므로 한정적이다. -/
-- REVIEW: #15
def officialLaborRightsLaw : Delegated (List Nat) :=
  { ref := art 33 2, phrase := .statuteDefined, matter := "근로3권을 가지는 공무원인 근로자의 범위" }
/-- 제33조 ③: 주요방위산업체 종사자 단체행동권의 제한 (텍스트 계층 순서상 첫째 자리) -/
-- REVIEW: #15
def defenseIndustryRestriction : Delegated Situation :=
  { ref := art 33 3, phrase := .asStatuteProvides, matter := "주요방위산업체 근로자 단체행동권의 제한 또는 불인정" }
/-- 제33조 ③: 주요방위산업체 (사업체 식별자 목록) -/
-- REVIEW: #15
def majorDefenseFirms : Delegated (List Nat) :=
  { ref := art 33 3, phrase := .statuteDefined, matter := "주요방위산업체의 범위" }

def art33_allocation : Allocation :=
  { ref := art 33 1, holder := .holder (.specific "근로자"), modality := .entitlement, what := "단결권·단체교섭권·단체행동권" }

structure Worker where
  publicOfficial : Bool
  id : Nat
  firm : Nat
  deriving DecidableEq, Repr

/-- 제33조 ①·②: 문언상 근로3권을 가지는 근로자 -/
def HasLaborRights (s : Statute officialLaborRightsLaw) (w : Worker) : Prop :=
  w.publicOfficial = false ∨ w.id ∈ s.value

/-- 제33조 ①: 공무원이 아닌 근로자는 어떤 법률이 와도 근로3권의 주체다 -/
theorem art33_1_private_worker (s : Statute officialLaborRightsLaw) (w : Worker) (h : w.publicOfficial = false) :
    HasLaborRights s w := Or.inl h

/-- 제33조 ②: 법률이 정하지 않은 공무원은 근로3권의 주체가 아니다 -/
theorem art33_2_official_not_listed (s : Statute officialLaborRightsLaw) (w : Worker)
    (h1 : w.publicOfficial = true) (h2 : w.id ∉ s.value) : ¬ HasLaborRights s w := by
  intro h; rcases h with h | h
  · rw [h1] at h; exact Bool.noConfusion h
  · exact h2 h

/-- 제33조 ③이 단체행동권 제한의 근거가 되는가 -/
def Art33_3Applies (s : Statute majorDefenseFirms) (w : Worker) : Prop := w.firm ∈ s.value

/-- 제33조 ③: 주요방위산업체 밖의 근로자에게는 제33조 ③의 제한·불인정 근거가 없다 (제37조 ②의 일반 심사만 남는다) -/
theorem art33_3_outside_defense (s : Statute majorDefenseFirms) (w : Worker) (h : w.firm ∉ s.value) :
    ¬ Art33_3Applies s w := h

/-- 제33조 + 제37조 ②: 근로3권 제한도 법률 근거가 필요하다 -/
theorem art33_restriction_needs_statute (p : Option RestrictionPurpose) (s : Situation) :
    ¬ (restrictionOf laborThreeRights false p s).Permitted := Restriction.not_permitted_without_statute _ rfl

/-!
## 제34조 [술어]

①모든 국민은 인간다운 생활을 할 권리를 가진다.
②국가는 사회보장ㆍ사회복지의 증진에 노력할 의무를 진다.
③국가는 여자의 복지와 권익의 향상을 위하여 노력하여야 한다.
④국가는 노인과 청소년의 복지향상을 위한 정책을 실시할 의무를 진다.
⑤신체장애자 및 질병ㆍ노령 기타의 사유로 생활능력이 없는 국민은 법률이 정하는 바에 의하여 국가의 보호를 받는다.
⑥국가는 재해를 예방하고 그 위험으로부터 국민을 보호하기 위하여 노력하여야 한다.
-/

/-- 제34조 ① 인간다운 생활을 할 권리 -/
def decentLiving : Right :=
  { ref := art 34 1, name := "인간다운 생활을 할 권리", holder := .allCitizens, text := "인간다운 생활을 할 권리를 가진다" }
-- REVIEW: #3
def socialSecurity : OpenNorm :=
  { ref := art 34 2, name := "사회보장·사회복지 증진", text := "사회보장ㆍ사회복지의 증진에 노력할 의무를 진다" }
-- REVIEW: #3
def womenWelfare : OpenNorm :=
  { ref := art 34 3, name := "여자의 복지와 권익 향상", text := "여자의 복지와 권익의 향상을 위하여 노력하여야 한다" }
-- REVIEW: #3
def elderlyYouthWelfare : OpenNorm :=
  { ref := art 34 4, name := "노인과 청소년의 복지향상 정책", text := "노인과 청소년의 복지향상을 위한 정책을 실시할 의무를 진다" }
-- REVIEW: #3
def disasterPrevention : OpenNorm :=
  { ref := art 34 6, name := "재해 예방", text := "재해를 예방하고 그 위험으로부터 국민을 보호하기 위하여 노력하여야 한다" }
/-- 제34조 ⑤ 생활능력 없는 국민의 보호 -/
-- REVIEW: #15
def welfareProtectionLaw : Delegated Situation :=
  { ref := art 34 5, phrase := .asStatuteProvides, matter := "생활능력이 없는 국민에 대한 국가의 보호" }
def welfareProtection : Right :=
  { ref := art 34 5, name := "생활능력이 없는 국민의 보호를 받을 권리", holder := .specific "신체장애자 및 질병ㆍ노령 기타의 사유로 생활능력이 없는 국민",
    text := "법률이 정하는 바에 의하여 국가의 보호를 받는다" }
def art34_allocations : List Allocation :=
  [{ ref := art 34 2, holder := .organ .state, modality := .duty, what := "사회보장·사회복지 증진 노력" },
   { ref := art 34 3, holder := .organ .state, modality := .effortDuty, what := "여자의 복지와 권익 향상" },
   { ref := art 34 4, holder := .organ .state, modality := .duty, what := "노인과 청소년 복지향상 정책 실시" },
   { ref := art 34 6, holder := .organ .state, modality := .effortDuty, what := "재해 예방과 국민 보호" }]

/-!
## 제35조 [술어]

①모든 국민은 건강하고 쾌적한 환경에서 생활할 권리를 가지며, 국가와 국민은 환경보전을 위하여 노력하여야 한다.
②환경권의 내용과 행사에 관하여는 법률로 정한다.
③국가는 주택개발정책등을 통하여 모든 국민이 쾌적한 주거생활을 할 수 있도록 노력하여야 한다.
-/

/-- 제35조 ① 환경권 -/
def environment : Right :=
  { ref := art 35 1, name := "환경권", holder := .allCitizens, text := "건강하고 쾌적한 환경에서 생활할 권리를 가지며" }
-- REVIEW: #3
def environmentalConservation : OpenNorm :=
  { ref := art 35 1, name := "환경보전 노력", text := "국가와 국민은 환경보전을 위하여 노력하여야 한다" }
-- REVIEW: #15
def environmentLaw : Delegated Situation :=
  { ref := art 35 2, phrase := .byStatute, matter := "환경권의 내용과 행사" }
-- REVIEW: #3
def housing : OpenNorm :=
  { ref := art 35 3, name := "쾌적한 주거생활", text := "모든 국민이 쾌적한 주거생활을 할 수 있도록 노력하여야 한다" }
/-- 제35조 ①: 환경보전 노력 의무는 국가와 국민 모두에게 있다 -/
def art35_allocations : List Allocation :=
  [{ ref := art 35 1, holder := .organ .state, modality := .effortDuty, what := "환경보전" },
   { ref := art 35 1, holder := .holder .allCitizens, modality := .effortDuty, what := "환경보전" },
   { ref := art 35 3, holder := .organ .state, modality := .effortDuty, what := "주택개발정책등을 통한 쾌적한 주거생활" }]

/-- 제35조 ①: 환경보전 노력 의무의 주체는 국가와 국민 둘이다 -/
theorem art35_1_two_bearers :
    ((art35_allocations.filter (·.ref == art 35 1)).map (·.bearer)) = [.organ .state, .holder .allCitizens] := by decide

/-!
## 제36조 [술어]

①혼인과 가족생활은 개인의 존엄과 양성의 평등을 기초로 성립되고 유지되어야 하며, 국가는 이를 보장한다.
②국가는 모성의 보호를 위하여 노력하여야 한다.
③모든 국민은 보건에 관하여 국가의 보호를 받는다.
-/

/-- 제36조 ① 혼인과 가족생활 -/
-- REVIEW: #3
def marriageFamily : OpenNorm :=
  { ref := art 36 1, name := "개인의 존엄과 양성의 평등에 기초한 혼인과 가족생활",
    text := "혼인과 가족생활은 개인의 존엄과 양성의 평등을 기초로 성립되고 유지되어야 하며" }
-- REVIEW: #3
def maternityProtection : OpenNorm :=
  { ref := art 36 2, name := "모성 보호", text := "국가는 모성의 보호를 위하여 노력하여야 한다" }
def healthProtection : Right :=
  { ref := art 36 3, name := "보건에 관한 국가의 보호", holder := .allCitizens, text := "모든 국민은 보건에 관하여 국가의 보호를 받는다" }
def art36_allocations : List Allocation :=
  [{ ref := art 36 1, holder := .organ .state, modality := .duty, what := "혼인과 가족생활 보장" },
   { ref := art 36 2, holder := .organ .state, modality := .effortDuty, what := "모성 보호" },
   { ref := art 36 3, holder := .organ .state, modality := .duty, what := "보건에 관한 보호" }]

/-!
## 제37조 [술어]

①국민의 자유와 권리는 헌법에 열거되지 아니한 이유로 경시되지 아니한다.
②국민의 모든 자유와 권리는 국가안전보장ㆍ질서유지 또는 공공복리를 위하여 필요한 경우에 한하여 법률로써 제한할 수 있으며, 제한하는 경우에도 자유와 권리의 본질적인 내용을 침해할 수 없다.
-/

/-- 제37조 ① 열거되지 아니한 자유와 권리 -/
def unenumeratedRights : Right :=
  { ref := art 37 1, name := "열거되지 아니한 자유와 권리", holder := .allCitizens,
    text := "국민의 자유와 권리는 헌법에 열거되지 아니한 이유로 경시되지 아니한다" }
/-- 제37조 ②: 제한은 법률로써 -/
-- REVIEW: #15
def restrictionByStatute : Delegated Situation :=
  { ref := art 37 2, phrase := .byStatuteMeans, matter := "기본권 제한의 근거 법률",
    constraint := fun s => OpenNorm.necessity.Holds s ∧ OpenNorm.essenceIntact.Holds s }

/-- 제37조 ②의 목적은 셋뿐이다 -/
def allPurposes : List RestrictionPurpose := [.nationalSecurity, .publicOrder, .publicWelfare]
theorem art37_2_three_purposes (p : RestrictionPurpose) : p ∈ allPurposes := by cases p <;> decide

/-- 제37조 ②: 허용 요건을 풀어 쓴 것 -/
theorem art37_2_permitted_iff (r : Restriction) :
    r.Permitted ↔ r.byStatute = true ∧ r.purpose.isSome = true ∧
      OpenNorm.necessity.Holds r.situation ∧ OpenNorm.essenceIntact.Holds r.situation := Iff.rfl

/-- 제37조 ②: 해석(판례·학설)이 주는 충분조건이 성립하면, 법률 근거와 목적이 있는 제한은 허용된다.
    결론은 두 해석 값에 기댄다는 것이 타입에 드러난다. -/
theorem art37_2_permitted_of_interpretations (r : Restriction)
    (iN : Interpretation OpenNorm.necessity) (iE : Interpretation OpenNorm.essenceIntact)
    (p q : Situation → Prop) (hp : iN.sufficient p) (hq : iE.sufficient q)
    (hs : r.byStatute = true) (hpur : r.purpose.isSome = true) (h1 : p r.situation) (h2 : q r.situation) :
    r.Permitted :=
  ⟨hs, hpur, iN.sound p hp _ h1, iE.sound q hq _ h2⟩

/-- 제37조 ②: 허용된 제한에서는 본질적 내용이 침해되지 않는다 (필요조건) -/
theorem art37_2_permitted_essence (r : Restriction) (h : r.Permitted) : OpenNorm.essenceIntact.Holds r.situation :=
  h.2.2.2

/-- 제37조 ②의 위임은 "법률로써"만 요구하는 게 아니라 필요성과 본질 보장이라는 헌법 조건을 단다 -/
theorem art37_2_statute_respects_iff (s : Statute restrictionByStatute) :
    s.Respects ↔ OpenNorm.necessity.Holds s.value ∧ OpenNorm.essenceIntact.Holds s.value := Iff.rfl

/-- 제37조 ①·②: 열거되지 않은 권리도 같은 제한 도식을 따른다 (법률 근거 없이는 제한 불가) -/
theorem art37_1_unenumerated_same_test (p : Option RestrictionPurpose) (s : Situation) :
    ¬ (restrictionOf unenumeratedRights false p s).Permitted := Restriction.not_permitted_without_statute _ rfl

/-!
## 제38조 [구조]

모든 국민은 법률이 정하는 바에 의하여 납세의 의무를 진다.
-/

/-- 제38조 납세의 의무 -/
-- REVIEW: #15
def taxDutyLaw : Delegated Situation :=
  { ref := art 38, phrase := .asStatuteProvides, matter := "납세의 의무의 내용" }
def art38_allocation : Allocation :=
  { ref := art 38, holder := .holder .allCitizens, modality := .duty, what := "납세의 의무" }
/-- 제38조 교차 참조: 조세의 종목과 세율은 법률로 정한다 (제59조) -/
def art38_crossRefs : List Ref := [art 59]

/-!
## 제39조 [증명]

①모든 국민은 법률이 정하는 바에 의하여 국방의 의무를 진다.
②누구든지 병역의무의 이행으로 인하여 불이익한 처우를 받지 아니한다.
-/

/-- 제39조 ① 국방의 의무 -/
-- REVIEW: #15
def defenseDutyLaw : Delegated Situation :=
  { ref := art 39 1, phrase := .asStatuteProvides, matter := "국방의 의무의 내용" }
def art39_1_allocation : Allocation :=
  { ref := art 39 1, holder := .holder .allCitizens, modality := .duty, what := "국방의 의무" }
/-- 제39조 ② 병역의무 이행으로 인한 불이익 금지 -/
def noDisadvantageForService : Right :=
  { ref := art 39 2, name := "병역의무 이행으로 인한 불이익 금지", holder := .anyone,
    text := "누구든지 병역의무의 이행으로 인하여 불이익한 처우를 받지 아니한다" }

inductive ServiceBasis | militaryService | other
  deriving DecidableEq, Repr

/-- 제39조 ②: 병역의무 이행을 이유로 한 불이익 처우 금지 -/
def Art39_2Prohibited (b : ServiceBasis) (disadvantageous : Bool) : Prop :=
  b = .militaryService ∧ disadvantageous = true

instance (b : ServiceBasis) (d : Bool) : Decidable (Art39_2Prohibited b d) := inferInstanceAs (Decidable (_ ∧ _))

example : Art39_2Prohibited .militaryService true := by decide
example : ¬ Art39_2Prohibited .militaryService false := by decide

/-- 제13조 ③과 제39조 ②는 같은 모양의 금지다: 근거가 금지 사유이고 처우가 불이익이면 금지 -/
theorem art13_3_art39_2_parallel (d : Bool) :
    Art13_3Prohibited .relativesAct d ↔ Art39_2Prohibited .militaryService d := by
  constructor
  · intro ⟨_, h⟩; exact ⟨rfl, h⟩
  · intro ⟨_, h⟩; exact ⟨rfl, h⟩


/-! ## 단위 점검 -/

/-- 이 단위의 기본권 값 -/
def rights : List Right :=
  [dignityRight, pursuitOfHappiness, equality, nonDiscrimination, personalLiberty, noTorture, noSelfIncrimination,
   counselRight, habeasReview, noRetroactivePunishment, doubleJeopardy, noRetroactiveDeprivation, noGuiltByAssociation,
   residenceMovement, occupationChoice, residenceInviolability, privacy, communicationSecrecy, conscience, religion,
   speechPress, assemblyAssociation, scholarshipArts, intellectualProperty, property, suffrage, publicOffice, petition,
   fairTrial, speedyTrial, publicTrial, presumptionOfInnocence, victimStatementRight, criminalCompensation,
   stateLiability, crimeVictimAid, education, work, veteransPriority, laborThreeRights, decentLiving,
   welfareProtection, environment, healthProtection, unenumeratedRights, noDisadvantageForService]

/-- 이 단위의 개방적 규범 -/
def openNorms : List OpenNorm :=
  [OpenNorm.dignity, inviolableHumanRights, discrimination, specialSocialClass, dueProcess, fleeOrDestroyRisk,
   involuntaryConfession, churchStateSeparation, speechLimits, propertySocialBond, publicNecessity, justCompensation,
   publicTrialException, criminalJustCompensation, equalEducation, educationAutonomy, lifelongEducation,
   employmentPromotion, democraticPrinciple, laborDignity, womenWorkProtection, minorWorkProtection, socialSecurity,
   womenWelfare, elderlyYouthWelfare, disasterPrevention, environmentalConservation, housing, marriageFamily,
   maternityProtection, OpenNorm.necessity, OpenNorm.essenceIntact]

/-- 권한·의무 배분 -/
def allocations : List Allocation :=
  [art10_duty, art12_3_allocation, art12_4_allocation, art12_6_allocation, art21_4_allocation, art24_allocation,
   art25_allocation, art26_1_allocation, art26_2_allocation, art29_1_allocation, art29_1_allocationPublic,
   officialPersonalLiability, art30_allocation, art31_2_allocation, art31_5_allocation, art32_1_minimumWage,
   art32_1_employment, art32_2_allocation, art38_allocation, art39_1_allocation] ++
  art13_allocations ++ [art27_2_allocation, art28_allocation, art33_allocation] ++
  art34_allocations ++ art35_allocations ++ art36_allocations

/-- 위임 값 36개 (텍스트 계층 순서대로) -/
def delegationKeys : List SiteKey :=
  [siteKey arrestByStatute, siteKey sanctionByStatuteAndDueProcess, siteKey publicDefender, siteKey notifiedPersons, siteKey mediaStandards,
   siteKey ipProtection, siteKey propertyContent, siteKey expropriationLaw, siteKey suffrageLaw,
   siteKey publicOfficeLaw, siteKey petitionLaw, siteKey judgeQualification, siteKey trialByLaw,
   siteKey militaryCourtCases, siteKey victimStatement, siteKey compensableNonProsecution,
   siteKey criminalCompensationProcedure, siteKey stateLiabilityLaw, siteKey otherExcludedClaimants,
   siteKey statutoryMilitaryCompensation, siteKey crimeVictimAidLaw, siteKey compulsoryEducationLaw,
   siteKey educationAutonomyLaw, siteKey educationSystemLaw, siteKey minimumWageLaw, siteKey workDutyLaw,
   siteKey laborStandardsLaw, siteKey veteransPriorityLaw, siteKey officialLaborRightsLaw,
   siteKey majorDefenseFirms, siteKey defenseIndustryRestriction, siteKey welfareProtectionLaw,
   siteKey environmentLaw, siteKey restrictionByStatute, siteKey taxDutyLaw, siteKey defenseDutyLaw]

-- 인용문은 원문 그대로다
#guard openNorms.all (fun n => Text.quotes n.ref n.text)
#guard rights.all (fun r => Text.quotes r.ref r.text)

/-- 위임 자리 36곳(제12조 ① 2곳 포함, 제13조 ①은 위임이 아님)이 (조·항·호·종류까지) 대응하는 `Delegated` 값을 가진다 -/
theorem delegations_match_sites : delegationKeys = unitSites := by decide +kernel

/-- 조별 위임 자리 수가 맞는다 -/
theorem delegation_counts :
    (List.range' 10 30).all (fun n => (delegationKeys.filter (·.art == n)).length ==
      (Text.delegationSites.filter (fun s => s.part == .main && s.article == n)).length) = true := by
  decide +kernel

/-- 교차 참조 -/
def crossRefs : List Ref :=
  politicalRightsRefs ++ art24_crossRefs ++ art25_crossRefs ++ art26_crossRefs ++ art27_crossRefs ++ art38_crossRefs ++
  [art12_3_warrant.ref, art16_warrant.ref]

/-- 참조가 모두 실제 조·항·호를 가리킨다 -/
def allRefs : List Ref := rights.map (·.ref) ++ openNorms.map (·.ref) ++ allocations.map (·.ref) ++ crossRefs

theorem refs_exist : allRefs.all Text.refExists = true := by decide +kernel

/-- 권리·배분은 모두 이 단위의 조문(제10~39조)을 가리킨다 -/
theorem refs_in_unit :
    (rights.map (·.ref) ++ allocations.map (·.ref)).all (fun r => decide (10 ≤ r.art) && decide (r.art ≤ 39)) = true := by
  decide

/-- 제37조 ②: 이 단위의 모든 기본권은 법률 근거 없이 제한할 수 없다 -/
theorem art37_2_every_right_needs_statute :
    ∀ r ∈ rights, ∀ (p : Option RestrictionPurpose) (s : Situation), ¬ (restrictionOf r false p s).Permitted :=
  fun _ _ _ _ => Restriction.not_permitted_without_statute _ rfl

/-- 제37조 ②: 이 단위의 모든 기본권은 세 목적 중 하나 없이 제한할 수 없다 -/
theorem art37_2_every_right_needs_purpose :
    ∀ r ∈ rights, ∀ (b : Bool) (s : Situation), ¬ (restrictionOf r b none s).Permitted :=
  fun _ _ _ _ => Restriction.not_permitted_without_purpose _ rfl

end KoreaConstitution.Ch02Rights
