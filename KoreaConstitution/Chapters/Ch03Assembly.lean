import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제3장 국회

작업 단위: 26개조 (증명 20, 구조 5, 술어 1).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch03Assembly

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
-- REVIEW: #104
def workList : List (Nat × Text.ArticleClass) := [
  (40, .structureOnly),
  (41, .provable),
  (42, .provable),
  (43, .structureOnly),
  (44, .provable),
  (45, .provable),
  (46, .predicateOnly),
  (47, .provable),
  (48, .structureOnly),  -- REVIEW: #30
  (49, .provable),
  (50, .provable),
  (51, .provable),
  (52, .structureOnly),
  (53, .provable),
  (54, .provable),
  (55, .provable),
  (56, .provable),
  (57, .provable),
  (58, .provable),
  (59, .provable),
  (60, .provable),
  (61, .structureOnly),
  (62, .provable),
  (63, .provable),
  (64, .provable),
  (65, .provable)]

theorem workList_matches : workList = Text.classesOfChapter 3 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65]

/-!
## 제40조 [구조]

입법권은 국회에 속한다.
-/

/-!
## 제41조 [증명]

①국회는 국민의 보통ㆍ평등ㆍ직접ㆍ비밀선거에 의하여 선출된 국회의원으로 구성한다.
②국회의원의 수는 법률로 정하되, 200인 이상으로 한다.
③국회의원의 선거구와 비례대표제 기타 선거에 관한 사항은 법률로 정한다.
-/

/-!
## 제42조 [증명]

국회의원의 임기는 4년으로 한다.
-/

/-!
## 제43조 [구조]

국회의원은 법률이 정하는 직을 겸할 수 없다.
-/

/-!
## 제44조 [증명]

①국회의원은 현행범인인 경우를 제외하고는 회기 중 국회의 동의없이 체포 또는 구금되지 아니한다.
②국회의원이 회기 전에 체포 또는 구금된 때에는 현행범인이 아닌 한 국회의 요구가 있으면 회기 중 석방된다.
-/

/-!
## 제45조 [증명]

국회의원은 국회에서 직무상 행한 발언과 표결에 관하여 국회 외에서 책임을 지지 아니한다.
-/

/-!
## 제46조 [술어]

①국회의원은 청렴의 의무가 있다.
②국회의원은 국가이익을 우선하여 양심에 따라 직무를 행한다.
③국회의원은 그 지위를 남용하여 국가ㆍ공공단체 또는 기업체와의 계약이나 그 처분에 의하여 재산상의 권리ㆍ이익 또는 직위를 취득하거나 타인을 위하여 그 취득을 알선할 수 없다.
-/

/-!
## 제47조 [증명]

①국회의 정기회는 법률이 정하는 바에 의하여 매년 1회 집회되며, 국회의 임시회는 대통령 또는 국회재적의원 4분의 1 이상의 요구에 의하여 집회된다.
②정기회의 회기는 100일을, 임시회의 회기는 30일을 초과할 수 없다.
③대통령이 임시회의 집회를 요구할 때에는 기간과 집회요구의 이유를 명시하여야 한다.
-/

/-!
## 제48조 [구조]

국회는 의장 1인과 부의장 2인을 선출한다.
-/

/-!
## 제49조 [증명]

국회는 헌법 또는 법률에 특별한 규정이 없는 한 재적의원 과반수의 출석과 출석의원 과반수의 찬성으로 의결한다. 가부동수인 때에는 부결된 것으로 본다.
-/

/-!
## 제50조 [증명]

①국회의 회의는 공개한다. 다만, 출석의원 과반수의 찬성이 있거나 의장이 국가의 안전보장을 위하여 필요하다고 인정할 때에는 공개하지 아니할 수 있다.
②공개하지 아니한 회의내용의 공표에 관하여는 법률이 정하는 바에 의한다.
-/

/-!
## 제51조 [증명]

국회에 제출된 법률안 기타의 의안은 회기 중에 의결되지 못한 이유로 폐기되지 아니한다. 다만, 국회의원의 임기가 만료된 때에는 그러하지 아니하다.
-/

/-!
## 제52조 [구조]

국회의원과 정부는 법률안을 제출할 수 있다.
-/

/-!
## 제53조 [증명]

①국회에서 의결된 법률안은 정부에 이송되어 15일 이내에 대통령이 공포한다.
②법률안에 이의가 있을 때에는 대통령은 제1항의 기간내에 이의서를 붙여 국회로 환부하고, 그 재의를 요구할 수 있다. 국회의 폐회 중에도 또한 같다.
③대통령은 법률안의 일부에 대하여 또는 법률안을 수정하여 재의를 요구할 수 없다.
④재의의 요구가 있을 때에는 국회는 재의에 붙이고, 재적의원 과반수의 출석과 출석의원 3분의 2 이상의 찬성으로 전과 같은 의결을 하면 그 법률안은 법률로서 확정된다.
⑤대통령이 제1항의 기간 내에 공포나 재의의 요구를 하지 아니한 때에도 그 법률안은 법률로서 확정된다.
⑥대통령은 제4항과 제5항의 규정에 의하여 확정된 법률을 지체없이 공포하여야 한다. 제5항에 의하여 법률이 확정된 후 또는 제4항에 의한 확정법률이 정부에 이송된 후 5일 이내에 대통령이 공포하지 아니할 때에는 국회의장이 이를 공포한다.
⑦법률은 특별한 규정이 없는 한 공포한 날로부터 20일을 경과함으로써 효력을 발생한다.
-/

/-!
## 제54조 [증명]

①국회는 국가의 예산안을 심의ㆍ확정한다.
②정부는 회계연도마다 예산안을 편성하여 회계연도 개시 90일 전까지 국회에 제출하고, 국회는 회계연도 개시 30일 전까지 이를 의결하여야 한다.
③새로운 회계연도가 개시될 때까지 예산안이 의결되지 못한 때에는 정부는 국회에서 예산안이 의결될 때까지 다음의 목적을 위한 경비는 전년도 예산에 준하여 집행할 수 있다.
  1. 헌법이나 법률에 의하여 설치된 기관 또는 시설의 유지ㆍ운영
  2. 법률상 지출의무의 이행
  3. 이미 예산으로 승인된 사업의 계속
-/

/-!
## 제55조 [증명]

①한 회계연도를 넘어 계속하여 지출할 필요가 있을 때에는 정부는 연한을 정하여 계속비로서 국회의 의결을 얻어야 한다.
②예비비는 총액으로 국회의 의결을 얻어야 한다. 예비비의 지출은 차기국회의 승인을 얻어야 한다.
-/

/-!
## 제56조 [증명]

정부는 예산에 변경을 가할 필요가 있을 때에는 추가경정예산안을 편성하여 국회에 제출할 수 있다.
-/

/-!
## 제57조 [증명]

국회는 정부의 동의 없이 정부가 제출한 지출예산 각항의 금액을 증가하거나 새 비목을 설치할 수 없다.
-/

/-!
## 제58조 [증명]

국채를 모집하거나 예산 외에 국가의 부담이 될 계약을 체결하려 할 때에는 정부는 미리 국회의 의결을 얻어야 한다.
-/

/-!
## 제59조 [증명]

조세의 종목과 세율은 법률로 정한다.
-/

/-!
## 제60조 [증명]

①국회는 상호원조 또는 안전보장에 관한 조약, 중요한 국제조직에 관한 조약, 우호통상항해조약, 주권의 제약에 관한 조약, 강화조약, 국가나 국민에게 중대한 재정적 부담을 지우는 조약 또는 입법사항에 관한 조약의 체결ㆍ비준에 대한 동의권을 가진다.
②국회는 선전포고, 국군의 외국에의 파견 또는 외국군대의 대한민국 영역 안에서의 주류에 대한 동의권을 가진다.
-/

/-!
## 제61조 [구조]

①국회는 국정을 감사하거나 특정한 국정사안에 대하여 조사할 수 있으며, 이에 필요한 서류의 제출 또는 증인의 출석과 증언이나 의견의 진술을 요구할 수 있다.
②국정감사 및 조사에 관한 절차 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제62조 [증명]

①국무총리ㆍ국무위원 또는 정부위원은 국회나 그 위원회에 출석하여 국정처리상황을 보고하거나 의견을 진술하고 질문에 응답할 수 있다.
②국회나 그 위원회의 요구가 있을 때에는 국무총리ㆍ국무위원 또는 정부위원은 출석ㆍ답변하여야 하며, 국무총리 또는 국무위원이 출석요구를 받은 때에는 국무위원 또는 정부위원으로 하여금 출석ㆍ답변하게 할 수 있다.
-/

/-!
## 제63조 [증명]

①국회는 국무총리 또는 국무위원의 해임을 대통령에게 건의할 수 있다.
②제1항의 해임건의는 국회재적의원 3분의 1 이상의 발의에 의하여 국회재적의원 과반수의 찬성이 있어야 한다.
-/

/-!
## 제64조 [증명]

①국회는 법률에 저촉되지 아니하는 범위 안에서 의사와 내부규율에 관한 규칙을 제정할 수 있다.
②국회는 의원의 자격을 심사하며, 의원을 징계할 수 있다.
③의원을 제명하려면 국회재적의원 3분의 2 이상의 찬성이 있어야 한다.
④제2항과 제3항의 처분에 대하여는 법원에 제소할 수 없다.
-/

/-!
## 제65조 [증명]

①대통령ㆍ국무총리ㆍ국무위원ㆍ행정각부의 장ㆍ헌법재판소 재판관ㆍ법관ㆍ중앙선거관리위원회 위원ㆍ감사원장ㆍ감사위원 기타 법률이 정한 공무원이 그 직무집행에 있어서 헌법이나 법률을 위배한 때에는 국회는 탄핵의 소추를 의결할 수 있다.
②제1항의 탄핵소추는 국회재적의원 3분의 1 이상의 발의가 있어야 하며, 그 의결은 국회재적의원 과반수의 찬성이 있어야 한다. 다만, 대통령에 대한 탄핵소추는 국회재적의원 과반수의 발의와 국회재적의원 3분의 2 이상의 찬성이 있어야 한다.
③탄핵소추의 의결을 받은 자는 탄핵심판이 있을 때까지 그 권한행사가 정지된다.
④탄핵결정은 공직으로부터 파면함에 그친다. 그러나, 이에 의하여 민사상이나 형사상의 책임이 면제되지는 아니한다.
-/

/-! ## 형식화: 제49조, 제53조, 제63조, 제64조 ③, 제65조 ② (이전 시제품에서 옮김) -/

/-- 제49조 일반 의결 정족수: 재적 과반수 출석, 출석 과반수 찬성 -/
-- REVIEW: #42
-- REVIEW: #45
def generalQuorum : Quorum :=
  { attendance := some .majority, approval := .majority, base := .present, ref := art 49 }

theorem generalQuorum_passes (v : Vote) :
    generalQuorum.Passes v ↔ Majority v.present v.seated ∧ Majority v.yes v.present := by
  simp [generalQuorum, Quorum.Passes, Base.of]

/-- 제49조 후단: 가부동수면 부결 -/
theorem art49_tie_fails (v : Vote) (h : 2 * v.yes = v.present) : ¬ generalQuorum.Passes v := by
  rw [generalQuorum_passes]; simp only [Majority]; omega

/-- 제53조 ④ 재의결 정족수: 재적 과반수 출석, 출석 3분의 2 이상 찬성 -/
def overrideQuorum : Quorum :=
  { attendance := some .majority, approval := .twoThirds, base := .present, ref := art 53 4 }

theorem overrideQuorum_passes (v : Vote) :
    overrideQuorum.Passes v ↔ Majority v.present v.seated ∧ TwoThirds v.yes v.present := by
  simp [overrideQuorum, Quorum.Passes, Base.of]

/-- 재의결 요건은 일반 의결 요건보다 엄격하다 -/
theorem override_implies_general (v : Vote) (h : overrideQuorum.Passes v) : generalQuorum.Passes v := by
  rw [overrideQuorum_passes] at h; rw [generalQuorum_passes]
  simp only [Majority, TwoThirds] at *; omega

example : generalQuorum.Passes ⟨300, 200, 101⟩ ∧ ¬ overrideQuorum.Passes ⟨300, 200, 101⟩ := by decide

/-- 법률안 이송일부터 센 일수로 적은 대통령의 행위. 제53조 ③ 일부·수정 거부는 생성자가 없어 표현할 수 없다. -/
inductive PresAction where
  | promulgate (d : Nat)
  | returnBill (d : Nat)
  | noAction
  deriving Repr

/-- 법률안이 법률이 되는가 (revote: 재의 결과) -/
def BecomesLaw : PresAction → Option Vote → Prop
  | .promulgate _, _ => True
  | .returnBill d, some v => if d ≤ 15 then overrideQuorum.Passes v else True
  | .returnBill d, none => 15 < d
  | .noAction, _ => True

/-- 제53조 ⑤: 15일 안에 공포도 재의 요구도 없으면 확정 -/
theorem silence_makes_law (r : Option Vote) : BecomesLaw .noAction r := trivial

/-- 15일이 지난 환부는 확정을 막지 못한다 -/
theorem late_return_void (d : Nat) (r : Option Vote) (h : 15 < d) : BecomesLaw (.returnBill d) r := by
  cases r with
  | none => exact h
  | some v => simp [BecomesLaw, Nat.not_le.mpr h]

/-- 기간 안에 재의를 요구했다면 재의결 정족수를 넘겨야만 법률이 된다 -/
theorem timely_return_needs_override (d : Nat) (v : Vote) (hd : d ≤ 15)
    (h : BecomesLaw (.returnBill d) (some v)) : overrideQuorum.Passes v := by
  simpa [BecomesLaw, hd] using h

/-- 제53조 ⑥: 확정 후(또는 이송 후) 5일 안에 대통령이 공포하지 않으면 국회의장이 공포 -/
def promulgator (presidentPromulgatedOnDay : Option Nat) : Office :=
  match presidentPromulgatedOnDay with
  | some d => if d ≤ 5 then .president else .speaker
  | none => .speaker

/-- 제63조 ② 해임건의: 재적 3분의 1 이상 발의, 재적 과반수 찬성 -/
def dismissalRule : MotionRule :=
  { motion := .oneThird,
    resolution := { attendance := none, approval := .majority, base := .seated, ref := art 63 2 } }

/-- 제64조 ③ 의원 제명: 재적 3분의 2 이상 찬성 -/
def expulsionQuorum : Quorum :=
  { attendance := none, approval := .twoThirds, base := .seated, ref := art 64 3 }

/-- 탄핵소추 대상의 구분 (제65조 ② 단서) -/
inductive ImpeachTarget | president | other
  deriving DecidableEq, Repr

/-- 제65조 ② 단서: 대통령 탄핵소추는 재적 과반수 발의, 재적 3분의 2 이상 찬성 -/
def impeachPresidentRule : MotionRule :=
  { motion := Threshold.majority,
    resolution := { attendance := none, approval := Threshold.twoThirds, base := Base.seated, ref := art 65 2 } }

/-- 제65조 ② 본문: 그 밖의 탄핵소추는 재적 3분의 1 이상 발의, 재적 과반수 찬성 -/
def impeachOtherRule : MotionRule :=
  { motion := Threshold.oneThird,
    resolution := { attendance := none, approval := Threshold.majority, base := Base.seated, ref := art 65 2 } }

/-- 제65조 ② 탄핵소추 발의·의결 -/
def impeachRule : ImpeachTarget → MotionRule
  | .president => impeachPresidentRule
  | .other => impeachOtherRule

theorem impeach_president_passes (s : Nat) (v : Vote) :
    (impeachRule .president).Passes s v ↔ Majority s v.seated ∧ TwoThirds v.yes v.seated := by
  simp [impeachRule, impeachPresidentRule, MotionRule.Passes, Quorum.Passes, Base.of]

theorem impeach_other_passes (s : Nat) (v : Vote) :
    (impeachRule .other).Passes s v ↔ OneThird s v.seated ∧ Majority v.yes v.seated := by
  simp [impeachRule, impeachOtherRule, MotionRule.Passes, Quorum.Passes, Base.of]

/-- 대통령 탄핵소추 요건을 채우면 일반 공무원 탄핵소추 요건도 채운다 -/
theorem president_impeach_stricter (s : Nat) (v : Vote) (hn : 0 < v.seated)
    (h : (impeachRule .president).Passes s v) : (impeachRule .other).Passes s v := by
  rw [impeach_president_passes] at h; rw [impeach_other_passes]
  simp only [Majority, TwoThirds, OneThird] at *; omega

example : (impeachRule .president).Passes 151 ⟨300, 300, 200⟩ ∧ ¬ (impeachRule .president).Passes 151 ⟨300, 300, 199⟩ := by decide
example : (impeachRule .other).Passes 100 ⟨300, 300, 151⟩ ∧ ¬ (impeachRule .other).Passes 99 ⟨300, 300, 151⟩ := by decide

/-- 일반 공무원 탄핵소추와 해임건의는 정족수가 같다 -/
theorem dismissal_eq_impeach_other (s : Nat) (v : Vote) :
    dismissalRule.Passes s v ↔ (impeachRule .other).Passes s v := by
  simp [dismissalRule, impeachRule, impeachOtherRule, MotionRule.Passes, Quorum.Passes, Base.of]

/-! # 단위 공통: 권한 데이터, 위임, 상호 참조 (core 요청의 지역 대체) -/

-- 권한·의무 데이터는 core 의 공통 타입 Actor, Modality, Competence (Core/Allocation.lean)를 쓴다.

/-- 국회 -/
abbrev assembly : Actor := .organ .nationalAssembly
/-- 정부 -/
abbrev govt : Actor := .organ .government

/-! ## 제40조 [구조] -/

/-- 제40조: 입법권은 국회에 속한다 -/
def art40Legislative : Competence :=
  { holder := assembly, modality := .power, what := "입법권", ref := art 40 }

theorem art40_legislative_power_in_assembly : art40Legislative.holder = .organ .nationalAssembly := rfl

/-! ## 제41조 [증명] -/

/-- 제41조 ① 선거 원칙 -/
inductive ElectionPrinciple | universal | equal | direct | secret
  deriving DecidableEq, Repr

/-- 제41조 ①: 국회의원 선거가 따라야 하는 네 원칙 -/
def art41Principles : List ElectionPrinciple := [.universal, .equal, .direct, .secret]

/-- 선거 방식이 각 원칙을 지키는지 (사실 판단은 입력이다) -/
structure ElectionMethod where
  universal : Bool
  equal : Bool
  direct : Bool
  secret : Bool
  deriving DecidableEq, Repr

def ElectionMethod.satisfies (m : ElectionMethod) : ElectionPrinciple → Bool
  | .universal => m.universal | .equal => m.equal | .direct => m.direct | .secret => m.secret

/-- 제41조 ①: 국회의원을 선출하는 선거로 쓸 수 있는가 -/
def ElectionMethod.Compliant (m : ElectionMethod) : Prop := art41Principles.all m.satisfies = true

instance (m : ElectionMethod) : Decidable m.Compliant := inferInstanceAs (Decidable (_ = true))

theorem art41_compliant_iff (m : ElectionMethod) :
    m.Compliant ↔ m.universal = true ∧ m.equal = true ∧ m.direct = true ∧ m.secret = true := by
  cases m with
  | mk u e d s => cases u <;> cases e <;> cases d <;> cases s <;> decide

/-- 원칙 하나라도 어기면 제41조 ①의 선거가 아니다 -/
theorem art41_any_violation_fails (m : ElectionMethod) (p : ElectionPrinciple) (h : m.satisfies p = false) :
    ¬ m.Compliant := by
  rw [art41_compliant_iff]; intro hc; cases p <;> simp_all [ElectionMethod.satisfies]

example : (ElectionMethod.mk true true true true).Compliant ∧ ¬ (ElectionMethod.mk true true false true).Compliant := by
  decide

/-- 제41조 ②: 국회의원의 수는 법률로 정하되 200인 이상 -/
-- REVIEW: #16
def seatCount : Delegated Nat :=
  { ref := art 41 2, phrase := .byStatute, matter := "국회의원의 수", constraint := fun n => 200 ≤ n }

theorem seatCount_respects_iff (s : Statute seatCount) : s.Respects ↔ 200 ≤ s.value := Iff.rfl

instance (s : Statute seatCount) : Decidable s.Respects := inferInstanceAs (Decidable (200 ≤ s.value))

-- 하한을 딱 채우는 법률과 못 채우는 법률 (가상의 값)
example : (⟨200, "예시"⟩ : Statute seatCount).Respects ∧ ¬ (⟨199, "예시"⟩ : Statute seatCount).Respects := by decide

/-- 제41조 ③: 선거구·비례대표제 기타 선거에 관한 사항 -/
-- REVIEW: #16
def electoralMatters : Delegated Unit :=
  { ref := art 41 3, phrase := .byStatute, matter := "국회의원의 선거구와 비례대표제 기타 선거에 관한 사항" }

/-- 제41조 ② + 제49조: 궐원이 없어 재적이 법률상 정수와 같으면, 일반 의결에는 출석 101인 이상, 찬성 51인 이상이 필요하다 -/
theorem art41_49_general_floor (s : Statute seatCount) (hs : s.Respects) (v : Vote) (hv : v.seated = s.value)
    (h : generalQuorum.Passes v) : 101 ≤ v.present ∧ 51 ≤ v.yes := by
  rw [generalQuorum_passes] at h; rw [seatCount_respects_iff] at hs; simp only [Majority] at h; omega

/-! ## 제42조 [증명] -/

/-- 제42조: 국회의원 임기 4년. Reading: 연임 제한은 헌법에 없다(`unspecified`). -/
-- REVIEW: #56
def memberTerm : Term := { length := .years 4, renewal := .unspecified, ref := art 42 }

/-- 임기 시작일 start 의 임기 만료일 (기간 계산은 달력 몫) -/
def memberTermEnd (cal : Calendar) (start : Date) : Date := cal.add start memberTerm.length

/-- 제42조. Reading: 임기는 시작일을 포함하고 만료일을 포함하지 않는다 (start ≤ t < 만료일). -/
-- REVIEW: #56
def InTerm (cal : Calendar) (start t : Date) : Prop := start ≤ t ∧ t < memberTermEnd cal start

instance (cal : Calendar) (start t : Date) : Decidable (InTerm cal start t) := inferInstanceAs (Decidable (_ ∧ _))

theorem art42_end_not_before_start (cal : Calendar) (start : Date) : start ≤ memberTermEnd cal start :=
  cal.mono _ _

/-- 헌법은 국회의원 연임 횟수를 제한하지 않는다 -/
theorem art42_no_term_limit : memberTerm.renewal.maxTerms = none := rfl

-- 단순 달력(예시용)에서 임기 마지막 날과 만료일
example : InTerm Calendar.naive ⟨0⟩ ⟨1459⟩ ∧ ¬ InTerm Calendar.naive ⟨0⟩ ⟨1460⟩ := by decide

/-! ## 제43조 [구조] -/

/-- 제43조: 국회의원이 겸할 수 없는 직은 법률이 정한다 -/
-- REVIEW: #16
def incompatibleOffices : Delegated (List String) :=
  { ref := art 43, phrase := .statuteDefined, matter := "국회의원이 겸할 수 없는 직" }

/-- 제43조: 법률이 정한 직이면 겸직 금지 -/
def MayHoldConcurrently (s : Statute incompatibleOffices) (post : String) : Prop := post ∉ s.value

instance (s : Statute incompatibleOffices) (p : String) : Decidable (MayHoldConcurrently s p) :=
  inferInstanceAs (Decidable (p ∉ s.value))

theorem art43_listed_barred (s : Statute incompatibleOffices) (p : String) (h : p ∈ s.value) :
    ¬ MayHoldConcurrently s p := fun h' => h' h

def art43Ban : Competence :=
  { holder := .office .assemblyMember, modality := .prohibition, what := "법률이 정하는 직의 겸직", ref := art 43 }

/-! ## 제44조 [증명] -/

/-- 제44조 ①의 사안. 동의는 국회의 의결이므로 표결로 적는다.
    Reading: 국회의 동의에는 특별 규정이 없으니 제49조 일반 정족수를 쓴다. -/
-- REVIEW: #57
structure ArrestCase where
  /-- 회기 중인가 -/
  duringSession : Bool
  /-- 현행범인인가 -/
  flagrante : Bool
  /-- 체포동의안 표결 (없으면 none) -/
  consentVote : Option Vote
  deriving DecidableEq, Repr

/-- 표결이 있었고 일반 정족수를 채웠는가 -/
def generalPasses : Option Vote → Prop
  | some v => generalQuorum.Passes v
  | none => False

instance : (o : Option Vote) → Decidable (generalPasses o)
  | some v => inferInstanceAs (Decidable (generalQuorum.Passes v))
  | none => instDecidableFalse

/-- 제44조 ①: 이 조항이 체포·구금을 막는가 -/
def ArrestCase.Barred (c : ArrestCase) : Prop :=
  c.duringSession = true ∧ c.flagrante = false ∧ ¬ generalPasses c.consentVote

instance (c : ArrestCase) : Decidable c.Barred := inferInstanceAs (Decidable (_ ∧ _))

/-- 제44조 ①: 회기 밖이거나 현행범이면 이 조항은 막지 않는다 -/
theorem art44_bar_needs_session_and_not_flagrante (c : ArrestCase) (h : c.Barred) :
    c.duringSession = true ∧ c.flagrante = false := ⟨h.1, h.2.1⟩

/-- 제44조 ① + 제49조 후단: 체포동의안이 가부동수면 동의가 없는 것이고, 회기 중 비현행범 체포는 막힌다 -/
theorem art44_49_tie_keeps_bar (v : Vote) (h : 2 * v.yes = v.present) :
    ArrestCase.Barred ⟨true, false, some v⟩ := ⟨rfl, rfl, art49_tie_fails v h⟩

example : ArrestCase.Barred ⟨true, false, some ⟨300, 200, 100⟩⟩ ∧ ¬ ArrestCase.Barred ⟨true, false, some ⟨300, 200, 101⟩⟩ := by
  decide
example : ¬ ArrestCase.Barred ⟨false, false, none⟩ ∧ ¬ ArrestCase.Barred ⟨true, true, none⟩ := by decide

/-- 제44조 ②의 사안 -/
structure ReleaseCase where
  /-- 회기 전에 체포·구금되었는가 -/
  arrestedBeforeSession : Bool
  flagrante : Bool
  /-- 석방요구안 표결 -/
  demandVote : Option Vote
  deriving DecidableEq, Repr

/-- 제44조 ②: 회기 중 석방되어야 하는가 -/
def ReleaseCase.MustRelease (c : ReleaseCase) : Prop :=
  c.arrestedBeforeSession = true ∧ c.flagrante = false ∧ generalPasses c.demandVote

instance (c : ReleaseCase) : Decidable c.MustRelease := inferInstanceAs (Decidable (_ ∧ _))

/-- 현행범인은 제44조 ②로 석방되지 않는다 -/
theorem art44_flagrante_not_released (c : ReleaseCase) (h : c.flagrante = true) : ¬ c.MustRelease := by
  intro hm; have := hm.2.1; rw [h] at this; exact Bool.noConfusion this

/-- 석방 요구의 표결 없이는 제44조 ②의 석방 의무가 없다 -/
theorem art44_release_needs_demand (b f : Bool) : ¬ (ReleaseCase.mk b f none).MustRelease :=
  fun h => h.2.2

example : (ReleaseCase.mk true false (some ⟨300, 151, 76⟩)).MustRelease ∧
    ¬ (ReleaseCase.mk true false (some ⟨300, 151, 75⟩)).MustRelease := by decide

/-! ## 제45조 [증명] -/

/-- 제45조 면책특권 -/
def art45Immunity : Competence :=
  { holder := .office .assemblyMember, modality := .immunity,
    what := "국회에서 직무상 행한 발언과 표결에 관하여 국회 외에서 책임을 지지 아니함", ref := art 45 }

/-- 책임을 묻는 자리 -/
inductive Forum | outsideAssembly | insideAssembly
  deriving DecidableEq, Repr

/-- 의원의 행위 -/
structure MemberAct where
  inAssembly : Bool
  official : Bool
  /-- 발언 또는 표결인가 -/
  speechOrVote : Bool
  deriving DecidableEq, Repr

/-- 제45조가 책임 추궁을 막는가 -/
def art45Bars (a : MemberAct) (f : Forum) : Bool :=
  a.inAssembly && a.official && a.speechOrVote && f == .outsideAssembly

/-- 제45조는 국회 안의 책임(제64조 ② 징계)을 막지 않는다 -/
theorem art45_64_internal_discipline_open (a : MemberAct) : art45Bars a .insideAssembly = false := by
  simp [art45Bars]

/-- 제45조: 국회 밖 책임은 국회에서의 직무상 발언·표결일 때에만 면제된다. -/
theorem art45_bars_iff (a : MemberAct) (f : Forum) :
    art45Bars a f = true ↔
      a.inAssembly = true ∧ a.official = true ∧ a.speechOrVote = true ∧ f = .outsideAssembly := by
  simp [art45Bars, Bool.and_eq_true, beq_iff_eq, and_assoc]

example : art45Bars ⟨true, true, true⟩ .outsideAssembly = true ∧ art45Bars ⟨false, true, true⟩ .outsideAssembly = false := by
  decide

/-! ## 제46조 [술어] -/

/-- 제46조 ① -/
-- REVIEW: #4
def integrity : OpenNorm := { ref := art 46 1, name := "청렴의 의무", text := "국회의원은 청렴의 의무가 있다" }
/-- 제46조 ② -/
-- REVIEW: #4
def nationalInterest : OpenNorm :=
  { ref := art 46 2, name := "국가이익 우선과 양심", text := "국가이익을 우선하여 양심에 따라 직무를 행한다" }
/-- 제46조 ③ -/
-- REVIEW: #4
def positionAbuse : OpenNorm := { ref := art 46 3, name := "지위 남용", text := "그 지위를 남용하여" }

/-- 제46조 ③의 상대방 -/
inductive Counterparty | state | publicBody | enterprise | privatePerson
  deriving DecidableEq, Repr
/-- 제46조 ③의 경로 -/
inductive Channel | contract | disposition | other
  deriving DecidableEq, Repr
/-- 제46조 ③으로 얻는 것 -/
inductive Gain | propertyRight | propertyInterest | position | other
  deriving DecidableEq, Repr

/-- 제46조 ③의 대상 행위 -/
structure Art46Act where
  counterparty : Counterparty
  channel : Channel
  gain : Gain
  /-- 본인 취득(false) 또는 타인을 위한 알선(true) -/
  forOther : Bool
  situation : Situation

/-- 판정 가능한 부분: 상대방·경로·이익이 제46조 ③ 목록 안인가 -/
def Art46Act.InScope (a : Art46Act) : Bool :=
  a.counterparty != .privatePerson && a.channel != .other && a.gain != .other

/-- 제46조 ③의 금지: 목록 안의 행위이고 지위를 남용한 경우 -/
def Art46Act.Prohibited (a : Art46Act) : Prop := a.InScope = true ∧ positionAbuse.Holds a.situation

/-- 목록 밖의 행위는 제46조 ③으로 금지되지 않는다 (지위 남용 여부와 무관) -/
theorem art46_out_of_scope_not_prohibited (a : Art46Act) (h : a.InScope = false) : ¬ a.Prohibited := by
  intro hp; have := hp.1; rw [h] at this; exact Bool.noConfusion this

/-- 사인 간 계약은 제46조 ③ 목록 밖 -/
theorem art46_private_counterparty (a : Art46Act) (h : a.counterparty = .privatePerson) : ¬ a.Prohibited := by
  apply art46_out_of_scope_not_prohibited; simp [Art46Act.InScope, h]

/-- 해석이 지위 남용의 충분조건을 주면 금지가 따른다 -/
theorem art46_prohibited_of_interp (I : Interpretation positionAbuse) (p : Situation → Prop) (hp : I.sufficient p)
    (a : Art46Act) (hs : a.InScope = true) (ha : p a.situation) : a.Prohibited :=
  ⟨hs, I.sound p hp a.situation ha⟩

/-! ## 제47조 [증명] -/

/-- 제47조 ① 정기회 집회 -/
-- REVIEW: #16
def regularSessionConvening : Delegated Unit :=
  { ref := art 47 1, phrase := .asStatuteProvides, matter := "정기회의 집회 (매년 1회)" }

/-- 회기 종류 -/
inductive SessionKind | regular | extra
  deriving DecidableEq, Repr

/-- 제47조 ② 회기 상한(일) -/
def sessionCap : SessionKind → Nat
  | .regular => 100
  | .extra => 30

/-- 회기 하나: 집회일과 일수 -/
structure Session where
  kind : SessionKind
  opens : Date
  days : Nat
  deriving DecidableEq, Repr

/-- 제47조 ②: "초과할 수 없다" -/
def Session.Lawful (s : Session) : Prop := s.days ≤ sessionCap s.kind

instance (s : Session) : Decidable s.Lawful := inferInstanceAs (Decidable (_ ≤ _))

/-- Reading: 집회일을 첫날로 하여 days 일 동안 (opens ≤ t < opens + days) -/
-- REVIEW: #58
def Session.Contains (s : Session) (t : Date) : Prop := s.opens ≤ t ∧ t < s.opens.addDays s.days

instance (s : Session) (t : Date) : Decidable (s.Contains t) := inferInstanceAs (Decidable (_ ∧ _))

theorem art47_lawful_iff (s : Session) :
    s.Lawful ↔ (s.kind = .regular → s.days ≤ 100) ∧ (s.kind = .extra → s.days ≤ 30) := by
  cases s with
  | mk k o d => cases k <;> simp [Session.Lawful, sessionCap]

/-- 적법한 회기 안의 날은 집회일부터 100일 안 (임시회면 30일 안) -/
theorem art47_contains_bounded (s : Session) (hl : s.Lawful) (t : Date) (h : s.Contains t) :
    t.day < s.opens.day + sessionCap s.kind := by
  have h2 := h.2; simp only [Session.Lawful] at hl
  change t.day < s.opens.day + s.days at h2; omega

theorem art47_extra_cap_lt_regular : sessionCap .extra < sessionCap .regular := by decide

example : (Session.mk .regular ⟨0⟩ 100).Lawful ∧ ¬ (Session.mk .regular ⟨0⟩ 101).Lawful := by decide
example : (Session.mk .extra ⟨0⟩ 30).Lawful ∧ ¬ (Session.mk .extra ⟨0⟩ 31).Lawful := by decide

/-- 제47조 ① 임시회 집회 요구 문턱: 재적 4분의 1 이상 -/
def extraRequestThreshold : Threshold := .oneQuarter

/-- 임시회 집회 요구 -/
inductive ExtraRequest
  /-- 대통령의 요구: 기간과 이유 (제47조 ③) -/
  | president (period : Option Nat) (reason : Option String)
  /-- 의원의 요구: 요구 의원 수, 재적 -/
  | members (requesters seated : Nat)
  deriving DecidableEq, Repr

/-- 제47조 ①·③: 집회 요구가 유효한가 -/
def ExtraRequest.Valid : ExtraRequest → Prop
  | .president p r => p.isSome = true ∧ r.isSome = true
  | .members k n => extraRequestThreshold.Holds k n

instance : (r : ExtraRequest) → Decidable r.Valid
  | .president p r => inferInstanceAs (Decidable (p.isSome = true ∧ r.isSome = true))
  | .members k n => Threshold.decHolds extraRequestThreshold k n

theorem extraRequest_passes (k n : Nat) : (ExtraRequest.members k n).Valid ↔ OneQuarter k n := by
  simp [ExtraRequest.Valid, extraRequestThreshold]

/-- 제47조 ③: 기간이나 이유를 밝히지 않은 대통령의 요구는 무효 -/
theorem art47_president_must_state (p : Option Nat) (r : Option String) (h : p = none ∨ r = none) :
    ¬ (ExtraRequest.president p r).Valid := by
  rintro ⟨hp, hr⟩; rcases h with h | h <;> simp_all

/-- 제47조 ②·③: 대통령이 30일을 넘는 기간을 적어도 그만큼 계속되는 적법한 임시회는 없다 -/
theorem art47_requested_period_capped (d : Nat) (hd : 30 < d) (s : Session) (hk : s.kind = .extra)
    (hl : s.Lawful) : s.days < d := by
  simp only [Session.Lawful, hk, sessionCap] at hl; omega

/-- 제47조 ① + 제41조 ②: 재적이 법률상 정수와 같으면 의원의 임시회 요구에는 50인 이상이 필요 -/
theorem art47_41_member_request_floor (s : Statute seatCount) (hs : s.Respects) (k : Nat)
    (h : (ExtraRequest.members k s.value).Valid) : 50 ≤ k := by
  rw [extraRequest_passes] at h; rw [seatCount_respects_iff] at hs; simp only [OneQuarter] at h; omega

example : (ExtraRequest.members 75 300).Valid ∧ ¬ (ExtraRequest.members 74 300).Valid := by decide
example : (ExtraRequest.president (some 10) (some "추경 심의")).Valid ∧ ¬ (ExtraRequest.president (some 10) none).Valid := by
  decide

/-! ## 제48조 [구조] -/

/-- 제48조: 국회가 선출하는 의장단과 그 수 -/
def presidingOfficers : List (Office × Nat) := [(.speaker, 1), (.deputySpeaker, 2)]

def art48Election : Competence :=
  { holder := assembly, modality := .power, what := "의장 1인과 부의장 2인을 선출", ref := art 48 }

theorem art48_officer_count : (presidingOfficers.map (·.2)).sum = 3 := by decide

/-! ## 제49조 [증명] (정의와 기본 정리는 위의 시제품 부분) -/

example : generalQuorum.Passes ⟨300, 151, 76⟩ := by decide
-- 출석이 과반수에 하나 모자라는 경우, 찬성이 출석 과반수에 하나 모자라는 경우
example : ¬ generalQuorum.Passes ⟨300, 150, 150⟩ ∧ ¬ generalQuorum.Passes ⟨300, 151, 75⟩ := by decide

/-- 제49조: 일반 의결에는 재적의 4분의 1을 넘는 찬성이 필요하다 -/
theorem art49_yes_exceeds_quarter (v : Vote) (h : generalQuorum.Passes v) : v.seated < 4 * v.yes := by
  rw [generalQuorum_passes] at h; simp only [Majority] at h; omega

/-- 제49조 "헌법 ... 특별한 규정": 이 장의 특별 정족수는 일반 정족수와 문턱이나 분모가 다르다 -/
def specialQuorums : List Quorum :=
  [overrideQuorum, dismissalRule.resolution, expulsionQuorum, impeachPresidentRule.resolution,
    impeachOtherRule.resolution]

theorem art49_specials_differ :
    specialQuorums.all (fun q => q.approval != generalQuorum.approval || q.base != generalQuorum.base) = true := by
  decide

/-! ## 제50조 [증명] -/

/-- 제50조 ① 단서 비공개 의결. Reading A: 의결이므로 제49조의 출석 요건(재적 과반수)도 걸린다. -/
-- REVIEW: #46
def closureQuorumA : Quorum :=
  { attendance := some .majority, approval := .majority, base := .present, ref := art 50 1 }
/-- Reading B: 문언대로 출석의원 과반수 찬성만 본다. -/
-- REVIEW: #46
def closureQuorumB : Quorum :=
  { attendance := none, approval := .majority, base := .present, ref := art 50 1 }

theorem closureQuorumA_passes (v : Vote) :
    closureQuorumA.Passes v ↔ Majority v.present v.seated ∧ Majority v.yes v.present := by
  simp [closureQuorumA, Quorum.Passes, Base.of]
theorem closureQuorumB_passes (v : Vote) : closureQuorumB.Passes v ↔ Majority v.yes v.present := by
  simp [closureQuorumB, Quorum.Passes, Base.of]

/-- 읽기 A는 제49조 일반 정족수와 같다 -/
theorem art50_readingA_eq_general (v : Vote) : closureQuorumA.Passes v ↔ generalQuorum.Passes v := by
  rw [closureQuorumA_passes, generalQuorum_passes]

/-- 읽기 A로 통과하면 읽기 B로도 통과한다 -/
theorem art50_readingA_implies_B (v : Vote) (h : closureQuorumA.Passes v) : closureQuorumB.Passes v := by
  rw [closureQuorumA_passes] at h; rw [closureQuorumB_passes]; exact h.2

/-- 두 읽기가 갈리는 표결: 출석이 재적 과반수에 못 미칠 때 -/
example : closureQuorumB.Passes ⟨300, 100, 51⟩ ∧ ¬ closureQuorumA.Passes ⟨300, 100, 51⟩ := by decide
example : closureQuorumB.Passes ⟨300, 100, 51⟩ ∧ ¬ closureQuorumB.Passes ⟨300, 100, 50⟩ := by decide

/-- 제50조 ① 단서 후단: 의장의 판단 -/
-- REVIEW: #4
def securityFinding : OpenNorm :=
  { ref := art 50 1, name := "의장의 안전보장상 필요 인정", text := "의장이 국가의 안전보장을 위하여 필요하다고 인정할 때" }

/-- 비공개 결정의 근거 -/
structure ClosureDecision where
  vote : Option Vote
  /-- 의장이 안전보장상 필요하다고 인정했는가 (인정 행위가 있었는지만 본다) -/
  speakerFinding : Bool
  deriving DecidableEq, Repr

/-- 표결이 있었고 문턱을 넘었는가 -/
def votePasses (q : Quorum) : Option Vote → Prop
  | some v => q.Passes v
  | none => False

instance : (q : Quorum) → (o : Option Vote) → Decidable (votePasses q o)
  | q, some v => inferInstanceAs (Decidable (q.Passes v))
  | _, none => instDecidableFalse

/-- 제50조 ①: 회의를 공개하지 않을 수 있는가 (q 는 읽기 A 또는 B) -/
def MayClose (q : Quorum) (d : ClosureDecision) : Prop := votePasses q d.vote ∨ d.speakerFinding = true

instance (q : Quorum) (d : ClosureDecision) : Decidable (MayClose q d) := inferInstanceAs (Decidable (_ ∨ _))

/-- 제50조 ① 본문: 의결도 의장의 인정도 없으면 공개한다 -/
theorem art50_public_by_default (q : Quorum) : ¬ MayClose q ⟨none, false⟩ := by
  simp [MayClose, votePasses]

/-- 제50조 ①: 가부동수면 의결로는 비공개할 수 없다 (두 읽기 모두) -/
theorem art50_tie_cannot_close (v : Vote) (h : 2 * v.yes = v.present) :
    ¬ MayClose closureQuorumA ⟨some v, false⟩ ∧ ¬ MayClose closureQuorumB ⟨some v, false⟩ := by
  refine ⟨?_, ?_⟩ <;> rintro (hv | hv)
  · simp only [votePasses, closureQuorumA_passes, Majority] at hv; omega
  · exact Bool.noConfusion hv
  · simp only [votePasses, closureQuorumB_passes, Majority] at hv; omega
  · exact Bool.noConfusion hv

/-- 제50조 ②: 비공개 회의내용의 공표는 법률이 정하는 바에 의한다 -/
-- REVIEW: #16
def closedMinutesPublication : Delegated Unit :=
  { ref := art 50 2, phrase := .asStatuteProvides, matter := "공개하지 아니한 회의내용의 공표" }

/-! ## 제51조 [증명] -/

/-- 의안이 없어질 수 있는 사유 -/
inductive LapseCause
  /-- 회기 중에 의결되지 못함 -/
  | sessionEnd
  /-- 국회의원의 임기 만료 -/
  | termExpiry
  deriving DecidableEq, Repr

/-- 제51조: 그 사유로 폐기되는가 -/
def lapsesBy : LapseCause → Bool
  | .sessionEnd => false
  | .termExpiry => true

theorem art51_not_by_session_end : lapsesBy .sessionEnd = false := rfl
theorem art51_by_term_expiry : lapsesBy .termExpiry = true := rfl

/-- 제51조 + 제42조: 임기 시작 start 인 국회에 sub 에 제출된 의안이 t 에 계류 중인가.
    Reading: 회기·폐회와 무관하고, 임기 만료일에 폐기된다. -/
-- REVIEW: #59
def Pending (cal : Calendar) (start sub t : Date) : Prop := sub ≤ t ∧ t < memberTermEnd cal start

instance (cal : Calendar) (start sub t : Date) : Decidable (Pending cal start sub t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 회기가 끝나고 폐회 중이어도, 임기 안이면 계속 계류 -/
theorem art51_pending_across_recess (cal : Calendar) (start sub t₁ t₂ : Date) (h : Pending cal start sub t₁)
    (h12 : t₁ ≤ t₂) (hend : t₂ < memberTermEnd cal start) : Pending cal start sub t₂ := by
  refine ⟨?_, hend⟩
  have := h.1; change sub.day ≤ t₁.day at this; change t₁.day ≤ t₂.day at h12; change sub.day ≤ t₂.day; omega

/-- 임기 만료일에는 계류하지 않는다 -/
theorem art51_lapses_at_term_end (cal : Calendar) (start sub : Date) :
    ¬ Pending cal start sub (memberTermEnd cal start) := by
  rintro ⟨_, h⟩; change (memberTermEnd cal start).day < (memberTermEnd cal start).day at h; omega

example : Pending Calendar.naive ⟨0⟩ ⟨10⟩ ⟨1459⟩ ∧ ¬ Pending Calendar.naive ⟨0⟩ ⟨10⟩ ⟨1460⟩ := by decide

/-! ## 제52조 [구조] -/

def art52Bills : List Competence :=
  [{ holder := .office .assemblyMember, modality := .power, what := "법률안 제출", ref := art 52 },
   { holder := govt, modality := .power, what := "법률안 제출", ref := art 52 }]

/-- 제52조: 법률안 제출권자는 국회의원과 정부 둘뿐이다 -/
theorem art52_two_submitters : art52Bills.map (·.holder) = [.office .assemblyMember, govt] := rfl

/-! ## 제53조 [증명] (재의결·확정 모형은 위의 시제품 부분) -/

/-- 제53조 ① 공포 기간 -/
def promulgationPeriod : Span := .days 15
/-- 제53조 ⑥ 대통령 공포 기간 -/
def speakerFallbackPeriod : Span := .days 5
/-- 제53조 ⑦ 효력 발생까지 -/
def effectLag : Span := .days 20

/-- 제53조 ①·②: 이송일 transfer 부터 15일 이내인가. Reading: 이송일 당일부터 이송일+15일까지(경계 포함);
    초일불산입 같은 계산 규칙은 `Calendar`가 정한다. -/
-- REVIEW: #60
def WithinPromulgationPeriod (cal : Calendar) (transfer t : Date) : Prop := Within cal transfer promulgationPeriod t

instance (cal : Calendar) (transfer t : Date) : Decidable (WithinPromulgationPeriod cal transfer t) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem withinPromulgationPeriod_iff (cal : Calendar) (transfer t : Date) :
    WithinPromulgationPeriod cal transfer t ↔ transfer.day ≤ t.day ∧ t.day ≤ transfer.day + 15 := by
  unfold WithinPromulgationPeriod Within promulgationPeriod; rw [cal.add_days]; exact Iff.rfl

example : WithinPromulgationPeriod Calendar.naive ⟨0⟩ ⟨15⟩ ∧ ¬ WithinPromulgationPeriod Calendar.naive ⟨0⟩ ⟨16⟩ := by
  decide

/-- 제53조 ③: 재의 요구의 범위 -/
inductive VetoScope
  | wholeBill
  /-- 법률안의 일부에 대하여 -/
  | partOfBill
  /-- 법률안을 수정하여 -/
  | withAmendment
  deriving DecidableEq, Repr

def VetoScope.Permitted : VetoScope → Bool
  | .wholeBill => true
  | _ => false

/-- 제53조 ③: 일부 거부와 수정 거부는 허용되지 않는다 -/
theorem art53_no_line_item_veto (s : VetoScope) (h : s.Permitted = true) : s = .wholeBill := by
  cases s <;> simp_all [VetoScope.Permitted]

/-- 제53조 ②: 재의 요구는 기간 안에, 전체에 대하여만. Reading: "폐회 중에도 또한 같다"이므로 회기 여부는 조건이 아니다. -/
-- REVIEW: #60
def ReturnValid (cal : Calendar) (transfer t : Date) (scope : VetoScope) : Prop :=
  WithinPromulgationPeriod cal transfer t ∧ scope.Permitted = true

instance (cal : Calendar) (transfer t : Date) (s : VetoScope) : Decidable (ReturnValid cal transfer t s) :=
  inferInstanceAs (Decidable (_ ∧ _))

example : ReturnValid Calendar.naive ⟨0⟩ ⟨15⟩ .wholeBill ∧ ¬ ReturnValid Calendar.naive ⟨0⟩ ⟨16⟩ .wholeBill ∧
    ¬ ReturnValid Calendar.naive ⟨0⟩ ⟨3⟩ .partOfBill := by decide

/-- 제53조 ④: 재의결 정족수를 딱 채우는 표결과 하나 모자라는 표결 -/
example : overrideQuorum.Passes ⟨300, 151, 101⟩ ∧ ¬ overrideQuorum.Passes ⟨300, 151, 100⟩ ∧
    ¬ overrideQuorum.Passes ⟨300, 150, 150⟩ := by decide

/-- 제53조 ⑥: 확정일 confirmed 부터 5일 안에 대통령이 공포했으면 대통령, 아니면 국회의장 -/
def promulgatorOn (cal : Calendar) (confirmed : Date) (presidentDay : Option Date) : Office :=
  match presidentDay with
  | some d => if d ≤ cal.add confirmed speakerFallbackPeriod then .president else .speaker
  | none => .speaker

/-- 제53조 ⑤·⑥: 침묵으로 확정된 법률(확정일 = 이송일 + 15일로 읽는다)을 대통령이 공포하려면 이송일부터 20일 안에 해야 한다 -/
theorem art53_silence_president_deadline (cal : Calendar) (transfer d : Date)
    (h : promulgatorOn cal (transfer.addDays 15) (some d) = .president) : d.day ≤ transfer.day + 20 := by
  simp only [promulgatorOn, speakerFallbackPeriod, cal.add_days] at h
  split at h
  · rename_i hd; change d.day ≤ transfer.day + 15 + 5 at hd; omega
  · exact Office.noConfusion h

example : promulgatorOn Calendar.naive ⟨15⟩ (some ⟨20⟩) = .president ∧
    promulgatorOn Calendar.naive ⟨15⟩ (some ⟨21⟩) = .speaker := by decide

/-- 제53조 ⑦: 효력 발생일. special 은 "특별한 규정"(법률이 정한 시행일). -/
def effectiveDate (cal : Calendar) (promulgated : Date) (special : Option Date) : Date :=
  special.getD (cal.add promulgated effectLag)

theorem art53_effect_default (cal : Calendar) (p : Date) : effectiveDate cal p none = p.addDays 20 := by
  simp [effectiveDate, effectLag, cal.add_days]

/-- 제53조 ①·⑦: 기간 안에 공포된 법률은 특별 규정이 없으면 이송일부터 35일 안에 효력이 생긴다 -/
theorem art53_effect_within_35 (cal : Calendar) (transfer p : Date) (h : WithinPromulgationPeriod cal transfer p) :
    (effectiveDate cal p none).day ≤ transfer.day + 35 := by
  rw [art53_effect_default]; rw [withinPromulgationPeriod_iff] at h; simp only [Date.addDays]; omega

example : effectiveDate Calendar.naive ⟨10⟩ none = ⟨30⟩ ∧ effectiveDate Calendar.naive ⟨10⟩ (some ⟨11⟩) = ⟨11⟩ := by decide

/-! ## 제54조 [증명] -/

def art54Budget : Competence :=
  { holder := assembly, modality := .power, what := "국가의 예산안을 심의ㆍ확정", ref := art 54 1 }

/-- 제54조 ② 정부 제출 기한: 회계연도 개시 90일 전까지 -/
def budgetSubmissionLead : Span := .days 90
/-- 제54조 ② 국회 의결 기한: 회계연도 개시 30일 전까지 -/
def budgetPassageLead : Span := .days 30

/-- Reading: "90일 전까지" = 제출일 + 90일 ≤ 회계연도 개시일 -/
-- REVIEW: #61
def SubmittedInTime (cal : Calendar) (sub fy : Date) : Prop := NoLaterThanBefore cal sub budgetSubmissionLead fy
/-- Reading: "30일 전까지" = 의결일 + 30일 ≤ 회계연도 개시일 -/
-- REVIEW: #61
def PassedInTime (cal : Calendar) (pass fy : Date) : Prop := NoLaterThanBefore cal pass budgetPassageLead fy

instance (cal : Calendar) (a b : Date) : Decidable (SubmittedInTime cal a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (cal : Calendar) (a b : Date) : Decidable (PassedInTime cal a b) := inferInstanceAs (Decidable (_ ≤ _))

theorem submittedInTime_iff (cal : Calendar) (sub fy : Date) : SubmittedInTime cal sub fy ↔ sub.day + 90 ≤ fy.day := by
  unfold SubmittedInTime NoLaterThanBefore budgetSubmissionLead; rw [cal.add_days]; exact Iff.rfl
theorem passedInTime_iff (cal : Calendar) (p fy : Date) : PassedInTime cal p fy ↔ p.day + 30 ≤ fy.day := by
  unfold PassedInTime NoLaterThanBefore budgetPassageLead; rw [cal.add_days]; exact Iff.rfl

example : SubmittedInTime Calendar.naive ⟨10⟩ ⟨100⟩ ∧ ¬ SubmittedInTime Calendar.naive ⟨11⟩ ⟨100⟩ := by decide
example : PassedInTime Calendar.naive ⟨70⟩ ⟨100⟩ ∧ ¬ PassedInTime Calendar.naive ⟨71⟩ ⟨100⟩ := by decide

/-- 제54조 ②: 정부가 기한을 지키면 국회의 의결 기한(개시 30일 전)까지 60일 이상이 남는다 -/
theorem art54_deliberation_window (cal : Calendar) (sub fy p : Date) (hs : SubmittedInTime cal sub fy)
    (hp : p.day + 30 = fy.day) : sub.day + 60 ≤ p.day := by
  rw [submittedInTime_iff] at hs; omega

/-- 제54조 ③ 각 호의 목적 -/
inductive ProvisionalPurpose
  /-- 1. 헌법이나 법률에 의하여 설치된 기관 또는 시설의 유지ㆍ운영 -/
  | institutions
  /-- 2. 법률상 지출의무의 이행 -/
  | statutoryObligations
  /-- 3. 이미 예산으로 승인된 사업의 계속 -/
  | approvedProjects
  deriving DecidableEq, Repr

def ProvisionalPurpose.ref : ProvisionalPurpose → Ref
  | .institutions => art 54 3 1
  | .statutoryObligations => art 54 3 2
  | .approvedProjects => art 54 3 3

/-- 제54조 ③ 1호의 "헌법이나 법률에 의하여 설치된" 기관·시설. 이미 설치된 기관을 가리키는 말이지
    입법자에게 사항을 맡기는 위임이 아니므로, 텍스트 계층은 이 자리를 위임 아닌 법률 언급(reference)으로 분류한다. -/
def statutoryInstitutionsRef : Ref := art 54 3 1

theorem art54_3_1_is_reference :
    Text.statuteMentions.any (fun m => m.article == 54 && m.paragraph == 3 && m.item == 1 && m.kind == .reference) = true :=
  by decide +kernel

/-- 시점 t 에 예산안이 아직 의결되지 않았는가 (passedOn: 의결일) -/
def unpassedAt : Option Date → Date → Bool
  | none, _ => true
  | some p, t => decide (t < p)

/-- 준예산 지출 한 건 -/
structure ProvisionalSpending where
  day : Date
  purpose : Option ProvisionalPurpose
  deriving DecidableEq, Repr

/-- 제54조 ③: 회계연도 개시 fy 까지 의결되지 못했고, 지출일까지도 의결 전이며, 목적이 각 호 중 하나 -/
def ProvisionalAllowed (fy : Date) (passedOn : Option Date) (s : ProvisionalSpending) : Prop :=
  fy ≤ s.day ∧ unpassedAt passedOn fy = true ∧ unpassedAt passedOn s.day = true ∧ s.purpose.isSome = true

instance (fy : Date) (p : Option Date) (s : ProvisionalSpending) : Decidable (ProvisionalAllowed fy p s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 제54조 ②·③: 국회가 의결 기한을 지켰으면 준예산은 생기지 않는다 -/
theorem art54_timely_passage_no_provisional (cal : Calendar) (fy p : Date) (hp : PassedInTime cal p fy)
    (s : ProvisionalSpending) : ¬ ProvisionalAllowed fy (some p) s := by
  rintro ⟨_, h, _, _⟩; rw [passedInTime_iff] at hp
  simp only [unpassedAt, decide_eq_true_eq] at h; change fy.day < p.day at h; omega

/-- 각 호의 목적이 없으면 준예산으로 집행할 수 없다 -/
theorem art54_provisional_needs_purpose (fy : Date) (p : Option Date) (d : Date) :
    ¬ ProvisionalAllowed fy p ⟨d, none⟩ := by
  rintro ⟨_, _, _, h⟩; exact Bool.noConfusion h

/-- 예산안이 의결된 뒤에는 준예산으로 집행할 수 없다 -/
theorem art54_provisional_ends_at_passage (fy p : Date) (s : ProvisionalSpending) (h : p ≤ s.day) :
    ¬ ProvisionalAllowed fy (some p) s := by
  rintro ⟨_, _, h2, _⟩; simp only [unpassedAt, decide_eq_true_eq] at h2
  change s.day.day < p.day at h2; change p.day ≤ s.day.day at h; omega

example : ProvisionalAllowed ⟨100⟩ (some ⟨120⟩) ⟨⟨119⟩, some .approvedProjects⟩ ∧
    ¬ ProvisionalAllowed ⟨100⟩ (some ⟨120⟩) ⟨⟨120⟩, some .approvedProjects⟩ := by decide

/-! ## 제55조 [증명] -/

def art55 : List Competence :=
  [{ holder := govt, modality := .duty, what := "연한을 정하여 계속비로서 국회의 의결을 얻음",
     consentOf := some assembly, ref := art 55 1 },
   { holder := govt, modality := .duty, what := "예비비는 총액으로 국회의 의결을 얻음",
     consentOf := some assembly, ref := art 55 2 },
   { holder := govt, modality := .duty, what := "예비비의 지출은 차기국회의 승인을 얻음",
     consentOf := some assembly, ref := art 55 2 }]

/-- 제55조: 정부의 계속비·예비비는 모두 국회의 의결이나 승인에 걸린다 -/
theorem art55_all_need_assembly : art55.all (fun c => c.consentOf == some assembly) = true := by decide

/-- 제55조 ①: 계속비는 연한을 정하고 국회 의결을 얻어야 한다. -/
structure ContinuingExpenditure where
  termSet : Bool
  assemblyVote : Bool
  deriving DecidableEq, Repr

def ContinuingExpenditure.Approved (c : ContinuingExpenditure) : Prop :=
  c.termSet = true ∧ c.assemblyVote = true

theorem continuing_needs_term (c : ContinuingExpenditure) (h : c.termSet = false) : ¬ c.Approved := by
  intro ha; simp only [ContinuingExpenditure.Approved] at ha; rw [h] at ha; exact Bool.noConfusion ha.1

theorem continuing_needs_vote (c : ContinuingExpenditure) (h : c.assemblyVote = false) : ¬ c.Approved := by
  intro ha; simp only [ContinuingExpenditure.Approved] at ha; rw [h] at ha; exact Bool.noConfusion ha.2

/-- 제55조 ②: 예비비는 총액 의결 뒤에 지출하고, 그 지출은 차기국회의 승인을 얻어야 닫힌다. -/
structure ReserveFund where
  totalVoted : Bool
  laterApproved : Bool
  deriving DecidableEq, Repr

def ReserveFund.Closed (r : ReserveFund) : Prop :=
  r.totalVoted = true ∧ r.laterApproved = true

theorem reserve_needs_total (r : ReserveFund) (h : r.totalVoted = false) : ¬ r.Closed := by
  intro hc; simp only [ReserveFund.Closed] at hc; rw [h] at hc; exact Bool.noConfusion hc.1

theorem reserve_needs_later_approval (r : ReserveFund) (h : r.laterApproved = false) : ¬ r.Closed := by
  intro hc; simp only [ReserveFund.Closed] at hc; rw [h] at hc; exact Bool.noConfusion hc.2

/-! ## 제56조 [증명] -/

def art56Supplementary : Competence :=
  { holder := govt, modality := .power, what := "추가경정예산안을 편성하여 국회에 제출", toward := some assembly,
    ref := art 56 }

/-- 제56조: 추가경정예산안을 편성하는 쪽은 정부다. -/
inductive SupplementaryAuthor | government | assembly
  deriving DecidableEq, Repr

def SupplementaryAuthor.MayCompile : SupplementaryAuthor → Bool
  | .government => true
  | .assembly => false

theorem supplementary_assembly_cannot_compile : SupplementaryAuthor.MayCompile .assembly = false := rfl

/-! ## 제57조 [증명] -/

/-- 제57조: 각 항의 금액(정부안 순서대로)을 늘리지 않고 새 비목을 만들지 않았는가.
    Reading: 국회안이 정부안보다 짧으면 뒤의 항목을 삭감(0)한 것으로 본다. -/
-- REVIEW: #62
def NoIncreaseNoNewItem : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => true
  | p :: ps, f :: fs => decide (f ≤ p) && NoIncreaseNoNewItem ps fs

/-- 제57조: 국회의 예산 수정이 허용되는가 -/
def Art57Permits (proposed final : List Nat) (govConsent : Bool) : Prop :=
  govConsent = true ∨ NoIncreaseNoNewItem proposed final = true

instance (p f : List Nat) (c : Bool) : Decidable (Art57Permits p f c) := inferInstanceAs (Decidable (_ ∨ _))

/-- 정부 동의 없이 허용된 수정은 총액을 늘리지 않는다 -/
theorem art57_total_not_increased (p f : List Nat) (h : NoIncreaseNoNewItem p f = true) : f.sum ≤ p.sum := by
  induction p generalizing f with
  | nil => cases f with
    | nil => simp
    | cons _ _ => simp [NoIncreaseNoNewItem] at h
  | cons x xs ih => cases f with
    | nil => simp
    | cons y ys =>
      simp only [NoIncreaseNoNewItem, Bool.and_eq_true, decide_eq_true_eq] at h
      have := ih ys h.2; simp only [List.sum_cons]; omega

/-- 정부 동의 없이 새 비목을 설치할 수 없다 -/
theorem art57_no_new_item (p f : List Nat) (h : Art57Permits p f false) : f.length ≤ p.length := by
  rcases h with h | h
  · exact Bool.noConfusion h
  · induction p generalizing f with
    | nil => cases f with
      | nil => simp
      | cons _ _ => simp [NoIncreaseNoNewItem] at h
    | cons x xs ih => cases f with
      | nil => simp
      | cons y ys =>
        simp only [NoIncreaseNoNewItem, Bool.and_eq_true] at h
        have := ih ys h.2; simp only [List.length_cons]; omega

/-- 삭감만 한 수정은 항상 허용된다 -/
theorem art57_cut_only_ok (p : List Nat) : Art57Permits p (p.map fun _ => 0) false := by
  right; induction p with
  | nil => rfl
  | cons x xs ih => simp [NoIncreaseNoNewItem, ih]

example : Art57Permits [100, 50] [100, 40] false ∧ ¬ Art57Permits [100, 50] [101, 50] false ∧
    ¬ Art57Permits [100, 50] [100, 50, 1] false ∧ Art57Permits [100, 50] [101, 50] true := by decide

def art57 : Competence :=
  { holder := assembly, modality := .prohibition, what := "정부 제출 지출예산 각항의 금액 증가 또는 새 비목 설치",
    consentOf := some govt, ref := art 57 }

/-! ## 제58조 [증명] -/

def art58 : Competence :=
  { holder := govt, modality := .duty,
    what := "국채 모집 또는 예산 외에 국가의 부담이 될 계약 체결 전에 미리 국회의 의결을 얻음",
    consentOf := some assembly, ref := art 58 }

/-- 제58조: 국가 부담 계약은 미리 국회 의결이 있어야 체결할 수 있다. -/
structure StateBurden where
  priorVote : Bool
  deriving DecidableEq, Repr

def StateBurden.MayConclude (s : StateBurden) : Prop := s.priorVote = true

theorem state_burden_needs_prior_vote (s : StateBurden) (h : s.priorVote = false) : ¬ s.MayConclude := by
  intro hm; simp only [StateBurden.MayConclude] at hm; rw [h] at hm; exact Bool.noConfusion hm

/-! ## 제59조 [증명] -/

/-- 제59조 조세법률주의 -/
-- REVIEW: #16
def taxation : Delegated Unit := { ref := art 59, phrase := .byStatute, matter := "조세의 종목과 세율" }

def art59 : Competence :=
  { holder := assembly, modality := .power, what := "조세의 종목과 세율을 법률로 정함", ref := art 59 }

/-- 제59조: 조세의 종목과 세율을 정하는 형식은 법률뿐이다. 명령·조례는 아니다. -/
inductive TaxInstrument | statute | decree | ordinance
  deriving DecidableEq, Repr

def TaxInstrument.MaySetTax : TaxInstrument → Bool
  | .statute => true
  | .decree | .ordinance => false

theorem tax_only_statute (i : TaxInstrument) : TaxInstrument.MaySetTax i = true ↔ i = .statute := by
  cases i <;> decide

/-! ## 제60조 [증명] -/

/-- 제60조 ① 국회 동의가 필요한 조약의 종류 -/
inductive TreatyKind
  | mutualAidOrSecurity | importantIntlOrg | friendshipCommerceNavigation | sovereigntyLimiting
  | peace | majorFinancialBurden | legislativeMatters
  deriving DecidableEq, Repr

def allTreatyKinds : List TreatyKind :=
  [.mutualAidOrSecurity, .importantIntlOrg, .friendshipCommerceNavigation, .sovereigntyLimiting, .peace,
    .majorFinancialBurden, .legislativeMatters]

theorem art60_seven_kinds : allTreatyKinds.length = 7 := rfl

/-- 제60조 ①의 개방적 문구 -/
-- REVIEW: #4
def importantOrg : OpenNorm := { ref := art 60 1, name := "중요한 국제조직", text := "중요한 국제조직에 관한 조약" }
-- REVIEW: #4
def majorBurden : OpenNorm :=
  { ref := art 60 1, name := "중대한 재정적 부담", text := "국가나 국민에게 중대한 재정적 부담을 지우는 조약" }

/-- 제60조 ② 국회 동의가 필요한 군사 사항 -/
inductive MilitaryMatter | declarationOfWar | dispatchAbroad | foreignStationing
  deriving DecidableEq, Repr

def art60 : List Competence :=
  [{ holder := assembly, modality := .power, what := "조약의 체결ㆍ비준에 대한 동의권",
     toward := some (.organ .president), ref := art 60 1 },
   { holder := assembly, modality := .power, what := "선전포고, 국군의 외국에의 파견, 외국군대의 주류에 대한 동의권",
     toward := some (.organ .president), ref := art 60 2 }]

/-- 제60조: 동의가 효력 요건인지, 권한의 소재만 정하는지는 문언이 가르지 않는다. 두 읽기를 모두 적고 하나를 고르지 않는다. -/
inductive ConsentReading | necessaryForValidity | powerOnly
  deriving DecidableEq, Repr

structure ConsentAct where
  kind : TreatyKind
  consented : Bool
  deriving DecidableEq, Repr

def ConsentAct.Valid (r : ConsentReading) (a : ConsentAct) : Prop :=
  match r with
  | .necessaryForValidity => a.consented = true
  | .powerOnly => True

theorem consent_blocks_without_vote (k : TreatyKind) :
    ¬ (ConsentAct.mk k false).Valid .necessaryForValidity := by
  intro h; exact Bool.noConfusion h

theorem consent_power_only_does_not_block (a : ConsentAct) : a.Valid .powerOnly := trivial

/-! ## 제61조 [구조] -/

def art61 : List Competence :=
  [{ holder := assembly, modality := .power, what := "국정감사", ref := art 61 1 },
   { holder := assembly, modality := .power, what := "특정한 국정사안에 대한 조사", ref := art 61 1 },
   { holder := assembly, modality := .power, what := "서류 제출, 증인 출석과 증언이나 의견 진술의 요구",
     ref := art 61 1 }]

-- REVIEW: #16
def auditProcedure : Delegated Unit :=
  { ref := art 61 2, phrase := .byStatute, matter := "국정감사 및 조사에 관한 절차 기타 필요한 사항" }

/-! ## 제62조 [증명] -/

/-- 제62조의 정부 측 출석자 -/
def art62Attendees : List Actor :=
  [.office .primeMinister, .office .stateCouncilMember, .office .governmentDelegate]

def art62 : List Competence :=
  (art62Attendees.map fun a =>
    { holder := a, modality := .power, what := "국회나 그 위원회에 출석하여 보고ㆍ의견진술ㆍ질문에 응답",
      toward := some assembly, ref := art 62 1 }) ++
  (art62Attendees.map fun a =>
    { holder := a, modality := .duty, what := "요구가 있으면 출석ㆍ답변",
      onProposalOf := some assembly, ref := art 62 2 }) ++
  [{ holder := .office .primeMinister, modality := .power, what := "국무위원 또는 정부위원으로 하여금 출석ㆍ답변하게 함",
     ref := art 62 2 },
   { holder := .office .stateCouncilMember, modality := .power,
     what := "국무위원 또는 정부위원으로 하여금 출석ㆍ답변하게 함", ref := art 62 2 }]

/-- 제62조 ②: 출석 요구가 있으면 출석하고 답변해야 그 요구를 이행한 것이다. -/
structure AttendanceDemand where
  requested : Bool
  attended : Bool
  answered : Bool
  deriving DecidableEq, Repr

def AttendanceDemand.Met (d : AttendanceDemand) : Prop :=
  d.requested = false ∨ (d.attended = true ∧ d.answered = true)

theorem attendance_duty_when_requested (d : AttendanceDemand) (h : d.requested = true) (hm : d.Met) :
    d.attended = true ∧ d.answered = true := by
  rcases hm with hr | hok
  · rw [h] at hr; exact Bool.noConfusion hr
  · exact hok

/-- 제62조 ② 후단의 대리 출석은 국무총리·국무위원만 시킬 수 있다 (정부위원은 대리를 시킬 수 없다) -/
theorem art62_substitution_holders :
    ((art62.filter (fun c => c.ref == art 62 2 && c.modality == .power)).map (·.holder)) =
      [.office .primeMinister, .office .stateCouncilMember] := by decide

/-! ## 제63조 [증명] -/

theorem dismissalRule_passes (s : Nat) (v : Vote) :
    dismissalRule.Passes s v ↔ OneThird s v.seated ∧ Majority v.yes v.seated := by
  simp [dismissalRule, MotionRule.Passes, Quorum.Passes, Base.of]

example : dismissalRule.Passes 100 ⟨300, 300, 151⟩ ∧ ¬ dismissalRule.Passes 99 ⟨300, 300, 151⟩ ∧
    ¬ dismissalRule.Passes 100 ⟨300, 300, 150⟩ := by decide

/-- 제63조 ① 해임건의의 대상 -/
def dismissalTargets : List Office := [.primeMinister, .stateCouncilMember]

def art63 : Competence :=
  { holder := assembly, modality := .power, what := "국무총리 또는 국무위원의 해임 건의",
    toward := some (.organ .president), ref := art 63 1 }

theorem art63_president_not_target : Office.president ∉ dismissalTargets := by decide

/-- 제63조 ② + 제41조 ②: 재적이 법률상 정수와 같으면 해임건의에는 67인 이상 발의, 101인 이상 찬성 -/
theorem art63_41_floor (st : Statute seatCount) (hs : st.Respects) (s : Nat) (v : Vote) (hv : v.seated = st.value)
    (h : dismissalRule.Passes s v) : 67 ≤ s ∧ 101 ≤ v.yes := by
  rw [dismissalRule_passes] at h; rw [seatCount_respects_iff] at hs; simp only [OneThird, Majority] at h; omega

/-! ## 제64조 [증명] -/

/-- 제64조 ① 국회 규칙 제정권. "법률에 저촉되지 아니하는 범위"는 `rulesBounded`로 적는다. -/
-- REVIEW: #16
def assemblyRules : Delegated Unit :=
  { ref := art 64 1, phrase := .internalRules, matter := "의사와 내부규율에 관한 규칙" }

/-- 제64조 ①: 법률에 저촉되는 규칙은 이 조항의 규칙 제정권 밖이다 -/
def rulesBounded (conflictsWithStatute : Bool) : Bool := !conflictsWithStatute

theorem art64_rules_bounded : rulesBounded true = false ∧ rulesBounded false = true := ⟨rfl, rfl⟩

theorem expulsionQuorum_passes (v : Vote) : expulsionQuorum.Passes v ↔ TwoThirds v.yes v.seated := by
  simp [expulsionQuorum, Quorum.Passes, Base.of]

example : expulsionQuorum.Passes ⟨300, 300, 200⟩ ∧ ¬ expulsionQuorum.Passes ⟨300, 300, 199⟩ := by decide

/-- 제64조 ③: 제명 정족수는 대통령 탄핵소추 의결 정족수와 같다 -/
theorem art64_65_expulsion_eq_president_impeach (v : Vote) :
    expulsionQuorum.Passes v ↔ impeachPresidentRule.resolution.Passes v := by
  simp [expulsionQuorum, impeachPresidentRule, Quorum.Passes, Base.of]

/-- 제64조 ③ ⇒ 제49조: 제명이 의결되는 표결은 일반 의결 정족수도 채운다 -/
theorem art64_expulsion_implies_general (v : Vote) (hw : v.WellFormed) (hpos : 0 < v.seated)
    (h : expulsionQuorum.Passes v) : generalQuorum.Passes v := by
  rw [expulsionQuorum_passes] at h; rw [generalQuorum_passes]
  simp only [Vote.WellFormed, TwoThirds, Majority] at *; omega

/-- 제64조 ②·③의 처분 -/
inductive MemberMeasure | qualificationReview | discipline | expulsion
  deriving DecidableEq, Repr

def MemberMeasure.ref : MemberMeasure → Ref
  | .qualificationReview => art 64 2
  | .discipline => art 64 2
  | .expulsion => art 64 3

/-- 제64조 ④: 법원에 제소할 수 있는가 -/
def courtChallengeAllowed : MemberMeasure → Bool := fun _ => false

theorem art64_no_court_challenge (m : MemberMeasure) : courtChallengeAllowed m = false := rfl

def art64 : List Competence :=
  [{ holder := assembly, modality := .power, what := "의사와 내부규율에 관한 규칙 제정", ref := art 64 1 },
   { holder := assembly, modality := .power, what := "의원의 자격 심사", ref := art 64 2 },
   { holder := assembly, modality := .power, what := "의원 징계", ref := art 64 2 }]

/-! ## 제65조 [증명] -/

/-- 제65조 ①에 이름이 나오는 탄핵 대상. Reading: "법관"에는 대법원장·대법관(제104조)이, "헌법재판소 재판관"에는
    재판관 중에서 임명되는 헌법재판소장(제111조 ④)이, "중앙선거관리위원회 위원"에는 위원 중에서 호선되는
    위원장(제114조 ②)이 들어간다. -/
-- REVIEW: #63
def impeachableListed : List Office :=
  [.president, .primeMinister, .stateCouncilMember, .ministryHead, .ccJustice, .ccPresident, .judge,
    .supremeJustice, .chiefJustice, .necMember, .necChair, .auditChair, .auditCommissioner]

/-- 제65조 ① "기타 법률이 정한 공무원" -/
-- REVIEW: #16
def otherImpeachable : Delegated (List Office) :=
  { ref := art 65 1, phrase := .statuteDefined, matter := "기타 법률이 정한 공무원 (탄핵소추 대상)" }

/-- 탄핵소추 대상인가 -/
def Impeachable (s : Statute otherImpeachable) (o : Office) : Prop := o ∈ impeachableListed ∨ o ∈ s.value

instance (s : Statute otherImpeachable) (o : Office) : Decidable (Impeachable s o) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- 헌법이 이름을 든 공무원은 어떤 법률로도 탄핵 대상에서 뺄 수 없다 -/
theorem art65_listed_always (s : Statute otherImpeachable) (o : Office) (h : o ∈ impeachableListed) :
    Impeachable s o := Or.inl h

/-- 국회의원·국회의장은 헌법이 든 대상이 아니다 (법률이 정하면 대상이 된다) -/
theorem art65_members_not_listed :
    Office.assemblyMember ∉ impeachableListed ∧ Office.speaker ∉ impeachableListed := by decide

/-- 직위에 맞는 소추 규칙 -/
def targetOf (o : Office) : ImpeachTarget := if o = .president then .president else .other

/-- 제65조 ① 소추 사유 -/
-- REVIEW: #4
def dutyViolation : OpenNorm :=
  { ref := art 65 1, name := "직무집행상 헌법·법률 위배", text := "그 직무집행에 있어서 헌법이나 법률을 위배한 때" }

/-- 제65조 ①·②: 탄핵소추 의결이 적법한가 -/
def ProsecutionValid (s : Statute otherImpeachable) (o : Office) (sit : Situation) (sponsors : Nat) (v : Vote) : Prop :=
  Impeachable s o ∧ dutyViolation.Holds sit ∧ (impeachRule (targetOf o)).Passes sponsors v

/-- 대통령 탄핵소추가 적법했다면 재적 과반수 발의와 재적 3분의 2 이상 찬성이 있었다 -/
theorem art65_president_requires (s : Statute otherImpeachable) (sit : Situation) (k : Nat) (v : Vote)
    (h : ProsecutionValid s .president sit k v) : Majority k v.seated ∧ TwoThirds v.yes v.seated := by
  have := h.2.2; simp only [targetOf] at this; exact (impeach_president_passes k v).mp this

/-- 제65조 ② + 제41조 ②: 재적이 법률상 정수와 같으면 대통령 탄핵소추에는 101인 이상 발의, 134인 이상 찬성 -/
theorem art65_41_president_floor (st : Statute seatCount) (hs : st.Respects) (k : Nat) (v : Vote)
    (hv : v.seated = st.value) (h : (impeachRule .president).Passes k v) : 101 ≤ k ∧ 134 ≤ v.yes := by
  rw [impeach_president_passes] at h; rw [seatCount_respects_iff] at hs
  simp only [Majority, TwoThirds] at h; omega

/-- 제65조 ③: 소추 의결일 resolved 부터 탄핵심판이 있을 때까지 권한행사 정지. Reading: resolved ≤ t < 심판일. -/
-- REVIEW: #63
def Suspended (resolved : Date) (judgment : Option Date) (t : Date) : Prop :=
  resolved ≤ t ∧ (match judgment with | some j => t < j | none => True)

instance (r : Date) (j : Option Date) (t : Date) : Decidable (Suspended r j t) :=
  match j with
  | some j => inferInstanceAs (Decidable (r ≤ t ∧ t < j))
  | none => inferInstanceAs (Decidable (r ≤ t ∧ True))

/-- 심판이 없는 동안 정지는 계속된다 -/
theorem art65_suspended_until_judgment (r t : Date) (h : r ≤ t) : Suspended r none t := ⟨h, trivial⟩

/-- 심판일 이후에는 제65조 ③의 정지가 없다 -/
theorem art65_suspension_ends (r j t : Date) (h : j ≤ t) : ¬ Suspended r (some j) t := by
  rintro ⟨_, h2⟩; change t.day < j.day at h2; change j.day ≤ t.day at h; omega

example : Suspended ⟨10⟩ (some ⟨50⟩) ⟨49⟩ ∧ ¬ Suspended ⟨10⟩ (some ⟨50⟩) ⟨50⟩ ∧ ¬ Suspended ⟨10⟩ none ⟨9⟩ := by decide

/-- 제65조 ④ 탄핵결정의 효과 -/
structure ImpeachmentEffect where
  removal : Bool
  exemptsCivilCriminal : Bool
  deriving DecidableEq, Repr

def art65Effect : ImpeachmentEffect := { removal := true, exemptsCivilCriminal := false }

theorem art65_effect_removal_only : art65Effect.removal = true ∧ art65Effect.exemptsCivilCriminal = false := ⟨rfl, rfl⟩

/-- 제65조 ② 본문 문턱 예시 (재적 300) -/
example : (impeachRule .other).Passes 100 ⟨300, 300, 151⟩ ∧ ¬ (impeachRule .other).Passes 100 ⟨300, 300, 150⟩ := by
  decide

def art65 : Competence :=
  { holder := assembly, modality := .power, what := "탄핵의 소추를 의결", ref := art 65 1 }

/-! # 단위 점검 -/

/-- 이 단위의 권한 데이터 전부 -/
def competences : List Competence :=
  [art40Legislative, art43Ban, art45Immunity, art48Election, art54Budget, art56Supplementary, art57, art58, art59,
    art63, art65] ++ art52Bills ++ art55 ++ art60 ++ art61 ++ art62 ++ art64

theorem competence_refs_exist : competences.all (fun c => Text.refExists c.ref) = true := by decide +kernel

/-- 권한 배분을 적은 조는 분류가 A로 올라간 뒤에도 권한 데이터가 있다 -/
theorem structure_articles_have_competences :
    [40, 43, 45, 48, 52, 55, 56, 58, 59, 60, 61, 62].all (fun a => competences.any (·.ref.art == a)) = true := by
  decide

/-- 이 단위의 위임 값 전부 (텍스트 순서). 제41조 ②, 제50조 ②는 생성기 수정 뒤 위임 자리로 잡힌다. -/
def delegationKeys : List Text.SiteKey :=
  [Text.siteKey seatCount, Text.siteKey electoralMatters, Text.siteKey incompatibleOffices,
    Text.siteKey regularSessionConvening, Text.siteKey closedMinutesPublication, Text.siteKey taxation,
    Text.siteKey auditProcedure, Text.siteKey assemblyRules, Text.siteKey otherImpeachable]

/-- 위임 값의 참조 -/
def delegations : List Ref :=
  [seatCount.ref, electoralMatters.ref, incompatibleOffices.ref, regularSessionConvening.ref,
    closedMinutesPublication.ref, taxation.ref, auditProcedure.ref, assemblyRules.ref, otherImpeachable.ref]

/-- 위임 값이 생성된 위임 자리와 조·항·호·종류까지 하나씩 맞는다 (따라서 조별 개수도 같다) -/
theorem delegations_match_sites : delegationKeys = Text.sitesIn 40 65 := by decide +kernel

/-- 이 단위가 다른 조를 가리키는 참조 -/
def crossRefs : List Ref := [art 49, art 53 4, art 73, art 101, art 104, art 111 4, art 114 2, art 113 1]

theorem cross_refs_exist : (crossRefs ++ [statutoryInstitutionsRef] ++ delegations).all Text.refExists = true := by decide +kernel

/-- 이 단위의 개방적 규범 -/
def openNorms : List OpenNorm := [integrity, nationalInterest, positionAbuse, securityFinding, importantOrg, majorBurden,
  dutyViolation]

#guard openNorms.all (fun n => Text.quotes n.ref n.text)

theorem done_in_workList : done.all (fun a => workList.any (·.1 == a)) = true := by decide
theorem done_complete : done.length = workList.length := by decide

end KoreaConstitution.Ch03Assembly
