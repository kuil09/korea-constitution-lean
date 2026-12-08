import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제3장 국회

작업 단위: 26개조 (증명 13, 구조 12, 술어 1).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch03Assembly

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (40, .structureOnly),
  (41, .provable),
  (42, .provable),
  (43, .structureOnly),
  (44, .provable),
  (45, .structureOnly),
  (46, .predicateOnly),
  (47, .provable),
  (48, .structureOnly),
  (49, .provable),
  (50, .provable),
  (51, .provable),
  (52, .structureOnly),
  (53, .provable),
  (54, .provable),
  (55, .structureOnly),
  (56, .structureOnly),
  (57, .provable),
  (58, .structureOnly),
  (59, .structureOnly),
  (60, .structureOnly),
  (61, .structureOnly),
  (62, .structureOnly),
  (63, .provable),
  (64, .provable),
  (65, .provable)]

theorem workList_matches : workList = Text.classesOfChapter 3 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := []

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
## 제45조 [구조]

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
## 제55조 [구조]

①한 회계연도를 넘어 계속하여 지출할 필요가 있을 때에는 정부는 연한을 정하여 계속비로서 국회의 의결을 얻어야 한다.
②예비비는 총액으로 국회의 의결을 얻어야 한다. 예비비의 지출은 차기국회의 승인을 얻어야 한다.
-/

/-!
## 제56조 [구조]

정부는 예산에 변경을 가할 필요가 있을 때에는 추가경정예산안을 편성하여 국회에 제출할 수 있다.
-/

/-!
## 제57조 [증명]

국회는 정부의 동의 없이 정부가 제출한 지출예산 각항의 금액을 증가하거나 새 비목을 설치할 수 없다.
-/

/-!
## 제58조 [구조]

국채를 모집하거나 예산 외에 국가의 부담이 될 계약을 체결하려 할 때에는 정부는 미리 국회의 의결을 얻어야 한다.
-/

/-!
## 제59조 [구조]

조세의 종목과 세율은 법률로 정한다.
-/

/-!
## 제60조 [구조]

①국회는 상호원조 또는 안전보장에 관한 조약, 중요한 국제조직에 관한 조약, 우호통상항해조약, 주권의 제약에 관한 조약, 강화조약, 국가나 국민에게 중대한 재정적 부담을 지우는 조약 또는 입법사항에 관한 조약의 체결ㆍ비준에 대한 동의권을 가진다.
②국회는 선전포고, 국군의 외국에의 파견 또는 외국군대의 대한민국 영역 안에서의 주류에 대한 동의권을 가진다.
-/

/-!
## 제61조 [구조]

①국회는 국정을 감사하거나 특정한 국정사안에 대하여 조사할 수 있으며, 이에 필요한 서류의 제출 또는 증인의 출석과 증언이나 의견의 진술을 요구할 수 있다.
②국정감사 및 조사에 관한 절차 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제62조 [구조]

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


end KoreaConstitution.Ch03Assembly
