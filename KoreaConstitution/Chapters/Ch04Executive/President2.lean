import KoreaConstitution.Chapters.Ch04Executive.President1
/-!
# 제4장 제1절 대통령 (2): 제72조~제85조
-/
namespace KoreaConstitution.Ch04Executive

open KoreaConstitution

/-! ## 제72조 [증명] 중요정책 국민투표 부의권 -/

/-- 제72조 국민투표에 붙일 수 있는 정책 분야 -/
inductive ReferendumSubject | foreignAffairs | defense | unification | otherNationalSecurity
  deriving DecidableEq, Repr

/-- 제72조 "필요하다고 인정할 때" (대통령의 재량 판단, 개방적) -/
-- REVIEW: #5
def referendumNecessity : OpenNorm :=
  { ref := art 72, name := "필요하다고 인정할 때", text := "필요하다고 인정할 때에는" }
/-- 제72조 "국가안위에 관한 중요정책" -/
-- REVIEW: #5
def nationalSecurityPolicy : OpenNorm :=
  { ref := art 72, name := "국가안위에 관한 중요정책", text := "외교ㆍ국방ㆍ통일 기타 국가안위에 관한 중요정책" }

#guard [referendumNecessity, nationalSecurityPolicy].all (fun n => Text.quotes n.ref n.text)

def art72Powers : List Power := [
  { ref := art 72, holder := .office .president, what := "중요정책을 국민투표에 붙임" }]

/-- 제72조: 부의는 재량이다 -/
theorem art72_discretionary : art72Powers.all (!·.mandatory) = true := by decide

/-- 제72조가 열거한 부의 대상. 조세와 그 밖의 정책은 이 열거에 넣지 않는다. "중요/필요"가 어디를 가리키는지는 개방 규범으로 남긴다. -/
-- REVIEW: #105
inductive PolicyTopic | diplomacy | defense | unification | nationalSecurity | tax | other
  deriving DecidableEq, Repr

/-- Reading: 조세는 외교·국방·통일·국가안위가 아니다. -/
def PolicyTopic.Art72Eligible : PolicyTopic → Bool
  | .diplomacy | .defense | .unification | .nationalSecurity => true
  | .tax | .other => false

theorem art72_tax_not_enumerated : PolicyTopic.Art72Eligible .tax = false := rfl

theorem art72_eligible_iff (t : PolicyTopic) :
    PolicyTopic.Art72Eligible t = true ↔
      t = .diplomacy ∨ t = .defense ∨ t = .unification ∨ t = .nationalSecurity := by
  cases t <;> decide

/-! ## 제73조 [증명] 외교 권한 -/

def art73Powers : List Power := [
  { ref := art 73, holder := .office .president, what := "조약을 체결ㆍ비준" },
  { ref := art 73, holder := .office .president, what := "외교사절을 신임ㆍ접수 또는 파견" },
  { ref := art 73, holder := .office .president, what := "선전포고와 강화" }]

/-- 제73조와 관련된 다른 조문: 국회 동의(제60조 ①②), 국무회의 심의(제89조 2호, 3호) -/
def art73CrossRefs : List Ref := [art 60 1, art 60 2, art 89 0 2, art 89 0 3]

theorem art73_cross_refs_exist : art73CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제74조 [구조] 국군 통수 -/

-- REVIEW: #17
def armedForcesCommandLaw : Delegated Unit :=
  { ref := art 74 1, phrase := .asStatuteProvides, matter := "국군 통수의 방법" }
-- REVIEW: #17
def armedForcesOrganizationLaw : Delegated Unit :=
  { ref := art 74 2, phrase := .byStatute, matter := "국군의 조직과 편성" }

def art74Powers : List Power := [
  { ref := art 74 1, holder := .office .president, what := "헌법과 법률이 정하는 바에 의하여 국군을 통수", modality := .duty }]

/-! ## 제75조 [술어] 대통령령 -/

/-- 제75조 위임명령의 구체성 (포괄위임금지의 근거 문구) -/
-- REVIEW: #5
def specificDelegation : OpenNorm :=
  { ref := art 75, name := "구체적으로 범위를 정하여 위임", text := "법률에서 구체적으로 범위를 정하여 위임받은 사항" }
/-- 제75조 집행명령의 필요성 -/
-- REVIEW: #5
def executionNecessity : OpenNorm :=
  { ref := art 75, name := "법률을 집행하기 위하여 필요한 사항", text := "법률을 집행하기 위하여 필요한 사항" }

#guard [specificDelegation, executionNecessity].all (fun n => Text.quotes n.ref n.text)

-- REVIEW: #17
def presidentialDecreeSite : Delegated Unit :=
  { ref := art 75, phrase := .presidentialDecree, matter := "대통령령 (위임명령·집행명령)" }

/-- 제75조 대통령령의 근거 -/
inductive DecreeBasis
  /-- 법률에서 위임받은 사항 (위임명령) -/
  | delegated
  /-- 법률을 집행하기 위하여 필요한 사항 (집행명령) -/
  | execution
  /-- 근거 없음 -/
  | none
  deriving DecidableEq, Repr

/-- 대통령령 한 건 -/
structure Decree where
  basis : DecreeBasis
  situation : Situation

/-- 제75조: 대통령령이 허용되는가. 근거 종류는 판정 가능하고, 구체성·필요성은 불투명 술어다. -/
def Decree.Permitted (d : Decree) : Prop :=
  match d.basis with
  | .delegated => specificDelegation.Holds d.situation
  | .execution => executionNecessity.Holds d.situation
  | .none => False

/-- 제75조: 법률 근거가 없는 대통령령은 허용되지 않는다. -/
theorem art75_no_basis_not_permitted (d : Decree) (h : d.basis = .none) : ¬ d.Permitted := by
  simp [Decree.Permitted, h]

/-- 제75조: 위임명령은 위임이 구체적일 때만 허용된다 (해석 없이 결론을 낼 수 없다는 것만 확인). -/
theorem art75_delegated_needs_specificity (d : Decree) (h : d.basis = .delegated) (hp : d.Permitted) :
    specificDelegation.Holds d.situation := by
  simp [Decree.Permitted, h] at hp; exact hp

/-! ## 제76조 [구조] 긴급재정경제처분·명령, 긴급명령 -/

/-- 제76조 ① 상황 -/
inductive Crisis
  | internalUnrest   -- 내우
  | externalThreat   -- 외환
  | naturalDisaster  -- 천재
  | calamity         -- 지변
  | financialEconomicCrisis -- 중대한 재정ㆍ경제상의 위기
  /-- 제76조 ② 국가의 안위에 관계되는 중대한 교전상태 -/
  | majorHostilities
  deriving DecidableEq, Repr

/-- 제76조의 조치 종류 -/
inductive EmergencyKind
  /-- ① 긴급재정경제처분 -/
  | financialDisposition
  /-- ① 긴급재정경제명령 (법률의 효력) -/
  | financialOrder
  /-- ② 긴급명령 (법률의 효력) -/
  | emergencyOrder
  deriving DecidableEq, Repr

/-- 조치가 근거하는 항 -/
def EmergencyKind.para : EmergencyKind → Nat
  | .financialDisposition | .financialOrder => 1
  | .emergencyOrder => 2

/-- 법률의 효력을 가지는가 -/
def EmergencyKind.hasStatutoryForce : EmergencyKind → Bool
  | .financialDisposition => false
  | _ => true

/-- 제76조 ①: 이 상황에서 긴급재정경제처분·명령을 할 수 있는가 (판정 가능한 부분) -/
def Crisis.allowsPara1 : Crisis → Bool
  | .majorHostilities => false
  | _ => true

/-- 제76조 ①②의 개방적 요건 -/
-- REVIEW: #5
def urgentNeed1 : OpenNorm :=
  { ref := art 76 1, name := "긴급한 조치가 필요", text := "국가의 안전보장 또는 공공의 안녕질서를 유지하기 위하여 긴급한 조치가 필요하고" }
-- REVIEW: #5
def noTimeToConvene : OpenNorm :=
  { ref := art 76 1, name := "국회의 집회를 기다릴 여유가 없을 때", text := "국회의 집회를 기다릴 여유가 없을 때에 한하여" }
-- REVIEW: #5
def minimalMeasure : OpenNorm :=
  { ref := art 76 1, name := "최소한으로 필요한", text := "최소한으로 필요한 재정ㆍ경제상의 처분" }
-- REVIEW: #5
def urgentNeed2 : OpenNorm :=
  { ref := art 76 2, name := "국가를 보위하기 위하여 긴급한 조치가 필요", text := "국가를 보위하기 위하여 긴급한 조치가 필요하고" }
-- REVIEW: #5
def assemblyCannotConvene : OpenNorm :=
  { ref := art 76 2, name := "국회의 집회가 불가능한 때", text := "국회의 집회가 불가능한 때에 한하여" }
-- REVIEW: #13
def art76Prompt3 : OpenNorm := promptly (art 76 3)
-- REVIEW: #13
def art76Prompt5 : OpenNorm := promptly (art 76 5)

def art76Norms : List OpenNorm :=
  [urgentNeed1, noTimeToConvene, minimalMeasure, urgentNeed2, assemblyCannotConvene, art76Prompt3, art76Prompt5]

#guard art76Norms.all (fun n => Text.quotes n.ref n.text)

/-- 긴급조치 한 건 -/
structure EmergencyMeasure where
  kind : EmergencyKind
  crisis : Crisis
  situation : Situation
  /-- 발한 날 -/
  issued : Date
  /-- 제76조 ③ 국회 승인 결과: none 이면 아직 결정 없음, some (true, t) 승인, some (false, t) 승인 거부 -/
  approval : Option (Bool × Date)

/-- 제76조 ①②: 조치가 허용되는가. 상황 종류는 판정 가능하고, 나머지는 불투명 술어다. -/
def EmergencyMeasure.Permitted (m : EmergencyMeasure) : Prop :=
  match m.kind with
  | .financialDisposition | .financialOrder =>
      m.crisis.allowsPara1 = true ∧ urgentNeed1.Holds m.situation ∧ noTimeToConvene.Holds m.situation
        ∧ minimalMeasure.Holds m.situation
  | .emergencyOrder =>
      m.crisis = .majorHostilities ∧ urgentNeed2.Holds m.situation ∧ assemblyCannotConvene.Holds m.situation

/-- 제76조 ②: 긴급명령은 중대한 교전상태에서만 발할 수 있다. -/
theorem art76_emergency_order_needs_hostilities (m : EmergencyMeasure) (hk : m.kind = .emergencyOrder)
    (hp : m.Permitted) : m.crisis = .majorHostilities := by
  simp [EmergencyMeasure.Permitted, hk] at hp; exact hp.1

/-- 제76조 ①: 교전상태는 제1항(재정ㆍ경제) 조치의 근거가 아니다. -/
theorem art76_para1_not_for_hostilities (m : EmergencyMeasure) (hk : m.kind.para = 1)
    (hc : m.crisis = .majorHostilities) : ¬ m.Permitted := by
  cases m with
  | mk kind crisis situation issued approval =>
    cases kind <;> simp_all [EmergencyMeasure.Permitted, EmergencyKind.para, Crisis.allowsPara1]

/-- 제76조 ②: 긴급명령은 처분이 아니라 법률의 효력을 가지는 명령뿐이다. -/
theorem art76_para2_only_orders (k : EmergencyKind) (h : k.para = 2) : k.hasStatutoryForce = true := by
  cases k <;> simp_all [EmergencyKind.para, EmergencyKind.hasStatutoryForce]

/-- 제76조 ③④: 날짜 t 에 조치가 효력이 있는가.
    Reading: 승인을 얻지 못한 때 "그때부터" 효력 상실 (소급하지 않음). 결정 전에는 효력이 있다. -/
-- REVIEW: #66
def EmergencyMeasure.EffectiveAt (m : EmergencyMeasure) (t : Date) : Prop :=
  m.issued ≤ t ∧ match m.approval with
    | some (false, r) => t < r
    | _ => True

/-- 제76조 ④: 승인을 얻지 못하면 그때부터 효력을 잃는다. -/
theorem art76_rejected_loses_effect (m : EmergencyMeasure) (r t : Date) (h : m.approval = some (false, r))
    (ht : r ≤ t) : ¬ m.EffectiveAt t := by
  simp only [EmergencyMeasure.EffectiveAt, h]
  intro ⟨_, hlt⟩
  exact absurd ht (Nat.not_le_of_lt hlt)

/-- 제76조 ④: 승인 거부는 소급하지 않는다. 거부 전의 효력은 그대로다. -/
theorem art76_rejection_not_retroactive (m : EmergencyMeasure) (r t : Date) (h : m.approval = some (false, r))
    (hi : m.issued ≤ t) (ht : t < r) : m.EffectiveAt t := by
  simp only [EmergencyMeasure.EffectiveAt, h]; exact ⟨hi, ht⟩

/-- 제76조 ④ 후단: 명령으로 개정·폐지된 법률이 날짜 t 에 효력이 있는가. 명령이 효력이 있는 동안만 밀려난다. -/
def SupersededLawInForce (m : EmergencyMeasure) (t : Date) : Prop := ¬ m.EffectiveAt t

/-- 제76조 ④ 후단: 명령이 승인을 얻지 못한 때부터 그 법률은 당연히 효력을 회복한다. -/
theorem art76_law_revives (m : EmergencyMeasure) (r t : Date) (h : m.approval = some (false, r))
    (ht : r ≤ t) : SupersededLawInForce m t := art76_rejected_loses_effect m r t h ht

def art76Powers : List Power := [
  { ref := art 76 1, holder := .office .president, what := "긴급재정경제처분 또는 법률의 효력을 가지는 명령" },
  { ref := art 76 2, holder := .office .president, what := "법률의 효력을 가지는 긴급명령" },
  { ref := art 76 3, holder := .office .president, what := "지체없이 국회에 보고하여 승인을 얻음",
    consentOf := some (.organ .nationalAssembly), modality := .duty },
  { ref := art 76 5, holder := .office .president, what := "제3항과 제4항의 사유를 지체없이 공포", modality := .duty }]

/-- 제76조 관련 조문: 국무회의 심의(제89조 5호) -/
def art76CrossRefs : List Ref := [art 89 0 5]
theorem art76_cross_refs_exist : art76CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제77조 [증명] 계엄 -/

/-- 제77조 ② 계엄의 종류 -/
inductive MartialLawKind
  | extraordinary -- 비상계엄
  | precautionary -- 경비계엄
  deriving DecidableEq, Repr

/-- 제77조 ① 선포 상황 -/
inductive MartialLawOccasion | war | incident | equivalentEmergency
  deriving DecidableEq, Repr

/-- 제77조 ③ 특별한 조치를 할 수 있는 영역 -/
inductive MeasureArea
  | warrant | speech | press | assembly | association
  | governmentPowers | courtPowers
  /-- 헌법이 열거하지 않은 영역 -/
  | other (what : String)
  deriving DecidableEq, Repr

def MeasureArea.Listed : MeasureArea → Bool
  | .other _ => false
  | _ => true

-- REVIEW: #17
def martialLawProcedureLaw : Delegated Unit :=
  { ref := art 77 1, phrase := .asStatuteProvides, matter := "계엄 선포의 요건과 절차" }

/-- 제77조 ③: 법률이 정하는 특별조치 영역. 헌법 조건: 열거된 영역만. -/
-- REVIEW: #17
def specialMeasuresLaw : Delegated (List MeasureArea) :=
  { ref := art 77 3, phrase := .asStatuteProvides, matter := "비상계엄하 특별한 조치",
    constraint := fun l => l.all MeasureArea.Listed = true }

/-- 제77조 ①의 개방적 요건 -/
-- REVIEW: #5
def militaryNecessity : OpenNorm :=
  { ref := art 77 1, name := "병력으로써 군사상의 필요에 응하거나 공공의 안녕질서를 유지할 필요",
    text := "병력으로써 군사상의 필요에 응하거나 공공의 안녕질서를 유지할 필요가 있을 때" }
-- REVIEW: #13
def art77Prompt4 : OpenNorm := promptly (art 77 4)

#guard [militaryNecessity, art77Prompt4].all (fun n => Text.quotes n.ref n.text)

/-- 제77조 ③: 계엄의 종류와 법률에 따라 영역 a 에 특별한 조치를 할 수 있는가 -/
def SpecialMeasureAllowed (s : Statute specialMeasuresLaw) (k : MartialLawKind) (a : MeasureArea) : Prop :=
  k = .extraordinary ∧ a ∈ s.value

instance (s : Statute specialMeasuresLaw) (k : MartialLawKind) (a : MeasureArea) :
    Decidable (SpecialMeasureAllowed s k a) := inferInstanceAs (Decidable (_ ∧ _))

/-- 제77조 ③: 경비계엄에서는 어떤 법률로도 특별한 조치를 할 수 없다. -/
theorem art77_no_special_measures_under_precautionary (s : Statute specialMeasuresLaw) (a : MeasureArea) :
    ¬ SpecialMeasureAllowed s .precautionary a := by
  intro h; exact MartialLawKind.noConfusion h.1

/-- 제77조 ③: 헌법 조건을 지키는 법률이라면 특별조치는 열거된 영역에만 미친다. -/
theorem art77_special_measures_listed (s : Statute specialMeasuresLaw) (hs : s.Respects)
    (k : MartialLawKind) (a : MeasureArea) (h : SpecialMeasureAllowed s k a) : a.Listed = true := by
  have hall : s.value.all MeasureArea.Listed = true := hs
  rw [List.all_eq_true] at hall
  exact hall a h.2

/-- 제77조 ⑤ 계엄 해제 요구: 재적 과반수 찬성, 출석 요건 없음 -/
-- REVIEW: #67
def martialLawLiftQuorum : Quorum :=
  { attendance := none, approval := .majority, base := .seated, ref := art 77 5 }

theorem martialLawLiftQuorum_passes (v : Vote) : martialLawLiftQuorum.Passes v ↔ Majority v.yes v.seated := by
  simp [martialLawLiftQuorum, Quorum.Passes, Base.of]

example : martialLawLiftQuorum.Passes ⟨300, 151, 151⟩ ∧ ¬ martialLawLiftQuorum.Passes ⟨300, 300, 150⟩ := by decide
example : martialLawLiftQuorum.Passes ⟨299, 150, 150⟩ ∧ ¬ martialLawLiftQuorum.Passes ⟨299, 299, 149⟩ := by decide

/-- 계엄 한 건 -/
structure MartialLaw where
  kind : MartialLawKind
  occasion : MartialLawOccasion
  declared : Date
  /-- 국회에 통고한 날 (없으면 none) -/
  notified : Option Date
  /-- 국회의 해제 요구 표결 (없으면 none) -/
  liftVote : Option Vote
  /-- 대통령이 해제했는가 -/
  lifted : Bool

/-- 제77조 ⑤: 해제 의무가 생겼는가 -/
def MartialLaw.MustLift (m : MartialLaw) : Prop :=
  match m.liftVote with
  | some v => martialLawLiftQuorum.Passes v
  | none => False

/-- 제77조 ④⑤ 중 판정 가능한 부분을 지켰는가: 통고했고, 해제 의무가 있으면 해제했다. -/
def MartialLaw.Compliant (m : MartialLaw) : Prop :=
  m.notified.isSome ∧ (m.MustLift → m.lifted = true)

/-- 제77조 ⑤: 재적 과반수가 해제를 요구하면 대통령은 해제해야 한다 (재량 없음). -/
theorem art77_must_lift (m : MartialLaw) (v : Vote) (hv : m.liftVote = some v) (h : Majority v.yes v.seated)
    (hc : m.Compliant) : m.lifted = true := by
  apply hc.2
  simp only [MartialLaw.MustLift, hv]
  exact (martialLawLiftQuorum_passes v).2 h

/-- 제77조 ⑤: 해제 요구는 출석 수와 무관하다. 찬성이 재적 과반수면 출석 정족수 없이도 성립한다. -/
theorem art77_lift_independent_of_attendance (v : Vote) (p : Nat) :
    martialLawLiftQuorum.Passes v ↔ martialLawLiftQuorum.Passes { v with present := p } := by
  simp [martialLawLiftQuorum_passes]

/-- 제77조 ⑤: 해제 요구는 계엄 종류와 무관하다 (비상계엄·경비계엄 모두). -/
theorem art77_lift_any_kind (m : MartialLaw) (k : MartialLawKind) :
    m.MustLift ↔ ({ m with kind := k } : MartialLaw).MustLift := Iff.rfl

/-- 제77조 ④: 통고하지 않은 계엄은 이 조를 지키지 못한다. -/
theorem art77_must_notify (m : MartialLaw) (h : m.notified = none) : ¬ m.Compliant := by
  intro hc; have := hc.1; rw [h] at this; exact Bool.noConfusion this

/-- 제77조 ⑤: 해제 요구 정족수는 제65조 ② 대통령 탄핵소추 의결(재적 3분의 2)보다 낮다:
    재적 3분의 2 이상 찬성이면 해제 요구도 성립한다 (재적 > 0). -/
theorem art77_lift_weaker_than_two_thirds (v : Vote) (hs : 0 < v.seated) (h : TwoThirds v.yes v.seated) :
    martialLawLiftQuorum.Passes v :=
  (martialLawLiftQuorum_passes v).2 (twoThirds_majority hs h)

def art77Powers : List Power := [
  { ref := art 77 1, holder := .office .president, what := "법률이 정하는 바에 의하여 계엄 선포" },
  { ref := art 77 4, holder := .office .president, what := "지체없이 국회에 통고", modality := .duty },
  { ref := art 77 5, holder := .organ .nationalAssembly, what := "재적의원 과반수의 찬성으로 계엄 해제 요구" },
  { ref := art 77 5, holder := .office .president, what := "해제 요구가 있으면 해제", modality := .duty }]

def art77CrossRefs : List Ref := [art 89 0 5, art 65 2]
theorem art77_cross_refs_exist : art77CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제78조 [구조] 공무원 임면 -/

-- REVIEW: #17
def appointmentLaw : Delegated Unit :=
  { ref := art 78, phrase := .asStatuteProvides, matter := "공무원 임면" }

def art78Powers : List Power := [
  { ref := art 78, holder := .office .president, what := "헌법과 법률이 정하는 바에 의하여 공무원을 임면" }]

/-! ## 제79조 [증명] 사면 -/

/-- 제79조 ① 사면의 종류 -/
inductive ClemencyKind | generalAmnesty | specialPardon | commutation | restoration
  deriving DecidableEq, Repr

-- REVIEW: #17
def clemencyGrantLaw : Delegated Unit :=
  { ref := art 79 1, phrase := .asStatuteProvides, matter := "사면ㆍ감형 또는 복권을 명하는 방법" }
-- REVIEW: #17
def clemencyMattersLaw : Delegated Unit :=
  { ref := art 79 3, phrase := .byStatute, matter := "사면ㆍ감형 및 복권에 관한 사항" }

/-- 제79조 ②: 국회 동의가 필요한 종류 -/
def ClemencyKind.needsAssemblyConsent : ClemencyKind → Bool
  | .generalAmnesty => true
  | _ => false

/-- 사면 한 건이 제79조 ②를 지키는가 -/
def ClemencyOk (k : ClemencyKind) (assemblyConsented : Bool) : Prop :=
  k.needsAssemblyConsent = true → assemblyConsented = true

instance (k : ClemencyKind) (b : Bool) : Decidable (ClemencyOk k b) := inferInstanceAs (Decidable (_ → _))

/-- 제79조 ②: 국회 동의 없는 일반사면은 허용되지 않는다. -/
theorem art79_general_amnesty_needs_consent : ¬ ClemencyOk .generalAmnesty false := by decide

/-- 제79조 ②: 특별사면·감형·복권은 이 조로는 국회 동의를 요하지 않는다. -/
theorem art79_others_no_consent (k : ClemencyKind) (h : k ≠ .generalAmnesty) : ClemencyOk k false := by
  cases k <;> simp_all [ClemencyOk, ClemencyKind.needsAssemblyConsent]

def art79Powers : List Power := [
  { ref := art 79 1, holder := .office .president, what := "법률이 정하는 바에 의하여 사면ㆍ감형 또는 복권" },
  { ref := art 79 2, holder := .office .president, what := "일반사면", consentOf := some (.organ .nationalAssembly) }]

def art79CrossRefs : List Ref := [art 89 0 9]
theorem art79_cross_refs_exist : art79CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제80조 [구조] 영전 수여 -/

-- REVIEW: #17
def honorsLaw : Delegated Unit :=
  { ref := art 80, phrase := .asStatuteProvides, matter := "훈장 기타의 영전 수여" }

def art80Powers : List Power := [
  { ref := art 80, holder := .office .president, what := "법률이 정하는 바에 의하여 훈장 기타의 영전을 수여" }]

/-- 관련 조문: 영전에 특권 없음(제11조 ③), 국무회의 심의(제89조 8호) -/
def art80CrossRefs : List Ref := [art 11 3, art 89 0 8]
theorem art80_cross_refs_exist : art80CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제81조 [구조] 국회 출석·발언 -/

/-- 제81조 의견 표시 방법 -/
inductive AddressMode | attendAndSpeak | letter
  deriving DecidableEq, Repr

def art81Powers : List Power := [
  { ref := art 81, holder := .office .president, what := "국회에 출석하여 발언" },
  { ref := art 81, holder := .office .president, what := "서한으로 의견을 표시" }]

theorem art81_discretionary : art81Powers.all (!·.mandatory) = true := by decide

/-! ## 제82조 [증명] 문서주의와 부서 -/

/-- 대통령의 국법상 행위 한 건 -/
structure StateAct where
  military : Bool
  inWriting : Bool
  signedByPM : Bool
  signedByMinister : Bool
  deriving DecidableEq, Repr

/-- 제82조: 문서로 하고, 국무총리와 관계 국무위원이 부서한다. -/
def StateAct.FormOk (a : StateAct) : Prop := a.inWriting = true ∧ a.signedByPM = true ∧ a.signedByMinister = true

instance (a : StateAct) : Decidable a.FormOk := inferInstanceAs (Decidable (_ ∧ _))

/-- 제82조 후단 "군사에 관한 것도 또한 같다": 형식 요건은 군사 행위인지와 무관하다. -/
theorem art82_military_same (a : StateAct) : a.FormOk ↔ ({ a with military := !a.military } : StateAct).FormOk :=
  Iff.rfl

/-- 제82조: 국무총리 부서가 빠지면 형식 요건을 채우지 못한다. -/
theorem art82_needs_pm (a : StateAct) (h : a.signedByPM = false) : ¬ a.FormOk := by
  intro hf; rw [hf.2.1] at h; exact Bool.noConfusion h

/-- 제82조: 구두 행위는 형식 요건을 채우지 못한다. -/
theorem art82_needs_writing (a : StateAct) (h : a.inWriting = false) : ¬ a.FormOk := by
  intro hf; rw [hf.1] at h; exact Bool.noConfusion h

def art82Powers : List Power := [
  { ref := art 82, holder := .office .president, what := "국법상 행위를 문서로써 함", modality := .duty },
  { ref := art 82, holder := .office .primeMinister, what := "부서", modality := .duty },
  { ref := art 82, holder := .office .stateCouncilMember, what := "관계 국무위원으로서 부서", modality := .duty }]

/-! ## 제83조 [증명] 겸직 금지 -/

/-- 대통령이 겸할지 따질 직 -/
inductive Post
  | office (o : Office)
  /-- 법률이 정하는 공사의 직 -/
  | statutory (name : String)
  deriving DecidableEq, Repr

/-- 제83조: 법률이 겸직 금지 대상으로 정하는 공사의 직 -/
-- REVIEW: #17
def incompatiblePostsLaw : Delegated (List String) :=
  { ref := art 83, phrase := .statuteDefined, matter := "대통령이 겸할 수 없는 공사의 직" }

/-- 제83조: 대통령이 겸할 수 없는 직인가 -/
def IncompatibleWithPresidency (s : Statute incompatiblePostsLaw) : Post → Prop
  | .office o => o = .primeMinister ∨ o = .stateCouncilMember ∨ o = .ministryHead
  | .statutory n => n ∈ s.value

/-- 제83조: 어떤 법률이 오더라도 대통령은 국무총리를 겸할 수 없다. -/
theorem art83_not_prime_minister (s : Statute incompatiblePostsLaw) :
    IncompatibleWithPresidency s (.office .primeMinister) := Or.inl rfl

/-- 제83조: 행정각부의 장도 마찬가지 -/
theorem art83_not_ministry_head (s : Statute incompatiblePostsLaw) :
    IncompatibleWithPresidency s (.office .ministryHead) := Or.inr (Or.inr rfl)

/-! ## 제84조 [증명] 형사상 특권 -/

/-- 제84조 죄의 구분 -/
inductive Offense
  | insurrection    -- 내란
  | foreignAggression -- 외환
  | other
  deriving DecidableEq, Repr

/-- 제84조 예외: 내란 또는 외환의 죄 -/
def Offense.excepted : Offense → Bool
  | .insurrection | .foreignAggression => true
  | .other => false

/-- 제84조: 대통령을 소추할 수 있는가 (이 조가 막는지만 본다).
    Reading: "재직 중"만 막는다. 퇴임 후 소추와 공소시효는 이 조가 정하지 않는다. -/
-- REVIEW: #68
def ProsecutionPermitted (inOffice : Bool) (o : Offense) : Prop := inOffice = false ∨ o.excepted = true

instance (b : Bool) (o : Offense) : Decidable (ProsecutionPermitted b o) := inferInstanceAs (Decidable (_ ∨ _))

/-- 제84조: 재직 중 내란·외환 외의 죄로는 소추할 수 없다. -/
theorem art84_immunity_in_office : ¬ ProsecutionPermitted true .other := by decide

/-- 제84조: 내란·외환의 죄는 재직 중에도 소추할 수 있다. -/
theorem art84_insurrection_exception (o : Offense) (h : o ≠ .other) : ProsecutionPermitted true o := by
  cases o <;> simp_all [ProsecutionPermitted, Offense.excepted]

/-- 제84조: 퇴임 후에는 이 조가 소추를 막지 않는다. -/
theorem art84_after_tenure (o : Offense) : ProsecutionPermitted false o := Or.inl rfl

/-- 제84조: 재직 중 소추 가능 ↔ 예외 죄 -/
theorem art84_in_office_iff (o : Offense) : ProsecutionPermitted true o ↔ o.excepted = true := by
  simp [ProsecutionPermitted]

/-! ## 제85조 [구조] 전직대통령 -/

-- REVIEW: #17
def formerPresidentLaw : Delegated Unit :=
  { ref := art 85, phrase := .byStatute, matter := "전직대통령의 신분과 예우" }

/-- 제85조의 대상 -/
def art85Subject : Actor := .office .formerPresident

end KoreaConstitution.Ch04Executive
