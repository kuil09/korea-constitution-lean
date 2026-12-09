import KoreaConstitution.Chapters.Ch04Executive.President2
/-!
# 제4장 제2절 행정부: 제86조~제100조
-/
namespace KoreaConstitution.Ch04Executive

open KoreaConstitution

/-! ## 제86조 [증명] 국무총리 -/

def art86Powers : List Power := [
  { ref := art 86 1, holder := .office .president, what := "국무총리 임명", consentOf := some (.organ .nationalAssembly) },
  { ref := art 86 2, holder := .office .primeMinister, what := "대통령을 보좌", modality := .duty },
  { ref := art 86 2, holder := .office .primeMinister, what := "대통령의 명을 받아 행정각부를 통할", modality := .duty }]

/-- 국무총리 임명 한 건 -/
structure PMAppointment where
  assemblyConsent : Bool
  status : MilitaryStatus
  deriving DecidableEq, Repr

/-- 제86조 ①③: 국회 동의가 있고 현역 군인이 아닐 것 -/
def PMAppointment.Valid (a : PMAppointment) : Prop := a.assemblyConsent = true ∧ a.status.Appointable = true

instance (a : PMAppointment) : Decidable a.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- 제86조 ③: 현역 군인은 국회 동의가 있어도 국무총리로 임명될 수 없다. -/
theorem art86_no_active_duty (c : Bool) : ¬ (PMAppointment.mk c .activeDuty).Valid := by
  cases c <;> decide

/-- 제86조 ①: 국회 동의 없이는 임명할 수 없다. -/
theorem art86_needs_consent (s : MilitaryStatus) : ¬ (PMAppointment.mk false s).Valid := by
  cases s <;> decide

example : (PMAppointment.mk true .discharged).Valid := by decide

/-! ## 제87조 [증명] 국무위원 -/

def art87Powers : List Power := [
  { ref := art 87 1, holder := .office .president, what := "국무위원 임명", onProposalOf := some (.office .primeMinister) },
  { ref := art 87 2, holder := .office .stateCouncilMember, what := "국정에 관하여 대통령을 보좌", modality := .duty },
  { ref := art 87 2, holder := .office .stateCouncilMember, what := "국무회의의 구성원으로서 국정을 심의", modality := .duty },
  { ref := art 87 3, holder := .office .primeMinister, what := "국무위원의 해임을 대통령에게 건의" }]

/-- 국무위원 임명 한 건 -/
structure MinisterAppointment where
  proposedByPM : Bool
  status : MilitaryStatus
  deriving DecidableEq, Repr

/-- 제87조 ①④ -/
def MinisterAppointment.Valid (a : MinisterAppointment) : Prop := a.proposedByPM = true ∧ a.status.Appointable = true

instance (a : MinisterAppointment) : Decidable a.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- 제87조 ④: 현역 군인은 국무위원으로 임명될 수 없다. -/
theorem art87_no_active_duty (p : Bool) : ¬ (MinisterAppointment.mk p .activeDuty).Valid := by
  cases p <;> decide

/-- 제87조 ①: 국무총리 제청 없이는 임명할 수 없다. -/
theorem art87_needs_proposal (s : MilitaryStatus) : ¬ (MinisterAppointment.mk false s).Valid := by
  cases s <;> decide

/-- 제87조 ③: 해임 건의는 국무총리의 재량이다. 해임 자체는 대통령의 결정으로 남는다. -/
theorem art87_dismissal_recommendation_discretionary :
    (art87Powers.filter (·.ref == art 87 3)).all (!·.mandatory) = true := by decide

/-! ## 제88조 [증명] 국무회의 구성 -/

/-- 제88조 ② 국무위원 수 하한: 15인 이상 -/
def councilMinMembers : Threshold := .atLeast 15
/-- 제88조 ② 국무위원 수 상한: 30인 이하 -/
def councilMaxMembers : Nat := 30

/-- 제88조 ②: 국무위원 수 n 이 범위 안인가 -/
def CouncilSizeOk (n : Nat) : Prop := councilMinMembers.Holds n 0 ∧ n ≤ councilMaxMembers

instance (n : Nat) : Decidable (CouncilSizeOk n) := inferInstanceAs (Decidable (_ ∧ _))

theorem councilSize_passes (n : Nat) : CouncilSizeOk n ↔ 15 ≤ n ∧ n ≤ 30 := by
  simp [CouncilSizeOk, councilMinMembers, councilMaxMembers]

example : CouncilSizeOk 15 ∧ CouncilSizeOk 30 ∧ ¬ CouncilSizeOk 14 ∧ ¬ CouncilSizeOk 31 := by decide

/-- 제88조 ②: 국무회의 전체 인원 (대통령 + 국무총리 + 국무위원) -/
def councilTotal (ministers : Nat) : Nat := ministers + 2

/-- 제88조 ②: 국무회의는 17인 이상 32인 이하로 구성된다. -/
theorem art88_total_size (n : Nat) (h : CouncilSizeOk n) : 17 ≤ councilTotal n ∧ councilTotal n ≤ 32 := by
  rw [councilSize_passes] at h; simp only [councilTotal]; omega

/-- 제88조 ②: 국무위원 범위는 공집합이 아니다 (하한 ≤ 상한) -/
theorem art88_range_nonempty : ∃ n, CouncilSizeOk n := ⟨15, by decide⟩

/-- 제88조 ③ 의장·부의장 -/
def councilChair : Office := .president
def councilViceChair : Office := .primeMinister

/-- 제88조 ③: 의장과 부의장은 다른 직위다. -/
theorem art88_chair_ne_vice : councilChair ≠ councilViceChair := by decide

/-- 제88조 ① 국무회의의 기능 -/
def art88Powers : List Power := [
  { ref := art 88 1, holder := .organ .stateCouncil, what := "정부의 권한에 속하는 중요한 정책을 심의", modality := .duty },
  { ref := art 88 3, holder := .office .president, what := "국무회의 의장", modality := .duty },
  { ref := art 88 3, holder := .office .primeMinister, what := "국무회의 부의장", modality := .duty }]

/-- 제88조 ①: 국무회의는 심의 기관이다. 의결 기관이라는 문언은 없다. -/
theorem art88_deliberative : (art88Powers.head?.map (·.act)) = some "정부의 권한에 속하는 중요한 정책을 심의" := rfl

/-! ## 제89조 [증명] 국무회의 심의 사항 -/

/-- 제89조 1~17호 -/
inductive DeliberationMatter
  | basicPlans            -- 1 국정의 기본계획과 정부의 일반정책
  | foreignPolicy         -- 2 선전ㆍ강화 기타 중요한 대외정책
  | draftLegislation      -- 3 헌법개정안ㆍ국민투표안ㆍ조약안ㆍ법률안 및 대통령령안
  | finance               -- 4 예산안ㆍ결산ㆍ국유재산처분의 기본계획ㆍ국가의 부담이 될 계약 기타 재정
  | emergencyPowers       -- 5 긴급명령ㆍ긴급재정경제처분 및 명령 또는 계엄과 그 해제
  | military              -- 6 군사에 관한 중요사항
  | extraordinarySession  -- 7 국회의 임시회 집회의 요구
  | honors                -- 8 영전수여
  | clemency              -- 9 사면ㆍ감형과 복권
  | ministryJurisdiction  -- 10 행정각부간의 권한의 획정
  | delegationPlan        -- 11 정부 안의 권한의 위임 또는 배정에 관한 기본계획
  | evaluation            -- 12 국정처리상황의 평가ㆍ분석
  | ministryPolicy        -- 13 행정각부의 중요한 정책의 수립과 조정
  | partyDissolution      -- 14 정당해산의 제소
  | petitions             -- 15 정부의 정책에 관계되는 청원의 심사
  | keyAppointments       -- 16 검찰총장 등 임명
  | submitted             -- 17 기타 대통령ㆍ국무총리 또는 국무위원이 제출한 사항
  deriving DecidableEq, Repr

def DeliberationMatter.item : DeliberationMatter → Nat
  | .basicPlans => 1 | .foreignPolicy => 2 | .draftLegislation => 3 | .finance => 4
  | .emergencyPowers => 5 | .military => 6 | .extraordinarySession => 7 | .honors => 8
  | .clemency => 9 | .ministryJurisdiction => 10 | .delegationPlan => 11 | .evaluation => 12
  | .ministryPolicy => 13 | .partyDissolution => 14 | .petitions => 15 | .keyAppointments => 16
  | .submitted => 17

def DeliberationMatter.ref (m : DeliberationMatter) : Ref := art 89 0 m.item

def allMatters : List DeliberationMatter :=
  [.basicPlans, .foreignPolicy, .draftLegislation, .finance, .emergencyPowers, .military,
   .extraordinarySession, .honors, .clemency, .ministryJurisdiction, .delegationPlan, .evaluation,
   .ministryPolicy, .partyDissolution, .petitions, .keyAppointments, .submitted]

/-- 제89조: 심의 사항은 17호이고 호 번호는 1부터 17까지 빠짐없이 차례대로다. -/
theorem art89_items_complete : allMatters.map (·.item) = List.range' 1 17 := by decide

/-- 제89조: 모든 호 참조가 원문의 호를 가리킨다. -/
theorem art89_refs_exist : allMatters.all (fun m => Text.refExists m.ref) = true := by decide +kernel

/-- 제89조: 원문의 호 수와 같다 -/
theorem art89_item_count_matches :
    ((Text.article? 89).map (fun a => (a.paragraphs.map (·.items.length)).sum)) = some allMatters.length := by
  decide +kernel

/-- 제89조 3호 "대통령령안": 국무회의 심의의 대상일 뿐 무엇을 대통령령에 맡기는 자리가 아니다.
    텍스트 계층은 이 자리를 위임이 아닌 언급(reference)으로 분류한다. -/
def decreeDraftRef : Ref := art 89 0 3

theorem art89_3_decree_draft_not_delegation :
    Text.statuteMentions.any (fun m => m.article == 89 && m.item == 3 && m.phrase == "대통령령안") = true ∧
    (Text.sitesOf .main 89).all (·.item != 3) = true := by decide +kernel
/-- 제89조 16호: 법률이 정한 공무원과 국영기업체관리자 -/
-- REVIEW: #17
def keyAppointmentsLaw : Delegated (List String) :=
  { ref := art 89 0 16, phrase := .statuteDefined, matter := "국무회의 심의를 거쳐 임명할 공무원" }

/-- 대통령·정부의 행위 중 이 장에서 다룬 것 -/
inductive GovAct
  | declareWar | makePeace           -- 제73조
  | proposeAmendment                  -- 제128조 ①
  | submitBill                        -- 제52조
  | issueDecree                       -- 제75조
  | submitBudget                      -- 제54조
  | emergencyMeasure (k : EmergencyKind) -- 제76조
  | declareMartialLaw | liftMartialLaw -- 제77조
  | requestExtraordinarySession       -- 제47조
  | grantHonor                        -- 제80조
  | grantClemency (k : ClemencyKind)  -- 제79조
  | fileDissolution                   -- 제8조 ④
  | appointProsecutorGeneral | appointJointChiefsChair | appointServiceChief
  | appointNationalUniversityPresident | appointAmbassador -- 제89조 16호
  | appointStatutoryOfficial (s : Statute keyAppointmentsLaw) (name : String)
  /-- 심의 사항에 해당하지 않는 행위 (제89조 17호로 제출되지 않은 경우) -/
  | routine
  /-- 개별 사항으로 제출된 행위 -/
  | submittedMatter

/-- 행위가 해당하는 제89조 호 -/
def GovAct.matter : GovAct → Option DeliberationMatter
  | .declareWar | .makePeace => some .foreignPolicy
  | .proposeAmendment | .submitBill | .issueDecree => some .draftLegislation
  | .submitBudget => some .finance
  | .emergencyMeasure _ | .declareMartialLaw | .liftMartialLaw => some .emergencyPowers
  | .requestExtraordinarySession => some .extraordinarySession
  | .grantHonor => some .honors
  | .grantClemency _ => some .clemency
  | .fileDissolution => some .partyDissolution
  | .appointProsecutorGeneral | .appointJointChiefsChair | .appointServiceChief
  | .appointNationalUniversityPresident | .appointAmbassador => some .keyAppointments
  | .appointStatutoryOfficial s n => if n ∈ s.value then some .keyAppointments else none
  | .routine => none
  | .submittedMatter => some .submitted

/-- 제89조: 절차가 지켜졌는가 (심의 사항이면 심의를 거쳤다) -/
def ProcedureOk (a : GovAct) (deliberated : Bool) : Prop := a.matter.isSome = true → deliberated = true

/-- 제89조 5호: 국무회의 심의 없이 계엄을 선포하면 절차 위반이다. -/
theorem art89_martial_law_needs_deliberation : ¬ ProcedureOk .declareMartialLaw false := by
  simp [ProcedureOk, GovAct.matter]

/-- 제89조 5호: 계엄 해제도 심의 사항이다. -/
theorem art89_lifting_needs_deliberation : ¬ ProcedureOk .liftMartialLaw false := by
  simp [ProcedureOk, GovAct.matter]

/-- 제89조 5호: 모든 긴급조치(제76조)는 심의를 거쳐야 한다. -/
theorem art89_emergency_needs_deliberation (k : EmergencyKind) : ¬ ProcedureOk (.emergencyMeasure k) false := by
  simp [ProcedureOk, GovAct.matter]

/-- 제89조 9호: 사면은 종류를 가리지 않고 심의를 거친다 (일반사면은 국회 동의도 따로 필요, 제79조 ②). -/
theorem art89_clemency_needs_deliberation (k : ClemencyKind) : ¬ ProcedureOk (.grantClemency k) false := by
  simp [ProcedureOk, GovAct.matter]

/-- 제89조 16호: 어떤 법률이 오더라도, 법률이 정한 공무원의 임명은 심의를 거친다. -/
theorem art89_statutory_appointment (s : Statute keyAppointmentsLaw) (n : String) (h : n ∈ s.value) :
    ¬ ProcedureOk (.appointStatutoryOfficial s n) false := by
  simp [ProcedureOk, GovAct.matter, h]

/-- 심의를 거쳤으면 언제나 절차 요건을 채운다. -/
theorem art89_deliberated_ok (a : GovAct) : ProcedureOk a true := fun _ => rfl

/-- 제89조 관련 조문: 제8조 ④ 정당해산 제소, 제47조 ① 임시회, 제128조 ① 개정 발의, 제76조, 제77조, 제79조, 제80조 -/
def art89CrossRefs : List Ref := [art 8 4, art 47 1, art 128 1, art 76, art 77, art 79, art 80, art 26 1]
theorem art89_cross_refs_exist : art89CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제90조~제93조 자문회의. 제90조·제91조는 의장·순서가 증명되고, 제92조·제93조는 설치가 임의이고 조직이 법률에 맡겨져 구조로 남는다. -/

/-- 자문회의 하나 -/
structure AdvisoryCouncil where
  organ : Organ
  ref : Ref
  /-- "둔다"면 true, "둘 수 있다"면 false -/
  mandatory : Bool
  /-- 자문 대상 -/
  topic : String
  /-- 의장·주재자 (조문에 있으면) -/
  chair : Option Actor
  deriving DecidableEq, Repr

def elderCouncil : AdvisoryCouncil :=
  { organ := .nationalElderAdvisory, ref := art 90 1, mandatory := false,
    topic := "국정의 중요한 사항", chair := some (.office .immediatePastPresident) }
def securityCouncil : AdvisoryCouncil :=
  { organ := .nationalSecurityCouncil, ref := art 91 1, mandatory := true,
    topic := "국가안전보장에 관련되는 대외정책ㆍ군사정책과 국내정책의 수립", chair := some (.office .president) }
def unificationCouncil : AdvisoryCouncil :=
  { organ := .unificationAdvisory, ref := art 92 1, mandatory := false,
    topic := "평화통일정책의 수립", chair := none }
def economicCouncil : AdvisoryCouncil :=
  { organ := .economicAdvisory, ref := art 93 1, mandatory := false,
    topic := "국민경제의 발전을 위한 중요정책의 수립", chair := none }

def advisoryCouncils : List AdvisoryCouncil := [elderCouncil, securityCouncil, unificationCouncil, economicCouncil]

/-- 제91조 ①: 네 자문회의 중 반드시 두는 것은 국가안전보장회의뿐이다. -/
theorem art91_only_nsc_mandatory :
    (advisoryCouncils.filter (·.mandatory)).map (·.organ) = [.nationalSecurityCouncil] := by decide

/-- 네 자문회의 모두 대통령의 자문에 응한다 (자문 대상은 대통령) -/
def advises : AdvisoryCouncil → Actor := fun _ => .office .president

/-- 제90조 ②: 국가원로자문회의 의장. 직전대통령이 있으면 그 사람, 없으면 대통령이 지명한 사람. -/
def elderChair {Person : Type} (immediatePast : Option Person) (nominee : Person) : Person :=
  immediatePast.getD nominee

theorem art90_chair_is_past_president {P : Type} (p n : P) : elderChair (some p) n = p := rfl
theorem art90_chair_nominated {P : Type} (n : P) : elderChair (none : Option P) n = n := rfl

/-- 제91조 ①: 국가안전보장회의 자문은 국무회의 심의에 앞선다. 절차 순서. -/
inductive SecurityPolicyStep | nscAdvice | councilDeliberation
  deriving DecidableEq, Repr

def securityPolicyOrder : List SecurityPolicyStep := [.nscAdvice, .councilDeliberation]

theorem art91_advice_before_deliberation :
    securityPolicyOrder.idxOf .nscAdvice < securityPolicyOrder.idxOf .councilDeliberation := by decide

-- REVIEW: #17
def elderCouncilLaw : Delegated Unit :=
  { ref := art 90 3, phrase := .byStatute, matter := "국가원로자문회의의 조직ㆍ직무범위 기타 필요한 사항" }
-- REVIEW: #17
def securityCouncilLaw : Delegated Unit :=
  { ref := art 91 3, phrase := .byStatute, matter := "국가안전보장회의의 조직ㆍ직무범위 기타 필요한 사항" }
-- REVIEW: #17
def unificationCouncilLaw : Delegated Unit :=
  { ref := art 92 2, phrase := .byStatute, matter := "민주평화통일자문회의의 조직ㆍ직무범위 기타 필요한 사항" }
-- REVIEW: #17
def economicCouncilLaw : Delegated Unit :=
  { ref := art 93 2, phrase := .byStatute, matter := "국민경제자문회의의 조직ㆍ직무범위 기타 필요한 사항" }

def art90to93Powers : List Power := [
  { ref := art 90 1, holder := .office .president, what := "국가원로자문회의를 둠" },
  { ref := art 90 2, holder := .office .immediatePastPresident, what := "국가원로자문회의 의장", modality := .duty },
  { ref := art 90 2, holder := .office .president, what := "직전대통령이 없을 때 의장 지명", modality := .duty },
  { ref := art 91 1, holder := .office .president, what := "국가안전보장회의를 둠", modality := .duty },
  { ref := art 91 2, holder := .office .president, what := "국가안전보장회의 주재", modality := .duty },
  { ref := art 92 1, holder := .office .president, what := "민주평화통일자문회의를 둠" },
  { ref := art 93 1, holder := .office .president, what := "국민경제자문회의를 둠" }]

/-! ## 제94조 [증명] 행정각부의 장 -/

/-- 행정각부의 장 임명 한 건 -/
structure MinistryHeadAppointment where
  isStateCouncilMember : Bool
  proposedByPM : Bool
  deriving DecidableEq, Repr

/-- 제94조: 국무위원 중에서, 국무총리 제청으로 -/
def MinistryHeadAppointment.Valid (a : MinistryHeadAppointment) : Prop :=
  a.isStateCouncilMember = true ∧ a.proposedByPM = true

instance (a : MinistryHeadAppointment) : Decidable a.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- 제94조: 국무위원이 아닌 사람은 행정각부의 장이 될 수 없다. -/
theorem art94_head_is_member (p : Bool) : ¬ (MinistryHeadAppointment.mk false p).Valid := by
  cases p <;> decide

/-- 제94조와 제87조 ④: 행정각부의 장은 국무위원이므로 현역 군인일 수 없다 (국무위원 임명 요건을 거쳤다면). -/
theorem art94_head_not_active_duty (m : MinisterAppointment) (hm : m.Valid) : m.status ≠ .activeDuty := by
  intro h; have := hm.2; rw [h] at this; exact Bool.noConfusion this

def art94Powers : List Power := [
  { ref := art 94, holder := .office .president, what := "행정각부의 장 임명", onProposalOf := some (.office .primeMinister) }]

/-! ## 제95조 [증명] 총리령·부령 -/

/-- 제95조 근거 -/
inductive OrdinanceBasis | statute | presidentialDecree | exOfficio
  deriving DecidableEq, Repr

/-- 제95조: 발령자에 따른 명령 종류 -/
def ordinanceOf : Office → Option String
  | .primeMinister => some "총리령"
  | .ministryHead => some "부령"
  | _ => none

/-- 제95조: 국무총리와 행정각부의 장만 이 조의 명령을 발한다. -/
theorem art95_issuers (o : Office) (h : (ordinanceOf o).isSome = true) : o = .primeMinister ∨ o = .ministryHead := by
  cases o <;> simp_all [ordinanceOf]

/-- 제95조 "법률이나 대통령령의 위임": 총리령·부령의 근거를 말하는 것이지 대통령령에 새로 맡기는 위임이 아니다.
    텍스트 계층은 이 자리를 delegationSource 로 분류하고, 위임 자리는 총리령·부령 두 곳만 남긴다. -/
theorem art95_decree_is_source :
    Text.statuteMentions.any (fun m => m.article == 95 && m.kind == .delegationSource) = true ∧
    (Text.sitesOf .main 95).map (·.kind) = [.ministerialOrdinance, .ministerialOrdinance] := by decide +kernel
-- REVIEW: #17
def pmOrdinanceSite : Delegated OrdinanceBasis :=
  { ref := art 95, phrase := .ministerialOrdinance, matter := "총리령" }
-- REVIEW: #17
def ministryOrdinanceSite : Delegated OrdinanceBasis :=
  { ref := art 95, phrase := .ministerialOrdinance, matter := "부령" }

def art95Powers : List Power := [
  { ref := art 95, holder := .office .primeMinister, what := "소관사무에 관하여 위임 또는 직권으로 총리령" },
  { ref := art 95, holder := .office .ministryHead, what := "소관사무에 관하여 위임 또는 직권으로 부령" }]

/-! ## 제96조 [구조] 행정각부 법정주의 -/

-- REVIEW: #17
def ministriesLaw : Delegated Unit :=
  { ref := art 96, phrase := .byStatute, matter := "행정각부의 설치ㆍ조직과 직무범위" }

/-! ## 제97조 [증명] 감사원 -/

/-- 제97조 감사원의 직무 -/
inductive AuditFunction
  | settlement     -- 국가의 세입ㆍ세출의 결산
  | accounts       -- 국가 및 법률이 정한 단체의 회계검사
  | inspection     -- 행정기관 및 공무원의 직무에 관한 감찰
  deriving DecidableEq, Repr

def auditFunctions : List AuditFunction := [.settlement, .accounts, .inspection]

/-- 제97조: 회계검사 대상인 "법률이 정한 단체" -/
-- REVIEW: #17
def auditedBodiesLaw : Delegated (List String) :=
  { ref := art 97, phrase := .statuteDefined, matter := "회계검사를 받는 단체" }

/-- 제97조: 감사원은 대통령 소속 -/
def boardOfAuditBelongsTo : Actor := .office .president

/-- 제97조: 회계검사 대상. 국가는 언제나, 그 밖의 단체는 법률이 정한 것만. -/
def SubjectToAccountsAudit (s : Statute auditedBodiesLaw) (body : Option String) : Prop :=
  match body with
  | none => True   -- 국가
  | some n => n ∈ s.value

theorem art97_state_always_audited (s : Statute auditedBodiesLaw) : SubjectToAccountsAudit s none := trivial

theorem art97_functions_exhaustive : auditFunctions = [.settlement, .accounts, .inspection] := rfl

/-- 제97조: 국가와 법률이 정한 단체만 회계검사 대상이다. 열거에 없는 단체는 대상이 아니다. -/
inductive AuditedBody | state | listedBody | unlistedBody
  deriving DecidableEq, Repr

def AuditedBody.Audited : AuditedBody → Bool
  | .state | .listedBody => true
  | .unlistedBody => false

theorem art97_unlisted_not_audited : AuditedBody.Audited .unlistedBody = false := rfl

/-! ## 제98조 [증명] 감사원 구성 -/

/-- 제98조 ① 감사위원 수 (원장 포함) 하한 -/
def auditMinMembers : Threshold := .atLeast 5
/-- 제98조 ① 상한 -/
def auditMaxMembers : Nat := 11

/-- 제98조 ①: 원장을 포함한 감사위원 수 -/
def AuditSizeOk (n : Nat) : Prop := auditMinMembers.Holds n 0 ∧ n ≤ auditMaxMembers

instance (n : Nat) : Decidable (AuditSizeOk n) := inferInstanceAs (Decidable (_ ∧ _))

theorem auditSize_passes (n : Nat) : AuditSizeOk n ↔ 5 ≤ n ∧ n ≤ 11 := by
  simp [AuditSizeOk, auditMinMembers, auditMaxMembers]

example : AuditSizeOk 5 ∧ AuditSizeOk 11 ∧ ¬ AuditSizeOk 4 ∧ ¬ AuditSizeOk 12 := by decide

/-- 제98조 ①: 원장을 빼면 감사위원은 4인 이상 10인 이하 -/
theorem art98_other_commissioners (n : Nat) (h : AuditSizeOk n) : 4 ≤ n - 1 ∧ n - 1 ≤ 10 := by
  rw [auditSize_passes] at h; omega

/-- 제98조 ② 원장 임기 -/
def auditChairTerm : Term := { length := .years 4, renewal := .once, ref := art 98 2 }
/-- 제98조 ③ 감사위원 임기 -/
def auditCommissionerTerm : Term := { length := .years 4, renewal := .once, ref := art 98 3 }

/-- 임기 규칙에 따라 이미 n 번 맡은 사람이 다시 맡을 수 있는가 -/
abbrev MayServeAgainUnder (t : Term) (n : Nat) : Prop := t.MayServeAgain n

theorem auditChair_mayServeAgain_iff (n : Nat) : MayServeAgainUnder auditChairTerm n ↔ n ≤ 1 := by
  simp [MayServeAgainUnder, auditChairTerm]

theorem auditCommissioner_mayServeAgain_iff (n : Nat) : MayServeAgainUnder auditCommissionerTerm n ↔ n ≤ 1 := by
  simp [MayServeAgainUnder, auditCommissionerTerm]

/-- 제98조 ②: 원장은 1차 중임까지, 즉 세 번째 임기는 없다. -/
theorem art98_chair_no_third_term : ¬ MayServeAgainUnder auditChairTerm 2 := by
  rw [auditChair_mayServeAgain_iff]; omega

/-- 제98조 ②: 원장은 한 번 연임(중임)할 수 있다. -/
theorem art98_chair_one_renewal : MayServeAgainUnder auditChairTerm 1 := by
  rw [auditChair_mayServeAgain_iff]; omega

/-- 제98조 ③: 감사위원도 같다. -/
theorem art98_commissioner_no_third_term : ¬ MayServeAgainUnder auditCommissionerTerm 2 := by
  rw [auditCommissioner_mayServeAgain_iff]; omega

/-- 제98조 ②③: 원장과 감사위원의 임기 규칙은 길이와 중임이 같고 근거 항만 다르다. -/
theorem art98_terms_same_shape :
    auditChairTerm.length = auditCommissionerTerm.length ∧ auditChairTerm.renewal = auditCommissionerTerm.renewal := ⟨rfl, rfl⟩

/-- 제98조 ②③: 한 직위의 최대 재임 연수는 8년 (4년 × 최대 2회) -/
theorem art98_max_years : (match auditChairTerm.length, auditChairTerm.renewal.maxTerms with
    | .years y, some m => y * m | _, _ => 0) = 8 := rfl

/-- 제98조 ②③ 임명 절차 -/
def art98Powers : List Power := [
  { ref := art 98 2, holder := .office .president, what := "감사원장 임명", consentOf := some (.organ .nationalAssembly) },
  { ref := art 98 3, holder := .office .president, what := "감사위원 임명", onProposalOf := some (.office .auditChair) }]

/-- 감사원 인사 한 건 -/
structure AuditAppointment where
  office : Office
  assemblyConsent : Bool
  proposedByChair : Bool
  deriving DecidableEq, Repr

/-- 제98조 ②③: 원장은 국회 동의, 감사위원은 원장 제청 -/
def AuditAppointment.Valid (a : AuditAppointment) : Prop :=
  (a.office = .auditChair ∧ a.assemblyConsent = true) ∨
  (a.office = .auditCommissioner ∧ a.proposedByChair = true)

instance (a : AuditAppointment) : Decidable a.Valid :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- 감사원장·감사위원이 아닌 직위의 임명은 이 규칙으로 유효해지지 않는다 -/
theorem AuditAppointment.not_valid_other (a : AuditAppointment) (h1 : a.office ≠ .auditChair)
    (h2 : a.office ≠ .auditCommissioner) : ¬ a.Valid := by
  intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction

/-- 제98조 ②: 국회 동의 없는 원장 임명은 무효 -/
theorem art98_chair_needs_consent : ¬ (AuditAppointment.mk .auditChair false true).Valid := by
  simp [AuditAppointment.Valid]

/-- 제98조 ③: 감사위원 임명에는 국회 동의가 필요 없고 원장 제청이 필요하다 -/
theorem art98_commissioner_needs_proposal :
    (AuditAppointment.mk .auditCommissioner false true).Valid ∧ ¬ (AuditAppointment.mk .auditCommissioner true false).Valid := by
  simp [AuditAppointment.Valid]

/-! ## 제99조 [증명] 결산 검사 보고 -/

/-- 제99조: 매년 결산 검사 결과를 보고받는 쪽 -/
def settlementReportRecipients : List Actor := [.office .president, .organ .nationalAssembly]

def art99Powers : List Power := [
  { ref := art 99, holder := .organ .boardOfAudit, what := "세입ㆍ세출의 결산을 매년 검사", modality := .duty },
  { ref := art 99, holder := .organ .boardOfAudit, what := "대통령과 차년도국회에 결과 보고", modality := .duty }]

/-- 제99조: 검사 연도 y 의 결과는 y + 1 년도 국회에 보고된다 ("차년도국회") -/
def reportAssemblyYear (y : Nat) : Nat := y + 1

theorem art99_next_year (y : Nat) : y < reportAssemblyYear y := Nat.lt_succ_self y

theorem art99_both_recipients :
    settlementReportRecipients = [.office .president, .organ .nationalAssembly] := rfl

theorem art99_report_reaches_both (a : Actor) (h : a ∈ settlementReportRecipients) :
    a = .office .president ∨ a = .organ .nationalAssembly := by
  simpa [settlementReportRecipients] using h

/-- 관련 조문: 국회의 결산 심사(제54조, 제97조) -/
def art99CrossRefs : List Ref := [art 97, art 54 1]
theorem art99_cross_refs_exist : art99CrossRefs.all Text.refExists = true := by decide +kernel

/-! ## 제100조 [구조] 감사원 법정주의 -/

-- REVIEW: #17
def boardOfAuditLaw : Delegated Unit :=
  { ref := art 100, phrase := .byStatute,
    matter := "감사원의 조직ㆍ직무범위ㆍ감사위원의 자격ㆍ감사대상공무원의 범위 기타 필요한 사항" }

end KoreaConstitution.Ch04Executive
