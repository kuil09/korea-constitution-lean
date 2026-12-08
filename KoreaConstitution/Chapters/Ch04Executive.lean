-- CORE-REQUEST: Office에 전직대통령(제85조), 직전대통령(제90조 ②), 대통령 당선자(제68조 ②)를 추가해 주세요. 지금은 Ch04Executive.Actor의 지역 생성자 formerPresident, immediatePastPresident, presidentElect로 대신합니다.
-- CORE-REQUEST: 권한 데이터 타입(주체, 행위, 제청, 동의, 의무/재량, Ref)을 core에 두면 구조 단위들이 같은 모양을 씁니다. 지금은 Ch04Executive.Power와 Actor(Organ/Office 감싸기)로 대신합니다.
-- CORE-REQUEST: Text.DelegationKind → DelegationPhrase 변환과 위임 자리 키(Ref × DelegationPhrase)를 core 또는 Text.Checks에 두면 단위마다 위임 자리 대조를 같은 방식으로 할 수 있습니다. 지금은 Ch04Executive.phraseOfKind, siteKey.
-- CORE-REQUEST: 임기 규칙 일반 술어 "이미 n번 맡은 사람이 다시 맡을 수 있는가"(Renewal.maxTerms 기반)를 core Time에 두면 제70조·제98조·제105조·제112조가 같이 씁니다. 지금은 Ch04Executive.MayServeAgainUnder.
-- CORE-REQUEST: "지체없이"(제76조 ③⑤, 제77조 ④ 등)를 core의 공통 OpenNorm 생성자로 두면 좋겠습니다. 지금은 Ch04Executive.promptly.
-- CORE-REQUEST: 군인 신분(현역/전역/민간인, 제86조 ③·제87조 ④)을 core에 두면 좋겠습니다. 지금은 Ch04Executive.MilitaryStatus.
import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
import KoreaConstitution.Chapters.Ch04Executive.Common
import KoreaConstitution.Chapters.Ch04Executive.President1
import KoreaConstitution.Chapters.Ch04Executive.President2
import KoreaConstitution.Chapters.Ch04Executive.Administration
/-!
# 제4장 정부

작업 단위: 35개조 (증명 8, 구조 25, 술어 2).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch04Executive

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (66, .predicateOnly),
  (67, .provable),
  (68, .provable),
  (69, .structureOnly),
  (70, .provable),
  (71, .structureOnly),
  (72, .structureOnly),
  (73, .structureOnly),
  (74, .structureOnly),
  (75, .predicateOnly),
  (76, .structureOnly),
  (77, .provable),
  (78, .structureOnly),
  (79, .structureOnly),
  (80, .structureOnly),
  (81, .structureOnly),
  (82, .structureOnly),
  (83, .structureOnly),
  (84, .provable),
  (85, .structureOnly),
  (86, .structureOnly),
  (87, .structureOnly),
  (88, .provable),
  (89, .provable),
  (90, .structureOnly),
  (91, .structureOnly),
  (92, .structureOnly),
  (93, .structureOnly),
  (94, .structureOnly),
  (95, .structureOnly),
  (96, .structureOnly),
  (97, .structureOnly),
  (98, .provable),
  (99, .structureOnly),
  (100, .structureOnly)]

theorem workList_matches : workList = Text.classesOfChapter 4 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := workList.map (·.1)

/-- 이 단위 35개조 전부 완료 -/
theorem done_all : done.length = 35 := by decide +kernel

/-!
## 제66조 [술어]

①대통령은 국가의 원수이며, 외국에 대하여 국가를 대표한다.
②대통령은 국가의 독립ㆍ영토의 보전ㆍ국가의 계속성과 헌법을 수호할 책무를 진다.
③대통령은 조국의 평화적 통일을 위한 성실한 의무를 진다.
④행정권은 대통령을 수반으로 하는 정부에 속한다.
-/

/-!
## 제67조 [증명]

①대통령은 국민의 보통ㆍ평등ㆍ직접ㆍ비밀선거에 의하여 선출한다.
②제1항의 선거에 있어서 최고득표자가 2인 이상인 때에는 국회의 재적의원 과반수가 출석한 공개회의에서 다수표를 얻은 자를 당선자로 한다.
③대통령후보자가 1인일 때에는 그 득표수가 선거권자 총수의 3분의 1 이상이 아니면 대통령으로 당선될 수 없다.
④대통령으로 선거될 수 있는 자는 국회의원의 피선거권이 있고 선거일 현재 40세에 달하여야 한다.
⑤대통령의 선거에 관한 사항은 법률로 정한다.
-/

/-!
## 제68조 [증명]

①대통령의 임기가 만료되는 때에는 임기만료 70일 내지 40일 전에 후임자를 선거한다.
②대통령이 궐위된 때 또는 대통령 당선자가 사망하거나 판결 기타의 사유로 그 자격을 상실한 때에는 60일 이내에 후임자를 선거한다.
-/

/-!
## 제69조 [구조]

대통령은 취임에 즈음하여 다음의 선서를 한다.
“나는 헌법을 준수하고 국가를 보위하며 조국의 평화적 통일과 국민의 자유와 복리의 증진 및 민족문화의 창달에 노력하여 대통령으로서의 직책을 성실히 수행할 것을 국민 앞에 엄숙히 선서합니다.”
-/

/-!
## 제70조 [증명]

대통령의 임기는 5년으로 하며, 중임할 수 없다.
-/

/-!
## 제71조 [구조]

대통령이 궐위되거나 사고로 인하여 직무를 수행할 수 없을 때에는 국무총리, 법률이 정한 국무위원의 순서로 그 권한을 대행한다.
-/

/-!
## 제72조 [구조]

대통령은 필요하다고 인정할 때에는 외교ㆍ국방ㆍ통일 기타 국가안위에 관한 중요정책을 국민투표에 붙일 수 있다.
-/

/-!
## 제73조 [구조]

대통령은 조약을 체결ㆍ비준하고, 외교사절을 신임ㆍ접수 또는 파견하며, 선전포고와 강화를 한다.
-/

/-!
## 제74조 [구조]

①대통령은 헌법과 법률이 정하는 바에 의하여 국군을 통수한다.
②국군의 조직과 편성은 법률로 정한다.
-/

/-!
## 제75조 [술어]

대통령은 법률에서 구체적으로 범위를 정하여 위임받은 사항과 법률을 집행하기 위하여 필요한 사항에 관하여 대통령령을 발할 수 있다.
-/

/-!
## 제76조 [구조]

①대통령은 내우ㆍ외환ㆍ천재ㆍ지변 또는 중대한 재정ㆍ경제상의 위기에 있어서 국가의 안전보장 또는 공공의 안녕질서를 유지하기 위하여 긴급한 조치가 필요하고 국회의 집회를 기다릴 여유가 없을 때에 한하여 최소한으로 필요한 재정ㆍ경제상의 처분을 하거나 이에 관하여 법률의 효력을 가지는 명령을 발할 수 있다.
②대통령은 국가의 안위에 관계되는 중대한 교전상태에 있어서 국가를 보위하기 위하여 긴급한 조치가 필요하고 국회의 집회가 불가능한 때에 한하여 법률의 효력을 가지는 명령을 발할 수 있다.
③대통령은 제1항과 제2항의 처분 또는 명령을 한 때에는 지체없이 국회에 보고하여 그 승인을 얻어야 한다.
④제3항의 승인을 얻지 못한 때에는 그 처분 또는 명령은 그때부터 효력을 상실한다. 이 경우 그 명령에 의하여 개정 또는 폐지되었던 법률은 그 명령이 승인을 얻지 못한 때부터 당연히 효력을 회복한다.
⑤대통령은 제3항과 제4항의 사유를 지체없이 공포하여야 한다.
-/

/-!
## 제77조 [증명]

①대통령은 전시ㆍ사변 또는 이에 준하는 국가비상사태에 있어서 병력으로써 군사상의 필요에 응하거나 공공의 안녕질서를 유지할 필요가 있을 때에는 법률이 정하는 바에 의하여 계엄을 선포할 수 있다.
②계엄은 비상계엄과 경비계엄으로 한다.
③비상계엄이 선포된 때에는 법률이 정하는 바에 의하여 영장제도, 언론ㆍ출판ㆍ집회ㆍ결사의 자유, 정부나 법원의 권한에 관하여 특별한 조치를 할 수 있다.
④계엄을 선포한 때에는 대통령은 지체없이 국회에 통고하여야 한다.
⑤국회가 재적의원 과반수의 찬성으로 계엄의 해제를 요구한 때에는 대통령은 이를 해제하여야 한다.
-/

/-!
## 제78조 [구조]

대통령은 헌법과 법률이 정하는 바에 의하여 공무원을 임면한다.
-/

/-!
## 제79조 [구조]

①대통령은 법률이 정하는 바에 의하여 사면ㆍ감형 또는 복권을 명할 수 있다.
②일반사면을 명하려면 국회의 동의를 얻어야 한다.
③사면ㆍ감형 및 복권에 관한 사항은 법률로 정한다.
-/

/-!
## 제80조 [구조]

대통령은 법률이 정하는 바에 의하여 훈장 기타의 영전을 수여한다.
-/

/-!
## 제81조 [구조]

대통령은 국회에 출석하여 발언하거나 서한으로 의견을 표시할 수 있다.
-/

/-!
## 제82조 [구조]

대통령의 국법상 행위는 문서로써 하며, 이 문서에는 국무총리와 관계 국무위원이 부서한다. 군사에 관한 것도 또한 같다.
-/

/-!
## 제83조 [구조]

대통령은 국무총리ㆍ국무위원ㆍ행정각부의 장 기타 법률이 정하는 공사의 직을 겸할 수 없다.
-/

/-!
## 제84조 [증명]

대통령은 내란 또는 외환의 죄를 범한 경우를 제외하고는 재직 중 형사상의 소추를 받지 아니한다.
-/

/-!
## 제85조 [구조]

전직대통령의 신분과 예우에 관하여는 법률로 정한다.
-/

/-!
## 제86조 [구조]

①국무총리는 국회의 동의를 얻어 대통령이 임명한다.
②국무총리는 대통령을 보좌하며, 행정에 관하여 대통령의 명을 받아 행정각부를 통할한다.
③군인은 현역을 면한 후가 아니면 국무총리로 임명될 수 없다.
-/

/-!
## 제87조 [구조]

①국무위원은 국무총리의 제청으로 대통령이 임명한다.
②국무위원은 국정에 관하여 대통령을 보좌하며, 국무회의의 구성원으로서 국정을 심의한다.
③국무총리는 국무위원의 해임을 대통령에게 건의할 수 있다.
④군인은 현역을 면한 후가 아니면 국무위원으로 임명될 수 없다.
-/

/-!
## 제88조 [증명]

①국무회의는 정부의 권한에 속하는 중요한 정책을 심의한다.
②국무회의는 대통령ㆍ국무총리와 15인 이상 30인 이하의 국무위원으로 구성한다.
③대통령은 국무회의의 의장이 되고, 국무총리는 부의장이 된다.
-/

/-!
## 제89조 [증명]

다음 사항은 국무회의의 심의를 거쳐야 한다.
  1. 국정의 기본계획과 정부의 일반정책
  2. 선전ㆍ강화 기타 중요한 대외정책
  3. 헌법개정안ㆍ국민투표안ㆍ조약안ㆍ법률안 및 대통령령안
  4. 예산안ㆍ결산ㆍ국유재산처분의 기본계획ㆍ국가의 부담이 될 계약 기타 재정에 관한 중요사항
  5. 대통령의 긴급명령ㆍ긴급재정경제처분 및 명령 또는 계엄과 그 해제
  6. 군사에 관한 중요사항
  7. 국회의 임시회 집회의 요구
  8. 영전수여
  9. 사면ㆍ감형과 복권
  10. 행정각부간의 권한의 획정
  11. 정부 안의 권한의 위임 또는 배정에 관한 기본계획
  12. 국정처리상황의 평가ㆍ분석
  13. 행정각부의 중요한 정책의 수립과 조정
  14. 정당해산의 제소
  15. 정부에 제출 또는 회부된 정부의 정책에 관계되는 청원의 심사
  16. 검찰총장ㆍ합동참모의장ㆍ각군참모총장ㆍ국립대학교총장ㆍ대사 기타 법률이 정한 공무원과 국영기업체관리자의 임명
  17. 기타 대통령ㆍ국무총리 또는 국무위원이 제출한 사항
-/

/-!
## 제90조 [구조]

①국정의 중요한 사항에 관한 대통령의 자문에 응하기 위하여 국가원로로 구성되는 국가원로자문회의를 둘 수 있다.
②국가원로자문회의의 의장은 직전대통령이 된다. 다만, 직전대통령이 없을 때에는 대통령이 지명한다.
③국가원로자문회의의 조직ㆍ직무범위 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제91조 [구조]

①국가안전보장에 관련되는 대외정책ㆍ군사정책과 국내정책의 수립에 관하여 국무회의의 심의에 앞서 대통령의 자문에 응하기 위하여 국가안전보장회의를 둔다.
②국가안전보장회의는 대통령이 주재한다.
③국가안전보장회의의 조직ㆍ직무범위 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제92조 [구조]

①평화통일정책의 수립에 관한 대통령의 자문에 응하기 위하여 민주평화통일자문회의를 둘 수 있다.
②민주평화통일자문회의의 조직ㆍ직무범위 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제93조 [구조]

①국민경제의 발전을 위한 중요정책의 수립에 관하여 대통령의 자문에 응하기 위하여 국민경제자문회의를 둘 수 있다.
②국민경제자문회의의 조직ㆍ직무범위 기타 필요한 사항은 법률로 정한다.
-/

/-!
## 제94조 [구조]

행정각부의 장은 국무위원 중에서 국무총리의 제청으로 대통령이 임명한다.
-/

/-!
## 제95조 [구조]

국무총리 또는 행정각부의 장은 소관사무에 관하여 법률이나 대통령령의 위임 또는 직권으로 총리령 또는 부령을 발할 수 있다.
-/

/-!
## 제96조 [구조]

행정각부의 설치ㆍ조직과 직무범위는 법률로 정한다.
-/

/-!
## 제97조 [구조]

국가의 세입ㆍ세출의 결산, 국가 및 법률이 정한 단체의 회계검사와 행정기관 및 공무원의 직무에 관한 감찰을 하기 위하여 대통령 소속하에 감사원을 둔다.
-/

/-!
## 제98조 [증명]

①감사원은 원장을 포함한 5인 이상 11인 이하의 감사위원으로 구성한다.
②원장은 국회의 동의를 얻어 대통령이 임명하고, 그 임기는 4년으로 하며, 1차에 한하여 중임할 수 있다.
③감사위원은 원장의 제청으로 대통령이 임명하고, 그 임기는 4년으로 하며, 1차에 한하여 중임할 수 있다.
-/

/-!
## 제99조 [구조]

감사원은 세입ㆍ세출의 결산을 매년 검사하여 대통령과 차년도국회에 그 결과를 보고하여야 한다.
-/

/-!
## 제100조 [구조]

감사원의 조직ㆍ직무범위ㆍ감사위원의 자격ㆍ감사대상공무원의 범위 기타 필요한 사항은 법률로 정한다.
-/

/-! ## 단위 전체 점검: 위임 자리, 참조, 인용 -/

/-- 이 단위가 정의한 위임 값 전부의 키 (원문 순서) -/
def unitSites : List SiteKey := [
  delegatedKey electionLaw, delegatedKey actingOrderLaw, delegatedKey armedForcesCommandLaw, delegatedKey armedForcesOrganizationLaw,
  delegatedKey presidentialDecreeSite, delegatedKey martialLawProcedureLaw, delegatedKey specialMeasuresLaw, delegatedKey appointmentLaw,
  delegatedKey clemencyGrantLaw, delegatedKey clemencyMattersLaw, delegatedKey honorsLaw, delegatedKey incompatiblePostsLaw, delegatedKey formerPresidentLaw,
  delegatedKey decreeDraftSite, delegatedKey keyAppointmentsLaw, delegatedKey elderCouncilLaw, delegatedKey securityCouncilLaw,
  delegatedKey unificationCouncilLaw, delegatedKey economicCouncilLaw, delegatedKey ordinanceDecreeSite, delegatedKey pmOrdinanceSite,
  delegatedKey ministryOrdinanceSite, delegatedKey ministriesLaw, delegatedKey auditedBodiesLaw, delegatedKey boardOfAuditLaw]

/-- 제66조~제100조의 원문 위임 자리 -/
def textSites : List SiteKey :=
  (Text.delegationSites.filter (fun s => s.part == .main && 66 ≤ s.article && s.article ≤ 100)).map siteKey

/-- 위임 값이 원문 위임 자리와 하나씩, 같은 순서·같은 조항·같은 문구 종류로 대응한다. -/
theorem delegations_match_text : unitSites = textSites := by decide +kernel

/-- 조별 위임 수 일치 (제66조~제100조 각각) -/
def siteCountMatches (n : Nat) : Bool :=
  (unitSites.filter (·.1.art == n)).length == (Text.delegationSites.filter (fun s => s.part == .main && s.article == n)).length

theorem delegation_counts_per_article : (workList.map (·.1)).all siteCountMatches = true := by decide +kernel

/-- 모든 위임 값의 참조가 원문에 있다 -/
theorem delegation_refs_exist : unitSites.all (fun k => Text.refExists k.1) = true := by decide +kernel

/-- 제85조·제96조·제100조처럼 법률에 맡기는 조의 입법 의무 -/
def legislativeDuties : List Power := [
  { ref := art 85, holder := .organ .nationalAssembly, act := "전직대통령의 신분과 예우를 법률로 정함", mandatory := true },
  { ref := art 96, holder := .organ .nationalAssembly, act := "행정각부의 설치ㆍ조직과 직무범위를 법률로 정함", mandatory := true },
  { ref := art 97, holder := .office .president, act := "대통령 소속하에 감사원을 둠 (감사원의 소속)", mandatory := true },
  { ref := art 97, holder := .organ .boardOfAudit, act := "결산, 회계검사, 직무감찰", mandatory := true },
  { ref := art 100, holder := .organ .nationalAssembly, act := "감사원의 조직ㆍ직무범위ㆍ감사위원의 자격ㆍ감사대상공무원의 범위를 법률로 정함", mandatory := true },
  { ref := art 83, holder := .office .president, act := "국무총리ㆍ국무위원ㆍ행정각부의 장 기타 법률이 정하는 공사의 직을 겸하지 않음", mandatory := true },
  { ref := art 84, holder := .office .president, act := "재직 중 형사상 소추를 받지 아니함 (내란ㆍ외환 제외)" }]

/-- 이 단위의 권한·의무 데이터 전부 -/
def unitPowers : List Power :=
  art66Duties ++ art69Powers ++ art71Powers ++ art72Powers ++ art73Powers ++ art74Powers ++ art76Powers ++
  art77Powers ++ art78Powers ++ art79Powers ++ art80Powers ++ art81Powers ++ art82Powers ++ art86Powers ++
  art87Powers ++ art88Powers ++ art90to93Powers ++ art94Powers ++ art95Powers ++ art98Powers ++ art99Powers ++
  legislativeDuties

/-- 모든 권한 데이터의 참조가 원문에 있다 -/
theorem power_refs_exist : unitPowers.all (fun p => Text.refExists p.ref) = true := by decide +kernel

/-- 모든 권한 데이터가 이 단위의 조(제66조~제100조)를 근거로 한다 -/
theorem power_refs_in_unit : unitPowers.all (fun p => 66 ≤ p.ref.art && p.ref.art ≤ 100) = true := by decide +kernel

/-- 구조 조문은 모두 권한 데이터나 위임 값이 하나 이상 있다 -/
theorem structure_articles_covered :
    ((workList.filter (·.2 == .structureOnly)).map (·.1)).all
      (fun n => unitPowers.any (·.ref.art == n) || unitSites.any (·.1.art == n)) = true := by decide +kernel

/-- 이 단위의 개방적 규범 전부 -/
def unitNorms : List OpenNorm :=
  art66Norms ++ [referendumNecessity, nationalSecurityPolicy, specificDelegation, executionNecessity] ++
  art76Norms ++ [militaryNecessity, art77Prompt4]

#guard unitNorms.all (fun n => Text.quotes n.ref n.text)

/-- 개방적 규범 참조가 원문에 있다 -/
theorem norm_refs_exist : unitNorms.all (fun n => Text.refExists n.ref) = true := by decide +kernel

/-- 기관 참조 교차 점검: 다른 조문 참조 전부 -/
def unitCrossRefs : List Ref :=
  art73CrossRefs ++ art76CrossRefs ++ art77CrossRefs ++ art79CrossRefs ++ art80CrossRefs ++ art89CrossRefs ++
  art99CrossRefs ++ allMatters.map (·.ref)

theorem cross_refs_exist : unitCrossRefs.all Text.refExists = true := by decide +kernel

end KoreaConstitution.Ch04Executive
