import KoreaConstitution.Core.Refs
/-!
# 기관과 직위

`Organ`은 헌법이 이름으로 부르는 기관, `Office`는 사람이 맡는 직위다.
목록은 헌법 본문에서 이름이 나오는 것을 모았다. 정원·임기·선출 방식 같은 사실은 여기 넣지 않고
각 장 파일이 근거 조문과 함께 정의한다.
-/
namespace KoreaConstitution

inductive Organ
  | people                 -- 국민
  | nationalAssembly       -- 국회
  | government             -- 정부
  | president              -- 대통령
  | stateCouncil           -- 국무회의
  | executiveMinistries    -- 행정각부
  | boardOfAudit           -- 감사원
  | nationalElderAdvisory  -- 국가원로자문회의 (제90조)
  | nationalSecurityCouncil -- 국가안전보장회의 (제91조)
  | unificationAdvisory    -- 민주평화통일자문회의 (제92조)
  | economicAdvisory       -- 국민경제자문회의 (제93조)
  | courts                 -- 법원
  | supremeCourt           -- 대법원
  | militaryCourts         -- 군사법원 (제110조)
  | constitutionalCourt    -- 헌법재판소
  | necCentral             -- 중앙선거관리위원회
  | necLower               -- 각급 선거관리위원회 (제114조 ⑦)
  | localGovernment        -- 지방자치단체
  | localCouncil           -- 지방의회 (제118조)
  | armedForces            -- 국군
  | state                  -- 국가 (제2조 ②, 제10조 등 "국가는 …")
  | politicalParty         -- 정당 (제8조, 제111조 ① 3호, 제114조 ①)
  | publicEntity           -- 공공단체 (제29조 ①)
  | lowerCourts            -- 각급법원 (제101조 ②, 제102조 ③)
  | justicesConference     -- 대법관회의 (제104조 ③)
  | assemblyCommittee      -- 국회의 위원회 (제62조)
  | relevantAgency         -- 관계 행정기관 (제115조)
  deriving DecidableEq, Repr, Inhabited

def Organ.koName : Organ → String
  | .people => "국민" | .nationalAssembly => "국회" | .government => "정부"
  | .president => "대통령" | .stateCouncil => "국무회의" | .executiveMinistries => "행정각부"
  | .boardOfAudit => "감사원" | .nationalElderAdvisory => "국가원로자문회의"
  | .nationalSecurityCouncil => "국가안전보장회의" | .unificationAdvisory => "민주평화통일자문회의"
  | .economicAdvisory => "국민경제자문회의" | .courts => "법원" | .supremeCourt => "대법원"
  | .militaryCourts => "군사법원" | .constitutionalCourt => "헌법재판소"
  | .necCentral => "중앙선거관리위원회" | .necLower => "각급 선거관리위원회"
  | .localGovernment => "지방자치단체" | .localCouncil => "지방의회" | .armedForces => "국군"
  | .state => "국가" | .politicalParty => "정당" | .publicEntity => "공공단체" | .lowerCourts => "각급법원"
  | .justicesConference => "대법관회의" | .assemblyCommittee => "국회의 위원회" | .relevantAgency => "관계 행정기관"

inductive Office
  | assemblyMember         -- 국회의원
  | speaker                -- 국회의장
  | deputySpeaker          -- 국회부의장
  | president              -- 대통령
  | primeMinister          -- 국무총리
  | stateCouncilMember     -- 국무위원
  | ministryHead           -- 행정각부의 장
  | auditChair             -- 감사원장
  | auditCommissioner      -- 감사위원
  | chiefJustice           -- 대법원장
  | supremeJustice         -- 대법관
  | judge                  -- 법관
  | ccPresident            -- 헌법재판소장
  | ccJustice              -- 헌법재판소 재판관
  | necChair               -- 중앙선거관리위원회 위원장
  | necMember              -- 중앙선거관리위원회 위원
  | prosecutorGeneral      -- 검찰총장 (제89조 16호)
  | jointChiefsChair       -- 합동참모의장 (제89조 16호)
  | serviceChief           -- 각군참모총장 (제89조 16호)
  | nationalUniversityPresident -- 국립대학교총장 (제89조 16호)
  | ambassador             -- 대사 (제89조 16호)
  | prosecutor             -- 검사 (제12조 ③, 제16조)
  | publicOfficial         -- 공무원 일반 (제7조)
  | governmentDelegate     -- 정부위원 (제62조)
  | candidate              -- 후보자 (제116조 ②)
  | localHead              -- 지방자치단체의 장 (제118조 ②)
  | formerPresident        -- 전직대통령 (제85조)
  | immediatePastPresident -- 직전대통령 (제90조 ②)
  | presidentElect         -- 대통령 당선자 (제68조 ②)
  | soldier                -- 군인 (제27조 ②, 제29조 ②, 제39조)
  | militaryCivilian       -- 군무원 (제27조 ②, 제29조 ②)
  | policeOfficer          -- 경찰공무원 (제29조 ②)
  | lowerJudge             -- 대법원장과 대법관이 아닌 법관 (제104조 ③, 제105조 ③)
  deriving DecidableEq, Repr, Inhabited

def Office.koName : Office → String
  | .assemblyMember => "국회의원" | .speaker => "국회의장" | .deputySpeaker => "국회부의장"
  | .president => "대통령" | .primeMinister => "국무총리" | .stateCouncilMember => "국무위원"
  | .ministryHead => "행정각부의 장" | .auditChair => "감사원장" | .auditCommissioner => "감사위원"
  | .chiefJustice => "대법원장" | .supremeJustice => "대법관" | .judge => "법관"
  | .ccPresident => "헌법재판소장" | .ccJustice => "헌법재판소 재판관"
  | .necChair => "중앙선거관리위원회 위원장" | .necMember => "중앙선거관리위원회 위원"
  | .prosecutorGeneral => "검찰총장" | .jointChiefsChair => "합동참모의장"
  | .serviceChief => "각군참모총장" | .nationalUniversityPresident => "국립대학교총장"
  | .ambassador => "대사" | .prosecutor => "검사" | .publicOfficial => "공무원"
  | .governmentDelegate => "정부위원" | .candidate => "후보자" | .localHead => "지방자치단체의 장"
  | .formerPresident => "전직대통령" | .immediatePastPresident => "직전대통령"
  | .presidentElect => "대통령 당선자" | .soldier => "군인" | .militaryCivilian => "군무원"
  | .policeOfficer => "경찰공무원" | .lowerJudge => "대법원장과 대법관이 아닌 법관"

/-- 직위가 속한 기관 (속한 기관이 하나로 정해지지 않으면 none) -/
def Office.organ : Office → Option Organ
  | .assemblyMember | .speaker | .deputySpeaker => some .nationalAssembly
  | .president => some .president
  | .primeMinister | .stateCouncilMember | .ministryHead => some .government
  | .auditChair | .auditCommissioner => some .boardOfAudit
  | .chiefJustice | .supremeJustice => some .supremeCourt
  | .judge | .lowerJudge => some .courts
  | .localHead => some .localGovernment
  | .ccPresident | .ccJustice => some .constitutionalCourt
  | .necChair | .necMember => some .necCentral
  | _ => none

/-- 군인 신분 (제86조 ③, 제87조 ④ "군인은 현역을 면한 후가 아니면 … 임명될 수 없다") -/
inductive MilitaryStatus
  | civilian
  | activeDuty
  | discharged
  deriving DecidableEq, Repr, Inhabited

/-- 제86조 ③, 제87조 ④: 현역이면 국무총리·국무위원으로 임명될 수 없다 -/
def MilitaryStatus.Appointable : MilitaryStatus → Bool
  | .activeDuty => false
  | _ => true

end KoreaConstitution
