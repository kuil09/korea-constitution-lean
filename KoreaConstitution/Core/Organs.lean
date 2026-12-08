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

/-- 직위가 속한 기관 (속한 기관이 하나로 정해지지 않으면 none) -/
def Office.organ : Office → Option Organ
  | .assemblyMember | .speaker | .deputySpeaker => some .nationalAssembly
  | .president => some .president
  | .primeMinister | .stateCouncilMember | .ministryHead => some .government
  | .auditChair | .auditCommissioner => some .boardOfAudit
  | .chiefJustice | .supremeJustice => some .supremeCourt
  | .judge => some .courts
  | .ccPresident | .ccJustice => some .constitutionalCourt
  | .necChair | .necMember => some .necCentral
  | _ => none

end KoreaConstitution
