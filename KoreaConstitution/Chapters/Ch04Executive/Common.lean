import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제4장 공통: 행위자, 권한, 위임 자리 키

행위자(`Actor`), 권한(`Competence`), 군인 신분(`MilitaryStatus`)은 core 의 공통 타입을 쓴다.
-/
namespace KoreaConstitution.Ch04Executive

open KoreaConstitution

/-- 권한이나 의무 한 건은 core 의 `Competence`를 쓴다.
    예전 필드 `act`, `mandatory`는 core 의 읽기용 함수(`Competence.act`, `Competence.mandatory`)로 남아 있다.
    의무("하여야 한다", "둔다", "한다")는 `modality := .duty`, 재량("할 수 있다")은 기본값 `.power`. -/
abbrev Power := Competence

/-- 위임 자리 비교용 키 (Text.Checks 의 공통 키) -/
abbrev SiteKey := Text.SiteKey

def siteKey (s : Text.DelegationSite) : SiteKey := Text.textSiteKey s

def delegatedKey {α : Type} (d : Delegated α) : SiteKey := Text.siteKey d

/-- 조문 r 의 "지체없이" (core `OpenNorm.promptly`) -/
-- REVIEW: #13
abbrev promptly (r : Ref) : OpenNorm := OpenNorm.promptly r

end KoreaConstitution.Ch04Executive
