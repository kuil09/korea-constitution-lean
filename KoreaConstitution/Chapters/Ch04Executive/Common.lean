import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제4장 공통: 행위자, 권한, 위임 자리 키

core에 없는 것은 이 파일에 지역 대체물로 둔다 (`Ch04Executive.lean` 맨 위 CORE-REQUEST 참조).
-/
namespace KoreaConstitution.Ch04Executive

open KoreaConstitution

/-- 권한·의무의 주체. core의 `Organ`, `Office`를 감싸고, core에 없는 직위만 지역 생성자로 둔다.
    지역 생성자(`formerPresident`, `immediatePastPresident`, `presidentElect`)는 CORE-REQUEST 대상이다. -/
inductive Actor
  | organ (o : Organ)
  | office (o : Office)
  /-- 전직대통령 (제85조). core에 없음 -/
  | formerPresident
  /-- 직전대통령 (제90조 ②). core에 없음 -/
  | immediatePastPresident
  /-- 대통령 당선자 (제68조 ②). core에 없음 -/
  | presidentElect
  deriving DecidableEq, Repr, Inhabited

/-- 권한이나 의무 한 건: 누가, 무엇을, 누구의 제청·동의를 거쳐서, 재량인지 의무인지. -/
structure Power where
  ref : Ref
  holder : Actor
  /-- 행위 (한국어 한 줄) -/
  act : String
  /-- 제청 -/
  onProposalOf : Option Actor := none
  /-- 동의·승인을 얻어야 하는 기관 -/
  consentOf : Option Actor := none
  /-- 의무("하여야 한다", "둔다", "한다")면 true, 재량("할 수 있다")이면 false -/
  mandatory : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- 위임 자리 비교용 키: 조문 참조와 문구 종류 -/
abbrev SiteKey := Ref × DelegationPhrase

def phraseOfKind : Text.DelegationKind → DelegationPhrase
  | .byStatute => .byStatute
  | .asStatuteProvides => .asStatuteProvides
  | .statuteDefined => .statuteDefined
  | .byStatuteMeans => .byStatuteMeans
  | .presidentialDecree => .presidentialDecree
  | .ministerialOrdinance => .ministerialOrdinance
  | .internalRules => .internalRules

def siteKey (s : Text.DelegationSite) : SiteKey :=
  ({ part := s.part, art := s.article, para := s.paragraph, item := s.item }, phraseOfKind s.kind)

def delegatedKey {α : Type} (d : Delegated α) : SiteKey := (d.ref, d.phrase)

/-- 군인 신분 (제86조 ③, 제87조 ④) -/
inductive MilitaryStatus
  | civilian
  | activeDuty
  | discharged
  deriving DecidableEq, Repr, Inhabited

/-- 제86조 ③, 제87조 ④ "현역을 면한 후가 아니면 … 임명될 수 없다" -/
def MilitaryStatus.Appointable : MilitaryStatus → Bool
  | .activeDuty => false
  | _ => true

/-- 조문 r 의 "지체없이" (개방적 시간 문구). `Holds`는 가정으로만 쓴다. -/
def promptly (r : Ref) : OpenNorm := { ref := r, name := "지체없이", text := "지체없이" }

end KoreaConstitution.Ch04Executive
