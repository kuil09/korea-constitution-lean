import KoreaConstitution.Core.Organs
import KoreaConstitution.Core.Rights
/-!
# 권한·의무 배분 기록

"누가 무엇을 할 수 있거나 해야 하는가"를 장마다 같은 모양으로 적는 공통 기록.
병렬 작업에서 단위마다 따로 만든 Actor/Bearer, Modality, Competence/Allocation/Power/Provision/Duty 를 하나로 합쳤다.

* `Actor`: 기관(`Organ`), 직위(`Office`), 기본권 주체 문구(`Holder`) 가운데 하나. `Bearer`는 같은 타입의 별칭.
* `Modality`: 조문 문구의 양태.
* `Competence`: 한 건의 배분. `Allocation`은 같은 타입의 별칭.
  예전 필드 이름(`act`, `subject`, `bearer`, `mandatory`)은 읽기용 함수로 남겼다.
-/
namespace KoreaConstitution

/-- 권한·의무의 주체 -/
inductive Actor
  | organ (o : Organ)
  | office (o : Office)
  /-- 기본권 주체 문구로 지정되는 사람들 ("모든 국민은 … 의무를 진다") -/
  | holder (h : Holder)
  deriving DecidableEq, Repr, Inhabited

/-- 같은 타입의 별칭 (제1·2·9장에서 쓰던 이름) -/
abbrev Bearer := Actor

/-- 조문 문구의 양태 -/
inductive Modality
  /-- "할 수 있다", "권한을 가진다" -/
  | power
  /-- "속한다", "가진다" (권한의 귀속) -/
  | vests
  /-- "하여야 한다", "의무를 진다", "둔다" -/
  | duty
  /-- "노력하여야 한다" -/
  | effortDuty
  /-- "할 수 없다", "아니한다" (금지) -/
  | prohibition
  /-- "책임을 지지 아니한다", "체포되지 아니한다" -/
  | immunity
  /-- "받는다", "청구할 수 있다" -/
  | entitlement
  /-- "보장한다", "보장된다", "인정된다" -/
  | guarantee
  deriving DecidableEq, Repr, Inhabited

/-- 권한·의무 한 건 -/
structure Competence where
  ref : Ref
  holder : Actor
  modality : Modality := .power
  /-- 내용 (한국어 한 줄) -/
  what : String
  /-- 상대방 -/
  toward : Option Actor := none
  /-- 누구의 제청·건의·요구로 -/
  onProposalOf : Option Actor := none
  /-- 누구의 동의·의결·승인을 얻어 -/
  consentOf : Option Actor := none
  /-- 누구의 신청에 의하여 (제12조 ③ 검사의 신청) -/
  onApplicationOf : Option Actor := none
  deriving DecidableEq, Repr, Inhabited

/-- 같은 타입의 별칭 (제1·2장에서 쓰던 이름) -/
abbrev Allocation := Competence

/-- 네 필드만으로 만드는 줄임 -/
def Competence.simple (ref : Ref) (holder : Actor) (modality : Modality) (what : String) : Competence :=
  { ref := ref, holder := holder, modality := modality, what := what }

/-- 의무인가 (제4장에서 쓰던 `mandatory`) -/
def Competence.mandatory (c : Competence) : Bool := c.modality == .duty
/-- 행위 (제4장에서 쓰던 `act`) -/
abbrev Competence.act (c : Competence) : String := c.what
/-- 주체 (제5장에서 쓰던 `subject`) -/
abbrev Competence.subject (c : Competence) : Actor := c.holder
/-- 주체 (제1·2·9장에서 쓰던 `bearer`) -/
abbrev Competence.bearer (c : Competence) : Actor := c.holder

end KoreaConstitution
