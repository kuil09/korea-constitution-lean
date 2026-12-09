import KoreaConstitution.Core.Refs
/-!
# 법률 위임 자리표시

헌법이 "법률로 정한다", "법률이 정하는 바에 의하여"로 넘긴 내용은 헌법 계층에서 값을 정할 수 없다.
설계:
* `Delegated α`: 헌법이 법률에 맡긴 사항 하나. `α`는 법률이 채워야 할 값의 모양이다
  (예: 국회의원 정수의 하한만 헌법에 있고 정확한 수는 법률 → `Delegated Nat`).
* `Statute d`: 그 위임을 채우는 법률 계층의 값. 헌법 정리는 `(s : Statute d)`를 인자로 받아
  "어떤 법률이 와도" 성립하는 것만 증명한다. 공리로 값을 정하지 않는다.
* `Statute.Respects`: 헌법이 위임에 건 조건(예: "200인 이상")을 법률 값이 지키는지.
-/
namespace KoreaConstitution

/-- 위임 문구의 종류 (텍스트 계층의 `DelegationKind`와 같은 분류) -/
inductive DelegationPhrase
  | byStatute            -- 법률로 정한다
  | asStatuteProvides    -- 법률이 정하는 바에 의하여
  | statuteDefined       -- 법률이 정하는/정한 …
  | byStatuteMeans       -- 법률로써, 법률에 의하여
  | presidentialDecree   -- 대통령령
  | ministerialOrdinance -- 총리령·부령
  | internalRules        -- 규칙 제정권
  | internationalLaw     -- 국제법과 조약이 정하는 바에 의하여 (제6조 ②). 법률 위임이 아니라 국제법에 맡김
  deriving DecidableEq, Repr, Inhabited

/-- 헌법이 법률에 맡긴 사항 -/
-- REVIEW: #25
structure Delegated (α : Type) where
  ref : Ref
  phrase : DelegationPhrase
  /-- 맡긴 사항 (한국어 한 줄) -/
  matter : String
  /-- 헌법이 직접 건 조건. 없으면 `fun _ => True`. -/
  constraint : α → Prop := fun _ => True

/-- 위임을 채우는 법률 계층의 값 -/
-- REVIEW: #85
structure Statute {α : Type} (d : Delegated α) where
  value : α
  /-- 근거 법률 조문 (예: "공직선거법 제21조 ①") -/
  source : String

/-- 법률 값이 헌법 조건을 지키는가 -/
def Statute.Respects {α : Type} {d : Delegated α} (s : Statute d) : Prop := d.constraint s.value

end KoreaConstitution
