import KoreaConstitution.Core.Refs
/-!
# 텍스트 계층의 타입

조문 원문을 Lean 데이터로 담는 타입. 실제 데이터는 `scripts/gen_text.py`가 `Data.lean`에 생성한다.
-/
namespace KoreaConstitution.Text

/-- 호 (1., 2., ...) -/
structure Item where
  num : Nat
  text : String
  deriving DecidableEq, Repr, Inhabited

/-- 항 (①, ②, ...). 항 번호가 없는 조는 `num = 0`인 항 하나로 담는다. -/
structure Paragraph where
  num : Nat
  text : String
  items : List Item
  deriving DecidableEq, Repr, Inhabited

/-- 조. `chapter`는 부칙이면 0. `sec`은 절(없으면 0), `subsec`은 관(없으면 0). -/
structure Article where
  part : Part
  num : Nat
  chapter : Nat
  sec : Nat
  subsec : Nat
  paragraphs : List Paragraph
  deriving DecidableEq, Repr, Inhabited

/-- 장·절·관 제목 -/
structure Division where
  chapter : Nat
  sec : Nat
  subsec : Nat
  title : String
  deriving DecidableEq, Repr, Inhabited

/-- 전문과 그 날짜 줄 -/
structure Preamble where
  text : String
  date : String
  deriving DecidableEq, Repr, Inhabited

/-- 이전 분석의 3분류.
* `provable`: 정족수·기간·임기·절차처럼 정리로 증명할 수 있는 조 (분석의 A)
* `structureOnly`: 권한·기관 관계·위임 구조만 형식화하는 조 (B)
* `predicateOnly`: 개방적 문언이라 이름 붙은 불투명 술어로만 담는 조 (C) -/
inductive ArticleClass | provable | structureOnly | predicateOnly
  deriving DecidableEq, Repr, Inhabited

/-- 위임 문구의 종류 -/
inductive DelegationKind
  /-- "법률로 정한다" -/
  | byStatute
  /-- "법률이 정하는 바에 의하여" -/
  | asStatuteProvides
  /-- "법률이 정하는 …", "법률이 정한 …" (대상을 법률이 정함) -/
  | statuteDefined
  /-- "법률로써", "법률에 의하여", "법률에 의한" -/
  | byStatuteMeans
  /-- 대통령령 -/
  | presidentialDecree
  /-- 총리령·부령 -/
  | ministerialOrdinance
  /-- 국회·대법원·헌재·선관위 등의 규칙 제정권 -/
  | internalRules
  deriving DecidableEq, Repr, Inhabited

/-- 텍스트에서 찾은 위임 문구 한 자리. `paragraph`·`item`이 0이면 번호 없음. -/
structure DelegationSite where
  part : Part
  article : Nat
  paragraph : Nat
  item : Nat
  kind : DelegationKind
  phrase : String
  deriving DecidableEq, Repr, Inhabited

end KoreaConstitution.Text
