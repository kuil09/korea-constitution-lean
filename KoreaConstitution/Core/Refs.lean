/-!
# 조문 참조

모든 형식화 항목은 자신이 근거로 하는 조문을 `Ref`로 단다. 참조가 실제 조문을 가리키는지는
`KoreaConstitution.Text.Checks`의 `Ref.Exists`로 확인한다.
-/
namespace KoreaConstitution

/-- 본문인지 부칙인지 -/
inductive Part | main | addenda
  deriving DecidableEq, Repr, Inhabited

/-- 조·항·호 참조. `para = 0`이면 조 전체(또는 항 번호 없는 조), `item = 0`이면 항 전체. -/
structure Ref where
  part : Part := .main
  art : Nat
  para : Nat := 0
  item : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- 본문 조 참조: `art 53`, `art 53 4`, `art 89 0 16` -/
def art (a : Nat) (p : Nat := 0) (i : Nat := 0) : Ref := { art := a, para := p, item := i }

/-- 부칙 조 참조 -/
def addendum (a : Nat) (p : Nat := 0) : Ref := { part := .addenda, art := a, para := p }

end KoreaConstitution
