import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제8장 지방자치

작업 단위: 2개조 (증명 0, 구조 2, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch08LocalAutonomy

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (117, .structureOnly),
  (118, .structureOnly)]

theorem workList_matches : workList = Text.classesOfChapter 8 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := []

/-!
## 제117조 [구조]

①지방자치단체는 주민의 복리에 관한 사무를 처리하고 재산을 관리하며, 법령의 범위 안에서 자치에 관한 규정을 제정할 수 있다.
②지방자치단체의 종류는 법률로 정한다.
-/

/-!
## 제118조 [구조]

①지방자치단체에 의회를 둔다.
②지방의회의 조직ㆍ권한ㆍ의원선거와 지방자치단체의 장의 선임방법 기타 지방자치단체의 조직과 운영에 관한 사항은 법률로 정한다.
-/

end KoreaConstitution.Ch08LocalAutonomy
