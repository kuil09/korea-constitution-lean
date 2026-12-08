import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
/-!
# 제6장 헌법재판소

작업 단위: 3개조 (증명 3, 구조 0, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 `KoreaConstitution.Text`에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.
-/
namespace KoreaConstitution.Ch06ConstitutionalCourt

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (111, .provable),
  (112, .provable),
  (113, .provable)]

theorem workList_matches : workList = Text.classesOfChapter 6 := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := []

/-!
## 제111조 [증명]

①헌법재판소는 다음 사항을 관장한다.
  1. 법원의 제청에 의한 법률의 위헌여부 심판
  2. 탄핵의 심판
  3. 정당의 해산 심판
  4. 국가기관 상호간, 국가기관과 지방자치단체간 및 지방자치단체 상호간의 권한쟁의에 관한 심판
  5. 법률이 정하는 헌법소원에 관한 심판
②헌법재판소는 법관의 자격을 가진 9인의 재판관으로 구성하며, 재판관은 대통령이 임명한다.
③제2항의 재판관중 3인은 국회에서 선출하는 자를, 3인은 대법원장이 지명하는 자를 임명한다.
④헌법재판소의 장은 국회의 동의를 얻어 재판관 중에서 대통령이 임명한다.
-/

/-!
## 제112조 [증명]

①헌법재판소 재판관의 임기는 6년으로 하며, 법률이 정하는 바에 의하여 연임할 수 있다.
②헌법재판소 재판관은 정당에 가입하거나 정치에 관여할 수 없다.
③헌법재판소 재판관은 탄핵 또는 금고 이상의 형의 선고에 의하지 아니하고는 파면되지 아니한다.
-/

/-!
## 제113조 [증명]

①헌법재판소에서 법률의 위헌결정, 탄핵의 결정, 정당해산의 결정 또는 헌법소원에 관한 인용결정을 할 때에는 재판관 6인 이상의 찬성이 있어야 한다.
②헌법재판소는 법률에 저촉되지 아니하는 범위 안에서 심판에 관한 절차, 내부규율과 사무처리에 관한 규칙을 제정할 수 있다.
③헌법재판소의 조직과 운영 기타 필요한 사항은 법률로 정한다.
-/

/-! ## 형식화: 제113조 ① (이전 시제품에서 옮김) -/

/-- 제113조 ①: 위헌·탄핵·정당해산·헌법소원 인용은 재판관 6인 이상 찬성. Vote.seated 는 심판에 참여한 재판관 수. -/
def upholdQuorum : Quorum :=
  { attendance := none, approval := .atLeast 6, base := .seated, ref := art 113 1 }

/-- 재판관이 6명뿐이면 인용 결정은 만장일치일 때만 가능 -/
theorem six_sitting_needs_unanimity (v : Vote) (hw : v.WellFormed) (hs : v.seated = 6)
    (h : upholdQuorum.Passes v) : v.yes = 6 := by
  simp [upholdQuorum, Quorum.Passes] at h; omega

/-- 재판관이 5명 이하면 인용 결정은 불가능 -/
theorem five_sitting_impossible (v : Vote) (hw : v.WellFormed) (hs : v.seated ≤ 5) :
    ¬ upholdQuorum.Passes v := by
  simp [upholdQuorum, Quorum.Passes]; omega


end KoreaConstitution.Ch06ConstitutionalCourt
