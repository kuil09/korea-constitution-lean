import KoreaConstitution.Core.Refs
/-!
# 개방적 규범: 이름 붙은 불투명 술어

인간의 존엄(제10조), 비례원칙(제37조 ②) 같은 문언은 참·거짓을 헌법 문언만으로 정할 수 없다.

설계 선택: `opaque`.
* `Situation`은 불투명 타입이고, `Holds : OpenNorm → Situation → Prop`은 불투명 상수다.
  `opaque`는 공리를 추가하지 않는다(`#print axioms`에 나타나지 않는다). 대신 정의를 펼칠 수 없어서
  `Holds n s`에 대해서는 어떤 내용도 증명할 수 없다. 이게 의도다: 해석 없이 결론이 나오면 안 된다.
* 규범은 `OpenNorm` 값(근거 조문, 이름, 원문 문구)으로 만든다. 장 작업자는 core를 고치지 않고
  자기 파일에서 `OpenNorm`을 새로 정의하면 된다.
* 해석(헌재 판례, 학설)을 쓰고 싶으면 `Interpretation` 구조를 인자로 받아 그 안에서 결론을 낸다.
  해석은 공리가 아니라 가정으로 들어가므로 어떤 정리가 어떤 해석에 기대는지 타입에 드러난다.

다른 선택지와 비교: 구조체 매개변수(모든 술어를 필드로 가진 큰 `Interpretation`)만 쓰면 장마다 같은 구조를
고쳐야 해서 병렬 작업이 막힌다. 그래서 이름은 `opaque`로, 해석은 국소 가정으로 나눴다.
-/
namespace KoreaConstitution

/-- 사실관계 일반 (불투명). 구체적인 국가 작용·사건·법률 등을 가리킨다. -/
opaque Situation : Type

/-- 개방적 규범 하나 -/
structure OpenNorm where
  ref : Ref
  /-- 짧은 이름 (영문 식별자와 같은 뜻의 한국어) -/
  name : String
  /-- 근거 문구 원문 -/
  text : String
  deriving DecidableEq, Repr, Inhabited

/-- 상황 s 에서 규범 n 이 충족되는가 (불투명) -/
opaque OpenNorm.Holds (n : OpenNorm) (s : Situation) : Prop

/-- 해석: 특정 규범들에 대해 (판례·학설이 주는) 충분조건이나 필요조건을 가정으로 묶는다.
    `sufficient p`는 "p 이면 규범 충족"이라는 해석상 주장이다. 공리가 아니라 값이다. -/
structure Interpretation (n : OpenNorm) where
  /-- 출처 (판례 번호, 학설) -/
  source : String
  sufficient : (Situation → Prop) → Prop
  sound : ∀ p, sufficient p → ∀ s, p s → n.Holds s

namespace OpenNorm
/-- 제10조 인간으로서의 존엄과 가치 -/
-- REVIEW: #3
def dignity : OpenNorm :=
  { ref := art 10, name := "인간의 존엄과 가치", text := "모든 국민은 인간으로서의 존엄과 가치를 가지며" }
/-- 제37조 ② 필요한 경우 (비례원칙의 근거로 읽힌다) -/
-- REVIEW: #3
def necessity : OpenNorm :=
  { ref := art 37 2, name := "필요한 경우에 한하여", text := "국가안전보장ㆍ질서유지 또는 공공복리를 위하여 필요한 경우에 한하여" }
/-- 제37조 ② 본질적 내용 침해 금지 -/
-- REVIEW: #3
def essenceIntact : OpenNorm :=
  { ref := art 37 2, name := "본질적인 내용을 침해하지 아니함", text := "제한하는 경우에도 자유와 권리의 본질적인 내용을 침해할 수 없다" }
/-- 조문 r 의 "지체없이" (제53조 ⑥, 제76조 ③⑤, 제77조 ④ 등). 기간이 숫자로 정해지지 않은 개방적 시간 문구다. -/
-- REVIEW: #13
def promptly (r : Ref) : OpenNorm := { ref := r, name := "지체없이", text := "지체없이" }
end OpenNorm

end KoreaConstitution
