import KoreaConstitution.Core.OpenTexture
import KoreaConstitution.Core.Delegation
/-!
# 기본권과 제한 도식

기본권은 `Right` 값(주체, 근거, 원문)으로 적고, 침해 여부는 `OpenNorm`처럼 불투명하다.
제37조 ②의 제한 도식만 구조로 적는다: 법률로써, 목적이 셋 중 하나, 필요한 경우, 본질적 내용 침해 없음.
앞의 둘은 판정 가능한 데이터이고, 뒤의 둘은 불투명 술어다.
-/
namespace KoreaConstitution

/-- 기본권의 주체 문구 -/
inductive Holder
  | allCitizens   -- 모든 국민은
  | anyone        -- 누구든지
  | citizensBy    -- 국민은 (법률이 정하는 바에 의하여 등 조건부)
  | foreigners    -- 외국인 (제6조 ②)
  | specific (who : String) -- 형사피고인, 근로자 등
  deriving DecidableEq, Repr, Inhabited

structure Right where
  ref : Ref
  name : String
  holder : Holder
  text : String
  deriving DecidableEq, Repr, Inhabited

/-- 제37조 ②의 목적 -/
inductive RestrictionPurpose | nationalSecurity | publicOrder | publicWelfare
  deriving DecidableEq, Repr, Inhabited

/-- 기본권 제한 한 건 -/
structure Restriction where
  right : Right
  /-- 법률로써 하는가 (법률 근거) -/
  byStatute : Bool
  /-- 표방한 목적 (없으면 none) -/
  purpose : Option RestrictionPurpose
  /-- 제한이 일어나는 상황 -/
  situation : Situation

/-- 제37조 ②가 허용하는 제한인가. 뒤의 두 조건은 불투명 술어라서 해석 없이는 증명할 수 없다. -/
def Restriction.Permitted (r : Restriction) : Prop :=
  r.byStatute = true
  ∧ r.purpose.isSome
  ∧ OpenNorm.necessity.Holds r.situation
  ∧ OpenNorm.essenceIntact.Holds r.situation

/-- 판정 가능한 부분만으로 나오는 결론: 법률 근거가 없으면 허용되지 않는다. -/
theorem Restriction.not_permitted_without_statute (r : Restriction) (h : r.byStatute = false) :
    ¬ r.Permitted := by
  intro hp; rw [hp.1] at h; exact Bool.noConfusion h

/-- 목적이 없으면 허용되지 않는다. -/
theorem Restriction.not_permitted_without_purpose (r : Restriction) (h : r.purpose = none) :
    ¬ r.Permitted := by
  intro hp; have := hp.2.1; rw [h] at this; exact Bool.noConfusion this

/-- 제37조 ② 위에 조문별 금지를 더한 허용 판정 (예: 제21조 ② 허가·검열 금지, 제13조 ② 소급입법 금지).
    extra 는 그 조문이 추가로 요구하는 조건이다. -/
def Restriction.PermittedWith (r : Restriction) (extra : Prop) : Prop := r.Permitted ∧ extra

theorem Restriction.PermittedWith.permitted {r : Restriction} {e : Prop} (h : r.PermittedWith e) :
    r.Permitted := h.1

theorem Restriction.not_permittedWith_of_not {r : Restriction} {e : Prop} (h : ¬ e) :
    ¬ r.PermittedWith e := fun hp => h hp.2

end KoreaConstitution
