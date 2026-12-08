import KoreaConstitution.Core
import KoreaConstitution.Text.Checks
-- CORE-REQUEST: civil (year, month, day) dates and their conversion to Date (Core/Time.lean says Date has no calendar conversion, but 부칙 제1조 and the 전문 date line are civil dates). Stand-in: Addenda.CivilDate with toDate (days-from-civil, proleptic Gregorian).
-- CORE-REQUEST: Decidable instances for Within, AtLeastAfter, NoLaterThanBefore (Core/Time.lean). Stand-in: local instances in Addenda.
-- CORE-REQUEST: Date.lt / Date.le unfolding lemmas (a < b ↔ a.day < b.day). Stand-in: Addenda.date_lt_iff, date_le_iff.
-- CORE-REQUEST: a shared "handover at a switch date" notion (old body acts strictly before the date, new one from it) used by 부칙 제3조 ②, 제4조 ①, 제6조. Stand-in: Addenda.BeforeSwitch / FromSwitch.
/-!
# 부칙

작업 단위: 6개조 (증명 3, 구조 3, 술어 0).
규칙은 CONTRIBUTING.md. 조문 원문은 'KoreaConstitution.Text'에 있고 아래 주석은 읽기 편하게 옮긴 사본이다.

방침
* 날짜는 '시행일', '공포일'처럼 헌법이 이름 붙인 날에서 센다. 1988년 2월 25일(부칙 제1조)과 전문의 날짜줄
  1987년 10월 29일만 본문에서 읽어 'CivilDate'로 적고, 그 밖의 실제 사건 날짜는 'example'에만 둔다.
* 월 단위 기간(부칙 제3조 ① 6월)은 어떤 달력에서나 성립하는 정리로만 말한다. 'Calendar.naive'는 예시에만 쓴다.
* 교체일 앞뒤의 두 상태는 'BeforeSwitch'와 'FromSwitch'로 적고, 빈틈도 겹침도 없다는 정리를 조마다 둔다.
-/
namespace KoreaConstitution.Addenda

open KoreaConstitution

/-- 이 단위의 조문과 분류. 분류를 바꾸려면 source/classification.csv를 고치고 생성기를 다시 돌린다. -/
def workList : List (Nat × Text.ArticleClass) := [
  (1, .provable),
  (2, .provable),
  (3, .provable),
  (4, .structureOnly),
  (5, .structureOnly),
  (6, .structureOnly)]

theorem workList_matches : workList = Text.addendaClasses := by decide +kernel

/-- 완료한 조 번호. CONTRIBUTING.md의 완료 기준을 채운 조만 넣는다. -/
def done : List Nat := [1, 2, 3, 4, 5, 6]

/-! ## 지역 도구 -/

theorem date_lt_iff (a b : Date) : a < b ↔ a.day < b.day := Iff.rfl
theorem date_le_iff (a b : Date) : a ≤ b ↔ a.day ≤ b.day := Iff.rfl

instance (cal : Calendar) (t : Date) (s : Span) (d : Date) : Decidable (NoLaterThanBefore cal t s d) :=
  inferInstanceAs (Decidable (cal.add t s ≤ d))
instance (cal : Calendar) (a : Date) (s : Span) (t : Date) : Decidable (Within cal a s t) :=
  inferInstanceAs (Decidable (a ≤ t ∧ t ≤ cal.add a s))

/-- 달력 날짜. 헌법 본문이 말하는 날짜(부칙 제1조의 시행일, 전문의 날짜줄)를 적기 위한 것이다. -/
structure CivilDate where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

/-- 그레고리력 날짜를 'Date'(일수)로: 0000년 3월 1일부터 센 일수 (days-from-civil). 법적 규칙이 아니라 산술이다. -/
def CivilDate.toDate (c : CivilDate) : Date :=
  let y := if c.month ≤ 2 then c.year - 1 else c.year
  let era := y / 400
  let yoe := y - era * 400
  let mp := (c.month + 9) % 12
  let doy := (153 * mp + 2) / 5 + c.day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  ⟨era * 146097 + doe⟩

/-- 기간과 근거 -/
structure Timing where
  ref : Ref
  span : Span
  deriving DecidableEq, Repr

/-- 교체일 s 앞: 종전 것이 직무를 행한다 (s 전일까지) -/
def BeforeSwitch (s t : Date) : Prop := t < s
/-- 교체일 s 부터: 새 것이 직무를 행한다 -/
def FromSwitch (s t : Date) : Prop := s ≤ t

instance (s t : Date) : Decidable (BeforeSwitch s t) := inferInstanceAs (Decidable (t < s))
instance (s t : Date) : Decidable (FromSwitch s t) := inferInstanceAs (Decidable (s ≤ t))

/-- 어느 날이든 종전과 새 것 가운데 정확히 하나만 직무를 행한다: 빈틈도 겹침도 없다. -/
theorem switch_exclusive (s t : Date) : BeforeSwitch s t ↔ ¬ FromSwitch s t := by
  simp only [BeforeSwitch, FromSwitch, date_lt_iff, date_le_iff]; omega

/-! ## 부칙 제1조 [증명] 시행일 -/

/-- 부칙 제1조 (시행일 문언의 근거) -/
def enforcementRef : Ref := addendum 1

/-- 부칙 제1조: 전문의 날짜줄 = 공포일 1987년 10월 29일 -/
def promulgationCivil : CivilDate := ⟨1987, 10, 29⟩
/-- 부칙 제1조: 시행일 1988년 2월 25일 -/
def enforcementCivil : CivilDate := ⟨1988, 2, 25⟩

def promulgationDate : Date := promulgationCivil.toDate
def enforcementDate : Date := enforcementCivil.toDate

-- 위 날짜는 원문 그대로다
#guard Text.preamble.date == "1987년 10월 29일"
#guard Text.quotes (addendum 1) "1988년 2월 25일부터 시행한다"

/-- 시행 중인가: 시행일부터 (시행일 당일 포함). Reading: "1988년 2월 25일부터"는 그날을 포함한다. -/
def InForce (t : Date) : Prop := enforcementDate ≤ t

instance (t : Date) : Decidable (InForce t) := inferInstanceAs (Decidable (enforcementDate ≤ t))

/-- 부칙 제1조 단서가 시행 전에 할 수 있다고 한 준비 -/
inductive Preparation
  | enactStatute        -- 이 헌법을 시행하기 위하여 필요한 법률의 제정
  | amendStatute        -- 같은 법률의 개정
  | presidentialElection -- 이 헌법에 의한 대통령 선거
  | assemblyElection     -- 이 헌법에 의한 국회의원 선거
  | otherPreparation     -- 기타 이 헌법시행에 관한 준비
  deriving DecidableEq, Repr

inductive Act
  | preparation (p : Preparation)
  /-- 준비가 아닌, 이 헌법에 따른 권한 행사 -/
  | exerciseOfPower
  deriving DecidableEq, Repr

/-- 부칙 제1조: 시행 전에는 준비만 할 수 있고, 그 밖의 행위는 시행일부터 할 수 있다. -/
def ActPermitted (a : Act) (t : Date) : Prop :=
  InForce t ∨ ∃ p, a = Act.preparation p

instance (a : Act) (t : Date) : Decidable (ActPermitted a t) :=
  match a with
  | .preparation p => isTrue (Or.inr ⟨p, rfl⟩)
  | .exerciseOfPower =>
    if h : InForce t then isTrue (Or.inl h)
    else isFalse (fun hp => hp.elim h (fun ⟨_, hq⟩ => Act.noConfusion hq))

/-- 시행일은 공포일 119일 뒤다 (본문에서 읽은 두 날짜의 차). -/
theorem addendum1_gap_from_promulgation :
    enforcementDate.day - promulgationDate.day = 119 := by decide

theorem addendum1_promulgation_before_enforcement : promulgationDate < enforcementDate := by decide

/-- 시행일 당일부터 시행 중이다 -/
theorem addendum1_in_force_on_enforcement_day : InForce enforcementDate := Nat.le_refl _

theorem addendum1_in_force_iff (t : Date) : InForce t ↔ ¬ (t < enforcementDate) := by
  simp only [InForce, date_le_iff, date_lt_iff]; omega

/-- 시행일 전에는 시행 중이 아니다 -/
theorem addendum1_not_in_force_before (t : Date) (h : t < enforcementDate) : ¬ InForce t :=
  fun hi => (addendum1_in_force_iff t).mp hi h

/-- 시행 중인 상태는 이후 계속된다 -/
theorem addendum1_in_force_monotone (t u : Date) (h : InForce t) (htu : t ≤ u) : InForce u := by
  simp only [InForce, date_le_iff] at *; omega

/-- 시행일 전날은 시행 중이 아니다 (시행일 바로 전날) -/
theorem addendum1_day_before_not_in_force : ¬ InForce ⟨enforcementDate.day - 1⟩ := by decide

/-- 부칙 제1조 단서: 준비는 시행 전에도 언제든 할 수 있다. -/
theorem addendum1_preparation_allowed_before (p : Preparation) (t : Date) (_h : t < enforcementDate) :
    ActPermitted (.preparation p) t := Or.inr ⟨p, rfl⟩

/-- 부칙 제1조: 시행 전에는 준비 아닌 권한 행사를 할 수 없다. -/
theorem addendum1_other_acts_wait (t : Date) (h : t < enforcementDate) :
    ¬ ActPermitted .exerciseOfPower t := by
  rintro (hi | ⟨p, hp⟩)
  · exact addendum1_not_in_force_before t h hi
  · cases hp

/-- 시행일부터는 모든 행위가 허용된다. -/
theorem addendum1_everything_from_enforcement (a : Act) (t : Date) (h : InForce t) : ActPermitted a t :=
  Or.inl h

theorem addendum1_permitted_before_iff (a : Act) (t : Date) (h : t < enforcementDate) :
    ActPermitted a t ↔ ∃ p, a = Act.preparation p := by
  constructor
  · rintro (hi | hp)
    · exact absurd hi (addendum1_not_in_force_before t h)
    · exact hp
  · intro hp; exact Or.inr hp

-- 예시: 실제 사건 날짜 (예시일 뿐 정리의 가정이 아니다)
example : promulgationDate.day + 119 = enforcementDate.day := by decide
example : (CivilDate.toDate ⟨1988, 2, 26⟩).day = enforcementDate.day + 1 := by decide
example : (CivilDate.toDate ⟨1988, 3, 1⟩).day = enforcementDate.day + 5 := by decide -- 1988은 윤년이라 2월 29일이 있다
example : InForce (CivilDate.toDate ⟨1988, 2, 25⟩) := by decide
example : ¬ InForce (CivilDate.toDate ⟨1988, 2, 24⟩) := by decide

/-! ## 부칙 제2조 [증명] 최초 대통령 -/

/-- 부칙 제2조 ①: 선거는 시행일 40일 전까지 -/
def presidentialElectionLead : Timing := ⟨addendum 2 1, .days 40⟩

/-- 부칙 제2조 ①: 최초의 대통령선거는 시행일 40일 전까지 실시한다.
    Reading A (기본): 'NoLaterThanBefore'. 시행일로부터 정확히 40일 전에 실시한 선거도 적법하다 ("까지"는 그날을 포함). -/
def ElectionTimely (cal : Calendar) (t : Date) : Prop :=
  NoLaterThanBefore cal t presidentialElectionLead.span enforcementDate

/-- 읽기 B: 시행일과의 사이가 40일을 넘어야 한다 (40일 전 당일은 제외). -/
def ElectionTimelyStrict (t : Date) : Prop :=
  t.day + 40 < enforcementDate.day

instance (cal : Calendar) (t : Date) : Decidable (ElectionTimely cal t) :=
  inferInstanceAs (Decidable (NoLaterThanBefore cal t presidentialElectionLead.span enforcementDate))
instance (t : Date) : Decidable (ElectionTimelyStrict t) :=
  inferInstanceAs (Decidable (t.day + 40 < enforcementDate.day))

/-- 부칙 제2조 ②: 최초 대통령의 임기는 시행일부터 개시한다. -/
def firstPresidentTermStart : Date := enforcementDate

def FirstPresidentInOffice (t : Date) : Prop := firstPresidentTermStart ≤ t

instance (t : Date) : Decidable (FirstPresidentInOffice t) :=
  inferInstanceAs (Decidable (firstPresidentTermStart ≤ t))

/-- 어떤 달력에서도: 선거가 적법하다 ⇔ 선거일 + 40일 ≤ 시행일 ('*_passes'에 해당) -/
theorem addendum2_timely_iff (cal : Calendar) (t : Date) :
    ElectionTimely cal t ↔ t.day + 40 ≤ enforcementDate.day := by
  simp only [ElectionTimely, NoLaterThanBefore, presidentialElectionLead, cal.add_days, Date.addDays,
    date_le_iff]

/-- 마지막으로 허용되는 선거일: 시행일 40일 전 (1988년 1월 16일) -/
def latestElectionDay : Date := ⟨enforcementDate.day - 40⟩

theorem addendum2_timely_iff_le_latest (cal : Calendar) (t : Date) :
    ElectionTimely cal t ↔ t ≤ latestElectionDay := by
  have h : 40 ≤ enforcementDate.day := by decide
  rw [addendum2_timely_iff]
  simp only [latestElectionDay, date_le_iff]; omega

/-- 읽기 B는 읽기 A보다 좁다 -/
theorem addendum2_strict_implies_timely (cal : Calendar) (t : Date) (h : ElectionTimelyStrict t) :
    ElectionTimely cal t := by
  rw [addendum2_timely_iff]; unfold ElectionTimelyStrict at h; omega

/-- 두 읽기가 갈리는 날은 정확히 시행일 40일 전 하루뿐이다. -/
theorem addendum2_readings_differ_only_on_latest_day (cal : Calendar) (t : Date) :
    ElectionTimely cal t ∧ ¬ ElectionTimelyStrict t ↔ t = latestElectionDay := by
  have h : 40 ≤ enforcementDate.day := by decide
  rw [addendum2_timely_iff]
  unfold ElectionTimelyStrict latestElectionDay
  constructor
  · rintro ⟨h1, h2⟩
    have e : t.day = enforcementDate.day - 40 := by omega
    cases t; simp only at e; simp only [Date.mk.injEq]; exact e
  · intro ht; subst ht; simp only; omega

/-- 적법한 선거일은 시행일보다 최소 40일 앞선다. -/
theorem addendum2_election_gap (cal : Calendar) (t : Date) (h : ElectionTimely cal t) :
    AtLeastAfter cal t presidentialElectionLead.span enforcementDate := h

theorem addendum2_election_before_term (cal : Calendar) (t : Date) (h : ElectionTimely cal t) :
    t < firstPresidentTermStart := by
  rw [addendum2_timely_iff] at h
  simp only [firstPresidentTermStart, date_lt_iff]; omega

/-- 부칙 제2조 ②: 임기는 시행일에 시작하고 선거일과 무관하다. -/
theorem addendum2_term_starts_on_enforcement : firstPresidentTermStart = enforcementDate := rfl

theorem addendum2_in_office_iff_in_force (t : Date) : FirstPresidentInOffice t ↔ InForce t := Iff.rfl

theorem addendum2_not_in_office_before_enforcement (t : Date) (h : t < enforcementDate) :
    ¬ FirstPresidentInOffice t := addendum1_not_in_force_before t h

/-- 어떤 달력에서도 임기 만료일은 시작일 이후다 (임기 길이는 제70조가 정하므로 인자로 받는다). -/
theorem addendum2_term_end_not_before_start (cal : Calendar) (len : Span) :
    firstPresidentTermStart ≤ cal.add firstPresidentTermStart len := cal.mono _ _

-- 예시 (실제 선거일 1987년 12월 16일은 예시일 뿐이다; 단순 달력, 일 단위라 달력에 무관하다)
example : ElectionTimely Calendar.naive (CivilDate.toDate ⟨1987, 12, 16⟩) := by decide
-- 막 충족: 40일 전 당일, 막 어긋남: 39일 전
example : ElectionTimely Calendar.naive (CivilDate.toDate ⟨1988, 1, 16⟩) := by decide
example : ¬ ElectionTimely Calendar.naive (CivilDate.toDate ⟨1988, 1, 17⟩) := by decide
example : latestElectionDay = CivilDate.toDate ⟨1988, 1, 16⟩ := by decide
-- 읽기 B에서는 40일 전 당일이 어긋난다
example : ¬ ElectionTimelyStrict (CivilDate.toDate ⟨1988, 1, 16⟩) := by decide
example : ElectionTimelyStrict (CivilDate.toDate ⟨1988, 1, 15⟩) := by decide

/-! ## 부칙 제3조 [증명] 최초 국회 -/

/-- 부칙 제3조 ①: 선거는 공포일부터 6월 이내 -/
def assemblyElectionWindow : Timing := ⟨addendum 3 1, .months 6⟩

/-- 부칙 제3조 ① 선거 시기. 달력은 인자다 ('Within': 공포일 ≤ 선거일 ≤ 공포일 + 6월). -/
def AssemblyElectionTimely (cal : Calendar) (t : Date) : Prop :=
  Within cal promulgationDate assemblyElectionWindow.span t

instance (cal : Calendar) (t : Date) : Decidable (AssemblyElectionTimely cal t) :=
  inferInstanceAs (Decidable (Within cal promulgationDate assemblyElectionWindow.span t))

/-- 부칙 제3조 ①: 새 국회의원의 임기는 국회의 최초 집회일부터 -/
def newMemberInOffice (firstSession t : Date) : Prop := FromSwitch firstSession t

/-- 부칙 제3조 ②: 공포 당시 국회의원의 임기는 최초 집회일 전일까지 -/
def incumbentInOffice (firstSession t : Date) : Prop := BeforeSwitch firstSession t

instance (s t : Date) : Decidable (newMemberInOffice s t) := inferInstanceAs (Decidable (FromSwitch s t))
instance (s t : Date) : Decidable (incumbentInOffice s t) := inferInstanceAs (Decidable (BeforeSwitch s t))

/-- 최초 집회일은 선거 뒤다. Reading: "국회의원선거후"는 선거일 당일을 포함하지 않는다. -/
def SessionAfterElection (election firstSession : Date) : Prop := election < firstSession

theorem addendum3_timely_iff (cal : Calendar) (t : Date) :
    AssemblyElectionTimely cal t ↔
      promulgationDate ≤ t ∧ t ≤ cal.add promulgationDate (.months 6) := Iff.rfl

/-- 어떤 달력에서도 선거일은 공포일 이후다 -/
theorem addendum3_election_not_before_promulgation (cal : Calendar) (t : Date)
    (h : AssemblyElectionTimely cal t) : promulgationDate ≤ t := h.1

/-- 어떤 달력에서도 6월의 끝은 공포일 이후이고, 공포일 당일에 선거를 해도 기한 안이다 (창이 비지 않는다). -/
theorem addendum3_window_nonempty (cal : Calendar) :
    AssemblyElectionTimely cal promulgationDate ∧
    AssemblyElectionTimely cal (cal.add promulgationDate (.months 6)) :=
  ⟨⟨Nat.le_refl _, cal.mono _ _⟩, ⟨cal.mono _ _, Nat.le_refl _⟩⟩

/-- 기한 끝날 이후는 기한 밖이다 -/
theorem addendum3_late_election_untimely (cal : Calendar) (t : Date)
    (h : cal.add promulgationDate (.months 6) < t) : ¬ AssemblyElectionTimely cal t := by
  intro ht
  have h2 := ht.2
  have e : assemblyElectionWindow.span = .months 6 := rfl
  rw [e] at h2
  simp only [date_le_iff, date_lt_iff] at *
  omega

/-- 어느 날이든 종전 의원과 새 의원 가운데 정확히 한쪽만 임기 중이다: 공백도 중복도 없다. -/
theorem addendum3_no_gap_no_overlap (s t : Date) :
    incumbentInOffice s t ↔ ¬ newMemberInOffice s t := switch_exclusive s t

/-- 종전 의원의 임기는 최초 집회일 전일까지이고, 새 의원의 임기는 집회일에 시작한다. -/
theorem addendum3_boundary (s : Date) (h : 1 ≤ s.day) :
    incumbentInOffice s ⟨s.day - 1⟩ ∧ ¬ incumbentInOffice s s ∧ newMemberInOffice s s := by
  refine ⟨?_, ?_, Nat.le_refl _⟩
  · simp only [incumbentInOffice, BeforeSwitch, date_lt_iff]; omega
  · simp only [incumbentInOffice, BeforeSwitch, date_lt_iff]; omega

/-- 선거일 당일에도 종전 의원의 임기는 이어진다 (선거 뒤 최초 집회일까지). -/
theorem addendum3_incumbent_serves_through_election (election s : Date) (h : SessionAfterElection election s) :
    incumbentInOffice s election := h

/-- 공포 당시(공포일)에 집회일이 아직 오지 않았다면 그날의 의원은 종전 의원이다. -/
theorem addendum3_incumbent_at_promulgation (s : Date) (h : promulgationDate < s) :
    incumbentInOffice s promulgationDate := h

/-- 새 의원의 임기가 시작한 뒤에는 종전 의원의 임기가 되살아나지 않는다. -/
theorem addendum3_new_members_stay (s t u : Date) (h : newMemberInOffice s t) (htu : t ≤ u) :
    newMemberInOffice s u := by
  simp only [newMemberInOffice, FromSwitch, date_le_iff] at *; omega

-- 예시 (실제 사건 날짜는 예시일 뿐; 단순 달력은 1월 = 30일이므로 6월 = 180일이다)
-- 1988년 4월 26일 총선은 단순 달력 기준으로 정확히 180일째라 막 충족한다
example : AssemblyElectionTimely Calendar.naive (CivilDate.toDate ⟨1988, 4, 26⟩) := by decide
example : ¬ AssemblyElectionTimely Calendar.naive (CivilDate.toDate ⟨1988, 4, 27⟩) := by decide
example : AssemblyElectionTimely Calendar.naive promulgationDate := by decide
example : ¬ AssemblyElectionTimely Calendar.naive ⟨promulgationDate.day - 1⟩ := by decide
-- 최초 집회일 1988년 5월 30일 (예시): 5월 29일까지 종전 의원, 30일부터 새 의원
example : incumbentInOffice (CivilDate.toDate ⟨1988, 5, 30⟩) (CivilDate.toDate ⟨1988, 5, 29⟩) := by decide
example : ¬ incumbentInOffice (CivilDate.toDate ⟨1988, 5, 30⟩) (CivilDate.toDate ⟨1988, 5, 30⟩) := by decide
example : newMemberInOffice (CivilDate.toDate ⟨1988, 5, 30⟩) (CivilDate.toDate ⟨1988, 5, 30⟩) := by decide

/-! ## 부칙 제4조 [구조] 공무원 -/

/-- 시행 당시의 직 -/
inductive Incumbent
  | ordinaryOfficial            -- 이 헌법시행 당시의 공무원
  | enterpriseExecutive         -- 정부가 임명한 기업체의 임원
  | changedAppointmentOfficial  -- 이 헌법에 의하여 선임방법이나 임명권자가 변경된 공무원
  | chiefJustice                -- 대법원장
  | auditChair                  -- 감사원장
  | lowerJudge                  -- 대법원장과 대법원판사가 아닌 법관
  deriving DecidableEq, Repr

inductive Standing
  /-- 이 헌법에 의하여 임명된 것으로 본다 -/
  | deemedAppointed
  /-- 후임자가 선임될 때까지 직무를 행한다 -/
  | holdover
  deriving DecidableEq, Repr

/-- 부칙 제4조 ①: 시행 당시 신분. ②: 법관은 ① 단서에 불구하고 임명된 것으로 본다. -/
def standingAtEnforcement : Incumbent → Standing
  | .ordinaryOfficial => .deemedAppointed
  | .enterpriseExecutive => .deemedAppointed
  | .changedAppointmentOfficial => .holdover
  | .chiefJustice => .holdover
  | .auditChair => .holdover
  | .lowerJudge => .deemedAppointed

/-- 근거: 항별 -/
def standingRef : Incumbent → Ref
  | .lowerJudge => addendum 4 2
  | _ => addendum 4 1

def Incumbent.all : List Incumbent :=
  [.ordinaryOfficial, .enterpriseExecutive, .changedAppointmentOfficial, .chiefJustice, .auditChair, .lowerJudge]

/-- 부칙 제4조 ① 단서: 후임자가 선임되는 날(전일까지) 종전자의 직무가 끝나고 후임자가 시작한다. -/
def holdoverInOffice (successorSelected t : Date) : Prop := BeforeSwitch successorSelected t
def successorInOffice (successorSelected t : Date) : Prop := FromSwitch successorSelected t

instance (s t : Date) : Decidable (holdoverInOffice s t) := inferInstanceAs (Decidable (BeforeSwitch s t))
instance (s t : Date) : Decidable (successorInOffice s t) := inferInstanceAs (Decidable (FromSwitch s t))

/-- 부칙 제4조 ③: 임기 또는 중임제한은 이 헌법에 의하여 최초로 선출 또는 임명된 때부터 적용한다.
    'first'는 그 최초 시점. 그 이전에 시작한 임기는 세지 않는다. -/
def countedTerms (first : Date) (starts : List Date) : Nat :=
  (starts.filter (fun t => decide (first ≤ t))).length

/-- 임기 제한(core의 'Renewal.maxTerms')에 비추어 이미 센 임기 수 'counted' 다음에 임기를 시작할 수 있는가 -/
def TermStartable (r : Renewal) (counted : Nat) : Prop :=
  match r.maxTerms with
  | some k => counted < k
  | Option.none => True

instance (r : Renewal) (n : Nat) : Decidable (TermStartable r n) :=
  match h : r.maxTerms with
  | some k => if hk : n < k then isTrue (by simp [TermStartable, h, hk]) else isFalse (by simp [TermStartable, h, hk])
  | Option.none => isTrue (by simp [TermStartable, h])

theorem addendum4_every_incumbent_classified :
    ∀ i : Incumbent, i ∈ Incumbent.all := by intro i; cases i <;> decide

/-- 대법원장과 감사원장은 후임자가 선임될 때까지 직무를 행한다. -/
theorem addendum4_chief_justice_and_audit_chair_hold_over :
    standingAtEnforcement .chiefJustice = .holdover ∧ standingAtEnforcement .auditChair = .holdover := by decide

/-- 부칙 제4조 ②: 그 밖의 법관은 ① 단서에 불구하고 임명된 것으로 본다. -/
theorem addendum4_lower_judges_deemed_appointed :
    standingAtEnforcement .lowerJudge = .deemedAppointed ∧ standingRef .lowerJudge = addendum 4 2 := by decide

/-- 부칙 제4조: 신분이 달라지는 직은 정확히 선임방법 변경 공무원, 대법원장, 감사원장이다. -/
theorem addendum4_holdover_iff (i : Incumbent) :
    standingAtEnforcement i = .holdover ↔
      (i = .changedAppointmentOfficial ∨ i = .chiefJustice ∨ i = .auditChair) := by
  cases i <;> decide

/-- 어느 날이든 종전자와 후임자 가운데 정확히 한쪽이 직무를 행한다. -/
theorem addendum4_no_vacancy_no_overlap (s t : Date) :
    holdoverInOffice s t ↔ ¬ successorInOffice s t := switch_exclusive s t

/-- 종전자의 임기는 후임자가 선임되는 전일까지다 -/
theorem addendum4_predecessor_term_ends_day_before (s : Date) (h : 1 ≤ s.day) :
    holdoverInOffice s ⟨s.day - 1⟩ ∧ ¬ holdoverInOffice s s := by
  refine ⟨?_, ?_⟩ <;> simp only [holdoverInOffice, BeforeSwitch, date_lt_iff] <;> omega

/-- 부칙 제4조 ③: 최초 선출 전에 시작한 임기는 세지 않는다. -/
theorem addendum4_prior_terms_not_counted (first : Date) (starts : List Date)
    (h : ∀ t ∈ starts, t < first) : countedTerms first starts = 0 := by
  unfold countedTerms
  have : starts.filter (fun t => decide (first ≤ t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    have := h t ht
    simp only [date_lt_iff] at this
    simp only [decide_eq_true_eq, date_le_iff]; omega
  rw [this]; rfl

/-- 부칙 제4조 ③: 이전 임기가 아무리 많아도 새 헌법에서는 한 번의 임기를 시작할 수 있다 (최소 1회 허용하는 임기 규칙이면). -/
theorem addendum4_fresh_start (r : Renewal) (hr : r.maxTerms ≠ some 0) (first : Date) (starts : List Date)
    (h : ∀ t ∈ starts, t < first) : TermStartable r (countedTerms first starts) := by
  rw [addendum4_prior_terms_not_counted first starts h]
  unfold TermStartable
  cases hm : r.maxTerms with
  | none => trivial
  | some k =>
    rw [hm] at hr
    show 0 < k
    have hk : k ≠ 0 := fun e => hr (by rw [e])
    omega

/-- 중임 금지('Renewal.none')라도 새 헌법 아래 첫 임기는 시작할 수 있다. -/
theorem addendum4_no_renewal_still_one_term (first : Date) (starts : List Date)
    (h : ∀ t ∈ starts, t < first) : TermStartable Renewal.none (countedTerms first starts) :=
  addendum4_fresh_start _ (by decide) first starts h

/-- 반대로 새 헌법 아래 임기를 이미 시작했다면 중임 금지는 다시 시작을 막는다. -/
theorem addendum4_no_renewal_blocks_second :
    ¬ TermStartable Renewal.none (countedTerms ⟨10⟩ [⟨10⟩]) := by decide

-- 예시: 이전 헌법 아래 두 번 한 사람도 새 헌법에서는 0으로 센다
example : countedTerms ⟨100⟩ [⟨10⟩, ⟨50⟩] = 0 := by decide
example : countedTerms ⟨100⟩ [⟨10⟩, ⟨100⟩, ⟨120⟩] = 2 := by decide
example : TermStartable Renewal.once 1 := by decide
example : ¬ TermStartable Renewal.once 2 := by decide

/-! ## 부칙 제5조 [구조] 법령과 조약의 효력 -/

inductive InstrumentKind
  | statuteOrOrder  -- 법령
  | treaty          -- 조약
  deriving DecidableEq, Repr

structure Instrument where
  kind : InstrumentKind
  /-- 시행 당시 효력이 있었는가 -/
  inForceAtEnforcement : Bool
  deriving DecidableEq, Repr

/-- 부칙 제5조: 이 헌법에 위배되지 아니함. 충족 여부는 불투명 술어다. -/
def notContraryToConstitution : OpenNorm :=
  { ref := addendum 5, name := "이 헌법에 위배되지 아니함", text := "이 헌법에 위배되지 아니하는 한" }

/-- 부칙 제5조: 시행 당시의 법령과 조약은 이 헌법에 위배되지 아니하는 한 효력을 지속한다. -/
def Persists (i : Instrument) (sit : Situation) : Prop :=
  i.inForceAtEnforcement = true ∧ notContraryToConstitution.Holds sit

/-- 시행일 이후 시점 t 에서 효력이 이어지는가 -/
def PersistsAt (i : Instrument) (sit : Situation) (t : Date) : Prop :=
  InForce t ∧ Persists i sit

theorem addendum5_needs_prior_force (i : Instrument) (sit : Situation) (h : i.inForceAtEnforcement = false) :
    ¬ Persists i sit := by
  intro hp; have := hp.1; rw [h] at this; cases this

theorem addendum5_needs_compatibility (i : Instrument) (sit : Situation)
    (h : ¬ notContraryToConstitution.Holds sit) : ¬ Persists i sit := fun hp => h hp.2

theorem addendum5_not_before_enforcement (i : Instrument) (sit : Situation) (t : Date)
    (h : t < enforcementDate) : ¬ PersistsAt i sit t := fun hp =>
  addendum1_not_in_force_before t h hp.1

/-- 법령과 조약은 같은 규칙을 따른다 (종류에 따라 갈리지 않는다). -/
theorem addendum5_kind_irrelevant (i j : Instrument) (sit : Situation)
    (h : i.inForceAtEnforcement = j.inForceAtEnforcement) : Persists i sit ↔ Persists j sit := by
  unfold Persists; rw [h]

/-! ## 부칙 제6조 [구조] 새 기관이 설치될 때까지의 존속 -/

/-- 새로 설치될 기관과 그 직무를 행하던 종전 기관 -/
structure TransitionalBody where
  newOrgan : Organ
  /-- 종전 기관의 이름 (헌법은 이름을 정하지 않는다) -/
  incumbentName : String
  /-- 새 기관이 설치되는 날 (none이면 아직 설치되지 않음) -/
  established : Option Date

/-- 종전 기관이 직무를 행하는가: 새 기관이 설치되기 전날까지 (설치 전에는 계속) -/
def TransitionalBody.IncumbentActs (b : TransitionalBody) (t : Date) : Prop :=
  match b.established with
  | some s => BeforeSwitch s t
  | Option.none => True

def TransitionalBody.NewOrganActs (b : TransitionalBody) (t : Date) : Prop :=
  match b.established with
  | some s => FromSwitch s t
  | Option.none => False

/-- 종전 기관의 직무 수행은 새 기관의 권한에 속하는 직무에 한한다. -/
def TransitionalBody.MayPerform (b : TransitionalBody) (t : Date) (belongsToNewOrgan : Bool) : Prop :=
  belongsToNewOrgan = true ∧ b.IncumbentActs t

instance (b : TransitionalBody) (t : Date) : Decidable (b.IncumbentActs t) :=
  match b with
  | ⟨_, _, Option.none⟩ => isTrue trivial
  | ⟨_, _, some s⟩ => inferInstanceAs (Decidable (BeforeSwitch s t))

instance (b : TransitionalBody) (t : Date) : Decidable (b.NewOrganActs t) :=
  match b with
  | ⟨_, _, Option.none⟩ => isFalse (fun h => h)
  | ⟨_, _, some s⟩ => inferInstanceAs (Decidable (FromSwitch s t))

theorem addendum6_no_gap_no_overlap (b : TransitionalBody) (t : Date) :
    b.IncumbentActs t ↔ ¬ b.NewOrganActs t := by
  unfold TransitionalBody.IncumbentActs TransitionalBody.NewOrganActs
  cases b.established with
  | none => simp
  | some s => exact switch_exclusive s t

/-- 새 기관이 설치되지 않는 한 종전 기관이 계속 직무를 행한다. -/
theorem addendum6_persists_until_established (b : TransitionalBody) (h : b.established = Option.none)
    (t : Date) : b.IncumbentActs t := by
  unfold TransitionalBody.IncumbentActs; rw [h]; trivial

/-- 새 기관이 설치되면 설치일부터 종전 기관은 직무를 행하지 않는다. -/
theorem addendum6_ends_on_establishment (b : TransitionalBody) (s t : Date) (h : b.established = some s)
    (ht : s ≤ t) : ¬ b.IncumbentActs t := by
  unfold TransitionalBody.IncumbentActs; rw [h]
  intro hb; simp only [BeforeSwitch, date_lt_iff, date_le_iff] at *; omega

theorem addendum6_outside_scope_not_permitted (b : TransitionalBody) (t : Date) :
    ¬ b.MayPerform t false := fun hp => by have := hp.1; cases this

-- 예시 (설치일은 예시용 가상 값이다): 설치 전날까지 종전 기관, 설치일부터 새 기관
def illustrativeBody : TransitionalBody :=
  ⟨.constitutionalCourt, "종전 기관 (예시)", some ⟨800000⟩⟩
example : illustrativeBody.IncumbentActs ⟨799999⟩ := by decide
example : ¬ illustrativeBody.IncumbentActs ⟨800000⟩ := by decide
example : illustrativeBody.NewOrganActs ⟨800000⟩ := by decide
example : ¬ illustrativeBody.NewOrganActs ⟨799999⟩ := by decide

/-! ## 점검 -/

/-- 부칙에는 생성된 위임 자리가 없다. -/
theorem no_delegation_sites_in_addenda :
    Text.delegationSites.filter (fun s => s.part == Part.addenda) = [] := by decide +kernel

/-- 이 단위가 참조하는 모든 조·항 -/
def allRefs : List Ref :=
  [enforcementRef, presidentialElectionLead.ref, assemblyElectionWindow.ref, notContraryToConstitution.ref,
   addendum 1, addendum 2 2, addendum 3 2, addendum 4 1, addendum 4 2, addendum 4 3, addendum 5, addendum 6]
  ++ Incumbent.all.map standingRef

theorem refs_exist : allRefs.all Text.refExists = true := by decide +kernel

#guard Text.quotes notContraryToConstitution.ref notContraryToConstitution.text

/-- 기간은 본문의 값 그대로다: 40일, 6월 -/
theorem timings_as_in_text :
    presidentialElectionLead.span = .days 40 ∧ assemblyElectionWindow.span = .months 6 := by decide

end KoreaConstitution.Addenda
