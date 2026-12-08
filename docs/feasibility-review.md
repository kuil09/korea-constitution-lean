# 대한민국헌법 적용 검토

[목차](README.md)로 돌아간다. 미국 사례는 [배경 문서](background-us-federal-law.md), 저장소에 들어간 결과는 [형식화 결과](formalization-results.md)에 있다.

## 요약 결론

> 가능하다. 다만 '전체'의 뜻을 나눠서 봐야 한다.

조·항·참조 같은 구조층은 대한민국헌법 전체를 Lean으로 옮기고 증명까지 할 수 있다. 의미층은 다르다. 130개조 중 34개조(26.2%)는 정족수·기간·임기라서 거의 그대로 정리로 증명할 수 있고, 62개조(47.7%)는 권한·위임 구조만 형식화되고 내용은 법률과 해석에 맡겨져 있다. 나머지 34개조(26.2%)는 인간의 존엄, 비례원칙처럼 술어 이름만 남는다.

미국 사례도 같은 구조다. Lean 커널이 증명한 건 참조와 번호 체계이고, 규칙의 의미는 문자열로 저장돼 있으며, 논리 오류 1,516건은 거의 전부 '읽기'로 찾은 것이라 증명이 아니다. 그래서 "미국 연방법 전체를 형식화했다"는 말은 구조 차원에서는 맞고, 의미 차원에서는 과장이다.

## 대한민국헌법에 적용하면

원문은 국가법령정보센터의 [대한민국헌법 (헌법 제10호)](https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=61603&efYd=19880225)이고, 이 저장소의 `source/constitution.txt`에 있다.

| 항목 | 미국 Lexifina | 대한민국헌법 |
|---|---|---|
| 헌법 규모 | 147개 조항 (그들 단위) | 전문, 10장 130조, 부칙 6조 |
| 세부 단위 | 섹션·하위 항목 | 항 289개, 호 25개 (생성기 집계, 항 없는 조는 1로 셈) |
| 본문 분량 | 해당 없음 | 17,108자 (공백·줄바꿈 포함. `source/constitution.txt`에서 `제1조`부터 `부칙` 직전까지) |
| 헌법 외 범위 | 법전·규정·판례 320만 개 | 이번 검토는 헌법만 |
| 성격 | 참조 오류 찾기가 주목적 | 참조가 적고 '법률로 정한다' 위임이 많음 |

장별 분류는 `source/classification.csv`를 조 번호로 센 것이다. 부칙은 130개조에 넣지 않았다.

| 장 | 조 | A 바로 형식화 | B 부분 형식화 | C 개방적 문언 | 합계 |
|---|---|---:|---:|---:|---:|
| 총강 | 제1~9조 | 0 | 3 | 6 | 9 |
| 기본권 | 제10~39조 | 4 | 10 | 16 | 30 |
| 국회 | 제40~65조 | 13 | 12 | 1 | 26 |
| 정부 | 제66~100조 | 9 | 24 | 2 | 35 |
| 법원 | 제101~110조 | 1 | 8 | 1 | 10 |
| 헌재 | 제111~113조 | 3 | 0 | 0 | 3 |
| 선관위 | 제114~116조 | 1 | 2 | 0 | 3 |
| 지방자치 | 제117~118조 | 0 | 2 | 0 | 2 |
| 경제 | 제119~127조 | 0 | 1 | 8 | 9 |
| 개정 | 제128~130조 | 3 | 0 | 0 | 3 |
| 합계 | 제1~130조 | 34 | 62 | 34 | 130 |

| 분류 | 조 수 | 예시 |
|---|---|---|
| A 바로 형식화 | 34 (26.2%) | 제12·13조 신체의 자유·소급입법 금지, 제41·42조 의원 수·임기, 제47조 회기, 제49조 의결, 제53조 재의결, 제54조 예산 기한, 제63~65조 해임건의·제명·탄핵소추, 제67·68·70조 대통령 선거·임기, 제77조 계엄 해제, 제84조 불소추, 제113조 6인, 제128~130조 개헌 |
| B 부분 형식화 | 62 (47.7%) | 제40조·제101조 권력 귀속, 제60조 조약 동의, 제86조 총리 임명 동의, 제89조 국무회의 심의 사항, 제107조 위헌법률심판 제청, '법률로 정한다' 위임 조항들 |
| C 개방적 문언 | 34 (26.2%) | 제10조 인간의 존엄, 제11조 평등, 제37조 ② 비례원칙·본질적 내용, 제34조 인간다운 생활, 제66조 대통령의 수호 책무, 제75조 포괄위임 금지, 제119조 경제민주화 |

제66조에는 행정권이 정부에 속한다는 문장이 있다. 조의 분류는 C다. 제4장의 C는 제66조와 제75조 두 개다.

방법: law.go.kr 공식 본문을 조 단위로 잘라 키워드(정족수·기간·임기·절차 낱말)로 1차 분류한 뒤, 130개조를 하나씩 보고 주된 성격으로 골랐다. 한 조에 성격이 섞이면 가장 강한 것 하나로만 셌고, 판정은 한 사람이 해서 경계 사례(제12조 영장주의, 제44조 불체포특권, 제84조 불소추특권 등)는 다르게 볼 수 있다. 부칙 6조는 경과 규정이다. 130개조 집계에서는 뺐다. 저장소의 부칙 분류(`KoreaConstitution/Text/Classification.lean`의 `addendaClasses`)는 제1~3조가 A(provable), 제4~6조가 B(structureOnly)다. C는 없다.

분류표는 `source/classification.csv`에 있다. 위 표는 전체를 옮긴 뒤 재분류한 결과다. 제12·13·27·28·71·76조는 A로, 제16·31조는 B로 올렸고, 제89조는 B로 내렸다. 조별 결정과 이유는 [형식화 결과](formalization-results.md#재분류)와 `source/reclassification.csv`에 있다.

## 형식화로 얻는 것과 못 얻는 것

### 쓸모 있는 것

- 정족수 계산기: 재적 300일 때 개헌 찬성 200, 대통령 탄핵소추 발의 151·찬성 200, 계엄 해제 요구(재적 과반수 찬성) 151.
- 기간 계산기: 공포 15일, 확정 후 5일, 개헌 공고 20일 이상, 의결 60일, 국민투표 30일.
- 절차 일관성 증명: 재의결은 일반 의결보다 엄격하고, 개헌 의결은 재의결보다 엄격하다.
- 개헌안 린트: 새 조문이 기존 참조·번호·부칙 경과 규정과 맞는지 기계 검사.
- 법률 연결: '법률로 정한다' 위임 지점과 국회법·헌법재판소법·국민투표법을 링크해 빈 위임 찾기.

재적 300의 예시는 저장소의 `example`과 같다. 개헌 의결은 `assemblyQuorum.Passes ⟨300, 300, 200⟩`, 대통령 탄핵소추는 `(impeachRule .president).Passes 151 ⟨300, 300, 200⟩`, 계엄 해제 요구는 `martialLawLiftQuorum.Passes ⟨300, 151, 151⟩`이다.

### 못 하는 것

- 기본권 침해 여부, 비례성, 본질적 내용 판단.
- 헌재 결정의 옳고 그름. 판례는 데이터로만 넣을 수 있다.
- 성문 밖 규범. 헌재는 2004헌마554에서 '수도 서울'을 관습헌법으로 봤다.
- 모델이 원문을 제대로 옮겼는지 자체. 빌드 통과는 충실성 증명이 아니다.
- 법적 효력. 결과는 참고용이고 유권해석이 아니다.

## Lean 4 시제품

시제품에서 옮긴 정리는 이 저장소에 남아 있다. `Ch03Assembly.lean`, `Ch06ConstitutionalCourt.lean`, `Ch10Amendment.lean`의 '이전 시제품에서 옮김' 구간이다.

| 항목 | 내용 |
|---|---|
| 위치 | 이 저장소 |
| 도구 | Lean 4.36.0, core만 (Mathlib 없음). 툴체인 파일은 `lean-toolchain` |
| 빌드 | `lake build`와 `scripts/check.sh`. `sorry`, `admit`, `native_decide`, `axiom` 선언을 거부한다 |
| 공리 | 허용 공리는 `propext`, `Quot.sound`, `Classical.choice`뿐이다. `#audit_axioms`가 `KoreaConstitution` 아래 상수 전체를 검사한다 |
| 원문 | law.go.kr 대한민국헌법 [헌법 제10호] 본문. `source/constitution.txt` |

시제품이 앞에 둔 정리 아홉 개는 저장소에 그대로 있다.

| 정리 | 내용 | 근거 |
|---|---|---|
| `art49_tie_fails` | 가부동수면 부결 | 제49조 |
| `override_implies_general` | 재의결 요건을 넘으면 일반 의결 요건도 넘음 | 제49조, 제53조 ④ |
| `timely_return_needs_override` | 15일 안에 환부했다면 재의결 정족수를 넘어야만 법률 | 제53조 ②④⑤ |
| `amendment_yes_over_quarter` | 개헌 확정이면 국민투표 찬성표가 선거권자의 4분의 1을 반드시 넘음 | 제130조 ② |
| `amendment_within_90` | 공고일부터 국민투표까지 최대 90일 | 제130조 ①② |
| `amendment_vote_implies_override` | 개헌 의결을 통과하는 표결은 재의결도 통과 | 제53조 ④, 제130조 ① |
| `incumbent_no_benefit` | 임기연장·중임변경 개헌은 제안 당시 대통령에게 효력 없음 | 제128조 ② |
| `president_impeach_stricter` | 대통령 탄핵소추 요건이 일반 공무원보다 엄격 | 제65조 ② |
| `six_sitting_needs_unanimity` | 재판관이 6명뿐이면 인용 결정은 만장일치일 때만 가능 | 제113조 ① |

아래는 `KoreaConstitution/Chapters/Ch10Amendment.lean`에서 그대로 옮긴 구간이다. 확정 조건은 투표 수를 `Ballot`에 넣고, 국회 의결은 `assemblyQuorum.Passes`로 본다.

```lean
/-- 제130조 ③ 확정 조건 -/
def Amendment.Confirmed (a : Amendment) : Prop :=
  a.proposer.Valid ∧ 20 ≤ a.noticeDays ∧ a.voteAfterNotice ≤ 60 ∧ assemblyQuorum.Passes a.assembly
  ∧ a.refAfterVote ≤ 30 ∧ ReferendumPasses a.referendum

instance (a : Amendment) : Decidable a.Confirmed := inferInstanceAs (Decidable (_ ∧ _))

theorem assemblyQuorum_passes (v : Vote) : assemblyQuorum.Passes v ↔ TwoThirds v.yes v.seated := by
  simp [assemblyQuorum, Quorum.Passes, Base.of]

/-- 개헌이 확정됐다면 국회 재적 3분의 2 이상, 선거권자 과반수 투표, 투표자 과반수 찬성이 있었다 -/
theorem amendment_requires (a : Amendment) (h : a.Confirmed) :
    TwoThirds a.assembly.yes a.assembly.seated
    ∧ Majority a.referendum.turnout a.referendum.eligible
    ∧ Majority a.referendum.yes a.referendum.turnout := by
  obtain ⟨_, _, _, h1, _, h2, h3⟩ := h
  exact ⟨(assemblyQuorum_passes _).mp h1, h2, h3⟩

/-- 국민투표 찬성표는 선거권자 총수의 4분의 1을 반드시 넘는다 -/
theorem amendment_yes_over_quarter (a : Amendment) (h : a.Confirmed) :
    a.referendum.eligible < 4 * a.referendum.yes := by
  obtain ⟨_, _, _, _, _, h2, h3⟩ := h
  simp only [Majority] at h2 h3; omega

/-- 공고일부터 국민투표까지 최대 90일 -/
theorem amendment_within_90 (a : Amendment) (h : a.Confirmed) : a.voteAfterNotice + a.refAfterVote ≤ 90 := by
  obtain ⟨_, _, h1, _, h2, _⟩ := h; omega

/-- 개헌 의결을 통과하는 표결은 법률안 재의결(제53조 ④)도 통과한다 -/
theorem amendment_vote_implies_override (v : Vote) (hw : v.WellFormed) (hpos : 0 < v.seated)
    (h : assemblyQuorum.Passes v) : Ch03Assembly.overrideQuorum.Passes v := by
  rw [assemblyQuorum_passes] at h; rw [Ch03Assembly.overrideQuorum_passes]
  simp only [Vote.WellFormed, Majority, TwoThirds] at *; omega
```

제53조 ③ 일부 거부·수정 거부는 `PresAction`에 생성자를 두지 않아서 표현할 수 없다. 가상 시나리오 `sample`은 재적 300·출석 290·찬성 210, 선거권자 1,000만·투표 600만·찬성 400만이고 `decide`로 확정 판정이 나온다. 반례도 같이 넣었다. 재적 300·출석 151·찬성 101은 재의결은 되지만 개헌 의결은 안 된다 (`overrideQuorum.Passes ⟨300, 151, 101⟩ ∧ ¬ assemblyQuorum.Passes ⟨300, 151, 101⟩`).

## 현실적인 로드맵

아래는 검토 당시에 적었던 단계다. 이 저장소는 구조층과 함께 본문 130개조·부칙 6개조를 모두 옮긴 상태다. A 34개조는 판정되는 규칙이 중심이고, B는 권한·위임 데이터, C는 개방적 문언으로 남아 있다. 결과는 [형식화 결과](formalization-results.md)에 있다.

1. **구조층 전부.** 130조·항·호, 부칙, 조문 간 참조, '법률로 정한다' 위치를 Lean 값으로 둔다. 필요한 것: law.go.kr Open API 키(OC 등록). 검토 당시에는 미등록이라 API가 거절해서 웹 본문을 썼다. 위험은 거의 없다.
2. **A분류 의미층.** 재분류 전 집계는 A 29개조(22.3%)였고, 지금 분류표의 A는 34개조(26.2%)다. 시제품을 넓혀 회기·예산·선거·임기·탄핵심판까지 간다. 필요한 것: 헌법학 검토자 1명. 위험: '재적'과 '출석' 기준 같은 해석 선택이 코드 속에 숨는다. 해석마다 별도 정의로 드러내야 한다.
3. **B 권한·위임 그래프.** 기관·권한·동의·위임 관계를 타입으로 두고, 국회법, 헌법재판소법, 공직선거법, 국민투표법, 민법 기간 계산과 연결한다. 위험: 하위 법률 개정 추적 비용.
4. **판례 데이터층.** 헌재 결정을 '사건·주문·판시 문장' 데이터로만 기록하고, 증명 대상으로 삼지 않는다. 위험: 판시 요약을 LLM이 하면 충실성 검증이 필요하다.
5. **응용.** 개헌안 린트, 정족수·기한 계산기, 개정 경로 분석(`Godel` 폴더 방식). 위험: 결과가 공식 판단처럼 읽히지 않게 표시해야 한다.

> **LLM으로 대량 번역할 때의 함정.** Bommarito 실험에서 $3,000 기준이 $300,000으로 들어갔는데 LLM 검토와 형식 검사, 두 실행 엔진이 모두 통과시켰고 경계값 테스트에서만 잡혔다. 헌법은 130조라 손으로 옮기고 경계값 테스트를 붙이는 쪽이 맞다.

## 열린 질문

1. 제129조는 공고 기간(20일 이상)만 정하고 대통령이 발의 후 언제까지 공고를 시작해야 하는지는 정하지 않는다. 하위 법률이 채우는지는 확인하지 못했다.
2. 공고 기간 20일이 끝나기 전에 국회가 의결할 수 있는지, 제130조 ①의 60일과의 관계는 해석이 필요하다. 시제품은 둘을 독립 조건으로만 넣었다. 저장소는 두 읽기를 함께 둔다. [형식화 결과](formalization-results.md)의 남은 한계와 최상위 README의 Reading A/B 표를 본다.
3. 제53조 ⑦ '20일을 경과함으로써'의 정확한 시행일은 민법 기간 계산 규정과 연결해야 정해진다. 시제품에는 일부러 넣지 않았고, 월·년 단위의 민법 기간 계산은 지금의 모델에도 없다.
4. 제113조 6인 요건과 헌법재판소법 제23조 ①의 7인 심리정족수가 2024년 재판관 공석 때 충돌해 가처분으로 정지됐다 ([연합뉴스, 2024-10-14](https://www.yna.co.kr/view/AKR20241014135152004)). 헌법만 형식화하면 이런 충돌은 보이지 않는다.
5. 제130조 ② '국회의원선거권자'의 범위는 국민투표법에 달려 있다. 재외국민 투표권과 관련한 헌재 결정이 있었던 것으로 알려져 있으나, 검토 당시 그 결정 원문은 확인하지 못했다.
6. 제128~130조 자체를 개정할 수 있는지, 개정의 한계가 있는지는 학설 문제라 증명 대상이 아니다. 한국은 모든 개헌에 국민투표가 필요해서, 미국 `Godel` 분석처럼 '국민투표 없는 경로'는 문언상 없다.
