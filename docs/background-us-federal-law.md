# 미국 연방법 Lean 형식화

[목차](README.md)로 돌아간다.

## 미국 사례: 무엇을 했나

| 항목 | 내용 |
|---|---|
| 누가 | Lexifina (블로그 글쓴이 Alan Yahya) |
| 언제 | 블로그 2026년 12월 5일 공개, 저장소 결과는 12월 5일 실행 기준 |
| 저장소 | <https://github.com/lexifina/lean-us-law> (CC0) |
| 도구 | Lean 4.35, core만. sorry·추가 공리·native_decide 없음 |
| 빌드 | 모듈 수천 개, 메모리 약 30GB 필요 (그 저장소 README 기준) |
| 범위 | 현행 연방헌법, US Code 전 편, CFR 1~50편, 법전 밖 법률, 대통령 문서, 대법원 판시, 행정 지침 |

아래 조항 수는 Lexifina README에 나온 현행 자료다. 여기서 '조항'은 섹션 또는 그 하위 항목을 뜻한다.

| 자료 | 조항 수(현행) |
|---|---:|
| 연방헌법 | 147 |
| US Code 전 편과 부록 | 757,554 |
| CFR 1~50편 | 2,104,096 |
| 법전 밖 법률 | 199,978 |
| 대통령 문서 | 39,556 |
| 대법원 판시 | 6,557 |
| 행정 지침 | 127,240 |
| 합계 | 3,235,128 |

블로그 기준으로는 302,443개 섹션, 260만 개 하위 항목, 참조 1,214,903건이 존재·현행 정리를 통과했고, 각 섹션의 문장은 2,175,207개 규칙(의무·금지·허용·정의·제재 등)으로 분류됐다.

작업은 네 층이다.

1. **구조층.** 모든 섹션·하위 항목·상태를 Lean 값으로 생성한다.
2. **참조층.** 문장에서 읽어낸 상호 참조 목록마다 '모두 존재하고 현행'이라는 정리를 커널이 확인한다.
3. **결함층.** 깨진 참조, 번호 중복·누락, 원문 오기, 논리 결함, 위헌 판결 후 남은 조항.
4. **규칙층.** 각 조문이 말하는 규칙을 Norm 타입으로 저장하고, 원문을 그대로 인용한다.

## '전체 형식화'라는 말의 실제

Lexifina README가 결함 65,288건을 어떻게 알았는지 나눈 것이다. 31,512 + 26,199 + 7,577 = 65,288.

| 확인 방법 | 건수 |
|---|---:|
| 읽기, 2차 읽기로 확인 | 31,512 |
| Lean 커널로 증명 | 26,199 |
| 기계적 검사·공식 기록 | 7,577 |
| 합계 | 65,288 |

```mermaid
pie showData
    title 결함 65,288건을 어떻게 알았나 (Lexifina README)
    "읽기, 2차 읽기로 확인" : 31512
    "Lean 커널로 증명" : 26199
    "기계적 검사·공식 기록" : 7577
```

- 증명된 건 구조 사실뿐이다. 인용한 섹션이 색인에 없다, 하위 항목 번호가 겹친다, 위헌 판결 조항이 아직 법전에 있다 같은 것이다.
- 규칙층의 Norm은 행위자·행위·조건·예외·기한·금액이 String으로 들어가 있어서, 금액을 바꾸거나 예외를 뒤집어도 빌드는 통과한다고 Bommarito가 지적했다.
- 논리 결함 1,516건 중 1,514건이 reading, 2건이 mechanical, proved는 0건이다 (Bommarito가 고정 커밋의 logical.csv로 확인).
- Lexifina 문서는 '읽기'라고만 쓰고, 이걸 LLM 읽기라고 설명한 건 Bommarito의 분석이다. 여기서는 그 표현을 그대로 옮겼다.
- 공개 뒤에 증명된 비현행 참조 190건, 순환 정의 243건, 정의 충돌 66건, CFR 결함 45건을 파싱 버그로 철회했다 (Bommarito 정리).
- README의 숫자와 블로그의 숫자가 조금 다르다 (증명 26,199 vs 26,186). 갱신 시점 차이로 보인다.

> A theorem here proves a statement about the text as it was read ... It does not prove that the reading is right, nor the holding.
>
> — Lexifina README, Limits

그래도 가치는 분명하다. 법안을 법전에 적용한 뒤 참조·번호·지시문을 검사하는 'bill lint'를 H.R. 930에 돌려 7개 오류를 찾고, 고친 안은 빈 목록이 나왔다. 그리고 `Godel` 폴더는 1947년 연방헌법의 제5조(개정 조항)를 의미 단위로 모델링해서 정리를 증명했는데, 이게 한국 헌법 작업과 가장 가까운 선례다. 폴더는 <https://github.com/lexifina/lean-us-law/tree/main/Godel> 에 있다.

분석 글: [what it would mean to compile the law](https://michaelbommarito.com/blog/compiling-the-law/) (Michael Bommarito, 2026-12-07), [Formally detecting logical errors in US law](https://lexifina.com/blog/logical-errors-in-us-law) (2026-12-05), [Hacker News 토론](https://news.ycombinator.com/item?id=50802410).

## 관련 선행 작업

| 이름 | 무엇 | 비고 |
|---|---|---|
| Catala | 예외 우선 구조를 가진 법률용 프로그래밍 언어 | 프랑스 세법 계산 등, 논문 [arXiv 2103.03198](https://arxiv.org/abs/2103.03198) |
| OpenFisca | 세금·복지 규칙 계산 엔진 | 여러 나라에서 사용, <https://openfisca.org/> |
| L4 / Legalese | 계약·규정용 도메인 언어 | SMU CCLAW에서 시작, Legalese가 이어받음, <https://github.com/smucclaw/l4-ide> |
| LegalRuleML | OASIS 법규 규칙 표현 표준 (XML) | [1.0 명세](https://docs.oasis-open.org/legalruleml/legalruleml-core-spec/v1.0/legalruleml-core-spec-v1.0.html) |
| Blawx | 블록 코딩 기반 규칙 도구 | 검토 당시 공식 사이트 접속 확인은 실패했다 |
| Axeyum (Bommarito) | 18 U.S.C. §1030을 SMT로 컴파일 | Title 1~5 LLM 추출 실험, 100배 단위 오류 사례 공개 |
| LexTemporis (Jinhyung Bae) | 한국 중소기업 기준 실행 규칙을 공시 10,901건으로 채점 | 한국 법령 실행화의 드문 사례, [arXiv 2611.24055](https://arxiv.org/abs/2611.24055) |
