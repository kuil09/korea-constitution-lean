# 연구 문서

Lexifina의 [lean-us-law](https://github.com/lexifina/lean-us-law)가 실제로 무엇을 증명했는지 정리하고, 같은 접근을 대한민국헌법 전체에 쓸 수 있는지 조문 단위로 따져 본 기록이다. 시제품 뒤에 본문과 부칙을 이 저장소로 옮겼다.

조문 분류는 [`source/classification.csv`](../source/classification.csv), 재분류 결정과 이유 전문은 [`source/reclassification.csv`](../source/reclassification.csv)에 있다. 조 수, 분류, 정리, 위임, 공리 감사처럼 이 저장소를 세어 만든 숫자는 커밋마다 [검증 기록](https://kuil09.github.io/korea-constitution-lean/build.html)가 다시 계산한다. 이 문서에는 그 숫자를 적지 않는다.

## 문서

| 문서 | 내용 |
|---|---|
| [헌법 근거 지도 설계](product-concept.md) | 대중과 에이전트가 공유하는 목적, 증거 단위, 일본 사례와의 차이, 구현 범위와 다음 단계 |
| [에이전트 인터페이스](agent-interface.md) | 정적 JSON, 판본·빌드 출처, 수적 조건 CLI와 해석 경계 |
| [미국 연방법 Lean 형식화](background-us-federal-law.md) | Lexifina가 한 일, '전체 형식화'의 실제 범위, 관련 선행 작업 |
| [대한민국헌법 적용 검토](feasibility-review.md) | 요약 결론, 조문 분류, 얻는 것과 못 얻는 것, 시제품, 로드맵, 열린 질문 |
| [전체 형식화 결과 (2단계)](formalization-results.md) | 정리·위임·재분류, 생성기, 남은 한계, 예시로만 넣은 법률 값 |
| [법적 검토](REVIEW.md) | 이슈와 토론을 나누는 방법, 라벨, `-- REVIEW:` 표식. 확인은 이슈에, 여러 읽기는 토론에 둔다 |

## 출처

미국 사례와 선행 작업의 숫자는 아래 글과 저장소의 것이다. 이 저장소가 다시 센 값이 아니다.

- [lexifina/lean-us-law](https://github.com/lexifina/lean-us-law) (CC0)
- [Formally detecting logical errors in US law](https://lexifina.com/blog/logical-errors-in-us-law), Lexifina, 2026-12-05
- [Godel 폴더 (연방헌법 제5조 모델)](https://github.com/lexifina/lean-us-law/tree/main/Godel)
- [what it would mean to compile the law](https://michaelbommarito.com/blog/compiling-the-law/), Michael Bommarito, 2026-12-07
- [Hacker News 토론](https://news.ycombinator.com/item?id=50802410)
- [대한민국헌법 (헌법 제10호)](https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=61603&efYd=19880225), 국가법령정보센터
- [Catala: A Programming Language for the Law](https://arxiv.org/abs/2103.03198), arXiv 2103.03198
- [LexTemporis: Korean SME Status](https://arxiv.org/abs/2611.24055), Jinhyung Bae, arXiv 2611.24055
- [OpenFisca](https://openfisca.org/)
- [L4 (Legalese)](https://github.com/smucclaw/l4-ide)
- [LegalRuleML Core 1.0](https://docs.oasis-open.org/legalruleml/legalruleml-core-spec/v1.0/legalruleml-core-spec-v1.0.html), OASIS
- [헌재법 심판 정족수 효력정지](https://www.yna.co.kr/view/AKR20241014135152004), 연합뉴스, 2024-10-14
