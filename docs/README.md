# 연구 문서

Lexifina의 [lean-us-law](https://github.com/lexifina/lean-us-law)가 실제로 무엇을 증명했는지 정리하고, 같은 접근을 대한민국헌법 전체에 쓸 수 있는지 조문 단위로 따져 본 기록이다. 시제품 뒤에 본문 130개조와 부칙 6개조를 이 저장소로 옮겼다.

저장소의 분류와 정리 수와 다른 옛 숫자는 저장소 값으로 고쳤다. 조문 분류는 [`source/classification.csv`](../source/classification.csv), 재분류 결정과 이유 전문은 [`source/reclassification.csv`](../source/reclassification.csv), 집계 설명은 최상위 [README](../README.md)에 있다.

## 문서

| 문서 | 내용 |
|---|---|
| [미국 연방법 Lean 형식화](background-us-federal-law.md) | Lexifina가 한 일, '전체 형식화'의 실제 범위, 관련 선행 작업 |
| [대한민국헌법 적용 검토](feasibility-review.md) | 요약 결론, 조문 분류, 얻는 것과 못 얻는 것, 시제품, 로드맵, 열린 질문 |
| [전체 형식화 결과 (2단계)](formalization-results.md) | 정리·위임·재분류, 생성기, 남은 한계, 예시로만 넣은 법률 값 |

## 이 저장소에서 확인한 숫자

본문 130개조. 부칙 6개조는 이 표에 넣지 않는다.

| 항목 | 수 |
|---|---:|
| A 증명 | 34 (26.2%) |
| B 구조 | 62 (47.7%) |
| C 술어 | 34 (26.2%) |
| 정리 (theorem) | 586 |

34 ÷ 130 = 26.2%, 62 ÷ 130 = 47.7%로 반올림한 값이다. 정리 586은 Core 24, 텍스트 계층 16, 장 546이다. 세는 방법은 [형식화 결과](formalization-results.md)에 있다.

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
