# 헌법 근거 지도 · korea-constitution-lean

[![CI](https://github.com/kuil09/korea-constitution-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/kuil09/korea-constitution-lean/actions/workflows/ci.yml)

대한민국헌법(헌법 제10호, 1987. 10. 29. 전부개정, 1988. 2. 25. 시행) 전문, 본문 130개조, 부칙 6개조를 Lean 4로 옮긴 프로젝트입니다.
결과는 헌법 문언을 옮긴 모델에 대한 기계 검증 증명이며, 법적 해석이나 유권해석이 아닙니다.

- 원문 출처: 국가법령정보센터 https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=61603&efYd=19880225
- 연구 문서: [docs/](docs/README.md) (미국 연방법 사례, 적용 검토, 형식화 결과)
- 법적 검토: [docs/REVIEW.md](docs/REVIEW.md). 예 또는 아니오로 닫는 확인은 이슈, 여러 읽기가 남는 해석은 토론이다. 선언 위에는 `-- REVIEW: #이슈번호`를 붙인다.
- 검증 기록: https://kuil09.github.io/korea-constitution-lean/build.html (`main`에 푸시된 빌드가 성공할 때마다 `scripts/stats.py`가 저장소와 빌드 로그에서 다시 센 수치)
- 작업 규칙: CONTRIBUTING.md (영문)

## 이 저장소로 하는 일

**헌법의 원문, 모델의 가정, 확인한 조건을 사람과 에이전트가 같은 근거로 읽는 공개 도구**입니다.

[헌법 근거 지도 열기](https://kuil09.github.io/korea-constitution-lean/) · [제품 설계](docs/product-concept.md) · [에이전트 사용법](docs/agent-interface.md) · [빌드와 검증 기록](https://kuil09.github.io/korea-constitution-lean/build.html)

- 본문 130개조와 부칙 6개조, 전문을 번호·단어·주제·장으로 탐색합니다.
- 같은 조 안의 항 참조와 법률에 맡긴 사항을 원문 옆에서 확인합니다. 주제 연결은 편집자의 안내로 구분합니다.
- 일반 의결, 재의결, 탄핵소추, 계엄 해제 요구, 헌재 6인 찬성, 개헌 의결·국민투표의 **수적 조건**을 계산합니다.
- 원문 판본·해시·검증 커밋·가정·제외 범위를 담은 JSON을 복사하거나 정적 API로 받습니다.
- 기존 검토 메모의 현재 가정과 대안을 조문 옆에 표시합니다. 메모 스냅샷은 GitHub의 실시간 처리 상태를 뜻하지 않습니다.

Lean은 명시한 모델을 검증합니다. 원문 참조 해석기는 Python 검사이고 계산 실행은 JavaScript/Python 정수 연산입니다. 공유 계산 규칙에서 생성한 Lean 동치 정리가 기존 모델과 계산식의 일치를 검사하지만, 실행 결과 자체를 Lean 증명으로 표시하지 않습니다.

### 웹·데이터만 로컬에서 실행

```bash
GITHUB_REPOSITORY=kuil09/korea-constitution-lean python3 scripts/stats.py --preview --out site/stats.json
python3 scripts/build_site.py --stats site/stats.json --out site
python3 -m http.server 8000 --directory site
```

`--preview`는 Lean 미검증 상태를 명시합니다. 공개 사이트의 통과 표시는 실제 빌드 로그와 해당 커밋이 있는 CI에서만 생성합니다.

### 에이전트의 수적 조건 계산

```bash
python3 scripts/procedure_cli.py list
python3 scripts/procedure_cli.py check impeachment-president --input '{"seated":300,"present":300,"yes":200,"sponsors":151}'
```

입력은 가상 시나리오입니다. 결과의 가정과 제외 범위를 함께 읽어야 합니다. 입력 누락·불가능한 인원수·정수가 아닌 수는 충족 판정을 내리지 않습니다.

### 웹·데이터 검사

```bash
python3 scripts/test_evidence.py
python3 scripts/test_procedures.py
python3 scripts/gen_procedure_bridge.py --check
node --check web/main.js
```

## 빌드와 검사

```bash
export PATH=$HOME/.elan/bin:$PATH
lake build            # Lean 4.36.0, core만 사용 (Mathlib 없음)
scripts/check.sh      # 생성물·증명·검증 출처 검사
```

`scripts/check.sh`가 하는 일 (검증 기록은 검사한 소스와 함께 고정한다)

1. `scripts/gen_text.py --check`, `scripts/gen_procedure_bridge.py --check`: 텍스트 계층과 계산식 동치 정리가 각각의 원본에 맞는지
2. 금지 토큰 검사: `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe` 등
3. `opaque`는 `Core/OpenTexture.lean`에만
4. 모든 장 파일이 `Audit.lean`에 import 되는지
5. `lake build`와 커널 공리 감사: 프로젝트의 모든 상수가 표준 공리(propext, Quot.sound, Classical.choice)만 쓰는지
6. 검토 태그와 검사 전후 소스 지문. 성공 로그를 다른 소스에 재사용하면 검증 표시를 만들지 않는다

## 구조

| 경로 | 내용 |
|---|---|
| `source/constitution.txt` | 정리한 원문 |
| `source/classification.csv` | 조별 분류 (A 증명, B 구조, C 술어) |
| `source/reclassification.csv` | 재분류 제안과 각 결정·이유. 건수는 요약 페이지가 센다 |
| `scripts/gen_text.py` | 원문에서 `Text/Data.lean`, `Text/Classification.lean`, `Text/Delegations.lean` 생성 |
| `scripts/apply_reclass.py` | 채택된 재분류를 분류표에 반영 |
| `KoreaConstitution/Core/` | 공유 타입: 조문 참조, 분수·정족수, 표결, 날짜·기간, 기관·직위, 위임, 개방적 규범, 기본권, 권한·의무 배분, 조건 증명의 가설 |
| `KoreaConstitution/Text/` | 조·항·호 원문 데이터(생성)와 점검 정리 |
| `KoreaConstitution/Chapters/` | 장별 작업 단위 11개 (제4장은 하위 파일 4개) |
| `KoreaConstitution/Consistency.lean` | 조문 사이 정합: 정족수 위계, 기한, 임명 그래프, 승계, 양립하지 않는 결과 |
| `KoreaConstitution/Conditional.lean` | 토론 #88–#101의 가설을 장의 개방 규범에 연결한 조건 정리 |
| `KoreaConstitution/Audit.lean` | 공리 감사 명령 `#audit_axioms` |
| `KoreaConstitution/Interface/Procedures.lean` | 공유 수적 규칙과 기존 모델의 동치 정리 |
| `source/procedures.json` | 웹·CLI·Lean 연결에 쓰는 수적 규칙 원본 |
| `scripts/build_evidence.py` | 원문·참조·위임·검토의 버전 있는 JSON 생성 |
| `web/` | 대중용 탐색기·계산기·에이전트 안내·JSON Schema |

공유 어휘(Core)

- `Actor`(= `Bearer`), `Modality`, `Competence`(= `Allocation`): 누가 어떤 양태로 무엇을 하는가. 장마다 따로 있던 사본을 하나로 합쳤습니다.
- `Quorum`, `MotionRule`, `Threshold`: 재적·출석 기준 정족수
- `Date`, `Span`, `Calendar`, `Within`, `AtLeastAfter`, `NoLaterThanBefore`, `CivilDate`, `Handover`, `Renewal.MayServeAgain`
- `Delegated α`, `Statute d`: 헌법이 법률에 맡긴 자리와, 그 자리를 채우는 법률 값
- `OpenNorm`, `Interpretation`: 판정할 수 없는 개방적 문구 (`opaque`)
- `ProportionalityTest`, `HumanDignityHyp` 등: 토론의 한 읽기를 매개변수로 받는 가설. `Restriction.Permitted`의 기본 정의는 바꾸지 않는다

## 수치

정리 수, 영역별 정리 수(Core, Text, 장, 정합, 조건), example, `#guard`, `OpenNorm`, `Delegated`, 위임 자리, 공리 감사를 통과한 상수, 장별 정리 수, A/B/C 조 수는 [검증 기록](https://kuil09.github.io/korea-constitution-lean/build.html)에 있다. `scripts/stats.py`가 `site/stats.json`에 다시 세고, 페이지는 그 파일만 읽는다. 이 문서에는 그 수를 적지 않는다.

## 분류

| 분류 | 뜻 |
|---|---|
| A 증명 | 사실관계에 적용하면 판정되는 규칙(수, 기간, 순서, 조건)이 조의 중심이고 그 귀결을 증명 |
| B 구조 | 권한 배분·목록이 중심. 데이터로 적고 대조 정리만 |
| C 술어 | 개방적 문구가 중심. 판정 가능한 부분은 부수적 |

이전 분류와 현재 분류의 조 수, 재분류 제안·채택·기각 건수는 요약 페이지가 `source/reclassification.csv`에서 센다. 조별 이유 전문은 그 파일에 있다.

## 증명된 것 (예)

- 제41조 ② + 제49조: 의원 정수가 200인 이상이고 궐원이 없으면 일반 의결에는 출석 101인 이상, 찬성 51인 이상이 필요하다 (`art41_49_general_floor`).
- 제53조 ③: 일부 거부와 수정 거부는 허용되지 않는다 (`art53_no_line_item_veto`).
- 제65조 + 제113조: 국회가 만장일치로 소추해도 재판관 4인이 찬성하지 않으면 파면되지 않는다 (`art65_113_court_can_block`).
- 제111조 ③ + 제113조 ①: 대통령·국회·대법원장 가운데 한 쪽이 고른 재판관만으로는 6인에 이르지 못하고, 두 쪽이 모이면 이른다 (`art111_113_no_single_bloc`, `art111_113_two_blocs_reach_six`).
- 제13조 ①: 행위 뒤에 시행된 형벌 법률을 더해도 행위 당시 범죄 성립 여부는 바뀌지 않는다 (`art13_1_ex_post_law_irrelevant`).
- 제12조 ③: 현행범이 아니고 법정형 장기가 3년 미만이면 염려가 있어도 사전 영장이 필요하다 (`art12_3_prior_warrant_required`).
- 제76조 ④: 긴급명령이 승인을 얻지 못하면 그때부터 효력을 잃고, 그 명령이 바꾼 법률은 효력을 회복한다 (`art76_rejected_loses_effect`, `art76_law_revives`).
- 제70조, 제98조, 제105조: 대통령은 중임할 수 없고, 감사원장·감사위원은 1차에 한하여 중임, 대법원장은 중임 불가 (`art70_no_second_term`, `auditChair_mayServeAgain_iff`, `art105_chief_single_term`).
- 텍스트 계층: 본문 130개조·부칙 6개조, 항 289개, 호 25개, 원문의 '법률'·'대통령령'·'총리령'·'부령' 낱말이 모두 위임 자리 101곳 또는 위임 아닌 언급 39곳 가운데 정확히 하나로 분류된다 (생성기가 검사, `delegation_site_total`, `statute_mention_total`).

## 증명하지 않은 것

- 개방적 문구: '인간으로서의 존엄과 가치', '필요한 경우', '본질적인 내용', '지체없이', '중대한 … 위기' 같은 문구는 `OpenNorm`으로 이름만 붙이고 `opaque`인 `Holds`로 둡니다. 정리는 이 문구가 성립한다는 가정 아래에서만 말합니다. 해석은 `Interpretation` 매개변수로 바깥에서 받아야 합니다. 토론 #88–#101의 후보 읽기는 `Core/Hypotheses.lean`의 구조로 받을 수 있고, 그 구조는 공리가 아닙니다. 어느 후보를 헌법의 뜻으로 고르지는 않습니다.
- 법률 값: 헌법이 법률에 맡긴 값(의원 정수, 법관 정년, 피선거권 거주 요건 등)은 `Statute` 매개변수입니다. 정리는 "헌법이 건 조건을 지키는 어떤 법률에 대해서도"라는 형태입니다. 실제 법률 조문 값은 예시용 정의와 `example`에서만 쓰고 어떤 정리의 가정도 아닙니다.
  - 예시값: 법원조직법 제45조 ④ 정년 (대법원장·대법관 70세, 그 밖의 법관 65세), 공직선거법 제16조 ① 대통령 피선거권 5년 이상 국내 거주. 둘 다 예시이며 이 프로젝트에서 현행 조문과 대조해 검증한 값이 아닙니다.
- 기간 계산: 월·년 단위 기간은 `Calendar` 매개변수로 두었고, 민법의 기간 계산(초일 불산입, 말일이 공휴일인 경우 등)은 모델에 없습니다. `Calendar.naive`는 예시에만 씁니다. 일 단위 기간과 경계 포함 여부는 조마다 'Reading'으로 적었습니다.
- 사실관계: 현행범 여부, 직무 관련성, 죄의 종류 같은 사실은 입력(Bool 등)으로 받습니다. 사실 인정은 하지 않습니다.
- 판례와 학설: 반영하지 않았습니다. 해석이 갈리는 곳은 아래처럼 두 읽기를 함께 두었습니다.

## 생성기와 위임 자리

`scripts/gen_text.py`는 문단과 호마다 '법률', '대통령령', '총리령', '부령'의 모든 출현을 찾아, 위임 패턴이나 언급 패턴 가운데 정확히 하나가 잡도록 강제합니다. 잡히지 않은 출현이 있으면 생성이 실패합니다.

- 위임 종류: byStatute("법률로 정한다", "법률로 정하되"), asStatuteProvides("법률이 정하는 바에 의하여/의한다"), statuteDefined, byStatuteMeans("법률로써", "법률에 의하여", 제12조 ①의 "법률에 의하지 아니하고는", "법률과 적법한 절차에 의하지 아니하고는"), presidentialDecree(제75조 "대통령령을 발할"), ministerialOrdinance, internalRules, internationalLaw(제6조 ② "국제법과 조약이 정하는 바에 의하여")
- 위임이 아닌 언급: legality(제13조 ① "행위시의 법률에 의하여"), bindingLaw(제103조), exceptionClause(제49조), subordination("법률에 저촉되지 아니하는 범위", "법령의 범위"), delegationSource(제75조·제95조의 명령 근거), reference(법률안, 법률의 효력, 제54조 ③ 1호 "헌법이나 법률에 의하여 설치된" 등)
- 제13조 ①을 위임에서 뺀 이유: 이 문구는 범죄를 정하는 법률이 행위 당시의 것이어야 한다는 형벌법규 법률주의의 제약입니다. 입법자에게 채울 사항을 맡기지 않으므로 위임 자리로 세지 않고 별도 종류(legality)로 표시합니다.
- 이번에 새로 잡힌 자리: 제6조 ②, 제12조 ① 두 곳, 제41조 ②, 제50조 ②, 제107조 ③. 위임에서 빠진 자리: 제13조 ①, 제54조 ③ 1호, 제89조 3호(대통령령안), 제95조의 대통령령, 제103조.

## 두 읽기(Reading A/B) 목록

| 조 | 읽기 A | 읽기 B | 정리 |
|---|---|---|---|
| 제50조 ① 단서 (비공개 의결) | 의결이므로 제49조 출석 요건(재적 과반수 출석)도 걸린다 | 문언대로 출석의원 과반수 찬성만 본다 | A로 통과하면 B로도 통과 (`art50_readingA_implies_B`), 갈리는 표결 예시 |
| 제105조 ②③ (연임 상한) | "연임할 수 있다"이므로 법률 상한이 있으면 2 이상이어야 한다 | 헌법은 상한에 제약을 두지 않는다 | A에서 대법관은 최소 12년 재직 가능, 상한 1의 법률 값은 B 모델에서만 허용 |
| 제110조 ④ (비상계엄 단심) | "법률이 정한 경우"가 초병·초소·유독음식물공급·포로에만 걸린다 | 여섯 종류 전체에 걸린다 | B가 허용하면 A도 허용 (`art110_B_implies_A`), 갈리는 사례 (`art110_readings_differ`) |
| 제129조·제130조 (공고와 의결) | 국회는 20일 공고 기간이 끝난 뒤에야 의결한다 | 두 기간의 선후를 헌법이 정하지 않는다 | A에서 의결은 공고일부터 20~60일 (`art129_130_readingA_window`) |
| 부칙 제2조 ① (시행일 40일 전까지) | 정확히 40일 전 당일도 적법 ("까지"는 그날 포함) | 40일을 넘어야 한다 | B면 A (`addendum2_strict_implies_timely`), 두 읽기가 갈리는 날은 정확히 40일 전 하루뿐 |
| 제60조 (동의의 효력) | 동의가 없으면 조약·파견은 효력이 없다 | 동의는 국회의 권한일 뿐 효력 요건이 아니다 | 둘 다 증명하고 하나를 고르지 않는다 (`ConsentAct.Valid`) |
| 제59조와 제76조 (긴급명령과 조세) | 긴급명령을 제59조의 법률로 본다 | 긴급명령은 법률이 아니므로 조세를 정하지 못한다 | 둘 다 적고 모순이라고 증명하지 않는다 (`TaxSetter.Allowed`). 토론 키 `q-tax-emergency` |

그 밖에 한 가지 읽기만 택하고 주석에 'Reading'으로 밝힌 곳이 40곳 남짓 있습니다(경계 포함 여부, 상대다수, 열거의 예시성 등). `grep -rn Reading KoreaConstitution`으로 볼 수 있습니다.
