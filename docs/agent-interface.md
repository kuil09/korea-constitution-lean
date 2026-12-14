# 에이전트 인터페이스

## 공개 주소

기본 주소는 [헌법 근거 지도](https://kuil09.github.io/korea-constitution-lean/)다. 아래 주소는 읽기 전용 정적 파일이다. 서버에서 질의를 실행하는 REST 서비스나 MCP 서버를 의미하지 않는다.

| 상대 주소 | 내용 |
|---|---|
| llms.txt | 데이터와 사용 경계 안내 |
| api/v1/constitution.json | 전체 원문·참조·위임·주제·검토 메모·출처·빌드 정보 |
| api/v1/schema.json | 전체 카탈로그 JSON Schema |
| api/v1/article.schema.json | 개별 조문 근거 묶음의 JSON Schema |
| api/v1/articles/main-65.json | 본문 제65조의 근거 묶음 |
| api/v1/articles/addenda-2.json | 부칙 제2조의 근거 묶음 |
| api/v1/procedures.json | 여덟 수적 절차의 입력·공식·원문·전제·제외 범위 |
| stats.json | 해당 커밋의 Lean 빌드·공리 감사와 집계 |

본문과 부칙의 같은 번호를 합치지 않는다. 예를 들어 main-2와 addenda-2는 서로 다른 조문이다. 카탈로그에는 판본까지 포함한 canonicalId가 있다.

현재 주소는 배포가 갱신되면 바뀔 수 있다. 응답을 보관할 때 source.id, source.textSha256, build.commit을 함께 보관한다. 모든 법령의 현행성을 자동 보장하는 주소로 간주하지 않는다.

## 데이터 해석

source에는 공포일, 시행일, 공식 원문 주소, 정규화한 원문의 SHA-256과 보관 HTML의 SHA-256이 있다. 기존 원문의 수집 시각은 알려져 있지 않아 retrievedAt이 null이다. builtAt은 데이터 생성 시각이며 법령 수집 시각과 다르다.

build.verification이 verified이면 해당 빌드 보고서가 Lean 모델의 빌드와 허용 공리 감사를 통과했고, 검사한 소스 지문이 현재 생성에 사용한 소스와 일치한다는 뜻이다. sourceTreeSha256과 currentSourceTreeSha256은 검사 시점과 생성 시점의 파일 집합을 연결한다. 원문 추출과 자연어 해석 전체를 증명한 표시가 아니다. 근거가 없거나 로컬 미리보기이면 not_verified다.

참조의 status는 다음과 같이 읽는다.

| 상태 | 해석 |
|---|---|
| present | 선택한 스냅샷 데이터 안에 목표 조·항·호가 있음 |
| missing_in_snapshot | 같은 스냅샷에서 목표를 찾지 못함 |
| unresolved | 참조 해석을 확정하지 못함 |
| out_of_scope | 상대 법령 등이 수록 범위 밖에 있음 |

참조 검사의 method는 python_reference_resolution이다. 원문에서 모든 참조를 완전하게 추출했다는 주장은 하지 않는다. sourceSpan은 정규화한 해당 항 또는 호의 문자열에 대한 Unicode 코드포인트 기준 [start, end) 위치다. JavaScript 문자열의 UTF-16 인덱스와 일반적으로 같다고 가정하지 않는다.

위임 자리는 external_scope_unmapped로 표시한다. 현재 하위 법령을 연결하지 않았다는 뜻이다. 끊어진 참조나 법적 결함으로 분류하지 않는다.

reviews의 질문·가정·대안은 저장소의 검토 메모다. liveState는 null이며, issue URL의 존재나 오래된 라벨만으로 현재 열린 이슈·확정 해석을 주장해서는 안 된다. topics는 editorial_navigation이며 원문 인용망과 다르다.

## 수적 조건 CLI

저장소 루트에서 다음을 실행한다.

```bash
python3 scripts/procedure_cli.py list
python3 scripts/procedure_cli.py check impeachment-president --input '{"seated":300,"present":300,"yes":200,"sponsors":151}'
```

--input을 생략하면 표준입력에서 JSON 객체 하나를 읽는다. 계산이 완료되면 종료 코드는 0이다. 수적 요건 미충족도 정상적인 계산 결과이므로 0이다. 입력 누락·오류는 종료 코드 2이며, status를 반드시 함께 확인한다.

| status | 의미 |
|---|---|
| insufficient_input | 필요한 값이 부족함 |
| invalid_input | 알 수 없는 절차·필드, 잘못된 수치나 모순된 인원수 |
| threshold_met | 명시한 수적 조건을 모두 충족 |
| threshold_not_met | 수적 조건 중 하나 이상을 충족하지 못함 |

찬성 수가 출석 수보다 큰 입력, 음수, 소수, 불리언과 안전 정수 범위 밖의 수를 거부한다. 숫자 문자열을 자동 변환하지 않는다. JSON 중복 키도 거부한다.

### 절차 ID

- assembly-general
- bill-reconsideration
- impeachment-president
- impeachment-other
- martial-law-lift
- court-six-votes
- amendment-assembly
- amendment-referendum

입력 필드와 가상 예시는 list 응답의 각 절차에 있다. 실제 재적 인원이나 사건의 수치를 자동 조회하지 않는다.

### 결과를 답변에 사용하는 방법

예를 들어 재적 300명, 발의 151명, 출석 300명, 찬성 200명을 대통령 탄핵소추 계산에 넣으면 발의와 의결의 수적 조건이 충족된다. 답변에는 계산한 조건과 입력을 함께 적고, 위반 사실과 탄핵 사유, 전체 소추 절차의 적법성과 헌재의 심판은 검사하지 않았음을 보존한다.

result.legalConclusion은 null이고 verification.runtimeProof는 false다. 숫자 결과를 “Lean이 파면을 증명했다” 또는 “위헌으로 판정했다”고 바꿔 말하지 않는다.

웹과 CLI는 source/procedures.json을 같이 읽는다. CI는 그 JSON에서 생성한 KoreaConstitution/Interface/Procedures.lean의 동치 정리가 기존 모델과 맞는지 확인한다. 공식의 동치는 증명하되 입력 검증기와 JavaScript/Python 실행은 별도의 신뢰 범위로 남긴다.

CLI 결과의 modelBuildStatus는 일치하는 헌법 카탈로그의 build를 확인하도록 되어 있다. CLI를 실행했다는 사실만으로 저장소 전체 Lean 빌드가 통과했다고 주장하지 않는다.

## 웹 복사와 URL

조문 주소 예:

```text
https://kuil09.github.io/korea-constitution-lean/#view=explore&article=main-65
```

계산기 주소 예:

```text
https://kuil09.github.io/korea-constitution-lean/#view=calculator&article=main-65&procedure=impeachment-president
```

입력값은 URL에 자동 기록하지 않는다. “결과와 근거 복사” 또는 JSON 내려받기로 입력값을 포함한 결과를 보관한다. 값을 수정하면 이전 결과를 지우고 재계산을 요구한다.

## 실행과 재현

```bash
python3 scripts/gen_text.py --check
python3 scripts/gen_procedure_bridge.py --check
python3 scripts/test_evidence.py
python3 scripts/test_procedures.py
bash scripts/check.sh
```

Lean 없이 데이터와 화면만 확인하려면 README의 --preview 명령을 사용한다. 검증되지 않은 미리보기에 이전 커밋의 성공 로그를 붙이지 않는다.

## 다음 단계

현재 인터페이스는 정적 데이터와 로컬 CLI다. MCP·검색 서버·사건별 법률 상담은 이 버전의 구현 범위가 아니다. 해당 전송 계층이 추가되더라도 이 문서의 상태값과 출처·가정·제외 범위 계약을 유지한다.
