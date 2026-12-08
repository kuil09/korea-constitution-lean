# korea-constitution-lean

대한민국헌법(헌법 제10호, 1987. 10. 29. 전부개정, 1988. 2. 25. 시행)을 Lean 4로 형식화하는 프로젝트.

- 빌드: `export PATH=$HOME/.elan/bin:$PATH && lake build` (Lean 4.36.0, core만)
- 검사: `scripts/check.sh`
- 구조: `KoreaConstitution/Core` (공유 타입), `KoreaConstitution/Text` (전문·조·항·호 원문 데이터, 생성),
  `KoreaConstitution/Chapters` (장별 작업 단위 11개), `KoreaConstitution/Audit.lean` (공리 감사)
- 작업 규칙: CONTRIBUTING.md
- 원문 출처: 국가법령정보센터 https://www.law.go.kr/LSW/lsInfoP.do?lsiSeq=61603&efYd=19880225

결과는 헌법 문언을 옮긴 모델에 대한 증명이고, 법적 해석이나 유권해석이 아니다.
