import KoreaConstitution.Text.Data
import KoreaConstitution.Text.Classification
import KoreaConstitution.Text.Delegations
import KoreaConstitution.Core.Refs
import KoreaConstitution.Core.OpenTexture
import KoreaConstitution.Core.Delegation
/-!
# 텍스트 계층 점검

조 수, 번호 연속성, 항·호 수, 분류표와 조문 목록의 일치, 위임 자리 참조의 유효성을 커널로 확인한다.
-/
namespace KoreaConstitution.Text

/-- 본문은 130개조 -/
theorem main_count : mainArticles.length = 130 := by decide +kernel
/-- 부칙은 6개조 -/
theorem addenda_count : addenda.length = 6 := by decide +kernel
/-- 본문 조 번호는 1부터 130까지 빠짐없이 차례대로 -/
theorem main_numbers : mainArticles.map (·.num) = List.range' 1 130 := by decide +kernel
/-- 부칙 조 번호는 1부터 6까지 -/
theorem addenda_numbers : addenda.map (·.num) = List.range' 1 6 := by decide +kernel
/-- 장은 10개 -/
theorem chapter_count : (divisions.filter (fun d => d.sec == 0 && d.subsec == 0)).length = 10 := by decide +kernel
/-- 항 수가 생성 시점 값과 같다 -/
theorem paragraph_count : (mainArticles.map (·.paragraphs.length)).sum = expectedParagraphs := by decide +kernel
/-- 호 수가 생성 시점 값과 같다 -/
theorem item_count :
    (mainArticles.map (fun a => (a.paragraphs.map (·.items.length)).sum)).sum = expectedItems := by decide +kernel
/-- 분류표의 조 번호·장 번호가 본문과 같다 -/
theorem classes_align : mainClasses.map (fun c => (c.1, c.2.1)) = mainArticles.map (fun a => (a.num, a.chapter)) := by
  decide +kernel
theorem addenda_classes_align : addendaClasses.map (·.1) = addenda.map (·.num) := by decide +kernel

/-- 본문 조 찾기 -/
def article? (n : Nat) : Option Article := mainArticles.find? (·.num == n)
/-- 부칙 조 찾기 -/
def addendum? (n : Nat) : Option Article := addenda.find? (·.num == n)

/-- 장의 조 번호와 분류 -/
def classesOfChapter (c : Nat) : List (Nat × ArticleClass) :=
  (mainClasses.filter (fun x => x.2.1 == c)).map (fun x => (x.1, x.2.2))

/-- 참조가 실제 조·항·호를 가리키는가 (Bool, `decide`로 쓰기 좋게) -/
def refExistsB (r : KoreaConstitution.Ref) : Bool :=
  let arts := match r.part with | .main => mainArticles | .addenda => addenda
  match arts.find? (·.num == r.art) with
  | none => false
  | some a =>
    if r.para == 0 then true
    else match a.paragraphs.find? (·.num == r.para) with
      | none => false
      | some p => r.item == 0 || p.items.any (·.num == r.item)

def articlesOf : KoreaConstitution.Part → List Article
  | .main => mainArticles
  | .addenda => addenda

/-- 항 번호 없는 조의 호(제89조 1~17호)를 위해 para = 0, item ≠ 0 도 허용 -/
def refExists (r : KoreaConstitution.Ref) : Bool :=
  refExistsB r ||
  (r.para == 0 && r.item != 0 &&
    ((articlesOf r.part).find? (fun (a : Article) => a.num == r.art)).any
      (fun (a : Article) => a.paragraphs.any (fun (p : Paragraph) => p.num == 0 && p.items.any (fun (i : Item) => i.num == r.item))))

/-- 생성된 위임 자리 100곳이 모두 실제 조·항·호를 가리킨다 -/
theorem delegation_sites_exist :
    delegationSites.all (fun d => refExists { part := d.part, art := d.article, para := d.paragraph, item := d.item }) = true := by
  decide +kernel

theorem statute_mentions_exist :
    statuteMentions.all (fun d => refExists { part := d.part, art := d.article, para := d.paragraph, item := d.item }) = true := by
  decide +kernel

/-! ## 위임 자리 대조 도구 (각 단위가 공유)

단위는 자기가 만든 `Delegated` 값들의 `siteKey` 목록이 `sitesOf`/`sitesIn` 과 같음을 `decide +kernel` 로 보인다. -/

/-- core 위임 문구 → 텍스트 분류 -/
def phraseKind : KoreaConstitution.DelegationPhrase → DelegationKind
  | .byStatute => .byStatute
  | .asStatuteProvides => .asStatuteProvides
  | .statuteDefined => .statuteDefined
  | .byStatuteMeans => .byStatuteMeans
  | .presidentialDecree => .presidentialDecree
  | .ministerialOrdinance => .ministerialOrdinance
  | .internalRules => .internalRules
  | .internationalLaw => .internationalLaw

/-- 텍스트 분류 → core 위임 문구 -/
def phraseOfKind : DelegationKind → KoreaConstitution.DelegationPhrase
  | .byStatute => .byStatute
  | .asStatuteProvides => .asStatuteProvides
  | .statuteDefined => .statuteDefined
  | .byStatuteMeans => .byStatuteMeans
  | .presidentialDecree => .presidentialDecree
  | .ministerialOrdinance => .ministerialOrdinance
  | .internalRules => .internalRules
  | .internationalLaw => .internationalLaw

theorem phraseKind_phraseOfKind (k : DelegationKind) : phraseKind (phraseOfKind k) = k := by cases k <;> rfl

/-- 위임 자리 대조용 요약: (부, 조, 항, 호, 종류) -/
structure SiteKey where
  part : KoreaConstitution.Part := .main
  art : Nat
  para : Nat
  item : Nat
  kind : DelegationKind
  deriving DecidableEq, Repr

def siteKey {α : Type} (d : KoreaConstitution.Delegated α) : SiteKey :=
  { part := d.ref.part, art := d.ref.art, para := d.ref.para, item := d.ref.item, kind := phraseKind d.phrase }

def textSiteKey (s : DelegationSite) : SiteKey :=
  { part := s.part, art := s.article, para := s.paragraph, item := s.item, kind := s.kind }

/-- 한 조의 위임 자리 (텍스트 순서) -/
def sitesOf (p : KoreaConstitution.Part) (n : Nat) : List SiteKey :=
  (delegationSites.filter (fun s => s.part == p && s.article == n)).map textSiteKey

/-- 본문 제lo조~제hi조의 위임 자리 (텍스트 순서) -/
def sitesIn (lo hi : Nat) : List SiteKey :=
  (delegationSites.filter (fun s => s.part == .main && decide (lo ≤ s.article) && decide (s.article ≤ hi))).map textSiteKey

/-- 한 조의 위임 자리 수 -/
def siteCount (p : KoreaConstitution.Part) (n : Nat) : Nat := (sitesOf p n).length

/-- 생성기가 찾은 본문·부칙 위임 자리 수와 위임 아닌 법률 언급 수 -/
theorem delegation_site_total : delegationSites.length = 101 := by decide +kernel
theorem statute_mention_total : statuteMentions.length = 39 := by decide +kernel

/-- 제13조 ① "행위시의 법률에 의하여"는 위임 자리가 아니라 법률주의 언급으로 분류된다 -/
theorem art13_legality_not_delegation :
    siteCount .main 13 = 0 ∧
    statuteMentions.any (fun m => m.article == 13 && m.paragraph == 1 && m.kind == .legality) = true := by
  decide +kernel

/-- 제12조 ①, 제41조 ②, 제50조 ②, 제107조 ③ 의 위임 자리를 생성기가 잡는다 -/
theorem previously_missed_sites :
    ((sitesOf .main 12).filter (·.para == 1)).length = 2 ∧ (sitesOf .main 41).any (·.para == 2) = true ∧
    (sitesOf .main 50).any (·.para == 2) = true ∧ (sitesOf .main 107).any (·.para == 3) = true := by
  decide +kernel

/-- 문자열 s 가 참조 r 의 조(항이 지정되면 그 항) 원문 안에 그대로 들어 있는가.
    `OpenNorm.text`, `Right.text` 같은 인용이 원문과 글자 하나까지 같은지 확인할 때 쓴다. -/
def quotes (r : KoreaConstitution.Ref) (s : String) : Bool :=
  match (articlesOf r.part).find? (fun (a : Article) => a.num == r.art) with
  | none => false
  | some a => a.paragraphs.any (fun (p : Paragraph) =>
      (r.para == 0 || p.num == r.para) &&
      ((p.text.splitOn s).length > 1 || p.items.any (fun (i : Item) => (i.text.splitOn s).length > 1)))

/-! 인용 검사는 커널이 String.splitOn 을 줄이지 못해서 정리가 아니라 `#guard`(빌드 때 실행되는 검사)로 한다.
    검사가 거짓이면 빌드가 실패한다. 정리나 공리를 만들지 않는다. -/

-- core 에 정의된 개방적 규범의 인용문은 원문 그대로다
#guard [OpenNorm.dignity, OpenNorm.necessity, OpenNorm.essenceIntact].all (fun n => quotes n.ref n.text)
-- 인용 검사가 엉뚱한 문자열은 거절한다
#guard !(quotes (art 10) "존엄과 가치를 잃는다")
-- 항 지정이 다르면 거절한다 (제37조 ② 문구는 ①에 없다)
#guard !(quotes (art 37 1) OpenNorm.necessity.text)

end KoreaConstitution.Text
