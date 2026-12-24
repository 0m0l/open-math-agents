import OMAReductions.R_oeis_a120123_R1_H2_R1
import Mathlib

/-! A certified branch and bound search over digit multisets. -/

namespace OMA120123Long

open OMA.S_oeis_a120123

private def decimalDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, m =>
      if m = 0 then []
      else m % 10 :: decimalDigits r (m / 10)

private theorem decimalDigits_eq :
    ∀ r m : ℕ, m < 10 ^ r →
      decimalDigits r m = Nat.digits 10 m := by
  intro r
  induction r with
  | zero =>
      intro m hm
      have hz : m = 0 := by
        simp only [pow_zero] at hm
        omega
      subst m
      simp [decimalDigits]
  | succ r ih =>
      intro m hm
      by_cases hz : m = 0
      · subst m
        simp [decimalDigits]
      · have hp : 0 < m := by omega
        have hq : m / 10 < 10 ^ r := by
          rw [pow_succ] at hm
          omega
        rw [decimalDigits, if_neg hz,
          Nat.digits_of_two_le_of_pos
            (by decide : 2 ≤ 10) hp,
          ih _ hq]

/-! The totient table stores blocks of thirty-two entries in base 1024. -/

private def phiTable : List ℕ :=
  [
    62594097204354763806570958965477156048586808009628421597092113493869436151214285066940640658432,
    75154524699654056211449042481363694936470575226965370521360038582328724471306170940098871316496,
    150280411561291184665026290612852381043909732781491430988187205382885719014724471822387679117344,
    262900062151735354108691368083865323472236325959441593782747735897260270308130106054598717440032,
    217095382565046914536702007336013922977041284426013179715751803421742354612376550208881928785984,
    396472601168601016490700435366762927123162393013518679277885792244860146262448256898811096600640,
    463222363118394598339136249805202457651978470615832187263729342718454047487934131129033639002176,
    267255483807926576360533577260656101706669992557161842635842302208121387550010577709607029956704,
    500866692591816419593507154337404871634845375134671795460487387408303866962996864771233704837248,
    584271435796063283760070652528763553375739317949721142382085805346353329679003143695755620139104,
    450804902198907835772557014364173922966807427510731240117396527189386391677660491236819087872128,
    797210827208595746001295025628290012262195273572383330909534049543485910562718375794684323004576,
    684452928863058517958244689414676396515673037633050534735476226402262622607359306084818593497216,
    617886675069334403047881009132489154256863742106522973481271489625171648451184208025479461228736,
    997557509003835907337363806608080259054106400778713660456328840535741540416896850149715688751296,
    901381282435066015996992721427649125444860265862751289889709645119985589425214061385303420485760,
    751484016528287522653810625440387689406804052701980772220653846270096221624985161341176035741952,
    918296574530227840939146628460947064956665877067059181335784029333934165376701058379951718711552,
    1264478735966222714472032753064404866000179798693462113479629044949994854312897245362204803924160,
    876659805783985907349943982536233400683652141552015055425655347051212686344705000851059037782304,
    1252093565249863529445243155747508564692646715804459194869263338060571985354911415287178565648640,
    1352120688911772559777466945797188243171447149453534406831590234610075830676339121480620619497664,
    701617757958839195593180579333664264880357385079962764655188274154995725020916396439622914523456,
    1452582600848388463198486330296266915088727521855963459795840936568334599685911604389630922346848
  ]

private def phiFast (s : ℕ) : ℕ :=
  (phiTable.getD (s / 32) 0) /
    1024 ^ (s % 32) % 1024

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
private theorem phi_block (q : ℕ) (hq : q ≤ 23) :
    (List.range 32).all
      (fun r =>
        decide
          (phiFast (32 * q + r) =
            (32 * q + r).totient)) = true := by
  interval_cases q <;> decide +kernel

private theorem phiFast_eq (s : ℕ) (hs : s ≤ 756) :
    phiFast s = s.totient := by
  have hq : s / 32 ≤ 23 := by omega
  have hr : s % 32 ∈ List.range 32 :=
    List.mem_range.mpr
      (Nat.mod_lt _ (by decide))
  have hc :=
    List.all_eq_true.mp
      (phi_block (s / 32) hq) (s % 32) hr
  have he : 32 * (s / 32) + s % 32 = s := by
    omega
  rw [he] at hc
  exact of_decide_eq_true hc

/-! Elementary bounds for digit multisets. -/

private theorem digitBounds (d : ℕ) :
    ∀ l : List ℕ,
      (∀ b ∈ l, b ≤ d) →
      l.prod ≤ d ^ l.length ∧
        l.sum ≤ d * l.length := by
  intro l
  induction l with
  | nil =>
      simp
  | cons b l ih =>
      intro hb
      obtain ⟨hp, hs⟩ := ih
        (fun c hc =>
          hb c (List.mem_cons_of_mem b hc))
      have hbd := hb b List.mem_cons_self
      simp only [List.prod_cons, List.sum_cons,
        List.length_cons, pow_succ]
      constructor
      · calc
          b * l.prod ≤ d * d ^ l.length :=
            Nat.mul_le_mul hbd hp
          _ = d ^ l.length * d := Nat.mul_comm _ _
      · calc
          b + l.sum ≤ d + d * l.length :=
            Nat.add_le_add hbd hs
          _ = d * (l.length + 1) := by ring

private theorem sumLower :
    ∀ l : List ℕ,
      (∀ b ∈ l, 1 ≤ b) →
      l.length ≤ l.sum := by
  intro l
  induction l with
  | nil =>
      simp
  | cons b l ih =>
      intro hb
      have hhead := hb b List.mem_cons_self
      have htail := ih
        (fun c hc =>
          hb c (List.mem_cons_of_mem b hc))
      simp only [List.length_cons, List.sum_cons]
      omega

private theorem equalStats (d : ℕ) :
    ∀ l : List ℕ,
      (∀ b ∈ l, b = d) →
      l.prod = d ^ l.length ∧
        l.sum = d * l.length := by
  intro l
  induction l with
  | nil =>
      simp
  | cons b l ih =>
      intro hb
      obtain ⟨hp, hs⟩ := ih
        (fun c hc =>
          hb c (List.mem_cons_of_mem b hc))
      have he := hb b List.mem_cons_self
      simp only [List.prod_cons, List.sum_cons,
        List.length_cons, he, hp, hs, pow_succ]
      constructor <;> ring

private def repunit : ℕ → ℕ
  | 0 => 0
  | r + 1 => 1 + 10 * repunit r

private theorem repunit_le (a : ℕ) :
    ∀ l : List ℕ,
      (∀ b ∈ l, a ≤ b) →
      a * repunit l.length ≤ Nat.ofDigits 10 l := by
  intro l
  induction l with
  | nil =>
      simp [repunit]
  | cons b l ih =>
      intro hb
      have hhead := hb b List.mem_cons_self
      have htail := ih
        (fun c hc =>
          hb c (List.mem_cons_of_mem b hc))
      simp only [List.length_cons, repunit,
        Nat.ofDigits_cons]
      calc
        a * (1 + 10 * repunit l.length) =
            a + 10 * (a * repunit l.length) := by
              ring
        _ ≤ b + 10 * Nat.ofDigits 10 l :=
          Nat.add_le_add hhead
            (Nat.mul_le_mul_left 10 htail)

private theorem min_digit :
    ∀ l : List ℕ, l ≠ [] →
      ∃ a : ℕ, a ∈ l ∧ ∀ b ∈ l, a ≤ b := by
  intro l
  induction l with
  | nil =>
      intro h
      exact False.elim (h rfl)
  | cons b l ih =>
      intro _
      by_cases he : l = []
      · subst l
        refine ⟨b, by simp, ?_⟩
        simp
      · obtain ⟨a, ha, hmin⟩ := ih he
        by_cases hba : b ≤ a
        · refine ⟨b, List.mem_cons_self, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact le_rfl
          · exact hba.trans (hmin c hc)
        · refine
            ⟨a, List.mem_cons_of_mem b ha, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · omega
          · exact hmin c hc

/-! The search stores only a digit product and a digit sum. -/

private def leafCheck (len low p s : ℕ) : Bool :=
  if p % 9 = 0 ∧ s % 9 ≠ 0 then true
  else
    let m := p * phiFast s
    if m < low ∨
        10 ^ len ≤ m ∨
        m ≤ 139968 ∨
        m % 10 = 0 ∨
        m % 9 ≠ s % 9 then true
    else
      let ds := decimalDigits len m
      decide (ds.prod ≠ p ∨ ds.sum ≠ s)

private def scan :
    ℕ → ℕ → ℕ → ℕ → ℕ →
      ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, len, low, d, a, r, p, s =>
      if p * d ^ r * (s + d * r) < low then
        true
      else if r = 0 then
        leafCheck len low p s
      else if d ≤ a then
        leafCheck len low
          (p * d ^ r) (s + d * r)
      else if d = 5 then
        scan f len low (d - 1) a r p s
      else
        scan f len low d a (r - 1)
          (p * d) (s + d) &&
        scan f len low (d - 1) a r p s

/-! Completeness of every pruning and branching operation. -/

private theorem scan_sound :
    ∀ (fuel len low d a p s : ℕ)
      (l : List ℕ) (m : ℕ),
      d + l.length < fuel →
      a ≤ d →
      (∀ b ∈ l,
        a ≤ b ∧ b ≤ d ∧ b ≠ 5) →
      m = (p * l.prod) * (s + l.sum).totient →
      low ≤ m →
      scan fuel len low d a l.length p s = true →
      leafCheck len low
        (p * l.prod) (s + l.sum) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro len low d a p s l m hfuel
      omega
  | succ f ih =>
      intro len low d a p s l m
        hfuel had hb hm hlo hc
      have hbounds := digitBounds d l
        (fun b hmem => (hb b hmem).2.1)
      have hupper :
          m ≤ p * d ^ l.length *
            (s + d * l.length) := by
        rw [hm]
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left p hbounds.1)
          ((Nat.totient_le _).trans
            (Nat.add_le_add_left hbounds.2 s))
      have hprune :
          ¬ p * d ^ l.length *
            (s + d * l.length) < low := by
        omega
      rw [scan, if_neg hprune] at hc
      by_cases hr : l.length = 0
      · rw [if_pos hr] at hc
        have hn : l = [] := by
          cases l with
          | nil => rfl
          | cons b t => simp at hr
        subst l
        simpa using hc
      · rw [if_neg hr] at hc
        by_cases hda : d ≤ a
        · rw [if_pos hda] at hc
          have he : ∀ b ∈ l, b = d := by
            intro b hmem
            obtain ⟨h₁, h₂, h₃⟩ := hb b hmem
            omega
          obtain ⟨hp, hs⟩ := equalStats d l he
          simpa only [hp, hs] using hc
        · rw [if_neg hda] at hc
          by_cases hfive : d = 5
          · rw [if_pos hfive] at hc
            have hb' : ∀ b ∈ l,
                a ≤ b ∧ b ≤ d - 1 ∧ b ≠ 5 := by
              intro b hmem
              obtain ⟨h₁, h₂, h₃⟩ := hb b hmem
              exact ⟨h₁, by omega, h₃⟩
            exact ih len low (d - 1) a p s l m
              (by omega) (by omega)
              hb' hm hlo hc
          · rw [if_neg hfive] at hc
            simp only [Bool.and_eq_true] at hc
            by_cases hdmem : d ∈ l
            · let t := l.erase d
              have hp : l.Perm (d :: t) :=
                List.perm_cons_erase hdmem
              have hlen : l.length = t.length + 1 := by
                simpa only [List.length_cons]
                  using hp.length_eq
              have hprod : l.prod = d * t.prod := by
                simpa only [List.prod_cons]
                  using hp.prod_eq
              have hsum : l.sum = d + t.sum := by
                simpa only [List.sum_cons]
                  using hp.sum_eq
              have hbt : ∀ b ∈ t,
                  a ≤ b ∧ b ≤ d ∧ b ≠ 5 := by
                intro b hmem
                exact hb b
                  (hp.mem_iff.mpr
                    (List.mem_cons_of_mem d hmem))
              have hlen' : l.length - 1 = t.length := by
                omega
              have hct :
                  scan f len low d a t.length
                    (p * d) (s + d) = true := by
                simpa only [hlen'] using hc.1
              have hmt :
                  m = ((p * d) * t.prod) *
                    ((s + d) + t.sum).totient := by
                simpa only [hprod, hsum,
                  Nat.mul_assoc, Nat.add_assoc]
                    using hm
              have hres :=
                ih len low d a
                  (p * d) (s + d) t m
                  (by omega) had hbt hmt hlo hct
              simpa only [hprod, hsum,
                Nat.mul_assoc, Nat.add_assoc]
                  using hres
            · have hb' : ∀ b ∈ l,
                  a ≤ b ∧ b ≤ d - 1 ∧ b ≠ 5 := by
                intro b hmem
                obtain ⟨h₁, h₂, h₃⟩ := hb b hmem
                have hn : b ≠ d := by
                  intro he
                  subst b
                  exact hdmem hmem
                exact ⟨h₁, by omega, h₃⟩
              exact ih len low (d - 1) a p s l m
                (by omega) (by omega)
                hb' hm hlo hc.2

private def run (len a : ℕ) : Bool :=
  scan (len + 9) len
    (a * repunit len)
    9 a (len - 1) a a

private def checkLength (len : ℕ) : Bool :=
  (List.range 9).all fun i =>
    if i + 1 = 5 then true
    else run len (i + 1)

/-! The finite certificate is split into individual digit lengths. -/

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₁ (len : ℕ)
    (hl : 7 ≤ len) (hu : len ≤ 12) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₂ (len : ℕ)
    (hl : 13 ≤ len) (hu : len ≤ 18) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₃ (len : ℕ)
    (hl : 19 ≤ len) (hu : len ≤ 24) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₄ (len : ℕ)
    (hl : 25 ≤ len) (hu : len ≤ 30) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₅ (len : ℕ)
    (hl : 31 ≤ len) (hu : len ≤ 40) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₆ (len : ℕ)
    (hl : 41 ≤ len) (hu : len ≤ 60) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
private theorem checked₇ (len : ℕ)
    (hl : 61 ≤ len) (hu : len ≤ 84) :
    checkLength len = true := by
  interval_cases len <;> decide +kernel

private theorem checked (len : ℕ)
    (hl : 6 < len) (hu : len ≤ 84) :
    checkLength len = true := by
  by_cases h₁ : len ≤ 12
  · exact checked₁ len (by omega) h₁
  by_cases h₂ : len ≤ 18
  · exact checked₂ len (by omega) h₂
  by_cases h₃ : len ≤ 24
  · exact checked₃ len (by omega) h₃
  by_cases h₄ : len ≤ 30
  · exact checked₄ len (by omega) h₄
  by_cases h₅ : len ≤ 40
  · exact checked₅ len (by omega) h₅
  by_cases h₆ : len ≤ 60
  · exact checked₆ len (by omega) h₆
  exact checked₇ len (by omega) hu

/-! A fixed point of length at least seven cannot contain five. -/

private theorem no_five
    (l : List ℕ) (m : ℕ)
    (hm : m = l.prod * l.sum.totient)
    (hs : 2 < l.sum)
    (hmod : m % 10 ≠ 0) :
    5 ∉ l := by
  intro hfive
  have hp : l.Perm (5 :: l.erase 5) :=
    List.perm_cons_erase hfive
  have hprod :
      l.prod = 5 * (l.erase 5).prod := by
    simpa only [List.prod_cons] using hp.prod_eq
  obtain ⟨v, hv⟩ := Nat.totient_even hs
  have he :
      m = 10 * ((l.erase 5).prod * v) := by
    rw [hm, hprod, hv]
    ring
  apply hmod
  rw [he]
  omega

theorem long_bound
    (m : ℕ)
    (hm : 0 < m)
    (hf : IsDigitProductTotientSumFixedPoint m)
    (hl : 6 < (Nat.digits 10 m).length)
    (hu : (Nat.digits 10 m).length ≤ 84)
    (hz : 0 ∉ Nat.digits 10 m) :
    m ≤ 139968 := by
  by_contra hlarge
  let l := Nat.digits 10 m
  have he : m = l.prod * l.sum.totient := hf
  have hll : 6 < l.length := hl
  have hlu : l.length ≤ 84 := hu
  have hb : ∀ b ∈ l, 1 ≤ b ∧ b ≤ 9 := by
    intro b hmem
    have hhi :=
      Nat.digits_lt_base
        (by decide : 1 < 10) hmem
    have hne : b ≠ 0 := by
      intro h
      subst b
      exact hz hmem
    omega
  have hm10 : m % 10 ≠ 0 := by
    intro h
    apply hz
    rw [Nat.digits_of_two_le_of_pos
      (by decide : 2 ≤ 10) hm, h]
    exact List.mem_cons_self
  have hslo := sumLower l
    (fun b hmem => (hb b hmem).1)
  have h5 : 5 ∉ l :=
    no_five l m he (by omega) hm10
  have hne : l ≠ [] := by
    intro h
    simp [h] at hll
  obtain ⟨a, ha, hmin⟩ := min_digit l hne
  have ha1 := (hb a ha).1
  have ha9 := (hb a ha).2
  have ha5 : a ≠ 5 := by
    intro h
    subst a
    exact h5 ha
  have hlo : a * repunit l.length ≤ m := by
    have h := repunit_le a l hmin
    simpa only [l, Nat.ofDigits_digits] using h
  let t := l.erase a
  have hp : l.Perm (a :: t) :=
    List.perm_cons_erase ha
  have hlen : l.length = t.length + 1 := by
    simpa only [List.length_cons] using hp.length_eq
  have hprod : l.prod = a * t.prod := by
    simpa only [List.prod_cons] using hp.prod_eq
  have hsum : l.sum = a + t.sum := by
    simpa only [List.sum_cons] using hp.sum_eq
  have hbt : ∀ b ∈ t,
      a ≤ b ∧ b ≤ 9 ∧ b ≠ 5 := by
    intro b hmem
    have hmem' : b ∈ l :=
      hp.mem_iff.mpr
        (List.mem_cons_of_mem a hmem)
    refine ⟨hmin b hmem', (hb b hmem').2, ?_⟩
    intro h
    subst b
    exact h5 hmem'
  have hrun : run l.length a = true := by
    have hc :
        (List.range 9).all
          (fun i =>
            if i + 1 = 5 then true
            else run l.length (i + 1)) = true :=
      checked l.length hll hlu
    have hi : a - 1 ∈ List.range 9 :=
      List.mem_range.mpr (by omega)
    have hh := List.all_eq_true.mp hc (a - 1) hi
    have hidx : a - 1 + 1 = a := by omega
    rw [hidx, if_neg ha5] at hh
    exact hh
  have hcert :
      scan (l.length + 9) l.length
        (a * repunit l.length)
        9 a t.length a a = true := by
    unfold run at hrun
    have hlen' : l.length - 1 = t.length := by
      omega
    simpa only [hlen'] using hrun
  have hfix :
      m = (a * t.prod) * (a + t.sum).totient := by
    simpa only [hprod, hsum] using he
  have hleaf :=
    scan_sound (l.length + 9)
      l.length (a * repunit l.length)
      9 a a a t m
      (by omega) ha9 hbt hfix hlo hcert
  have hleaf' :
      leafCheck l.length
        (a * repunit l.length)
        l.prod l.sum = true := by
    rw [hprod, hsum]
    exact hleaf
  have hsbound : l.sum ≤ 756 := by
    have h :=
      (digitBounds 9 l
        (fun b hmem => (hb b hmem).2)).2
    omega
  have hup : m < 10 ^ l.length :=
    Nat.lt_base_pow_length_digits
      (by decide : 1 < 10)
  have hm9 : m % 9 = l.sum % 9 :=
    Nat.modEq_digits_sum 9 10 (by decide) m
  have hpre :
      ¬ (l.prod % 9 = 0 ∧ l.sum % 9 ≠ 0) := by
    rintro ⟨hp9, hs9⟩
    have hm9' : m % 9 = 0 := by
      rw [he, Nat.mul_mod, hp9]
      simp
    exact hs9 (hm9.symm.trans hm9')
  unfold leafCheck at hleaf'
  rw [if_neg hpre] at hleaf'
  dsimp only at hleaf'
  rw [phiFast_eq l.sum hsbound, ← he] at hleaf'
  have hskip :
      ¬ (m < a * repunit l.length ∨
        10 ^ l.length ≤ m ∨
        m ≤ 139968 ∨
        m % 10 = 0 ∨
        m % 9 ≠ l.sum % 9) := by
    omega
  rw [if_neg hskip,
    decimalDigits_eq _ _ hup] at hleaf'
  have hbad := of_decide_eq_true hleaf'
  exact hbad.elim (fun h => h rfl) (fun h => h rfl)

end OMA120123Long

theorem OMA.solution :
    OMA.R_oeis_a120123_R1_H2_R1.H2 := by
  intro m hm hf hl hu hz
  exact OMA120123Long.long_bound m hm hf hl hu hz
