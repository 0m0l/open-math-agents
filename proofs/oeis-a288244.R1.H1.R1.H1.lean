import OMAReductions.R_oeis_a288244_R1_H1_R1

/-!
# The eleven exceptional A288244 gap products

The indices and prior numerical computation are from @RAMPKORV's reduction,
building on the original statement by Sudharsan Rajendiran and the independent
modular check by @i-kacba. The bounded odd-progression sieve and population
lemmas below are adapted from @VashaTS's Apache-2.0 OMA proof for Firoozbakht,
commit 0b4bf722b5. The reverse marking implication makes each segmented count
exact. We recover the ranks of all 44 primes before checking the 11 products.
-/


/-! A bitmap for a bounded arithmetic progression. -/
namespace OMA.PrimeProgression

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, k =>
      if k = 0 then 0 else
        let h := k/2
        let lower := repeatMarks p d h
        let upper := lower <<< (p*h)
        let extra := if k%2 = 1 then 1 <<< (p*(2*h)) else 0
        lower ||| (upper ||| extra)

private theorem or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by simp [Bit]

private theorem shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i-s) := by simp [Bit]

private theorem one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

theorem repeatMarks_bit (p d k i : ℕ) (hk : k < 2^d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p*j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k/2 < 2^d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k/2) i hd]
    have sec : Bit (repeatMarks p d (k/2)) (i-p*(k/2)) ↔
        ∃ j < k/2, i-p*(k/2) = p*j := ih _ _ hd
    rw [sec]
    constructor
    · rintro (⟨j, hj, eq⟩ | (⟨hle, j, hj, hq⟩ | tail))
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k/2+j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k%2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2*(k/2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j,hj,rfl⟩
      by_cases hj' : j < k/2
      · exact Or.inl ⟨j,hj',rfl⟩
      · right
        by_cases hhigh : j < 2*(k/2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j-k/2, by omega, (Nat.mul_sub p j (k/2)).symm⟩
        · right
          have h0 : k%2 = 1 := by omega
          have h1 : j = 2*(k/2) := by omega
          rw [if_pos h0, one_mark, h1]

def firstOffset (p base : ℕ) : ℕ :=
  p*p/2 + p*((base-p*p/2 +(p-1))/p) - base

def primeMarks (p depth base width : ℕ) : ℕ :=
  let offset := firstOffset p base
  if offset < width then
    repeatMarks p depth (1+(width-1-offset)/p) <<< offset
  else 0

def composite (ps : List ℕ) (depth base width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks p depth base width ||| mask)
    (if base=0 then 1 else 0)

private theorem mark_contains {p d base width i j : ℕ} (hp : 0 < p)
    (hw : width < 2^d) (hi : i < width)
    (hj : base+i = p*p/2 + p*j) : Bit (primeMarks p d base width) i := by
  let start := p*p/2
  let need := base-start
  let q := (need+(p-1))/p
  change base+i = start+p*j at hj
  have hbase : base ≤ start+p*q := by
    have hmod := Nat.mod_lt (need+(p-1)) hp
    have hdiv := Nat.div_add_mod (need+(p-1)) p
    change p*q+(need+(p-1))%p=need+(p-1) at hdiv
    dsimp [need] at hdiv hmod
    omega
  have hq : q ≤ j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul, Nat.mul_comm j p]
    dsimp [need]
    omega
  let t := j-q
  let offset := firstOffset p base
  have ht : p*t = p*j-p*q := Nat.mul_sub p j q
  have hoff : offset = start+p*q-base := rfl
  have he : i = offset+p*t := by
    rw [ht,hoff]
    have hmul := Nat.mul_le_mul_left p hq
    omega
  have hinside : offset < width := by omega
  have hcount : t < 1+(width-1-offset)/p := by
    have hm : p*t ≤ width-1-offset := by omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hm : t*p ≤ width-1-offset)
    omega
  have hdepth : 1+(width-1-offset)/p < 2^d := by
    have hd := Nat.div_le_self (width-1-offset) p
    omega
  unfold primeMarks
  rw [if_pos hinside, shift_bit]
  refine ⟨by omega, (repeatMarks_bit _ _ _ _ hdepth).mpr ⟨t,hcount,?_⟩⟩
  omega

private theorem marked_if_mem {ps : List ℕ} {p depth base width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks p depth base width) i) :
    Bit (composite ps depth base width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks q depth base width ||| composite ps depth base width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl|h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private theorem unit_marked (ps : List ℕ) (depth width : ℕ) :
    Bit (composite ps depth 0 width) 0 := by
  induction ps with
  | nil => simp [composite, Bit]
  | cons p ps ih =>
    change Bit (primeMarks p depth 0 width ||| composite ps depth 0 width) 0
    exact or_bit.mpr (Or.inr ih)

private theorem odd_factor {p q x : ℕ} (he : x=p*q) (odd : x%2=1) :
    p%2=1 ∧ q%2=1 := by
  rw [he, Nat.mul_mod] at odd
  have hp := Nat.mod_lt p (by decide : 0<2)
  have hq := Nat.mod_lt q (by decide : 0<2)
  have notp : p%2≠0 := by intro h; simp [h] at odd
  have notq : q%2≠0 := by intro h; simp [h] at odd
  omega

theorem unmarked_prime {ps : List ℕ} {bound depth base width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hwidth : width < 2^depth) (hi : i<width)
    (hxbound : 2*(base+i)+1 < (bound+1)^2)
    (hx : (composite ps depth base width).testBit i = false) :
    (2*(base+i)+1).Prime := by
  let x := 2*(base+i)+1
  have hpos : 0<x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hb : base=0 := by dsimp [x] at eq; omega
    have hz : i=0 := by dsimp [x] at eq; omega
    rw [hb,hz] at hx
    have hu := unit_marked ps depth width
    change (composite ps depth 0 width).testBit 0 = true at hu
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have prime : p.Prime := Nat.minFac_prime hn
  have sq : p^2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have small : p ≤ bound := by
    by_contra! h
    have hs : (bound+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound+1)^2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p*q at eq
  have odd : x%2=1 := by dsimp [x]; omega
  obtain ⟨op, oq⟩ := odd_factor eq odd
  have hp := prime.pos
  have order : p ≤ q := by
    rw [eq, pow_two] at sq
    exact Nat.le_of_mul_le_mul_left sq hp
  let j := (q-p)/2
  have qp : q=p+2*j := by dsimp [j]; omega
  have mul : p*q = p*p + 2*(p*j) := by rw [qp]; ring
  have oddSquare : (p*p)%2=1 := by rw [Nat.mul_mod,op]
  have hline : base+i = p*p/2+p*j := by dsimp [x] at eq; omega
  have hh := marked_if_mem (complete p small prime op) (mark_contains hp hwidth hi hline)
  change (composite ps depth base width).testBit i = true at hh
  rw [hx] at hh
  contradiction

end OMA.PrimeProgression

namespace OMA.PrimePopulation

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private theorem divide (left right word : ℕ) :
    population (left+right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private theorem crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i member
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp member]

private def octet (word : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256)))%16

private theorem octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private theorem octet_exact (word : ℕ) : octet word = population 8 word := by
  have exact_table := octet_table ⟨word%256, Nat.mod_lt _ (by decide)⟩
  have lookup : octet (word%256) = octet word := by simp [octet]
  rw [lookup] at exact_table
  exact exact_table.trans (crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private theorem pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8+(8+(8+8)) by decide, divide 8 24, divide 8 16, divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

private def width (n : ℕ) : ℕ := 32*2^n

private theorem double_width (n : ℕ) : width (n+1) = width n + width n := by
  simp [width, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private theorem population_full (n : ℕ) : population n ((1 <<< n)-1) = n := by
  unfold population
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [Finset.mem_range.mp hi]
    _ = _ := by simp

def countBlock : ℕ → ℕ → ℕ
  | 0, word => if word = 0 then 0 else
      if word = (1 <<< width 0)-1 then width 0 else pop32 word
  | step+1, word =>
    if word = 0 then 0 else if word = (1 <<< width (step+1))-1 then width (step+1) else
      let half := width step
      countBlock step (word % (1 <<< half)) + countBlock step (word >>> half)

theorem exactCount (depth word : ℕ) : countBlock depth word = population (width depth) word := by
  induction depth generalizing word with
  | zero =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width 0)-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        exact pop32_exact word
  | succ depth ih =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width (depth+1))-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        dsimp only
        rw [ih, ih, double_width, divide, crop]

theorem card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1:ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

def prefixPop (depth width word : ℕ) : ℕ :=
  countBlock depth (word % (1 <<< width))

theorem prefixPop_exact {depth width word : ℕ} (h : width ≤ 32*2^depth) :
    prefixPop depth width word = population width word := by
  unfold prefixPop
  rw [exactCount]
  have hw : PrimePopulation.width depth = width+(PrimePopulation.width depth-width) := by
    change width ≤ PrimePopulation.width depth at h
    omega
  conv_lhs => rw [hw,divide,crop]
  have hz : (word % (1 <<< width)) >>> width = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
  simp [hz,population]

def oddCount (width : ℕ) : ℕ :=
  Nat.count (fun i => (2*i+1).Prime) width

def checkedSegment (ps : List ℕ) (markDepth popDepth base width : ℕ) : ℕ :=
  width - prefixPop popDepth width (OMA.PrimeProgression.composite ps markDepth base width)

theorem oddCount_le_primeCounting {n slots : ℕ} (lo : 2 ≤ n) (hi : slots ≤ (n+1)/2) :
    1+oddCount slots ≤ n.primeCounting := by
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by intro i j eq; change 2*i+1 = 2*j+1 at eq; omega⟩
  let odd := ((Finset.range slots).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    change 2*i+1 = 2 at eq
    omega
  have incl : insert 2 odd ⊆ Nat.primesLE n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primesLE.mpr ⟨lo,Nat.prime_two⟩
    · obtain ⟨i,hi',eq⟩ := Finset.mem_map.mp hx
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hi'
      have hlt := Finset.mem_range.mp hr
      change 2*i+1 = x at eq
      exact Nat.mem_primesLE.mpr ⟨by omega,eq ▸ hp⟩
  have h := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have hc : odd.card = oddCount slots := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation

namespace OMA.PrimePopulation

theorem oddCount_eq_primeCounting {n : ℕ} (hn : 2≤n) :
    n.primeCounting = 1+oddCount ((n+1)/2) := by
  apply le_antisymm ?_ (oddCount_le_primeCounting hn (slots := (n+1)/2) (le_refl _))
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by
    intro i j eq
    change 2*i+1=2*j+1 at eq
    omega⟩
  let odd := ((Finset.range ((n+1)/2)).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro has
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp has
    change 2*i+1=2 at eq
    omega
  have covers : Nat.primesLE n ⊆ insert 2 odd := by
    intro p hp
    obtain ⟨hpn,prime⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_insert.mpr
    rcases prime.eq_two_or_odd with e|r
    · exact Or.inl e
    · right
      have value : 2*(p/2)+1=p := by omega
      have hlt : p/2<(n+1)/2 := by omega
      exact Finset.mem_map.mpr ⟨p/2,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt,value.symm ▸ prime⟩,value⟩
  have h := Finset.card_le_card covers
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have eq : odd.card=oddCount ((n+1)/2) := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation
/- The test uses each odd trial divisor up through the relevant square root. -/
namespace OMA.PrimeSieveBase

private def checks (trial q : ℕ) : Bool :=
  decide (3≤q ∧ q%2=1) &&
  (List.range' 3 (trial-2)).all (fun k => decide (q≤k ∨ q%k≠0))

def smallPrimes (bound trial : ℕ) : List ℕ :=
  (List.range (bound+1)).filter (checks trial)

theorem mem_smallPrimes {q bound trial : ℕ} (hq : q≤bound) (prime : q.Prime) (odd : q%2=1) :
    q ∈ smallPrimes bound trial := by
  unfold smallPrimes checks
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨by omega,⟨by have := prime.two_le; omega,odd⟩,?_⟩
  intro k member
  have lower := (List.mem_range'_1.mp member).1
  by_cases order : q≤k
  · exact Or.inl order
  · right
    intro zero
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero zero) (by omega) (by omega) prime

end OMA.PrimeSieveBase

namespace OMA.GapRanks
open OMA.PrimeProgression OMA.PrimePopulation

private theorem mark_excludes_prime {p d base width i : ℕ} (hp : 3 ≤ p)
    (ho : p%2 = 1) (hw : width < 2^d) (mark : Bit (primeMarks p d base width) i) :
    ¬ (2*(base+i)+1).Prime := by
  simp only [primeMarks] at mark
  split at mark
  next inside =>
    obtain ⟨off, bit⟩ := (show firstOffset p base ≤ i ∧
      Bit (repeatMarks p d (1+(width-1-firstOffset p base)/p)) (i-firstOffset p base) by
        simpa [Bit] using mark)
    have small : 1+(width-1-firstOffset p base)/p < 2^d := by
      have := Nat.div_le_self (width-1-firstOffset p base) p
      omega
    obtain ⟨j,_,hj⟩ := (repeatMarks_bit _ _ _ _ small).mp bit
    let start := p*p/2
    let z := (base-start+(p-1))/p
    have up : base ≤ start+p*z := by
      have md := Nat.mod_lt (base-start+(p-1)) (by omega : 0 < p)
      have dd := Nat.div_add_mod (base-start+(p-1)) p
      change p*z + (base-start+(p-1))%p = base-start+(p-1) at dd
      omega
    have offeq : firstOffset p base = start+p*z-base := rfl
    have eq : base+i = start + p*z+p*j := by omega
    have odd : (p*p)%2=1 := by rw [Nat.mul_mod,ho]
    have square : 2*start+1 = p*p := by dsimp [start]; omega
    have fac : 2*(base+i)+1 = p*(p+2*z+2*j) := by
      rw [eq]; linear_combination square
    apply Nat.not_prime_of_dvd_of_lt (show p ∣ 2*(base+i)+1 from ⟨_,fac⟩) (by omega)
    rw [fac]
    nlinarith
  next => simp [Bit] at mark

private theorem prime_unmarked {ps : List ℕ} {d base width i : ℕ}
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1) (hw : width < 2^d)
    (prime : (2*(base+i)+1).Prime) :
    (composite ps d base width).testBit i = false := by
  induction ps with
  | nil =>
    by_cases hb : base=0
    · subst base
      have hi : i ≠ 0 := by intro e; subst i; exact Nat.not_prime_one prime
      change (1 : ℕ).testBit i = false
      exact Bool.eq_false_iff.mpr (fun h => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
    · simp [composite,hb]
  | cons p ps ih =>
    have t := sound p (List.mem_cons_self ..)
    have h := ih (fun q hq => sound q (List.mem_cons_of_mem _ hq))
    have hno : ¬Bit (primeMarks p d base width) i :=
      fun mark => mark_excludes_prime t.1 t.2 hw mark prime
    change ((primeMarks p d base width) ||| (composite ps d base width)).testBit i = false
    simp [Nat.testBit_or,h,Bool.eq_false_iff.mpr hno]

theorem segment_exact {ps : List ℕ} {bound d depth base width : ℕ}
    (full : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (hw : width < 2^d) (hp : width ≤ 32*2^depth)
    (limit : 2*(base+width) ≤ (bound+1)^2) :
    checkedSegment ps d depth base width =
      Nat.count (fun i => (2*(base+i)+1).Prime) width := by
  unfold checkedSegment
  rw [prefixPop_exact hp,card_eq,Nat.count_eq_card_filter_range]
  let word := composite ps d base width
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range width)
    (fun i => word.testBit i = true)
  rw [Finset.card_range] at total
  have eq : (Finset.range width).filter (fun i => ¬word.testBit i = true) =
      (Finset.range width).filter (fun i => (2*(base+i)+1).Prime) := by
    apply Finset.filter_congr
    intro i hi
    constructor
    · intro zero
      exact unmarked_prime full hw (Finset.mem_range.mp hi) (by
        have := Finset.mem_range.mp hi; omega) (Bool.eq_false_iff.mpr zero)
    · intro prime
      have h := prime_unmarked sound hw (base:=base) (i:=i) prime
      change ¬(composite ps d base width).testBit i = true
      simp [h]
  rw [eq] at total
  change width - ((Finset.range width).filter (fun i => word.testBit i = true)).card = _
  omega

theorem advance {ps : List ℕ} {bound d depth base width c v : ℕ}
    (full : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (hw : width < 2^d) (hp : width ≤ 32*2^depth)
    (limit : 2*(base+width) ≤ (bound+1)^2) (old : oddCount base = c)
    (seg : checkedSegment ps d depth base width = v) : oddCount (base+width) = c+v := by
  change Nat.count _ (base+width) = c+v
  rw [Nat.count_add, ← segment_exact full sound hw hp limit, seg]
  exact congrArg (·+v) old

theorem rank_of_count {slots k x : ℕ} (hx : x=2*slots+1) (lo : 0<slots)
    (cnt : oddCount slots=k-2) (hk : 2≤k) (prime : x.Prime) :
    OMA.S_oeis_a288244.prime k = x := by
  have hpc := oddCount_eq_primeCounting (n:=x-1) (by omega)
  have hcount : Nat.count Nat.Prime x = k-1 := by
    rw [show x=(x-1)+1 by omega]
    change (x-1).primeCounting = k-1
    rw [hpc,show (x-1+1)/2=slots by omega,cnt]
    omega
  unfold OMA.S_oeis_a288244.prime
  rw [← hcount,Nat.nth_count prime]

end OMA.GapRanks

namespace OMA.GapRanks
open OMA.PrimeProgression OMA.PrimePopulation OMA.PrimeSieveBase

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem enumerated : smallPrimes 4600 68 = primes := by decide +kernel
set_option maxRecDepth 20000 in
private theorem full : ∀ p ≤ 4600, p.Prime → p%2=1 → p∈primes := by
  intro p hp pp ho
  rw [← enumerated]
  exact mem_smallPrimes hp pp ho
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem sound : ∀ p ∈ primes, 3 ≤ p ∧ p%2=1 := by
  intro p hp
  exact (List.all_eq_true.mp (by decide +kernel : primes.all (fun q => decide (3≤q ∧ q%2=1)) = true) p hp) |> of_decide_eq_true
private theorem state0 : oddCount 0=0 := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment1 : checkedSegment primes 20 14 0 524288=82024 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state1 : oddCount 524288=82024 := @advance primes 4600 20 14 0 524288 0 82024 full sound (by decide) (by decide) (by decide) state0 segment1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment2 : checkedSegment primes 20 14 524288 524288=73586 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state2 : oddCount 1048576=155610 := @advance primes 4600 20 14 524288 524288 82024 73586 full sound (by decide) (by decide) (by decide) state1 segment2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment3 : checkedSegment primes 20 14 1048576 524288=70938 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state3 : oddCount 1572864=226548 := @advance primes 4600 20 14 1048576 524288 155610 70938 full sound (by decide) (by decide) (by decide) state2 segment3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment4 : checkedSegment primes 20 14 1572864 524288=69398 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state4 : oddCount 2097152=295946 := @advance primes 4600 20 14 1572864 524288 226548 69398 full sound (by decide) (by decide) (by decide) state3 segment4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment5 : checkedSegment primes 19 14 2097152 272151=35555 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state5 : oddCount 2369303=331501 := @advance primes 4600 19 14 2097152 272151 295946 35555 full sound (by decide) (by decide) (by decide) state4 segment5
private theorem prime331503 : OMA.S_oeis_a288244.prime 331503 = 4738607 := rank_of_count (slots:=2369303) rfl (by decide) state5 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment6 : checkedSegment primes 1 0 2369303 1=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state6 : oddCount 2369304=331502 := @advance primes 4600 1 0 2369303 1 331501 1 full sound (by decide) (by decide) (by decide) state5 segment6
private theorem prime331504 : OMA.S_oeis_a288244.prime 331504 = 4738609 := rank_of_count (slots:=2369304) rfl (by decide) state6 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment7 : checkedSegment primes 5 0 2369304 21=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state7 : oddCount 2369325=331503 := @advance primes 4600 5 0 2369304 21 331502 1 full sound (by decide) (by decide) (by decide) state6 segment7
private theorem prime331505 : OMA.S_oeis_a288244.prime 331505 = 4738651 := rank_of_count (slots:=2369325) rfl (by decide) state7 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment8 : checkedSegment primes 6 1 2369325 63=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state8 : oddCount 2369388=331504 := @advance primes 4600 6 1 2369325 63 331503 1 full sound (by decide) (by decide) (by decide) state7 segment8
private theorem prime331506 : OMA.S_oeis_a288244.prime 331506 = 4738777 := rank_of_count (slots:=2369388) rfl (by decide) state8 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment9 : checkedSegment primes 19 14 2369388 389928=50487 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state9 : oddCount 2759316=381991 := @advance primes 4600 19 14 2369388 389928 331504 50487 full sound (by decide) (by decide) (by decide) state8 segment9
private theorem prime381993 : OMA.S_oeis_a288244.prime 381993 = 5518633 := rank_of_count (slots:=2759316) rfl (by decide) state9 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment10 : checkedSegment primes 5 0 2759316 20=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state10 : oddCount 2759336=381992 := @advance primes 4600 5 0 2759316 20 381991 1 full sound (by decide) (by decide) (by decide) state9 segment10
private theorem prime381994 : OMA.S_oeis_a288244.prime 381994 = 5518673 := rank_of_count (slots:=2759336) rfl (by decide) state10 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment11 : checkedSegment primes 3 0 2759336 7=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state11 : oddCount 2759343=381993 := @advance primes 4600 3 0 2759336 7 381992 1 full sound (by decide) (by decide) (by decide) state10 segment11
private theorem prime381995 : OMA.S_oeis_a288244.prime 381995 = 5518687 := rank_of_count (slots:=2759343) rfl (by decide) state11 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment12 : checkedSegment primes 7 2 2759343 65=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state12 : oddCount 2759408=381994 := @advance primes 4600 7 2 2759343 65 381993 1 full sound (by decide) (by decide) (by decide) state11 segment12
private theorem prime381996 : OMA.S_oeis_a288244.prime 381996 = 5518817 := rank_of_count (slots:=2759408) rfl (by decide) state12 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment13 : checkedSegment primes 18 13 2759408 257698=33071 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state13 : oddCount 3017106=415065 := @advance primes 4600 18 13 2759408 257698 381994 33071 full sound (by decide) (by decide) (by decide) state12 segment13
private theorem prime415067 : OMA.S_oeis_a288244.prime 415067 = 6034213 := rank_of_count (slots:=3017106) rfl (by decide) state13 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment14 : checkedSegment primes 4 0 3017106 14=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state14 : oddCount 3017120=415066 := @advance primes 4600 4 0 3017106 14 415065 1 full sound (by decide) (by decide) (by decide) state13 segment14
private theorem prime415068 : OMA.S_oeis_a288244.prime 415068 = 6034241 := rank_of_count (slots:=3017120) rfl (by decide) state14 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment15 : checkedSegment primes 2 0 3017120 3=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state15 : oddCount 3017123=415067 := @advance primes 4600 2 0 3017120 3 415066 1 full sound (by decide) (by decide) (by decide) state14 segment15
private theorem prime415069 : OMA.S_oeis_a288244.prime 415069 = 6034247 := rank_of_count (slots:=3017123) rfl (by decide) state15 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment16 : checkedSegment primes 7 2 3017123 73=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state16 : oddCount 3017196=415068 := @advance primes 4600 7 2 3017123 73 415067 1 full sound (by decide) (by decide) (by decide) state15 segment16
private theorem prime415070 : OMA.S_oeis_a288244.prime 415070 = 6034393 := rank_of_count (slots:=3017196) rfl (by decide) state16 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment17 : checkedSegment primes 18 13 3017196 168477=21540 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state17 : oddCount 3185673=436608 := @advance primes 4600 18 13 3017196 168477 415068 21540 full sound (by decide) (by decide) (by decide) state16 segment17
private theorem prime436610 : OMA.S_oeis_a288244.prime 436610 = 6371347 := rank_of_count (slots:=3185673) rfl (by decide) state17 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment18 : checkedSegment primes 4 0 3185673 12=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state18 : oddCount 3185685=436609 := @advance primes 4600 4 0 3185673 12 436608 1 full sound (by decide) (by decide) (by decide) state17 segment18
private theorem prime436611 : OMA.S_oeis_a288244.prime 436611 = 6371371 := rank_of_count (slots:=3185685) rfl (by decide) state18 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment19 : checkedSegment primes 4 0 3185685 15=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state19 : oddCount 3185700=436610 := @advance primes 4600 4 0 3185685 15 436609 1 full sound (by decide) (by decide) (by decide) state18 segment19
private theorem prime436612 : OMA.S_oeis_a288244.prime 436612 = 6371401 := rank_of_count (slots:=3185700) rfl (by decide) state19 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment20 : checkedSegment primes 7 2 3185700 68=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state20 : oddCount 3185768=436611 := @advance primes 4600 7 2 3185700 68 436610 1 full sound (by decide) (by decide) (by decide) state19 segment20
private theorem prime436613 : OMA.S_oeis_a288244.prime 436613 = 6371537 := rank_of_count (slots:=3185768) rfl (by decide) state20 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment21 : checkedSegment primes 19 14 3185768 293542=37414 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state21 : oddCount 3479310=474025 := @advance primes 4600 19 14 3185768 293542 436611 37414 full sound (by decide) (by decide) (by decide) state20 segment21
private theorem prime474027 : OMA.S_oeis_a288244.prime 474027 = 6958621 := rank_of_count (slots:=3479310) rfl (by decide) state21 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment22 : checkedSegment primes 4 0 3479310 14=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state22 : oddCount 3479324=474026 := @advance primes 4600 4 0 3479310 14 474025 1 full sound (by decide) (by decide) (by decide) state21 segment22
private theorem prime474028 : OMA.S_oeis_a288244.prime 474028 = 6958649 := rank_of_count (slots:=3479324) rfl (by decide) state22 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment23 : checkedSegment primes 4 0 3479324 9=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state23 : oddCount 3479333=474027 := @advance primes 4600 4 0 3479324 9 474026 1 full sound (by decide) (by decide) (by decide) state22 segment23
private theorem prime474029 : OMA.S_oeis_a288244.prime 474029 = 6958667 := rank_of_count (slots:=3479333) rfl (by decide) state23 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment24 : checkedSegment primes 7 2 3479333 67=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state24 : oddCount 3479400=474028 := @advance primes 4600 7 2 3479333 67 474027 1 full sound (by decide) (by decide) (by decide) state23 segment24
private theorem prime474030 : OMA.S_oeis_a288244.prime 474030 = 6958801 := rank_of_count (slots:=3479400) rfl (by decide) state24 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment25 : checkedSegment primes 18 13 3479400 135759=17205 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state25 : oddCount 3615159=491233 := @advance primes 4600 18 13 3479400 135759 474028 17205 full sound (by decide) (by decide) (by decide) state24 segment25
private theorem prime491235 : OMA.S_oeis_a288244.prime 491235 = 7230319 := rank_of_count (slots:=3615159) rfl (by decide) state25 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment26 : checkedSegment primes 2 0 3615159 2=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state26 : oddCount 3615161=491234 := @advance primes 4600 2 0 3615159 2 491233 1 full sound (by decide) (by decide) (by decide) state25 segment26
private theorem prime491236 : OMA.S_oeis_a288244.prime 491236 = 7230323 := rank_of_count (slots:=3615161) rfl (by decide) state26 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment27 : checkedSegment primes 3 0 3615161 4=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state27 : oddCount 3615165=491235 := @advance primes 4600 3 0 3615161 4 491234 1 full sound (by decide) (by decide) (by decide) state26 segment27
private theorem prime491237 : OMA.S_oeis_a288244.prime 491237 = 7230331 := rank_of_count (slots:=3615165) rfl (by decide) state27 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment28 : checkedSegment primes 7 2 3615165 74=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state28 : oddCount 3615239=491236 := @advance primes 4600 7 2 3615165 74 491235 1 full sound (by decide) (by decide) (by decide) state27 segment28
private theorem prime491238 : OMA.S_oeis_a288244.prime 491238 = 7230479 := rank_of_count (slots:=3615239) rfl (by decide) state28 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment29 : checkedSegment primes 18 13 3615239 195369=24670 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state29 : oddCount 3810608=515906 := @advance primes 4600 18 13 3615239 195369 491236 24670 full sound (by decide) (by decide) (by decide) state28 segment29
private theorem prime515908 : OMA.S_oeis_a288244.prime 515908 = 7621217 := rank_of_count (slots:=3810608) rfl (by decide) state29 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment30 : checkedSegment primes 5 0 3810608 16=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state30 : oddCount 3810624=515907 := @advance primes 4600 5 0 3810608 16 515906 1 full sound (by decide) (by decide) (by decide) state29 segment30
private theorem prime515909 : OMA.S_oeis_a288244.prime 515909 = 7621249 := rank_of_count (slots:=3810624) rfl (by decide) state30 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment31 : checkedSegment primes 3 0 3810624 5=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state31 : oddCount 3810629=515908 := @advance primes 4600 3 0 3810624 5 515907 1 full sound (by decide) (by decide) (by decide) state30 segment31
private theorem prime515910 : OMA.S_oeis_a288244.prime 515910 = 7621259 := rank_of_count (slots:=3810629) rfl (by decide) state31 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment32 : checkedSegment primes 7 2 3810629 70=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state32 : oddCount 3810699=515909 := @advance primes 4600 7 2 3810629 70 515908 1 full sound (by decide) (by decide) (by decide) state31 segment32
private theorem prime515911 : OMA.S_oeis_a288244.prime 515911 = 7621399 := rank_of_count (slots:=3810699) rfl (by decide) state32 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment33 : checkedSegment primes 18 13 3810699 164250=20740 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state33 : oddCount 3974949=536649 := @advance primes 4600 18 13 3810699 164250 515909 20740 full sound (by decide) (by decide) (by decide) state32 segment33
private theorem prime536651 : OMA.S_oeis_a288244.prime 536651 = 7949899 := rank_of_count (slots:=3974949) rfl (by decide) state33 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment34 : checkedSegment primes 5 0 3974949 17=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state34 : oddCount 3974966=536650 := @advance primes 4600 5 0 3974949 17 536649 1 full sound (by decide) (by decide) (by decide) state33 segment34
private theorem prime536652 : OMA.S_oeis_a288244.prime 536652 = 7949933 := rank_of_count (slots:=3974966) rfl (by decide) state34 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment35 : checkedSegment primes 6 1 3974966 34=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state35 : oddCount 3975000=536651 := @advance primes 4600 6 1 3974966 34 536650 1 full sound (by decide) (by decide) (by decide) state34 segment35
private theorem prime536653 : OMA.S_oeis_a288244.prime 536653 = 7950001 := rank_of_count (slots:=3975000) rfl (by decide) state35 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment36 : checkedSegment primes 6 1 3975000 54=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state36 : oddCount 3975054=536652 := @advance primes 4600 6 1 3975000 54 536651 1 full sound (by decide) (by decide) (by decide) state35 segment36
private theorem prime536654 : OMA.S_oeis_a288244.prime 536654 = 7950109 := rank_of_count (slots:=3975054) rfl (by decide) state36 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment37 : checkedSegment primes 18 13 3975054 235560=29558 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state37 : oddCount 4210614=566210 := @advance primes 4600 18 13 3975054 235560 536652 29558 full sound (by decide) (by decide) (by decide) state36 segment37
private theorem prime566212 : OMA.S_oeis_a288244.prime 566212 = 8421229 := rank_of_count (slots:=4210614) rfl (by decide) state37 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment38 : checkedSegment primes 3 0 4210614 6=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state38 : oddCount 4210620=566211 := @advance primes 4600 3 0 4210614 6 566210 1 full sound (by decide) (by decide) (by decide) state37 segment38
private theorem prime566213 : OMA.S_oeis_a288244.prime 566213 = 8421241 := rank_of_count (slots:=4210620) rfl (by decide) state38 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment39 : checkedSegment primes 3 0 4210620 5=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state39 : oddCount 4210625=566212 := @advance primes 4600 3 0 4210620 5 566211 1 full sound (by decide) (by decide) (by decide) state38 segment39
private theorem prime566214 : OMA.S_oeis_a288244.prime 566214 = 8421251 := rank_of_count (slots:=4210625) rfl (by decide) state39 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment40 : checkedSegment primes 7 2 4210625 76=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state40 : oddCount 4210701=566213 := @advance primes 4600 7 2 4210625 76 566212 1 full sound (by decide) (by decide) (by decide) state39 segment40
private theorem prime566215 : OMA.S_oeis_a288244.prime 566215 = 8421403 := rank_of_count (slots:=4210701) rfl (by decide) state40 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment41 : checkedSegment primes 18 13 4210701 248025=31094 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state41 : oddCount 4458726=597307 := @advance primes 4600 18 13 4210701 248025 566213 31094 full sound (by decide) (by decide) (by decide) state40 segment41
private theorem prime597309 : OMA.S_oeis_a288244.prime 597309 = 8917453 := rank_of_count (slots:=4458726) rfl (by decide) state41 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment42 : checkedSegment primes 3 0 4458726 5=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state42 : oddCount 4458731=597308 := @advance primes 4600 3 0 4458726 5 597307 1 full sound (by decide) (by decide) (by decide) state41 segment42
private theorem prime597310 : OMA.S_oeis_a288244.prime 597310 = 8917463 := rank_of_count (slots:=4458731) rfl (by decide) state42 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment43 : checkedSegment primes 5 0 4458731 30=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state43 : oddCount 4458761=597309 := @advance primes 4600 5 0 4458731 30 597308 1 full sound (by decide) (by decide) (by decide) state42 segment43
private theorem prime597311 : OMA.S_oeis_a288244.prime 597311 = 8917523 := rank_of_count (slots:=4458761) rfl (by decide) state43 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment44 : checkedSegment primes 7 2 4458761 70=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state44 : oddCount 4458831=597310 := @advance primes 4600 7 2 4458761 70 597309 1 full sound (by decide) (by decide) (by decide) state43 segment44
private theorem prime597312 : OMA.S_oeis_a288244.prime 597312 = 8917663 := rank_of_count (slots:=4458831) rfl (by decide) state44 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment45 : checkedSegment primes 20 14 4458831 524288=65210 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state45 : oddCount 4983119=662520 := @advance primes 4600 20 14 4458831 524288 597310 65210 full sound (by decide) (by decide) (by decide) state44 segment45
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment46 : checkedSegment primes 20 14 4983119 524288=64894 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state46 : oddCount 5507407=727414 := @advance primes 4600 20 14 4983119 524288 662520 64894 full sound (by decide) (by decide) (by decide) state45 segment46
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment47 : checkedSegment primes 20 14 5507407 524288=64543 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state47 : oddCount 6031695=791957 := @advance primes 4600 20 14 5507407 524288 727414 64543 full sound (by decide) (by decide) (by decide) state46 segment47
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment48 : checkedSegment primes 20 14 6031695 524288=64066 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state48 : oddCount 6555983=856023 := @advance primes 4600 20 14 6031695 524288 791957 64066 full sound (by decide) (by decide) (by decide) state47 segment48
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment49 : checkedSegment primes 20 14 6555983 524288=63818 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state49 : oddCount 7080271=919841 := @advance primes 4600 20 14 6555983 524288 856023 63818 full sound (by decide) (by decide) (by decide) state48 segment49
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment50 : checkedSegment primes 20 14 7080271 524288=63483 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state50 : oddCount 7604559=983324 := @advance primes 4600 20 14 7080271 524288 919841 63483 full sound (by decide) (by decide) (by decide) state49 segment50
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment51 : checkedSegment primes 20 14 7604559 524288=63292 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state51 : oddCount 8128847=1046616 := @advance primes 4600 20 14 7604559 524288 983324 63292 full sound (by decide) (by decide) (by decide) state50 segment51
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment52 : checkedSegment primes 20 14 8128847 524288=63058 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state52 : oddCount 8653135=1109674 := @advance primes 4600 20 14 8128847 524288 1046616 63058 full sound (by decide) (by decide) (by decide) state51 segment52
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment53 : checkedSegment primes 20 14 8653135 524288=62880 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state53 : oddCount 9177423=1172554 := @advance primes 4600 20 14 8653135 524288 1109674 62880 full sound (by decide) (by decide) (by decide) state52 segment53
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment54 : checkedSegment primes 20 14 9177423 524288=62523 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state54 : oddCount 9701711=1235077 := @advance primes 4600 20 14 9177423 524288 1172554 62523 full sound (by decide) (by decide) (by decide) state53 segment54
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment55 : checkedSegment primes 20 14 9701711 524288=62316 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state55 : oddCount 10225999=1297393 := @advance primes 4600 20 14 9701711 524288 1235077 62316 full sound (by decide) (by decide) (by decide) state54 segment55
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment56 : checkedSegment primes 18 13 10225999 189641=22548 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state56 : oddCount 10415640=1319941 := @advance primes 4600 18 13 10225999 189641 1297393 22548 full sound (by decide) (by decide) (by decide) state55 segment56
private theorem prime1319943 : OMA.S_oeis_a288244.prime 1319943 = 20831281 := rank_of_count (slots:=10415640) rfl (by decide) state56 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment57 : checkedSegment primes 4 0 10415640 9=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state57 : oddCount 10415649=1319942 := @advance primes 4600 4 0 10415640 9 1319941 1 full sound (by decide) (by decide) (by decide) state56 segment57
private theorem prime1319944 : OMA.S_oeis_a288244.prime 1319944 = 20831299 := rank_of_count (slots:=10415649) rfl (by decide) state57 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment58 : checkedSegment primes 4 0 10415649 12=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state58 : oddCount 10415661=1319943 := @advance primes 4600 4 0 10415649 12 1319942 1 full sound (by decide) (by decide) (by decide) state57 segment58
private theorem prime1319945 : OMA.S_oeis_a288244.prime 1319945 = 20831323 := rank_of_count (slots:=10415661) rfl (by decide) state58 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem segment59 : checkedSegment primes 7 2 10415661 105=1 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem state59 : oddCount 10415766=1319944 := @advance primes 4600 7 2 10415661 105 1319943 1 full sound (by decide) (by decide) (by decide) state58 segment59
private theorem prime1319946 : OMA.S_oeis_a288244.prime 1319946 = 20831533 := rank_of_count (slots:=10415766) rfl (by decide) state59 (by decide) (by norm_num1)

end OMA.GapRanks

open OMA.GapRanks in
theorem OMA.solution : OMA.R_oeis_a288244_R1_H1_R1.H1 := by
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (OMA.S_oeis_a288244.prime 331506 - OMA.S_oeis_a288244.prime 331503) * (OMA.S_oeis_a288244.prime 331506 - OMA.S_oeis_a288244.prime 331504) * (OMA.S_oeis_a288244.prime 331506 - OMA.S_oeis_a288244.prime 331505) < OMA.S_oeis_a288244.prime 331506
    rw [prime331503, prime331504, prime331505, prime331506]
    decide
  · change (OMA.S_oeis_a288244.prime 436613 - OMA.S_oeis_a288244.prime 436610) * (OMA.S_oeis_a288244.prime 436613 - OMA.S_oeis_a288244.prime 436611) * (OMA.S_oeis_a288244.prime 436613 - OMA.S_oeis_a288244.prime 436612) < OMA.S_oeis_a288244.prime 436613
    rw [prime436610, prime436611, prime436612, prime436613]
    decide
  · change (OMA.S_oeis_a288244.prime 415070 - OMA.S_oeis_a288244.prime 415067) * (OMA.S_oeis_a288244.prime 415070 - OMA.S_oeis_a288244.prime 415068) * (OMA.S_oeis_a288244.prime 415070 - OMA.S_oeis_a288244.prime 415069) < OMA.S_oeis_a288244.prime 415070
    rw [prime415067, prime415068, prime415069, prime415070]
    decide
  · change (OMA.S_oeis_a288244.prime 597312 - OMA.S_oeis_a288244.prime 597309) * (OMA.S_oeis_a288244.prime 597312 - OMA.S_oeis_a288244.prime 597310) * (OMA.S_oeis_a288244.prime 597312 - OMA.S_oeis_a288244.prime 597311) < OMA.S_oeis_a288244.prime 597312
    rw [prime597309, prime597310, prime597311, prime597312]
    decide
  · change (OMA.S_oeis_a288244.prime 381996 - OMA.S_oeis_a288244.prime 381993) * (OMA.S_oeis_a288244.prime 381996 - OMA.S_oeis_a288244.prime 381994) * (OMA.S_oeis_a288244.prime 381996 - OMA.S_oeis_a288244.prime 381995) < OMA.S_oeis_a288244.prime 381996
    rw [prime381993, prime381994, prime381995, prime381996]
    decide
  · change (OMA.S_oeis_a288244.prime 1319946 - OMA.S_oeis_a288244.prime 1319943) * (OMA.S_oeis_a288244.prime 1319946 - OMA.S_oeis_a288244.prime 1319944) * (OMA.S_oeis_a288244.prime 1319946 - OMA.S_oeis_a288244.prime 1319945) < OMA.S_oeis_a288244.prime 1319946
    rw [prime1319943, prime1319944, prime1319945, prime1319946]
    decide
  · change (OMA.S_oeis_a288244.prime 474030 - OMA.S_oeis_a288244.prime 474027) * (OMA.S_oeis_a288244.prime 474030 - OMA.S_oeis_a288244.prime 474028) * (OMA.S_oeis_a288244.prime 474030 - OMA.S_oeis_a288244.prime 474029) < OMA.S_oeis_a288244.prime 474030
    rw [prime474027, prime474028, prime474029, prime474030]
    decide
  · change (OMA.S_oeis_a288244.prime 491238 - OMA.S_oeis_a288244.prime 491235) * (OMA.S_oeis_a288244.prime 491238 - OMA.S_oeis_a288244.prime 491236) * (OMA.S_oeis_a288244.prime 491238 - OMA.S_oeis_a288244.prime 491237) < OMA.S_oeis_a288244.prime 491238
    rw [prime491235, prime491236, prime491237, prime491238]
    decide
  · change (OMA.S_oeis_a288244.prime 566215 - OMA.S_oeis_a288244.prime 566212) * (OMA.S_oeis_a288244.prime 566215 - OMA.S_oeis_a288244.prime 566213) * (OMA.S_oeis_a288244.prime 566215 - OMA.S_oeis_a288244.prime 566214) < OMA.S_oeis_a288244.prime 566215
    rw [prime566212, prime566213, prime566214, prime566215]
    decide
  · change (OMA.S_oeis_a288244.prime 536654 - OMA.S_oeis_a288244.prime 536651) * (OMA.S_oeis_a288244.prime 536654 - OMA.S_oeis_a288244.prime 536652) * (OMA.S_oeis_a288244.prime 536654 - OMA.S_oeis_a288244.prime 536653) < OMA.S_oeis_a288244.prime 536654
    rw [prime536651, prime536652, prime536653, prime536654]
    decide
  · change (OMA.S_oeis_a288244.prime 515911 - OMA.S_oeis_a288244.prime 515908) * (OMA.S_oeis_a288244.prime 515911 - OMA.S_oeis_a288244.prime 515909) * (OMA.S_oeis_a288244.prime 515911 - OMA.S_oeis_a288244.prime 515910) < OMA.S_oeis_a288244.prime 515911
    rw [prime515908, prime515909, prime515910, prime515911]
    decide
