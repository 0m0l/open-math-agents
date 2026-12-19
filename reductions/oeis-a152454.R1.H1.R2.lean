import OMAReductions.R_oeis_a152454_R1

/-!
# Goldbach pairs on odd prime-power aliquot rows

Credit: @Wineondili. Based on the OEIS A152454 statement and @kelanok's merged R1.
Related work: the pending reduction in PR #160640 also proves that a
summand at least r suffices and handles bases 3 and 5.
For exponent t+1, the even integer to partition is r times the geometric sum of
length t. A smaller prime dividing this integer cannot occur in a distinct pair.
The exact sieve at a prime a uses the period a when r = 1 modulo a and the
multiplicative order of r otherwise. A maximal smaller summand therefore only
needs a single strict improvement in one of two explicit residue cases.
-/

namespace OMA.R_oeis_a152454_R1_H1_R2

open Finset OMA.S_oeis_a152454

/-- The even integer to be partitioned, plus one, is the aliquot sum. -/
theorem aliquot_succ (r t : ℕ) (hr : r.Prime) :
    s (r ^ (t + 1)) = r * (∑ i ∈ range t, r ^ i) + 1 := by
  simpa [s, Nat.properDivisors_prime_pow hr] using (geom_sum_succ (x := r) (n := t))

/-- A local period test on the entire target integer. -/
theorem prime_dvd_row_iff {r t a : ℕ} (ha : a.Prime) (har : ¬ a ∣ r) :
    a ∣ r * (∑ i ∈ range t, r ^ i) ↔
      (if (r : ZMod a) = 1 then a else orderOf (r : ZMod a)) ∣ t := by
  let _ : Fact a.Prime := ⟨ha⟩
  have hne : (r : ZMod a) ≠ 0 := fun h => har ((ZMod.natCast_eq_zero_iff r a).mp h)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sum]
  simp only [Nat.cast_pow, mul_eq_zero, hne, false_or]
  by_cases h : (r : ZMod a) = 1
  · simp [h, ZMod.natCast_eq_zero_iff]
  · rw [if_neg h, orderOf_dvd_iff_pow_eq_one]
    have hmul := geom_sum_mul (r : ZMod a) t
    constructor
    · intro hs
      rw [hs, zero_mul] at hmul
      exact sub_eq_zero.mp hmul.symm
    · intro hp
      rw [hp, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h)

/-- The lcm gives the exact common period for divisibility by every smaller prime. -/
theorem common_period_iff {r t : ℕ} (hr : r.Prime) :
    ((range r).filter Nat.Prime).lcm
        (fun a => if (r : ZMod a) = 1 then a else orderOf (r : ZMod a)) ∣ t ↔
      ∀ a : ℕ, a.Prime → a < r → a ∣ r * (∑ i ∈ range t, r ^ i) := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h a ha hlt
    have har : ¬ a ∣ r := fun hd => ((Nat.dvd_prime hr).mp hd).elim ha.ne_one hlt.ne
    exact (prime_dvd_row_iff ha har).2 (h a (mem_filter.mpr ⟨mem_range.mpr hlt,ha⟩))
  · intro h a hmem
    obtain ⟨hbound,ha⟩ := mem_filter.mp hmem
    have hlt := mem_range.mp hbound
    have har : ¬ a ∣ r := fun hd => ((Nat.dvd_prime hr).mp hd).elim ha.ne_one hlt.ne
    exact (prime_dvd_row_iff ha har).1 (h a ha hlt)

/-- Every prime below the base divides the row target on this exponent progression. -/
theorem factorial_sieve {r a t : ℕ} (hr : r.Prime) (ha : a.Prime) (hlt : a < r)
    (ht : (r - 1).factorial ∣ t) : a ∣ r * (∑ i ∈ range t, r ^ i) := by
  have har : ¬ a ∣ r := fun h => ((Nat.dvd_prime hr).mp h).elim ha.ne_one hlt.ne
  apply (prime_dvd_row_iff ha har).2
  split_ifs
  · exact (Nat.dvd_factorial ha.pos (by omega)).trans ht
  · let _ : Fact a.Prime := ⟨ha⟩
    have hne : (r : ZMod a) ≠ 0 := fun h => har ((ZMod.natCast_eq_zero_iff r a).mp h)
    exact (ZMod.orderOf_dvd_card_sub_one hne).trans
      ((Nat.dvd_factorial (by have := ha.two_le; omega) (by omega)).trans ht)

/-- A distinct prime in a Goldbach pair never divides the sum. -/
theorem first_not_dvd {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    ¬ a ∣ a + b := by
  intro h
  have hd : a ∣ b := (Nat.dvd_add_iff_right (dvd_refl a)).mpr h
  exact ((Nat.dvd_prime hb).mp hd).elim ha.ne_one hab.ne

/-- The product dominates the prime power exactly when the smaller summand reaches its base. -/
theorem product_iff {r t a b : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hab : a ≤ b) (hs : a + b = r * (∑ i ∈ range t, r ^ i)) :
    r ^ (t + 1) ≤ a * b ↔ r ≤ a := by
  let N := a + b + 1
  have hrow : (∑ i ∈ range (t + 1), r ^ i) = N := by rw [geom_sum_succ, ← hs]
  have hr1 := hr.one_lt
  have hsub : r - 1 + 1 = r := by omega
  have hid : N * (r - 1) + 1 = r ^ (t + 1) := by
    have h := geom_sum_mul_add (r - 1) (t + 1)
    simpa only [hsub, hrow] using h
  have hlow : r * r + r + 1 ≤ N := by
    have hbase : (∑ i ∈ range 2, r ^ i) ≤ ∑ i ∈ range t, r ^ i :=
      sum_le_sum_of_subset_of_nonneg (range_mono ht) (by intros; positivity)
    rw [geom_sum_two] at hbase
    have hm := Nat.mul_le_mul_left r hbase
    dsimp [N]
    nlinarith
  constructor
  · intro h
    by_contra! hlt
    have he := Nat.mul_le_mul (show a ≤ r - 1 by omega) (show b ≤ N by dsimp [N]; omega)
    rw [Nat.mul_comm (r - 1) N] at he
    omega
  · intro hra
    have hrb := hra.trans hab
    have hprod := Nat.zero_le ((a - r) * (b - r))
    dsimp [N] at hid hlow
    zify at hid hlow hprod ⊢
    push_cast [Int.ofNat_sub hra, Int.ofNat_sub hrb, Int.ofNat_sub (by omega : 1 ≤ r)] at *
    nlinarith

/-- Under the factorial congruence every distinct Goldbach pair on the row works. -/
theorem factorial_pairs_dominate {r t a b : ℕ} (hr : r.Prime) (ht : 2 ≤ t)
    (hperiod : (r - 1).factorial ∣ t) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hs : a + b = r * (∑ i ∈ range t, r ^ i)) : r ^ (t + 1) ≤ a * b := by
  apply (product_iff hr ht hab.le hs).2
  by_contra! hlt
  exact first_not_dvd ha hb hab (hs ▸ factorial_sieve hr ha hlt hperiod)

/-- For a summand dividing r - 1, improve the pair when the exponent length
escapes its additive period. -/
def H1 : Prop := StrongGoldbach → ∀ r t a b : ℕ, r.Prime → Odd r → 2 ≤ t → Even t →
  100 ≤ a + b → a.Prime → b.Prime → a < b → a < r → a + b = r * (∑ i ∈ range t, r ^ i) →
  (r : ZMod a) = 1 → ¬ a ∣ t →
  ∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ c + d = a + b ∧ a < c

/-- For any other smaller summand, improve the pair when the multiplicative
order fails to divide the exponent length. -/
def H2 : Prop := StrongGoldbach → ∀ r t a b : ℕ, r.Prime → Odd r → 2 ≤ t → Even t →
  100 ≤ a + b → a.Prime → b.Prime → a < b → a < r → a + b = r * (∑ i ∈ range t, r ^ i) →
  (r : ZMod a) ≠ 1 → ¬ orderOf (r : ZMod a) ∣ t →
  ∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ c + d = a + b ∧ a < c

theorem main : H1 → H2 → OMA.R_oeis_a152454_R1.H1 := by
  classical
  intro improveOne improveOther gold n k hn hbig hk hkOdd hpow _
  obtain ⟨r,e,hr,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpow
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have hro : Odd r := by
    by_contra hnodd
    have hEven := Nat.even_pow.mpr ⟨Nat.not_odd_iff_even.mp hnodd, Nat.succ_ne_zero t⟩
    exact (Nat.not_even_iff_odd.mpr hkOdd) hEven
  have hrow := (aliquot_succ r t hr).symm.trans hk
  have hte : Even t := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    have hcast := congrArg (fun x : ℕ => (x : ZMod 2)) hrow
    push_cast at hcast
    simpa [hro.natCast_zmod_two, hn.natCast_zmod_two] using hcast
  have ht : 2 ≤ t := by
    by_contra! small
    have hzero : t = 0 := by have := Nat.even_iff.mp hte; omega
    simp [hzero] at hrow
    omega
  obtain ⟨x,y,hx,hy,hxy,hsum⟩ := gold (n - 1)
    (by obtain ⟨m,hm⟩ := hn; exact ⟨m,by omega⟩) (by omega)
  let P := fun a : ℕ => ∃ b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = n - 1
  let a := Nat.findGreatest P n
  obtain ⟨b,ha,hb,hab,hs⟩ : P a := Nat.findGreatest_spec (show x ≤ n by omega) ⟨y,hx,hy,hxy,hsum⟩
  have hsum' : a + b = r * (∑ i ∈ range t, r ^ i) := by omega
  refine ⟨a,b,⟨ha,hb,hab,hs⟩,(product_iff hr ht hab.le hsum').2 ?_⟩
  by_contra! hlt
  have hnd : ¬ a ∣ r * (∑ i ∈ range t, r ^ i) := hsum' ▸ first_not_dvd ha hb hab
  have har : ¬ a ∣ r := fun h => ((Nat.dvd_prime hr).mp h).elim ha.ne_one hlt.ne
  have hperiod := mt (prime_dvd_row_iff ha har).2 hnd
  have hlarge : 100 ≤ a + b := by omega
  have advance : ∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ c + d = a + b ∧ a < c := by
    by_cases hz : (r : ZMod a) = 1
    · exact improveOne gold r t a b hr hro ht hte hlarge ha hb hab hlt hsum' hz (by simpa [hz] using hperiod)
    · exact improveOther gold r t a b hr hro ht hte hlarge ha hb hab hlt hsum' hz (by simpa [hz] using hperiod)
  obtain ⟨c,d,hc,hd,hcd,hs',hac⟩ := advance
  have hcP : P c := ⟨d,hc,hd,hcd,by omega⟩
  exact hac.not_ge (Nat.le_findGreatest (show c ≤ n by omega) hcP)

/-- On the rows under discussion, the competing prime power is below the
parent reduction's cube bound. -/
theorem power_square_le_cube {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    (r ^ (t + 1)) ^ 2 ≤ (r * (∑ i ∈ range t, r ^ i) + 1 - 4) ^ 3 := by
  have hgeom : ∑ i ∈ range (t + 1), r ^ i = r * (∑ i ∈ range t, r ^ i) + 1 := geom_sum_succ
  rw [sum_range_succ] at hgeom
  have hbase : (∑ i ∈ range 2, r ^ i) ≤ ∑ i ∈ range t, r ^ i :=
    sum_le_sum_of_subset_of_nonneg (range_mono ht) (by intros; positivity)
  rw [geom_sum_two] at hbase
  have htop : r ^ t ≤ r * (∑ i ∈ range t, r ^ i) + 1 - 4 := by omega
  have hsq : r ^ 2 ≤ r ^ t := Nat.pow_le_pow_right (by omega) ht
  calc
    (r ^ (t + 1)) ^ 2 = r ^ 2 * (r ^ t) ^ 2 := by rw [pow_succ]; ring
    _ ≤ r ^ t * (r ^ t) ^ 2 := Nat.mul_le_mul_right _ hsq
    _ = (r ^ t) ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left htop 3

/-- For a cube the first possible odd summand strictly above r already
clears the parent reduction's cubic threshold. -/
theorem cube_threshold_iff {r a b : ℕ} (hr : r.Prime) (hro : Odd r)
    (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hs : a + b = r * (r + 1)) :
    (r * (r + 1) + 1 - 4) ^ 3 ≤ (a * b) ^ 2 ↔ r < a := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
  have hs' : a + b = r * (∑ i ∈ range 2, r ^ i) := by simpa using hs
  have hne : a ≠ r := by
    rintro rfl
    exact first_not_dvd ha hb hab (hs ▸ dvd_mul_right a (a + 1))
  constructor
  · intro hl
    have bound := power_square_le_cube (t := 2) hr3 (by decide)
    rw [geom_sum_two] at bound
    have hp : r ^ (2 + 1) ≤ a * b := le_of_not_gt fun g =>
      (Nat.pow_lt_pow_left g (by decide : 2 ≠ 0)).not_ge (bound.trans hl)
    exact lt_of_le_of_ne ((product_iff hr (by decide : 2 ≤ 2) hab.le hs').1 hp) hne.symm
  · intro hlt
    have hao : Odd a := ha.odd_of_ne_two (by omega)
    have hwa : r + 2 ≤ a := by have := Nat.odd_iff.mp hao; have := Nat.odd_iff.mp hro; omega
    have hwb := hwa.trans hab.le
    have hpoly : (r * (r + 1) + 1 - 4) ^ 3 ≤ ((r + 2) * (r ^ 2 - 2)) ^ 2 := by
      obtain ⟨x, rfl⟩ : ∃ x, r = x + 3 := ⟨r - 3,by omega⟩
      have e₁ : (x + 3) * (x + 3 + 1) + 1 - 4 = x ^ 2 + 7 * x + 9 := by
        apply Nat.sub_eq_of_eq_add
        ring
      have e₂ : (x + 3) ^ 2 - 2 = x ^ 2 + 6 * x + 7 := by
        apply Nat.sub_eq_of_eq_add
        ring
      rw [e₁,e₂]
      ring_nf
      omega
    have rsq : 2 ≤ r ^ 2 := by nlinarith
    have hp : (r + 2) * (r ^ 2 - 2) ≤ a * b := by
      have hpos := Nat.zero_le ((a - (r + 2)) * (b - (r + 2)))
      zify at hs hpos ⊢
      push_cast [Int.ofNat_sub hwa, Int.ofNat_sub hwb, Int.ofNat_sub rsq] at *
      nlinarith
    exact hpoly.trans (Nat.pow_le_pow_left hp 2)

/-- The original step also implies the exchange property on every row,
even when a large product already exists. -/
theorem exchange_of_target (h : OMA.R_oeis_a152454_R1.H1) (gold : StrongGoldbach)
    {r t a b : ℕ} (hr : r.Prime) (hro : Odd r) (ht : 2 ≤ t) (hte : Even t)
    (hbig : 100 ≤ a + b) (hlt : a < r) (hs : a + b = r * (∑ i ∈ range t, r ^ i)) :
    ∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ c + d = a + b ∧ a < c := by
  let n := a + b + 1
  have hn : Odd n := by
    apply Even.add_one
    rw [hs, ← ZMod.natCast_eq_zero_iff_even]
    push_cast
    simp [hro.natCast_zmod_two, hte.natCast_zmod_two]
  have hrow : s (r ^ (t + 1)) = n := by rw [aliquot_succ r t hr, ← hs]
  have hbign : 100 < n := by dsimp [n]; omega
  have heq : n - 1 = a + b := by simp [n]
  have hex : ∃ c d : ℕ, (c.Prime ∧ d.Prime ∧ c < d ∧ c + d = n - 1) ∧ r ^ (t + 1) ≤ c * d := by
    by_cases large : ∃ c d : ℕ, (c.Prime ∧ d.Prime ∧ c < d ∧ c + d = n - 1) ∧ (n - 4) ^ 3 ≤ (c * d) ^ 2
    · obtain ⟨c,d,hpair,hcd⟩ := large
      have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
      have hh := power_square_le_cube hr3 ht
      rw [← hs] at hh
      change (r ^ (t + 1)) ^ 2 ≤ (n - 4) ^ 3 at hh
      refine ⟨c,d,hpair,?_⟩
      exact le_of_not_gt fun gt => (Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)).not_ge (hh.trans hcd)
    · exact h gold n _ hn hbign hrow hro.pow (hr.isPrimePow.pow (Nat.succ_ne_zero t)) large
  obtain ⟨c,d,⟨hc,hd,hcd,hs'⟩,hprod⟩ := hex
  rw [heq] at hs'
  exact ⟨c,d,hc,hd,hcd,hs',hlt.trans_le ((product_iff hr ht hcd.le (hs'.trans hs)).1 hprod)⟩

/-- The conjunction of the two exchange principles is equivalent to the assigned step. -/
theorem target_iff_exchanges : OMA.R_oeis_a152454_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro target
    constructor <;>
      intro gold r t a b hr hro ht hte hlarge _ _ _ hlt hs _ _ <;>
      exact exchange_of_target target gold hr hro ht hte hlarge hlt hs
  · rintro ⟨h1,h2⟩
    exact main h1 h2

end OMA.R_oeis_a152454_R1_H1_R2
