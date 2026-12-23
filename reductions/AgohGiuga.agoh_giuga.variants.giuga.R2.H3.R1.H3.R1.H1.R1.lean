import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H1.R1 of step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H1
-- Credit: @subham-n

/-!
# Reduction of Agoh-Giuga step R2.H3.R1.H3.R1.H1

Splits `AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H1` (all prime factors `≡ 3 (mod 4)`,
`3 ∤ n`, `ω(n) ≡ 1 (mod 8)`, `8 ∣ k`) into 4 strengthened subcases by crossing:
- Case 1 (`∃ p ∈ P, p % 12 = 7`) vs Case 2 (`∀ p ∈ P, p % 12 = 11`), with
- `k = 8` vs `16 ≤ k ∧ k % 8 = 0`.

Unconditional upgrades proved in `main`:
1. Exact 2-adic upgrade globally: `(ω(n) + k) % 16 = 1` (hence `ω(n) % 16 = 9` when `k = 8`).
2. Case 1 (`∃ p ≡ 7 (mod 12)`): `n % 12 = 7`, `c11 % 2 = 0`, `(c7 + 2 * c11) % 3 = (k + 1) % 3`,
   `7 ^ ω(n) ≤ n`, elementary AP lower bounds `10 ^ 20 ≤ ω(n)` (`k = 8`) and `10 ^ 41 ≤ ω(n)` (`k ≥ 16`).
3. Case 2 (`∀ p ≡ 11 (mod 12)`): `n % 12 = 11`, exact 3-adic upgrade `(ω(n) + k) % 9 = 1` giving
   `(ω(n) + k) % 144 = 1`, `11 ^ ω(n) ≤ n` and `10 ^ (ω(n) - 1) < n`, elementary AP lower bounds
   `10 ^ 41 ≤ ω(n)` (`k = 8`) and `10 ^ 82 ≤ ω(n)` (`k ≥ 16`).
4. Borwein two-largest-primes cofactor + LCM divisor-sum package for `q = max P`, `p = max (P.erase q)`,
   `m = n / (p * q)`, `D = ∑ r ∈ m.primeFactors, m / r`, `A = m - D % m`,
   `L = m.primeFactors.lcm (fun r => (r - 1) / 2)`:
   `A * (p * q) + 1 = m * (p + q)`, `D + A = k * m`, `m < A * p < 2 * m`,
   `(A * p - m) * (A * q - m) = m ^ 2 - A`, `16 ∣ m ^ 2 - A` and `A % 8 = 1` globally
   (`144 ∣ m ^ 2 - A` and `A % 24 = 1` in Case 2), `2 * L ∣ n - 1`, `Odd L`,
   `(L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))`,
   and divisor-sum lower bounds `∑ d ∈ L.divisors, 1 / d > 15999 / 1000` (Case 1, `k = 8`),
   `> 31999 / 1000` (Case 1, `k ≥ 16`), and via `¬ (3 ∣ L)` and `sum_div_chi3_pos`,
   `> 31999 / 1000` (Case 2, `k = 8`) and `> 63999 / 1000` (Case 2, `k ≥ 16`).
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H1_R1

open scoped BigOperators
open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1
  (prod_primeFactors_of_sqf sum_div_eq_mul_add_one exp_nat_eq_pow
    sum_inv_ap_le_log sum_inv_finset_ap_le sum_real_gt_k)

/- ## Section 1: Exact 2-adic (mod 16), 3-adic (mod 9 / 144), and mod-12 congruences -/

private lemma prod_one_sub_mul_zmod_sq {d : ℕ} (s : Finset ℕ) (f : ℕ → ZMod (d * d)) :
    ∏ p ∈ s, (1 - (d : ZMod (d * d)) * f p) = 1 - (d : ZMod (d * d)) * ∑ p ∈ s, f p := by
  have hdd : (d : ZMod (d * d)) * (d : ZMod (d * d)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (f a * ∑ p ∈ s, f p) * hdd

private lemma card_add_k_mod_sq {n k d : ℕ} (hd : 0 < d) (hn0 : n ≠ 0) (hsqf : Squarefree n)
    (hodd_card : Odd n.primeFactors.card)
    (hall : ∀ p ∈ n.primeFactors, (p + 1) % d = 0)
    (hint : ∑ p ∈ n.primeFactors, n / p = k * n + 1) :
    (n.primeFactors.card + k) % (d * d) = 1 % (d * d) := by
  have hdd : (d : ZMod (d * d)) * (d : ZMod (d * d)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  let t : ℕ → ZMod (d * d) := fun p => (((p + 1) / d : ℕ) : ZMod (d * d))
  have hp_repr : ∀ p ∈ n.primeFactors, (p : ZMod (d * d)) = -1 + (d : ZMod (d * d)) * t p := by
    intro p hp
    have hmod : (p + 1) % d = 0 := hall p hp
    have hnat : p + 1 = d * ((p + 1) / d) := by
      have := (Nat.div_add_mod (p + 1) d).symm
      rw [hmod, add_zero] at this
      exact this
    have hcast : ((p + 1 : ℕ) : ZMod (d * d)) = ((d * ((p + 1) / d) : ℕ) : ZMod (d * d)) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    dsimp only [t]
    linear_combination hcast
  let T : ZMod (d * d) := ∑ p ∈ n.primeFactors, t p
  have hn_cast : (n : ZMod (d * d)) = -1 + (d : ZMod (d * d)) * T := by
    have hprod : (n : ZMod (d * d)) = ∏ p ∈ n.primeFactors, (p : ZMod (d * d)) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_sqf hsqf hn0]
    have hfact : ∏ p ∈ n.primeFactors, (p : ZMod (d * d)) =
        ∏ p ∈ n.primeFactors, ((-1 : ZMod (d * d)) * (1 - (d : ZMod (d * d)) * t p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hp_repr p hp]
      ring
    rw [hprod, hfact, Finset.prod_mul_distrib, Finset.prod_const, hodd_card.neg_one_pow,
      prod_one_sub_mul_zmod_sq]
    dsimp only [T]
    ring
  have hnp_cast : ∀ p ∈ n.primeFactors,
      ((n / p : ℕ) : ZMod (d * d)) = (n : ZMod (d * d)) * (-1 - (d : ZMod (d * d)) * t p) := by
    intro p hp
    have hmul : ((n / p : ℕ) : ZMod (d * d)) * (p : ZMod (d * d)) = (n : ZMod (d * d)) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)]
    have hpr := hp_repr p hp
    linear_combination (-1 - (d : ZMod (d * d)) * t p) * hmul +
      ((n / p : ℕ) : ZMod (d * d)) * (1 + (d : ZMod (d * d)) * t p) * hpr +
      ((n / p : ℕ) : ZMod (d * d)) * (t p) ^ 2 * hdd
  have hsum_cast : ((∑ p ∈ n.primeFactors, n / p : ℕ) : ZMod (d * d)) =
      ((k * n + 1 : ℕ) : ZMod (d * d)) := by
    rw [hint]
  rw [Nat.cast_sum, Finset.sum_congr rfl hnp_cast, ← Finset.mul_sum] at hsum_cast
  have hsum_rhs : ∑ p ∈ n.primeFactors, (-1 - (d : ZMod (d * d)) * t p) =
      -(n.primeFactors.card : ZMod (d * d)) - (d : ZMod (d * d)) * T := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [T]
    ring
  rw [hsum_rhs, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hn_cast] at hsum_cast
  have hlin : (n.primeFactors.card : ZMod (d * d)) + (k : ZMod (d * d)) - 1 =
      (d : ZMod (d * d)) * T * ((n.primeFactors.card : ZMod (d * d)) + (k : ZMod (d * d)) - 1) := by
    linear_combination hsum_cast + T ^ 2 * hdd
  have hzero : (n.primeFactors.card : ZMod (d * d)) + (k : ZMod (d * d)) - 1 = 0 := by
    linear_combination (1 + (d : ZMod (d * d)) * T) * hlin +
      T ^ 2 * ((n.primeFactors.card : ZMod (d * d)) + (k : ZMod (d * d)) - 1) * hdd
  have hcast_eq : ((n.primeFactors.card + k : ℕ) : ZMod (d * d)) = ((1 : ℕ) : ZMod (d * d)) := by
    push_cast
    linear_combination hzero
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast_eq

private lemma prod_mod3_of_coprime3 (s : Finset ℕ) (hs : ∀ p ∈ s, p % 3 = 1 ∨ p % 3 = 2) :
    (∏ p ∈ s, p) % 3 = if (s.filter (fun p => p % 3 = 2)).card % 2 = 0 then 1 else 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha3 := hs a (Finset.mem_cons_self a s)
    have hih := ih fun p hp => hs p (Finset.mem_cons_of_mem hp)
    rw [Finset.prod_cons, Nat.mul_mod, hih, Finset.filter_cons]
    rcases ha3 with h1 | h2
    · have hne : ¬ (a % 3 = 2) := by omega
      rw [if_neg hne, h1]
      split_ifs <;> omega
    · rw [if_pos h2, Finset.card_cons, h2]
      split_ifs <;> omega

private lemma sum_mod3_of_const (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (hf : ∀ p ∈ s, f p % 3 = c % 3) :
    (∑ p ∈ s, f p) % 3 = (c * s.card) % 3 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    have ha' := hf a (Finset.mem_cons_self a s)
    have ih' := ih fun p hp => hf p (Finset.mem_cons_of_mem hp)
    rw [Nat.add_mod, ha', ih', mul_add, mul_one, Nat.add_mod (c * s.card) c 3,
      Nat.add_comm ((c * s.card) % 3) (c % 3)]

private lemma case1_mod12_and_counts {n k : ℕ} (hn0 : n ≠ 0) (hsqf : Squarefree n)
    (hn4 : n % 4 = 3) (hprimes12 : ∀ p ∈ n.primeFactors, p % 12 = 7 ∨ p % 12 = 11)
    (hdvd : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1))
    (hint : ∑ p ∈ n.primeFactors, n / p = k * n + 1)
    (hex7 : ∃ p ∈ n.primeFactors, p % 12 = 7) :
    n % 12 = 7 ∧
    (n.primeFactors.filter (fun p => p % 12 = 11)).card % 2 = 0 ∧
    ((n.primeFactors.filter (fun p => p % 12 = 7)).card +
      2 * (n.primeFactors.filter (fun p => p % 12 = 11)).card) % 3 = (k + 1) % 3 := by
  obtain ⟨p0, hp0, hp0_12⟩ := hex7
  have hp0_dvd : p0 ∣ n := Nat.dvd_of_mem_primeFactors hp0
  have h3_p0 : 3 ∣ p0 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3_np0 : 3 ∣ n / p0 - 1 := h3_p0.trans ((dvd_mul_left (p0 - 1) p0).trans (hdvd p0 hp0))
  have hnp0_pos : 1 ≤ n / p0 :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hp0_dvd)
      (Nat.prime_of_mem_primeFactors hp0).pos
  have hnp0_3 : (n / p0) % 3 = 1 := by
    obtain ⟨c, hc⟩ := h3_np0
    omega
  have hn3 : n % 3 = 1 := by
    rw [← Nat.div_mul_cancel hp0_dvd, Nat.mul_mod, hnp0_3, show p0 % 3 = 1 by omega]
  have hn12 : n % 12 = 7 := by omega
  have hprod_mod3 : n % 3 =
      if (n.primeFactors.filter (fun p => p % 3 = 2)).card % 2 = 0 then 1 else 2 := by
    conv_lhs => rw [← prod_primeFactors_of_sqf hsqf hn0]
    exact prod_mod3_of_coprime3 n.primeFactors fun p hp => by
      rcases hprimes12 p hp with h7 | h11 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hfilt_eq : n.primeFactors.filter (fun p => p % 3 = 2) =
      n.primeFactors.filter (fun p => p % 12 = 11) := by
    refine Finset.filter_congr fun p hp => ?_
    rcases hprimes12 p hp with h7 | h11 <;> omega
  rw [hfilt_eq, hn3] at hprod_mod3
  have hc11_even : (n.primeFactors.filter (fun p => p % 12 = 11)).card % 2 = 0 := by
    by_contra hne
    rw [if_neg hne] at hprod_mod3
    omega
  let S7 := n.primeFactors.filter (fun p => p % 12 = 7)
  let S11 := n.primeFactors.filter (fun p => p % 12 = 11)
  have hpart : n.primeFactors = S7 ∪ S11 := by
    ext p
    simp only [S7, S11, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases hprimes12 p hp with h7 | h11
      · exact Or.inl ⟨hp, h7⟩
      · exact Or.inr ⟨hp, h11⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint S7 S11 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hs7 : (∑ p ∈ S7, n / p) % 3 = (1 * S7.card) % 3 := by
    refine sum_mod3_of_const S7 (fun p => n / p) 1 fun p hp => ?_
    have hpm : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hp12 : p % 12 = 7 := (Finset.mem_filter.mp hp).2
    have hmul : (n / p * p) % 3 = 1 := by
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hpm), hn3]
    rw [Nat.mul_mod, show p % 3 = 1 by omega] at hmul
    omega
  have hs11 : (∑ p ∈ S11, n / p) % 3 = (2 * S11.card) % 3 := by
    refine sum_mod3_of_const S11 (fun p => n / p) 2 fun p hp => ?_
    have hpm : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hp12 : p % 12 = 11 := (Finset.mem_filter.mp hp).2
    have hmul : (n / p * p) % 3 = 1 := by
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hpm), hn3]
    rw [Nat.mul_mod, show p % 3 = 2 by omega] at hmul
    omega
  have hsum_mod3 : (∑ p ∈ n.primeFactors, n / p) % 3 = (k * n + 1) % 3 := congrArg (· % 3) hint
  rw [hpart, Finset.sum_union hdisj, Nat.add_mod, hs7, hs11, one_mul] at hsum_mod3
  have hrhs3 : (k * n + 1) % 3 = (k + 1) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hn3, mul_one]; simp
  rw [hrhs3] at hsum_mod3
  have hcount3 : (S7.card + 2 * S11.card) % 3 = (k + 1) % 3 := by omega
  exact ⟨hn12, hc11_even, hcount3⟩

private lemma case2_mod12 {n : ℕ} (hn0 : n ≠ 0) (hsqf : Squarefree n)
    (hn4 : n % 4 = 3) (hodd_card : Odd n.primeFactors.card)
    (hall11 : ∀ p ∈ n.primeFactors, p % 12 = 11) :
    n % 12 = 11 := by
  have hprod_mod3 : n % 3 =
      if (n.primeFactors.filter (fun p => p % 3 = 2)).card % 2 = 0 then 1 else 2 := by
    conv_lhs => rw [← prod_primeFactors_of_sqf hsqf hn0]
    exact prod_mod3_of_coprime3 n.primeFactors fun p hp =>
      Or.inr (by have := hall11 p hp; omega)
  have hfilt : n.primeFactors.filter (fun p => p % 3 = 2) = n.primeFactors :=
    Finset.filter_true_of_mem fun p hp => by have := hall11 p hp; omega
  rw [hfilt] at hprod_mod3
  have hne : ¬ (n.primeFactors.card % 2 = 0) := by
    have := Nat.odd_iff.mp hodd_card
    omega
  rw [if_neg hne] at hprod_mod3
  omega

private lemma pow_card_le_of_min {n b : ℕ} (hn0 : n ≠ 0) (hsqf : Squarefree n)
    (hmin : ∀ p ∈ n.primeFactors, b ≤ p) :
    b ^ n.primeFactors.card ≤ n := by
  conv_rhs => rw [← prod_primeFactors_of_sqf hsqf hn0]
  calc b ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, b := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' hmin

private lemma ten_pow_sub_one_lt_of_eleven_pow {n : ℕ} (hcard : 1 ≤ n.primeFactors.card)
    (h11 : 11 ^ n.primeFactors.card ≤ n) :
    10 ^ (n.primeFactors.card - 1) < n := by
  have h1 : 10 ^ (n.primeFactors.card - 1) < 10 ^ n.primeFactors.card :=
    Nat.pow_lt_pow_right (by decide : 1 < 10) (by omega)
  have h2 : 10 ^ n.primeFactors.card ≤ 11 ^ n.primeFactors.card :=
    Nat.pow_le_pow_left (by decide) n.primeFactors.card
  omega

/- ## Section 2: Elementary arithmetic-progression lower bounds on omega(n) -/

private lemma exp_lower_bounds :
    (22020 : ℝ) < Real.exp (10 : ℝ) ∧
    (1096 : ℝ) < Real.exp (7 : ℝ) ∧
    (148 : ℝ) < Real.exp (5 : ℝ) ∧
    (54 : ℝ) < Real.exp (4 : ℝ) := by
  have hbase : (271828 / 100000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpow : (271828 / 100000 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := by gcongr
    have hnum : (22020 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 10 := by norm_num
    rw [← exp_nat_eq_pow 10] at hpow
    norm_num at hpow
    linarith
  · have hpow : (271828 / 100000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := by gcongr
    have hnum : (1096 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 7 := by norm_num
    rw [← exp_nat_eq_pow 7] at hpow
    norm_num at hpow
    linarith
  · have hpow : (271828 / 100000 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
    have hnum : (148 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 5 := by norm_num
    rw [← exp_nat_eq_pow 5] at hpow
    norm_num at hpow
    linarith
  · have hpow : (271828 / 100000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    have hnum : (54 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 4 := by norm_num
    rw [← exp_nat_eq_pow 4] at hpow
    norm_num at hpow
    linarith

private lemma sum_inv_finset_mod12_le (s : Finset ℕ) (hne : 0 < s.card)
    (hs : ∀ x ∈ s, 7 ≤ x ∧ (x % 12 = 7 ∨ x % 12 = 11)) :
    ∑ x ∈ s, (1 / (x : ℝ)) ≤
      1 / (7 : ℝ) + (1 / (6 : ℝ)) *
        (Real.log ((5 + 6 * (s.card - 1) : ℕ) : ℝ) - Real.log (5 : ℝ)) := by
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have himg : Finset.univ.image e = s := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem s rfl i
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hsum_e : ∑ x ∈ s, (1 / (x : ℝ)) = ∑ i : Fin s.card, (1 / (e i : ℝ)) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun i _ j _ h => e.injective h)]
  have hg_mono : ∀ x y : ℕ, (x % 12 = 7 ∨ x % 12 = 11) → (y % 12 = 7 ∨ y % 12 = 11) →
      x < y → (x - 5) / 6 < (y - 5) / 6 := by
    intro x y hx hy hlt
    omega
  have hg_bound : ∀ i : ℕ, (hi : i < s.card) → i ≤ (e ⟨i, hi⟩ - 5) / 6 := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hi' : i < s.card := by omega
      have hprev := ih hi'
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Nat.lt_succ_self i)
      have h1 := (hs (e ⟨i, hi'⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i, hi'⟩)).2
      have h2 := (hs (e ⟨i + 1, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i + 1, hi⟩)).2
      have hstep := hg_mono _ _ h1 h2 hlt
      omega
  have hbound : ∀ i : ℕ, (hi : i < s.card) → 5 + 6 * i ≤ e ⟨i, hi⟩ := by
    intro i hi
    have hge7 := (hs (e ⟨i, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i, hi⟩)).1
    have hgi := hg_bound i hi
    omega
  have hterm_le : ∀ i : Fin s.card,
      (1 / (e i : ℝ)) ≤ (if i.val = 0 then (1 / (7 : ℝ)) else (1 / ((5 + 6 * i.val : ℕ) : ℝ))) := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0]
      have h7 : 7 ≤ e i := (hs (e i) (Finset.orderEmbOfFin_mem s rfl i)).1
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
    · rw [if_neg hi0]
      have hpos : (0 : ℝ) < ((5 + 6 * i.val : ℕ) : ℝ) := by positivity
      have hleR : ((5 + 6 * i.val : ℕ) : ℝ) ≤ (e i : ℝ) := by
        exact_mod_cast hbound i.val i.isLt
      exact one_div_le_one_div_of_le hpos hleR
  have hsum_le1 : ∑ i : Fin s.card, (1 / (e i : ℝ)) ≤
      ∑ i ∈ Finset.range s.card,
        (if i = 0 then (1 / (7 : ℝ)) else (1 / ((5 + 6 * i : ℕ) : ℝ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => hterm_le i
  have hcard : s.card = (s.card - 1) + 1 := by omega
  have hshift :
      ∑ i ∈ Finset.range ((s.card - 1) + 1),
        (if i = 0 then (1 / (7 : ℝ)) else (1 / ((5 + 6 * i : ℕ) : ℝ))) =
      (1 / (7 : ℝ) - 1 / (5 : ℝ)) +
        ∑ i ∈ Finset.range ((s.card - 1) + 1), (1 / ((5 + 6 * i : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
    ring
  have hap := sum_inv_ap_le_log 5 6 (s.card - 1) (by omega) (by omega)
  calc ∑ x ∈ s, (1 / (x : ℝ))
      = ∑ i : Fin s.card, (1 / (e i : ℝ)) := hsum_e
    _ ≤ ∑ i ∈ Finset.range s.card,
          (if i = 0 then (1 / (7 : ℝ)) else (1 / ((5 + 6 * i : ℕ) : ℝ))) := hsum_le1
    _ = ∑ i ∈ Finset.range ((s.card - 1) + 1),
          (if i = 0 then (1 / (7 : ℝ)) else (1 / ((5 + 6 * i : ℕ) : ℝ))) := by rw [← hcard]
    _ = (1 / (7 : ℝ) - 1 / (5 : ℝ)) +
          ∑ i ∈ Finset.range ((s.card - 1) + 1), (1 / ((5 + 6 * i : ℕ) : ℝ)) := hshift
    _ ≤ 1 / (7 : ℝ) + (1 / (6 : ℝ)) *
          (Real.log ((5 + 6 * (s.card - 1) : ℕ) : ℝ) - Real.log (5 : ℝ)) := by linarith [hap]

private lemma sum_inv_finset_ap11_two_step_le (s : Finset ℕ) (h2 : 2 ≤ s.card)
    (hs : ∀ x ∈ s, 11 ≤ x ∧ x % 12 = 11) :
    ∑ x ∈ s, (1 / (x : ℝ)) ≤
      1 / (11 : ℝ) + 1 / (23 : ℝ) + (1 / (12 : ℝ)) *
        (Real.log ((11 + 12 * (s.card - 1) : ℕ) : ℝ) - Real.log (23 : ℝ)) := by
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have himg : Finset.univ.image e = s := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem s rfl i
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hsum_e : ∑ x ∈ s, (1 / (x : ℝ)) = ∑ i : Fin s.card, (1 / (e i : ℝ)) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun i _ j _ h => e.injective h)]
  have hbound : ∀ i : ℕ, (hi : i < s.card) → 11 + 12 * i ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      simpa using (hs (e ⟨0, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨0, hi⟩)).1
    | succ i ih =>
      intro hi
      have hi' : i < s.card := by omega
      have hprev := ih hi'
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Nat.lt_succ_self i)
      have h1 := (hs (e ⟨i, hi'⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i, hi'⟩)).2
      have h2' := (hs (e ⟨i + 1, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨i + 1, hi⟩)).2
      omega
  have hle_sum : ∑ i : Fin s.card, (1 / (e i : ℝ)) ≤
      ∑ i ∈ Finset.range s.card, (1 / ((11 + 12 * i : ℕ) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (1 / ((11 + 12 * i : ℕ) : ℝ))) s.card]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : (0 : ℝ) < ((11 + 12 * i.val : ℕ) : ℝ) := by positivity
    have hleR : ((11 + 12 * i.val : ℕ) : ℝ) ≤ (e i : ℝ) := by
      exact_mod_cast hbound i.val i.isLt
    exact one_div_le_one_div_of_le hpos hleR
  have hcard : s.card = ((s.card - 2) + 1) + 1 := by omega
  have hsplit : ∑ i ∈ Finset.range (((s.card - 2) + 1) + 1), (1 / ((11 + 12 * i : ℕ) : ℝ)) =
      1 / (11 : ℝ) + ∑ j ∈ Finset.range ((s.card - 2) + 1), (1 / ((23 + 12 * j : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ']
    have hcongr : ∑ j ∈ Finset.range ((s.card - 2) + 1), (1 / ((11 + 12 * (j + 1) : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range ((s.card - 2) + 1), (1 / ((23 + 12 * j : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have : 11 + 12 * (j + 1) = 23 + 12 * j := by ring
      rw [this]
    rw [hcongr]
    simp only [mul_zero, add_zero, Nat.cast_ofNat]
    ring
  have hap := sum_inv_ap_le_log 23 12 (s.card - 2) (by omega) (by omega)
  have harg : 23 + 12 * (s.card - 2) = 11 + 12 * (s.card - 1) := by omega
  rw [harg] at hap
  calc ∑ x ∈ s, (1 / (x : ℝ))
      = ∑ i : Fin s.card, (1 / (e i : ℝ)) := hsum_e
    _ ≤ ∑ i ∈ Finset.range s.card, (1 / ((11 + 12 * i : ℕ) : ℝ)) := hle_sum
    _ = ∑ i ∈ Finset.range (((s.card - 2) + 1) + 1), (1 / ((11 + 12 * i : ℕ) : ℝ)) := by rw [← hcard]
    _ = 1 / (11 : ℝ) + ∑ j ∈ Finset.range ((s.card - 2) + 1), (1 / ((23 + 12 * j : ℕ) : ℝ)) := hsplit
    _ ≤ 1 / (11 : ℝ) + 1 / (23 : ℝ) + (1 / (12 : ℝ)) *
          (Real.log ((11 + 12 * (s.card - 1) : ℕ) : ℝ) - Real.log (23 : ℝ)) := by linarith [hap]

private lemma card_ge_case1_k8 {n k : ℕ} (hn0 : n ≠ 0) (hk8 : 8 ≤ k)
    (hcard_pos : 0 < n.primeFactors.card)
    (hprimes : ∀ p ∈ n.primeFactors, 7 ≤ p ∧ (p % 12 = 7 ∨ p % 12 = 11))
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ 20 ≤ n.primeFactors.card := by
  by_contra hlt
  have hcard_lt : n.primeFactors.card < 10 ^ 20 := Nat.lt_of_not_le hlt
  have hsum_real := sum_real_gt_k hn0 hsum
  have hub := sum_inv_finset_mod12_le n.primeFactors hcard_pos hprimes
  have harg_le : ((5 + 6 * (n.primeFactors.card - 1) : ℕ) : ℝ) ≤ (6 * (10 : ℝ) ^ 20) := by
    have hnat : 5 + 6 * (n.primeFactors.card - 1) ≤ 6 * 10 ^ 20 := by omega
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((5 + 6 * (n.primeFactors.card - 1) : ℕ) : ℝ) := by positivity
  have hlog_mono : Real.log ((5 + 6 * (n.primeFactors.card - 1) : ℕ) : ℝ) - Real.log (5 : ℝ) ≤
      Real.log (6 * (10 : ℝ) ^ 20) - Real.log (5 : ℝ) := by
    linarith [Real.log_le_log hpos1 harg_le]
  have hlog_lt : Real.log (6 * (10 : ℝ) ^ 20) - Real.log (5 : ℝ) < 47 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    obtain ⟨he10, he7, _, _⟩ := exp_lower_bounds
    have hexp47 : (22020 : ℝ) ^ 4 * 1096 < Real.exp (47 : ℝ) := by
      have h40 : (22020 : ℝ) ^ 4 < (Real.exp (10 : ℝ)) ^ 4 := by gcongr
      have hmul : (22020 : ℝ) ^ 4 * 1096 < (Real.exp (10 : ℝ)) ^ 4 * Real.exp (7 : ℝ) :=
        mul_lt_mul'' h40 he7 (by positivity) (by positivity)
      have heq : (Real.exp (10 : ℝ)) ^ 4 * Real.exp (7 : ℝ) = Real.exp (47 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      linarith
    have hnum : (6 * (10 : ℝ) ^ 20) / 5 ≤ (22020 : ℝ) ^ 4 * 1096 := by norm_num
    linarith
  have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
  linarith

private lemma card_ge_case1_k16 {n k : ℕ} (hn0 : n ≠ 0) (hk16 : 16 ≤ k)
    (hcard_pos : 0 < n.primeFactors.card)
    (hprimes : ∀ p ∈ n.primeFactors, 7 ≤ p ∧ (p % 12 = 7 ∨ p % 12 = 11))
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ 41 ≤ n.primeFactors.card := by
  by_contra hlt
  have hcard_lt : n.primeFactors.card < 10 ^ 41 := Nat.lt_of_not_le hlt
  have hsum_real := sum_real_gt_k hn0 hsum
  have hub := sum_inv_finset_mod12_le n.primeFactors hcard_pos hprimes
  have harg_le : ((5 + 6 * (n.primeFactors.card - 1) : ℕ) : ℝ) ≤ (6 * (10 : ℝ) ^ 41) := by
    have hnat : 5 + 6 * (n.primeFactors.card - 1) ≤ 6 * 10 ^ 41 := by omega
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((5 + 6 * (n.primeFactors.card - 1) : ℕ) : ℝ) := by positivity
  have hlog_mono : Real.log ((5 + 6 * (n.primeFactors.card - 1) : ℕ) : ℝ) - Real.log (5 : ℝ) ≤
      Real.log (6 * (10 : ℝ) ^ 41) - Real.log (5 : ℝ) := by
    linarith [Real.log_le_log hpos1 harg_le]
  have hlog_lt : Real.log (6 * (10 : ℝ) ^ 41) - Real.log (5 : ℝ) < 95 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    obtain ⟨he10, _, he5, _⟩ := exp_lower_bounds
    have hexp95 : (22020 : ℝ) ^ 9 * 148 < Real.exp (95 : ℝ) := by
      have h90 : (22020 : ℝ) ^ 9 < (Real.exp (10 : ℝ)) ^ 9 := by gcongr
      have hmul : (22020 : ℝ) ^ 9 * 148 < (Real.exp (10 : ℝ)) ^ 9 * Real.exp (5 : ℝ) :=
        mul_lt_mul'' h90 he5 (by positivity) (by positivity)
      have heq : (Real.exp (10 : ℝ)) ^ 9 * Real.exp (5 : ℝ) = Real.exp (95 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      linarith
    have hnum : (6 * (10 : ℝ) ^ 41) / 5 ≤ (22020 : ℝ) ^ 9 * 148 := by norm_num
    linarith
  have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
  linarith

private lemma card_ge_case2_k8 {n k : ℕ} (hn0 : n ≠ 0) (hk8 : 8 ≤ k)
    (hcard2 : 2 ≤ n.primeFactors.card)
    (hall11 : ∀ p ∈ n.primeFactors, 11 ≤ p ∧ p % 12 = 11)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ 41 ≤ n.primeFactors.card := by
  by_contra hlt
  have hcard_lt : n.primeFactors.card < 10 ^ 41 := Nat.lt_of_not_le hlt
  have hsum_real := sum_real_gt_k hn0 hsum
  have hub := sum_inv_finset_ap11_two_step_le n.primeFactors hcard2 hall11
  have harg_le : ((11 + 12 * (n.primeFactors.card - 1) : ℕ) : ℝ) ≤ (12 * (10 : ℝ) ^ 41) := by
    have hnat : 11 + 12 * (n.primeFactors.card - 1) ≤ 12 * 10 ^ 41 := by omega
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((11 + 12 * (n.primeFactors.card - 1) : ℕ) : ℝ) := by positivity
  have hlog_mono : Real.log ((11 + 12 * (n.primeFactors.card - 1) : ℕ) : ℝ) - Real.log (23 : ℝ) ≤
      Real.log (12 * (10 : ℝ) ^ 41) - Real.log (23 : ℝ) := by
    linarith [Real.log_le_log hpos1 harg_le]
  have hlog_lt : Real.log (12 * (10 : ℝ) ^ 41) - Real.log (23 : ℝ) < 94 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    obtain ⟨he10, _, _, he4⟩ := exp_lower_bounds
    have hexp94 : (22020 : ℝ) ^ 9 * 54 < Real.exp (94 : ℝ) := by
      have h90 : (22020 : ℝ) ^ 9 < (Real.exp (10 : ℝ)) ^ 9 := by gcongr
      have hmul : (22020 : ℝ) ^ 9 * 54 < (Real.exp (10 : ℝ)) ^ 9 * Real.exp (4 : ℝ) :=
        mul_lt_mul'' h90 he4 (by positivity) (by positivity)
      have heq : (Real.exp (10 : ℝ)) ^ 9 * Real.exp (4 : ℝ) = Real.exp (94 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      linarith
    have hnum : (12 * (10 : ℝ) ^ 41) / 23 ≤ (22020 : ℝ) ^ 9 * 54 := by norm_num
    linarith
  have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
  linarith

private lemma card_ge_case2_k16 {n k : ℕ} (hn0 : n ≠ 0) (hk16 : 16 ≤ k)
    (hcard_pos : 0 < n.primeFactors.card)
    (hall11 : ∀ p ∈ n.primeFactors, 11 ≤ p ∧ p % 12 = 11)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    10 ^ 82 ≤ n.primeFactors.card := by
  by_contra hlt
  have hcard_lt : n.primeFactors.card < 10 ^ 82 := Nat.lt_of_not_le hlt
  have hsum_real := sum_real_gt_k hn0 hsum
  have hub := sum_inv_finset_ap_le n.primeFactors 11 12 (by omega) (by omega)
    (fun p hp => ⟨(hall11 p hp).1, by have := (hall11 p hp).2; omega⟩) hcard_pos
  have harg_le : ((11 + 12 * (n.primeFactors.card - 1) : ℕ) : ℝ) ≤ (12 * (10 : ℝ) ^ 82) := by
    have hnat : 11 + 12 * (n.primeFactors.card - 1) ≤ 12 * 10 ^ 82 := by omega
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((11 + 12 * (n.primeFactors.card - 1) : ℕ) : ℝ) := by positivity
  have hlog_mono : Real.log ((11 + 12 * (n.primeFactors.card - 1) : ℕ) : ℝ) - Real.log (11 : ℝ) ≤
      Real.log (12 * (10 : ℝ) ^ 82) - Real.log (11 : ℝ) := by
    linarith [Real.log_le_log hpos1 harg_le]
  have hlog_lt : Real.log (12 * (10 : ℝ) ^ 82) - Real.log (11 : ℝ) < 190 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    obtain ⟨he10, _, _, _⟩ := exp_lower_bounds
    have hexp190 : (22020 : ℝ) ^ 19 < Real.exp (190 : ℝ) := by
      have h190 : (22020 : ℝ) ^ 19 < (Real.exp (10 : ℝ)) ^ 19 := by gcongr
      have heq : (Real.exp (10 : ℝ)) ^ 19 = Real.exp (190 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hnum : (12 * (10 : ℝ) ^ 82) / 11 ≤ (22020 : ℝ) ^ 19 := by norm_num
    linarith
  have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
  linarith

/- ## Section 3: Borwein two-largest-primes cofactor + LCM + chi_3 divisor-sum package -/

private lemma twice_halfKorseltLcm_dvd_odd {s : Finset ℕ} {n : ℕ} (hodd_n : Odd n)
    (hodd : ∀ r ∈ s, Odd r) (hk : ∀ r ∈ s, r - 1 ∣ n - 1) :
    2 * (s.lcm fun r => (r - 1) / 2) ∣ n - 1 := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
  have hw : n - 1 = 2 * ((n - 1) / 2) := by omega
  rw [hw]
  apply Nat.mul_dvd_mul_left
  refine Finset.lcm_dvd ?_
  intro r hr
  obtain ⟨x, hx⟩ := hk r hr
  have hr2 : r % 2 = 1 := Nat.odd_iff.mp (hodd r hr)
  have hh : r - 1 = 2 * ((r - 1) / 2) := by omega
  rw [hh, mul_assoc] at hx
  exact ⟨x, Nat.eq_of_mul_eq_mul_left (by decide) (hw.symm.trans hx)⟩

private lemma cofactor_discriminant_square {m a p q L : ℤ}
    (h : a * (p * q) + 1 = m * (p + q)) (hK : L ∣ m * (p * q) - 1) :
    L ∣ (m ^ 2 * (q - p)) ^ 2 - ((a + m) ^ 2 - 4 * m ^ 3) := by
  obtain ⟨u, hu⟩ := hK
  have hsum : m ^ 2 * (p + q) = a + m + a * (L * u) := by
    linear_combination -m * h + a * hu
  have hv : m ^ 4 * (p * q) = m ^ 3 * (1 + L * u) := by
    linear_combination m ^ 3 * hu
  refine ⟨u * (a ^ 2 * (L * u) + 2 * a * (a + m) - 4 * m ^ 3), ?_⟩
  calc
    _ = (m ^ 2 * (p + q)) ^ 2 - 4 * (m ^ 4 * (p * q)) -
        ((a + m) ^ 2 - 4 * m ^ 3) := by ring
    _ = _ := by rw [hsum, hv]; ring

private lemma not_prime_dvd_finset_lcm {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ r ∈ s, ¬ (q ∣ f r)) : ¬ (q ∣ s.lcm f) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hq.not_dvd_one
  | @insert a s _ ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hmul : q ∣ f a * s.lcm f := hdvd.trans (Nat.lcm_dvd_mul (f a) (s.lcm f))
    rcases hq.dvd_mul.mp hmul with ha | hs
    · exact hf a (Finset.mem_insert_self a s) ha
    · exact ih (fun r hr => hf r (Finset.mem_insert_of_mem hr)) hs

private lemma geom_alt_pos (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (e : ℕ) :
    0 < ∑ i ∈ Finset.range (e + 1), ((-1 : ℚ) ^ i / (ℓ : ℚ) ^ i) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => simp
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hℓR : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
      have hinv : (1 : ℚ) / (ℓ : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓR
      have hterm : (-1 : ℚ) ^ 1 / (ℓ : ℚ) ^ 1 = -(1 / (ℓ : ℚ)) := by ring
      simp only [pow_zero, div_one, hterm]
      linarith
    | e' + 2 =>
      have hsplit : ∑ i ∈ Finset.range (e' + 2 + 1), ((-1 : ℚ) ^ i / (ℓ : ℚ) ^ i) =
          (1 - 1 / (ℓ : ℚ)) + (1 / (ℓ : ℚ) ^ 2) * ∑ j ∈ Finset.range (e' + 1), ((-1 : ℚ) ^ j / (ℓ : ℚ) ^ j) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hstep : ∑ x ∈ Finset.range (e' + 1), ((-1 : ℚ) ^ (x + 1 + 1) / (ℓ : ℚ) ^ (x + 1 + 1)) =
            (1 / (ℓ : ℚ) ^ 2) * ∑ j ∈ Finset.range (e' + 1), ((-1 : ℚ) ^ j / (ℓ : ℚ) ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hℓ0 : (ℓ : ℚ) ≠ 0 := by positivity
          rw [pow_add, pow_add, pow_add, pow_add]
          field_simp [hℓ0]
        rw [hstep]
        simp only [pow_zero, div_one]
        ring
      rw [hsplit]
      have hℓR : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
      have h1 : 0 < 1 - 1 / (ℓ : ℚ) := by
        have hinv : (1 : ℚ) / (ℓ : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓR
        linarith
      have h2 : 0 < (1 / (ℓ : ℚ) ^ 2) := by positivity
      have h3 := ih e' (by omega)
      nlinarith

private lemma sum_div_chi3_pos (x : ℕ) (hx0 : x ≠ 0) (hx3 : ¬ (3 ∣ x)) :
    0 < ∑ d ∈ x.divisors, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) := by
  let chi3 : ℕ → ℚ := fun d => if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  have hchi_mul : ∀ a b : ℕ, chi3 (a * b) = chi3 a * chi3 b := by
    intro a b
    dsimp only [chi3]
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [Nat.mul_mod, ha, hb]
  change 0 < ∑ d ∈ x.divisors, chi3 d / (d : ℚ)
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx1 : x = 1
    · subst hx1; norm_num [chi3]
    · let ℓ := x.minFac
      have hℓ_pr : ℓ.Prime := Nat.minFac_prime hx1
      have hℓ_dvd : ℓ ∣ x := Nat.minFac_dvd x
      have hℓ_ne3 : ℓ ≠ 3 := fun h => hx3 (h ▸ hℓ_dvd)
      let e := x.factorization ℓ
      have he_pos : 1 ≤ e := hℓ_pr.factorization_pos_of_dvd hx0 hℓ_dvd
      have hpow_dvd : ℓ ^ e ∣ x := Nat.ordProj_dvd x ℓ
      let y := x / ℓ ^ e
      have hy0 : y ≠ 0 := by
        have hle : ℓ ^ e ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hpow_dvd
        have hpos : 0 < ℓ ^ e := pow_pos hℓ_pr.pos e
        exact (Nat.div_pos hle hpos).ne'
      have hy3 : ¬ (3 ∣ y) := fun h3y => hx3 (h3y.trans (Nat.div_dvd_of_dvd hpow_dvd))
      have hylt : y < x := by
        have h1lt : 1 < ℓ ^ e := one_lt_pow₀ hℓ_pr.one_lt (by omega)
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hx0) h1lt
      have hy_ndvd : ¬ (ℓ ∣ y) := by
        intro hdiv
        have hpow1 : ℓ ^ (e + 1) ∣ x := by
          have : ℓ ^ (e + 1) = ℓ ^ e * ℓ := pow_succ ℓ e
          rw [this]
          exact Nat.mul_dvd_of_dvd_div hpow_dvd hdiv
        have hle1 : e + 1 ≤ x.factorization ℓ := (hℓ_pr.pow_dvd_iff_le_factorization hx0).mp hpow1
        omega
      have hxy_eq : x = ℓ ^ e * y := (Nat.mul_div_cancel' hpow_dvd).symm
      have hdiv_prod : (∑ i ∈ Finset.range (e + 1), (chi3 ℓ) ^ i / (ℓ : ℚ) ^ i) *
            (∑ v ∈ y.divisors, chi3 v / (v : ℚ)) =
          ∑ d ∈ x.divisors, chi3 d / (d : ℚ) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => ℓ ^ p.1 * p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
          rw [Nat.mem_divisors]
          refine ⟨?_, hx0⟩
          rw [hxy_eq]
          exact mul_dvd_mul (pow_dvd_pow ℓ (by omega)) hp.2.1
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp1 hp2
          have hv1_ndvd : ¬ (ℓ ∣ p1.2) := fun h => hy_ndvd (h.trans hp1.2.1)
          have hv2_ndvd : ¬ (ℓ ∣ p2.2) := fun h => hy_ndvd (h.trans hp2.2.1)
          have hi_eq : p1.1 = p2.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsub : ℓ ^ p1.1 * p1.2 = ℓ ^ p1.1 * (ℓ ^ (p2.1 - p1.1) * p2.2) := by
                rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
              have hcancel : p1.2 = ℓ ^ (p2.1 - p1.1) * p2.2 :=
                mul_left_cancel₀ (pow_pos hℓ_pr.pos p1.1).ne' hsub
              have hℓ_p1 : ℓ ∣ p1.2 := by
                rw [hcancel]
                exact dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) p2.2
              exact hv1_ndvd hℓ_p1
            · have hsub : ℓ ^ p2.1 * p2.2 = ℓ ^ p2.1 * (ℓ ^ (p1.1 - p2.1) * p1.2) := by
                rw [← heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]
              have hcancel : p2.2 = ℓ ^ (p1.1 - p2.1) * p1.2 :=
                mul_left_cancel₀ (pow_pos hℓ_pr.pos p2.1).ne' hsub
              have hℓ_p2 : ℓ ∣ p2.2 := by
                rw [hcancel]
                exact dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) p1.2
              exact hv2_ndvd hℓ_p2
          have hv_eq : p1.2 = p2.2 := mul_left_cancel₀ (pow_pos hℓ_pr.pos p1.1).ne' (hi_eq ▸ heq)
          exact Prod.ext hi_eq hv_eq
        · intro d hd
          rw [Nat.mem_divisors] at hd
          have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hx0 hd.1
          let i := d.factorization ℓ
          let v := d / ℓ ^ i
          have hiv : ℓ ^ i * v = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d ℓ)
          have hi_le : i ≤ e := (hℓ_pr.pow_dvd_iff_le_factorization hx0).mp ((Nat.ordProj_dvd d ℓ).trans hd.1)
          have hv_ndvd : ¬ (ℓ ∣ v) := by
            intro hdiv
            have hpow1 : ℓ ^ (i + 1) ∣ d := by
              rw [pow_succ]; exact Nat.mul_dvd_of_dvd_div (Nat.ordProj_dvd d ℓ) hdiv
            have hle1 : i + 1 ≤ d.factorization ℓ := (hℓ_pr.pow_dvd_iff_le_factorization hd0).mp hpow1
            omega
          have hv_dvd_y : v ∣ y := by
            have hv_dvd_x : v ∣ ℓ ^ e * y := hxy_eq ▸ (Nat.div_dvd_of_dvd (Nat.ordProj_dvd d ℓ)).trans hd.1
            have hcop_v : Nat.Coprime v (ℓ ^ e) := ((hℓ_pr.coprime_iff_not_dvd.mpr hv_ndvd).pow_left e).symm
            exact hcop_v.dvd_of_dvd_mul_left hv_dvd_x
          exact ⟨(i, v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Nat.mem_divisors.mpr ⟨hv_dvd_y, hy0⟩⟩, hiv⟩
        · intro p _
          have hpow_chi : chi3 (ℓ ^ p.1) = (chi3 ℓ) ^ p.1 := by
            induction p.1 with
            | zero => simp [chi3]
            | succ j ih_pow => rw [pow_succ, hchi_mul, ih_pow, pow_succ]
          rw [hchi_mul, hpow_chi, Nat.cast_mul, Nat.cast_pow, mul_div_mul_comm]
      have hfactor1 : 0 < ∑ i ∈ Finset.range (e + 1), (chi3 ℓ) ^ i / (ℓ : ℚ) ^ i := by
        have hℓ3 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by
          have : ¬ (3 ∣ ℓ) := fun h => hℓ_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hℓ_pr).mp h).symm
          omega
        rcases hℓ3 with h1 | h2
        · have hchi1 : chi3 ℓ = 1 := by simp [chi3, h1]
          simp_rw [hchi1, one_pow]
          have hℓpos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓ_pr.pos
          exact Finset.sum_pos (fun i _ => div_pos one_pos (pow_pos hℓpos i))
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        · have hchi2 : chi3 ℓ = -1 := by simp [chi3, h2]
          simp_rw [hchi2]
          exact geom_alt_pos ℓ hℓ_pr.two_le e
      have hfactor2 : 0 < ∑ v ∈ y.divisors, chi3 v / (v : ℚ) := ih y hylt hy0 hy3
      rw [← hdiv_prod]
      exact mul_pos hfactor1 hfactor2

private lemma cofactor_balance_general {k p q m D A : ℕ}
    (hk_pos : 1 ≤ k) (hm_pos : 0 < m) (hpq : p < q) (hp_gt2 : 2 ≤ p)
    (hA_def : A = m - D % m)
    (hsum_rel : k * m * (p * q) + 1 = m * (p + q) + p * q * D) :
    A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧ A * p < 2 * m := by
  have hD_lt_km : D < k * m := by
    have h1 : 1 ≤ m * (p + q) := by nlinarith
    by_contra hle
    have hkml : k * m ≤ D := by omega
    have hmul : k * m * (p * q) ≤ D * (p * q) := Nat.mul_le_mul_right _ hkml
    nlinarith
  let A' := k * m - D
  have hA'_bal : A' * (p * q) + 1 = m * (p + q) := by
    have hkD : A' + D = k * m := Nat.sub_add_cancel hD_lt_km.le
    have hmul : (A' + D) * (p * q) = k * m * (p * q) := congrArg (· * (p * q)) hkD
    have hadd : (A' + D) * (p * q) = A' * (p * q) + p * q * D := by ring
    linarith
  have hA'_p : A' * p < 2 * m := by
    have hlt1 : A' * (p * q) < m * (p + q) := by omega
    have hlt2 : m * (p + q) < 2 * m * q := by nlinarith only [hm_pos, hpq]
    have hlt3 : A' * p * q < 2 * m * q := by linarith
    exact Nat.lt_of_mul_lt_mul_right hlt3
  have hA'_lt_m : A' < m := by
    have h2p : A' * 2 ≤ A' * p := Nat.mul_le_mul_left A' hp_gt2
    omega
  have hA'_pos : 0 < A' := by
    by_contra h0
    have hz : A' = 0 := by omega
    rw [hz, zero_mul, zero_add] at hA'_bal
    have : 2 ≤ m * (p + q) := by nlinarith
    omega
  have hD_eq : D = m * (k - 1) + (m - A') := by
    have hkm : k * m = m * (k - 1) + m := by
      calc k * m = (k - 1 + 1) * m := by rw [Nat.sub_add_cancel hk_pos]
        _ = m * (k - 1) + m := by ring
    omega
  have hDm_eq : D % m = m - A' := by
    rw [hD_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hA'_eq : A' = A := by
    rw [hA_def, hDm_eq]
    omega
  refine ⟨hA'_eq ▸ hA'_bal, ?_, hA'_eq ▸ hA'_p⟩
  rw [← hA'_eq]
  dsimp only [A']
  omega

private lemma cofactor_diff_prod_eq {m A p q : ℕ}
    (hm_lt_Ap : m < A * p) (hp_lt_q : p < q) (hp_gt2 : 2 < p)
    (hm_pos : 0 < m) (hAp_lt_2m : A * p < 2 * m)
    (hbal : A * (p * q) + 1 = m * (p + q)) :
    (A * p - m) * (A * q - m) = m ^ 2 - A := by
  have hAq : m < A * q := lt_of_lt_of_le hm_lt_Ap (Nat.mul_le_mul_left A hp_lt_q.le)
  have hAm : A ≤ m ^ 2 := by nlinarith only [hAp_lt_2m, hp_gt2, hm_pos]
  have h1 : ((A * p - m : ℕ) : ℤ) = (A : ℤ) * (p : ℤ) - (m : ℤ) := by
    rw [Nat.cast_sub hm_lt_Ap.le, Nat.cast_mul]
  have h2 : ((A * q - m : ℕ) : ℤ) = (A : ℤ) * (q : ℤ) - (m : ℤ) := by
    rw [Nat.cast_sub hAq.le, Nat.cast_mul]
  have h3 : ((m ^ 2 - A : ℕ) : ℤ) = (m : ℤ) ^ 2 - (A : ℤ) := by
    rw [Nat.cast_sub hAm, Nat.cast_pow]
  have hbalZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by
    exact_mod_cast hbal
  have hZ : ((A * p - m : ℕ) : ℤ) * ((A * q - m : ℕ) : ℤ) = ((m ^ 2 - A : ℕ) : ℤ) := by
    rw [h1, h2, h3]
    calc ((A : ℤ) * (p : ℤ) - (m : ℤ)) * ((A : ℤ) * (q : ℤ) - (m : ℤ))
        = (A : ℤ) ^ 2 * ((p : ℤ) * (q : ℤ)) - (A : ℤ) * ((m : ℤ) * ((p : ℤ) + (q : ℤ))) +
            (m : ℤ) ^ 2 := by ring
      _ = (A : ℤ) ^ 2 * ((p : ℤ) * (q : ℤ)) - (A : ℤ) * ((A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1) +
            (m : ℤ) ^ 2 := by rw [← hbalZ]
      _ = (m : ℤ) ^ 2 - (A : ℤ) := by ring
  exact_mod_cast hZ

private lemma L_sum_divisors_gt_case1 {n k m p q L : ℕ}
    (hn0 : n ≠ 0) (hq_mem : q ∈ n.primeFactors)
    (hp_er : p ∈ n.primeFactors.erase q)
    (hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p)
    (hm_pf_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, 7 ≤ r ∧ r % 4 = 3)
    (hp_4000 : 4000 < p) (hq_4000 : 4000 < q)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ))
    (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hL0 : L ≠ 0) :
    (2 * (k : ℚ) - 1 / 1000) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
  let f : ℕ → ℕ := fun r => (r - 1) / 2
  have hinj : ∀ r1 ∈ m.primeFactors, ∀ r2 ∈ m.primeFactors, f r1 = f r2 → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (hprimes r1 (hm_pf_sub hr1)).2
    have h2 := (hprimes r2 (hm_pf_sub hr2)).2
    dsimp only [f] at heq
    omega
  have hm_le_L : ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) ≤
      (1 / 2 : ℚ) * ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
    have hterm_le : ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) ≤
        ∑ r ∈ m.primeFactors, (1 / (2 * (f r : ℚ))) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr7 := hprimes r (hm_pf_sub hr)
      have hf_pos : (0 : ℚ) < 2 * (f r : ℚ) := by
        have : 1 ≤ f r := by dsimp only [f]; omega
        positivity
      have hle : 2 * f r ≤ r := by dsimp only [f]; omega
      exact one_div_le_one_div_of_le hf_pos (by exact_mod_cast hle)
    have himg : ∑ r ∈ m.primeFactors, (1 / (2 * (f r : ℚ))) =
        (1 / 2 : ℚ) * ∑ d ∈ m.primeFactors.image f, (1 / (d : ℚ)) := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hsub : m.primeFactors.image f ⊆ L.divisors := fun d hd => by
      rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      exact Nat.mem_divisors.mpr ⟨hL_def ▸ Finset.dvd_lcm hr, hL0⟩
    have hsum_img : ∑ d ∈ m.primeFactors.image f, (1 / (d : ℚ)) ≤
        ∑ d ∈ L.divisors, (1 / (d : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith only [hterm_le, himg, hsum_img]
  have hn_sum_split : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) =
      1 / (p : ℚ) + 1 / (q : ℚ) + ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) := by
    have h1 := (Finset.add_sum_erase n.primeFactors (fun r => (1 / (r : ℚ))) hq_mem).symm
    have h2 := (Finset.add_sum_erase (n.primeFactors.erase q) (fun r => (1 / (r : ℚ))) hp_er).symm
    rw [← hm_pf_eq] at h2
    rw [h1, h2]
    ring
  have hsum_gt : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) := by
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
    linarith only [hsum, hnpos]
  have hp_inv : 1 / (p : ℚ) < 1 / (4000 : ℚ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hp_4000)
  have hq_inv : 1 / (q : ℚ) < 1 / (4000 : ℚ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hq_4000)
  linarith only [hm_le_L, hn_sum_split, hsum_gt, hp_inv, hq_inv]

private lemma L_sum_divisors_gt_case2 {n k m p q L : ℕ}
    (hn0 : n ≠ 0) (hq_mem : q ∈ n.primeFactors)
    (hp_er : p ∈ n.primeFactors.erase q)
    (hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p)
    (hm_pf_sub : m.primeFactors ⊆ n.primeFactors)
    (hall11 : ∀ r ∈ n.primeFactors, 11 ≤ r ∧ r % 12 = 11)
    (hp_8000 : 8000 < p) (hq_8000 : 8000 < q)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ))
    (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hL0 : L ≠ 0) (hL3 : ¬ (3 ∣ L)) :
    (4 * (k : ℚ) - 1 / 1000) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
  let f : ℕ → ℕ := fun r => (r - 1) / 2
  let D2 := L.divisors.filter (fun d => d % 3 = 2)
  let D1 := L.divisors.filter (fun d => d % 3 = 1)
  have hmap : ∀ r ∈ m.primeFactors, f r ∈ D2 := fun r hr => by
    have hr11 := (hall11 r (hm_pf_sub hr)).2
    have hfdvd : f r ∣ L := hL_def ▸ Finset.dvd_lcm hr
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfdvd, hL0⟩, by dsimp only [f]; omega⟩
  have hinj : ∀ r1 ∈ m.primeFactors, ∀ r2 ∈ m.primeFactors, f r1 = f r2 → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (hall11 r1 (hm_pf_sub hr1)).2
    have h2 := (hall11 r2 (hm_pf_sub hr2)).2
    dsimp only [f] at heq
    omega
  have hm_le_D2 : ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) ≤
      (1 / 2 : ℚ) * ∑ d ∈ D2, (1 / (d : ℚ)) := by
    have hterm_le : ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) ≤
        ∑ r ∈ m.primeFactors, (1 / (2 * (f r : ℚ))) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr11 := hall11 r (hm_pf_sub hr)
      have hf_pos : (0 : ℚ) < 2 * (f r : ℚ) := by
        have : 1 ≤ f r := by dsimp only [f]; omega
        positivity
      have hle : 2 * f r ≤ r := by dsimp only [f]; omega
      exact one_div_le_one_div_of_le hf_pos (by exact_mod_cast hle)
    have himg : ∑ r ∈ m.primeFactors, (1 / (2 * (f r : ℚ))) =
        (1 / 2 : ℚ) * ∑ d ∈ m.primeFactors.image f, (1 / (d : ℚ)) := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hsub : m.primeFactors.image f ⊆ D2 := fun d hd => by
      rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      exact hmap r hr
    have hsum_img : ∑ d ∈ m.primeFactors.image f, (1 / (d : ℚ)) ≤
        ∑ d ∈ D2, (1 / (d : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith only [hterm_le, himg, hsum_img]
  have hchi_pos := sum_div_chi3_pos L hL0 hL3
  have hD_part : D1 ∪ D2 = L.divisors := by
    ext d
    simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have hd3 : ¬ (3 ∣ d) := fun h3d => hL3 (h3d.trans (Nat.dvd_of_mem_divisors hd))
      have : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases this with h1 | h2 <;> [exact Or.inl ⟨hd, h1⟩; exact Or.inr ⟨hd, h2⟩]
  have hD_disj : Disjoint D1 D2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hchi_eq : ∑ d ∈ L.divisors, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) =
      (∑ d ∈ D1, (1 / (d : ℚ))) - ∑ d ∈ D2, (1 / (d : ℚ)) := by
    rw [← hD_part, Finset.sum_union hD_disj]
    have hs1 : ∑ d ∈ D1, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) =
        ∑ d ∈ D1, (1 / (d : ℚ)) := Finset.sum_congr rfl fun d hd => by
      rw [(Finset.mem_filter.mp hd).2]; simp
    have hs2 : ∑ d ∈ D2, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) =
        - ∑ d ∈ D2, (1 / (d : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd2 := (Finset.mem_filter.mp hd).2
      simp [hd2, neg_div]
    rw [hs1, hs2, sub_eq_add_neg]
  have hsum_div_eq : ∑ d ∈ L.divisors, (1 / (d : ℚ)) =
      (∑ d ∈ D1, (1 / (d : ℚ))) + ∑ d ∈ D2, (1 / (d : ℚ)) := by
    rw [← hD_part, Finset.sum_union hD_disj]
  have hD2_half : ∑ d ∈ D2, (1 / (d : ℚ)) < (1 / 2 : ℚ) * ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
    linarith only [hchi_pos, hchi_eq, hsum_div_eq]
  have hm_lt_quarter : ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) <
      (1 / 4 : ℚ) * ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
    linarith only [hm_le_D2, hD2_half]
  have hn_sum_split : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) =
      1 / (p : ℚ) + 1 / (q : ℚ) + ∑ r ∈ m.primeFactors, (1 / (r : ℚ)) := by
    have h1 := (Finset.add_sum_erase n.primeFactors (fun r => (1 / (r : ℚ))) hq_mem).symm
    have h2 := (Finset.add_sum_erase (n.primeFactors.erase q) (fun r => (1 / (r : ℚ))) hp_er).symm
    rw [← hm_pf_eq] at h2
    rw [h1, h2]
    ring
  have hsum_gt : (k : ℚ) < ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) := by
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
    linarith only [hsum, hnpos]
  have hp_inv : 1 / (p : ℚ) < 1 / (8000 : ℚ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hp_8000)
  have hq_inv : 1 / (q : ℚ) < 1 / (8000 : ℚ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hq_8000)
  linarith only [hm_lt_quarter, hn_sum_split, hsum_gt, hp_inv, hq_inv]

private lemma two_largest_cofactor_package_base {n k : ℕ}
    (hsqf : Squarefree n) (hodd : Odd n) (hn4 : n % 4 = 3)
    (hcard5m : 5000000 ≤ n.primeFactors.card)
    (hprimes : ∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3)
    (hdvd : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1))
    (hk8 : 8 ≤ k)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    ∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q) ∧ (∀ r ∈ n.primeFactors.erase q, r ≤ p) ∧
      8000 < p ∧
      let m := n / (p * q)
      let D := ∑ r ∈ m.primeFactors, m / r
      let A := m - D % m
      let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
      m * (p * q) = n ∧
      m.primeFactors = (n.primeFactors.erase q).erase p ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧ A % 8 = 1 ∧
      m < A * p ∧ A * p < 2 * m ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧ 16 ∣ m ^ 2 - A ∧
      2 * L ∣ n - 1 ∧ Odd L ∧ L ≠ 0 ∧
      (2 * (k : ℚ) - 1 / 1000) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hnon : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' hnon
  have hq_mem : q ∈ n.primeFactors := Finset.max'_mem _ hnon
  have hq_max : ∀ r ∈ n.primeFactors, r ≤ q := fun r hr => Finset.le_max' _ r hr
  have hnon_er : (n.primeFactors.erase q).Nonempty := by
    have hcard_er : (n.primeFactors.erase q).card = n.primeFactors.card - 1 :=
      Finset.card_erase_of_mem hq_mem
    exact Finset.card_pos.mp (by omega)
  let p := (n.primeFactors.erase q).max' hnon_er
  have hp_er : p ∈ n.primeFactors.erase q := Finset.max'_mem _ hnon_er
  have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp_er).1
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_er).2
  have hp_max : ∀ r ∈ n.primeFactors.erase q, r ≤ p := fun r hr => Finset.le_max' _ r hr
  have hp_lt_q : p < q := lt_of_le_of_ne (hq_max p hp_mem) hp_ne_q
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_8000 : 8000 < p := by
    have hsub : n.primeFactors.erase q ⊆ Finset.Icc 1 p := fun r hr => by
      have hr_mem : r ∈ n.primeFactors := (Finset.mem_erase.mp hr).2
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr_mem).pos, hp_max r hr⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hq_mem, Nat.card_Icc] at hle
    omega
  have hq_8000 : 8000 < q := by omega
  have hp_4 : p % 4 = 3 := (hprimes p hp_mem).2
  have hq_4 : q % 4 = 3 := (hprimes q hq_mem).2
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q
  have hpq_dvd : p * q ∣ n :=
    hpq_cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
      (Nat.dvd_of_mem_primeFactors hq_mem)
  let m := n / (p * q)
  have hm_eq : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpq_dvd)
    (Nat.mul_pos hp_pr.pos hq_pr.pos)
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := by
    have h1 : n.primeFactors = (m * p).primeFactors ∪ q.primeFactors := by
      rw [← hm_eq, ← mul_assoc, Nat.primeFactors_mul (mul_ne_zero hm0 hp_pr.ne_zero) hq_pr.ne_zero]
    have hmp_cop : Nat.Coprime (m * p) q := by
      have hsq_pq : Squarefree ((m * p) * q) := by rwa [mul_assoc, hm_eq]
      exact (Nat.squarefree_mul_iff.mp hsq_pq).1
    have hq_not_mp : q ∉ (m * p).primeFactors := fun hq_in =>
      (hq_pr.coprime_iff_not_dvd.mp hmp_cop.symm) (Nat.dvd_of_mem_primeFactors hq_in)
    have h2 : n.primeFactors.erase q = (m * p).primeFactors := by
      rw [h1, hq_pr.primeFactors, Finset.union_comm, Finset.singleton_union,
        Finset.erase_insert hq_not_mp]
    have hmp_sqf : Squarefree (m * p) :=
      hsqf.squarefree_of_dvd ⟨q, by rw [← hm_eq, mul_assoc]⟩
    have hm_p_cop : Nat.Coprime m p := (Nat.squarefree_mul_iff.mp hmp_sqf).1
    have hp_not_m : p ∉ m.primeFactors := fun hp_in =>
      (hp_pr.coprime_iff_not_dvd.mp hm_p_cop.symm) (Nat.dvd_of_mem_primeFactors hp_in)
    rw [h2, Nat.primeFactors_mul hm0 hp_pr.ne_zero, hp_pr.primeFactors, Finset.union_comm,
      Finset.singleton_union, Finset.erase_insert hp_not_m]
  have hm_pf_sub : m.primeFactors ⊆ n.primeFactors := fun r hr => by
    rw [hm_pf_eq] at hr
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
  let D := ∑ r ∈ m.primeFactors, m / r
  let A := m - D % m
  have hint : ∑ r ∈ n.primeFactors, n / r = k * n + 1 := sum_div_eq_mul_add_one hn0 hsum
  have hnq_eq : n / q = m * p := by
    rw [← hm_eq, ← mul_assoc, Nat.mul_div_cancel _ hq_pr.pos]
  have hnp_eq : n / p = m * q := by
    rw [← hm_eq, mul_comm p q, ← mul_assoc, Nat.mul_div_cancel _ hp_pr.pos]
  have hsum_rel : ∑ r ∈ n.primeFactors, n / r = m * (p + q) + p * q * D := by
    have h1 := (Finset.add_sum_erase n.primeFactors (fun r => n / r) hq_mem).symm
    have h2 := (Finset.add_sum_erase (n.primeFactors.erase q) (fun r => n / r) hp_er).symm
    rw [← hm_pf_eq] at h2
    have hm_terms : ∑ r ∈ m.primeFactors, n / r = p * q * D := by
      dsimp only [D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_dvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
      calc n / r = (m * (p * q)) / r := by rw [hm_eq]
        _ = (p * q * m) / r := by rw [mul_comm m (p * q)]
        _ = p * q * (m / r) := Nat.mul_div_assoc (p * q) hr_dvd
    rw [h1, h2, hnq_eq, hnp_eq, hm_terms]
    ring
  have hbal_eq : k * m * (p * q) + 1 = m * (p + q) + p * q * D := by
    calc k * m * (p * q) + 1 = k * n + 1 := by rw [← hm_eq]; ring
      _ = ∑ r ∈ n.primeFactors, n / r := hint.symm
      _ = m * (p + q) + p * q * D := hsum_rel
  obtain ⟨hbal, hDA, hAp_lt_2m⟩ := cofactor_balance_general (by omega : 1 ≤ k) hm_pos
    hp_lt_q (by omega : 2 ≤ p) rfl hbal_eq
  obtain ⟨u, hu⟩ := hdvd q hq_mem
  rw [hnq_eq] at hu
  have hmp_pos : 1 ≤ m * p := Nat.mul_pos hm_pos hp_pr.pos
  have hmp_eq : m * p = q * (q - 1) * u + 1 := by omega
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hz : u = 0 := by omega
    rw [hz, mul_zero, zero_add] at hmp_eq
    have : 2 ≤ m * p := by nlinarith
    omega
  have hAp_eq : A * p = m + (q - 1) * u := by
    have h1 : (A * p) * q = (m + (q - 1) * u) * q := by
      have hm_pq : m * (p + q) = m * q + m * p := by ring
      have hmul : A * (p * q) = m * q + q * (q - 1) * u := by linarith [hbal, hm_pq, hmp_eq]
      calc (A * p) * q = A * (p * q) := by ring
        _ = m * q + q * (q - 1) * u := hmul
        _ = (m + (q - 1) * u) * q := by ring
    exact mul_right_cancel₀ (by omega : q ≠ 0) h1
  have hm_lt_Ap : m < A * p := by
    have : 0 < (q - 1) * u := Nat.mul_pos (by omega) (by omega)
    omega
  have hdiff_prod : (A * p - m) * (A * q - m) = m ^ 2 - A :=
    cofactor_diff_prod_eq hm_lt_Ap hp_lt_q (by omega) hm_pos hAp_lt_2m hbal
  have hm4 : m % 4 = 3 := by
    have h := congrArg (· % 4) hm_eq
    rw [hn4, Nat.mul_mod m (p * q), Nat.mul_mod p q, hp_4, hq_4] at h
    omega
  have hA4 : A % 4 = 1 := by
    have h := congrArg (· % 4) hbal
    rw [Nat.add_mod, Nat.mul_mod A (p * q), Nat.mul_mod p q, hp_4, hq_4,
      Nat.mul_mod m (p + q), Nat.add_mod p q, hp_4, hq_4, hm4] at h
    omega
  have h4_Ap : 4 ∣ A * p - m := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have hAp_mod : (A * p) % 4 = 3 := by rw [Nat.mul_mod, hA4, hp_4]
    omega
  have h4_Aq : 4 ∣ A * q - m := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have hAq_mod : (A * q) % 4 = 3 := by rw [Nat.mul_mod, hA4, hq_4]
    have hm_le_Aq : m ≤ A * q := le_trans hm_lt_Ap.le (Nat.mul_le_mul_left A hp_lt_q.le)
    omega
  have h16_dvd : 16 ∣ m ^ 2 - A := by
    rw [← hdiff_prod]
    exact mul_dvd_mul h4_Ap h4_Aq
  have hA8 : A % 8 = 1 := by
    have hAm : A ≤ m ^ 2 := by nlinarith only [hAp_lt_2m, hp_8000, hm_pos]
    have hm8 : m % 8 = 3 ∨ m % 8 = 7 := by omega
    have hm2_8 : (m ^ 2) % 8 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hm8 with h | h <;> simp [h]
    obtain ⟨c, hc⟩ := h16_dvd
    omega
  let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
  have h2L_dvd : 2 * L ∣ n - 1 := by
    refine twice_halfKorseltLcm_dvd_odd hodd (fun r hr => ?_) (fun r hr => ?_)
    · have hr4 := (hprimes r (hm_pf_sub hr)).2
      exact Nat.odd_iff.mpr (by omega)
    · have hr_mem : r ∈ n.primeFactors := hm_pf_sub hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr_mem
      have hr1_np : r - 1 ∣ n / r - 1 := (dvd_mul_left (r - 1) r).trans (hdvd r hr_mem)
      have hn_pos : 1 ≤ n := by omega
      have hnp_pos : 1 ≤ n / r := Nat.div_pos (Nat.le_of_dvd hn_pos hr_dvd) hr_pr.pos
      have hid : n - 1 = r * (n / r - 1) + (r - 1) := by
        have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
        have hmul_sub : r * (n / r - 1) + r = n := by
          calc r * (n / r - 1) + r = r * (n / r - 1 + 1) := by ring
            _ = r * (n / r) := by rw [Nat.sub_add_cancel hnp_pos]
            _ = n := hmul
        have hr1 : 1 ≤ r := hr_pr.one_lt.le
        omega
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hr1_np r) (dvd_refl _)
  have hodd_L : Odd L := by
    have hnot2 : ¬ (2 ∣ L) := by
      refine not_prime_dvd_finset_lcm Nat.prime_two m.primeFactors (fun r => (r - 1) / 2) ?_
      intro r hr
      have hr4 := (hprimes r (hm_pf_sub hr)).2
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hL0 : L ≠ 0 := by
    rintro h0
    rw [h0] at hodd_L
    exact absurd hodd_L (by decide)
  have hL_sum1 : (2 * (k : ℚ) - 1 / 1000) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) :=
    L_sum_divisors_gt_case1 hn0 hq_mem hp_er hm_pf_eq hm_pf_sub hprimes
      (by omega) (by omega) hsum rfl hL0
  have hdisc : (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) := by
    have hbalZ : (A : ℤ) * ((p : ℤ) * q) + 1 = m * ((p : ℤ) + q) := by exact_mod_cast hbal
    have hKZ : (L : ℤ) ∣ (m : ℤ) * ((p : ℤ) * q) - 1 := by
      have hL_dvd_n1 : L ∣ n - 1 := (dvd_mul_left L 2).trans h2L_dvd
      have hn_pos : 1 ≤ n := by omega
      have h1Z : (L : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hL_dvd_n1
      rw [Nat.cast_sub hn_pos, Nat.cast_one] at h1Z
      have hnm : (n : ℤ) = (m : ℤ) * ((p : ℤ) * q) := by exact_mod_cast hm_eq.symm
      rwa [← hnm]
    exact cofactor_discriminant_square hbalZ hKZ
  exact ⟨p, q, hp_mem, hq_mem, hp_lt_q, hq_max, hp_max, hp_8000,
    hm_eq, hm_pf_eq, hbal, hDA, hA8, hm_lt_Ap, hAp_lt_2m, hdiff_prod, h16_dvd,
    h2L_dvd, hodd_L, hL0, hL_sum1, hdisc⟩

/- ## Section 4: Reduction hypotheses and main theorem -/

/-- Case 1a: `∃ p ∈ P, p % 12 = 7` and `k = 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
  n % 12 = 7 →
  P.card % 16 = 9 → 10 ^ 20 ≤ P.card →
  (∃ p ∈ P, p % 12 = 7) →
  (P.filter (fun p => p % 12 = 11)).card % 2 = 0 →
  (P.filter (fun p => p % 12 = 7)).card % 3 = (P.filter (fun p => p % 12 = 11)).card % 3 →
  (∀ p ∈ P, 7 ≤ p ∧ (p % 12 = 7 ∨ p % 12 = 11)) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  (∑ p ∈ P, p) % 24 = (8 + n) % 24 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
  7 ^ P.card ≤ n →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧ A % 8 = 1 ∧ m < A * p ∧ A * p < 2 * m ∧
    (A * p - m) * (A * q - m) = m ^ 2 - A ∧ 16 ∣ m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ Odd L ∧ (15999 : ℚ) / 1000 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)))) →
  False

/-- Case 1b: `∃ p ∈ P, p % 12 = 7` and `16 ≤ k ∧ k % 8 = 0`. -/
def H2 : Prop :=
  ∀ n k : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
  n % 12 = 7 → 16 ≤ k → k % 8 = 0 →
  (P.card + k) % 16 = 1 → 10 ^ 41 ≤ P.card →
  (∃ p ∈ P, p % 12 = 7) →
  (P.filter (fun p => p % 12 = 11)).card % 2 = 0 →
  ((P.filter (fun p => p % 12 = 7)).card + 2 * (P.filter (fun p => p % 12 = 11)).card) % 3 = (k + 1) % 3 →
  (∀ p ∈ P, 7 ≤ p ∧ (p % 12 = 7 ∨ p % 12 = 11)) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  (∑ p ∈ P, p) % 24 = (k + n) % 24 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) →
  7 ^ P.card ≤ n →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧ A % 8 = 1 ∧ m < A * p ∧ A * p < 2 * m ∧
    (A * p - m) * (A * q - m) = m ^ 2 - A ∧ 16 ∣ m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ Odd L ∧ (31999 : ℚ) / 1000 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)))) →
  False

/-- Case 2a: `∀ p ∈ P, p % 12 = 11` and `k = 8`. -/
def H3 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
  n % 12 = 11 →
  P.card % 144 = 137 → 10 ^ 41 ≤ P.card →
  (∀ p ∈ P, 11 ≤ p ∧ p % 12 = 11) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  (∑ p ∈ P, p) % 24 = (8 + n) % 24 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
  11 ^ P.card ≤ n → 10 ^ (P.card - 1) < n →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧ A % 24 = 1 ∧ m < A * p ∧ A * p < 2 * m ∧
    (A * p - m) * (A * q - m) = m ^ 2 - A ∧ 144 ∣ m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ Odd L ∧ ¬ (3 ∣ L) ∧ (31999 : ℚ) / 1000 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)))) →
  False

/-- Case 2b: `∀ p ∈ P, p % 12 = 11` and `16 ≤ k ∧ k % 8 = 0`. -/
def H4 : Prop :=
  ∀ n k : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
  n % 12 = 11 → 16 ≤ k → k % 8 = 0 →
  (P.card + k) % 144 = 1 → 10 ^ 82 ≤ P.card →
  (∀ p ∈ P, 11 ≤ p ∧ p % 12 = 11) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  (∑ p ∈ P, p) % 24 = (k + n) % 24 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) →
  11 ^ P.card ≤ n → 10 ^ (P.card - 1) < n →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧ A % 24 = 1 ∧ m < A * p ∧ A * p < 2 * m ∧
    (A * p - m) * (A * q - m) = m ^ 2 - A ∧ 144 ∣ m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ Odd L ∧ ¬ (3 ∣ L) ∧ (63999 : ℚ) / 1000 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)))) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 n hcomp hsqf hodd h3ndvd hn4 hcard8 hcard5m hp37 hdvd hnorm hk
  obtain ⟨k, hk8, hkmod8, hsum24, hsum⟩ := hk
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hint : ∑ p ∈ n.primeFactors, n / p = k * n + 1 := sum_div_eq_mul_add_one hn0 hsum
  have hodd_card : Odd n.primeFactors.card := Nat.odd_iff.mpr (by omega)
  have hmod16 : (n.primeFactors.card + k) % 16 = 1 := by
    have h := card_add_k_mod_sq (by decide : 0 < 4) hn0 hsqf hodd_card
      (fun p hp => by have := (hp37 p hp).2; omega) hint
    simpa using h
  have hprimes12 : ∀ p ∈ n.primeFactors, p % 12 = 7 ∨ p % 12 = 11 := by
    intro p hp
    have hp4 : p % 4 = 3 := (hp37 p hp).2
    have hp3 : ¬ (3 ∣ p) := fun h3p => h3ndvd (h3p.trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hprimes7_12 : ∀ p ∈ n.primeFactors, 7 ≤ p ∧ (p % 12 = 7 ∨ p % 12 = 11) :=
    fun p hp => ⟨(hp37 p hp).1, hprimes12 p hp⟩
  have h7pow : 7 ^ n.primeFactors.card ≤ n :=
    pow_card_le_of_min hn0 hsqf fun p hp => (hp37 p hp).1
  obtain ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max, hp_8000,
    hm_eq, hm_pf_eq, hbal, hDA, hA8, hm_lt_Ap, hAp_lt_2m, hdiff_prod, h16_dvd,
    h2L_dvd, hodd_L, hL0, hL_sum1, hdisc⟩ :=
    two_largest_cofactor_package_base hsqf hodd hn4 hcard5m hp37 hdvd hk8 hsum
  have hk_split : k = 8 ∨ 16 ≤ k := by omega
  by_cases hex7 : ∃ r ∈ n.primeFactors, r % 12 = 7
  · obtain ⟨hn12, hc11_even, hcount3⟩ :=
      case1_mod12_and_counts hn0 hsqf hn4 hprimes12 hdvd hint hex7
    rcases hk_split with rfl | hk16
    · have hcard16 : n.primeFactors.card % 16 = 9 := by omega
      have hcard20 : 10 ^ 20 ≤ n.primeFactors.card :=
        card_ge_case1_k8 hn0 hk8 (by omega) hprimes7_12 hsum
      have hc7_c11 : (n.primeFactors.filter (fun p => p % 12 = 7)).card % 3 =
          (n.primeFactors.filter (fun p => p % 12 = 11)).card % 3 := by omega
      have hL_sum_8 : (15999 : ℚ) / 1000 <
          ∑ d ∈ ((n / (p * q)).primeFactors.lcm (fun r => (r - 1) / 2)).divisors, (1 / (d : ℚ)) := by
        linarith only [hL_sum1]
      exact hH1 n hcomp hsqf hodd h3ndvd hn12 hcard16 hcard20 hex7 hc11_even hc7_c11
        hprimes7_12 hdvd hnorm hsum24 (by simpa using hsum) h7pow
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hDA, hA8, hm_lt_Ap, hAp_lt_2m, hdiff_prod, h16_dvd,
          h2L_dvd, hodd_L, hL_sum_8, hdisc⟩
    · have hcard41 : 10 ^ 41 ≤ n.primeFactors.card :=
        card_ge_case1_k16 hn0 hk16 (by omega) hprimes7_12 hsum
      have hL_sum_16 : (31999 : ℚ) / 1000 <
          ∑ d ∈ ((n / (p * q)).primeFactors.lcm (fun r => (r - 1) / 2)).divisors, (1 / (d : ℚ)) := by
        have hkQ : (16 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk16
        linarith only [hL_sum1, hkQ]
      exact hH2 n k hcomp hsqf hodd h3ndvd hn12 hk16 hkmod8 hmod16 hcard41 hex7 hc11_even hcount3
        hprimes7_12 hdvd hnorm hsum24 hsum h7pow
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hDA, hA8, hm_lt_Ap, hAp_lt_2m, hdiff_prod, h16_dvd,
          h2L_dvd, hodd_L, hL_sum_16, hdisc⟩
  · have hall11_only : ∀ r ∈ n.primeFactors, r % 12 = 11 := fun r hr => by
      rcases hprimes12 r hr with h7 | h11
      · exact absurd ⟨r, hr, h7⟩ hex7
      · exact h11
    have hall11 : ∀ r ∈ n.primeFactors, 11 ≤ r ∧ r % 12 = 11 := fun r hr => by
      have hr7 := (hp37 r hr).1
      have hr11 := hall11_only r hr
      exact ⟨by omega, hr11⟩
    have hn12 : n % 12 = 11 := case2_mod12 hn0 hsqf hn4 hodd_card hall11_only
    have hmod9 : (n.primeFactors.card + k) % 9 = 1 := by
      have h := card_add_k_mod_sq (by decide : 0 < 3) hn0 hsqf hodd_card
        (fun r hr => by have := hall11_only r hr; omega) hint
      simpa using h
    have hmod144 : (n.primeFactors.card + k) % 144 = 1 := by omega
    have h11pow : 11 ^ n.primeFactors.card ≤ n :=
      pow_card_le_of_min hn0 hsqf fun r hr => (hall11 r hr).1
    have h10pow : 10 ^ (n.primeFactors.card - 1) < n :=
      ten_pow_sub_one_lt_of_eleven_pow (by omega) h11pow
    have hm_pf_sub : (n / (p * q)).primeFactors ⊆ n.primeFactors := fun r hr => by
      rw [hm_pf_eq] at hr
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
    have hL3 : ¬ (3 ∣ (n / (p * q)).primeFactors.lcm (fun r => (r - 1) / 2)) := by
      refine not_prime_dvd_finset_lcm Nat.prime_three (n / (p * q)).primeFactors (fun r => (r - 1) / 2) ?_
      intro r hr
      have hr11 := hall11_only r (hm_pf_sub hr)
      omega
    have hp_er : p ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hpq.ne, hp_mem⟩
    have hL_sum2 : (4 * (k : ℚ) - 1 / 1000) <
        ∑ d ∈ ((n / (p * q)).primeFactors.lcm (fun r => (r - 1) / 2)).divisors, (1 / (d : ℚ)) :=
      L_sum_divisors_gt_case2 hn0 hq_mem hp_er hm_pf_eq hm_pf_sub hall11
        hp_8000 (by omega) hsum rfl hL0 hL3
    have hm12 : (n / (p * q)) % 12 = 11 := by
      have h := congrArg (· % 12) hm_eq
      rw [hn12, Nat.mul_mod (n / (p * q)) (p * q), Nat.mul_mod p q,
        hall11_only p hp_mem, hall11_only q hq_mem] at h
      omega
    have hA12 : (n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) % 12 = 1 := by
      have h := congrArg (· % 12) hbal
      rw [Nat.add_mod, Nat.mul_mod _ (p * q), Nat.mul_mod p q,
        hall11_only p hp_mem, hall11_only q hq_mem,
        Nat.mul_mod (n / (p * q)) (p + q), Nat.add_mod p q,
        hall11_only p hp_mem, hall11_only q hq_mem, hm12] at h
      omega
    have h12_Ap : 12 ∣ (n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) * p - n / (p * q) := by
      refine Nat.dvd_of_mod_eq_zero ?_
      have hAp_mod : ((n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) * p) % 12 = 11 := by
        rw [Nat.mul_mod, hA12, hall11_only p hp_mem]
      omega
    have h12_Aq : 12 ∣ (n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) * q - n / (p * q) := by
      refine Nat.dvd_of_mod_eq_zero ?_
      have hAq_mod : ((n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) * q) % 12 = 11 := by
        rw [Nat.mul_mod, hA12, hall11_only q hq_mem]
      have hm_le_Aq : n / (p * q) ≤ (n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) * q :=
        le_trans hm_lt_Ap.le (Nat.mul_le_mul_left _ hpq.le)
      omega
    have h144_dvd : 144 ∣ (n / (p * q)) ^ 2 - (n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) := by
      rw [← hdiff_prod]
      exact mul_dvd_mul h12_Ap h12_Aq
    have hA24 : (n / (p * q) - (∑ r ∈ (n / (p * q)).primeFactors, (n / (p * q)) / r) % (n / (p * q))) % 24 = 1 := by
      omega
    rcases hk_split with rfl | hk16
    · have hcard144 : n.primeFactors.card % 144 = 137 := by omega
      have hcard41 : 10 ^ 41 ≤ n.primeFactors.card :=
        card_ge_case2_k8 hn0 hk8 (by omega) hall11 hsum
      have hL_sum_c2_8 : (31999 : ℚ) / 1000 <
          ∑ d ∈ ((n / (p * q)).primeFactors.lcm (fun r => (r - 1) / 2)).divisors, (1 / (d : ℚ)) := by
        linarith only [hL_sum2]
      exact hH3 n hcomp hsqf hodd h3ndvd hn12 hcard144 hcard41 hall11 hdvd hnorm
        hsum24 (by simpa using hsum) h11pow h10pow
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hDA, hA24, hm_lt_Ap, hAp_lt_2m, hdiff_prod, h144_dvd,
          h2L_dvd, hodd_L, hL3, hL_sum_c2_8, hdisc⟩
    · have hcard82 : 10 ^ 82 ≤ n.primeFactors.card :=
        card_ge_case2_k16 hn0 hk16 (by omega) hall11 hsum
      have hL_sum_c2_16 : (63999 : ℚ) / 1000 <
          ∑ d ∈ ((n / (p * q)).primeFactors.lcm (fun r => (r - 1) / 2)).divisors, (1 / (d : ℚ)) := by
        have hkQ : (16 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk16
        linarith only [hL_sum2, hkQ]
      exact hH4 n k hcomp hsqf hodd h3ndvd hn12 hk16 hkmod8 hmod144 hcard82 hall11 hdvd hnorm
        hsum24 hsum h11pow h10pow
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hDA, hA24, hm_lt_Ap, hAp_lt_2m, hdiff_prod, h144_dvd,
          h2L_dvd, hodd_L, hL3, hL_sum_c2_16, hdisc⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H1_R1
