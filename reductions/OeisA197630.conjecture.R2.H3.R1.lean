import OMAReductions.R_OeisA197630_conjecture_R2
import Mathlib

-- Reduction OeisA197630.conjecture.R2.H3.R1 of step OeisA197630.conjecture.R2.H3
-- Credit: @para1lel

/-
# Small-prime congruence theory, shifted-Korselt obstruction on `(p + 1) / 2`, and finite cutoff for A197630

This reduction narrows `OMA.R_OeisA197630_conjecture_R2.H3`
(`∀ p, p.Prime → 7 ≤ p → p % 4 = 1 → ¬ (lerchQuotient p).Prime`) by proving unconditionally:

1. **Exact Lerch formula and cubic lower bound**: for every prime `p ≥ 7`,
   `(lerchQuotient p : ℤ) * p ^ 2 = (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1)!`
   and `p ^ 3 < lerchQuotient p`.
2. **Complete small-prime divisibility dichotomy (`q < p`)**: for every prime `q < p`,
   `q ∣ lerchQuotient p` iff `(∑ k ∈ Finset.range p, (k : ZMod q) ^ (p - 1)) = (p : ZMod q)`.
   - In the Fermat regime `(q - 1) ∣ (p - 1)`, this holds iff `q ∣ (p / q + 1)`.
   - In the non-Fermat regime `¬ (q - 1) ∣ (p - 1)`, the full block sum over `ZMod q` vanishes
     (via a cyclic generator of `(ZMod q)ˣ`), reducing divisibility to the partial sum up to `p % q`.
3. **Shifted-Korselt and squarefreeness obstruction on `(p + 1) / 2`**:
   if `lerchQuotient p` is prime (for `p ≥ 7`, `p % 4 = 1`), then `(p + 1) / 2` must be odd,
   squarefree, and satisfy `(q - 1) ∣ (p - 1)` for every prime `q ∣ (p + 1) / 2`.
   Moreover, whenever `(p + 1) / 2` is itself prime, `p % 12 = 1`.
4. **Explicit infinite congruence-class and self-divisibility eliminations**:
   eliminates all primes `p ≡ 7, 8 (mod 9)`, `p % 25 ≥ 21`, `p ≡ 1 (mod 12)` with `p % 49 ≥ 43`,
   `p ≡ 5 (mod 12)` with `p % 7 ∈ {3, 6}`, all Lerch primes `p ∣ lerchQuotient p`, and every
   prime `p` possessing any prime divisor `q ≤ p` of `lerchQuotient p`.
5. **Complete certified elimination below `1000`**: all 79 primes `p ∈ [7, 1000)` with `p % 4 = 1`
   are discharged unconditionally (74 via verified `q < p` congruence witnesses and the 5 survivors
   `13, 29, 37, 181, 661` via verified `ZMod q` witnesses `47, 67, 347, 499, 80953 < p ^ 3`).

The remaining open core (`1000 ≤ p` with no prime divisor `q ≤ p`) splits cleanly and
orthogonally by whether `(p + 1) / 2` is prime (`H1`, Cunningham-chain branch, non-vacuous at
`p = 1093, 1237, 1381, 1453, ...`) or composite (`H2`, squarefree shifted-Korselt branch,
non-vacuous at `p = 6733` where `(p + 1) / 2 = 7 * 13 * 37`).
-/

namespace OMA.R_OeisA197630_conjecture_R2_H3_R1

open OeisA197630

/- ## Section 1: Exact Lerch formula and cubic growth bound -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem fermat_dvd (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hk : k < p) :
    (p : ℤ) ∣ (k : ℤ) ^ (p - 1) - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hk0 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [ZMod.pow_card_sub_one_eq_one hk0, sub_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem wilson_dvd (p : ℕ) [Fact p.Prime] : (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.wilsons_lemma]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem prod_one_add (p : ℤ) (s : Finset ℕ) (a : ℕ → ℤ) :
    ∃ B, ∏ i ∈ s, (1 + p * a i) = 1 + p * ∑ i ∈ s, a i + p ^ 2 * B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + a i * ∑ j ∈ s, a j + p * a i * B, ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hB]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem pow_one_add (p a b : ℤ) (m : ℕ) :
    ∃ C, (1 + p * a + p ^ 2 * b) ^ m = 1 + m * p * a + p ^ 2 * C := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨b + m * a ^ 2 + m * p * a * b + C + p * C * a + p ^ 2 * C * b, ?_⟩
    rw [pow_succ, hC]
    push_cast
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem sum_lower (p : ℕ) (h7 : 7 ≤ p) :
    (p : ℤ) + ((p - 1).factorial : ℤ) ≤ ∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1) := by
  have hsub : ({2, p - 1} : Finset ℕ) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => by positivity : ∀ k ∈ Finset.range p, k ∉ ({2, p - 1} : Finset ℕ) →
      (0 : ℤ) ≤ (k : ℤ) ^ (p - 1))
  rw [Finset.sum_pair (by omega)] at h1
  have h2 : (p - 1).factorial ≤ (p - 1) ^ (p - 1) := Nat.factorial_le_pow _
  have h3 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
  have h2' : ((p - 1).factorial : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ^ (p - 1) := by exact_mod_cast h2
  have h3' : (p : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
    have : p ≤ 2 ^ (p - 1) := by omega
    exact_mod_cast this
  push_cast at h1
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
theorem lerch_formula (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (lerchQuotient p : ℤ) * p ^ 2 =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1).factorial := by
  have := Fact.mk hp
  have hF : ∀ k ∈ Finset.Ico 1 p, (p : ℤ) * fermatQuotient k p = (k : ℤ) ^ (p - 1) - 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    unfold fermatQuotient
    exact Int.mul_ediv_cancel' (fermat_dvd p k hk.1 hk.2)
  have hW : (p : ℤ) * wilsonQuotient p = ((p - 1).factorial : ℤ) + 1 := by
    unfold wilsonQuotient
    exact Int.mul_ediv_cancel' (wilson_dvd p)
  have hS : ∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1) =
      ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
  have hsum : (p : ℤ) * (∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - (p - 1 : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_sub_distrib, hS]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have hprod : ∏ k ∈ Finset.Ico 1 p, (1 + (p : ℤ) * fermatQuotient k p) =
      (((p - 1).factorial : ℕ) : ℤ) ^ (p - 1) := by
    rw [Finset.prod_congr rfl (fun k hk => (by rw [hF k hk]; ring :
      (1 + (p : ℤ) * fermatQuotient k p) = (k : ℤ) ^ (p - 1))), Finset.prod_pow]
    congr 1
    have e : p = (p - 1) + 1 := by omega
    conv_rhs => rw [← Finset.prod_Ico_id_eq_factorial]
    rw [← e]
    push_cast
    rfl
  obtain ⟨B, hB⟩ := prod_one_add (p : ℤ) (Finset.Ico 1 p) (fun k => fermatQuotient k p)
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  obtain ⟨C, hC⟩ := pow_one_add (p : ℤ) (-2 * wilsonQuotient p) (wilsonQuotient p ^ 2) m
  have e2 : (((p - 1).factorial : ℕ) : ℤ) = p * wilsonQuotient p - 1 := by linarith
  have e3 : ((p : ℤ) * wilsonQuotient p - 1) ^ (p - 1) =
      (1 + (p : ℤ) * (-2 * wilsonQuotient p) + (p : ℤ) ^ 2 * wilsonQuotient p ^ 2) ^ m := by
    rw [hm, pow_mul]
    ring
  have hm' : (m : ℤ) * 2 = p - 1 := by
    have : m * 2 = p - 1 := by omega
    have h' : ((m * 2 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by rw [this]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h'
    linarith
  have key : (p : ℤ) * ((∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p) =
      (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) := by
    have h := hB
    rw [hprod, e2, e3, hC] at h
    have : (m : ℤ) * p * (-2 * wilsonQuotient p) = -((m : ℤ) * 2) * p * wilsonQuotient p := by ring
    rw [this, hm'] at h
    linear_combination -h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hX : (∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p =
      (p : ℤ) * (C - B - wilsonQuotient p) := by
    apply mul_left_cancel₀ hp0
    rw [key]
    ring
  have hD : (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1).factorial := by
    rw [← key, mul_sub, hsum, hW]
    ring
  have hpos : 0 ≤ C - B - wilsonQuotient p := by
    have h1 := sum_lower p h7
    have h2 : 0 ≤ (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) := by rw [hD]; linarith
    by_contra hneg
    push Not at hneg
    have h3 : (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  unfold lerchQuotient
  simp only []
  rw [hX, Int.mul_ediv_cancel_left _ hp0, Int.natAbs_of_nonneg hpos, ← hD]
  ring

/-- Strong cubic lower bound: `p ^ 3 < lerchQuotient p` for every prime `p ≥ 7`. -/
theorem cube_lt_lerch {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : p ^ 3 < lerchQuotient p := by
  by_cases h13 : 13 ≤ p
  · have hform := lerch_formula p hp h7
    have hsub : ({p - 2, p - 1} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => by positivity : ∀ k ∈ Finset.range p, k ∉ ({p - 2, p - 1} : Finset ℕ) →
        (0 : ℤ) ≤ (k : ℤ) ^ (p - 1))
    rw [Finset.sum_pair (by omega)] at hsum
    have hfac : ((p - 1).factorial : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ^ (p - 1) := by
      exact_mod_cast Nat.factorial_le_pow (p - 1)
    have hpow6 : ((p - 2 : ℕ) : ℤ) ^ 6 ≤ ((p - 2 : ℕ) : ℤ) ^ (p - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < p - 2) (by omega : 6 ≤ p - 1)
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = d + 13 := ⟨p - 13, by omega⟩
    have hpoly : ((d + 13 : ℕ) : ℤ) ^ 5 + ((d + 13 : ℕ) : ℤ) < ((d + 11 : ℕ) : ℤ) ^ 6 := by
      have hd : (0 : ℤ) ≤ d := Nat.cast_nonneg d
      have hdiff : ((d + 11 : ℕ) : ℤ) ^ 6 - ((d + 13 : ℕ) : ℤ) ^ 5 - ((d + 13 : ℕ) : ℤ) =
          (d : ℤ) ^ 6 + 65 * (d : ℤ) ^ 5 + 1750 * (d : ℤ) ^ 4 + 24930 * (d : ℤ) ^ 3 +
          197645 * (d : ℤ) ^ 2 + 823500 * (d : ℤ) + 1400255 := by
        push_cast; ring
      have h0 : (0 : ℤ) ≤ (d : ℤ) ^ 6 := pow_nonneg hd 6
      have h1 : (0 : ℤ) ≤ (d : ℤ) ^ 5 := pow_nonneg hd 5
      have h2 : (0 : ℤ) ≤ (d : ℤ) ^ 4 := pow_nonneg hd 4
      have h3 : (0 : ℤ) ≤ (d : ℤ) ^ 3 := pow_nonneg hd 3
      have h4 : (0 : ℤ) ≤ (d : ℤ) ^ 2 := pow_nonneg hd 2
      linarith
    have hsub2 : d + 13 - 2 = d + 11 := by omega
    rw [hsub2] at hpow6 hsum
    have hmul : (((d + 13) ^ 3 : ℕ) : ℤ) * ((d + 13 : ℕ) : ℤ) ^ 2 <
        (lerchQuotient (d + 13) : ℤ) * ((d + 13 : ℕ) : ℤ) ^ 2 := by
      have h5 : (((d + 13) ^ 3 : ℕ) : ℤ) * ((d + 13 : ℕ) : ℤ) ^ 2 = ((d + 13 : ℕ) : ℤ) ^ 5 := by
        push_cast; ring
      linarith
    have hp2 : (0 : ℤ) < ((d + 13 : ℕ) : ℤ) ^ 2 := by positivity
    have hlt_int : (((d + 13) ^ 3 : ℕ) : ℤ) < (lerchQuotient (d + 13) : ℤ) :=
      lt_of_mul_lt_mul_right hmul hp2.le
    exact_mod_cast hlt_int
  · have hcases : p = 7 ∨ p = 11 := by
      have : p < 13 := by omega
      interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hp
    rcases hcases with rfl | rfl
    · decide +kernel
    · decide +kernel

/-- Any prime divisor `q ≤ p ^ 3` of `lerchQuotient p` witnesses compositeness. -/
theorem not_prime_of_dvd_of_le_cube {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hle : q ≤ p ^ 3) (hdvd : q ∣ lerchQuotient p) :
    ¬ (lerchQuotient p).Prime := by
  intro hprime
  have hlt : q < lerchQuotient p := lt_of_le_of_lt hle (cube_lt_lerch hp h7)
  rcases (Nat.dvd_prime hprime).mp hdvd with h1 | heq
  · exact hq.ne_one h1
  · omega

/-- In particular, no Lerch prime (`p ∣ lerchQuotient p`) yields a prime Lerch quotient. -/
theorem not_prime_of_self_dvd {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hdvd : p ∣ lerchQuotient p) : ¬ (lerchQuotient p).Prime :=
  not_prime_of_dvd_of_le_cube hp h7 hp (Nat.le_self_pow (by decide : 3 ≠ 0) p) hdvd

/- ## Section 2: Complete small-prime `ZMod q` divisibility dichotomy -/

/-- Exact modular divisibility criterion for any prime `q ≠ p`. -/
theorem lerch_dvd_iff_zmod {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hne : q ≠ p) :
    q ∣ lerchQuotient p ↔
      (∑ k ∈ Finset.range p, (k : ZMod q) ^ (p - 1)) - (p : ZMod q) -
        ((p - 1).factorial : ZMod q) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hcast := congrArg (fun z : ℤ => (z : ZMod q)) (lerch_formula p hp h7)
  push_cast at hcast
  have hp_ne : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdiv
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv)
  have hp2_ne : (p : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  rw [← ZMod.natCast_eq_zero_iff, ← hcast, mul_eq_zero, or_iff_left hp2_ne]

/-- For `q < p`, the factorial term vanishes modulo `q`. -/
theorem lerch_dvd_iff_zmod_of_lt {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) :
    q ∣ lerchQuotient p ↔
      (∑ k ∈ Finset.range p, (k : ZMod q) ^ (p - 1)) = (p : ZMod q) := by
  rw [lerch_dvd_iff_zmod hp h7 hq (by omega)]
  have hfac : ((p - 1).factorial : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hq.pos (by omega))
  rw [hfac, sub_zero, sub_eq_zero]

private lemma sum_range_mul_zmod (q m e : ℕ) :
    ∑ k ∈ Finset.range (q * m), (k : ZMod q) ^ e =
      (m : ZMod q) * ∑ k ∈ Finset.range q, (k : ZMod q) ^ e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hshift : ∑ x ∈ Finset.range q, ((q * m + x : ℕ) : ZMod q) ^ e =
        ∑ x ∈ Finset.range q, (x : ZMod q) ^ e := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      simp
    rw [hshift]
    push_cast
    ring

private lemma sum_range_split_zmod (p q e : ℕ) :
    ∑ k ∈ Finset.range p, (k : ZMod q) ^ e =
      ((p / q : ℕ) : ZMod q) * (∑ k ∈ Finset.range q, (k : ZMod q) ^ e) +
      ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ e := by
  have hp : q * (p / q) + p % q = p := Nat.div_add_mod p q
  conv_lhs => rw [← hp]
  rw [Finset.sum_range_add, sum_range_mul_zmod]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  simp

private lemma sum_range_zmod_eq_univ (q e : ℕ) [NeZero q] :
    ∑ k ∈ Finset.range q, (k : ZMod q) ^ e = ∑ x : ZMod q, x ^ e := by
  refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private lemma full_block_fermat {q e : ℕ} (hq : q.Prime) (he : 0 < e) (hdvd : (q - 1) ∣ e) :
    ∑ k ∈ Finset.range q, (k : ZMod q) ^ e = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := hdvd
  have hsplit : ∑ k ∈ Finset.range q, (k : ZMod q) ^ ((q - 1) * t) =
      ∑ k ∈ Finset.Ico 1 q, (k : ZMod q) ^ ((q - 1) * t) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq.pos]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
  rw [hsplit]
  have h1 : ∀ k ∈ Finset.Ico 1 q, (k : ZMod q) ^ ((q - 1) * t) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow]
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hq1 : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
    have : (q - 1) + 1 = q := Nat.sub_add_cancel hq.pos
    exact_mod_cast (by rw [this, ZMod.natCast_self] : (((q - 1) + 1 : ℕ) : ZMod q) = 0)
  linear_combination hq1

private lemma full_block_non_fermat {q e : ℕ} (hq : q.Prime) (hndvd : ¬ (q - 1) ∣ e) :
    ∑ k ∈ Finset.range q, (k : ZMod q) ^ e = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [sum_range_zmod_eq_univ]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hge_ne : (g : ZMod q) ^ e ≠ 1 := by
    intro h1
    have hu : g ^ e = 1 := by
      apply Units.ext
      simpa using h1
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hord] at hd
    exact hndvd hd
  have hperm : ∑ x : ZMod q, ((g : ZMod q) * x) ^ e = ∑ x : ZMod q, x ^ e :=
    Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod q) g.ne_zero) (fun x : ZMod q => x ^ e)
  have hmul : ((g : ZMod q) ^ e - 1) * ∑ x : ZMod q, x ^ e = 0 := by
    have hfactor : (g : ZMod q) ^ e * ∑ x : ZMod q, x ^ e = ∑ x : ZMod q, x ^ e := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod q, (g : ZMod q) ^ e * x ^ e
          = ∑ x : ZMod q, ((g : ZMod q) * x) ^ e := by
              apply Finset.sum_congr rfl; intro x _; rw [mul_pow]
        _ = ∑ x : ZMod q, x ^ e := hperm
    linear_combination hfactor
  rcases mul_eq_zero.mp hmul with h0 | hsum
  · exact absurd (sub_eq_zero.mp h0) hge_ne
  · exact hsum

/-- Fermat regime (`(q - 1) ∣ (p - 1)`): `q ∣ lerchQuotient p` iff `q ∣ (p / q + 1)`. -/
theorem lerch_dvd_fermat {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) (hdvd : (q - 1) ∣ (p - 1)) :
    q ∣ lerchQuotient p ↔ q ∣ (p / q + 1) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [lerch_dvd_iff_zmod_of_lt hp h7 hq hlt, sum_range_split_zmod,
      full_block_fermat hq (by omega) hdvd]
  have hnd : ¬ q ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h; omega
  have hr_pos : 0 < p % q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : p % q < q := Nat.mod_lt p hq.pos
  obtain ⟨t, ht⟩ := hdvd
  have htail : ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ (p - 1) = ((p % q - 1 : ℕ) : ZMod q) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr_pos]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
    have h1 : ∀ k ∈ Finset.Ico 1 (p % q), (k : ZMod q) ^ (p - 1) = 1 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk0 : (k : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [htail, ← ZMod.natCast_mod p q]
  have hcast_r : ((p % q : ℕ) : ZMod q) = ((p % q - 1 : ℕ) : ZMod q) + 1 := by
    have : p % q = (p % q - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; rfl
  rw [hcast_r, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro heq
    have h0 : -((p / q : ℕ) : ZMod q) - 1 = 0 := by linear_combination heq
    push_cast
    linear_combination -h0
  · intro h0
    push_cast at h0
    linear_combination -h0

/-- Non-Fermat regime (`¬ (q - 1) ∣ (p - 1)`): full blocks vanish, leaving only `k < p % q` with
reduced exponent `(p - 1) % (q - 1)`. -/
theorem lerch_dvd_non_fermat {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) (hndvd : ¬ (q - 1) ∣ (p - 1)) :
    q ∣ lerchQuotient p ↔
      (∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ ((p - 1) % (q - 1))) = ((p % q : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [lerch_dvd_iff_zmod_of_lt hp h7 hq hlt, sum_range_split_zmod,
      full_block_non_fermat hq hndvd, mul_zero, zero_add, ← ZMod.natCast_mod p q]
  have he_pos : 0 < (p - 1) % (q - 1) :=
    Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hcongr : ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ (p - 1) =
      ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ ((p - 1) % (q - 1)) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk0 : (k : ZMod q) = 0
    · rw [hk0, zero_pow (by omega), zero_pow (by omega)]
    · have hdiv : (q - 1) * ((p - 1) / (q - 1)) + (p - 1) % (q - 1) = p - 1 :=
        Nat.div_add_mod (p - 1) (q - 1)
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow, one_mul]
  rw [hcongr]

/- ## Section 3: Shifted-Korselt and squarefreeness obstruction on `(p + 1) / 2` -/

/-- If a prime `q < p` divides `p + 1` and `(q - 1) ∤ (p - 1)`, then `q ∣ lerchQuotient p`. -/
theorem dvd_lerch_of_dvd_succ_of_not_pred_dvd {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) (hdvd_succ : q ∣ p + 1) (hndvd : ¬ (q - 1) ∣ (p - 1)) :
    q ∣ lerchQuotient p := by
  rw [lerch_dvd_iff_zmod_of_lt hp h7 hq hlt, sum_range_split_zmod,
      full_block_non_fermat hq hndvd, mul_zero, zero_add]
  have hmod : p % q = q - 1 := by
    obtain ⟨k, hk⟩ := hdvd_succ
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; omega
    have hq_pos : 0 < q := hq.pos
    have hp_eq : p = q * (k - 1) + (q - 1) := by
      have hqk : q * (k - 1) + q = q * k := by
        calc q * (k - 1) + q = q * ((k - 1) + 1) := by ring
          _ = q * k := by rw [Nat.sub_add_cancel hk_pos]
      omega
    rw [hp_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hfull : ∑ k ∈ Finset.range q, (k : ZMod q) ^ (p - 1) = 0 :=
    full_block_non_fermat hq hndvd
  have hsplit : ∑ k ∈ Finset.range (q - 1), (k : ZMod q) ^ (p - 1) +
      ((q - 1 : ℕ) : ZMod q) ^ (p - 1) = 0 := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hq.pos]
    exact hfull
  have hneg1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have hq1 : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
      have : (q - 1) + 1 = q := Nat.sub_add_cancel hq.pos
      exact_mod_cast (by rw [this, ZMod.natCast_self] : (((q - 1) + 1 : ℕ) : ZMod q) = 0)
    linear_combination hq1
  have heven : Even (p - 1) := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  have hpow1 : ((-1 : ZMod q)) ^ (p - 1) = 1 := Even.neg_one_pow heven
  rw [hmod, ← ZMod.natCast_mod p q, hmod, hneg1]
  rw [hneg1, hpow1] at hsplit
  linear_combination hsplit

/-- If `q ^ 2 ∣ p + 1` for a prime `q` and `p % 4 = 1`, then `q ∣ lerchQuotient p`. -/
theorem dvd_lerch_of_sq_dvd_succ {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hq : q.Prime) (hsq : q ^ 2 ∣ p + 1) : q ∣ lerchQuotient p := by
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := hsq
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hlt : q < p := by
    have hle : q ^ 2 ≤ p + 1 := Nat.le_of_dvd (by omega) hsq
    nlinarith
  by_cases hpred : (q - 1) ∣ (p - 1)
  · rw [lerch_dvd_fermat hp h7 hq hlt hpred]
    obtain ⟨k, hk⟩ := hsq
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; omega
    have hdiv : p / q = q * k - 1 := by
      have hp_eq : p = (q - 1) + q * (q * k - 1) := by
        have hqk : q * (q * k - 1) + q = q * (q * k) := by
          calc q * (q * k - 1) + q = q * ((q * k - 1) + 1) := by ring
            _ = q * (q * k) := by rw [Nat.sub_add_cancel (by nlinarith : 1 ≤ q * k)]
        have : q ^ 2 * k = q * (q * k) := by ring
        omega
      rw [hp_eq, Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt (by omega : q - 1 < q), zero_add]
    rw [hdiv, Nat.sub_add_cancel (by nlinarith : 1 ≤ q * k)]
    exact dvd_mul_right q k
  · exact dvd_lerch_of_dvd_succ_of_not_pred_dvd hp h7 hq hlt
      (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hsq) hpred

/-- Every prime `p ≥ 7` (`p % 4 = 1`) whose Lerch quotient has no prime factor `q < p`
forces `(p + 1) / 2` to be squarefree and satisfy the shifted-Korselt condition
`(q - 1) ∣ (p - 1)` for all prime `q ∣ (p + 1) / 2`. -/
theorem shifted_korselt_and_squarefree {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hnosmall : ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ lerchQuotient p) :
    Squarefree ((p + 1) / 2) ∧
      ∀ q : ℕ, q.Prime → q ∣ (p + 1) / 2 → (q - 1) ∣ (p - 1) := by
  have heven : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
  constructor
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hq2
    have hsq_p1 : q ^ 2 ∣ p + 1 := by
      obtain ⟨t, ht⟩ := hq2
      refine ⟨2 * t, ?_⟩
      have : p + 1 = 2 * ((p + 1) / 2) := by omega
      rw [this, ht]; ring
    have hlt : q < p := by
      have hq_ne2 : q ≠ 2 := by
        intro h2; subst h2; obtain ⟨k, hk⟩ := hsq_p1; omega
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hle : q ^ 2 ≤ p + 1 := Nat.le_of_dvd (by omega) hsq_p1
      nlinarith
    exact hnosmall q hq hlt (dvd_lerch_of_sq_dvd_succ hp h7 h4 hq hsq_p1)
  · intro q hq hqm
    have hqp1 : q ∣ p + 1 := dvd_trans hqm ⟨2, by omega⟩
    have hlt : q < p := by
      have hle : q ≤ (p + 1) / 2 := Nat.le_of_dvd (by omega) hqm
      omega
    by_contra hndvd
    exact hnosmall q hq hlt (dvd_lerch_of_dvd_succ_of_not_pred_dvd hp h7 hq hlt hqp1 hndvd)

/-- Whenever `(p + 1) / 2` is prime (for prime `p ≥ 7`, `p % 4 = 1`), necessarily `p % 12 = 1`. -/
theorem mod12_eq_one_of_half_succ_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hm : ((p + 1) / 2).Prime) : p % 12 = 1 := by
  have hnd3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h; omega
  have hp3 : p % 3 ≠ 2 := by
    intro h2
    have h3m : 3 ∣ (p + 1) / 2 := ⟨(p + 1) / 6, by omega⟩
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hm).mp h3m
    omega
  omega

/- ## Section 4: Explicit residue-class eliminations (`q = 3, 5, 7`) -/

theorem dvd_three_of_mod9 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (h9 : p % 9 = 7 ∨ p % 9 = 8) : 3 ∣ lerchQuotient p := by
  rw [lerch_dvd_fermat hp h7 (by decide : Nat.Prime 3) (by omega) ⟨(p - 1) / 2, by omega⟩]
  exact ⟨p / 9 + 1, by omega⟩

theorem dvd_five_of_mod25 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (h25 : 21 ≤ p % 25) : 5 ∣ lerchQuotient p := by
  rw [lerch_dvd_fermat hp h7 (by decide : Nat.Prime 5) (by omega) ⟨(p - 1) / 4, by omega⟩]
  have hq : p / 5 = 5 * (p / 25) + 4 := by omega
  exact ⟨p / 25 + 1, by omega⟩

theorem dvd_seven_of_mod49 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h12 : p % 12 = 1)
    (h49 : 43 ≤ p % 49) : 7 ∣ lerchQuotient p := by
  have h7lt : 7 < p := by omega
  rw [lerch_dvd_fermat hp h7 (by decide : Nat.Prime 7) h7lt ⟨(p - 1) / 6, by omega⟩]
  have hq : p / 7 = 7 * (p / 49) + 6 := by omega
  exact ⟨p / 49 + 1, by omega⟩

theorem dvd_seven_of_mod12_five {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h12 : p % 12 = 5)
    (hmod7 : p % 7 = 3 ∨ p % 7 = 6) : 7 ∣ lerchQuotient p := by
  have h7lt : 7 < p := by omega
  have hnd : ¬ 6 ∣ (p - 1) := by omega
  rw [lerch_dvd_non_fermat hp h7 (by decide : Nat.Prime 7) h7lt hnd]
  have he : (p - 1) % 6 = 4 := by omega
  rw [he]
  rcases hmod7 with h3 | h6
  · rw [h3]; decide
  · rw [h6]; decide

/- ## Section 5: Certified elimination of all primes `p < 1000` -/

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powModAux m fuel ((b * b) % m) (e / 2)
    else (b * powModAux m fuel ((b * b) % m) (e / 2)) % m

private lemma powModAux_cast (m : ℕ) :
    ∀ fuel b e : ℕ, e < 2 ^ fuel → (powModAux m fuel b e : ZMod m) = (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    intro b e he
    unfold powModAux
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [ih _ _ hlt]
      have hcast : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [hcast, ← pow_mul, show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [ZMod.natCast_mod]
      push_cast
      rw [ih _ _ hlt]
      have hcast : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [hcast, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private def powMod (a e m : ℕ) : ℕ := powModAux m 12 (a % m) e

private lemma powMod_cast (a e m : ℕ) (he : e < 4096) :
    (powMod a e m : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_cast m 12 (a % m) e (by omega), ZMod.natCast_mod]

private def sumPowMod (n e m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => (sumPowMod k e m + powMod k e m) % m

private lemma sumPowMod_cast (e m : ℕ) (he : e < 4096) :
    ∀ n : ℕ, (sumPowMod n e m : ZMod m) = ∑ k ∈ Finset.range n, (k : ZMod m) ^ e := by
  intro n
  induction n with
  | zero => simp [sumPowMod]
  | succ k ih =>
    simp only [sumPowMod, Finset.sum_range_succ]
    rw [ZMod.natCast_mod]
    push_cast
    rw [ih, powMod_cast _ _ _ he]

private def factMod (n m : ℕ) : ℕ :=
  match n with
  | 0 => 1 % m
  | k + 1 => ((k + 1) * factMod k m) % m

private lemma factMod_cast (m : ℕ) :
    ∀ n : ℕ, (factMod n m : ZMod m) = (n.factorial : ZMod m) := by
  intro n
  induction n with
  | zero => simp [factMod]
  | succ k ih =>
    simp only [factMod, Nat.factorial_succ]
    rw [ZMod.natCast_mod]
    push_cast
    rw [ih]

private lemma not_prime_of_witness {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hlt : p < 1000)
    (hq : q.Prime) (hne : q ≠ p) (hle : q ≤ p ^ 3)
    (hmod : sumPowMod p (p - 1) q % q = (p + factMod (p - 1) q) % q) :
    ¬ (lerchQuotient p).Prime := by
  apply not_prime_of_dvd_of_le_cube hp h7 hq hle
  rw [lerch_dvd_iff_zmod hp h7 hq hne]
  have h := congrArg (fun x : ℕ => (x : ZMod q)) hmod
  rw [ZMod.natCast_mod, ZMod.natCast_mod] at h
  push_cast at h
  rw [sumPowMod_cast (p - 1) q (by omega) p, factMod_cast q (p - 1)] at h
  linear_combination h

private lemma not_prime_13 : ¬ (lerchQuotient 13).Prime :=
  not_prime_of_witness (by norm_num) (by decide) (by decide) (by norm_num : Nat.Prime 47)
    (by decide) (by decide) (by decide +kernel)

private lemma not_prime_29 : ¬ (lerchQuotient 29).Prime :=
  not_prime_of_witness (by norm_num) (by decide) (by decide) (by norm_num : Nat.Prime 67)
    (by decide) (by decide) (by decide +kernel)

private lemma not_prime_37 : ¬ (lerchQuotient 37).Prime :=
  not_prime_of_witness (by norm_num) (by decide) (by decide) (by norm_num : Nat.Prime 347)
    (by decide) (by decide) (by decide +kernel)

private lemma not_prime_181 : ¬ (lerchQuotient 181).Prime :=
  not_prime_of_witness (by norm_num) (by decide) (by decide) (by norm_num : Nat.Prime 499)
    (by decide) (by decide) (by decide +kernel)

private lemma not_prime_661 : ¬ (lerchQuotient 661).Prime :=
  not_prime_of_witness (by norm_num) (by decide) (by decide) (by norm_num : Nat.Prime 80953)
    (by decide) (by decide) (by decide +kernel)

private def witnessSmall : ℕ → ℕ
  | 17 => 3 | 41 => 7 | 53 => 3 | 61 => 3 | 73 => 5 | 89 => 3 | 97 => 3 | 101 => 7
  | 109 => 11 | 113 => 19 | 137 => 23 | 149 => 5 | 157 => 13 | 173 => 5 | 193 => 7
  | 197 => 3 | 229 => 23 | 233 => 3 | 241 => 3 | 257 => 43 | 269 => 3 | 277 => 3
  | 281 => 37 | 293 => 7 | 313 => 3 | 317 => 53 | 337 => 7 | 349 => 3 | 353 => 7
  | 373 => 5 | 389 => 13 | 397 => 5 | 401 => 31 | 409 => 23 | 421 => 3 | 433 => 31
  | 449 => 3 | 457 => 3 | 461 => 7 | 509 => 17 | 521 => 3 | 541 => 491 | 557 => 3
  | 569 => 19 | 577 => 17 | 593 => 3 | 601 => 3 | 613 => 11 | 617 => 103 | 641 => 19
  | 653 => 61 | 673 => 3 | 677 => 113 | 701 => 3 | 709 => 3 | 733 => 7 | 757 => 601
  | 761 => 127 | 769 => 11 | 773 => 3 | 797 => 5 | 809 => 3 | 821 => 5 | 829 => 7
  | 853 => 3 | 857 => 7 | 877 => 7 | 881 => 3 | 929 => 23 | 937 => 67 | 941 => 7
  | 953 => 3 | 977 => 59 | 997 => 3
  | _ => 0

private def checkSmall (p q : ℕ) : Bool :=
  decide (2 < q ∧ q < p) && (q.minFac == q) &&
  if (p - 1) % (q - 1) == 0 then
    (p / q + 1) % q == 0
  else
    sumPowMod (p % q) ((p - 1) % (q - 1)) q % q == p % q

private lemma not_prime_of_checkSmall {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hlt : p < 1000)
    (hchk : checkSmall p q = true) : ¬ (lerchQuotient p).Prime := by
  unfold checkSmall at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hq2, hqp⟩, hq_mf⟩, hbranch⟩
  have hq : q.Prime := by
    rw [← hq_mf]
    exact Nat.minFac_prime (by omega)
  have hle : q ≤ p ^ 3 := le_trans hqp.le (Nat.le_self_pow (by decide : 3 ≠ 0) p)
  apply not_prime_of_dvd_of_le_cube hp h7 hq hle
  by_cases hd : (p - 1) % (q - 1) = 0
  · rw [if_pos hd, beq_iff_eq] at hbranch
    exact (lerch_dvd_fermat hp h7 hq hqp (Nat.dvd_of_mod_eq_zero hd)).mpr
      (Nat.dvd_of_mod_eq_zero hbranch)
  · rw [if_neg hd, beq_iff_eq] at hbranch
    have hnd : ¬ (q - 1) ∣ (p - 1) := fun h => hd (Nat.mod_eq_zero_of_dvd h)
    rw [lerch_dvd_non_fermat hp h7 hq hqp hnd]
    have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hbranch
    rw [ZMod.natCast_mod] at hcast
    rw [sumPowMod_cast ((p - 1) % (q - 1)) q (by
      have : (p - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
      omega) (p % q)] at hcast
    exact hcast

private def allSmallOk : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let ok :=
      if decide (7 ≤ n ∧ n % 4 = 1 ∧ n.minFac = n ∧
          n ≠ 13 ∧ n ≠ 29 ∧ n ≠ 37 ∧ n ≠ 181 ∧ n ≠ 661)
      then checkSmall n (witnessSmall n) else true
    ok && allSmallOk n

private lemma allSmallOk_sound :
    ∀ N, allSmallOk N = true →
      ∀ p < N, 7 ≤ p → p % 4 = 1 → p.minFac = p →
        p ≠ 13 → p ≠ 29 → p ≠ 37 → p ≠ 181 → p ≠ 661 →
        checkSmall p (witnessSmall p) = true := by
  intro N
  induction N with
  | zero => intro _ p hp; omega
  | succ N ih =>
    intro hN p hp h7 h4 hmf h13 h29 h37 h181 h661
    unfold allSmallOk at hN
    simp only [Bool.and_eq_true] at hN
    by_cases heq : p = N
    · subst heq
      have hcond : decide (7 ≤ p ∧ p % 4 = 1 ∧ p.minFac = p ∧
          p ≠ 13 ∧ p ≠ 29 ∧ p ≠ 37 ∧ p ≠ 181 ∧ p ≠ 661) = true :=
        decide_eq_true ⟨h7, h4, hmf, h13, h29, h37, h181, h661⟩
      simpa [hcond] using hN.1
    · exact ih hN.2 p (by omega) h7 h4 hmf h13 h29 h37 h181 h661

private lemma allSmallOk_1000 : allSmallOk 1000 = true := by decide +kernel

/-- Complete unconditional elimination of all primes `p < 1000` with `p % 4 = 1`. -/
theorem not_prime_of_lt_1000 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hlt : p < 1000) : ¬ (lerchQuotient p).Prime := by
  by_cases h13 : p = 13
  · subst h13; exact not_prime_13
  by_cases h29 : p = 29
  · subst h29; exact not_prime_29
  by_cases h37 : p = 37
  · subst h37; exact not_prime_37
  by_cases h181 : p = 181
  · subst h181; exact not_prime_181
  by_cases h661 : p = 661
  · subst h661; exact not_prime_661
  exact not_prime_of_checkSmall hp h7 hlt
    (allSmallOk_sound 1000 allSmallOk_1000 p hlt h7 h4 hp.minFac_eq h13 h29 h37 h181 h661)

/- ## Section 6: Orthogonal reduction hypotheses and main assembly -/

/-- Cunningham-chain branch (`(p + 1) / 2` prime, hence `p % 12 = 1`), `1000 ≤ p`,
evading all small-prime divisibility obstructions `q ≤ p` and explicit mod 9, 25, 49 obstructions. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 ≤ p → p % 12 = 1 → ((p + 1) / 2).Prime →
    p % 9 ≠ 7 → p % 25 < 21 → p % 49 < 43 →
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) →
    ¬ (lerchQuotient p).Prime

/-- Composite shifted-Korselt branch (`(p + 1) / 2` composite, odd, squarefree, with
`(q - 1) ∣ (p - 1)` for every prime `q ∣ (p + 1) / 2`), `1000 ≤ p`, evading all small-prime
divisibility obstructions `q ≤ p` and explicit mod 9, 25 obstructions. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 ≤ p → p % 4 = 1 →
    ¬ ((p + 1) / 2).Prime → Squarefree ((p + 1) / 2) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 1) / 2 → (q - 1) ∣ (p - 1)) →
    p % 9 ≠ 7 → p % 9 ≠ 8 → p % 25 < 21 →
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) →
    ¬ (lerchQuotient p).Prime

theorem main : H1 → H2 → OMA.R_OeisA197630_conjecture_R2.H3 := by
  intro h1 h2 p hp h7 h4
  by_cases hlt : p < 1000
  · exact not_prime_of_lt_1000 hp h7 h4 hlt
  have hge : 1000 ≤ p := by omega
  by_cases hsmall : ∃ q : ℕ, q.Prime ∧ q ≤ p ∧ q ∣ lerchQuotient p
  · obtain ⟨q, hq, hqp, hdvd⟩ := hsmall
    exact not_prime_of_dvd_of_le_cube hp h7 hq
      (le_trans hqp (Nat.le_self_pow (by decide : 3 ≠ 0) p)) hdvd
  have hnosmall_le : ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p := by
    intro q hq hqp hdvd
    exact hsmall ⟨q, hq, hqp, hdvd⟩
  have hnosmall_lt : ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ lerchQuotient p :=
    fun q hq hqp => hnosmall_le q hq hqp.le
  have h9_7 : p % 9 ≠ 7 := fun h =>
    hnosmall_lt 3 (by decide) (by omega) (dvd_three_of_mod9 hp h7 h4 (Or.inl h))
  have h9_8 : p % 9 ≠ 8 := fun h =>
    hnosmall_lt 3 (by decide) (by omega) (dvd_three_of_mod9 hp h7 h4 (Or.inr h))
  have h25 : p % 25 < 21 := by
    by_contra hc
    exact hnosmall_lt 5 (by decide) (by omega) (dvd_five_of_mod25 hp h7 h4 (by omega))
  by_cases hm : ((p + 1) / 2).Prime
  · have h12 : p % 12 = 1 := mod12_eq_one_of_half_succ_prime hp h7 h4 hm
    have h49 : p % 49 < 43 := by
      by_contra hc
      exact hnosmall_lt 7 (by decide) (by omega) (dvd_seven_of_mod49 hp h7 h12 (by omega))
    exact h1 p hp hge h12 hm h9_7 h25 h49 hnosmall_le
  · obtain ⟨hsq, hkorselt⟩ := shifted_korselt_and_squarefree hp h7 h4 hnosmall_lt
    exact h2 p hp hge h4 hm hsq hkorselt h9_7 h9_8 h25 hnosmall_le

end OMA.R_OeisA197630_conjecture_R2_H3_R1
