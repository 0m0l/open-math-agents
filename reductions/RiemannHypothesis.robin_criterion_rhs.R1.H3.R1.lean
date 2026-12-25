import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1
import Mathlib

/-!
# Eliminating the Four-Prime Stratum (`ω(m) = 4`) in Robin's Colossally Abundant Core

Peels the entire `m.primeFactors.card = 4` stratum off Robin's extremal-integer theorem,
advancing the colossally abundant prime-support threshold from `4 ≤ m.primeFactors.card`
to `5 ≤ m.primeFactors.card`:
* `H1`: finite four-prime band `5040 < m < 131072` with `m.primeFactors.card = 4` (unconditional).
* `H2`: colossally abundant extremal bound for `5 ≤ m.primeFactors.card`.

Inside `main`, we prove unconditionally that every integer `m ≥ 131072` with `m.primeFactors.card = 4`
satisfies `(σ 1 m : ℝ) ≤ (35 / 8) * m < exp eulerMascheroniConstant * m * log (log m)` via
symmetric-difference comparison of `m.primeFactors` against `{2, 3, 5, 7}`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1

open Real Finset
open scoped ArithmeticFunction.sigma

/-- Unconditional Robin inequality on the finite four-prime band `5040 < m < 131072`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → m < 131072 → m.primeFactors.card = 4 →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

/-- Colossally abundant extremal-integer bound for support `5 ≤ m.primeFactors.card`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5040 < m → 5 ≤ m.primeFactors.card →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

section Helpers

private lemma exp_rat_lt {k d : ℕ} {x : ℝ} (hd : d ≠ 0) (hx : 0 ≤ x)
    (test : (2.7183 : ℝ) ^ k < x ^ d) : exp ((k : ℝ) / d) < x := by
  by_contra! h
  have hpow := pow_le_pow_left₀ hx h d
  rw [← exp_nat_mul] at hpow
  have ident : (d : ℝ) * ((k : ℝ) / d) = k := by field_simp
  rw [ident, show exp (k : ℝ) = exp 1 ^ k by simp] at hpow
  have he : exp 1 ≤ 2.7183 := by linarith [exp_one_lt_d9]
  exact (not_lt_of_ge (hpow.trans (pow_le_pow_left₀ (exp_pos _).le he k))) test

private lemma exp_gamma_gt : (3551 : ℝ) / 2000 < exp eulerMascheroniConstant := by
  have hr : ((29 : ℚ) / 5) < harmonic 185 := by decide +kernel
  have hrR' : (((29 : ℚ) / 5 : ℚ) : ℝ) < (harmonic 185 : ℝ) := Rat.cast_lt.mpr hr
  have hrR : (29 : ℝ) / 5 < (harmonic 185 : ℝ) := by push_cast at hrR'; exact hrR'
  have hγ : (harmonic 185 : ℝ) - log 186 < eulerMascheroniConstant := by
    simpa only [eulerMascheroniSeq, Nat.cast_ofNat, show (185 : ℝ) + 1 = 186 by norm_num]
      using eulerMascheroniSeq_lt_eulerMascheroniConstant 185
  have he := exp_lt_exp.mpr ((sub_lt_sub_right hrR (log 186)).trans hγ)
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 186)] at he
  have hpow : (3551 / 2000 * 186 : ℝ) ^ 5 < (2.71828 : ℝ) ^ 29 := by norm_num
  have he1 : (2.71828 : ℝ) ^ 29 ≤ (exp 1) ^ 29 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 29
  have hexp29 : (exp ((29 : ℝ) / 5)) ^ 5 = (exp 1) ^ 29 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    congr 1
    norm_num
  have hlt5 : (3551 / 2000 * 186 : ℝ) ^ 5 < (exp ((29 : ℝ) / 5)) ^ 5 := by
    linarith
  have hbase : (3551 / 2000 * 186 : ℝ) < exp ((29 : ℝ) / 5) := by
    by_contra! hle
    have hp := pow_le_pow_left₀ (exp_pos _).le hle 5
    linarith
  linarith

private lemma prime_ge_eleven_of_not_mem_small {p : ℕ} (hp : p.Prime)
    (hout : p ∉ ({2, 3, 5, 7} : Finset ℕ)) : 11 ≤ p := by
  by_contra! hlt
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact hout (by decide)
  · exact hout (by decide)
  · exact absurd hp (by decide)
  · exact hout (by decide)
  · exact absurd hp (by decide)
  · exact hout (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private lemma prod_four_primes_le {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime)
    (hcard : S.card = 4) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (35 : ℝ) / 8 := by
  set B : Finset ℕ := {2, 3, 5, 7}
  set f : ℕ → ℝ := fun p => (p : ℝ) / ((p : ℝ) - 1)
  have hBcard : B.card = 4 := by decide
  have hc1 : (S \ B).card + (S ∩ B).card = S.card := Finset.card_sdiff_add_card_inter S B
  have hc2 : (B \ S).card + (B ∩ S).card = B.card := Finset.card_sdiff_add_card_inter B S
  have hcomm : S ∩ B = B ∩ S := Finset.inter_comm S B
  have hrcard : (S \ B).card = (B \ S).card := by
    rw [hcomm] at hc1
    omega
  have hsdiff_upper : ∏ p ∈ S \ B, f p ≤ (11 / 10 : ℝ) ^ (S \ B).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_sdiff.mp hp).1).two_le
      exact div_nonneg (by linarith) (by linarith)
    · intro p hp
      obtain ⟨hpS, hpB⟩ := Finset.mem_sdiff.mp hp
      have hp11 : (11 : ℝ) ≤ p := by exact_mod_cast prime_ge_eleven_of_not_mem_small (hprime p hpS) hpB
      dsimp [f]
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hsdiff_lower : (7 / 6 : ℝ) ^ (B \ S).card ≤ ∏ q ∈ B \ S, f q := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
    intro q hq
    have hqB : q ∈ B := (Finset.mem_sdiff.mp hq).1
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hqB
    rcases hqB with rfl | rfl | rfl | rfl <;> norm_num [f]
  have hpow_step : (11 / 10 : ℝ) ^ (S \ B).card ≤ (7 / 6 : ℝ) ^ (B \ S).card := by
    rw [hrcard]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hinter_nonneg : 0 ≤ ∏ p ∈ S ∩ B, f p := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_inter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hs_eq : S \ (S ∩ B) = S \ B := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hb_eq : B \ (B ∩ S) = B \ S := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hS_split : (∏ p ∈ S \ B, f p) * (∏ p ∈ S ∩ B, f p) = ∏ p ∈ S, f p := by
    have h := Finset.prod_sdiff (f := f) (Finset.inter_subset_left (s₁ := S) (s₂ := B))
    rwa [hs_eq] at h
  have hB_split : (∏ q ∈ B \ S, f q) * (∏ q ∈ B ∩ S, f q) = ∏ q ∈ B, f q := by
    have h := Finset.prod_sdiff (f := f) (Finset.inter_subset_left (s₁ := B) (s₂ := S))
    rwa [hb_eq] at h
  have hB_val : ∏ q ∈ B, f q = (35 : ℝ) / 8 := by norm_num [B, f]
  calc ∏ p ∈ S, f p
      = (∏ p ∈ S \ B, f p) * (∏ p ∈ S ∩ B, f p) := hS_split.symm
    _ ≤ (∏ q ∈ B \ S, f q) * (∏ p ∈ S ∩ B, f p) :=
        mul_le_mul_of_nonneg_right (hsdiff_upper.trans (hpow_step.trans hsdiff_lower)) hinter_nonneg
    _ = (∏ q ∈ B \ S, f q) * (∏ q ∈ B ∩ S, f q) := by rw [hcomm]
    _ = ∏ q ∈ B, f q := hB_split
    _ = (35 : ℝ) / 8 := hB_val

private lemma sigma_le_mul_prime_prod {m : ℕ} (hm : m ≠ 0) :
    (σ 1 m : ℝ) ≤ (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hs : σ 1 m = ∏ p ∈ m.primeFactors, (∑ i ∈ Finset.range (m.factorization p + 1), p ^ i) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm]
  have hsR : (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors, (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := by
    rw [hs]
    push_cast
    rfl
  have hm_eq : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
    have hnat : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      (Nat.prod_primeFactors_pow_factorization hm).symm
    exact_mod_cast hnat
  calc (σ 1 m : ℝ)
      = ∏ p ∈ m.primeFactors, (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := hsR
    _ ≤ ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p * ((p : ℝ) / ((p : ℝ) - 1))) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro p _
          positivity
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
          linarith
    _ = (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) *
          (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) := Finset.prod_mul_distrib
    _ = (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by rw [hm_eq]

private lemma robin_four_primes_large {m : ℕ} (hm : 131072 ≤ m) (hcard : m.primeFactors.card = 4) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m) := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsig : (σ 1 m : ℝ) ≤ (m : ℝ) * ((35 : ℝ) / 8) := by
    have h1 := sigma_le_mul_prime_prod hm0
    have h2 := prod_four_primes_le (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hmpos.le)
  have he1 : exp ((106 : ℝ) / 9) < (131072 : ℝ) :=
    exp_rat_lt (k := 106) (d := 9) (by decide) (by norm_num) (by norm_num)
  have he2 : exp ((69 : ℝ) / 28) < (106 : ℝ) / 9 :=
    exp_rat_lt (k := 69) (d := 28) (by decide) (by norm_num) (by norm_num)
  have hmR : (131072 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : (106 : ℝ) / 9 < log (m : ℝ) :=
    (lt_log_iff_exp_lt hmpos).mpr (he1.trans_le hmR)
  have hll : (69 : ℝ) / 28 < log (log (m : ℝ)) :=
    (lt_log_iff_exp_lt (by linarith)).mpr (he2.trans hlog)
  have hprod : (35 : ℝ) / 8 < exp eulerMascheroniConstant * log (log (m : ℝ)) := by
    have hg := exp_gamma_gt
    nlinarith
  calc (σ 1 m : ℝ)
      ≤ (m : ℝ) * ((35 : ℝ) / 8) := hsig
    _ < (m : ℝ) * (exp eulerMascheroniConstant * log (log (m : ℝ))) :=
        mul_lt_mul_of_pos_left hprod hmpos
    _ = exp eulerMascheroniConstant * m * log (log m) := by ring

end Helpers

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1.H3 := by
  intro h1 h2 m hm hcard hextr
  by_cases h5 : 5 ≤ m.primeFactors.card
  · exact h2 m hm h5 hextr
  · have h4 : m.primeFactors.card = 4 := by omega
    by_cases hlt : m < 131072
    · exact h1 m hm hlt h4
    · exact robin_four_primes_large (by omega) h4

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1
