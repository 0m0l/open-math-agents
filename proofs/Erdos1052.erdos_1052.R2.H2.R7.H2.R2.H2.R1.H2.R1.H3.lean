import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R7.H2.R2.H2.R1.H2.R1.H3: write p + 1 = 2^(v_2(p+1)) * ordCompl[2] (p+1),
-- so A * prod (1 + 1/p) = A * 2^s * prod ordCompl[2] (p+1) / prod p = d * 2^s with s = sum of v_2(p+1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1.H3 := by
  show ∀ (A d : ℕ) (T : Finset ℕ), (∀ p ∈ T, 0 < p) →
    A * (∏ p ∈ T, ordCompl[2] (p+1)) = d * ∏ p ∈ T, p →
    ∃ s : ℕ, (A : ℚ) * (∏ p ∈ T, (1 + 1 / (p : ℚ))) = d * 2^s
  intro A d T hT heq
  refine ⟨∑ p ∈ T, (p+1).factorization 2, ?_⟩
  set s := ∑ p ∈ T, (p+1).factorization 2 with hs
  set Q : ℚ := ∏ p ∈ T, ((ordCompl[2] (p+1) : ℕ) : ℚ) with hQ
  set P : ℚ := ∏ p ∈ T, (p : ℚ) with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hT p hp).ne'
  have e1 : ∏ p ∈ T, (1 + 1 / (p : ℚ)) = (∏ p ∈ T, ((p : ℚ) + 1)) / P := by
    rw [hPdef, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hT p hp).ne'
    rw [add_div, div_self hp0]
  have e2 : ∏ p ∈ T, ((p : ℚ) + 1) = (2 : ℚ) ^ s * Q := by
    rw [hs, hQ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have h := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    exact_mod_cast h.symm
  have hcast : (A : ℚ) * Q = d * P := by
    rw [hQ, hPdef, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul, heq]
  rw [e1, e2]
  calc (A : ℚ) * ((2 : ℚ) ^ s * Q / P) = ((A : ℚ) * Q) * 2 ^ s / P := by ring
    _ = ((d : ℚ) * P) * 2 ^ s / P := by rw [hcast]
    _ = ((d : ℚ) * 2 ^ s) * P / P := by ring
    _ = (d : ℚ) * 2 ^ s := mul_div_cancel_right₀ _ hP
