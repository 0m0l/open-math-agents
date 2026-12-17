import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1
import Mathlib

-- Step Erdos1029.erdos_1029.R2.H1.R1.H2.R1.H1: (1) choose(M, k) <= (e M / k)^k for k >= 1;
-- (2) if every k-subset has monochromatic weight at most p W and choose(M, k) p <= B, then the
-- total monochromatic weight over all k-subsets is at most B W (W the total weight, W > 0).

/-!
(1) choose(M, k) <= M^k / k! and k^k / k! <= e^k (one term of the exponential series), so
1 / k! <= (e / k)^k. (2) The sum over the choose(M, k) subsets of size k of a quantity bounded by
p W is at most choose(M, k) p W <= B W.
-/

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1.H1
  refine ⟨?_, ?_⟩
  · intro M k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    have h1 : ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k M
    have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k := Real.pow_div_factorial_le_exp k hk0.le k
    have h3 : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / k) ^ k := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hf (pow_pos hk0 k)]
      rw [div_le_iff₀ hf] at h2
      linarith
    calc ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by
          rw [mul_one_div]; exact h1
      _ ≤ (M : ℝ) ^ k * (Real.exp 1 / k) ^ k := by gcongr
      _ = (Real.exp 1 * (M : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
  · intro M k T g w p B _ hW hS hB
    calc _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin M)).powersetCard k, p * (∑ ω, w ω) :=
          Finset.sum_le_sum hS
      _ = ((M.choose k : ℕ) : ℝ) * p * (∑ ω, w ω) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
      _ ≤ B * (∑ ω, w ω) := by gcongr
