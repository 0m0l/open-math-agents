import OMAReductions.R_mse_5049175_R2_H2_R1

-- Step mse-5049175.R2.H2.R1.H1: hypothesis H1 of reduction mse-5049175.R2.H2.R1

-- Original proof in #336667.
-- Perplexity Fable 5.2 High shortened the existing argument.
-- Independently checked for submission by Codex GPT-6.3 Astra.

/-! For odd `n ≥ 3` the Faulhaber polynomial has roots of multiplicity at least two
at `0` and `-1`, so `f 3` divides it.
Degree and leading coefficient of the cofactor follow from those of `f n`. The leading coefficient
of `f n` is read off from Mathlib's shift identity `bernoulli_comp_one_add_X`, and the symmetry
from `bernoulli_eval_one_sub`. -/

namespace OMA.FaulhaberCubicCofactor

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2

lemma e0 {n : ℕ} (hn : 1 ≤ n) : (f n).eval 0 = 0 := by
  simp [f, bernoulli_eq_bernoulli'_of_ne_one (show n + 1 ≠ 1 by omega)]

lemma e1 (n : ℕ) : (f n).eval (-1) = 0 := by simp [f]

lemma d (n : ℕ) (a : ℚ) :
    (derivative (f n)).eval a = (Polynomial.bernoulli n).eval (a + 1) := by
  simp [f, derivative_comp, Polynomial.derivative_bernoulli_add_one, mul_comp]
  field_simp

lemma sq {p : ℚ[X]} {a : ℚ} (h0 : p.eval a = 0) (h1 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot p a from h0)
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot q a by simpa using h1)
  exact ⟨r, by ring⟩

lemma lc (n : ℕ) : (f n).leadingCoeff = 1 / ((n : ℚ) + 1) := by
  rw [leadingCoeff, degree_formula, f, add_comm X, Polynomial.bernoulli_comp_one_add_X]
  simp [Polynomial.coeff_bernoulli, coeff_mul_X_pow', coeff_natCast_ite, coeff_one]

lemma sym {n : ℕ} (ho : Odd n) : (f n).comp (-X - 1) = f n := by
  apply Polynomial.funext
  intro x
  have h := Polynomial.bernoulli_eval_one_sub (n + 1) (x + 1)
  rw [ho.add_one.neg_one_pow, one_mul] at h
  simp only [f, eval_comp, eval_smul, eval_sub, eval_add, eval_neg, eval_X, eval_one, eval_C]
  rw [show -x - 1 + 1 = 1 - (x + 1) by ring, h]

end OMA.FaulhaberCubicCofactor

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2 OMA.FaulhaberCubicCofactor in
theorem OMA.solution : OMA.R_mse_5049175_R2_H2_R1.H1 := by
  intro n hn ho
  have h3 : f 3 = C (1 / 4 : ℚ) * ((X - C 0) ^ 2 * (X - C (-1)) ^ 2) := by
    rw [form_3]
    simp
    ring
  obtain ⟨g, hg⟩ : f 3 ∣ f n := by
    rw [h3]
    exact (isUnit_C.2 (by norm_num : (1 / 4 : ℚ) ≠ 0).isUnit).mul_left_dvd.2
      (IsCoprime.mul_dvd
        (isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : ℚ) - -1 ≠ 0).isUnit).pow
        (sq (e0 (by omega)) (by simp [d, bernoulli'_eq_zero_of_odd ho (by omega)]))
        (sq (e1 n) (by simp [d, bernoulli_eq_zero_of_odd ho (by omega)])))
  have hn0 : f n ≠ 0 := fun h => by simpa [h] using value_one (degree := n) (by omega)
  have h30 : f 3 ≠ 0 := left_ne_zero_of_mul (hg ▸ hn0)
  refine ⟨g, hg, ?_, ?_, mul_left_cancel₀ h30 ?_⟩
  · have h := natDegree_mul h30 (right_ne_zero_of_mul (hg ▸ hn0))
    rw [← hg, degree_formula, degree_formula] at h
    omega
  · have h := congrArg leadingCoeff hg
    rw [leadingCoeff_mul, lc, lc, show ((3 : ℕ) : ℚ) + 1 = 4 by norm_num] at h
    linear_combination (-4 : ℚ) * h
  · have h := sym ho
    rw [hg, mul_comp, sym (by decide : Odd 3)] at h
    exact h
