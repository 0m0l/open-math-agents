import OMAStatements.S_mo_495992
import Mathlib

namespace OMA_H_O
open OMA.S_mo_495992

lemma dup (s : ℂ) : gammaR s * gammaR (s + 1) = gammaC s :=
  (Complex.Gammaℝ_mul_Gammaℝ_add_one s).trans (by simp [gammaC, Complex.Gammaℂ_def])

lemma rec1 (z : ℂ) (hz : ∀ j : ℕ, z ≠ -(j : ℂ)) (n : ℕ) :
    Complex.Gamma (z + n) = (∏ j ∈ Finset.range n, (z + (j : ℂ))) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one _ fun h => hz n (eq_neg_of_add_eq_zero_left h), ih]
    ring

end OMA_H_O

open OMA_H_O OMA.S_mo_495992 in
theorem OMA.solution : type_of% @OMA.S_mo_495992.main := by
  refine ⟨dup, ?_, ?_, ?_, ?_, ?_⟩
  · intro k s
    rw [asaiGamma, mul_assoc, dup, gammaC, gammaC, show -(s + (k - 1 : ℂ)) = 1 - k + -s by ring,
      show -2 * s = -s + -s by ring, Complex.cpow_add _ _ (by simp [Real.pi_ne_zero]),
      Complex.cpow_add _ _ (by simp [Real.pi_ne_zero])]
    ring_nf
  · intro k l hk hl s
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one, zero_add, asaiRankinGamma]
    rw [show -((k : ℝ) - 1) + (l - 1) / 2 = -((2 * k - l - 1) / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (l - 1) / 2), abs_of_nonneg (by linarith)]
    push_cast
    ring_nf
  · intro k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨fun s => ?_, fun s hs => ?_, ?_⟩
    · rw [asaiRankinGamma, abs_of_nonneg (by linarith)]
      push_cast
      ring_nf
    · rw [← rec1 _ hs, Nat.cast_pred (by omega)]
      ring_nf
    · rintro ⟨c, hc⟩
      have h := hc (((k : ℂ) - 1) / 2) (by simp; linarith)
      simp only [opGuessGamma, trueRankinGamma, sub_self, Complex.Gamma_zero, mul_zero] at h
      exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
        (pow_ne_zero 3 (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))) h.symm
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold condAs condG condAsaiG
    push_cast
    and_intros <;> (first | rw [← sub_nonneg] | rw [← sub_pos]) <;> ring_nf <;> positivity
  · intro a1 b1 a2 b2 a b X h1 h2 h3 hX
    rw [eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2,
      eq_inv_of_mul_eq_one_right h3]
    unfold eulerPoly8
    field_simp [left_ne_zero_of_mul_eq_one h1, left_ne_zero_of_mul_eq_one h2,
      left_ne_zero_of_mul_eq_one h3]
    ring
