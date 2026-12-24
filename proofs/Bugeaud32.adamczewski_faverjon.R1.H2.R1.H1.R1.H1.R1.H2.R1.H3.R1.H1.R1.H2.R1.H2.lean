import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2

private lemma power_comp_ne_zero (P : Polynomial ℚ) (h : P ≠ 0) (e : ℕ) (he : e ≠ 0) :
    P.comp (X ^ e) ≠ 0 := by
  have hdegree : (X ^ e : Polynomial ℚ).natDegree ≠ 0 := by simpa using he
  have hc := Polynomial.leadingCoeff_comp (p := P) (q := X ^ e) hdegree
  rw [show (X ^ e : Polynomial ℚ).leadingCoeff = 1 from (monic_X.pow e).leadingCoeff,
    one_pow, mul_one] at hc
  intro hz
  rw [hz, leadingCoeff_zero] at hc
  exact h (leadingCoeff_eq_zero.mp hc.symm)

private lemma aeval_power_comp (P : Polynomial ℚ) (z : ℝ) (e : ℕ) :
    aeval z (P.comp (X ^ e)) = aeval (z ^ e) P := by
  rw [Polynomial.aeval_comp, map_pow, aeval_X]

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2

open OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro q F m hq ⟨P, hP, hPsum⟩
  have hq0 : q ≠ 0 := by omega
  cases m with
  | zero =>
    intro N
    refine ⟨P 0, fun j => j.elim0, hP, ?_⟩
    intro z hz
    simpa using hPsum z hz
  | succ m =>
    intro N
    induction N with
    | zero =>
      refine ⟨P 0, fun j => P j.succ, hP, ?_⟩
      intro z hz
      simpa [Fin.sum_univ_succ] using hPsum z hz
    | succ N ih =>
      obtain ⟨D, C, hD, hC⟩ := ih
      let Q : Fin (m + 2) → Polynomial ℚ := fun j => (P j).comp (X ^ (q ^ (N + 1)))
      let Cshift : Fin (m + 1) → Polynomial ℚ :=
        Fin.snoc (fun j : Fin m => C j.succ) 0
      refine ⟨Q 0 * D, fun j => Q 0 * Cshift j - C 0 * Q j.succ,
        mul_ne_zero (power_comp_ne_zero _ hP _ (pow_ne_zero _ hq0)) hD, ?_⟩
      intro z hz
      let y : ℕ → ℝ := fun i => F (z ^ (q ^ i))
      have hshift : ∀ j : Fin m, N + (j.succ : ℕ) + 1 = N + 1 + (j.castSucc : ℕ) + 1 := by
        intro j
        simp [Fin.val_succ]
        omega
      have hcast :
          (∑ j : Fin (m + 1), aeval z (Cshift j) * y (N + 1 + j.val + 1)) =
            ∑ j : Fin m, aeval z (C j.succ) * y (N + j.succ.val + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Cshift, Fin.snoc_last, map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.snoc_castSucc, hshift]
      have e1 :
          aeval z D * F z + (aeval z (C 0) * y (N + 1) +
            ∑ j : Fin (m + 1), aeval z (Cshift j) * y (N + 1 + j.val + 1)) = 0 := by
        rw [hcast]
        have e := hC z hz
        rw [Fin.sum_univ_succ] at e
        simpa only [Fin.val_zero, Nat.add_zero, y] using e
      have hzpow : |z ^ (q ^ (N + 1))| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) hz (pow_ne_zero _ hq0)
      have e2 :
          aeval z (Q 0) * y (N + 1) +
            ∑ j : Fin (m + 1), aeval z (Q j.succ) * y (N + 1 + j.val + 1) = 0 := by
        have e := hPsum _ hzpow
        rw [Fin.sum_univ_succ] at e
        simp only [Fin.val_zero, pow_zero, pow_one] at e
        simp [Q, y, aeval_power_comp, Fin.val_succ, ← pow_mul, ← pow_add, Nat.add_assoc] at e ⊢
        exact e
      change aeval z (Q 0 * D) * F z +
        ∑ j : Fin (m + 1), aeval z (Q 0 * Cshift j - C 0 * Q j.succ) *
          y (N + 1 + j.val + 1) = 0
      simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination aeval z (Q 0) * e1 - aeval z (C 0) * e2
