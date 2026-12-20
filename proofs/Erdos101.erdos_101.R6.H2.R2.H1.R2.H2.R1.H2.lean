import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1
import Mathlib

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1.H2 := by
  intro s c hc
  let F : MvPolynomial (Fin 2) ℝ :=
    ∑ j : Fin s × Fin s, C (c j) * (X 0 ^ j.1.val * X 1 ^ j.2.val)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF0
    apply hc
    funext j0
    have hcoeff := congrArg
      (fun P => P.coeff (Finsupp.single 0 j0.1.val + Finsupp.single 1 j0.2.val)) hF0
    simp only [F, coeff_zero, coeff_sum, coeff_C_mul] at hcoeff
    have hmon : ∀ j : Fin s × Fin s,
        (X (0 : Fin 2) ^ j.1.val * X (1 : Fin 2) ^ j.2.val : MvPolynomial (Fin 2) ℝ) =
        monomial (Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val) 1 := by
      intro j
      simp [X_pow_eq_monomial, monomial_mul]
    simp only [hmon, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single j0] at hcoeff
    · simpa using hcoeff
    · intro j _ hne
      have hneq : Finsupp.single (0 : Fin 2) j.1.val + Finsupp.single 1 j.2.val ≠
          Finsupp.single (0 : Fin 2) j0.1.val + Finsupp.single 1 j0.2.val := by
        intro heq
        apply hne
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h0 h1
        exact Prod.ext (Fin.ext h0) (Fin.ext h1)
      simp [hneq]
    · intro h; exact (h (Finset.mem_univ j0)).elim
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
    calc (C (c j) * (X (0 : Fin 2) ^ j.1.val * X (1 : Fin 2) ^ j.2.val)).totalDegree
      _ ≤ (C (c j)).totalDegree + (X (0 : Fin 2) ^ j.1.val * X (1 : Fin 2) ^ j.2.val).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 0 + ((X (0 : Fin 2) ^ j.1.val).totalDegree + (X (1 : Fin 2) ^ j.2.val).totalDegree) := by
          rw [totalDegree_C]
          exact Nat.add_le_add_left (totalDegree_mul _ _) 0
      _ ≤ j.1.val + j.2.val := by
          have h1 : (X (0 : Fin 2) ^ j.1.val : MvPolynomial (Fin 2) ℝ).totalDegree ≤ j.1.val := by
            simpa using totalDegree_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) j.1.val
          have h2 : (X (1 : Fin 2) ^ j.2.val : MvPolynomial (Fin 2) ℝ).totalDegree ≤ j.2.val := by
            simpa using totalDegree_pow (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) j.2.val
          omega
      _ ≤ 2 * s := by omega
  · intro x
    simp [F, map_sum, map_mul, map_pow]
