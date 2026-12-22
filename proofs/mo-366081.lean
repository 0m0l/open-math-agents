import OMAStatements.S_mo_366081
import Mathlib

open Polynomial OMA.S_mo_366081 in
theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have hdeg : (legendre n).natDegree ≤ n := by
    unfold legendre
    refine (natDegree_comp_le).trans ?_
    have h1 : ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n :=
      (natDegree_map_le).trans (by rw [natDegree_shiftedLegendre])
    have h2 : ((1 - X) * C (1 / 2 : ℝ)).natDegree ≤ 1 := by
      refine (natDegree_mul_le).trans ?_
      have : (1 - X : ℝ[X]).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans ?_
        simp
      have h3 : (C (1 / 2 : ℝ)).natDegree = 0 := natDegree_C _
      omega
    calc _ ≤ n * 1 := Nat.mul_le_mul h1 h2
      _ = n := mul_one n
  have hz : (derivative^[m]) (legendre n) = 0 :=
    iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hnm)
  have hf : ∀ θ : ℝ, ferrers m n (Real.cos θ) = 0 := by
    intro θ
    simp [ferrers, hz]
  simp [hf]
