import OMAStatements.S_mo_352808
import Mathlib
open Matrix OMA.S_mo_352808 in
theorem OMA.solution : type_of% @OMA.S_mo_352808.main := by
  intro m hm h h0
  set C := cartan m h with hC
  let S : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun k j => if j ≤ k then 1 else 0
  let U : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun j t => if j ≤ t then (h (t.val - j.val) : ℚ) else 0
  have hSU : C = S * U := by
    ext k t
    simp only [hC, cartan, Matrix.mul_apply, S, U, Matrix.of_apply]
    have e1 : ∀ j : Fin m, (if j ≤ k then (1 : ℚ) else 0) *
        (if j ≤ t then (h (t.val - j.val) : ℚ) else 0) =
        if j.val ≤ min k.val t.val then (h (t.val - j.val) : ℚ) else 0 := by
      intro j
      simp only [Fin.le_def, le_min_iff]
      split_ifs <;> first | ring1 | (exfalso; omega) | simp_all
    rw [Finset.sum_congr rfl (fun j _ => e1 j),
      Fin.sum_univ_eq_sum_range (fun j => if j ≤ min k.val t.val then (h (t.val - j) : ℚ) else 0) m,
      ← Finset.sum_filter]
    have hf : (Finset.range m).filter (fun j => j ≤ min k.val t.val) =
        Finset.range (min k.val t.val + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.sum_Ico_eq_sum_range]
    have hlen : t.val + 1 - (t.val - k.val) = min k.val t.val + 1 := by omega
    rw [hlen, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    congr 2
    omega
  have hS : S.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular S (fun i j hij => ?_)]
    · simp [S, Matrix.of_apply]
    · simp only [S, Matrix.of_apply]
      rw [if_neg]
      exact not_le.2 hij
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => ?_)]
    · simp [U, h0, Matrix.of_apply]
    · simp only [U, Matrix.of_apply]
      rw [if_neg]
      exact not_le.2 hij
  have hdet : IsUnit C.det := by
    rw [hSU, Matrix.det_mul, hS, hU, mul_one]
    exact isUnit_one
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hdet
  have hm0 : 0 < m := hm
  have hCe : C *ᵥ (Pi.single (⟨0, hm0⟩ : Fin m) (1 : ℚ)) = fun _ => 1 := by
    funext k
    rw [Matrix.mulVec_single]
    simp [hC, cartan, h0]
  unfold magnitude
  have hrow : ∀ k, ∑ t, C⁻¹ k t = (C⁻¹ *ᵥ (fun _ => (1 : ℚ))) k := by
    intro k
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hrow]
  rw [← hCe, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  simp
