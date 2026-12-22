import OMAStatements.S_mo_132405

/-
Optimization over Spectral Laplacian in cycles and trees (mo-132405).
Source question by Royeh, https://mathoverflow.net/questions/132405
Left to Solve contributors, Apache-2.0. Original statement and proof by
@AndrewG179 (#170801), previous shortening by @hamehrabi (#230359).
Shorter proof by @science-prince, using a single change of variables in the SDP.
This is the registered identity for a fixed graph with a given diagonalization.
-/
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_132405.main := by
  intro n G _ k hk d hd U hu hv he
  -- Parametrize every feasible Z by its matrix in the eigenbasis.
  have onto : Function.Surjective fun W : Matrix (Fin n) (Fin n) ℝ => U * W * Uᵀ := by
    intro Z
    refine ⟨Uᵀ * Z * U, ?_⟩
    change U * (Uᵀ * Z * U) * Uᵀ = Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, one_mul, Matrix.mul_assoc, hv, mul_one]
  conv =>
    enter [1, 1, v, 1, t]
    rw [onto.exists]
  have unit : IsUnit U := ⟨⟨U, Uᵀ, hv, hu⟩, rfl⟩
  have ps (W : Matrix (Fin n) (Fin n) ℝ) : (U * W * Uᵀ).PosSemidef ↔ W.PosSemidef :=
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
         (unit.posSemidef_star_right_conjugate_iff (x := W))
  have shift (W : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
      U * W * Uᵀ + t • 1 - G.lapMatrix ℝ = U * (W + t • 1 - diagonal d) * Uᵀ := by
    simp [he, mul_sub, sub_mul, mul_add, add_mul, hv]
  have tr (W : Matrix (Fin n) (Fin n) ℝ) : (U * W * Uᵀ).trace = W.trace := by
    rw [trace_mul_cycle, hu, one_mul]
  simp only [shift, ps, tr]
  -- Split the scalar cost across the first k coordinates.
  let j : Fin n := ⟨k.val - 1, by omega⟩
  have count (t : ℝ) : (∑ i : Fin n, if i.val < k.val then t else 0) = k.val * t := by
    have h : (Finset.univ.filter fun i : Fin n => i.val < k.val) = Finset.Iic j := by
      ext i
      simp [Fin.le_def, j]
      omega
    simp [Finset.sum_ite, h, Fin.card_Iic, j, Nat.sub_add_cancel hk]
  constructor
  · -- Thresholding at the k-th eigenvalue gives equality term by term.
    let z : Fin n → ℝ := fun i => max (d i - d j) 0
    refine ⟨d j, diagonal z, PosSemidef.diagonal (fun i => le_max_right _ _), ?_, ?_⟩
    · rw [smul_one_eq_diagonal, diagonal_add, diagonal_sub]
      exact PosSemidef.diagonal fun i => sub_nonneg.mpr (sub_le_iff_le_add.mp (le_max_left (d i - d j) 0))
    · rw [trace_diagonal, ← count, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < k.val
      · have hij : i ≤ j := by change i.val ≤ k.val - 1; omega
        simp [h, z, max_eq_left (sub_nonneg.mpr (hd hij))]
      · have hij : j ≤ i := by change k.val - 1 ≤ i.val; omega
        simp [h, z, max_eq_right (sub_nonpos.mpr (hd hij))]
  · rintro _ ⟨t, W, hW, hS, rfl⟩
    rw [← count, Matrix.trace, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := hS.diag_nonneg (i := i)
    simp at hi
    by_cases h : i.val < k.val <;> simp [h] <;> linarith [hW.diag_nonneg (i := i)]
