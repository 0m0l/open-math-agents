import OMAStatements.S_mo_371902
open OMA.S_mo_371902
open Matrix
namespace OMAAux_S_mo_371902

theorem main_aux : ∀ (n : ℕ) (block : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
  let B := blockApprox block A
  ∃ (hB : B.IsHermitian) (σ : Equiv.Perm (Fin n)),
    ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤
      ∑ i, ∑ j, if block i = block j then 0 else A i j ^ 2  := by
  intro n block A hA B
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.ext (fun i j => ?_)
    show star (if block j = block i then A j i else 0) = if block i = block j then A i j else 0
    by_cases h : block i = block j
    · rw [if_pos h, if_pos h.symm, hA.apply]
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
  refine ⟨hB, ?_⟩
  have spec : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian), ∃ U : Matrix (Fin n) (Fin n) ℝ,
      star U * U = 1 ∧ U * star U = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * star U := by
    intro M hM
    refine ⟨(hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ),
      Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2,
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2, ?_⟩
    conv_lhs => rw [hM.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  obtain ⟨U, hU1, hU2, hAs⟩ := spec A hA
  obtain ⟨V, hV1, hV2, hBs⟩ := spec B hB
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin n) ℝ, W = star U * V := ⟨_, rfl⟩
  have hW1 : W * star W = 1 := by
    rw [hW, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have hW2 : star W * W = 1 := by
    rw [hW, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hV1]
  have hC : ∀ i j, (star U * (A - B) * V) i j = (hA.eigenvalues i - hB.eigenvalues j) * W i j := by
    have h1 : star U * A * V = Matrix.diagonal hA.eigenvalues * W := by
      conv_lhs => arg 1; arg 2; rw [hAs]
      rw [hW]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
    have h2 : star U * B * V = W * Matrix.diagonal hB.eigenvalues := by
      conv_lhs => arg 1; arg 2; rw [hBs]
      rw [hW]
      simp only [Matrix.mul_assoc]
      rw [hV1, Matrix.mul_one]
    intro i j
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have htr : ∀ M : Matrix (Fin n) (Fin n) ℝ, Matrix.trace (star M * M) = ∑ i, ∑ j, M i j ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, star_trivial]
    rw [Finset.sum_comm]
    simp only [sq]
  have hfro : ∑ i, ∑ j, (star U * (A - B) * V) i j ^ 2 = ∑ i, ∑ j, (A - B) i j ^ 2 := by
    rw [← htr, ← htr]
    have : star (star U * (A - B) * V) * (star U * (A - B) * V) = star V * (star (A - B) * (A - B)) * V := by
      simp only [star_mul, star_star, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hU2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_cycle, hV2, Matrix.one_mul]
  have hD : (Matrix.of fun i j => W i j ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
    · have := congrFun (congrFun hW1 i) i
      simpa [Matrix.mul_apply, sq] using this
    · have := congrFun (congrFun hW2 j) j
      simpa [Matrix.mul_apply, sq] using this
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  obtain ⟨σ₀, -, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2) Finset.univ_nonempty
  refine ⟨σ₀, ?_⟩
  have hkey : ∑ i, ∑ j, W i j ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2
      = ∑ σ, w σ * ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 := by
    have h1 : ∀ i j, W i j ^ 2 = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0 := by
      intro i j
      have := congrFun (congrFun hw2 i) j
      rw [Matrix.sum_apply] at this
      rw [show W i j ^ 2 = (Matrix.of fun i j => W i j ^ 2) i j from rfl, ← this]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp only [h1, Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum]
    rw [eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  have hS : ∑ σ, w σ * ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2
      = ∑ i, ∑ j, if block i = block j then 0 else A i j ^ 2 := by
    rw [← hkey]
    have : ∑ i, ∑ j, W i j ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2
        = ∑ i, ∑ j, (star U * (A - B) * V) i j ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hC]; ring
    rw [this, hfro]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    show (A i j - (if block i = block j then A i j else 0)) ^ 2 = _
    split_ifs <;> simp
  calc _ = ∑ σ, w σ * ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ₀ i)) ^ 2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ, w σ * ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 :=
        Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hσ σ (Finset.mem_univ _)) (hw0 σ))
    _ = _ := hS
end OMAAux_S_mo_371902

theorem OMA.solution : type_of% @OMA.S_mo_371902.main := by exact @OMAAux_S_mo_371902.main_aux
