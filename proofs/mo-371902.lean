import OMAStatements.S_mo_371902

open OMA.S_mo_371902

namespace OMA.P_mo_371902
open Matrix

lemma fro {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, M i j ^ 2 = trace (M * Mᵀ) := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

lemma core {n : ℕ} (A B U V : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1)
    (hA : A = U * diagonal a * Uᵀ) (hB : B = V * diagonal b * Vᵀ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∑ i, (a i - b (σ i)) ^ 2 ≤ ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  have hU1' : ∀ X : Matrix (Fin n) (Fin n) ℝ, Uᵀ * (U * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hU2' : ∀ X : Matrix (Fin n) (Fin n) ℝ, U * (Uᵀ * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hV1' : ∀ X : Matrix (Fin n) (Fin n) ℝ, Vᵀ * (V * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have hV2' : ∀ X : Matrix (Fin n) (Fin n) ℝ, V * (Vᵀ * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin n) ℝ, W = Uᵀ * V := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) ℝ, N = diagonal a * W - W * diagonal b :=
    ⟨_, rfl⟩
  have hM : A - B = U * N * Vᵀ := by
    rw [hA, hB, hN, hW]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hV2, hU2', Matrix.mul_one]
  have hNij : ∀ i j, N i j = (a i - b j) * W i j := by
    intro i j
    rw [hN, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have step1 : ∑ i, ∑ j, (A i j - B i j) ^ 2 = ∑ i, ∑ j, (a i - b j) ^ 2 * W i j ^ 2 := by
    have e1 : ∑ i, ∑ j, (A i j - B i j) ^ 2 = ∑ i, ∑ j, (A - B) i j ^ 2 := by
      simp [Matrix.sub_apply]
    have e2 : (U * N * Vᵀ) * (U * N * Vᵀ)ᵀ = U * ((N * Nᵀ) * Uᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hV1']
    rw [e1, fro, hM, e2, Matrix.trace_mul_comm, Matrix.mul_assoc, hU1, Matrix.mul_one, ← fro]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hNij, mul_pow]
  have hWW1 : W * Wᵀ = 1 := by
    rw [hW]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hV2', hU1]
  have hWW2 : Wᵀ * W = 1 := by
    rw [hW]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hU2', hV1]
  have hP : (Matrix.of fun i j => W i j ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by simp only [Matrix.of_apply]; positivity, fun i => ?_, fun j => ?_⟩
    · have h := congrFun (congrFun hWW1 i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simp only [Matrix.of_apply, pow_two]
      exact h
    · have h := congrFun (congrFun hWW2 j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simp only [Matrix.of_apply, pow_two]
      exact h
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have hPij : ∀ i j, W i j ^ 2 = ∑ σ : Equiv.Perm (Fin n), w σ * (if σ i = j then 1 else 0) := by
    intro i j
    have h := congrFun (congrFun hw i) j
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have key : ∑ i, ∑ j, (a i - b j) ^ 2 * W i j ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, (a i - b (σ i)) ^ 2 := by
    have e1 : ∑ i, ∑ j, (a i - b j) ^ 2 * W i j ^ 2 =
        ∑ i, ∑ σ : Equiv.Perm (Fin n), ∑ j, (a i - b j) ^ 2 * (w σ * (if σ i = j then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPij, Finset.mul_sum]
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i, (a i - b (σ i)) ^ 2) Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  calc ∑ i, (a i - b (σ i)) ^ 2
      = ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i, (a i - b (σ i)) ^ 2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i, (a i - b (τ i)) ^ 2 :=
        Finset.sum_le_sum fun τ _ =>
          mul_le_mul_of_nonneg_left (hσ τ (Finset.mem_univ _)) (hw0 τ)
    _ = ∑ i, ∑ j, (A i j - B i j) ^ 2 := by rw [← key, ← step1]

lemma hw {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n),
      ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤ ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  have hs : ∀ M : Matrix (Fin n) (Fin n) ℝ, star M = Mᵀ := by
    intro M; ext i j; simp [Matrix.star_apply]
  have hAeq := hA.spectral_theorem
  have hBeq := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hAeq hBeq
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, hs] at hAeq hBeq
  have a1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have a2 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have b1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have b2 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  rw [hs] at a1 a2 b1 b2
  exact core A B _ _ _ _ a2 a1 b2 b1 hAeq hBeq

end OMA.P_mo_371902

theorem OMA.solution : type_of% @OMA.S_mo_371902.main := by
  intro n block A hA
  have hB : (blockApprox block A).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    have h1 := hA.apply i j
    simp only [star_trivial] at h1 ⊢
    by_cases h : block i = block j
    · simp [blockApprox, h, h1]
    · simp [blockApprox, h, Ne.symm h]
  obtain ⟨σ, hσ⟩ := OMA.P_mo_371902.hw A (blockApprox block A) hA hB
  refine ⟨hB, σ, hσ.trans (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : block i = block j <;> simp [blockApprox, h]
