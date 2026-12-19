import OMAStatements.S_mo_109175
import Mathlib

open Matrix OMA.S_mo_109175

theorem OMA.aux_firstRow_neg {d : ℕ} (B : Block d) (n : ℕ) :
    firstRow (-B) n = -firstRow B n := by
  cases n with
  | zero => simp [firstRow]
  | succ n =>
    show fromCols (-B) (0 : Matrix (Fin d) (Blocks d n) ℝ) = -fromCols B 0
    ext i (j | j) <;> simp

theorem OMA.aux_scalar_sub {d : ℕ} (A B : Block d) (t : ℝ) : ∀ (n : ℕ) (D : Block d),
    scalar (Blocks d n) t - tridiag A B n D =
      tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - D)
  | 0, D => by
    ext i j
    exact Fin.elim0 i
  | n + 1, D => by
    have ih := OMA.aux_scalar_sub A B t n A
    show scalar (Fin d ⊕ Blocks d n) t -
        fromBlocks D (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A) =
      fromBlocks (scalar (Fin d) t - D) (firstRow (-B) n) (firstRow (-B) n)ᵀ
        (tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - A))
    rw [← ih, OMA.aux_firstRow_neg]
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

theorem OMA.aux_schur {d : ℕ} (A B X : Block d) : ∀ (m : ℕ),
    tridiag A B m A - (firstRow B m)ᵀ * X * firstRow B m =
      tridiag A B m (A - Bᵀ * X * B)
  | 0 => by
    ext i j
    exact Fin.elim0 i
  | m + 1 => by
    show fromBlocks A (firstRow B m) (firstRow B m)ᵀ (tridiag A B m A) -
        (fromCols B (0 : Matrix (Fin d) (Blocks d m) ℝ))ᵀ * X * fromCols B 0 =
      fromBlocks (A - Bᵀ * X * B) (firstRow B m) (firstRow B m)ᵀ (tridiag A B m A)
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp

theorem OMA.aux_det {d : ℕ} (A B : Block d) : ∀ (n : ℕ) (D : Block d),
    (∀ j < n, (tridiag A B (j + 1) D).det ≠ 0) →
      (tridiag A B n D).det = sweep A B n D
  | 0, D, _ => by
    show _ = (1 : ℝ)
    exact det_isEmpty
  | n + 1, D, h => by
    have hD : D.det ≠ 0 := by
      have h0 := h 0 (Nat.succ_pos n)
      have e : (tridiag A B (0 + 1) D).det = D.det * (tridiag A B 0 A).det := by
        show (fromBlocks D (0 : Matrix (Fin d) (Blocks d 0) ℝ) (0 : Matrix (Fin d) (Blocks d 0) ℝ)ᵀ
          (tridiag A B 0 A)).det = _
        exact det_fromBlocks_zero₁₂ _ _ _
      rw [e] at h0
      exact left_ne_zero_of_mul h0
    have key : ∀ m, (tridiag A B (m + 1) D).det =
        D.det * (tridiag A B m (A - Bᵀ * D⁻¹ * B)).det := by
      intro m
      letI : Invertible D := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
      show (fromBlocks D (firstRow B m) (firstRow B m)ᵀ (tridiag A B m A)).det = _
      rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, OMA.aux_schur]
    rw [key n]
    show _ = D.det * sweep A B n (A - Bᵀ * D⁻¹ * B)
    congr 1
    apply OMA.aux_det A B n
    intro j hj
    have h1 := h (j + 1) (by omega)
    rw [key (j + 1)] at h1
    exact right_ne_zero_of_mul h1

theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  intro d n A B
  classical
  refine ⟨(Finset.range n).biUnion
    (fun j => (tridiag A B (j + 1) A).charpoly.roots.toFinset), ?_⟩
  intro t ht
  rw [Matrix.eval_charpoly, OMA.aux_scalar_sub]
  apply OMA.aux_det
  intro j hj
  rw [← OMA.aux_scalar_sub, ← Matrix.eval_charpoly]
  intro h0
  apply ht
  simp only [Finset.mem_biUnion, Finset.mem_range, Multiset.mem_toFinset]
  exact ⟨j, hj, (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr h0⟩
