import OMAStatements.S_mo_109175
import Mathlib

open Matrix OMA.S_mo_109175 in
theorem scalarBlocks (d n : ℕ) (t : ℝ) :
    (scalar (Blocks d (n + 1)) t : Matrix (Blocks d (n + 1)) (Blocks d (n + 1)) ℝ) =
      fromBlocks (scalar (Fin d) t) 0 0 (scalar (Blocks d n) t) := by
  ext (i | i) (j | j) <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply]

open Matrix OMA.S_mo_109175 in
theorem tridiagAdd (d : ℕ) (A B : Block d) : ∀ (n : ℕ) (E X : Block d),
    tridiag A B n E + (firstRow B n)ᵀ * X * firstRow B n = tridiag A B n (E + Bᵀ * X * B) := by
  intro n
  cases n with
  | zero => intro E X; ext i; exact i.elim0
  | succ n =>
    intro E X
    simp only [tridiag, firstRow]
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
    simp [fromBlocks_add]

open Matrix OMA.S_mo_109175 in
theorem peel (d : ℕ) (A B : Block d) (t : ℝ) (n : ℕ) (D : Block d) (hD : D.det ≠ 0) :
    (scalar (Blocks d (n + 1)) t - tridiag A B (n + 1) (scalar (Fin d) t - D)).det =
      D.det * (scalar (Blocks d n) t - tridiag A B n
        (scalar (Fin d) t - ((scalar (Fin d) t - A) - (-B)ᵀ * D⁻¹ * (-B)))).det := by
  letI := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  have e1 : scalar (Fin d) t - ((scalar (Fin d) t - A) - (-B)ᵀ * D⁻¹ * (-B)) = A + Bᵀ * D⁻¹ * B := by
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; abel
  rw [e1, ← tridiagAdd, scalarBlocks]
  simp only [tridiag]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    show scalar (Fin d) t + -(scalar (Fin d) t - D) = D by abel, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  simp only [zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg]
  abel

open Matrix OMA.S_mo_109175 in
theorem one_step (d : ℕ) (A B : Block d) (t : ℝ) (D : Block d) :
    (scalar (Blocks d 1) t - tridiag A B 1 (scalar (Fin d) t - D)).det = D.det := by
  rw [scalarBlocks]
  simp only [tridiag]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    show scalar (Fin d) t + -(scalar (Fin d) t - D) = D by abel]
  have h0 : (0 : Matrix (Blocks d 0) (Fin d) ℝ) + -(firstRow B 0)ᵀ = 0 := by ext i; exact i.elim0
  rw [h0, det_fromBlocks_zero₂₁]
  have h1 : ((scalar (Blocks d 0) t + -0 : Matrix (Blocks d 0) (Blocks d 0) ℝ)).det = 1 := Matrix.det_isEmpty
  rw [h1, mul_one]

open Matrix OMA.S_mo_109175 in
theorem claim (d : ℕ) (A B : Block d) (t : ℝ) : ∀ (n : ℕ) (D : Block d),
    (∀ k, 1 ≤ k → k ≤ n → (scalar (Blocks d k) t - tridiag A B k (scalar (Fin d) t - D)).det ≠ 0) →
    (scalar (Blocks d n) t - tridiag A B n (scalar (Fin d) t - D)).det =
      sweep (scalar (Fin d) t - A) (-B) n D := by
  intro n
  induction n with
  | zero => intro D _; simp [sweep, det_isEmpty]
  | succ n ih =>
    intro D h
    have hD : D.det ≠ 0 := by
      have := h 1 le_rfl (by omega); rwa [one_step] at this
    rw [peel d A B t n D hD]
    show _ = D.det * sweep (scalar (Fin d) t - A) (-B) n ((scalar (Fin d) t - A) - (-B)ᵀ * D⁻¹ * (-B))
    congr 1
    apply ih
    intro k hk1 hkn
    have := h (k + 1) (by omega) (by omega)
    rw [peel d A B t k D hD] at this
    exact right_ne_zero_of_mul this

open Matrix OMA.S_mo_109175 in
theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  intro d n A B
  classical
  refine ⟨(Finset.range (n + 1)).biUnion (fun k => (tridiag A B k A).charpoly.roots.toFinset), ?_⟩
  intro t ht
  have key := claim d A B t n (scalar (Fin d) t - A) ?_
  · rw [sub_sub_cancel] at key
    rw [eval_charpoly, key]
  · intro k hk1 hkn
    rw [sub_sub_cancel, ← eval_charpoly]
    intro h0
    apply ht
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact h0
