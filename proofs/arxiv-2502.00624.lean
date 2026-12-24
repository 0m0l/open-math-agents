import OMAStatements.S_arxiv_2502_00624

open Matrix in
theorem OMA.nil_aux {K : Type} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : ∀ i j, i ≤ j → M i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin m, (i : ℕ) < j + k → (M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    simp only [pow_zero, one_apply]
    rw [if_neg]
    intro e; subst e; omega
  | succ k ih =>
    intro i j h
    rw [pow_succ', mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : i ≤ l
    · rw [hM i l hl, zero_mul]
    · rw [ih l j (by have : (l:ℕ) < i := (by simpa using hl); omega), mul_zero]

open Matrix in
theorem OMA.geom_aux {K : Type} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : ∀ i j, i ≤ j → M i j = 0) :
    (1 + M) * ∑ k ∈ Finset.range m, (-M) ^ k = 1 := by
  have h := mul_neg_geom_sum (-M) m
  rw [sub_neg_eq_add] at h
  rw [h]
  have : M ^ m = 0 := by
    ext i j
    rw [OMA.nil_aux M hM m i j (by omega)]
    rfl
  rw [neg_pow, this, mul_zero, sub_zero]

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  intro D
  constructor
  · exact Matrix.inv_eq_right_inv (OMA.geom_aux L hL)
  · have hD : IsUnit D.det := by
      simp only [D, det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
    have hT : ∀ i j, i ≤ j → (D⁻¹ * L) i j = 0 := by
      intro i j h
      simp only [D, inv_diagonal, diagonal_mul]
      rw [hL i j h, mul_zero]
    apply Matrix.inv_eq_right_inv
    have e : D + L = D * (1 + D⁻¹ * L) := by
      rw [mul_add, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD, Matrix.one_mul]
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + D⁻¹ * L), OMA.geom_aux _ hT, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hD]
