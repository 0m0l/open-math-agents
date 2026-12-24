import OMAStatements.S_arxiv_2202_11288
open OMA.S_arxiv_2202_11288
theorem restriction_sum (n : ℕ) (i : Fin n) (f : Fin (2 * n + 1) → ℝ) :
    ∑ p, restriction n i p * f p =
      (f ⟨2 * i.val, by omega⟩ + 2 * f ⟨2 * i.val + 1, by omega⟩
        + f ⟨2 * i.val + 2, by omega⟩) / 4 := by
  have h : ∀ p : Fin (2 * n + 1), restriction n i p * f p =
      (if p = ⟨2 * i.val, by omega⟩ then f p / 4 else 0)
        + (if p = ⟨2 * i.val + 1, by omega⟩ then f p / 2 else 0)
        + (if p = ⟨2 * i.val + 2, by omega⟩ then f p / 4 else 0) := by
    intro p
    simp only [restriction, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288.main := by
  intro n N a M hM i j hi hj
  have e : galerkin n M i j
      = 2 * ∑ q, restriction n j q * (∑ p, restriction n i p * M p q) := by
    rw [Finset.mul_sum]
    simp only [galerkin, prolongation, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e, restriction_sum]
  simp only [restriction_sum]
  rw [hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega)]
  have c : ∀ x y : ℤ, x = y → a x = a y := fun x y h => by rw [h]
  simp only []
  rw [c (((2 * j.val : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ))) (by push_cast; ring),
    c (((2 * j.val : ℕ) : ℤ) - ((2 * i.val + 1 : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ)) - 1) (by push_cast; ring),
    c (((2 * j.val : ℕ) : ℤ) - ((2 * i.val + 2 : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ)) - 2) (by push_cast; ring),
    c (((2 * j.val + 1 : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ)) + 1) (by push_cast; ring),
    c (((2 * j.val + 1 : ℕ) : ℤ) - ((2 * i.val + 1 : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ))) (by push_cast; ring),
    c (((2 * j.val + 1 : ℕ) : ℤ) - ((2 * i.val + 2 : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ)) - 1) (by push_cast; ring),
    c (((2 * j.val + 2 : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ)) + 2) (by push_cast; ring),
    c (((2 * j.val + 2 : ℕ) : ℤ) - ((2 * i.val + 1 : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ)) + 1) (by push_cast; ring),
    c (((2 * j.val + 2 : ℕ) : ℤ) - ((2 * i.val + 2 : ℕ) : ℤ)) (2 * ((j.val : ℤ) - (i.val : ℤ))) (by push_cast; ring)]
  ring
