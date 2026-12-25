import OMAStatements.S_mo_286482

open OMA.S_mo_286482

theorem OMA.solution : type_of% @OMA.S_mo_286482.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k d f g
    constructor
    · simp only [mul_pow, Finset.prod_mul_distrib]
    · intro z
      simp only [← pow_mul, pow_two, Finset.prod_pow_eq_pow_sum]
  · intro n hn ζ w hζ
    classical
    have roots : (Finset.range n).image (fun j => ζ ^ j) =
        Polynomial.nthRootsFinset n (1 : ℂ) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact (Polynomial.mem_nthRootsFinset hn 1).mpr (by
          rw [← pow_mul, Nat.mul_comm j n, pow_mul, hζ.pow_eq_one, one_pow])
      · rw [Finset.card_image_of_injOn hζ.injOn_pow, Finset.card_range, hζ.card_nthRootsFinset]
    have h := (hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) w hn).symm
    rw [← roots, Finset.prod_image hζ.injOn_pow, one_pow] at h
    exact h
  · intro FieldObj step P inherit r tower hs h0
    have h : ∀ i : Fin (r + 1), P (tower i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact inherit _ _ (hs i) ih
    exact h _
  · intros
    exact (Module.finrank_mul_finrank _ _ _).symm
