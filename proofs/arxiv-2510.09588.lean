import OMAStatements.S_arxiv_2510_09588

-- Proposition 3 and Corollary 4 of arXiv:2510.09588: induction on the recursion gives the closed
-- forms K² = 3^n and χ = 3^(n-2) + 2; then K²/χ = 9 - 18/χ with χ tending to infinity.

open OMA.S_arxiv_2510_09588 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := by
  have key (k : ℕ) : inv (k + 2) = ((3 : ℤ) ^ (k + 2), (3 : ℤ) ^ k + 2) := by
    induction k with
    | zero => simp [inv, tripleCover]
    | succ k ih =>
      rw [show k + 1 + 2 = k + 3 from rfl, inv, ih]
      simp only [tripleCover, Prod.mk.injEq]
      constructor <;> ring
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [invS, tripleCover, key, Nat.add_sub_cancel]
    rw [show k + 2 - 1 = k + 1 from rfl]
    refine ⟨trivial, trivial, by ring, by ring, by ring⟩
  · rw [← tendsto_add_atTop_iff_nat 2]
    have hpow : Tendsto (fun k => ((3 : ℝ) ^ k + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 : Tendsto (fun k => (9 : ℝ) - 18 / ((3 : ℝ) ^ k + 2)) atTop
        (nhds 9) := by
      have := (hpow.inv_tendsto_atTop.const_mul (18 : ℝ)).const_sub (9 : ℝ)
      simpa [div_eq_mul_inv] using this
    refine h2.congr fun k => ?_
    rw [key]
    have hpos : (0 : ℝ) < (3 : ℝ) ^ k + 2 := by positivity
    push_cast
    field_simp
    ring

