import OMAStatements.S_mo_293713

/-!
Source: https://mathoverflow.net/questions/293713
Credit: @Kay0k1

Sup-norm function lattice case: a disjoint sequence of normalized bumps attaining one gives the exact c0 basis bounds for all finite sums. The proof gives the pointwise upper bound and a sharp witness for each coefficient. It does not produce bumps in arbitrary Banach lattices or formalize completion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293713.main := by
  intro X f bound peak disj s a B hB
  have single : ∀ i ∈ s, ∀ x, f i x ≠ 0 →
      ∑ j ∈ s, a j * f j x = a i * f i x := by
    intro i hi x hx
    apply Finset.sum_eq_single_of_mem i hi
    intro j _ hj
    rw [disj i j x hj.symm hx, mul_zero]
  constructor
  · intro h i hi
    obtain ⟨x, hx⟩ := peak i
    simpa [single i hi x (by rw [hx]; norm_num), hx] using h x
  · intro h x
    by_cases ex : ∃ i ∈ s, f i x ≠ 0
    · obtain ⟨i, hi, hx⟩ := ex
      rw [single i hi x hx, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bound i x)).trans (h i hi)
    · push Not at ex
      rw [Finset.sum_eq_zero (fun i hi => by rw [ex i hi, mul_zero]), abs_zero]
      exact hB
