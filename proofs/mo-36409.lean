import OMAStatements.S_mo_36409

-- Credit: @menelikbaye-digitalmethod

theorem OMA.solution : type_of% @OMA.S_mo_36409.main := by
  intro H _ _ V _ n b A
  dsimp only
  let P := V.starProjection
  let D := (A - P.comp A).comp P
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    let z := V.orthogonalProjectionOnto (A (b j))
    calc
      _ = inner ℝ (b i) (∑ k, b.repr z k • b k) := by
        rw [inner_sum]
        simp only [Matrix.mul_apply, real_inner_smul_right, mul_comm]
        rfl
      _ = inner ℝ (b i : H) (A (b j)) := by
        rw [b.sum_repr]; exact V.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  · intro ε hε
    constructor
    · intro h x hx
      have bound := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
      simpa only [D, P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        V.starProjection_eq_self_iff.mpr hx] using bound
    · intro h
      exact D.opNorm_le_bound hε fun x =>
        (h (P x) (V.starProjection_apply_mem x)).trans
          (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le x) hε)
  · intro x
    calc
      _ = ‖A (x - P x) + D x‖ := by
        simp only [D, P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, map_sub]
        abel_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (A.le_opNorm _) (D.le_opNorm _)
  · intro ε hε
    constructor
    · intro h x
      exact (((A - (P.comp A).comp P).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg x)))
    · exact (A - (P.comp A).comp P).opNorm_le_bound hε
