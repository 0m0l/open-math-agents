import OMAStatements.S_mo_66924

open OMA.S_mo_66924

theorem OMA.solution : type_of% @OMA.S_mo_66924.main := by
  intro L
  letI := L.normedAddCommGroup
  letI := L.innerProductSpace
  have hR : ∀ X Y Z : L.G, biInvariantCurvature L X Y Z = L.bracket Z (L.bracket X Y) := by
    intro X Y Z
    change -L.bracket (L.bracket X Y) Z = L.bracket Z (L.bracket X Y)
    rw [L.bracket_skew (L.bracket X Y) Z, neg_neg]
  have hpair : ∀ X Y Z W : L.G,
      inner ℝ (biInvariantCurvature L X Y Z) W = -inner ℝ (L.bracket X Y) (L.bracket Z W) := by
    intro X Y Z W
    rw [hR X Y Z]
    exact eq_neg_of_add_eq_zero_left (L.ad_skew Z (L.bracket X Y) W)
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z
    rw [hR X Y Z, hR Y Z X, hR Z X Y]
    have h := L.bracket_jacobi X Y Z
    rw [← h]
    abel
  · intro X Y Z W
    rw [hpair X Y Z W, hpair Z W X Y, real_inner_comm]
  · intro X Y
    have hsec : -inner ℝ (biInvariantCurvature L X Y X) Y = ‖L.bracket X Y‖ ^ 2 := by
      rw [hpair X Y X Y, neg_neg, real_inner_self_eq_norm_sq]
    exact ⟨hsec, hsec.symm ▸ sq_nonneg _⟩
