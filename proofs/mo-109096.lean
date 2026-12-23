import OMAStatements.S_mo_109096

theorem OMA.solution : type_of% @OMA.S_mo_109096.main := by
  intro n S p _
  dsimp only
  have hV : {x : EuclideanSpace ℝ (Fin n) | ∀ q ∈ S, dist x p ≤ dist x q} =
      ⋂ q ∈ S, {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    refine forall₂_congr fun q _ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    constructor <;> intro h <;> linarith
  refine ⟨hV, ?_, ?_⟩
  · rw [hV]
    refine isClosed_biInter fun q _ => ?_
    exact isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [hV]
    refine convex_iInter fun q => convex_iInter fun _ => ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have hsum := add_le_add h1 h2
    rw [← add_mul, hab, one_mul] at hsum
    exact hsum
