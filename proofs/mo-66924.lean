import OMAStatements.S_mo_66924

open OMA.S_mo_66924

private lemma inner_biInvariantCurvature (L : BiInvariantLieAlgebra) (X Y Z W : L.G) :
    letI := L.normedAddCommGroup
    letI := L.innerProductSpace
    inner ℝ (biInvariantCurvature L X Y Z) W =
      -inner ℝ (L.bracket X Y) (L.bracket Z W) := by
  letI := L.normedAddCommGroup
  letI := L.innerProductSpace
  unfold biInvariantCurvature
  have hskew : -L.bracket (L.bracket X Y) Z = L.bracket Z (L.bracket X Y) := by
    rw [L.bracket_skew (L.bracket X Y) Z, neg_neg]
  rw [hskew]
  have h := L.ad_skew Z (L.bracket X Y) W
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_66924.main := by
  intro L
  letI := L.normedAddCommGroup
  letI := L.innerProductSpace
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z
    unfold biInvariantCurvature
    have h1 : -L.bracket (L.bracket X Y) Z = L.bracket Z (L.bracket X Y) := by
      rw [L.bracket_skew (L.bracket X Y) Z, neg_neg]
    have h2 : -L.bracket (L.bracket Y Z) X = L.bracket X (L.bracket Y Z) := by
      rw [L.bracket_skew (L.bracket Y Z) X, neg_neg]
    have h3 : -L.bracket (L.bracket Z X) Y = L.bracket Y (L.bracket Z X) := by
      rw [L.bracket_skew (L.bracket Z X) Y, neg_neg]
    rw [h1, h2, h3]
    have hj := L.bracket_jacobi X Y Z
    abel_nf at hj ⊢
    exact hj
  · intro X Y Z W
    rw [inner_biInvariantCurvature L X Y Z W, inner_biInvariantCurvature L Z W X Y,
      real_inner_comm]
  · intro X Y
    have hEq : -inner ℝ (biInvariantCurvature L X Y X) Y = ‖L.bracket X Y‖ ^ 2 := by
      rw [inner_biInvariantCurvature L X Y X Y, neg_neg, real_inner_self_eq_norm_sq]
    exact ⟨hEq, hEq ▸ sq_nonneg _⟩
