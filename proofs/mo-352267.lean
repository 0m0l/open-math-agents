import OMAStatements.S_mo_352267

open OMA.S_mo_352267
open AffineSubspace Module

theorem OMA.solution : type_of% @OMA.S_mo_352267.main := by
  classical
  intro d S h
  have ha := affineSpan_eq_top_of_nonempty_interior h
  have hv := vectorSpan_eq_top_of_affineSpan_eq_top ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ha
  have hp : 0 < S.card := by
    by_contra hn
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at h
  have hc : S.card = (S.card - 1) + 1 := by omega
  have hb := finrank_vectorSpan_image_finset_le ℝ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) S hc
  rw [Finset.image_id, hv, finrank_top, finrank_euclideanSpace_fin] at hb
  omega
