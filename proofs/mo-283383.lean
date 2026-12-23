import OMAStatements.S_mo_283383
import Mathlib

-- Problem: mo-283383
-- Upstream: https://mathoverflow.net/questions/283383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_283383.main := by
  intro H _ _ _ R M hR hM
  have hp : 0 < 1 / M := by positivity
  constructor
  · intro μ hμ
    exact ContinuousLinearMap.finite_dimensional_eigenspace hR μ
      (norm_pos_iff.mp (hp.trans_le hμ))
  intro ι e μ he hRe hμ
  obtain ⟨K, hK, hsub⟩ := hR.image_closedBall_subset_compact 1
  obtain ⟨s, _, hs, hc⟩ := hK.finite_cover_balls (half_pos hp)
  have cover (i : ι) : ∃ x : s, dist (R (e i)) x.val < 1 / M / 2 := by
    have hi : R (e i) ∈ K := hsub ⟨e i, by simp [Metric.mem_closedBall, he.1 i], rfl⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hc hi)
    obtain ⟨hxs, hx⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x, hxs⟩, hx⟩
  choose f hf using cover
  let := hs.fintype
  apply Finite.of_injective f
  intro i j hij
  by_contra hne
  have hd := dist_triangle_right (R (e i)) (R (e j)) (f j).val
  have hi := hf i
  rw [hij] at hi
  have hb := norm_inner_le_norm (𝕜 := ℂ) (e i) (R (e i) - R (e j))
  rw [← dist_eq_norm, inner_sub_right, hRe i, hRe j, inner_smul_right,
    inner_smul_right, he.2 hne, inner_self_eq_norm_sq_to_K, he.1 i] at hb
  simp at hb
  rw [hRe i, hRe j] at hd
  rw [hRe i] at hi
  have hj := hf j
  rw [hRe j] at hj
  linarith [hμ i]
