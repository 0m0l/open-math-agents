import OMAStatements.S_arxiv_1907_09547
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main := by
  intro n f X U η μ γ m hXU _ _ _ hη hμ hγ0 hγ2 hm S hSne hScl hsharp x hx hxS hd
  rw [Metric.le_infEDist]
  rintro v ⟨a, ha, b, hb, rfl⟩
  obtain ⟨z, hzS, hdz⟩ := hScl.exists_infDist_eq_dist hSne x
  have hzX : z ∈ X := hzS.1
  have hfz : f z = m := hzS.2
  have hdpos : 0 < Metric.infDist x S := (hScl.notMem_iff_infDist_pos hSne).mp hxS
  have h1 := ha z (hXU hzX)
  have h2 := hb z hzX
  have h3 := hsharp x hx
  have hnorm : ‖z - x‖ = Metric.infDist x S := by rw [hdz, dist_comm, dist_eq_norm]
  have hcs : ⟪a + b, x - z⟫_ℝ ≤ ‖a + b‖ * Metric.infDist x S := by
    have := real_inner_le_norm (a + b) (x - z)
    rwa [← norm_neg (x - z), neg_sub, hnorm] at this
  have hinner : ⟪a + b, x - z⟫_ℝ = -(⟪a, z - x⟫_ℝ + ⟪b, z - x⟫_ℝ) := by
    rw [← inner_add_left, ← inner_neg_right, neg_sub]
  rw [hnorm, hfz] at h1
  have key : (μ - η / 2 * Metric.infDist x S) * Metric.infDist x S ≤
      ‖a + b‖ * Metric.infDist x S := by nlinarith
  have k2 := le_of_mul_le_mul_right key hdpos
  have hdle : η * Metric.infDist x S ≤ γ * μ := by
    rw [le_div_iff₀ hη] at hd; linarith
  have hfin : (1 - γ / 2) * μ ≤ ‖a + b‖ := by nlinarith
  rw [edist_comm, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_le_ofReal hfin
