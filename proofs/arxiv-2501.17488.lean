import OMAStatements.S_arxiv_2501_17488
import Mathlib

open scoped InnerProductSpace

theorem OMA.three_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) {S : Set E} (hS : Convex ℝ S) {q v p z : E}
    (hp : p ∈ S) (hz : z ∈ S)
    (hmin : IsMinOn (OMA.S_arxiv_2501_17488.objective η q v) S p) :
    ⟪q, p - z⟫_ℝ ≤ (1 / (2 * η)) * ‖z - v‖ ^ 2 - (1 / (2 * η)) * ‖z - p‖ ^ 2
      - (1 / (2 * η)) * ‖p - v‖ ^ 2 := by
  have hc : 0 < 1 / (2 * η) := by positivity
  set c := 1 / (2 * η) with hcdef
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ ⟪q, z - p⟫_ℝ + 2 * c * ⟪p - v, z - p⟫_ℝ + c * t * ‖z - p‖ ^ 2 := by
    intro t ht0 ht1
    have hmem := hS.add_smul_sub_mem hp hz ⟨ht0.le, ht1⟩
    have hle : OMA.S_arxiv_2501_17488.objective η q v p ≤
        OMA.S_arxiv_2501_17488.objective η q v (p + t • (z - p)) := hmin hmem
    simp only [OMA.S_arxiv_2501_17488.objective, ← hcdef] at hle
    have e1 : p + t • (z - p) - v = (p - v) + t • (z - p) := by abel
    rw [e1, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hle
    have h2 : 0 ≤ t * (⟪q, z - p⟫_ℝ + 2 * c * ⟪p - v, z - p⟫_ℝ + c * t * ‖z - p‖ ^ 2) := by
      nlinarith
    by_contra hneg
    push Not at hneg
    nlinarith
  have G : 0 ≤ ⟪q, z - p⟫_ℝ + 2 * c * ⟪p - v, z - p⟫_ℝ := by
    by_contra hG
    push Not at hG
    set G := ⟪q, z - p⟫_ℝ + 2 * c * ⟪p - v, z - p⟫_ℝ with hGdef
    have hK : 0 ≤ c * ‖z - p‖ ^ 2 := by positivity
    set K := c * ‖z - p‖ ^ 2 with hKdef
    have hpos : 0 < -G / (2 * (K + 1)) := by
      apply div_pos <;> linarith
    set t := min 1 (-G / (2 * (K + 1))) with htdef
    have ht0 : 0 < t := lt_min one_pos hpos
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ -G / (2 * (K + 1)) := min_le_right _ _
    have hk := key t ht0 ht1
    have e : c * t * ‖z - p‖ ^ 2 = t * K := by rw [hKdef]; ring
    rw [e] at hk
    have ht3 : t * (2 * (K + 1)) ≤ -G := by
      rwa [le_div_iff₀ (by linarith)] at ht2
    nlinarith
  have pol : ‖z - v‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, p - v⟫_ℝ + ‖p - v‖ ^ 2 := by
    have : z - v = (z - p) + (p - v) := by abel
    rw [this, norm_add_sq_real]
  have e2 : ⟪q, p - z⟫_ℝ = -⟪q, z - p⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [real_inner_comm] at pol
  rw [e2, pol]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hη g h v Δ w u X hΔ hw hu hminΔ hminw
  have hX : Convex ℝ X := convex_closedBall _ _
  have h1 := OMA.three_point hη hX hw hu hminw
  have h2 := OMA.three_point hη hX hΔ hw hminΔ
  have h3 : ⟪g - h, Δ - w⟫_ℝ ≤ ‖g - h‖ * ‖Δ - w‖ := real_inner_le_norm _ _
  have h4 : ‖g - h‖ * ‖Δ - w‖ ≤ η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
    rw [norm_sub_rev h g]
    have e : η * ‖g - h‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 - ‖g - h‖ * ‖Δ - w‖
        = (2 * η * ‖g - h‖ - ‖Δ - w‖) ^ 2 / (4 * η) := by
      field_simp
      ring
    have : 0 ≤ (2 * η * ‖g - h‖ - ‖Δ - w‖) ^ 2 / (4 * η) := by positivity
    linarith
  have dec : ⟪g, Δ - u⟫_ℝ = ⟪g, w - u⟫_ℝ + ⟪h, Δ - w⟫_ℝ + ⟪g - h, Δ - w⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have e5 : ‖w - Δ‖ = ‖Δ - w‖ := norm_sub_rev _ _
  rw [e5] at h2
  have e6 : (1 / (4 * η)) = (1 / (2 * η)) / 2 := by field_simp; ring
  rw [e6] at h4 ⊢
  rw [dec]
  linarith
