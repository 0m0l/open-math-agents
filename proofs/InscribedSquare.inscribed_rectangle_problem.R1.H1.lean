import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1

-- Credit: @Oceanswave

/-!
Proves `InscribedSquare.inscribed_rectangle_problem.R1.H1`: establishes cyclic aspect-ratio
inversion (`IsRectangle a b c d r → IsRectangle b c d a r⁻¹`) and invariance of `IsRectangle`
under positive Euclidean similarities `x ↦ c • (x - p)`, normalizing `γ 1 = 0`,
`dist (γ 1) (γ (-1)) = 1`, and `1 ≤ r`.
-/

open Topology InscribedSquare
open scoped EuclideanGeometry

private lemma q1 {a b c d : ℝ²} {r : ℝ} (h : IsRectangle a b c d r) :
    IsRectangle b c d a r⁻¹ where
  diagonal_midpoints_eq := by
    rw [← h.diagonal_midpoints_eq, add_comm]
  diagonal_lengths_eq := by
    rw [← h.diagonal_lengths_eq, dist_comm]
  a_ne_b := h.b_ne_c
  b_ne_c := by
    intro z9
    have z0 := h.diagonal_midpoints_eq
    rw [z9] at z0
    exact h.a_ne_b (add_right_cancel z0)
  has_ratio := by
    have z2 : dist c d = dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      have z6 : c - d = -(a - b) := by
        calc c - d = (a + c) - a - d := by abel
          _ = (b + d) - a - d := by rw [h.diagonal_midpoints_eq]
          _ = -(a - b) := by abel
      rw [z6, norm_neg]
    rw [z2, ← inv_div, h.has_ratio]

private lemma q2 (p : ℝ²) {c : ℝ} (hc : 0 < c) (x y : ℝ²) :
    dist (c • (x - p)) (c • (y - p)) = c * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]

private lemma q3 (p : ℝ²) {c : ℝ} (hc : 0 < c) {a b c' d : ℝ²} {r : ℝ}
    (h : IsRectangle (c • (a - p)) (c • (b - p)) (c • (c' - p)) (c • (d - p)) r) :
    IsRectangle a b c' d r where
  diagonal_midpoints_eq := by
    have z0 := h.diagonal_midpoints_eq
    rw [← smul_add, ← smul_add] at z0
    have z1 := congrArg (fun v : ℝ² => c⁻¹ • v) z0
    rw [inv_smul_smul₀ hc.ne', inv_smul_smul₀ hc.ne'] at z1
    have z5 := congrArg (fun v : ℝ² => v + (p + p)) z1
    calc a + c' = (a - p) + (c' - p) + (p + p) := by abel
      _ = (b - p) + (d - p) + (p + p) := z5
      _ = b + d := by abel
  diagonal_lengths_eq := by
    have z4 := h.diagonal_lengths_eq
    rw [q2 p hc, q2 p hc] at z4
    exact mul_left_cancel₀ hc.ne' z4
  a_ne_b := fun z7 => h.a_ne_b (congrArg (fun x : ℝ² => c • (x - p)) z7)
  b_ne_c := fun z8 => h.b_ne_c (congrArg (fun x : ℝ² => c • (x - p)) z8)
  has_ratio := by
    have z3 := h.has_ratio
    rw [q2 p hc, q2 p hc, mul_div_mul_left _ _ hc.ne'] at z3
    exact z3

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H1 := by
  intro h2 γ hγ r hr
  have z5 : (-1 : Circle) ≠ (1 : Circle) := by
    intro h
    have hv : (-1 : ℂ) = 1 := congrArg Subtype.val h
    norm_num at hv
  have z9 : γ 1 ≠ γ (-1) := fun h => z5 (hγ.injective h.symm)
  set d : ℝ := dist (γ 1) (γ (-1))
  have z0 : 0 < d := dist_pos.mpr z9
  let z2 : ℝ² ≃ₜ ℝ² :=
    { toFun := fun x => d⁻¹ • (x - γ 1)
      invFun := fun y => d • y + γ 1
      left_inv := fun x => by simp only [smul_inv_smul₀ z0.ne', sub_add_cancel]
      right_inv := fun y => by simp only [add_sub_cancel_right, inv_smul_smul₀ z0.ne']
      continuous_toFun := (continuous_id.sub continuous_const).const_smul d⁻¹
      continuous_invFun := (continuous_id.const_smul d).add continuous_const }
  let γ' : Circle → ℝ² := z2 ∘ γ
  have z3 : IsEmbedding γ' := z2.isEmbedding.comp hγ
  have z8 : γ' 1 = 0 := by
    show d⁻¹ • (γ 1 - γ 1) = 0
    simp
  have z4 : dist (γ' 1) (γ' (-1)) = 1 := by
    show dist (d⁻¹ • (γ 1 - γ 1)) (d⁻¹ • (γ (-1) - γ 1)) = 1
    rw [q2 (γ 1) (inv_pos.mpr z0)]
    exact inv_mul_cancel₀ z0.ne'
  by_cases hr1 : 1 ≤ r
  · obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := h2 γ' z3 z8 z4 r hr1
    exact ⟨t₁, t₂, t₃, t₄, q3 (γ 1) (inv_pos.mpr z0) hrect⟩
  · have z10 : r ≤ 1 := le_of_not_ge hr1
    have z7 : 1 ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]
      linarith
    obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := h2 γ' z3 z8 z4 r⁻¹ z7
    have z6 := q3 (γ 1) (inv_pos.mpr z0) hrect
    have z1 := q1 z6
    rw [inv_inv] at z1
    exact ⟨t₂, t₃, t₄, t₁, z1⟩
