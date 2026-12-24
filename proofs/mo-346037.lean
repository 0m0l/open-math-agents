import OMAStatements.S_mo_346037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346037.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ K hσ hK
    have wd : ∀ g h : G, ∀ a ∈ K, ∀ b ∈ K,
        (QuotientGroup.mk (g * a * (σ (g*a))⁻¹ * σ (h*b)) : G ⧸ K) =
          QuotientGroup.mk (g * (σ g)⁻¹ * σ h) := by
      intro g h a ha b hb
      have e : g * a * (σ (g*a))⁻¹ * σ (h*b) = (g * (σ g)⁻¹ * σ h) * b := by
        rw [map_mul, map_mul, hK a ha, hK b hb]; group
      rw [e]
      exact QuotientGroup.mk_mul_of_mem _ hb
    let μ : (G ⧸ K) → (G ⧸ K) → (G ⧸ K) :=
      Quotient.map₂ (fun g h => g * (σ g)⁻¹ * σ h) (by
        intro g g' hg h h' hh
        replace hg := QuotientGroup.leftRel_apply.1 hg
        replace hh := QuotientGroup.leftRel_apply.1 hh
        have := wd g h _ hg _ hh
        simp only [mul_inv_cancel_left] at this
        exact Quotient.exact this.symm)
    have hμ : ∀ g h : G, μ (QuotientGroup.mk g) (QuotientGroup.mk h) =
        QuotientGroup.mk (g * (σ g)⁻¹ * σ h) := fun _ _ => rfl
    refine ⟨μ, hμ, ?_, ?_, ?_, ?_⟩
    · intro x
      induction x using QuotientGroup.induction_on with
      | H g => rw [hμ]; congr 1; group
    · intro x y
      induction x using QuotientGroup.induction_on with
      | H g =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        rw [hμ, hμ]; congr 1
        simp only [map_mul, map_inv, hσ]; group
    · intro x y z
      induction x using QuotientGroup.induction_on with
      | H g =>
      induction y using QuotientGroup.induction_on with
      | H h =>
      induction z using QuotientGroup.induction_on with
      | H l =>
        simp only [hμ]; congr 1
        simp only [map_mul, map_inv, hσ]; group
    · intro a x y
      induction x using QuotientGroup.induction_on with
      | H g =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        change μ (QuotientGroup.mk (a * g)) (QuotientGroup.mk (a * h)) = a • μ (QuotientGroup.mk g) (QuotientGroup.mk h)
        rw [hμ, hμ]
        change _ = QuotientGroup.mk (a * _)
        congr 1
        simp only [map_mul]; group
  · intro n k _
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP Q hQ
      change Matrix.IsSymm _
      have hQi : (Q⁻¹).1.IsSymm := by
        rw [Matrix.coe_units_inv]
        unfold Matrix.IsSymm
        rw [Matrix.transpose_nonsing_inv, hQ]
      unfold Matrix.IsSymm
      simp only [Units.val_mul, Matrix.transpose_mul]
      rw [show P.1.transpose = P.1 from hP, show (Q⁻¹).1.transpose = (Q⁻¹).1 from hQi, mul_assoc]
    · intro P _; group
    · intro P _ Q _; group
    · intro P _ Q _ R _; group
  · intro n
    dsimp only
    have key : ∀ x y : EuclideanSpace ℝ (Fin (n+1)), ‖x‖ = 1 →
        inner ℝ x ((2 * inner ℝ x y) • x - y) = (inner ℝ x y : ℝ) := by
      intro x y hx
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]; ring
    have iso : ∀ x a b : EuclideanSpace ℝ (Fin (n+1)), ‖x‖ = 1 →
        inner ℝ ((2 * inner ℝ x a) • x - a) ((2 * inner ℝ x b) • x - b) = (inner ℝ a b : ℝ) := by
      intro x a b hx
      simp only [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hx]
      rw [real_inner_comm x a]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [mem_sphere_zero_iff_norm] at *
      have h := iso x y y hx
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy] at h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h
    · fun_prop
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      rw [real_inner_self_eq_norm_sq, hx]
      module
    · intro x hx y _
      rw [mem_sphere_zero_iff_norm] at hx
      rw [key x y hx]; abel
    · intro x hx y _ z _
      rw [mem_sphere_zero_iff_norm] at hx
      rw [iso x y z hx]
      simp only [inner_sub_right, real_inner_smul_right]
      module
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
      intro y hy hyS h
      rw [mem_sphere_zero_iff_norm] at hyS
      have h1 : (inner ℝ x y : ℝ) • x = y := by
        have : (2:ℝ) • ((inner ℝ x y : ℝ) • x) = (2:ℝ) • y := by
          rw [smul_smul, two_smul ℝ y]
          exact sub_eq_iff_eq_add.1 h
        exact smul_right_injective _ (two_ne_zero) this
      have h2 := congrArg (‖·‖) h1
      simp only [norm_smul, hx, hyS, mul_one, Real.norm_eq_abs] at h2
      rcases (abs_eq zero_le_one).1 h2 with h3 | h3
      · rw [← h1, h3, one_smul]
      · rw [h3, neg_one_smul] at h1
        rw [Metric.mem_ball, ← h1, dist_eq_norm] at hy
        have : -x - x = (-2:ℝ) • x := by module
        rw [this, norm_smul, hx] at hy
        norm_num at hy
