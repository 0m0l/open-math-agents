import OMAStatements.S_mo_346037
import Mathlib

open scoped RealInnerProductSpace Matrix

theorem OMA.solution : type_of% @OMA.S_mo_346037.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ K hσ hK
    have hwd : ∀ g₁ h₁ g₂ h₂ : G,
        QuotientGroup.leftRel K g₁ g₂ →
        QuotientGroup.leftRel K h₁ h₂ →
        QuotientGroup.mk (s := K) (g₁ * (σ g₁)⁻¹ * σ h₁) =
          QuotientGroup.mk (s := K) (g₂ * (σ g₂)⁻¹ * σ h₂) := by
      intro g₁ h₁ g₂ h₂ hg hh
      rw [QuotientGroup.leftRel_apply] at hg hh
      rw [QuotientGroup.eq]
      have hkg : σ (g₁⁻¹ * g₂) = g₁⁻¹ * g₂ := hK _ hg
      have hkh : σ (h₁⁻¹ * h₂) = h₁⁻¹ * h₂ := hK _ hh
      have hσg : (σ g₁)⁻¹ * σ g₂ = g₁⁻¹ * g₂ := by
        simpa [map_mul, map_inv] using hkg
      have hσh : (σ h₁)⁻¹ * σ h₂ = h₁⁻¹ * h₂ := by
        simpa [map_mul, map_inv] using hkh
      have hmul : (g₁ * (σ g₁)⁻¹ * σ h₁)⁻¹ * (g₂ * (σ g₂)⁻¹ * σ h₂) = h₁⁻¹ * h₂ := by
        calc (g₁ * (σ g₁)⁻¹ * σ h₁)⁻¹ * (g₂ * (σ g₂)⁻¹ * σ h₂)
            = (σ h₁)⁻¹ * (σ g₁ * (g₁⁻¹ * g₂) * (σ g₂)⁻¹) * σ h₂ := by group
          _ = (σ h₁)⁻¹ * (σ g₁ * ((σ g₁)⁻¹ * σ g₂) * (σ g₂)⁻¹) * σ h₂ := by rw [← hσg]
          _ = (σ h₁)⁻¹ * σ h₂ := by group
          _ = h₁⁻¹ * h₂ := hσh
      rw [hmul]
      exact hh
    let μ : (G ⧸ K) → (G ⧸ K) → (G ⧸ K) :=
      Quotient.lift₂ (fun g h => QuotientGroup.mk (g * (σ g)⁻¹ * σ h)) hwd
    refine ⟨μ, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro x
      refine QuotientGroup.induction_on x fun g => ?_
      change QuotientGroup.mk (g * (σ g)⁻¹ * σ g) = QuotientGroup.mk g
      congr 1; group
    · intro x y
      refine QuotientGroup.induction_on x fun g =>
        QuotientGroup.induction_on y fun h => ?_
      change QuotientGroup.mk (g * (σ g)⁻¹ * σ (g * (σ g)⁻¹ * σ h)) = QuotientGroup.mk h
      congr 1
      simp only [map_mul, map_inv, hσ]
      group
    · intro x y z
      refine QuotientGroup.induction_on x fun g =>
        QuotientGroup.induction_on y fun h =>
        QuotientGroup.induction_on z fun k => ?_
      change QuotientGroup.mk
          ((g * (σ g)⁻¹ * σ h) * (σ (g * (σ g)⁻¹ * σ h))⁻¹ * σ (g * (σ g)⁻¹ * σ k)) =
        QuotientGroup.mk
          (g * (σ g)⁻¹ * σ (h * (σ h)⁻¹ * σ k))
      congr 1
      simp only [map_mul, map_inv, hσ]
      group
    · intro g x y
      refine QuotientGroup.induction_on x fun a =>
        QuotientGroup.induction_on y fun b => ?_
      change QuotientGroup.mk ((g * a) * (σ (g * a))⁻¹ * σ (g * b)) =
        QuotientGroup.mk (g * (a * (σ a)⁻¹ * σ b))
      congr 1
      simp only [map_mul]
      group
  · intro n k _
    dsimp only
    have hinv_symm : ∀ Q : Matrix.GeneralLinearGroup (Fin n) k, Q.1.IsSymm → Q⁻¹.1.IsSymm := by
      intro Q hQ
      change Q⁻¹.1ᵀ = Q⁻¹.1
      have hmul : Q.1 * Q⁻¹.1 = 1 := by
        simp
      have htr : Q⁻¹.1ᵀ * Q.1 = 1 := by
        have := congrArg Matrix.transpose hmul
        rw [Matrix.transpose_mul, hQ.eq, Matrix.transpose_one] at this
        exact this
      calc Q⁻¹.1ᵀ = Q⁻¹.1ᵀ * (Q.1 * Q⁻¹.1) := by rw [hmul, mul_one]
        _ = (Q⁻¹.1ᵀ * Q.1) * Q⁻¹.1 := by rw [Matrix.mul_assoc]
        _ = Q⁻¹.1 := by rw [htr, one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP Q hQ
      change (P.1 * Q⁻¹.1 * P.1)ᵀ = P.1 * Q⁻¹.1 * P.1
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, (hinv_symm Q hQ).eq,
        Matrix.mul_assoc]
    · intro P _; group
    · intro P _ Q _; group
    · intro P _ Q _ R _; group
  · intro n
    dsimp only
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ⟪x, x⟫ = 1 := by
      intro x hx
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
      rw [real_inner_self_eq_norm_sq, hx1, one_pow]
    have hpres : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (2 * ⟪x, y⟫) • x - y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      intro x hx y hy
      rw [Metric.mem_sphere, dist_zero_right]
      have hx1 : ⟪x, x⟫ = 1 := hnorm x hx
      have hy1 : ⟪y, y⟫ = 1 := hnorm y hy
      have hsq : ‖(2 * ⟪x, y⟫) • x - y‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_comm y x]
        simp only [conj_trivial, hx1, hy1]
        ring
      nlinarith [norm_nonneg ((2 * ⟪x, y⟫) • x - y)]
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) => (2 * ⟪p.1, p.2⟫) • p.1 - p.2) := by
      have hi : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) => 2 * ⟪p.1, p.2⟫) :=
        continuous_const.mul (continuous_fst.inner continuous_snd)
      exact (hi.smul continuous_fst).sub continuous_snd
    have hL1 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (2 * ⟪x, x⟫) • x - x = x := by
      intro x hx
      rw [hnorm x hx, mul_one, two_smul, add_sub_cancel_right]
    have hL2 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (2 * ⟪x, (2 * ⟪x, y⟫) • x - y⟫) • x - ((2 * ⟪x, y⟫) • x - y) = y := by
      intro x hx y _
      rw [inner_sub_right, inner_smul_right, hnorm x hx, mul_one]
      have : 2 * (2 * ⟪x, y⟫ - ⟪x, y⟫) = 2 * ⟪x, y⟫ := by ring
      rw [this]
      abel
    have hL3 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (2 * ⟪(2 * ⟪x, y⟫) • x - y, (2 * ⟪x, z⟫) • x - z⟫) • ((2 * ⟪x, y⟫) • x - y) -
          ((2 * ⟪x, z⟫) • x - z) =
        (2 * ⟪x, (2 * ⟪y, z⟫) • y - z⟫) • x - ((2 * ⟪y, z⟫) • y - z) := by
      intro x hx y _ z _
      have hinner :
          ⟪(2 * ⟪x, y⟫) • x - y, (2 * ⟪x, z⟫) • x - z⟫ = ⟪y, z⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_comm y x]
        simp only [conj_trivial, hnorm x hx]
        ring
      rw [hinner, inner_sub_right, inner_smul_right]
      simp only [smul_sub, smul_smul]
      have hcoeff :
          (2 * ⟪y, z⟫ * (2 * ⟪x, y⟫)) • x - (2 * ⟪x, z⟫) • x =
          (2 * (2 * ⟪y, z⟫ * ⟪x, y⟫ - ⟪x, z⟫)) • x := by
        rw [← sub_smul]
        congr 1; ring
      calc (2 * ⟪y, z⟫ * (2 * ⟪x, y⟫)) • x - (2 * ⟪y, z⟫) • y - ((2 * ⟪x, z⟫) • x - z)
          = ((2 * ⟪y, z⟫ * (2 * ⟪x, y⟫)) • x - (2 * ⟪x, z⟫) • x) - ((2 * ⟪y, z⟫) • y - z) := by
              abel
        _ = (2 * (2 * ⟪y, z⟫ * ⟪x, y⟫ - ⟪x, z⟫)) • x - ((2 * ⟪y, z⟫) • y - z) := by
              rw [hcoeff]
    have hL4 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ∃ U ∈ nhds x, ∀ y ∈ U, y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        (2 * ⟪x, y⟫) • x - y = y → y = x := by
      intro x hx
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, fun y hy hys hfix => ?_⟩
      have h2y : (2 : ℝ) • y = (2 * ⟪x, y⟫) • x := by
        rw [two_smul]
        have := congrArg (fun v => v + y) hfix
        simpa [sub_add_cancel] using this.symm
      have hyeq : y = ⟪x, y⟫ • x := by
        have := congrArg (fun v => (2⁻¹ : ℝ) • v) h2y
        simpa [smul_smul] using this
      have habs : |⟪x, y⟫| = 1 := by
        have hn := congrArg norm hyeq
        have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
        have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hys
        simpa [norm_smul, Real.norm_eq_abs, hx1, hy1] using hn.symm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
      · simpa [h1] using hyeq
      · exfalso
        have hneg : y = -x := by simpa [hm1] using hyeq
        have hdist : dist y x < 1 := Metric.mem_ball.mp hy
        have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
        rw [hneg, dist_eq_norm, show -x - x = (-2 : ℝ) • x by rw [neg_smul, two_smul]; abel,
          norm_smul, Real.norm_eq_abs, hx1] at hdist
        norm_num at hdist
    exact ⟨hpres, hcont, hL1, hL2, hL3, hL4⟩
