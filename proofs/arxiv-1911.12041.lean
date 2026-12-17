import OMAStatements.S_arxiv_1911_12041

open OMA.S_arxiv_1911_12041 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγ1 hT hz
  obtain ⟨z, hz⟩ := hz
  have hA : 0 < ‖A‖ ^ 2 := by
    rcases (sq_nonneg ‖A‖).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hγ1; linarith
  have hγA : γ * ‖A‖ ^ 2 ≤ 1 := by
    rw [lt_div_iff₀ hA] at hγ1; linarith
  have hadj : ∀ r : K, ‖A.adjoint r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 := by
    intro r
    have h1 : ‖A.adjoint r‖ ≤ ‖A‖ * ‖r‖ := by
      have := (A.adjoint).le_opNorm r
      rwa [ContinuousLinearMap.adjoint.norm_map A] at this
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  -- the cutter inequality for T at a point and a fixed point of T, in terms of the residual
  have cut : ∀ x w, T (A w) = A w →
      ‖A x - T (A x)‖ ^ 2 ≤ ⟪A x - T (A x), A x - A w⟫_ℝ := by
    intro x w hw
    have hc := hT.2 (A x) (A w) hw
    have e1 : T (A x) - A x = -(A x - T (A x)) := by abel
    have e2 : T (A x) - A w = (A x - A w) - (A x - T (A x)) := by abel
    rw [e1, e2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hc
    linarith
  refine ⟨⟨z, by simp [hz]⟩, fun x w hw => ?_⟩
  have hw' : T (A w) = A w := by
    have h1 : γ • A.adjoint (A w - T (A w)) = 0 := by
      have : w - γ • A.adjoint (A w - T (A w)) = w := hw
      rwa [sub_eq_self] at this
    have h2 : A.adjoint (A w - T (A w)) = 0 := (smul_eq_zero.1 h1).resolve_left hγ.ne'
    have h3 := cut w z hz
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, h2, inner_zero_left] at h3
    have h4 : ‖A w - T (A w)‖ = 0 := by nlinarith [norm_nonneg (A w - T (A w))]
    rw [norm_eq_zero, sub_eq_zero] at h4
    exact h4.symm
  have hc := cut x w hw'
  set r := A x - T (A x) with hr
  show ⟪(x - γ • A.adjoint r) - x, (x - γ • A.adjoint r) - w⟫_ℝ ≤ 0
  have e3 : (x - γ • A.adjoint r) - x = -(γ • A.adjoint r) := by abel
  have e4 : (x - γ • A.adjoint r) - w = (x - w) - γ • A.adjoint r := by abel
  rw [e3, e4, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left, map_sub,
    real_inner_self_eq_norm_sq]
  have hN := hadj r
  have hr0 : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg γ), mul_nonneg hγ.le hr0,
    mul_le_mul_of_nonneg_right hγA (mul_nonneg hγ.le hr0)]
