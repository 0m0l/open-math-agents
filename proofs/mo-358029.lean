import OMAStatements.S_mo_358029
open OMA.S_mo_358029 Complex
open scoped Real
theorem OMA.aux358029 (c : ℂ) (hper : exp (c * (2 * π)) = 1) (hc : c + I ≠ 0)
    (hper2 : exp ((c + I) * (2 * π)) = 1) :
    (∫ t in (0 : ℝ)..2 * π, ∫ s in (0 : ℝ)..2 * π,
      (G t s : ℂ) * (exp (c * s) * exp (I * t))) = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, ∀ u, F u = (G u 0 : ℂ) * exp (-(c * u)) :=
    ⟨_, fun _ => rfl⟩
  have hG : ∀ t s : ℝ, G t s = G (t - s) 0 := by
    intro t s; simp [G]
  have hGp : ∀ u : ℝ, G (u + 2 * π) 0 = G u 0 := by
    intro u
    unfold G
    have : (u + 2 * π - 0) / 2 = (u - 0) / 2 + π := by ring
    rw [this, Real.sin_add_pi, neg_sq]
  have hFp : Function.Periodic F (2 * π) := by
    intro u
    rw [hF, hF, hGp]
    congr 1
    have : -(c * ((u + 2 * π : ℝ) : ℂ)) = -(c * u) + -(c * (2 * π)) := by
      push_cast; ring
    rw [this, exp_add, exp_neg (c * (2 * π)), hper]
    simp
  have key : ∀ t : ℝ, (∫ s in (0 : ℝ)..2 * π,
      (G t s : ℂ) * (exp (c * s) * exp (I * t))) =
      (∫ u in (0 : ℝ)..2 * π, F u) * exp ((c + I) * t) := by
    intro t
    have e : ∀ s : ℝ, (G t s : ℂ) * (exp (c * s) * exp (I * t))
        = (fun u : ℝ => F u * exp ((c + I) * t)) (t - s) := by
      intro s
      simp only [hF]
      rw [hG t s, mul_assoc, ← exp_add, ← exp_add]
      congr 2
      push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => F u * exp ((c + I) * t)) t,
      intervalIntegral.integral_mul_const]
    congr 1
    have := hFp.intervalIntegral_add_eq (t - 2 * π) 0
    simpa using this
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  rw [show ((2 * π : ℝ) : ℂ) = 2 * π by push_cast; rfl, hper2]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_358029.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold G
    have hm : MeromorphicOn (fun s : ℝ => 4 * Real.sin ((t - s) / 2) ^ 2) (Set.uIcc 0 (2 * π)) := by
      intro x _
      apply AnalyticAt.meromorphicAt
      fun_prop
    have h1 := hm.intervalIntegrable_log
    exact (h1.sub intervalIntegrable_const).const_mul _
  · have := OMA.aux358029 I (by
      rw [show I * (2 * (π : ℂ)) = 2 * π * I by ring]
      exact exp_two_pi_mul_I) (by
        intro h
        have := congrArg im h
        simp at this) (by
      rw [show (I + I) * (2 * (π : ℂ)) = ((2 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring]
      exact exp_nat_mul_two_pi_mul_I 2)
    exact this
  · have := OMA.aux358029 (2 * I) (by
      rw [show 2 * I * (2 * (π : ℂ)) = ((2 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring]
      exact exp_nat_mul_two_pi_mul_I 2) (by
        intro h
        have := congrArg im h
        simp at this
        norm_num at this) (by
      rw [show (2 * I + I) * (2 * (π : ℂ)) = ((3 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring]
      exact exp_nat_mul_two_pi_mul_I 3)
    exact this
