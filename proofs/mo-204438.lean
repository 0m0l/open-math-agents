import OMAStatements.S_mo_204438

-- Credit: @Aryan-Poonacha (#86195) for the original proof and orthogonality argument.
-- Source: https://mathoverflow.net/questions/204438
-- See user75485's mean ergodic argument https://mathoverflow.net/a/211136.

open OMA.S_mo_204438
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

/-- A nonzero vector orthogonal to the range of `μ I - T`. -/
theorem exists_perp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ)
    (hnd : ¬ Dense (Set.range ⇑(μ • (1 : H →L[ℂ] H) - T))) :
    ∃ φ : H, φ ≠ 0 ∧ ∀ x, ⟪T x, φ⟫_ℂ = conj μ * ⟪x, φ⟫_ℂ := by
  set S := μ • (1 : H →L[ℂ] H) - T
  have hK : (LinearMap.range (S : H →ₗ[ℂ] H))ᗮ ≠ ⊥ := by
    intro h
    apply hnd
    have : (LinearMap.range (S : H →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.2 this
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hd
  obtain ⟨φ, hφK, hφ0⟩ := (Submodule.ne_bot_iff _).1 hK
  refine ⟨φ, hφ0, fun x => ?_⟩
  have := (Submodule.mem_orthogonal _ _).1 hφK _ (LinearMap.mem_range_self (S : H →ₗ[ℂ] H) x)
  change ⟪(μ • (1 : H →L[ℂ] H) - T) x, φ⟫_ℂ = 0 at this
  simp only [sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_left, inner_smul_left] at this
  linear_combination -this

theorem OMA.solution : type_of% @OMA.S_mo_204438.main := by
  intro H _ _ _ T ⟨C, hC⟩ μ ⟨hinj, hnd⟩
  change ‖μ‖ < 1
  by_contra! hμ
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hμ)
  obtain ⟨φ, hφ, hTφ⟩ := exists_perp T μ hnd
  let B := μ⁻¹ • T
  let v (n : ℕ) := (B ^ n) φ
  have step (n : ℕ) : v (n+1) = B (v n) := by
    simp only [v, pow_succ']
    rfl
  have fixed (n : ℕ) : ⟪v n, φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [step, show B = μ⁻¹ • T from rfl, smul_apply, inner_smul_left, hTφ,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ0, map_one, one_mul, ih]
  have bound (n : ℕ) : ‖v n‖ ≤ C * ‖φ‖ := by
    refine ((B ^ n).le_opNorm φ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [show B = μ⁻¹ • T from rfl, smul_pow, norm_smul, norm_pow, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hμ))).trans (hC n)
  -- Injectivity makes the range of the adjoint dense.
  let S := B - 1
  have hk : S.ker = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    change x = 0
    apply hinj
    have hb : μ⁻¹ • T x = x := sub_eq_zero.mp (show μ⁻¹ • T x - x = 0 from hx)
    have ht : T x = μ • x := by simpa [hμ0] using congrArg (μ • ·) hb
    simp [ht]
  have hd : Dense (↑(adjoint S).range : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← S.orthogonal_ker, hk,
      Submodule.bot_orthogonal_eq_top]
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hd.exists_mem_open
    (isOpen_lt (show Continuous (fun z => C * ‖φ‖ * ‖φ - z‖) by fun_prop)
      (continuous_const (y := ‖φ‖ ^ 2))) ⟨φ, by simp [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hφ)]⟩
  -- The bounded real pairing would have a uniformly positive increment.
  let f (n : ℕ) := (⟪v n, y⟫_ℂ).re
  have upper : BddAbove (Set.range f) := by
    refine ⟨C * ‖φ‖ * ‖y‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)))
  change C * ‖φ‖ * ‖φ - adjoint S y‖ < ‖φ‖ ^ 2 at hy
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self _ (sub_pos.mpr hy))
  have hn' := le_csSup upper (Set.mem_range_self (f := f) (n+1))
  have h := (Complex.re_le_norm ⟪v n, φ - adjoint S y⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)))
  have hsq : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖φ‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [inner_sub_right, fixed, adjoint_inner_right, show S (v n) = B (v n) - v n from rfl,
    ← step, inner_sub_left, Complex.sub_re, Complex.sub_re, hsq] at h
  unfold f at hn hn'
  linarith
