import OMAStatements.S_mo_374098
import Mathlib

open OMA.S_mo_374098

private lemma deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  have hd0 : deriv f x = 0 := hm.deriv_eq_zero
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  by_contra hpos
  push Not at hpos
  have hgt : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv f (x + h) := by
    have htend : Filter.Tendsto (fun h : ℝ => (deriv f (x + h) - deriv f x) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (deriv f) x)) := by
      simpa [div_eq_inv_mul] using (hf2 x).hasDerivAt.tendsto_slope_zero_right
    filter_upwards [htend.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with h hh hposh
    rw [hd0, sub_zero] at hh
    exact (div_pos_iff_of_pos_right hposh).mp hh
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp hgt
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hm
  obtain ⟨δ₂, hδ₂, h2⟩ := hm
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f (show x < x + δ by linarith)
    hf1.continuous.continuousOn hf1.differentiableOn
  have hpos_c : 0 < deriv f c := by
    have hmem : c - x ∈ Metric.ball (0 : ℝ) δ₁ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, sub_pos.mpr hc.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hc.1)]
      have : δ < δ₁ := by simp only [δ]; linarith [hδ₁, min_le_left δ₁ δ₂]
      linarith [hc.2]
    have hval : 0 < deriv f (x + (c - x)) := h1 hmem
    rwa [show x + (c - x) = c by ring] at hval
  have hle_end : f (x + δ) ≤ f x := h2 (by
    rw [Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ]
    simp only [δ]; linarith [hδ₂, min_le_right δ₁ δ₂])
  have hslope_le : (f (x + δ) - f x) / (x + δ - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_374098.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Quadratic-at-infinity rescaling threshold
    intro a₁ a₂ b₁ b₂ lam ha₁ ha₂ hlam
    have hgap : 0 < lam * a₂ - a₁ := by
      have := (div_lt_iff₀ ha₂).mp hlam; linarith
    refine ⟨Real.sqrt (max 0 ((b₁ - lam * b₂) / (lam * a₂ - a₁)) + 1), Real.sqrt_nonneg _, fun r hr => ?_⟩
    have hr_sq : max 0 ((b₁ - lam * b₂) / (lam * a₂ - a₁)) + 1 ≤ r ^ 2 := by
      calc max 0 ((b₁ - lam * b₂) / (lam * a₂ - a₁)) + 1
          = (Real.sqrt (max 0 ((b₁ - lam * b₂) / (lam * a₂ - a₁)) + 1)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    have hgt : (b₁ - lam * b₂) / (lam * a₂ - a₁) < r ^ 2 := by
      linarith [le_max_right 0 ((b₁ - lam * b₂) / (lam * a₂ - a₁))]
    have hmul := (div_lt_iff₀ hgap).mp hgt
    linarith
  · -- (2) Monotone continuation homotopy derivative
    intro β dβ s H₁ H₂ hβ
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub hβ).mul_const H₁
    have h2 := hβ.mul_const H₂
    have hs := h1.add h2
    have hv : (0 - dβ) * H₁ + dβ * H₂ = dβ * (H₂ - H₁) := by ring
    exact ⟨hv ▸ hs, fun hd hle => mul_nonneg hd (by linarith)⟩
  · -- (3) Exact 1D weak maximum principle for f'' ≥ 0 on [a, b]
    intro f a b hab hf hf2 x hx
    have hstrict : ∀ ε : ℝ, 0 < ε → f x + ε * x ^ 2 ≤
        max (f a + ε * a ^ 2) (f b + ε * b ^ 2) := fun ε hε => by
      let g : ℝ → ℝ := fun t => f t + ε * t ^ 2
      have hg_c2 : ContDiff ℝ 2 g := hf.add (contDiff_const.mul (contDiff_id.pow 2))
      have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
      obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_c2.continuous.continuousOn
      have hle_x : g x ≤ g x₀ := hmax hx
      by_cases hbd : x₀ = a ∨ x₀ = b
      · rcases hbd with rfl | rfl
        · exact hle_x.trans (le_max_left _ _)
        · exact hle_x.trans (le_max_right _ _)
      · have hint : x₀ ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hx₀.1 (fun h => hbd (Or.inl h.symm)),
           lt_of_le_of_ne hx₀.2 (fun h => hbd (Or.inr h))⟩
        have hloc : IsLocalMax g x₀ := hmax.isLocalMax (isOpen_Ioo.mem_nhds hint |> Filter.mem_of_superset <| Set.Ioo_subset_Icc_self)
        have hd2_le : deriv (deriv g) x₀ ≤ 0 := deriv2_nonpos_of_isLocalMax hg_c2 hloc
        have hd2_eq : deriv (deriv g) x₀ = deriv (deriv f) x₀ + 2 * ε := by
          have hd1 : deriv g = fun t => deriv f t + 2 * ε * t := funext fun t => by
            have h := ((hf.differentiable (by norm_num)) t).hasDerivAt.add ((hasDerivAt_pow 2 t).const_mul ε)
            have hv : deriv f t + ε * ((2 : ℕ) * t ^ (2 - 1)) = deriv f t + 2 * ε * t := by norm_num; ring
            exact (hv ▸ h).deriv
          rw [hd1]
          have h := (hf.differentiable_deriv_two x₀).hasDerivAt.add ((hasDerivAt_id' x₀).const_mul (2 * ε))
          have hv : deriv (deriv f) x₀ + 2 * ε * 1 = deriv (deriv f) x₀ + 2 * ε := by ring
          exact (hv ▸ h).deriv
        linarith [hf2 x₀ hint]
    by_contra hgt
    push Not at hgt
    set M := max (f a) (f b)
    set C := max (a ^ 2) (b ^ 2) + 1
    have hC : 0 < C := by positivity
    set ε := (f x - M) / (2 * C)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hbound := hstrict ε hε
    have ha_le : f a + ε * a ^ 2 ≤ M + ε * C := by
      have : a ^ 2 ≤ C := by linarith [le_max_left (a ^ 2) (b ^ 2)]
      nlinarith [le_max_left (f a) (f b)]
    have hb_le : f b + ε * b ^ 2 ≤ M + ε * C := by
      have : b ^ 2 ≤ C := by linarith [le_max_right (a ^ 2) (b ^ 2)]
      nlinarith [le_max_right (f a) (f b)]
    have hmax_le : max (f a + ε * a ^ 2) (f b + ε * b ^ 2) ≤ M + ε * C := max_le ha_le hb_le
    have hx_ge : f x ≤ f x + ε * x ^ 2 := by nlinarith [sq_nonneg x]
    have hcalc : ε * C = (f x - M) / 2 := by dsimp only [ε]; field_simp [hC.ne']
    linarith
  · -- (4) Screened comparison maximum principle for f'' ≥ c (f - M)
    intro f a b c M hab hc hf hfa hfb hf2 x hx
    have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuous.continuousOn
    have hle_x : f x ≤ f x₀ := hmax hx
    by_cases hbd : x₀ = a ∨ x₀ = b
    · rcases hbd with rfl | rfl
      · exact hle_x.trans hfa
      · exact hle_x.trans hfb
    · have hint : x₀ ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hx₀.1 (fun h => hbd (Or.inl h.symm)),
         lt_of_le_of_ne hx₀.2 (fun h => hbd (Or.inr h))⟩
      have hloc : IsLocalMax f x₀ := hmax.isLocalMax (isOpen_Ioo.mem_nhds hint |> Filter.mem_of_superset <| Set.Ioo_subset_Icc_self)
      have hd2_le : deriv (deriv f) x₀ ≤ 0 := deriv2_nonpos_of_isLocalMax hf hloc
      have hge := hf2 x₀ hint
      have : f x₀ ≤ M := by nlinarith
      exact hle_x.trans this
