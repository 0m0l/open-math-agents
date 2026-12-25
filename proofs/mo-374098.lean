import OMAStatements.S_mo_374098

open Set

private theorem interval_max (f : ℝ → ℝ) (a b : ℝ) (hf : ContDiff ℝ 2 f)
    (h : ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x) :
    ∀ x ∈ Icc a b, f x ≤ max (f a) (f b) := by
  intro x hx
  have hc : ConvexOn ℝ (Icc a b) f := by
    refine convexOn_of_deriv2_nonneg (convex_Icc a b) hf.continuous.continuousOn
      (hf.differentiable (by norm_num)).differentiableOn
      hf.differentiable_deriv_two.differentiableOn ?_
    rw [interior_Icc]
    exact h
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
  · have : x = a := le_antisymm (hx.2.trans_eq hab.symm) hx.1
    subst x
    exact le_max_left _ _
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let u := (b - x) / (b - a)
  let v := (x - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp
    <;> ring
  have hux : u * a + v * b = x := by
    dsimp [u, v]
    field_simp
    <;> ring
  have hg := hc.2 ha hb hu hv huv
  simp only [smul_eq_mul, hux] at hg
  calc
    f x ≤ u * f a + v * f b := hg
    _ ≤ u * max (f a) (f b) + v * max (f a) (f b) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
    _ = max (f a) (f b) := by rw [← add_mul, huv, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_374098.main := by
  refine ⟨?_, ?_, (fun f a b _ => interval_max f a b), ?_⟩
  · intro a₁ a₂ b₁ b₂ lam _ ha₂ hlam
    have hd : 0 < lam * a₂ - a₁ := sub_pos.mpr ((div_lt_iff₀ ha₂).mp hlam)
    let R := max 1 ((b₁ - lam * b₂ + 1) / (lam * a₂ - a₁))
    refine ⟨R, le_trans zero_le_one (le_max_left _ _), ?_⟩
    intro r hr
    have h1 : 1 ≤ r := (le_max_left _ _).trans hr
    have h2 : b₁ - lam * b₂ + 1 ≤ r * (lam * a₂ - a₁) :=
      (div_le_iff₀ hd).mp ((le_max_right _ _).trans hr)
    have h3 : 0 ≤ (r ^ 2 - r) * (lam * a₂ - a₁) := by
      apply mul_nonneg _ hd.le
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ r by linarith)]
    nlinarith only [h2, h3]
  · intro β dβ s H₁ H₂ hβ
    refine ⟨?_, fun hd hH => mul_nonneg hd (sub_nonneg.mpr hH)⟩
    have h := (((hasDerivAt_const s (1 : ℝ)).sub hβ).mul_const H₁).add (hβ.mul_const H₂)
    rw [show dβ * (H₂ - H₁) = (0 - dβ) * H₁ + dβ * H₂ by ring]
    exact h
  · intro f a b c M hab hc hf ha hb h x hx
    by_contra! hxM
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
    have hyM : M < f y := hxM.trans_le (hmax hx)
    have hyi : y ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
      · intro e
        exact (not_lt_of_ge ha) (e ▸ hyM)
      · intro e
        exact (not_lt_of_ge hb) (e ▸ hyM)
    have hopen : IsOpen {z : ℝ | M < f z} := isOpen_lt continuous_const hf.continuous
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_Ioo.inter hopen).mem_nhds ⟨hyi, hyM⟩)
    have hconv : StrictConvexOn ℝ (Ioo l u) f := by
      refine strictConvexOn_of_deriv2_pos' (convex_Ioo l u) hf.continuous.continuousOn ?_
      intro z hz
      have hz' := hsub hz
      exact (mul_pos hc (sub_pos.mpr hz'.2)).trans_le (h z hz'.1)
    let d := min (y - l) (u - y) / 2
    have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hlu.1) (sub_pos.mpr hlu.2))
    have hdl : d < y - l := by
      have := min_le_left (y - l) (u - y)
      dsimp [d] at hd ⊢
      linarith
    have hdu : d < u - y := by
      have := min_le_right (y - l) (u - y)
      dsimp [d] at hd ⊢
      linarith
    have hl : y - d ∈ Ioo l u := ⟨by linarith, by linarith [hlu.2]⟩
    have hu : y + d ∈ Ioo l u := ⟨by linarith [hlu.1], by linarith⟩
    have hmid := hconv.2 hl hu (show y - d ≠ y + d by linarith)
      (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * (y - d) + (1 / 2 : ℝ) * (y + d) = y by ring] at hmid
    have hleft : f (y - d) ≤ f y := hmax (Ioo_subset_Icc_self (hsub hl).1)
    have hright : f (y + d) ≤ f y := hmax (Ioo_subset_Icc_self (hsub hu).1)
    linarith
