import OMAStatements.S_mo_264454

open OMA.S_mo_264454
open Set Filter Topology

namespace OMA.P_mo_264454

-- Section 1: Basic properties and ODE uniqueness for the real Van der Pol system

lemma rs_continuous_x {x y : ℝ → ℝ} (h : IsRealSolution x y) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt

lemma rs_continuous_y {x y : ℝ → ℝ} (h : IsRealSolution x y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt

lemma rs_shift {x y : ℝ → ℝ} (h : IsRealSolution x y) (c : ℝ) :
    IsRealSolution (fun t => x (t + c)) (fun t => y (t + c)) := by
  intro t
  exact ⟨HasDerivAt.comp_add_const t c (h (t + c)).1, HasDerivAt.comp_add_const t c (h (t + c)).2⟩

lemma rs_neg {x y : ℝ → ℝ} (h : IsRealSolution x y) :
    IsRealSolution (fun t => -x t) (fun t => -y t) := by
  intro t
  show HasDerivAt (fun t => -x t) (-y t - ((-x t) ^ 3 - -x t)) t ∧ HasDerivAt (fun t => -y t) (-(-x t)) t
  have h1 : HasDerivAt (fun t => -x t) (-(y t - (x t ^ 3 - x t))) t := (h t).1.neg
  have h2 : HasDerivAt (fun t => -y t) (-(-x t)) t := (h t).2.neg
  exact ⟨h1.congr_deriv (by ring), h2⟩

lemma rs_scale_sign {x y : ℝ → ℝ} (h : IsRealSolution x y) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    IsRealSolution (fun t => σ * x t) (fun t => σ * y t) := by
  rcases hσ with rfl | rfl
  · simpa using h
  · simpa using rs_neg h

lemma ev_within {P : ℝ → Prop} {s : Set ℝ} {a : ℝ} (h : ∀ᶠ t in 𝓝[s] a, P t) :
    ∃ ε > 0, ∀ ⦃y : ℝ⦄, y ∈ Metric.ball a ε → y ∈ s → P y := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨ε, hε, fun y hy hys => hsub ⟨hy, hys⟩⟩

lemma neg_of_inv_mul_neg {a b : ℝ} (ha : 0 < a) (h : a⁻¹ * b < 0) : b < 0 := by
  by_contra hc
  have h1 : 0 ≤ a⁻¹ * b := mul_nonneg (inv_pos.mpr ha).le (not_lt.mp hc)
  linarith

lemma pos_of_inv_mul_neg {a b : ℝ} (ha : a < 0) (h : a⁻¹ * b < 0) : 0 < b := by
  by_contra hc
  have h1 : 0 ≤ a⁻¹ * b := mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr ha).le (not_lt.mp hc)
  linarith

lemma real_vdp_lipschitz (M : ℝ) (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal (3 * M ^ 2 + 2))
      (fun p : ℝ × ℝ => (p.2 - (p.1 ^ 3 - p.1), -p.1))
      (Metric.closedBall (0 : ℝ × ℝ) M) := by
  intro p hp q hq
  rw [Metric.mem_closedBall, dist_zero_right] at hp hq
  have hp1 : |p.1| ≤ M := (le_max_left _ _).trans hp
  have hq1 : |q.1| ≤ M := (le_max_left _ _).trans hq
  rw [edist_dist, edist_dist]
  have hK : 0 ≤ 3 * M ^ 2 + 2 := by positivity
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK,
    ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [Prod.dist_eq, Prod.dist_eq]
  have h1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have h2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hcube : |p.1 ^ 3 - q.1 ^ 3| ≤ 3 * M ^ 2 * |p.1 - q.1| := by
    have hfac : p.1 ^ 3 - q.1 ^ 3 = (p.1 - q.1) * (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2) := by ring
    rw [hfac, abs_mul]
    have hsum : |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2| ≤ 3 * M ^ 2 := by
      calc |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2|
          ≤ |p.1 ^ 2 + p.1 * q.1| + |q.1 ^ 2| := abs_add_le _ _
        _ ≤ |p.1 ^ 2| + |p.1 * q.1| + |q.1 ^ 2| := by linarith [abs_add_le (p.1 ^ 2) (p.1 * q.1)]
        _ = |p.1| ^ 2 + |p.1| * |q.1| + |q.1| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
        _ ≤ M ^ 2 + M * M + M ^ 2 := by nlinarith [abs_nonneg p.1, abs_nonneg q.1]
        _ = 3 * M ^ 2 := by ring
    calc |p.1 - q.1| * |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2|
        ≤ |p.1 - q.1| * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = 3 * M ^ 2 * |p.1 - q.1| := by ring
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_le
  · have hdiff : (p.2 - (p.1 ^ 3 - p.1)) - (q.2 - (q.1 ^ 3 - q.1)) =
        (p.2 - q.2) - (p.1 ^ 3 - q.1 ^ 3) + (p.1 - q.1) := by ring
    rw [hdiff]
    calc |(p.2 - q.2) - (p.1 ^ 3 - q.1 ^ 3) + (p.1 - q.1)|
        ≤ |(p.2 - q.2) - (p.1 ^ 3 - q.1 ^ 3)| + |p.1 - q.1| := abs_add_le _ _
      _ ≤ |p.2 - q.2| + |p.1 ^ 3 - q.1 ^ 3| + |p.1 - q.1| := by
          linarith [abs_sub (p.2 - q.2) (p.1 ^ 3 - q.1 ^ 3)]
      _ ≤ |p.2 - q.2| + 3 * M ^ 2 * |p.1 - q.1| + |p.1 - q.1| := by linarith
      _ ≤ (3 * M ^ 2 + 2) * max |p.1 - q.1| |p.2 - q.2| := by
          nlinarith [le_max_left |p.1 - q.1| |p.2 - q.2|, le_max_right |p.1 - q.1| |p.2 - q.2|]
  · have hneg : -p.1 - -q.1 = -(p.1 - q.1) := by ring
    rw [hneg, abs_neg]
    nlinarith [abs_nonneg (p.1 - q.1), h1]

lemma real_sol_unique {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (h₁ : IsRealSolution x₁ y₁) (h₂ : IsRealSolution x₂ y₂)
    {t₀ : ℝ} (hx : x₁ t₀ = x₂ t₀) (hy : y₁ t₀ = y₂ t₀) :
    ∀ t : ℝ, x₁ t = x₂ t ∧ y₁ t = y₂ t := by
  intro t
  set a := min t t₀ - 1
  set b := max t t₀ + 1
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩
  let f : ℝ → ℝ × ℝ := fun s => (x₁ s, y₁ s)
  let g : ℝ → ℝ × ℝ := fun s => (x₂ s, y₂ s)
  have hf_cont : Continuous f := (rs_continuous_x h₁).prodMk (rs_continuous_y h₁)
  have hg_cont : Continuous g := (rs_continuous_x h₂).prodMk (rs_continuous_y h₂)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg_cont.continuousOn
  set M := max 0 (max M₁ M₂)
  have hM0 : 0 ≤ M := le_max_left _ _
  have heq : EqOn f g (Icc a b) := by
    apply ODE_solution_unique_of_mem_Icc
      (v := fun _ p => (p.2 - (p.1 ^ 3 - p.1), -p.1))
      (s := fun _ => Metric.closedBall 0 M)
      (K := Real.toNNReal (3 * M ^ 2 + 2))
    · intro _ _; exact real_vdp_lipschitz M hM0
    · exact ht₀
    · exact hf_cont.continuousOn
    · intro s _; exact (h₁ s).1.prodMk (h₁ s).2
    · intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM₁ s (Ioo_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hg_cont.continuousOn
    · intro s _; exact (h₂ s).1.prodMk (h₂ s).2
    · intro s hs
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM₂ s (Ioo_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact Prod.ext hx hy
  have := heq ht
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma real_sol_ne_zero {x y : ℝ → ℝ} (h : IsRealSolution x y)
    (hnc : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) :
    ∀ t : ℝ, x t ≠ 0 ∨ y t ≠ 0 := by
  intro t
  by_contra h0
  push_neg at h0
  have hz : IsRealSolution (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
    intro s; refine ⟨?_, ?_⟩ <;> simpa using hasDerivAt_const s (0 : ℝ)
  have hall := real_sol_unique h hz h0.1 h0.2
  apply hnc
  intro s
  exact ⟨(hall s).1.trans (hall 0).1.symm, (hall s).2.trans (hall 0).2.symm⟩

lemma real_sol_deriv_ne_zero {x y : ℝ → ℝ} (h : IsRealSolution x y)
    (hnc : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) (t : ℝ) :
    (y t - (x t ^ 3 - x t)) ≠ 0 ∨ (-x t) ≠ 0 := by
  by_contra h0
  push_neg at h0
  have hx0 : x t = 0 := by linarith [h0.2]
  have hy0 : y t = 0 := by
    have := h0.1
    rw [hx0] at this
    linarith
  rcases real_sol_ne_zero h hnc t with h1 | h2
  · exact h1 hx0
  · exact h2 hy0

lemma exists_zero_x_pos_y {x y : ℝ → ℝ} {p : ℝ} (h : IsRealSolution x y)
    (hp : 0 < p) (hper : ∀ t, x (t + p) = x t ∧ y (t + p) = y t)
    (hnc : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) :
    ∃ t₀ : ℝ, x t₀ = 0 ∧ 0 < y t₀ := by
  have hy_per : Function.Periodic y p := fun t => (hper t).2
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le)
    (rs_continuous_y h).continuousOn
  have hmax : IsMaxOn y univ t₀ := by
    intro t _
    have hmem : t - ⌊t / p⌋ * p ∈ Icc 0 p := by
      have h1 : (⌊t / p⌋ : ℝ) ≤ t / p := Int.floor_le (t / p)
      have h2 : t / p < (⌊t / p⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / p)
      constructor
      · have := (le_div_iff₀ hp).mp h1; linarith
      · have := (div_lt_iff₀ hp).mp h2; linarith
    have heq : y (t - ⌊t / p⌋ * p) = y t := by
      have hsub : t - ⌊t / p⌋ * p = t + (-⌊t / p⌋ : ℤ) • p := by
        simp [zsmul_eq_mul]; ring
      rw [hsub, hy_per.zsmul]
    show y t ≤ y t₀
    rw [← heq]
    exact ht₀_max hmem
  have hlmax : IsLocalMax y t₀ := hmax.isLocalMax Filter.univ_mem
  have hx0 : x t₀ = 0 := by
    have h0 := hlmax.hasDerivAt_eq_zero (h t₀).2
    linarith
  have hy_ne : y t₀ ≠ 0 := by
    rcases real_sol_ne_zero h hnc t₀ with h1 | h2
    · exact absurd hx0 h1
    · exact h2
  refine ⟨t₀, hx0, ?_⟩
  by_contra hyle
  push_neg at hyle
  have hylt : y t₀ < 0 := lt_of_le_of_ne hyle hy_ne
  have hxd : HasDerivAt x (y t₀) t₀ := by
    have := (h t₀).1
    rw [hx0] at this
    simpa using this
  have hev : ∀ᶠ t in 𝓝[<] t₀, 0 < x t := by
    have hslope := hxd.tendsto_slope_zero_left
    have hneg : ∀ᶠ s in 𝓝[<] (0 : ℝ), s⁻¹ • (x (t₀ + s) - x t₀) < 0 :=
      hslope.eventually (Iio_mem_nhds hylt)
    have hshift : Tendsto (fun t => t - t₀) (𝓝[<] t₀) (𝓝[<] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => t - t₀) := continuous_id.sub continuous_const
        have hc2 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 (t₀ - t₀)) := hc.continuousAt
        rw [sub_self] at hc2
        exact hc2.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => by
          show t - t₀ < 0
          exact sub_neg.mpr ht
    filter_upwards [hshift.eventually hneg, self_mem_nhdsWithin] with t ht htlt
    have hsub : t - t₀ < 0 := sub_neg.mpr htlt
    rw [add_sub_cancel, hx0, sub_zero, smul_eq_mul] at ht
    exact pos_of_inv_mul_neg hsub ht
  replace hev := ev_within hev
  obtain ⟨ε, hε, hball⟩ := hev
  have hanti : StrictAntiOn y (Icc (t₀ - ε / 2) t₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rs_continuous_y h).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(h t).2.deriv]
    have hmem : t ∈ Metric.ball t₀ ε ∩ Iio t₀ := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    linarith [hball hmem.1 hmem.2]
  have hlt_y : y t₀ < y (t₀ - ε / 2) :=
    hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith [isMaxOn_iff.mp hmax _ (mem_univ (t₀ - ε / 2))]

-- Section 2: Proof that the Floquet integral `∫₀ᵖ (1 - 3 x(t)²) dt` is negative

lemma arc_compare {X₁ Y₁ X₂ Y₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsRealSolution X₁ Y₁) (h₂ : IsRealSolution X₂ Y₂)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hX₁0 : X₁ a₁ = 0) (hX₁1 : X₁ b₁ = 0) (hX₁pos : ∀ t ∈ Ioo a₁ b₁, 0 < X₁ t)
    (hX₂0 : X₂ a₂ = 0) (hX₂1 : X₂ b₂ = 0) (hX₂pos : ∀ t ∈ Ioo a₂ b₂, 0 < X₂ t)
    (hY₁a : 0 < Y₁ a₁) (hY₁b : Y₁ b₁ < 0) (hY₂a : 0 < Y₂ a₂) (hY₂b : Y₂ b₂ < 0)
    (hlt : Y₁ a₁ < Y₂ a₂) :
    -Y₁ b₁ < -Y₂ b₂ := by
  have hanti₁ : StrictAntiOn Y₁ (Icc a₁ b₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rs_continuous_y h₁).continuousOn
    intro t ht; rw [interior_Icc] at ht; rw [(h₁ t).2.deriv]; linarith [hX₁pos t ht]
  have hanti₂ : StrictAntiOn Y₂ (Icc a₂ b₂) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rs_continuous_y h₂).continuousOn
    intro t ht; rw [interior_Icc] at ht; rw [(h₂ t).2.deriv]; linarith [hX₂pos t ht]
  -- Build homeomorphisms between `Icc a_i b_i` and `Icc (Y_i b_i) (Y_i a_i)`
  have himg₁ : Y₁ '' Icc a₁ b₁ = Icc (Y₁ b₁) (Y₁ a₁) := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hanti₁.antitoneOn ht ⟨hab₁.le, le_rfl⟩ ht.2,
             hanti₁.antitoneOn ⟨le_rfl, hab₁.le⟩ ht ht.1⟩
    · exact intermediate_value_Icc' hab₁.le (rs_continuous_y h₁).continuousOn
  have himg₂ : Y₂ '' Icc a₂ b₂ = Icc (Y₂ b₂) (Y₂ a₂) := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hanti₂.antitoneOn ht ⟨hab₂.le, le_rfl⟩ ht.2,
             hanti₂.antitoneOn ⟨le_rfl, hab₂.le⟩ ht ht.1⟩
    · exact intermediate_value_Icc' hab₂.le (rs_continuous_y h₂).continuousOn
  have hbij₁ : BijOn Y₁ (Icc a₁ b₁) (Icc (Y₁ b₁) (Y₁ a₁)) :=
    ⟨fun t ht => himg₁ ▸ mem_image_of_mem Y₁ ht, hanti₁.injOn, himg₁.superset⟩
  have hbij₂ : BijOn Y₂ (Icc a₂ b₂) (Icc (Y₂ b₂) (Y₂ a₂)) :=
    ⟨fun t ht => himg₂ ▸ mem_image_of_mem Y₂ ht, hanti₂.injOn, himg₂.superset⟩
  let e₁ : Icc a₁ b₁ ≃ₜ Icc (Y₁ b₁) (Y₁ a₁) :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij₁.equiv Y₁)
      ((rs_continuous_y h₁).comp continuous_subtype_val |>.subtype_mk _)
  let e₂ : Icc a₂ b₂ ≃ₜ Icc (Y₂ b₂) (Y₂ a₂) :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij₂.equiv Y₂)
      ((rs_continuous_y h₂).comp continuous_subtype_val |>.subtype_mk _)
  by_contra hge
  push_neg at hge
  have hle : Y₁ b₁ ≤ Y₂ b₂ := by linarith
  have hsub₁ : Icc (Y₂ b₂) (Y₁ a₁) ⊆ Icc (Y₁ b₁) (Y₁ a₁) := fun u hu => ⟨hle.trans hu.1, hu.2⟩
  have hsub₂ : Icc (Y₂ b₂) (Y₁ a₁) ⊆ Icc (Y₂ b₂) (Y₂ a₂) := fun u hu => ⟨hu.1, hu.2.trans hlt.le⟩
  let g₁ : Icc (Y₂ b₂) (Y₁ a₁) → ℝ := fun u => X₁ (e₁.symm ⟨u.1, hsub₁ u.2⟩).1
  let g₂ : Icc (Y₂ b₂) (Y₁ a₁) → ℝ := fun u => X₂ (e₂.symm ⟨u.1, hsub₂ u.2⟩).1
  have hg₁_cont : Continuous g₁ :=
    (rs_continuous_x h₁).comp (continuous_subtype_val.comp (e₁.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  have hg₂_cont : Continuous g₂ :=
    (rs_continuous_x h₂).comp (continuous_subtype_val.comp (e₂.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  have he₁_val : ∀ u : Icc (Y₁ b₁) (Y₁ a₁), Y₁ (e₁.symm u).1 = u.1 := fun u =>
    congrArg Subtype.val (e₁.apply_symm_apply u)
  have he₂_val : ∀ u : Icc (Y₂ b₂) (Y₂ a₂), Y₂ (e₂.symm u).1 = u.1 := fun u =>
    congrArg Subtype.val (e₂.apply_symm_apply u)
  have hinterval : Y₂ b₂ ≤ Y₁ a₁ := by linarith
  -- Evaluate `g₂ - g₁` at endpoints `Y₂ b₂` and `Y₁ a₁`
  let u_lo : Icc (Y₂ b₂) (Y₁ a₁) := ⟨Y₂ b₂, le_rfl, hinterval⟩
  let u_hi : Icc (Y₂ b₂) (Y₁ a₁) := ⟨Y₁ a₁, hinterval, le_rfl⟩
  have hg₁_hi : g₁ u_hi = 0 := by
    have : (e₁.symm ⟨Y₁ a₁, hsub₁ u_hi.2⟩).1 = a₁ :=
      hanti₁.injOn (e₁.symm _).2 ⟨le_rfl, hab₁.le⟩ (he₁_val _)
    show X₁ (e₁.symm ⟨Y₁ a₁, hsub₁ u_hi.2⟩).1 = 0
    rw [this, hX₁0]
  have hg₂_lo : g₂ u_lo = 0 := by
    have : (e₂.symm ⟨Y₂ b₂, hsub₂ u_lo.2⟩).1 = b₂ :=
      hanti₂.injOn (e₂.symm _).2 ⟨hab₂.le, le_rfl⟩ (he₂_val _)
    show X₂ (e₂.symm ⟨Y₂ b₂, hsub₂ u_lo.2⟩).1 = 0
    rw [this, hX₂1]
  have hg₂_hi_pos : 0 < g₂ u_hi := by
    set t₂ := (e₂.symm ⟨Y₁ a₁, hsub₂ u_hi.2⟩).1
    have ht₂_mem : t₂ ∈ Icc a₂ b₂ := (e₂.symm _).2
    have hYt₂ : Y₂ t₂ = Y₁ a₁ := he₂_val _
    have hne_a : t₂ ≠ a₂ := fun heq => by rw [heq] at hYt₂; linarith
    have hne_b : t₂ ≠ b₂ := fun heq => by rw [heq] at hYt₂; linarith
    exact hX₂pos t₂ ⟨lt_of_le_of_ne ht₂_mem.1 hne_a.symm, lt_of_le_of_ne ht₂_mem.2 hne_b⟩
  have hg₁_lo_nonneg : 0 ≤ g₁ u_lo := by
    set t₁ := (e₁.symm ⟨Y₂ b₂, hsub₁ u_lo.2⟩).1
    have ht₁_mem : t₁ ∈ Icc a₁ b₁ := (e₁.symm _).2
    have hg : g₁ u_lo = X₁ t₁ := rfl
    rw [hg]
    by_cases ha : t₁ = a₁
    · exact le_of_eq (by rw [ha, hX₁0])
    · by_cases hb : t₁ = b₁
      · exact le_of_eq (by rw [hb, hX₁1])
      · exact (hX₁pos t₁ ⟨lt_of_le_of_ne ht₁_mem.1 (Ne.symm ha),
          lt_of_le_of_ne ht₁_mem.2 hb⟩).le
  -- Apply IVT to `u ↦ g₂ u - g₁ u` on `Icc (Y₂ b₂) (Y₁ a₁)`
  let hdiff : ℝ → ℝ := fun u =>
    if hu : u ∈ Icc (Y₂ b₂) (Y₁ a₁) then g₂ ⟨u, hu⟩ - g₁ ⟨u, hu⟩ else 0
  have hhdiff_cont : ContinuousOn hdiff (Icc (Y₂ b₂) (Y₁ a₁)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (Y₂ b₂) (Y₁ a₁)).domRestrict hdiff = fun u => g₂ u - g₁ u := by
      funext u
      show hdiff u = g₂ u - g₁ u
      exact dif_pos u.2
    rw [this]
    exact hg₂_cont.sub hg₁_cont
  have h0_mem : (0 : ℝ) ∈ Icc (hdiff (Y₂ b₂)) (hdiff (Y₁ a₁)) := by
    have hlo : hdiff (Y₂ b₂) = g₂ u_lo - g₁ u_lo := dif_pos u_lo.2
    have hhi : hdiff (Y₁ a₁) = g₂ u_hi - g₁ u_hi := dif_pos u_hi.2
    refine ⟨?_, ?_⟩
    · rw [hlo, hg₂_lo]; linarith
    · rw [hhi, hg₁_hi]; linarith
  obtain ⟨u, hu_mem, hu_z0⟩ := intermediate_value_Icc hinterval hhdiff_cont h0_mem
  have hu_z1 : hdiff u = g₂ ⟨u, hu_mem⟩ - g₁ ⟨u, hu_mem⟩ := dif_pos hu_mem
  have hu_zero : g₂ ⟨u, hu_mem⟩ = g₁ ⟨u, hu_mem⟩ := sub_eq_zero.mp (hu_z1 ▸ hu_z0)
  set s₁ := (e₁.symm ⟨u, hsub₁ hu_mem⟩).1
  set s₂ := (e₂.symm ⟨u, hsub₂ hu_mem⟩).1
  have hXs : X₁ s₁ = X₂ s₂ := hu_zero.symm
  have hYs : Y₁ s₁ = Y₂ s₂ := (he₁_val ⟨u, hsub₁ hu_mem⟩).trans (he₂_val ⟨u, hsub₂ hu_mem⟩).symm
  have hall := real_sol_unique (t₀ := 0) (rs_shift h₁ s₁) (rs_shift h₂ s₂)
    (by simpa using hXs) (by simpa using hYs)
  have hs₁_gt : a₁ < s₁ := by
    have hle₁ : a₁ ≤ s₁ := (e₁.symm _).2.1
    refine lt_of_le_of_ne hle₁ fun heq => ?_
    have hu_eq : u = Y₁ a₁ := (he₁_val ⟨u, hsub₁ hu_mem⟩).symm.trans (congrArg Y₁ heq.symm)
    have hg₂_eq : g₂ ⟨u, hu_mem⟩ = g₂ u_hi := by congr 1; exact Subtype.ext hu_eq
    have hg₁_eq : g₁ ⟨u, hu_mem⟩ = 0 := by
      show X₁ s₁ = 0
      rw [← heq]; exact hX₁0
    linarith [hu_zero, hg₂_eq, hg₁_eq, hg₂_hi_pos]
  have hs₂_gt : a₂ < s₂ := by
    have hle₂ : a₂ ≤ s₂ := (e₂.symm _).2.1
    refine lt_of_le_of_ne hle₂ fun heq => ?_
    have hu_eq : u = Y₂ a₂ := (he₂_val ⟨u, hsub₂ hu_mem⟩).symm.trans (congrArg Y₂ heq.symm)
    linarith [hu_mem.2, hu_eq, hlt]
  have hs₁_le : s₁ ≤ b₁ := (e₁.symm _).2.2
  have hs₂_le : s₂ ≤ b₂ := (e₂.symm _).2.2
  rcases lt_trichotomy (s₁ - a₁) (s₂ - a₂) with hlt' | heq' | hgt'
  · have hmem : a₁ - s₁ + s₂ ∈ Ioo a₂ b₂ := ⟨by linarith, by linarith⟩
    have := (hall (a₁ - s₁)).1
    simp only [sub_add_cancel] at this
    linarith [hX₁0, hX₂pos _ hmem, this]
  · have := (hall (a₁ - s₁)).2
    have harg : a₁ - s₁ + s₂ = a₂ := by linarith
    simp only [sub_add_cancel, harg] at this
    linarith [hlt, this]
  · have hmem : a₂ - s₂ + s₁ ∈ Ioo a₁ b₁ := ⟨by linarith, by linarith⟩
    have := (hall (a₂ - s₂)).1
    simp only [sub_add_cancel] at this
    linarith [hX₂0, hX₁pos _ hmem, this]

lemma half_loop_integral_neg {X Y : ℝ → ℝ} {a b : ℝ}
    (h : IsRealSolution X Y) (hab : a < b)
    (hX0 : X a = 0) (hX1 : X b = 0) (hXpos : ∀ t ∈ Ioo a b, 0 < X t)
    (hYa : 0 < Y a) (hYeq : Y b = -Y a) :
    ∫ t in a..b, (1 - 3 * X t ^ 2) < 0 := by
  let X' : ℝ → ℝ := fun t => Y t - (X t ^ 3 - X t)
  have hX'_cont : Continuous X' :=
    (rs_continuous_y h).sub (((rs_continuous_x h).pow 3).sub (rs_continuous_x h))
  have hX'_deriv : ∀ t, HasDerivAt X' (-X t - (3 * X t ^ 2 - 1) * X' t) t := by
    intro t
    have h1 := (h t).2
    have h2 : HasDerivAt (fun s => X s ^ 3 - X s) ((3 * X t ^ 2 - 1) * X' t) t :=
      (((h t).1.pow 3).sub (h t).1).congr_deriv (by simp only [X']; ring)
    exact (h1.sub h2).congr_deriv (by ring)
  -- Step 1: X exceeds 1 somewhere in (a, b)
  have hex_gt1 : ∃ s ∈ Ioo a b, 1 < X s := by
    by_contra hle1
    push_neg at hle1
    let E : ℝ → ℝ := fun t => (X t ^ 2 + Y t ^ 2) / 2
    have hE_deriv : ∀ t, HasDerivAt E (X t ^ 2 * (1 - X t ^ 2)) t := by
      intro t
      have h1 := ((h t).1.pow 2).add ((h t).2.pow 2)
      exact (h1.div_const 2).congr_deriv (by ring)
    have hE_mono : MonotoneOn E (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hE_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hE_deriv t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(hE_deriv t).deriv]
      have h1 : X t ≤ 1 := hle1 t ht
      have h0 : 0 ≤ X t := (hXpos t ht).le
      have h2 : X t ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg zero_le_one h0)]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have hEa_eq_Eb : E a = E b := by
      simp only [E, hX0, hX1, hYeq]; ring
    have hE_const : ∀ t ∈ Icc a b, E t = E a := fun t ht =>
      le_antisymm (hEa_eq_Eb ▸ hE_mono ht ⟨hab.le, le_rfl⟩ ht.2)
        (hE_mono ⟨le_rfl, hab.le⟩ ht ht.1)
    have hX_near : ∃ s ∈ Ioo a b, 0 < X s ∧ X s < 1 := by
      have hcont : ContinuousAt X a := (rs_continuous_x h).continuousAt
      have hev := hcont.eventually (Iio_mem_nhds (by rw [hX0]; norm_num : X a < 1))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      set s := a + min (ε / 2) ((b - a) / 2)
      have hs_mem : s ∈ Ioo a b := ⟨by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))],
        by linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩
      refine ⟨s, hs_mem, hXpos s hs_mem, hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))]
      · linarith [min_le_left (ε / 2) ((b - a) / 2)]
    obtain ⟨s, hs_mem, hs0, hs1⟩ := hX_near
    have hderiv0 : deriv E s = 0 := by
      have hloc : E =ᶠ[𝓝 s] fun _ => E a := by
        filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with t ht
        exact hE_const t (Ioo_subset_Icc_self ht)
      rw [hloc.deriv_eq, deriv_const]
    rw [(hE_deriv s).deriv] at hderiv0
    have h2 : X s ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hs1) (add_pos zero_lt_one hs0)]
    have h3 : 0 < X s ^ 2 * (1 - X s ^ 2) := mul_pos (pow_pos hs0 2) (by linarith)
    linarith
  -- Step 2: Global maximum `t_max` of `X` on `Icc a b`
  obtain ⟨t_max, ht_max_mem, ht_max_is⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    (rs_continuous_x h).continuousOn
  obtain ⟨s₁, hs₁_mem, hs₁_gt1⟩ := hex_gt1
  have hX_tmax_gt1 : 1 < X t_max := lt_of_lt_of_le hs₁_gt1 (isMaxOn_iff.mp ht_max_is _ (Ioo_subset_Icc_self hs₁_mem))
  have ht_max_ioo : t_max ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne ht_max_mem.1 fun heq => by linarith [heq ▸ hX0],
            lt_of_le_of_ne ht_max_mem.2 fun heq => by linarith [heq ▸ hX1]⟩
  have hX'_tmax : X' t_max = 0 :=
    (ht_max_is.isLocalMax (Icc_mem_nhds ht_max_ioo.1 ht_max_ioo.2)).hasDerivAt_eq_zero (h t_max).1
  -- Step 3: `t_max` is the ONLY zero of `X'` in `Ioo a b`
  have hX'_unique : ∀ t ∈ Ioo a b, X' t = 0 → t = t_max := by
    intro t ht hX't
    by_contra hne
    -- Between two zeros `u < v` of `X'` in `Ioo a b`, `X` has an interior local minimum where `X'' < 0`
    have hno_two : ∀ u v, u ∈ Ioo a b → v ∈ Ioo a b → u < v → X' u = 0 → X' v = 0 → False := by
      intro u v hu hv huv hX'u hX'v
      have hX''u : HasDerivAt X' (-X u) u := by simpa [hX'u] using hX'_deriv u
      have hX''v : HasDerivAt X' (-X v) v := by simpa [hX'v] using hX'_deriv v
      -- `X` is strictly decreasing just right of `u` and strictly increasing just left of `v`
      have hru : ∃ r ∈ Ioo u v, X r < X u := by
        have hslope := hX''u.tendsto_slope_zero_right
        have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (X' (u + s) - X' u) < 0 :=
          hslope.eventually (Iio_mem_nhds (by linarith [hXpos u hu]))
        replace hneg := ev_within hneg
        obtain ⟨ε, hε, hball⟩ := hneg
        set r := u + min (ε / 2) ((v - u) / 2)
        have hru_gt : u < r := by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr huv))]
        have hrv_lt : r < v := by linarith [min_le_right (ε / 2) ((v - u) / 2)]
        have hanti : StrictAntiOn X (Icc u r) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rs_continuous_x h).continuousOn
          intro w hw
          rw [interior_Icc] at hw
          rw [(h w).1.deriv]
          have hs_mem : w - u ∈ Metric.ball 0 ε ∩ Ioi 0 := by
            refine ⟨?_, sub_pos.mpr hw.1⟩
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
            constructor
            · linarith [hw.1]
            · linarith [hw.2, min_le_left (ε / 2) ((v - u) / 2)]
          have hq := hball hs_mem.1 hs_mem.2
          rw [add_sub_cancel, hX'u, sub_zero, smul_eq_mul] at hq
          exact neg_of_inv_mul_neg (sub_pos.mpr hw.1) hq
        exact ⟨r, ⟨hru_gt, hrv_lt⟩, hanti ⟨le_rfl, hru_gt.le⟩ ⟨hru_gt.le, le_rfl⟩ hru_gt⟩
      have hlv : ∃ l ∈ Ioo u v, X l < X v := by
        have hslope := hX''v.tendsto_slope_zero_left
        have hneg : ∀ᶠ s in 𝓝[<] (0 : ℝ), s⁻¹ • (X' (v + s) - X' v) < 0 :=
          hslope.eventually (Iio_mem_nhds (by linarith [hXpos v hv]))
        replace hneg := ev_within hneg
        obtain ⟨ε, hε, hball⟩ := hneg
        set l := v - min (ε / 2) ((v - u) / 2)
        have hlu_gt : u < l := by linarith [min_le_right (ε / 2) ((v - u) / 2)]
        have hlv_lt : l < v := by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr huv))]
        have hmono : StrictMonoOn X (Icc l v) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (rs_continuous_x h).continuousOn
          intro w hw
          rw [interior_Icc] at hw
          rw [(h w).1.deriv]
          have hs_mem : w - v ∈ Metric.ball 0 ε ∩ Iio 0 := by
            refine ⟨?_, sub_neg.mpr hw.2⟩
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
            constructor
            · linarith [hw.1, min_le_left (ε / 2) ((v - u) / 2)]
            · linarith [hw.2]
          have hq := hball hs_mem.1 hs_mem.2
          rw [add_sub_cancel, hX'v, sub_zero, smul_eq_mul] at hq
          exact pos_of_inv_mul_neg (sub_neg.mpr hw.2) hq
        exact ⟨l, ⟨hlu_gt, hlv_lt⟩, hmono ⟨le_rfl, hlv_lt.le⟩ ⟨hlv_lt.le, le_rfl⟩ hlv_lt⟩
      obtain ⟨r, hr_mem, hXr⟩ := hru
      obtain ⟨l, hl_mem, hXl⟩ := hlv
      obtain ⟨t_min, ht_min_mem, ht_min_is⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr huv.le) (rs_continuous_x h).continuousOn
      have ht_min_ioo : t_min ∈ Ioo u v := by
        refine ⟨lt_of_le_of_ne ht_min_mem.1 fun heq => ?_,
                lt_of_le_of_ne ht_min_mem.2 fun heq => ?_⟩
        · have hmn := isMinOn_iff.mp ht_min_is _ (Ioo_subset_Icc_self hr_mem)
          rw [← heq] at hmn; linarith
        · have hmn := isMinOn_iff.mp ht_min_is _ (Ioo_subset_Icc_self hl_mem)
          rw [heq] at hmn; linarith
      have hX'_tmin : X' t_min = 0 :=
        (ht_min_is.isLocalMin (Icc_mem_nhds ht_min_ioo.1 ht_min_ioo.2)).hasDerivAt_eq_zero (h t_min).1
      have hX''_tmin : HasDerivAt X' (-X t_min) t_min := by simpa [hX'_tmin] using hX'_deriv t_min
      -- `X''(t_min) = -X(t_min) < 0` contradicts `t_min` being a local minimum of `X`
      have ht_min_ab : t_min ∈ Ioo a b := ⟨hu.1.trans ht_min_ioo.1, ht_min_ioo.2.trans hv.2⟩
      have hslope := hX''_tmin.tendsto_slope_zero_right
      have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (X' (t_min + s) - X' t_min) < 0 :=
        hslope.eventually (Iio_mem_nhds (by linarith [hXpos t_min ht_min_ab]))
      replace hneg := ev_within hneg
      obtain ⟨ε, hε, hball⟩ := hneg
      set r' := t_min + min (ε / 2) ((v - t_min) / 2)
      have hr'_gt : t_min < r' := by
        linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr ht_min_ioo.2))]
      have hr'_lt : r' < v := by linarith [min_le_right (ε / 2) ((v - t_min) / 2)]
      have hanti' : StrictAntiOn X (Icc t_min r') := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rs_continuous_x h).continuousOn
        intro w hw
        rw [interior_Icc] at hw
        rw [(h w).1.deriv]
        have hs_mem : w - t_min ∈ Metric.ball 0 ε ∩ Ioi 0 := by
          refine ⟨?_, sub_pos.mpr hw.1⟩
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
          constructor
          · linarith [hw.1]
          · linarith [hw.2, min_le_left (ε / 2) ((v - t_min) / 2)]
        have hq := hball hs_mem.1 hs_mem.2
        rw [add_sub_cancel, hX'_tmin, sub_zero, smul_eq_mul] at hq
        exact neg_of_inv_mul_neg (sub_pos.mpr hw.1) hq
      have hlt' : X r' < X t_min := hanti' ⟨le_rfl, hr'_gt.le⟩ ⟨hr'_gt.le, le_rfl⟩ hr'_gt
      linarith [isMinOn_iff.mp ht_min_is _ ⟨ht_min_ioo.1.le.trans hr'_gt.le, hr'_lt.le⟩]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_two t t_max ht ht_max_ioo hlt hX't hX'_tmax
    · exact hno_two t_max t ht_max_ioo ht hgt hX'_tmax hX't
  -- Step 4: Signs of `X'` on `[a, t_max)` and `(t_max, b]`
  have hX'_a : 0 < X' a := by simp only [X', hX0]; linarith
  have hX'_b : X' b < 0 := by simp only [X', hX1, hYeq]; linarith
  have hX'_pos_left : ∀ t ∈ Ico a t_max, 0 < X' t := by
    intro t ht
    by_contra hle
    push_neg at hle
    have h0_mem : (0 : ℝ) ∈ Icc (X' t) (X' a) := ⟨hle, hX'_a.le⟩
    obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc' ht.1 hX'_cont.continuousOn h0_mem
    have hs_ne_a : s ≠ a := fun heq => by linarith [heq ▸ hs0, hX'_a]
    have hs_ioo : s ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm hs_ne_a), (hs_mem.2.trans_lt ht.2).trans ht_max_ioo.2⟩
    have := hX'_unique s hs_ioo hs0
    linarith [hs_mem.2, ht.2]
  have hX'_neg_right : ∀ t ∈ Ioc t_max b, X' t < 0 := by
    intro t ht
    by_contra hge
    push_neg at hge
    have h0_mem : (0 : ℝ) ∈ Icc (X' b) (X' t) := ⟨hX'_b.le, hge⟩
    obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc' ht.2 hX'_cont.continuousOn h0_mem
    have hs_ne_b : s ≠ b := fun heq => by linarith [heq ▸ hs0, hX'_b]
    have hs_ioo : s ∈ Ioo a b :=
      ⟨ht_max_ioo.1.trans (ht.1.trans_le hs_mem.1), lt_of_le_of_ne hs_mem.2 hs_ne_b⟩
    have := hX'_unique s hs_ioo hs0
    linarith [hs_mem.1, ht.1]
  have hX_mono_left : StrictMonoOn X (Icc a t_max) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (rs_continuous_x h).continuousOn
    intro t ht; rw [interior_Icc] at ht; rw [(h t).1.deriv]; exact hX'_pos_left t ⟨ht.1.le, ht.2⟩
  have hX_anti_right : StrictAntiOn X (Icc t_max b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rs_continuous_x h).continuousOn
    intro t ht; rw [interior_Icc] at ht; rw [(h t).1.deriv]; exact hX'_neg_right t ⟨ht.1, ht.2.le⟩
  -- Step 5: Pick `c₁ ∈ (a, t_max)` and `c₂ ∈ (t_max, b)` where `X = 1`
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := intermediate_value_Icc ht_max_ioo.1.le (rs_continuous_x h).continuousOn
    (by rw [hX0]; exact ⟨by norm_num, hX_tmax_gt1.le⟩ : (1 : ℝ) ∈ Icc (X a) (X t_max))
  have hc₁_ioo : c₁ ∈ Ioo a t_max :=
    ⟨lt_of_le_of_ne hc₁_mem.1 fun heq => by linarith [heq ▸ hX0, hc₁_eq],
     lt_of_le_of_ne hc₁_mem.2 fun heq => by linarith [heq ▸ hX_tmax_gt1, hc₁_eq]⟩
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := intermediate_value_Icc' ht_max_ioo.2.le (rs_continuous_x h).continuousOn
    (by rw [hX1]; exact ⟨by norm_num, hX_tmax_gt1.le⟩ : (1 : ℝ) ∈ Icc (X b) (X t_max))
  have hc₂_ioo : c₂ ∈ Ioo t_max b :=
    ⟨lt_of_le_of_ne hc₂_mem.1 fun heq => by linarith [heq ▸ hX_tmax_gt1, hc₂_eq],
     lt_of_le_of_ne hc₂_mem.2 fun heq => by linarith [heq ▸ hX1, hc₂_eq]⟩
  -- Step 6: Define `W(t) = exp(∫_a^t (1 - 3 X^2))` and `Q(t) = Y(t) * W(t) / X'(t)`
  let f : ℝ → ℝ := fun t => 1 - 3 * X t ^ 2
  have hf_cont : Continuous f := continuous_const.sub (continuous_const.mul ((rs_continuous_x h).pow 2))
  let W : ℝ → ℝ := fun t => Real.exp (∫ s in a..t, f s)
  have hW_pos : ∀ t, 0 < W t := fun t => Real.exp_pos _
  have hW_deriv : ∀ t, HasDerivAt W (f t * W t) t := by
    intro t
    have hi : HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable a t)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    simpa [W, mul_comm] using hi.exp
  let Q : ℝ → ℝ := fun t => Y t * W t / X' t
  have hQ_deriv : ∀ t, X' t ≠ 0 →
      HasDerivAt Q (X t * (X t ^ 3 - X t) * W t / X' t ^ 2) t := by
    intro t hne
    have hnum : HasDerivAt (fun s => Y s * W s)
        ((-X t) * W t + Y t * (f t * W t)) t := (h t).2.mul (hW_deriv t)
    have hdiv := hnum.div (hX'_deriv t) hne
    refine hdiv.congr_deriv ?_
    have hX'def : X' t = Y t - (X t ^ 3 - X t) := rfl
    have hfdef : f t = 1 - 3 * X t ^ 2 := rfl
    rw [hfdef]
    congr 1
    rw [hX'def]; ring
  have hQ_eq : ∀ t, X' t = Y t → Y t ≠ 0 → Q t = W t := by
    intro t h1 h2
    show Y t * W t / X' t = W t
    rw [h1, mul_comm, mul_div_assoc, div_self h2, mul_one]
  have hX'_eq0 : ∀ t, X t = 0 → X' t = Y t := by
    intro t ht
    show Y t - (X t ^ 3 - X t) = Y t
    rw [ht]; ring
  have hX'_eq1 : ∀ t, X t = 1 → X' t = Y t := by
    intro t ht
    show Y t - (X t ^ 3 - X t) = Y t
    rw [ht]; ring
  -- On `[a, c₁]`: `Q' < 0` on `(a, c₁)` so `W c₁ = Q c₁ < Q a = W a`
  have hW_c1 : W c₁ < W a := by
    have hQ_anti : StrictAntiOn Q (Icc a c₁) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · apply ContinuousOn.div ((rs_continuous_y h).continuousOn.mul
          (fun t _ => (hW_deriv t).continuousAt.continuousWithinAt))
          hX'_cont.continuousOn
        intro t ht; exact (hX'_pos_left t ⟨ht.1, ht.2.trans_lt hc₁_ioo.2⟩).ne'
      · intro t ht
        rw [interior_Icc] at ht
        have hne : X' t ≠ 0 := (hX'_pos_left t ⟨ht.1.le, ht.2.trans hc₁_ioo.2⟩).ne'
        rw [(hQ_deriv t hne).deriv]
        have hXt_pos : 0 < X t := hXpos t ⟨ht.1, (ht.2.trans hc₁_ioo.2).trans ht_max_ioo.2⟩
        have hXt_lt1 : X t < 1 := hc₁_eq ▸ hX_mono_left ⟨ht.1.le, ht.2.le.trans hc₁_ioo.2.le⟩
          hc₁_mem ht.2
        have hfac : X t * (X t ^ 3 - X t) < 0 := by
          have h2 : X t ^ 3 - X t < 0 := by
            have h3 := mul_pos (mul_pos hXt_pos (sub_pos.mpr hXt_lt1)) (by linarith : (0 : ℝ) < 1 + X t)
            nlinarith [h3]
          exact mul_neg_of_pos_of_neg hXt_pos h2
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac (hW_pos t)) (sq_pos_of_ne_zero hne)
    have hlt := hQ_anti ⟨le_rfl, hc₁_ioo.1.le⟩ ⟨hc₁_ioo.1.le, le_rfl⟩ hc₁_ioo.1
    have hQa : Q a = W a := hQ_eq a (hX'_eq0 a hX0) hYa.ne'
    have hQc1 : Q c₁ = W c₁ := hQ_eq c₁ (hX'_eq1 c₁ hc₁_eq) (by
      rw [← hX'_eq1 c₁ hc₁_eq]; exact (hX'_pos_left c₁ ⟨hc₁_ioo.1.le, hc₁_ioo.2⟩).ne')
    linarith
  -- On `[c₁, c₂]`: `X ≥ 1` so `W' < 0` so `W c₂ < W c₁`
  have hW_c2 : W c₂ < W c₁ := by
    have hW_anti : StrictAntiOn W (Icc c₁ c₂) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t _ => (hW_deriv t).continuousAt.continuousWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(hW_deriv t).deriv]
      have hge1 : 1 ≤ X t := by
        rcases le_or_gt t t_max with hle | hgt
        · exact hc₁_eq ▸ hX_mono_left.monotoneOn hc₁_mem ⟨hc₁_mem.1.trans ht.1.le, hle⟩ ht.1.le
        · exact hc₂_eq ▸ hX_anti_right.antitoneOn ⟨hgt.le, ht.2.le.trans hc₂_mem.2⟩ hc₂_mem ht.2.le
      have hfneg : f t < 0 := by simp only [f]; nlinarith
      exact mul_neg_of_neg_of_pos hfneg (hW_pos t)
    exact hW_anti ⟨le_rfl, (hc₁_ioo.2.trans hc₂_ioo.1).le⟩
      ⟨(hc₁_ioo.2.trans hc₂_ioo.1).le, le_rfl⟩ (hc₁_ioo.2.trans hc₂_ioo.1)
  -- On `[c₂, b]`: `Q' < 0` on `(c₂, b)` so `W b = Q b < Q c₂ = W c₂`
  have hW_b : W b < W c₂ := by
    have hQ_anti : StrictAntiOn Q (Icc c₂ b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · apply ContinuousOn.div ((rs_continuous_y h).continuousOn.mul
          (fun t _ => (hW_deriv t).continuousAt.continuousWithinAt))
          hX'_cont.continuousOn
        intro t ht; exact (hX'_neg_right t ⟨hc₂_ioo.1.trans_le ht.1, ht.2⟩).ne
      · intro t ht
        rw [interior_Icc] at ht
        have hne : X' t ≠ 0 := (hX'_neg_right t ⟨hc₂_ioo.1.trans ht.1, ht.2.le⟩).ne
        rw [(hQ_deriv t hne).deriv]
        have hXt_pos : 0 < X t := hXpos t ⟨ht_max_ioo.1.trans (hc₂_ioo.1.trans ht.1), ht.2⟩
        have hXt_lt1 : X t < 1 := hc₂_eq ▸ hX_anti_right hc₂_mem
          ⟨hc₂_ioo.1.le.trans ht.1.le, ht.2.le⟩ ht.1
        have hfac : X t * (X t ^ 3 - X t) < 0 := by
          have h2 : X t ^ 3 - X t < 0 := by
            have h3 := mul_pos (mul_pos hXt_pos (sub_pos.mpr hXt_lt1)) (by linarith : (0 : ℝ) < 1 + X t)
            nlinarith [h3]
          exact mul_neg_of_pos_of_neg hXt_pos h2
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac (hW_pos t)) (sq_pos_of_ne_zero hne)
    have hlt := hQ_anti ⟨le_rfl, hc₂_ioo.2.le⟩ ⟨hc₂_ioo.2.le, le_rfl⟩ hc₂_ioo.2
    have hQb : Q b = W b := hQ_eq b (hX'_eq0 b hX1) (by
      rw [hYeq]; exact (neg_neg_of_pos hYa).ne)
    have hQc2 : Q c₂ = W c₂ := hQ_eq c₂ (hX'_eq1 c₂ hc₂_eq) (by
      rw [← hX'_eq1 c₂ hc₂_eq]; exact (hX'_neg_right c₂ ⟨hc₂_ioo.1, hc₂_ioo.2.le⟩).ne)
    linarith
  have hWb_lt_Wa : W b < W a := hW_b.trans (hW_c2.trans hW_c1)
  have hWa : W a = 1 := by simp [W]
  rw [hWa] at hWb_lt_Wa
  simpa [W, f] using Real.exp_lt_one_iff.mp hWb_lt_Wa

lemma floquet_integral_neg {x y : ℝ → ℝ} {p : ℝ} (h : IsRealSolution x y)
    (hp : 0 < p) (hper : ∀ t, x (t + p) = x t ∧ y (t + p) = y t)
    (hnc : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) :
    ∫ t in (0 : ℝ)..p, (1 - 3 * x t ^ 2) < 0 := by
  obtain ⟨t₀, hx0, hy0⟩ := exists_zero_x_pos_y h hp hper hnc
  let Z : Set ℝ := {t ∈ Icc t₀ (t₀ + p) | x t = 0}
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_eq (rs_continuous_x h) continuous_const)
  have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ ht => ht.1
  -- Every point of Z is isolated in Z
  have hZ_iso : ∀ z ∈ Z, ∃ ε > 0, ∀ t ∈ Z, dist t z < ε → t = z := by
    intro z hz
    have hyz : y z ≠ 0 := by
      rcases real_sol_ne_zero h hnc z with h1 | h2
      · exact absurd hz.2 h1
      · exact h2
    have hxd : HasDerivAt x (y z) z := by
      have := (h z).1; rw [hz.2] at this; simpa using this
    have hslope := hxd.tendsto_slope_zero
    have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s⁻¹ • (x (z + s) - x z) ≠ 0 :=
      hslope.eventually (compl_singleton_mem_nhds hyz)
    replace hne := ev_within hne
    obtain ⟨ε, hε, hball⟩ := hne
    refine ⟨ε, hε, fun t ht hdist => ?_⟩
    by_contra htz
    have hs_mem : t - z ∈ Metric.ball 0 ε ∩ {0}ᶜ := by
      refine ⟨?_, sub_ne_zero.mpr htz⟩
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hdist
    have := hball hs_mem.1 hs_mem.2
    rw [add_sub_cancel, ht.2, hz.2, sub_self, smul_zero] at this
    exact this rfl
  have hZ_fin : Z.Finite := by
    choose ε hε hε_iso using hZ_iso
    -- Use `isCompact_iff_finite_subcover` on `Z`
    have hcov : Z ⊆ ⋃ z : Z, Metric.ball z.1 (ε z.1 z.2) := by
      intro z hz; exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hε z hz)⟩
    obtain ⟨F, hF⟩ := hZ_compact.elim_finite_subcover
      (fun z : Z => Metric.ball z.1 (ε z.1 z.2)) (fun _ => Metric.isOpen_ball) hcov
    have hsub : Z ⊆ (fun z : Z => z.1) '' (F : Set Z) := by
      intro t ht
      obtain ⟨z, hzF, hball⟩ := mem_iUnion₂.mp (hF ht)
      have htz : t = z.1 := hε_iso z.1 z.2 t ht (Metric.mem_ball.mp hball)
      exact ⟨z, hzF, htz.symm⟩
    exact (F.finite_toSet.image _).subset hsub
  let S : Finset ℝ := hZ_fin.toFinset
  have ht₀_mem : t₀ ∈ S := hZ_fin.mem_toFinset.mpr ⟨⟨le_rfl, by linarith⟩, hx0⟩
  have ht₀p_mem : t₀ + p ∈ S :=
    hZ_fin.mem_toFinset.mpr ⟨⟨by linarith, le_rfl⟩, (hper t₀).1.trans hx0⟩
  have hcard : 2 ≤ S.card :=
    Finset.one_lt_card.mpr ⟨t₀, ht₀_mem, t₀ + p, ht₀p_mem, by linarith⟩
  set m := S.card - 1
  have hm_pos : 0 < m := by omega
  let e : Fin (m + 1) ≃o S := S.orderIsoOfFin (by omega)
  let τ : Fin (m + 1) → ℝ := fun i => (e i).1
  have hτ_mono : StrictMono τ := fun i j hij => e.strictMono hij
  have hτ_mem : ∀ i, τ i ∈ Z := fun i => hZ_fin.mem_toFinset.mp (e i).2
  have hτ0 : τ 0 = t₀ := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := e.surjective ⟨t₀, ht₀_mem⟩
      have : τ 0 ≤ τ j := hτ_mono.monotone (Fin.zero_le j)
      simpa [τ, hj] using this
    · exact (hτ_mem 0).1.1
  have hτm : τ ⟨m, Nat.lt_succ_self m⟩ = t₀ + p := by
    apply le_antisymm
    · exact (hτ_mem ⟨m, Nat.lt_succ_self m⟩).1.2
    · obtain ⟨j, hj⟩ := e.surjective ⟨t₀ + p, ht₀p_mem⟩
      have : τ j ≤ τ ⟨m, Nat.lt_succ_self m⟩ := hτ_mono.monotone (Fin.le_last j)
      simpa [τ, hj] using this
  have hτ_no_zero : ∀ i : Fin m, ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), x t ≠ 0 := by
    intro i t ht hxt
    have htZ : t ∈ Z :=
      ⟨⟨(hτ_mem i.castSucc).1.1.trans ht.1.le, ht.2.le.trans (hτ_mem i.succ).1.2⟩, hxt⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨t, hZ_fin.mem_toFinset.mpr htZ⟩
    have hj1 : i.castSucc < j := hτ_mono.lt_iff_lt.mp (by simpa [τ, hj] using ht.1)
    have hj2 : j < i.succ := hτ_mono.lt_iff_lt.mp (by simpa [τ, hj] using ht.2)
    have h1 : (i.castSucc : ℕ) < (j : ℕ) := hj1
    have h2 : (j : ℕ) < (i.succ : ℕ) := hj2
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ] at h2
    omega
  -- Sign on each interval `(τ i, τ (i+1))`
  let σ : Fin m → ℝ := fun i => if 0 < x ((τ i.castSucc + τ i.succ) / 2) then 1 else -1
  have hσ_pm : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [σ]; split_ifs <;> simp
  have hσ_pos : ∀ i : Fin m, ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), 0 < σ i * x t := by
    intro i t ht
    set mid := (τ i.castSucc + τ i.succ) / 2 with hmid_def
    have hlt : τ i.castSucc < τ i.succ := hτ_mono Fin.castSucc_lt_succ
    have hmid_mem : mid ∈ Ioo (τ i.castSucc) (τ i.succ) :=
      ⟨by rw [hmid_def]; linarith, by rw [hmid_def]; linarith⟩
    have hmid_ne : x mid ≠ 0 := hτ_no_zero i mid hmid_mem
    have hmid_pos : 0 < σ i * x mid := by
      simp only [σ]
      split_ifs with hpos
      · linarith
      · have : x mid < 0 := lt_of_le_of_ne (not_lt.mp hpos) hmid_ne
        linarith
    by_contra hle
    push_neg at hle
    have hxt_ne : x t ≠ 0 := hτ_no_zero i t ht
    have hneg : σ i * x t < 0 := lt_of_le_of_ne hle (mul_ne_zero (by rcases hσ_pm i with h1 | h1 <;> linarith) hxt_ne)
    have hcont : Continuous (fun s => σ i * x s) := continuous_const.mul (rs_continuous_x h)
    rcases le_or_gt t mid with htm | hmt
    · obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc htm hcont.continuousOn ⟨hneg.le, hmid_pos.le⟩
      have hs_ioo : s ∈ Ioo (τ i.castSucc) (τ i.succ) := ⟨ht.1.trans_le hs_mem.1, hs_mem.2.trans_lt hmid_mem.2⟩
      exact hτ_no_zero i s hs_ioo ((mul_eq_zero.mp hs0).resolve_left (by rcases hσ_pm i with h1 | h1 <;> linarith))
    · obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc' hmt.le hcont.continuousOn ⟨hneg.le, hmid_pos.le⟩
      have hs_ioo : s ∈ Ioo (τ i.castSucc) (τ i.succ) := ⟨hmid_mem.1.trans_le hs_mem.1, hs_mem.2.trans_lt ht.2⟩
      exact hτ_no_zero i s hs_ioo ((mul_eq_zero.mp hs0).resolve_left (by rcases hσ_pm i with h1 | h1 <;> linarith))
  -- Endpoint signs of `σ i * y`
  have hσy_left : ∀ i : Fin m, 0 < σ i * y (τ i.castSucc) := by
    intro i
    have hlt : τ i.castSucc < τ i.succ := hτ_mono Fin.castSucc_lt_succ
    have hsol := (rs_scale_sign h) (hσ_pm i)
    have h0 : σ i * x (τ i.castSucc) = 0 := by rw [(hτ_mem i.castSucc).2, mul_zero]
    have hne : σ i * y (τ i.castSucc) ≠ 0 := by
      refine mul_ne_zero (by rcases hσ_pm i with h1 | h1 <;> linarith) ?_
      rcases real_sol_ne_zero h hnc (τ i.castSucc) with h1 | h2
      · exact absurd (hτ_mem i.castSucc).2 h1
      · exact h2
    refine lt_of_le_of_ne ?_ hne.symm
    have hxd : HasDerivAt (fun s => σ i * x s) (σ i * y (τ i.castSucc)) (τ i.castSucc) := by
      have h3 : HasDerivAt (fun s => σ i * x s) (σ i * y (τ i.castSucc) -
          ((σ i * x (τ i.castSucc)) ^ 3 - σ i * x (τ i.castSucc))) (τ i.castSucc) := (hsol (τ i.castSucc)).1
      rw [h0] at h3
      exact h3.congr_deriv (by ring)
    have hslope := hxd.tendsto_slope_zero_right
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with s hs
    rw [h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hσ_pos i (τ i.castSucc + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).le
  have hσy_right : ∀ i : Fin m, σ i * y (τ i.succ) < 0 := by
    intro i
    have hlt : τ i.castSucc < τ i.succ := hτ_mono Fin.castSucc_lt_succ
    have hsol := (rs_scale_sign h) (hσ_pm i)
    have h0 : σ i * x (τ i.succ) = 0 := by rw [(hτ_mem i.succ).2, mul_zero]
    have hne : σ i * y (τ i.succ) ≠ 0 := by
      refine mul_ne_zero (by rcases hσ_pm i with h1 | h1 <;> linarith) ?_
      rcases real_sol_ne_zero h hnc (τ i.succ) with h1 | h2
      · exact absurd (hτ_mem i.succ).2 h1
      · exact h2
    refine lt_of_le_of_ne ?_ hne
    have hxd : HasDerivAt (fun s => σ i * x s) (σ i * y (τ i.succ)) (τ i.succ) := by
      have h3 : HasDerivAt (fun s => σ i * x s) (σ i * y (τ i.succ) -
          ((σ i * x (τ i.succ)) ^ 3 - σ i * x (τ i.succ))) (τ i.succ) := (hsol (τ i.succ)).1
      rw [h0] at h3
      exact h3.congr_deriv (by ring)
    have hslope := hxd.tendsto_slope_zero_left
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hlt)] with s hs
    rw [h0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs.2.le)
      (hσ_pos i (τ i.succ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).le
  -- Absolute values of `y` at the zeros of `x` are all equal!
  let Yabs : Fin (m + 1) → ℝ := fun i => |y (τ i)|
  have hYabs_left : ∀ i : Fin m, σ i * y (τ i.castSucc) = Yabs i.castSucc := fun i => by
    have hpos := hσy_left i
    rw [← abs_of_pos hpos, abs_mul]
    rcases hσ_pm i with h1 | h1 <;> simp [h1, Yabs]
  have hYabs_right : ∀ i : Fin m, -(σ i * y (τ i.succ)) = Yabs i.succ := fun i => by
    have hneg := hσy_right i
    rw [← abs_of_neg hneg, abs_mul]
    rcases hσ_pm i with h1 | h1 <;> simp [h1, Yabs]
  have hYabs_wrap : Yabs ⟨m, Nat.lt_succ_self m⟩ = Yabs 0 := by
    simp only [Yabs, hτ0, hτm, (hper t₀).2]
  have hYabs_step : ∀ i j : Fin m, Yabs i.castSucc < Yabs j.castSucc →
      Yabs i.succ < Yabs j.succ := fun i j hlt => by
    have hi0 : σ i * x (τ i.castSucc) = 0 := by rw [(hτ_mem i.castSucc).2, mul_zero]
    have hi1 : σ i * x (τ i.succ) = 0 := by rw [(hτ_mem i.succ).2, mul_zero]
    have hj0 : σ j * x (τ j.castSucc) = 0 := by rw [(hτ_mem j.castSucc).2, mul_zero]
    have hj1 : σ j * x (τ j.succ) = 0 := by rw [(hτ_mem j.succ).2, mul_zero]
    have hii : τ i.castSucc < τ i.succ := hτ_mono Fin.castSucc_lt_succ
    have hjj : τ j.castSucc < τ j.succ := hτ_mono Fin.castSucc_lt_succ
    have hlt' : σ i * y (τ i.castSucc) < σ j * y (τ j.castSucc) := by
      rw [hYabs_left i, hYabs_left j]; exact hlt
    have key := arc_compare (X₁ := fun t => σ i * x t) (Y₁ := fun t => σ i * y t)
      (X₂ := fun t => σ j * x t) (Y₂ := fun t => σ j * y t)
      (rs_scale_sign h (hσ_pm i)) (rs_scale_sign h (hσ_pm j)) hii hjj hi0 hi1 (hσ_pos i) hj0 hj1 (hσ_pos j)
      (hσy_left i) (hσy_right i) (hσy_left j) (hσy_right j) hlt'
    rw [← hYabs_right i, ← hYabs_right j]
    exact key
  have hYabs_eq_step : ∀ i j : Fin m, Yabs i.castSucc = Yabs j.castSucc →
      Yabs i.succ = Yabs j.succ := fun i j heq => by
    have hsol_i := (rs_scale_sign h) (hσ_pm i)
    have hsol_j := (rs_scale_sign h) (hσ_pm j)
    have hX0_i : σ i * x (τ i.castSucc) = 0 := by rw [(hτ_mem i.castSucc).2, mul_zero]
    have hX0_j : σ j * x (τ j.castSucc) = 0 := by rw [(hτ_mem j.castSucc).2, mul_zero]
    have hY0_eq : σ i * y (τ i.castSucc) = σ j * y (τ j.castSucc) := by
      rw [hYabs_left i, hYabs_left j, heq]
    have hall := real_sol_unique (t₀ := 0) (rs_shift hsol_i (τ i.castSucc)) (rs_shift hsol_j (τ j.castSucc))
      (by show σ i * x (0 + τ i.castSucc) = σ j * x (0 + τ j.castSucc)
          rw [zero_add, zero_add]; exact hX0_i.trans hX0_j.symm)
      (by show σ i * y (0 + τ i.castSucc) = σ j * y (0 + τ j.castSucc)
          rw [zero_add, zero_add]; exact hY0_eq)
    have hlen_eq : τ i.succ - τ i.castSucc = τ j.succ - τ j.castSucc := by
      rcases lt_trichotomy (τ i.succ - τ i.castSucc) (τ j.succ - τ j.castSucc) with hlt | heq' | hgt
      · exfalso
        have hpos : 0 < τ i.succ - τ i.castSucc := sub_pos.mpr (hτ_mono Fin.castSucc_lt_succ)
        have hmem : τ i.succ - τ i.castSucc + τ j.castSucc ∈ Ioo (τ j.castSucc) (τ j.succ) :=
          ⟨by linarith, by linarith⟩
        have h1 := (hall (τ i.succ - τ i.castSucc)).1
        simp only [sub_add_cancel] at h1
        have h0 : σ i * x (τ i.succ) = 0 := by rw [(hτ_mem i.succ).2, mul_zero]
        linarith [hσ_pos j _ hmem, h1, h0]
      · exact heq'
      · exfalso
        have hpos : 0 < τ j.succ - τ j.castSucc := sub_pos.mpr (hτ_mono Fin.castSucc_lt_succ)
        have hmem : τ j.succ - τ j.castSucc + τ i.castSucc ∈ Ioo (τ i.castSucc) (τ i.succ) :=
          ⟨by linarith, by linarith⟩
        have h1 := (hall (τ j.succ - τ j.castSucc)).1
        simp only [sub_add_cancel] at h1
        have h0 : σ j * x (τ j.succ) = 0 := by rw [(hτ_mem j.succ).2, mul_zero]
        linarith [hσ_pos i _ hmem, h1, h0]
    have h2 := (hall (τ i.succ - τ i.castSucc)).2
    have harg : τ i.succ - τ i.castSucc + τ j.castSucc = τ j.succ := by linarith
    simp only [sub_add_cancel, harg] at h2
    rw [← hYabs_right i, ← hYabs_right j, h2]
  have hYabs_eq : ∀ i : Fin m, Yabs i.castSucc = Yabs i.succ := by
    have h01 : Yabs 0 = Yabs ⟨1, by omega⟩ := by
      rcases lt_trichotomy (Yabs 0) (Yabs ⟨1, by omega⟩) with hlt | heq | hgt
      · exfalso
        have hinc : ∀ k : ℕ, (hk : k < m) → Yabs ⟨k, by omega⟩ < Yabs ⟨k + 1, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; exact hlt
          | succ k ih =>
            intro hk
            exact hYabs_step ⟨k, by omega⟩ ⟨k + 1, hk⟩ (ih (by omega))
        have hchain : ∀ k : ℕ, (hk : k ≤ m) → k ≠ 0 → Yabs 0 < Yabs ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _ h0; exact absurd rfl h0
          | succ k ih =>
            intro hk _
            by_cases hk0 : k = 0
            · subst hk0; exact hlt
            · exact (ih (by omega) hk0).trans (hinc k (by omega))
        have := hchain m le_rfl (by omega)
        linarith [hYabs_wrap]
      · exact heq
      · exfalso
        have hdec : ∀ k : ℕ, (hk : k < m) → Yabs ⟨k + 1, by omega⟩ < Yabs ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; exact hgt
          | succ k ih =>
            intro hk
            exact hYabs_step ⟨k + 1, hk⟩ ⟨k, by omega⟩ (ih (by omega))
        have hchain : ∀ k : ℕ, (hk : k ≤ m) → k ≠ 0 → Yabs ⟨k, by omega⟩ < Yabs 0 := by
          intro k
          induction k with
          | zero => intro _ h0; exact absurd rfl h0
          | succ k ih =>
            intro hk _
            by_cases hk0 : k = 0
            · subst hk0; exact hgt
            · exact (hdec k (by omega)).trans (ih (by omega) hk0)
        have := hchain m le_rfl (by omega)
        linarith [hYabs_wrap]
    have hall_eq : ∀ k : ℕ, (hk : k ≤ m) → Yabs ⟨k, by omega⟩ = Yabs 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0; exact h01.symm
        · have hprev : Yabs ⟨k, by omega⟩ = Yabs 0 := ih (by omega)
          have hstep := hYabs_eq_step ⟨k, by omega⟩ ⟨0, hm_pos⟩ hprev
          exact hstep.trans h01.symm
    intro i
    have h1 : Yabs i.castSucc = Yabs 0 := hall_eq i.1 (by have := i.2; omega)
    have h2 : Yabs i.succ = Yabs 0 := hall_eq (i.1 + 1) (by have := i.2; omega)
    rw [h1, h2]
  -- Sum `half_loop_integral_neg` over `i : Fin m`
  have hper_f : Function.Periodic (fun t => 1 - 3 * x t ^ 2) p := fun t => by
    simp only [(hper t).1]
  have hshift_eq : ∫ t in (0 : ℝ)..p, (1 - 3 * x t ^ 2) =
      ∫ t in t₀..(t₀ + p), (1 - 3 * x t ^ 2) := by
    have := hper_f.intervalIntegral_add_eq t₀ 0
    simpa using this.symm
  rw [hshift_eq, ← hτm, ← hτ0]
  have hsum : ∑ i : Fin m, ∫ t in τ i.castSucc..τ i.succ, (1 - 3 * x t ^ 2) =
      ∫ t in τ 0..τ ⟨m, Nat.lt_succ_self m⟩, (1 - 3 * x t ^ 2) := by
    let a : ℕ → ℝ := fun k => if hk : k < m + 1 then τ ⟨k, hk⟩ else 0
    have ha0' : a 0 = τ ⟨0, Nat.succ_pos m⟩ := dif_pos (Nat.succ_pos m)
    have ha0 : a 0 = τ 0 := ha0'
    have ham : a m = τ ⟨m, Nat.lt_succ_self m⟩ := dif_pos (Nat.lt_succ_self m)
    have hacs : ∀ i : Fin m, a i.1 = τ i.castSucc := fun i => dif_pos (Nat.lt_succ_of_lt i.2)
    have has : ∀ i : Fin m, a (i.1 + 1) = τ i.succ := fun i => dif_pos (Nat.succ_lt_succ i.2)
    have h1 : ∑ i : Fin m, ∫ t in τ i.castSucc..τ i.succ, (1 - 3 * x t ^ 2) =
        ∑ i : Fin m, (fun k : ℕ => ∫ t in a k..a (k + 1), (1 - 3 * x t ^ 2)) i.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = ∫ t in a i.1..a (i.1 + 1), (1 - 3 * x t ^ 2)
      rw [hacs i, has i]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ t in a k..a (k + 1), (1 - 3 * x t ^ 2)) m,
      ← ha0, ← ham]
    exact intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      (continuous_const.sub (continuous_const.mul ((rs_continuous_x h).pow 2))).intervalIntegrable _ _
  rw [← hsum]
  have hneg : ∀ i : Fin m, ∫ t in τ i.castSucc..τ i.succ, (1 - 3 * x t ^ 2) < 0 := by
    intro i
    have hsq : ∀ t, (σ i * x t) ^ 2 = x t ^ 2 := fun t => by
      rcases hσ_pm i with h1 | h1 <;> rw [h1] <;> ring
    have hi0 : σ i * x (τ i.castSucc) = 0 := by rw [(hτ_mem i.castSucc).2, mul_zero]
    have hi1 : σ i * x (τ i.succ) = 0 := by rw [(hτ_mem i.succ).2, mul_zero]
    have hii : τ i.castSucc < τ i.succ := hτ_mono Fin.castSucc_lt_succ
    have hYe : σ i * y (τ i.succ) = -(σ i * y (τ i.castSucc)) := by
      have h1 := hYabs_left i
      have h2 := hYabs_right i
      have h3 := hYabs_eq i
      linarith
    have key := half_loop_integral_neg (X := fun t => σ i * x t) (Y := fun t => σ i * y t)
      (rs_scale_sign h (hσ_pm i)) hii hi0 hi1 (hσ_pos i) (hσy_left i) hYe
    have hcongr : ∫ t in τ i.castSucc..τ i.succ, (1 - 3 * x t ^ 2) =
        ∫ t in τ i.castSucc..τ i.succ, (1 - 3 * (σ i * x t) ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      show 1 - 3 * x t ^ 2 = 1 - 3 * (σ i * x t) ^ 2
      rw [hsq]
    rw [hcongr]; exact key
  exact Finset.sum_neg' (fun i _ => (hneg i).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hneg _⟩

-- Section 3: Analytic continuation `Γ(t, s) = (Z t s, W t s)` via Taylor series

lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hstep : (1 : ℝ) / ((m : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h1, h2, mul_pos h1 h2]
    push_cast
    linarith

lemma triple_sum_inv_sq_le (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) ≤
      108 / ((n : ℝ) + 1) ^ 2 := by
  have hpoint : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1 - a),
      (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) ≤
      (9 / ((n : ℝ) + 1) ^ 2) *
        (1 / (((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) +
         1 / (((a : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) +
         1 / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    set c := n - a - b
    have habc : a + b + c = n := by omega
    have hsum : ((a : ℝ) + 1) + ((b : ℝ) + 1) + ((c : ℝ) + 1) = (n : ℝ) + 3 := by
      exact_mod_cast (by omega : (a + 1) + (b + 1) + (c + 1) = n + 3)
    have ha0 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hc0 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmax : (n : ℝ) + 1 ≤ 3 * ((a : ℝ) + 1) ∨
        (n : ℝ) + 1 ≤ 3 * ((b : ℝ) + 1) ∨ (n : ℝ) + 1 ≤ 3 * ((c : ℝ) + 1) := by
      by_contra h
      push_neg at h
      linarith
    have hterm_nonneg : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ 1 / (x ^ 2 * y ^ 2) := fun x y hx hy => by positivity
    rcases hmax with h1 | h2 | h3
    · have hsq : ((n : ℝ) + 1) ^ 2 ≤ 9 * ((a : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((a : ℝ) + 1) ^ 2 ≤ 9 / ((n : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)
          = (1 / ((a : ℝ) + 1) ^ 2) * (1 / (((b : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)) := by
            rw [div_mul_div_comm, one_mul, mul_assoc]
        _ ≤ (9 / ((n : ℝ) + 1) ^ 2) * (1 / (((b : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by linarith [hterm_nonneg _ _ ha0 hc0, hterm_nonneg _ _ ha0 hb0]) (by positivity)
    · have hsq : ((n : ℝ) + 1) ^ 2 ≤ 9 * ((b : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((b : ℝ) + 1) ^ 2 ≤ 9 / ((n : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)
          = (1 / ((b : ℝ) + 1) ^ 2) * (1 / (((a : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)) := by
            rw [div_mul_div_comm, one_mul, mul_left_comm (((b : ℝ) + 1) ^ 2), mul_assoc]
        _ ≤ (9 / ((n : ℝ) + 1) ^ 2) * (1 / (((a : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by linarith [hterm_nonneg _ _ hb0 hc0, hterm_nonneg _ _ ha0 hb0]) (by positivity)
    · have hsq : ((n : ℝ) + 1) ^ 2 ≤ 9 * ((c : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((c : ℝ) + 1) ^ 2 ≤ 9 / ((n : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)
          = (1 / ((c : ℝ) + 1) ^ 2) * (1 / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)) := by
            rw [div_mul_div_comm, one_mul, mul_comm (((c : ℝ) + 1) ^ 2)]
        _ ≤ (9 / ((n : ℝ) + 1) ^ 2) * (1 / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by linarith [hterm_nonneg _ _ hb0 hc0, hterm_nonneg _ _ ha0 hc0]) (by positivity)
  have hS : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
    have := sum_inv_sq_le_two n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hS_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun _ => by positivity
  have hbound3 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2) ≤ 4 := by
    calc ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
          (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)
        ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((1 : ℝ) / ((a : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((b : ℝ) + 1) ^ 2) := by
          apply Finset.sum_le_sum; intro a _
          calc ∑ b ∈ Finset.range (n + 1 - a), (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)
              = ∑ b ∈ Finset.range (n + 1 - a), ((1 : ℝ) / ((a : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((b : ℝ) + 1) ^ 2) := by
                apply Finset.sum_congr rfl; intro b _; rw [div_mul_div_comm, one_mul]
            _ ≤ ∑ b ∈ Finset.range (n + 1), ((1 : ℝ) / ((a : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((b : ℝ) + 1) ^ 2) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                intro _ _ _; positivity
      _ = (∑ a ∈ Finset.range (n + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2) *
          (∑ b ∈ Finset.range (n + 1), (1 : ℝ) / ((b : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_mul_sum]
      _ ≤ 2 * 2 := mul_le_mul hS hS (Finset.sum_nonneg fun _ _ => hS_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hbound2 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) ≤ 4 := by
    have heq : ∀ a ∈ Finset.range (n + 1),
        ∑ b ∈ Finset.range (n + 1 - a),
          (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) =
        ∑ c ∈ Finset.range (n + 1 - a),
          (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [← Finset.sum_range_reflect (fun c => (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((c : ℝ) + 1) ^ 2)) (n + 1 - a)]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mem_range] at hb
      have hidx : n + 1 - a - 1 - b = n - a - b := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl heq]
    exact hbound3
  have hbound1 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      (1 : ℝ) / (((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) ≤ 4 := by
    let S_idx := (Finset.range (n + 1)).sigma (fun a => Finset.range (n + 1 - a))
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, n - p.1 - p.2)
    have hsum_eq : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (1 : ℝ) / (((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) =
        ∑ p ∈ S_idx, (1 : ℝ) / ((( (φ p).1 : ℝ) + 1) ^ 2 * (((φ p).2 : ℝ) + 1) ^ 2) := by
      rw [Finset.sum_sigma]
    rw [hsum_eq]
    have hinj : Set.InjOn φ (S_idx : Set (Σ _ : ℕ, ℕ)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, S_idx, Finset.mem_sigma, Finset.mem_range] at hp hq
      have h1 : p.2 = q.2 := congrArg Prod.fst heq
      have h2 : n - p.1 - p.2 = n - q.1 - q.2 := congrArg Prod.snd heq
      have h3 : p.1 = q.1 := by omega
      cases p; cases q; simp_all
    have himg : ∑ q ∈ S_idx.image φ, (1 : ℝ) / (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2) =
        ∑ p ∈ S_idx, (1 : ℝ) / ((( (φ p).1 : ℝ) + 1) ^ 2 * (((φ p).2 : ℝ) + 1) ^ 2) :=
      Finset.sum_image hinj
    rw [← himg]
    have hsub : S_idx.image φ ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simp only [S_idx, Finset.mem_sigma, Finset.mem_range] at hp
      simp only [φ, Finset.mem_product, Finset.mem_range]
      omega
    calc ∑ q ∈ S_idx.image φ, (1 : ℝ) / (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2)
        ≤ ∑ q ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          (1 : ℝ) / (((q.1 : ℝ) + 1) ^ 2 * ((q.2 : ℝ) + 1) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _; positivity
      _ = (∑ a ∈ Finset.range (n + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2) *
          (∑ b ∈ Finset.range (n + 1), (1 : ℝ) / ((b : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; rw [div_mul_div_comm, one_mul]
      _ ≤ 2 * 2 := mul_le_mul hS hS (Finset.sum_nonneg fun _ _ => hS_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  calc ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2)
      ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (9 / ((n : ℝ) + 1) ^ 2) *
          (1 / (((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) +
           1 / (((a : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) +
           1 / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpoint a ha b hb
    _ = (9 / ((n : ℝ) + 1) ^ 2) *
        ((∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            (1 : ℝ) / (((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2)) +
         (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2)) +
         (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2))) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (9 / ((n : ℝ) + 1) ^ 2) * (4 + 4 + 4) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 108 / ((n : ℝ) + 1) ^ 2 := by ring

noncomputable def taylorTab (x y : ℝ → ℝ) : ℕ → ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => fun _ => (x, y)
  | n + 1 => fun k =>
    if k ≤ n then taylorTab x y n k else
    (fun t => ((taylorTab x y n n).2 t + (taylorTab x y n n).1 t -
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (taylorTab x y n a).1 t * (taylorTab x y n b).1 t * (taylorTab x y n (n - a - b)).1 t) / ((n : ℝ) + 1),
     fun t => -((taylorTab x y n n).1 t) / ((n : ℝ) + 1))

noncomputable def taylorUV (x y : ℝ → ℝ) (n : ℕ) : (ℝ → ℝ) × (ℝ → ℝ) := taylorTab x y n n

lemma taylorTab_stable (x y : ℝ → ℝ) : ∀ n k, k ≤ n → taylorTab x y n k = taylorUV x y k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    by_cases hkn : k ≤ n
    · have h1 : taylorTab x y (n + 1) k = taylorTab x y n k := by
        simp only [taylorTab, hkn, ↓reduceIte]
      rw [h1]; exact ih k hkn
    · have hk1 : k = n + 1 := by omega
      subst hk1; rfl

@[simp] lemma taylorUV_zero (x y : ℝ → ℝ) : taylorUV x y 0 = (x, y) := rfl

lemma taylorUV_succ_fst (x y : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    (taylorUV x y (n + 1)).1 t = ((taylorUV x y n).2 t + (taylorUV x y n).1 t -
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t) / ((n : ℝ) + 1) := by
  have hnn : ¬ (n + 1 ≤ n) := by omega
  have h0 : (taylorUV x y (n + 1)).1 t = ((taylorTab x y n n).2 t + (taylorTab x y n n).1 t -
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (taylorTab x y n a).1 t * (taylorTab x y n b).1 t * (taylorTab x y n (n - a - b)).1 t) /
        ((n : ℝ) + 1) := by
    simp only [taylorUV, taylorTab, hnn, ↓reduceIte]
  have hs : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (taylorTab x y n a).1 t * (taylorTab x y n b).1 t * (taylorTab x y n (n - a - b)).1 t =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at ha hb
    rw [taylorTab_stable x y n a (by omega), taylorTab_stable x y n b (by omega),
      taylorTab_stable x y n (n - a - b) (by omega)]
  have h1 : taylorTab x y n n = taylorUV x y n := rfl
  rw [h0, hs, h1]

lemma taylorUV_succ_snd (x y : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    (taylorUV x y (n + 1)).2 t = -((taylorUV x y n).1 t) / ((n : ℝ) + 1) := by
  have hnn : ¬ (n + 1 ≤ n) := by omega
  have h0 : (taylorUV x y (n + 1)).2 t = -((taylorTab x y n n).1 t) / ((n : ℝ) + 1) := by
    simp only [taylorUV, taylorTab, hnn, ↓reduceIte]
  have h1 : taylorTab x y n n = taylorUV x y n := rfl
  rw [h0, h1]

lemma taylorUV_succ (x y : ℝ → ℝ) (n : ℕ) :
    taylorUV x y (n + 1) =
    (fun t => ((taylorUV x y n).2 t + (taylorUV x y n).1 t -
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t) / (n + 1 : ℝ),
     fun t => -((taylorUV x y n).1 t) / (n + 1 : ℝ)) :=
  Prod.ext (funext fun t => taylorUV_succ_fst x y n t) (funext fun t => taylorUV_succ_snd x y n t)

lemma triple_sum_deriv_identity (u : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      (((a : ℝ) + 1) * u (a + 1) * u b * u (n - a - b) +
       u a * (((b : ℝ) + 1) * u (b + 1)) * u (n - a - b) +
       u a * u b * ((((n - a - b : ℕ) : ℝ) + 1) * u (n - a - b + 1))) =
    ((n : ℝ) + 1) * ∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2 - a),
      u a * u b * u (n + 1 - a - b) := by
  have h1 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      ((a : ℝ) + 1) * u (a + 1) * u b * u (n - a - b) =
      ∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2 - a),
        (a : ℝ) * u a * u b * u (n + 1 - a - b) := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    have hsub : n + 2 - (a + 1) = n + 1 - a := by omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    have hidx : n + 1 - (a + 1) - b = n - a - b := by omega
    rw [hidx]; push_cast; ring
  have h2 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      u a * (((b : ℝ) + 1) * u (b + 1)) * u (n - a - b) =
      ∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2 - a),
        (b : ℝ) * u a * u b * u (n + 1 - a - b) := by
    rw [Finset.sum_range_succ (n := n + 1)]
    have hlast : ∑ b ∈ Finset.range (n + 2 - (n + 1)),
        (b : ℝ) * u (n + 1) * u b * u (n + 1 - (n + 1) - b) = 0 := by
      have : n + 2 - (n + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    have hsub : n + 2 - a = (n + 1 - a) + 1 := by omega
    rw [hsub, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    have hidx : n + 1 - a - (b + 1) = n - a - b := by omega
    rw [hidx]; push_cast; ring
  have h3 : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      u a * u b * ((((n - a - b : ℕ) : ℝ) + 1) * u (n - a - b + 1)) =
      ∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2 - a),
        ((n + 1 - a - b : ℕ) : ℝ) * u a * u b * u (n + 1 - a - b) := by
    rw [Finset.sum_range_succ (n := n + 1)]
    have hlast : ∑ b ∈ Finset.range (n + 2 - (n + 1)),
        ((n + 1 - (n + 1) - b : ℕ) : ℝ) * u (n + 1) * u b * u (n + 1 - (n + 1) - b) = 0 := by
      have : n + 2 - (n + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    have hsub : n + 2 - a = (n + 1 - a) + 1 := by omega
    rw [hsub, Finset.sum_range_succ (n := n + 1 - a)]
    have hlast2 : ((n + 1 - a - (n + 1 - a) : ℕ) : ℝ) * u a * u (n + 1 - a) *
        u (n + 1 - a - (n + 1 - a)) = 0 := by simp
    rw [hlast2, add_zero]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    have hidx : n + 1 - a - b = n - a - b + 1 := by omega
    rw [hidx]; push_cast; ring
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  have hsum : (a : ℝ) + (b : ℝ) + ((n + 1 - a - b : ℕ) : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (by omega : a + b + (n + 1 - a - b) = n + 1)
  linear_combination (u a * u b * u (n + 1 - a - b)) * hsum

lemma taylorUV_deriv {x y : ℝ → ℝ} (h : IsRealSolution x y) :
    ∀ n t, HasDerivAt (taylorUV x y n).1 (((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t) t ∧
           HasDerivAt (taylorUV x y n).2 (((n : ℝ) + 1) * (taylorUV x y (n + 1)).2 t) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t
    cases n with
    | zero =>
      have hz1 : (taylorUV x y 0).1 = x := rfl
      have hz2 : (taylorUV x y 0).2 = y := rfl
      rw [hz1, hz2]
      refine ⟨?_, ?_⟩
      · refine (h t).1.congr_deriv ?_
        rw [taylorUV_succ_fst x y 0 t]
        simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, hz1, hz2, div_one, one_mul]
        ring
      · refine (h t).2.congr_deriv ?_
        rw [taylorUV_succ_snd x y 0 t]
        simp only [zero_add, Nat.cast_zero, hz1, div_one, one_mul]
    | succ n =>
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hdv := (ih n (Nat.lt_succ_self n) t).2
      have hdu := (ih n (Nat.lt_succ_self n) t).1
      have hprod : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1 - a),
          HasDerivAt (fun s => (taylorUV x y a).1 s * (taylorUV x y b).1 s * (taylorUV x y (n - a - b)).1 s)
            ((((a : ℝ) + 1) * (taylorUV x y (a + 1)).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t) +
             ((taylorUV x y a).1 t * (((b : ℝ) + 1) * (taylorUV x y (b + 1)).1 t) * (taylorUV x y (n - a - b)).1 t) +
             ((taylorUV x y a).1 t * (taylorUV x y b).1 t * ((((n - a - b : ℕ) : ℝ) + 1) * (taylorUV x y (n - a - b + 1)).1 t))) t := by
        intro a ha b hb
        rw [Finset.mem_range] at ha hb
        have hda := (ih a (by omega) t).1
        have hdb := (ih b (by omega) t).1
        have hdc := (ih (n - a - b) (by omega) t).1
        exact ((hda.mul hdb).mul hdc).congr_deriv (by simp only [Pi.mul_apply]; ring)
      have hsum_deriv : HasDerivAt
          (fun s => ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            (taylorUV x y a).1 s * (taylorUV x y b).1 s * (taylorUV x y (n - a - b)).1 s)
          (((n : ℝ) + 1) * ∑ a ∈ Finset.range (n + 1 + 1), ∑ b ∈ Finset.range (n + 1 + 1 - a),
            (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n + 1 - a - b)).1 t) t := by
        have hsum1 := HasDerivAt.fun_sum fun a ha => HasDerivAt.fun_sum fun b hb => hprod a ha b hb
        rw [triple_sum_deriv_identity (fun k => (taylorUV x y k).1 t) n] at hsum1
        exact hsum1
      refine ⟨?_, ?_⟩
      · have hnum := (hdv.add hdu).sub hsum_deriv
        have hdiv := hnum.div_const ((n : ℝ) + 1)
        have hne2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
        have hfun : (taylorUV x y (n + 1)).1 = fun s => ((taylorUV x y n).2 s + (taylorUV x y n).1 s -
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
              (taylorUV x y a).1 s * (taylorUV x y b).1 s * (taylorUV x y (n - a - b)).1 s) /
              ((n : ℝ) + 1) :=
          funext fun s => taylorUV_succ_fst x y n s
        rw [hfun]
        refine hdiv.congr_deriv ?_
        rw [taylorUV_succ_fst x y (n + 1) t]
        push_cast
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hne2, div_eq_iff hn1]
        ring
      · have hdiv := hdu.neg.div_const ((n : ℝ) + 1)
        have hne2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
        have hfun : (taylorUV x y (n + 1)).2 = fun s => -((taylorUV x y n).1 s) / ((n : ℝ) + 1) :=
          funext fun s => taylorUV_succ_snd x y n s
        rw [hfun]
        refine hdiv.congr_deriv ?_
        rw [taylorUV_succ_snd x y (n + 1) t]
        push_cast
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hne2, div_eq_iff hn1]
        ring

lemma taylorUV_periodic {x y : ℝ → ℝ} {p : ℝ}
    (hper : ∀ t, x (t + p) = x t ∧ y (t + p) = y t) :
    ∀ n t, (taylorUV x y n).1 (t + p) = (taylorUV x y n).1 t ∧
           (taylorUV x y n).2 (t + p) = (taylorUV x y n).2 t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t
    cases n with
    | zero => simpa using hper t
    | succ n =>
      simp only [taylorUV_succ]
      refine ⟨?_, ?_⟩
      · rw [(ih n (Nat.lt_succ_self n) t).2, (ih n (Nat.lt_succ_self n) t).1]
        congr 2
        apply Finset.sum_congr rfl; intro a ha
        rw [Finset.mem_range] at ha
        apply Finset.sum_congr rfl; intro b hb
        rw [Finset.mem_range] at hb
        rw [(ih a (by omega) t).1, (ih b (by omega) t).1, (ih (n - a - b) (by omega) t).1]
      · rw [(ih n (Nat.lt_succ_self n) t).1]

lemma taylorUV_bound {x y : ℝ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hxy : ∀ t, |x t| ≤ M ∧ |y t| ≤ M) :
    let R := 8 + 432 * M ^ 2
    ∀ n t, |(taylorUV x y n).1 t| ≤ M * R ^ n / ((n : ℝ) + 1) ^ 2 ∧
           |(taylorUV x y n).2 t| ≤ M * R ^ n / ((n : ℝ) + 1) ^ 2 := by
  intro R n
  have hR_pos : 0 < R := by positivity
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t
    cases n with
    | zero =>
      simp only [taylorUV_zero, pow_zero, mul_one, Nat.cast_zero, zero_add, one_pow, div_one]
      exact hxy t
    | succ n =>
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hratio : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 3 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [sq_nonneg (n : ℝ)]
      have hprev := ih n (Nat.lt_succ_self n) t
      refine ⟨?_, ?_⟩
      · simp only [taylorUV_succ, abs_div, abs_of_pos hn1]
        have htri : |(taylorUV x y n).2 t + (taylorUV x y n).1 t -
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
              (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t| ≤
            |(taylorUV x y n).2 t| + |(taylorUV x y n).1 t| +
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
              |(taylorUV x y a).1 t| * |(taylorUV x y b).1 t| * |(taylorUV x y (n - a - b)).1 t| := by
          calc _ ≤ |(taylorUV x y n).2 t + (taylorUV x y n).1 t| +
                |∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
                  (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t| :=
                abs_sub _ _
            _ ≤ |(taylorUV x y n).2 t| + |(taylorUV x y n).1 t| +
                ∑ a ∈ Finset.range (n + 1), |∑ b ∈ Finset.range (n + 1 - a),
                  (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t| := by
                linarith [abs_add_le ((taylorUV x y n).2 t) ((taylorUV x y n).1 t),
                  Finset.abs_sum_le_sum_abs (fun a => ∑ b ∈ Finset.range (n + 1 - a),
                    (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t) (Finset.range (n + 1))]
            _ ≤ _ := by
                gcongr with a ha
                calc |∑ b ∈ Finset.range (n + 1 - a),
                      (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t|
                    ≤ ∑ b ∈ Finset.range (n + 1 - a),
                      |(taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ = _ := by
                      apply Finset.sum_congr rfl; intro b _; rw [abs_mul, abs_mul]
        have hsum_le : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            |(taylorUV x y a).1 t| * |(taylorUV x y b).1 t| * |(taylorUV x y (n - a - b)).1 t| ≤
            M ^ 3 * R ^ n * (108 / ((n : ℝ) + 1) ^ 2) := by
          calc _ ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
                (M * R ^ a / ((a : ℝ) + 1) ^ 2) * (M * R ^ b / ((b : ℝ) + 1) ^ 2) *
                (M * R ^ (n - a - b) / (((n - a - b : ℕ) : ℝ) + 1) ^ 2) := by
                apply Finset.sum_le_sum; intro a ha
                rw [Finset.mem_range] at ha
                apply Finset.sum_le_sum; intro b hb
                rw [Finset.mem_range] at hb
                have hba := (ih a (by omega) t).1
                have hbb := (ih b (by omega) t).1
                have hbc := (ih (n - a - b) (by omega) t).1
                gcongr
            _ = M ^ 3 * R ^ n * ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
                (1 : ℝ) / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro a ha
                rw [Finset.mem_range] at ha
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro b hb
                rw [Finset.mem_range] at hb
                have hpow : R ^ a * R ^ b * R ^ (n - a - b) = R ^ n := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                calc (M * R ^ a / ((a : ℝ) + 1) ^ 2) * (M * R ^ b / ((b : ℝ) + 1) ^ 2) *
                      (M * R ^ (n - a - b) / (((n - a - b : ℕ) : ℝ) + 1) ^ 2)
                    = M ^ 3 * (R ^ a * R ^ b * R ^ (n - a - b)) *
                      (1 / (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * (((n - a - b : ℕ) : ℝ) + 1) ^ 2)) := by
                      field_simp
                  _ = _ := by rw [hpow]
            _ ≤ M ^ 3 * R ^ n * (108 / ((n : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left (triple_sum_inv_sq_le n) (by positivity)
        have hnum_le : |(taylorUV x y n).2 t + (taylorUV x y n).1 t -
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
              (taylorUV x y a).1 t * (taylorUV x y b).1 t * (taylorUV x y (n - a - b)).1 t| ≤
            (2 * M + 108 * M ^ 3) * R ^ n / ((n : ℝ) + 1) ^ 2 := by
          calc _ ≤ M * R ^ n / ((n : ℝ) + 1) ^ 2 + M * R ^ n / ((n : ℝ) + 1) ^ 2 +
                M ^ 3 * R ^ n * (108 / ((n : ℝ) + 1) ^ 2) := by linarith [hprev.1, hprev.2]
            _ = _ := by ring
        rw [div_le_div_iff₀ hn1 (by positivity)]
        push_cast
        have hMR : 4 * (2 * M + 108 * M ^ 3) = M * R := by simp only [R]; ring
        have hkey : ((2 * M + 108 * M ^ 3) * R ^ n / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1 + 1) ^ 2 ≤
            M * R ^ (n + 1) * ((n : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have h1 : ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 3 := by linarith
          calc (2 * M + 108 * M ^ 3) * R ^ n * ((n : ℝ) + 1 + 1) ^ 2
              ≤ (2 * M + 108 * M ^ 3) * R ^ n * (4 * ((n : ℝ) + 1) ^ 3) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (4 * (2 * M + 108 * M ^ 3)) * R ^ n * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2) := by ring
            _ = M * R * R ^ n * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2) := by rw [hMR]
            _ = M * R ^ (n + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by rw [pow_succ]; ring
        calc _ ≤ ((2 * M + 108 * M ^ 3) * R ^ n / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1 + 1) ^ 2 :=
              mul_le_mul_of_nonneg_right hnum_le (by positivity)
          _ ≤ M * R ^ (n + 1) * ((n : ℝ) + 1) := hkey
      · simp only [taylorUV_succ, abs_div, abs_neg, abs_of_pos hn1]
        rw [div_le_div_iff₀ hn1 (by positivity)]
        push_cast
        have h1 : ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 3 := by linarith
        have hR4 : 4 ≤ R := by simp only [R]; nlinarith
        calc |(taylorUV x y n).1 t| * ((n : ℝ) + 1 + 1) ^ 2
            ≤ (M * R ^ n / ((n : ℝ) + 1) ^ 2) * (4 * ((n : ℝ) + 1) ^ 3) :=
              mul_le_mul hprev.1 h1 (by positivity) (by positivity)
          _ = M * 4 * R ^ n * ((n : ℝ) + 1) := by field_simp
          _ ≤ M * R * R ^ n * ((n : ℝ) + 1) := by
              have : 0 ≤ M * R ^ n * ((n : ℝ) + 1) := by positivity
              nlinarith
          _ = M * R ^ (n + 1) * ((n : ℝ) + 1) := by rw [pow_succ]; ring

-- Section 3b: Complex analytic continuation `Z, W` and their derivatives

noncomputable def Zfun (x y : ℝ → ℝ) (t s : ℝ) : ℂ :=
  ∑' n : ℕ, ((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n

noncomputable def Wfun (x y : ℝ → ℝ) (t s : ℝ) : ℂ :=
  ∑' n : ℕ, ((taylorUV x y n).2 t : ℂ) * (Complex.I * (s : ℂ)) ^ n

noncomputable def Ztfun (x y : ℝ → ℝ) (t s : ℝ) : ℂ :=
  ∑' n : ℕ, ((((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n

noncomputable def Wtfun (x y : ℝ → ℝ) (t s : ℝ) : ℂ :=
  ∑' n : ℕ, ((((n : ℝ) + 1) * (taylorUV x y (n + 1)).2 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n

lemma norm_I_mul_ofReal_pow (s : ℝ) (n : ℕ) :
    ‖(Complex.I * (s : ℂ)) ^ n‖ = |s| ^ n := by
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma summable_geom_quarter (C : ℝ) : Summable (fun n : ℕ => C * ((1 : ℝ) / 4) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C

lemma summable_nat_mul_geom_quarter (C : ℝ) :
    Summable (fun n : ℕ => C * ((n : ℝ) + 1) * ((1 : ℝ) / 4) ^ n) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * ((1 : ℝ) / 4) ^ n) := by
    have h2 : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h2.mul_left 2)
    have hpow : ((n : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        push_cast
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
    calc ((n : ℝ) + 1) * ((1 : ℝ) / 4) ^ n
        ≤ (2 * (2 : ℝ) ^ n) * ((1 : ℝ) / 4) ^ n := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 * ((2 : ℝ) * ((1 : ℝ) / 4)) ^ n := by rw [mul_pow]; ring
      _ = 2 * ((1 : ℝ) / 2) ^ n := by norm_num
  simpa [mul_assoc] using h1.mul_left C

lemma Zfun_Wfun_props {x y : ℝ → ℝ} {p M : ℝ} (h : IsRealSolution x y)
    (hper : ∀ t, x (t + p) = x t ∧ y (t + p) = y t)
    (hM : 1 ≤ M) (hxy : ∀ t, |x t| ≤ M ∧ |y t| ≤ M) :
    let R := 8 + 432 * M ^ 2
    let s₀ := 1 / (4 * R)
    0 < s₀ ∧
    (∀ t, Zfun x y t 0 = (x t : ℂ) ∧ Wfun x y t 0 = (y t : ℂ)) ∧
    (∀ t s, Zfun x y (t + p) s = Zfun x y t s ∧ Wfun x y (t + p) s = Wfun x y t s ∧
            Ztfun x y (t + p) s = Ztfun x y t s ∧ Wtfun x y (t + p) s = Wtfun x y t s) ∧
    (∀ t s, |s| < s₀ →
      HasFDerivAt (fun q : ℝ × ℝ => Zfun x y q.1 q.2)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (Ztfun x y t s) +
         ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (Complex.I * Ztfun x y t s)) (t, s) ∧
      HasFDerivAt (fun q : ℝ × ℝ => Wfun x y q.1 q.2)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (Wtfun x y t s) +
         ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (Complex.I * Wtfun x y t s)) (t, s) ∧
      Ztfun x y t s = Wfun x y t s - (Zfun x y t s ^ 3 - Zfun x y t s) ∧
      Wtfun x y t s = -Zfun x y t s) ∧
    ContinuousOn (fun q : ℝ × ℝ => Ztfun x y q.1 q.2) (univ ×ˢ Ioo (-s₀) s₀) ∧
    ContinuousOn (fun q : ℝ × ℝ => Wtfun x y q.1 q.2) (univ ×ˢ Ioo (-s₀) s₀) ∧
    (∃ C_Z > 0, ∀ t s, |s| < s₀ →
      ‖Zfun x y t s - (x t : ℂ)‖ ≤ C_Z * |s| ∧
      ‖Wfun x y t s - (y t : ℂ)‖ ≤ C_Z * |s| ∧
      ‖Ztfun x y t s - Ztfun x y t 0‖ ≤ C_Z * |s| ∧
      ‖Wtfun x y t s - Wtfun x y t 0‖ ≤ C_Z * |s| ∧
      ‖Zfun x y t s‖ ≤ C_Z) := by
  intro R s₀
  have hR_pos : 0 < R := by positivity
  have hs₀_pos : 0 < s₀ := by positivity
  have hbd := taylorUV_bound hM hxy
  have hderiv := taylorUV_deriv h
  have hper_uv := taylorUV_periodic hper
  -- Uniform norm bounds on terms for `|s| < s₀`
  have hterm_u : ∀ n t s, |s| ≤ s₀ →
      ‖((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ ≤ M * ((1 : ℝ) / 4) ^ n := by
    intro n t s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
    have h1 : |(taylorUV x y n).1 t| ≤ M * R ^ n := by
      have := (hbd n t).1
      have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact this.trans (div_le_self (by positivity) hsq)
    have h2 : |s| ^ n ≤ (1 / (4 * R)) ^ n := pow_le_pow_left₀ (abs_nonneg s) hs n
    calc |(taylorUV x y n).1 t| * |s| ^ n
        ≤ (M * R ^ n) * (1 / (4 * R)) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M * (R * (1 / (4 * R))) ^ n := by rw [mul_pow]; ring
      _ = M * ((1 : ℝ) / 4) ^ n := by congr 2; field_simp [hR_pos.ne']
  have hterm_v : ∀ n t s, |s| ≤ s₀ →
      ‖((taylorUV x y n).2 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ ≤ M * ((1 : ℝ) / 4) ^ n := by
    intro n t s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow]
    have h1 : |(taylorUV x y n).2 t| ≤ M * R ^ n := by
      have := (hbd n t).2
      have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact this.trans (div_le_self (by positivity) hsq)
    have h2 : |s| ^ n ≤ (1 / (4 * R)) ^ n := pow_le_pow_left₀ (abs_nonneg s) hs n
    calc |(taylorUV x y n).2 t| * |s| ^ n
        ≤ (M * R ^ n) * (1 / (4 * R)) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M * (R * (1 / (4 * R))) ^ n := by rw [mul_pow]; ring
      _ = M * ((1 : ℝ) / 4) ^ n := by congr 2; field_simp [hR_pos.ne']
  have hterm_ut : ∀ (n : ℕ) (t s : ℝ), |s| ≤ s₀ →
      ‖((((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ ≤
      M * R * ((1 : ℝ) / 4) ^ n := by
    intro n t s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : ((n : ℝ) + 1) * |(taylorUV x y (n + 1)).1 t| ≤ M * R ^ (n + 1) := by
      have := (hbd (n + 1) t).1
      have hsq : ((n : ℝ) + 1) ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((n : ℝ) + 1) * |(taylorUV x y (n + 1)).1 t|
          ≤ ((n : ℝ) + 1) * (M * R ^ (n + 1) / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = M * R ^ (n + 1) * (((n : ℝ) + 1) / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) := by ring
        _ ≤ M * R ^ (n + 1) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hsq) (by positivity)
        _ = M * R ^ (n + 1) := mul_one _
    have h2 : |s| ^ n ≤ (1 / (4 * R)) ^ n := pow_le_pow_left₀ (abs_nonneg s) hs n
    calc ((n : ℝ) + 1) * |(taylorUV x y (n + 1)).1 t| * |s| ^ n
        ≤ (M * R ^ (n + 1)) * (1 / (4 * R)) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M * R * (R * (1 / (4 * R))) ^ n := by rw [pow_succ, mul_pow]; ring
      _ = M * R * ((1 : ℝ) / 4) ^ n := by congr 2; field_simp [hR_pos.ne']
  have hterm_vt : ∀ (n : ℕ) (t s : ℝ), |s| ≤ s₀ →
      ‖((((n : ℝ) + 1) * (taylorUV x y (n + 1)).2 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ ≤
      M * R * ((1 : ℝ) / 4) ^ n := by
    intro n t s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 : ((n : ℝ) + 1) * |(taylorUV x y (n + 1)).2 t| ≤ M * R ^ (n + 1) := by
      have := (hbd (n + 1) t).2
      have hsq : ((n : ℝ) + 1) ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((n : ℝ) + 1) * |(taylorUV x y (n + 1)).2 t|
          ≤ ((n : ℝ) + 1) * (M * R ^ (n + 1) / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = M * R ^ (n + 1) * (((n : ℝ) + 1) / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) := by ring
        _ ≤ M * R ^ (n + 1) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hsq) (by positivity)
        _ = M * R ^ (n + 1) := mul_one _
    have h2 : |s| ^ n ≤ (1 / (4 * R)) ^ n := pow_le_pow_left₀ (abs_nonneg s) hs n
    calc ((n : ℝ) + 1) * |(taylorUV x y (n + 1)).2 t| * |s| ^ n
        ≤ (M * R ^ (n + 1)) * (1 / (4 * R)) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M * R * (R * (1 / (4 * R))) ^ n := by rw [pow_succ, mul_pow]; ring
      _ = M * R * ((1 : ℝ) / 4) ^ n := by congr 2; field_simp [hR_pos.ne']
  -- Helper for `HasFDerivAt` of a term `g_n (t, s) = c_n(t) * (I * s)^n`
  have hterm_fderiv : ∀ (c c' : ℕ → ℝ → ℝ),
      (∀ n t, HasDerivAt (c n) (c' n t) t) →
      (∀ n t s, |s| ≤ s₀ → ‖(c n t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ ≤ M * ((1 : ℝ) / 4) ^ n) →
      (∀ n t s, |s| ≤ s₀ → ‖(c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ ≤ M * R * ((1 : ℝ) / 4) ^ n) →
      (∀ n t, c' n t = ((n : ℝ) + 1) * c (n + 1) t) →
      ∀ t s, |s| < s₀ →
        HasFDerivAt (fun q : ℝ × ℝ => ∑' n, (c n q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ n)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
            (∑' n, (c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n) +
           ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
            (Complex.I * ∑' n, (c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n)) (t, s) := by
    intro c c' hc hc_bd hc'_bd hc'_eq t s hs
    let dom : Set (ℝ × ℝ) := univ ×ˢ Ioo (-s₀) s₀
    have hdom_open : IsOpen dom := isOpen_univ.prod isOpen_Ioo
    have hdom_pre : IsPreconnected dom := isPreconnected_univ.prod isPreconnected_Ioo
    let fn : ℕ → ℝ × ℝ → ℂ := fun n q => (c n q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ n
    let fn' : ℕ → ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ := fun n q =>
      ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((c' n q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ n) +
      ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (if n = 0 then 0 else (c n q.1 : ℂ) * (n : ℂ) * Complex.I * (Complex.I * (q.2 : ℂ)) ^ (n - 1))
    have hfn_deriv : ∀ n (q : ℝ × ℝ), q ∈ dom → HasFDerivAt (fn n) (fn' n q) q := by
      intro n q _
      have h1 : HasFDerivAt (fun r : ℝ × ℝ => (c n r.1 : ℂ))
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (c' n q.1 : ℂ)) q := by
        have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp q.1 (hc n q.1).hasFDerivAt).comp q
          (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
        refine hcomp.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
        simp [mul_comm]
      have h2 : HasFDerivAt (fun r : ℝ × ℝ => (Complex.I * (r.2 : ℂ)) ^ n)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
            (if n = 0 then 0 else (n : ℂ) * Complex.I * (Complex.I * (q.2 : ℂ)) ^ (n - 1))) q := by
        cases n with
        | zero =>
          simp only [pow_zero, ↓reduceIte, ContinuousLinearMap.smulRight_zero]
          exact hasFDerivAt_const _ q
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hlin : HasFDerivAt (fun r : ℝ × ℝ => Complex.I * (r.2 : ℂ))
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I) q := by
            have hof : HasFDerivAt (fun r : ℝ × ℝ => (r.2 : ℂ))
                (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℂ)) q := by
              have hc2 := (Complex.ofRealCLM.hasFDerivAt.comp q.2 (hasDerivAt_id q.2).hasFDerivAt).comp q
                (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
              refine hc2.congr_fderiv ?_
              apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
              simp
            have hmul := (hasFDerivAt_const Complex.I q).mul hof
            refine hmul.congr_fderiv ?_
            apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
            simp [mul_comm]
          have hpow := hlin.pow (k + 1)
          refine hpow.congr_fderiv ?_
          apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
            ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.real_smul, nsmul_eq_mul,
            Nat.add_sub_cancel]
          push_cast; ring
      have hmul := h1.mul h2
      have hmul_eq : (c n q.1 : ℂ) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (if n = 0 then 0 else (n : ℂ) * Complex.I * (Complex.I * (q.2 : ℂ)) ^ (n - 1)) +
          (Complex.I * (q.2 : ℂ)) ^ n •
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c' n q.1 : ℂ) = fn' n q := by
        apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
        simp only [fn', ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.smul_apply,
          smul_eq_mul, Complex.real_smul]
        split_ifs <;> ring
      exact hmul_eq ▸ hmul
    have hfn'_bd : ∀ n (q : ℝ × ℝ), q ∈ dom →
        ‖fn' n q‖ ≤ M * R * ((1 : ℝ) / 4) ^ n + 4 * M * R * ((1 : ℝ) / 4) ^ n := by
      intro n q hq
      have hqs : |q.2| ≤ s₀ := (abs_lt.mpr hq.2).le
      have hA : ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((c' n q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ n)‖ ≤ M * R * ((1 : ℝ) / 4) ^ n := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ * ‖(c' n q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ n‖
            ≤ 1 * (M * R * ((1 : ℝ) / 4) ^ n) :=
              mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hc'_bd n q.1 q.2 hqs)
                (norm_nonneg _) zero_le_one
          _ = M * R * ((1 : ℝ) / 4) ^ n := one_mul _
      have hB : ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
          (if n = 0 then 0 else (c n q.1 : ℂ) * (n : ℂ) * Complex.I * (Complex.I * (q.2 : ℂ)) ^ (n - 1))‖ ≤
          4 * M * R * ((1 : ℝ) / 4) ^ n := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        cases n with
        | zero => simp; positivity
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have heq_c : (c (k + 1) q.1 : ℂ) * ((k + 1 : ℕ) : ℂ) * Complex.I * (Complex.I * (q.2 : ℂ)) ^ k =
              Complex.I * ((c' k q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ k) := by
            rw [hc'_eq k q.1]; push_cast; ring
          rw [heq_c, norm_mul, Complex.norm_I, one_mul]
          calc ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * ‖(c' k q.1 : ℂ) * (Complex.I * (q.2 : ℂ)) ^ k‖
              ≤ 1 * (M * R * ((1 : ℝ) / 4) ^ k) :=
                mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (hc'_bd k q.1 q.2 hqs)
                  (norm_nonneg _) zero_le_one
            _ = 4 * M * R * ((1 : ℝ) / 4) ^ (k + 1) := by rw [pow_succ]; ring
      exact (norm_add_le _ _).trans (add_le_add hA hB)
    have hsum_u : Summable (fun n : ℕ => M * R * ((1 : ℝ) / 4) ^ n + 4 * M * R * ((1 : ℝ) / 4) ^ n) :=
      (summable_geom_quarter (M * R)).add (summable_geom_quarter (4 * M * R))
    have h0_mem : (t, (0 : ℝ)) ∈ dom := ⟨mem_univ _, by simp [hs₀_pos]⟩
    have h0_sum : Summable (fun n => fn n (t, 0)) :=
      Summable.of_norm_bounded (summable_geom_quarter M) fun n => hc_bd n t 0 (by simp [hs₀_pos.le])
    have hts_mem : (t, s) ∈ dom := ⟨mem_univ _, abs_lt.mp hs⟩
    have hres := hasFDerivAt_tsum_of_isPreconnected hsum_u hdom_open hdom_pre hfn_deriv hfn'_bd h0_mem h0_sum hts_mem
    -- Show `∑' n, fn' n (t, s)` equals the claimed linear map
    have hsum1 : Summable (fun n => ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n)) := by
      refine Summable.of_norm_bounded (summable_geom_quarter (M * R)) fun n => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc _ ≤ 1 * (M * R * ((1 : ℝ) / 4) ^ n) :=
            mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hc'_bd n t s hs.le)
              (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hsum2 : Summable (fun n => ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (if n = 0 then 0 else (c n t : ℂ) * (n : ℂ) * Complex.I * (Complex.I * (s : ℂ)) ^ (n - 1))) := by
      refine Summable.of_norm_bounded (summable_geom_quarter (4 * M * R)) fun n => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      cases n with
      | zero => simp; positivity
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have heq_c : (c (k + 1) t : ℂ) * ((k + 1 : ℕ) : ℂ) * Complex.I * (Complex.I * (s : ℂ)) ^ k =
            Complex.I * ((c' k t : ℂ) * (Complex.I * (s : ℂ)) ^ k) := by
          rw [hc'_eq k t]; push_cast; ring
        rw [heq_c, norm_mul, Complex.norm_I, one_mul]
        calc _ ≤ 1 * (M * R * ((1 : ℝ) / 4) ^ k) :=
              mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (hc'_bd k t s hs.le)
                (norm_nonneg _) zero_le_one
          _ = 4 * M * R * ((1 : ℝ) / 4) ^ (k + 1) := by rw [pow_succ]; ring
    have hsum_c' : Summable (fun n => (c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n) :=
      Summable.of_norm_bounded (summable_geom_quarter (M * R)) fun n => hc'_bd n t s hs.le
    have htsum_eq : ∑' n, fn' n (t, s) =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (∑' n, (c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
          (Complex.I * ∑' n, (c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n) := by
      change ∑' n, (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
          (if n = 0 then 0 else (c n t : ℂ) * (n : ℂ) * Complex.I * (Complex.I * (s : ℂ)) ^ (n - 1))) = _
      rw [hsum1.tsum_add hsum2]
      congr 1
      · apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
        let hev := ContinuousLinearMap.apply ℝ ℂ (dt, ds)
        change hev (∑' n, ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n)) = _
        rw [hev.map_tsum hsum1]
        simp only [hev, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_fst', Complex.real_smul, tsum_mul_left]
      · apply ContinuousLinearMap.ext; rintro ⟨dt, ds⟩
        let hev := ContinuousLinearMap.apply ℝ ℂ (dt, ds)
        change hev (∑' n, ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
          (if n = 0 then 0 else (c n t : ℂ) * (n : ℂ) * Complex.I * (Complex.I * (s : ℂ)) ^ (n - 1))) = _
        rw [hev.map_tsum hsum2]
        have hsum_s : Summable (fun n : ℕ =>
            (ds : ℂ) * (if n = 0 then 0 else (c n t : ℂ) * (n : ℂ) * Complex.I * (Complex.I * (s : ℂ)) ^ (n - 1))) := by
          have hcomp := hev.summable hsum2
          simpa [hev, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.coe_snd', Complex.real_smul] using hcomp
        simp only [hev, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_snd', Complex.real_smul]
        rw [hsum_s.tsum_eq_zero_add]
        simp only [↓reduceIte, mul_zero, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have hrew : (fun n : ℕ => (ds : ℂ) * ((c (n + 1) t : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.I * (Complex.I * (s : ℂ)) ^ n)) =
            fun n : ℕ => ((ds : ℂ) * Complex.I) * ((c' n t : ℂ) * (Complex.I * (s : ℂ)) ^ n) := by
          ext n; rw [hc'_eq n t]; push_cast; ring
        rw [hrew, tsum_mul_left, mul_assoc]
    rwa [htsum_eq] at hres
  refine ⟨hs₀_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · simp only [Zfun, Complex.ofReal_zero, mul_zero]
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    · simp only [Wfun, Complex.ofReal_zero, mul_zero]
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
  · intro t s
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Zfun]; congr 1; ext n; rw [(hper_uv n t).1]
    · simp only [Wfun]; congr 1; ext n; rw [(hper_uv n t).2]
    · simp only [Ztfun]; congr 1; ext n; rw [(hper_uv (n + 1) t).1]
    · simp only [Wtfun]; congr 1; ext n; rw [(hper_uv (n + 1) t).2]
  · intro t s hs
    have hZ_fderiv := hterm_fderiv
      (fun n t => (taylorUV x y n).1 t)
      (fun n t => ((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t)
      (fun n t => (hderiv n t).1) hterm_u hterm_ut (fun _ _ => rfl) t s hs
    have hW_fderiv := hterm_fderiv
      (fun n t => (taylorUV x y n).2 t)
      (fun n t => ((n : ℝ) + 1) * (taylorUV x y (n + 1)).2 t)
      (fun n t => (hderiv n t).2) hterm_v hterm_vt (fun _ _ => rfl) t s hs
    -- ODE identities for `Ztfun` and `Wtfun`
    have hsum_u : Summable (fun n => ‖((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_u n t s hs.le)
        (summable_geom_quarter M)
    have hsum_v : Summable (fun n => ((taylorUV x y n).2 t : ℂ) * (Complex.I * (s : ℂ)) ^ n) :=
      Summable.of_norm_bounded (summable_geom_quarter M) fun n => hterm_v n t s hs.le
    have hsum_u' : Summable (fun n => ((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n) :=
      hsum_u.of_norm
    have hW_eq : Wtfun x y t s = -Zfun x y t s := by
      simp only [Wtfun, Zfun, ← tsum_neg]
      congr 1; ext n
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [taylorUV_succ]
      push_cast
      field_simp [hn1]
    have hZ_eq : Ztfun x y t s = Wfun x y t s - (Zfun x y t s ^ 3 - Zfun x y t s) := by
      let f : ℕ → ℂ := fun n => ((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n
      have hZ2 : Zfun x y t s * Zfun x y t s =
          ∑' k, ∑ a ∈ Finset.range (k + 1), f a * f (k - a) :=
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_u hsum_u
      have hsum_f2 : Summable (fun k => ‖∑ a ∈ Finset.range (k + 1), f a * f (k - a)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (summable_nat_mul_geom_quarter (M ^ 2))
        calc ‖∑ a ∈ Finset.range (k + 1), f a * f (k - a)‖
            ≤ ∑ a ∈ Finset.range (k + 1), ‖f a * f (k - a)‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.range (k + 1), (M * ((1 : ℝ) / 4) ^ a) * (M * ((1 : ℝ) / 4) ^ (k - a)) := by
              apply Finset.sum_le_sum; intro a ha
              rw [Finset.mem_range] at ha
              rw [norm_mul]
              exact mul_le_mul (hterm_u a t s hs.le) (hterm_u (k - a) t s hs.le) (norm_nonneg _) (by positivity)
          _ = ∑ a ∈ Finset.range (k + 1), M ^ 2 * ((1 : ℝ) / 4) ^ k := by
              apply Finset.sum_congr rfl; intro a ha
              rw [Finset.mem_range] at ha
              have hpow : ((1 : ℝ) / 4) ^ a * ((1 : ℝ) / 4) ^ (k - a) = ((1 : ℝ) / 4) ^ k := by
                rw [← pow_add]; congr 1; omega
              calc (M * ((1 : ℝ) / 4) ^ a) * (M * ((1 : ℝ) / 4) ^ (k - a))
                  = M ^ 2 * (((1 : ℝ) / 4) ^ a * ((1 : ℝ) / 4) ^ (k - a)) := by ring
                _ = _ := by rw [hpow]
          _ = M ^ 2 * ((k : ℝ) + 1) * ((1 : ℝ) / 4) ^ k := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hZ3 : Zfun x y t s ^ 3 =
          ∑' n, ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            ((taylorUV x y a).1 t : ℂ) * ((taylorUV x y b).1 t : ℂ) *
            ((taylorUV x y (n - a - b)).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n := by
        have hpow3 : Zfun x y t s ^ 3 = Zfun x y t s * (Zfun x y t s * Zfun x y t s) := by ring
        rw [hpow3, hZ2, Zfun, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_u hsum_f2]
        congr 1; ext n
        apply Finset.sum_congr rfl; intro a ha
        rw [Finset.mem_range] at ha
        rw [Finset.mul_sum]
        have hsub : n - a + 1 = n + 1 - a := by omega
        rw [hsub]
        apply Finset.sum_congr rfl; intro b hb
        rw [Finset.mem_range] at hb
        simp only [f]
        have hpow : (Complex.I * (s : ℂ)) ^ a * ((Complex.I * (s : ℂ)) ^ b * (Complex.I * (s : ℂ)) ^ (n - a - b)) =
            (Complex.I * (s : ℂ)) ^ n := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc ((taylorUV x y a).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ a *
              (((taylorUV x y b).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ b *
               (((taylorUV x y (n - a - b)).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ (n - a - b)))
            = ((taylorUV x y a).1 t : ℂ) * ((taylorUV x y b).1 t : ℂ) * ((taylorUV x y (n - a - b)).1 t : ℂ) *
              ((Complex.I * (s : ℂ)) ^ a * ((Complex.I * (s : ℂ)) ^ b * (Complex.I * (s : ℂ)) ^ (n - a - b))) := by ring
          _ = _ := by rw [hpow]
      have hsum_cube : Summable (fun n => ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
            ((taylorUV x y a).1 t : ℂ) * ((taylorUV x y b).1 t : ℂ) *
            ((taylorUV x y (n - a - b)).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n) := by
        have hsum_ut : Summable (fun n : ℕ => ((((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n) :=
          Summable.of_norm_bounded (summable_geom_quarter (M * R)) fun n => hterm_ut n t s hs.le
        have hrew : (fun n => ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
              ((taylorUV x y a).1 t : ℂ) * ((taylorUV x y b).1 t : ℂ) *
              ((taylorUV x y (n - a - b)).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n) =
            fun n => (((taylorUV x y n).2 t : ℂ) * (Complex.I * (s : ℂ)) ^ n +
                      ((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n) -
                     ((((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n := by
          ext n
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          simp only [taylorUV_succ]
          push_cast
          rw [mul_div_cancel₀ _ (by exact_mod_cast hn1)]
          simp only [← Finset.sum_mul]
          ring
        rw [hrew]
        exact (hsum_v.add hsum_u').sub hsum_ut
      have hrhs : Wfun x y t s - (Zfun x y t s ^ 3 - Zfun x y t s) =
          (Wfun x y t s + Zfun x y t s) - Zfun x y t s ^ 3 := by ring
      rw [hrhs, hZ3, Wfun, Zfun, ← hsum_v.tsum_add hsum_u', ← (hsum_v.add hsum_u').tsum_sub hsum_cube]
      simp only [Ztfun]
      congr 1; ext n
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [taylorUV_succ]
      push_cast
      rw [mul_div_cancel₀ _ (by exact_mod_cast hn1)]
      simp only [← Finset.sum_mul]
      ring
    exact ⟨hZ_fderiv, hW_fderiv, hZ_eq, hW_eq⟩
  · -- Continuity of `Ztfun` on `univ ×ˢ Ioo (-s₀) s₀`
    apply continuousOn_tsum (u := fun n => M * R * ((1 : ℝ) / 4) ^ n) _ (summable_geom_quarter (M * R))
    · intro n q hq; exact hterm_ut n q.1 q.2 (abs_lt.mpr hq.2).le
    · intro n
      have hc : Continuous (taylorUV x y (n + 1)).1 :=
        continuous_iff_continuousAt.mpr fun t => (hderiv (n + 1) t).1.continuousAt
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul (hc.comp continuous_fst))).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow n)).continuousOn
  · -- Continuity of `Wtfun` on `univ ×ˢ Ioo (-s₀) s₀`
    apply continuousOn_tsum (u := fun n => M * R * ((1 : ℝ) / 4) ^ n) _ (summable_geom_quarter (M * R))
    · intro n q hq; exact hterm_vt n q.1 q.2 (abs_lt.mpr hq.2).le
    · intro n
      have hc : Continuous (taylorUV x y (n + 1)).2 :=
        continuous_iff_continuousAt.mpr fun t => (hderiv (n + 1) t).2.continuousAt
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul (hc.comp continuous_fst))).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow n)).continuousOn
  · -- Lipschitz-in-`s` estimates from `s = 0`
    refine ⟨2 * M * R ^ 2 + 2 * M, by positivity, fun t s hs => ?_⟩
    have hsum_tail : ∀ (a : ℕ → ℂ) (A : ℝ), 0 ≤ A →
        (∀ n, ‖a n * (Complex.I * (s : ℂ)) ^ n‖ ≤ A * ((1 : ℝ) / 4) ^ n) →
        (∀ n, ‖a (n + 1) * (Complex.I * (s : ℂ)) ^ n‖ ≤ A * R * ((1 : ℝ) / 4) ^ n) →
        ‖(∑' n, a n * (Complex.I * (s : ℂ)) ^ n) - a 0‖ ≤ (4 / 3) * A * R * |s| := by
      intro a A hA hbd0 hbd1
      have hsum : Summable (fun n => a n * (Complex.I * (s : ℂ)) ^ n) :=
        Summable.of_norm_bounded (summable_geom_quarter A) hbd0
      rw [hsum.tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left]
      have hsum1 : Summable (fun n => ‖a (n + 1) * (Complex.I * (s : ℂ)) ^ (n + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (summable_geom_quarter (A * R * |s|))
        rw [pow_succ, ← mul_assoc, norm_mul, norm_mul Complex.I, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        calc ‖a (n + 1) * (Complex.I * (s : ℂ)) ^ n‖ * |s|
            ≤ (A * R * ((1 : ℝ) / 4) ^ n) * |s| := mul_le_mul_of_nonneg_right (hbd1 n) (abs_nonneg s)
          _ = A * R * |s| * ((1 : ℝ) / 4) ^ n := by ring
      calc ‖∑' n, a (n + 1) * (Complex.I * (s : ℂ)) ^ (n + 1)‖
          ≤ ∑' n, ‖a (n + 1) * (Complex.I * (s : ℂ)) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsum1
        _ ≤ ∑' n, A * R * |s| * ((1 : ℝ) / 4) ^ n := by
            apply hsum1.tsum_le_tsum _ (summable_geom_quarter (A * R * |s|))
            intro n
            rw [pow_succ, ← mul_assoc, norm_mul, norm_mul Complex.I, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
            calc ‖a (n + 1) * (Complex.I * (s : ℂ)) ^ n‖ * |s|
                ≤ (A * R * ((1 : ℝ) / 4) ^ n) * |s| := mul_le_mul_of_nonneg_right (hbd1 n) (abs_nonneg s)
              _ = A * R * |s| * ((1 : ℝ) / 4) ^ n := by ring
        _ = A * R * |s| * (1 - (1 : ℝ) / 4)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = (4 / 3) * A * R * |s| := by norm_num; ring
    have hZ_diff : ‖Zfun x y t s - (x t : ℂ)‖ ≤ (4 / 3) * M * R * |s| := by
      have h0 : ((taylorUV x y 0).1 t : ℂ) = (x t : ℂ) := by simp
      rw [← h0]
      apply hsum_tail (fun n => ((taylorUV x y n).1 t : ℂ)) M (by positivity)
        (fun n => hterm_u n t s hs.le)
      intro n
      have h1 := hterm_ut n t s hs.le
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ‖((taylorUV x y (n + 1)).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖
          ≤ ((n : ℝ) + 1) * ‖((taylorUV x y (n + 1)).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hn1
        _ = ‖((((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ := by
            simp only [Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith [hn1] : (0 : ℝ) < (n : ℝ) + 1)]; ring
        _ ≤ M * R * ((1 : ℝ) / 4) ^ n := h1
    have hW_diff : ‖Wfun x y t s - (y t : ℂ)‖ ≤ (4 / 3) * M * R * |s| := by
      have h0 : ((taylorUV x y 0).2 t : ℂ) = (y t : ℂ) := by simp
      rw [← h0]
      apply hsum_tail (fun n => ((taylorUV x y n).2 t : ℂ)) M (by positivity)
        (fun n => hterm_v n t s hs.le)
      intro n
      have h1 := hterm_vt n t s hs.le
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ‖((taylorUV x y (n + 1)).2 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖
          ≤ ((n : ℝ) + 1) * ‖((taylorUV x y (n + 1)).2 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hn1
        _ = ‖((((n : ℝ) + 1) * (taylorUV x y (n + 1)).2 t : ℝ) : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ := by
            simp only [Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith [hn1] : (0 : ℝ) < (n : ℝ) + 1)]; ring
        _ ≤ M * R * ((1 : ℝ) / 4) ^ n := h1
    have hZt0 : Ztfun x y t 0 = (((((0 : ℕ) : ℝ) + 1) * (taylorUV x y 1).1 t : ℝ) : ℂ) := by
      simp only [Ztfun, Complex.ofReal_zero, mul_zero]
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    have hWt0 : Wtfun x y t 0 = (((((0 : ℕ) : ℝ) + 1) * (taylorUV x y 1).2 t : ℝ) : ℂ) := by
      simp only [Wtfun, Complex.ofReal_zero, mul_zero]
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    have hZt_diff : ‖Ztfun x y t s - Ztfun x y t 0‖ ≤ (4 / 3) * (M * R) * R * |s| := by
      rw [hZt0]
      apply hsum_tail (fun n : ℕ => ((((n : ℝ) + 1) * (taylorUV x y (n + 1)).1 t : ℝ) : ℂ)) (M * R)
        (by positivity) (fun n => hterm_ut n t s hs.le)
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)]
      have h1 : (((n + 1 : ℕ) : ℝ) + 1) * |(taylorUV x y (n + 2)).1 t| ≤ M * R ^ (n + 2) := by
        have := (hbd (n + 2) t).1
        have hsq : (((n + 1 : ℕ) : ℝ) + 1) ≤ ((n + 2 : ℕ) + 1 : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc (((n + 1 : ℕ) : ℝ) + 1) * |(taylorUV x y (n + 2)).1 t|
            ≤ (((n + 1 : ℕ) : ℝ) + 1) * (M * R ^ (n + 2) / ((n + 2 : ℕ) + 1 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = M * R ^ (n + 2) * ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 2 : ℕ) + 1 : ℝ) ^ 2) := by ring
          _ ≤ M * R ^ (n + 2) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hsq) (by positivity)
          _ = M * R ^ (n + 2) := mul_one _
      have h2 : |s| ^ n ≤ (1 / (4 * R)) ^ n := pow_le_pow_left₀ (abs_nonneg s) hs.le n
      calc (((n + 1 : ℕ) : ℝ) + 1) * |(taylorUV x y (n + 2)).1 t| * |s| ^ n
          ≤ (M * R ^ (n + 2)) * (1 / (4 * R)) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = M * R * R * (R * (1 / (4 * R))) ^ n := by rw [pow_succ, pow_succ, mul_pow]; ring
        _ = M * R * R * ((1 : ℝ) / 4) ^ n := by congr 2; field_simp [hR_pos.ne']
    have hWt_diff : ‖Wtfun x y t s - Wtfun x y t 0‖ ≤ (4 / 3) * (M * R) * R * |s| := by
      rw [hWt0]
      apply hsum_tail (fun n : ℕ => ((((n : ℝ) + 1) * (taylorUV x y (n + 1)).2 t : ℝ) : ℂ)) (M * R)
        (by positivity) (fun n => hterm_vt n t s hs.le)
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I_mul_ofReal_pow, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)]
      have h1 : (((n + 1 : ℕ) : ℝ) + 1) * |(taylorUV x y (n + 2)).2 t| ≤ M * R ^ (n + 2) := by
        have := (hbd (n + 2) t).2
        have hsq : (((n + 1 : ℕ) : ℝ) + 1) ≤ ((n + 2 : ℕ) + 1 : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc (((n + 1 : ℕ) : ℝ) + 1) * |(taylorUV x y (n + 2)).2 t|
            ≤ (((n + 1 : ℕ) : ℝ) + 1) * (M * R ^ (n + 2) / ((n + 2 : ℕ) + 1 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = M * R ^ (n + 2) * ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 2 : ℕ) + 1 : ℝ) ^ 2) := by ring
          _ ≤ M * R ^ (n + 2) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hsq) (by positivity)
          _ = M * R ^ (n + 2) := mul_one _
      have h2 : |s| ^ n ≤ (1 / (4 * R)) ^ n := pow_le_pow_left₀ (abs_nonneg s) hs.le n
      calc (((n + 1 : ℕ) : ℝ) + 1) * |(taylorUV x y (n + 2)).2 t| * |s| ^ n
          ≤ (M * R ^ (n + 2)) * (1 / (4 * R)) ^ n := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = M * R * R * (R * (1 / (4 * R))) ^ n := by rw [pow_succ, pow_succ, mul_pow]; ring
        _ = M * R * R * ((1 : ℝ) / 4) ^ n := by congr 2; field_simp [hR_pos.ne']
    have hZ_bd : ‖Zfun x y t s‖ ≤ (4 / 3) * M := by
      have hsum_n : Summable (fun n => ‖((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_u n t s hs.le)
          (summable_geom_quarter M)
      calc ‖Zfun x y t s‖
          ≤ ∑' n, ‖((taylorUV x y n).1 t : ℂ) * (Complex.I * (s : ℂ)) ^ n‖ := norm_tsum_le_tsum_norm hsum_n
        _ ≤ ∑' n, M * ((1 : ℝ) / 4) ^ n :=
            hsum_n.tsum_le_tsum (fun n => hterm_u n t s hs.le) (summable_geom_quarter M)
        _ = (4 / 3) * M := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; ring
    have hR1 : 1 ≤ R := by simp only [R]; nlinarith
    have hR_le_R2 : R ≤ R ^ 2 := by nlinarith [hR1]
    have hMR2 : 0 ≤ M * R ^ 2 := by positivity
    have h1 : (4 / 3) * M * R ≤ 2 * M * R ^ 2 + 2 * M := by
      have : M * R ≤ M * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_R2 (by positivity)
      linarith [hM]
    have h2 : (4 / 3) * (M * R) * R ≤ 2 * M * R ^ 2 + 2 * M := by
      have : (4 / 3) * (M * R) * R = (4 / 3) * (M * R ^ 2) := by ring
      linarith [hM, hMR2]
    refine ⟨hZ_diff.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg s)),
      hW_diff.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg s)),
      hZt_diff.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg s)),
      hWt_diff.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg s)),
      hZ_bd.trans (by linarith [hM, hMR2])⟩

-- Section 4 & 5: Floquet frame, coordinate map `Φ`, positively invariant `U`, and main theorem

lemma hasDerivAt_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Lc : E →L[ℝ] F) {γ : ℝ → E} {v : E} {τ : ℝ}
    (h : HasDerivAt γ v τ) : HasDerivAt (fun r => Lc (γ r)) (Lc v) τ :=
  Lc.hasFDerivAt.comp_hasDerivAt τ h

noncomputable def mulR (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z

@[simp] lemma mulR_apply (z w : ℂ) : mulR z w = w * z := by
  simp [mulR, mul_comm]

lemma periodic_bound {f : ℝ → ℝ} {p : ℝ} (hf : Continuous f) (hp : 0 < p)
    (hper : Function.Periodic f p) : ∃ B > 0, ∀ t, |f t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 p) hf.continuousOn
  refine ⟨max 1 B, by positivity, fun t => ?_⟩
  have hmem : t - ⌊t / p⌋ * p ∈ Icc 0 p := by
    have h1 : (⌊t / p⌋ : ℝ) ≤ t / p := Int.floor_le (t / p)
    have h2 : t / p < (⌊t / p⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / p)
    exact ⟨by have := (le_div_iff₀ hp).mp h1; linarith, by have := (div_lt_iff₀ hp).mp h2; linarith⟩
  have heq : f (t - ⌊t / p⌋ * p) = f t := by
    have hsub : t - ⌊t / p⌋ * p = t + (-⌊t / p⌋ : ℤ) • p := by simp [zsmul_eq_mul]; ring
    rw [hsub, hper.zsmul]
  rw [← heq]
  exact (Real.norm_eq_abs _ ▸ hB _ hmem).trans (le_max_right 1 B)

set_option maxHeartbeats 40000000 in
lemma main_proof (x y : ℝ → ℝ) (p : ℝ) (h : IsRealSolution x y) (hp : 0 < p)
    (hper : ∀ t : ℝ, x (t + p) = x t ∧ y (t + p) = y t)
    (hnc : ¬ ∀ t : ℝ, x t = x 0 ∧ y t = y 0) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ Bornology.IsBounded U ∧
      (∀ t : ℝ, ((x t : ℂ), (y t : ℂ)) ∈ U) ∧
      ∀ (z w : ℝ → ℂ) (T : ℝ), IsComplexSolutionOn z w T → (z 0, w 0) ∈ U →
        ∀ t ∈ Set.Icc (0 : ℝ) T, (z t, w t) ∈ U := by
  -- 1. Uniform bounds on `x, y` and analytic continuation `Z, W`
  have hx_cont : Continuous x := rs_continuous_x h
  have hy_cont : Continuous y := rs_continuous_y h
  obtain ⟨Mx, hMx_pos, hMx⟩ := periodic_bound hx_cont hp (fun t => (hper t).1)
  obtain ⟨My, hMy_pos, hMy⟩ := periodic_bound hy_cont hp (fun t => (hper t).2)
  set M := max 1 (max Mx My)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hxy_bd : ∀ t, |x t| ≤ M ∧ |y t| ≤ M := fun t =>
    ⟨(hMx t).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hMy t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨hs₀_pos, hZW0, hZW_per, hZW_deriv, hZt_cont, hWt_cont, C_Z, hCZ_pos, hZW_lip⟩ :=
    Zfun_Wfun_props h hper hM1 hxy_bd
  set R := 8 + 432 * M ^ 2
  set s₀ := 1 / (4 * R)
  -- 2. Floquet exponent `α > 0` and periodic moving frame `(v, n)`
  have hfloq_neg : ∫ t in (0 : ℝ)..p, (1 - 3 * x t ^ 2) < 0 :=
    floquet_integral_neg h hp hper hnc
  set α := -(∫ t in (0 : ℝ)..p, (1 - 3 * x t ^ 2)) / p
  have hα_pos : 0 < α := div_pos (neg_pos.mpr hfloq_neg) hp
  let b : ℝ → ℝ := fun t => 1 - 3 * x t ^ 2 + α
  have hb_cont : Continuous b :=
    (continuous_const.sub (continuous_const.mul (hx_cont.pow 2))).add continuous_const
  have hb_per : Function.Periodic b p := fun t => by simp only [b, (hper t).1]
  have hb_int0 : ∫ t in (0 : ℝ)..p, b t = 0 := by
    have hf1 : Continuous (fun t => 1 - 3 * x t ^ 2) :=
      continuous_const.sub (continuous_const.mul (hx_cont.pow 2))
    have hf2 : Continuous (fun _ : ℝ => α) := continuous_const
    change ∫ t in (0 : ℝ)..p, ((1 - 3 * x t ^ 2) + α) = 0
    rw [intervalIntegral.integral_add (hf1.intervalIntegrable 0 p) (hf2.intervalIntegrable 0 p),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [α]
    field_simp [hp.ne']
    ring
  let c : ℝ → ℝ := fun t => Real.exp (∫ τ in (0 : ℝ)..t, b τ)
  have hc_pos : ∀ t, 0 < c t := fun t => Real.exp_pos _
  have hc_deriv : ∀ t, HasDerivAt c (b t * c t) t := fun t => by
    have hi : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, b τ) (b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable 0 t)
        (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
    simpa [c, mul_comm] using hi.exp
  have hc_per : Function.Periodic c p := fun t => by
    simp only [c]
    congr 1
    have h1 : ∫ τ in (0 : ℝ)..(t + p), b τ = (∫ τ in (0 : ℝ)..t, b τ) + (∫ τ in t..(t + p), b τ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable 0 t) (hb_cont.intervalIntegrable t (t + p))).symm
    have h2 : ∫ τ in t..(t + p), b τ = ∫ τ in (0 : ℝ)..p, b τ := by
      simpa using hb_per.intervalIntegral_add_eq t 0
    rw [h1, h2, hb_int0, add_zero]
  let vx : ℝ → ℝ := fun t => y t - (x t ^ 3 - x t)
  let vy : ℝ → ℝ := fun t => -x t
  have hvx_deriv : ∀ t, HasDerivAt vx ((1 - 3 * x t ^ 2) * vx t + vy t) t := fun t => by
    have h1 := (h t).2
    have h2 : HasDerivAt (fun s => x s ^ 3 - x s) ((3 * x t ^ 2 - 1) * vx t) t :=
      (((h t).1.pow 3).sub (h t).1).congr_deriv (by simp only [vx]; ring)
    exact (h1.sub h2).congr_deriv (by simp only [vy]; ring)
  have hvy_deriv : ∀ t, HasDerivAt vy (-vx t) t := fun t => (h t).1.neg
  let denom : ℝ → ℝ := fun t => vx t ^ 2 + vy t ^ 2
  have hdenom_pos : ∀ t, 0 < denom t := fun t => by
    rcases real_sol_deriv_ne_zero h hnc t with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  let nx : ℝ → ℝ := fun t => c t * (-vy t / denom t)
  let ny : ℝ → ℝ := fun t => c t * (vx t / denom t)
  have hdet_vn : ∀ t, vx t * ny t - vy t * nx t = c t := fun t => by
    have hd : denom t ≠ 0 := (hdenom_pos t).ne'
    simp only [nx, ny, denom] at hd ⊢
    field_simp [hd]
    ring
  -- Derivatives of `nx` and `ny`
  have hdenom_deriv : ∀ t, HasDerivAt denom (2 * vx t * ((1 - 3 * x t ^ 2) * vx t + vy t) + 2 * vy t * (-vx t)) t :=
    fun t => (((hvx_deriv t).pow 2).add ((hvy_deriv t).pow 2)).congr_deriv (by ring)
  have hnx_diff : ∀ t, DifferentiableAt ℝ nx t := fun t =>
    (hc_deriv t).differentiableAt.mul
      ((hvy_deriv t).neg.differentiableAt.div (hdenom_deriv t).differentiableAt (hdenom_pos t).ne')
  have hny_diff : ∀ t, DifferentiableAt ℝ ny t := fun t =>
    (hc_deriv t).differentiableAt.mul
      ((hvx_deriv t).differentiableAt.div (hdenom_deriv t).differentiableAt (hdenom_pos t).ne')
  let nx' : ℝ → ℝ := deriv nx
  let ny' : ℝ → ℝ := deriv ny
  have hnx_deriv : ∀ t, HasDerivAt nx (nx' t) t := fun t => (hnx_diff t).hasDerivAt
  have hny_deriv : ∀ t, HasDerivAt ny (ny' t) t := fun t => (hny_diff t).hasDerivAt
  have hnx_per : Function.Periodic nx p := fun t => by
    simp only [nx, denom, vx, vy, hc_per t, (hper t).1, (hper t).2]
  have hny_per : Function.Periodic ny p := fun t => by
    simp only [ny, denom, vx, vy, hc_per t, (hper t).1, (hper t).2]
  have hnx'_cont : Continuous nx' := by
    have hform : ∀ t, nx' t = (b t * c t) * (-vy t / denom t) +
        c t * ((vx t * denom t - (-vy t) * (2 * vx t * ((1 - 3 * x t ^ 2) * vx t + vy t) + 2 * vy t * (-vx t))) / denom t ^ 2) := by
      intro t
      have hd : HasDerivAt nx ((b t * c t) * (-vy t / denom t) +
          c t * ((vx t * denom t - (-vy t) * (2 * vx t * ((1 - 3 * x t ^ 2) * vx t + vy t) + 2 * vy t * (-vx t))) / denom t ^ 2)) t :=
        ((hc_deriv t).mul (((hvy_deriv t).neg).div (hdenom_deriv t) (hdenom_pos t).ne')).congr_deriv
          (by simp only [Pi.div_apply, Pi.neg_apply]; ring)
      exact hd.deriv
    rw [funext hform]
    have hvx_c : Continuous vx := hy_cont.sub ((hx_cont.pow 3).sub hx_cont)
    have hvy_c : Continuous vy := hx_cont.neg
    have hden_c : Continuous denom := (hvx_c.pow 2).add (hvy_c.pow 2)
    have hc_c : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc_deriv t).continuousAt
    exact ((hb_cont.mul hc_c).mul (hvy_c.neg.div hden_c fun t => (hdenom_pos t).ne')).add
      (hc_c.mul ((((hvx_c.mul hden_c).sub (hvy_c.neg.mul (((continuous_const.mul hvx_c).mul
        (((continuous_const.sub (continuous_const.mul (hx_cont.pow 2))).mul hvx_c).add hvy_c)).add
        ((continuous_const.mul hvy_c).mul hvx_c.neg)))).div (hden_c.pow 2)
        fun t => pow_ne_zero 2 (hdenom_pos t).ne')))
  have hny'_cont : Continuous ny' := by
    have hform : ∀ t, ny' t = (b t * c t) * (vx t / denom t) +
        c t * ((((1 - 3 * x t ^ 2) * vx t + vy t) * denom t - vx t * (2 * vx t * ((1 - 3 * x t ^ 2) * vx t + vy t) + 2 * vy t * (-vx t))) / denom t ^ 2) := by
      intro t
      have hd : HasDerivAt ny ((b t * c t) * (vx t / denom t) +
          c t * ((((1 - 3 * x t ^ 2) * vx t + vy t) * denom t - vx t * (2 * vx t * ((1 - 3 * x t ^ 2) * vx t + vy t) + 2 * vy t * (-vx t))) / denom t ^ 2)) t :=
        ((hc_deriv t).mul ((hvx_deriv t).div (hdenom_deriv t) (hdenom_pos t).ne')).congr_deriv
          (by simp only [Pi.div_apply])
      exact hd.deriv
    rw [funext hform]
    have hvx_c : Continuous vx := hy_cont.sub ((hx_cont.pow 3).sub hx_cont)
    have hvy_c : Continuous vy := hx_cont.neg
    have hden_c : Continuous denom := (hvx_c.pow 2).add (hvy_c.pow 2)
    have hc_c : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc_deriv t).continuousAt
    exact ((hb_cont.mul hc_c).mul (hvx_c.div hden_c fun t => (hdenom_pos t).ne')).add
      (hc_c.mul ((((((continuous_const.sub (continuous_const.mul (hx_cont.pow 2))).mul hvx_c).add hvy_c).mul hden_c).sub
        (hvx_c.mul (((continuous_const.mul hvx_c).mul
        (((continuous_const.sub (continuous_const.mul (hx_cont.pow 2))).mul hvx_c).add hvy_c)).add
        ((continuous_const.mul hvy_c).mul hvx_c.neg)))).div (hden_c.pow 2)
        fun t => pow_ne_zero 2 (hdenom_pos t).ne'))
  -- Floquet identity: `A(t) n(t) - n'(t) = a_tilde(t) v(t) - α n(t)`
  have hdet_floq : ∀ t,
      vx t * (-nx t - ny' t + α * ny t) -
      vy t * ((1 - 3 * x t ^ 2) * nx t + ny t - nx' t + α * nx t) = 0 := by
    intro t
    have hderiv_det : HasDerivAt (fun s => vx s * ny s - vy s * nx s)
        (((1 - 3 * x t ^ 2) * vx t + vy t) * ny t + vx t * ny' t -
         ((-vx t) * nx t + vy t * nx' t)) t :=
      ((hvx_deriv t).mul (hny_deriv t)).sub ((hvy_deriv t).mul (hnx_deriv t))
    have hderiv_c : HasDerivAt (fun s => vx s * ny s - vy s * nx s) (b t * c t) t := by
      have : (fun s => vx s * ny s - vy s * nx s) = c := funext hdet_vn
      rw [this]; exact hc_deriv t
    have heq := hderiv_det.unique hderiv_c
    rw [← hdet_vn t] at heq
    simp only [b] at heq
    linarith
  let atilde : ℝ → ℝ := fun t =>
    (((1 - 3 * x t ^ 2) * nx t + ny t - nx' t + α * nx t) * vx t +
     (-nx t - ny' t + α * ny t) * vy t) / denom t
  have hfloq_x : ∀ t, (1 - 3 * x t ^ 2) * nx t + ny t - nx' t + α * nx t = atilde t * vx t := by
    intro t
    have hd : denom t ≠ 0 := (hdenom_pos t).ne'
    have h0 := hdet_floq t
    simp only [atilde, denom] at hd ⊢
    field_simp [hd]
    linear_combination (-vy t) * h0
  have hfloq_y : ∀ t, -nx t - ny' t + α * ny t = atilde t * vy t := by
    intro t
    have hd : denom t ≠ 0 := (hdenom_pos t).ne'
    have h0 := hdet_floq t
    simp only [atilde, denom] at hd ⊢
    field_simp [hd]
    linear_combination (vx t) * h0
  -- 3. Coordinate map `Φ : ℝ × ℝ × ℂ → ℂ × ℂ` and its derivative `L`
  let Φ : ℝ × ℝ × ℂ → ℂ × ℂ := fun q =>
    (Zfun x y q.1 q.2.1 + q.2.2 * (nx q.1 : ℂ), Wfun x y q.1 q.2.1 + q.2.2 * (ny q.1 : ℂ))
  let L : ℝ × ℝ × ℂ → (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ) := fun q =>
    ContinuousLinearMap.prod
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ))
          (Ztfun x y q.1 q.2.1 + q.2.2 * (nx' q.1 : ℂ)) +
       ContinuousLinearMap.smulRight
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
          (Complex.I * Ztfun x y q.1 q.2.1) +
       (mulR (nx q.1 : ℂ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))))
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ))
          (Wtfun x y q.1 q.2.1 + q.2.2 * (ny' q.1 : ℂ)) +
       ContinuousLinearMap.smulRight
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
          (Complex.I * Wtfun x y q.1 q.2.1) +
       (mulR (ny q.1 : ℂ)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))))
  have hL_apply : ∀ q v, L q v =
      ((v.1 : ℂ) * (Ztfun x y q.1 q.2.1 + q.2.2 * (nx' q.1 : ℂ)) +
       (v.2.1 : ℂ) * (Complex.I * Ztfun x y q.1 q.2.1) + v.2.2 * (nx q.1 : ℂ),
       (v.1 : ℂ) * (Wtfun x y q.1 q.2.1 + q.2.2 * (ny' q.1 : ℂ)) +
       (v.2.1 : ℂ) * (Complex.I * Wtfun x y q.1 q.2.1) + v.2.2 * (ny q.1 : ℂ)) := by
    intro q ⟨dt, ds, dζ⟩
    ext <;> simp [L, Complex.real_smul] <;> ring
  have hΦ_fderiv : ∀ q : ℝ × ℝ × ℂ, |q.2.1| < s₀ → HasFDerivAt Φ (L q) q := by
    intro q hqs
    let π₁₂ : (ℝ × ℝ × ℂ) →L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
    have hZ_comp := (hZW_deriv q.1 q.2.1 hqs).1.comp q π₁₂.hasFDerivAt
    have hW_comp := (hZW_deriv q.1 q.2.1 hqs).2.1.comp q π₁₂.hasFDerivAt
    have hζ_f : HasFDerivAt (fun r : ℝ × ℝ × ℂ => r.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) q :=
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp q (hasFDerivAt_snd (𝕜 := ℝ)))
    have hnx_f : HasFDerivAt (fun r : ℝ × ℝ × ℂ => (nx r.1 : ℂ))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) (nx' q.1 : ℂ)) q := by
      have hc1 := (Complex.ofRealCLM.hasFDerivAt.comp q.1 (hnx_deriv q.1).hasFDerivAt).comp q
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
      have heq : (Complex.ofRealCLM.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (nx' q.1))).comp
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) (nx' q.1 : ℂ) := by
        apply ContinuousLinearMap.ext; rintro ⟨dt, ds, dζ⟩; simp [mul_comm]
      exact heq ▸ hc1
    have hny_f : HasFDerivAt (fun r : ℝ × ℝ × ℂ => (ny r.1 : ℂ))
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) (ny' q.1 : ℂ)) q := by
      have hc1 := (Complex.ofRealCLM.hasFDerivAt.comp q.1 (hny_deriv q.1).hasFDerivAt).comp q
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
      have heq : (Complex.ofRealCLM.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (ny' q.1))).comp
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) (ny' q.1 : ℂ) := by
        apply ContinuousLinearMap.ext; rintro ⟨dt, ds, dζ⟩; simp [mul_comm]
      exact heq ▸ hc1
    have h1 := hZ_comp.add (hζ_f.mul hnx_f)
    have h2 := hW_comp.add (hζ_f.mul hny_f)
    refine (h1.prodMk h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dt, ds, dζ⟩
    rw [hL_apply]
    ext <;> simp [π₁₂, Complex.real_smul] <;> ring
  -- Continuity of `L` on `|s| < s₀`, hence `HasStrictFDerivAt Φ (L q) q`
  have hL_cont : ContinuousOn L {q : ℝ × ℝ × ℂ | |q.2.1| < s₀} := by
    have hmap : Continuous (fun q : ℝ × ℝ × ℂ => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hZt_c : ContinuousOn (fun q : ℝ × ℝ × ℂ => Ztfun x y q.1 q.2.1) {q | |q.2.1| < s₀} :=
      hZt_cont.comp hmap.continuousOn fun q hq => ⟨mem_univ _, abs_lt.mp hq⟩
    have hWt_c : ContinuousOn (fun q : ℝ × ℝ × ℂ => Wtfun x y q.1 q.2.1) {q | |q.2.1| < s₀} :=
      hWt_cont.comp hmap.continuousOn fun q hq => ⟨mem_univ _, abs_lt.mp hq⟩
    have hnx_c : Continuous nx := continuous_iff_continuousAt.mpr fun t => (hnx_deriv t).continuousAt
    have hny_c : Continuous ny := continuous_iff_continuousAt.mpr fun t => (hny_deriv t).continuousAt
    -- `L` is continuous as a sum/prod of continuous `smulRight` and `mulLeftRight` terms
    have hsmul_c : ∀ (f : (ℝ × ℝ × ℂ) →L[ℝ] ℝ) (g : ℝ × ℝ × ℂ → ℂ),
        ContinuousOn g {q | |q.2.1| < s₀} →
        ContinuousOn (fun q => ContinuousLinearMap.smulRight f (g q)) {q | |q.2.1| < s₀} := by
      intro f g hg
      exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℂ) ℂ f).continuous.comp_continuousOn hg
    have hmul_c : ∀ (g : ℝ × ℝ × ℂ → ℂ), Continuous g →
        ContinuousOn (fun q => (mulR (g q)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))) {q | |q.2.1| < s₀} := by
      intro g hg
      have h1 : Continuous (fun z : ℂ => (mulR z).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))) := by
        have hlin : Continuous (fun z : ℂ => mulR z) := by
          let T : ℂ →ₗ[ℝ] (ℂ →L[ℝ] ℂ) :=
            { toFun := fun z => mulR z
              map_add' := fun z₁ z₂ => by apply ContinuousLinearMap.ext; intro w; simp [mul_add]
              map_smul' := fun r z => by apply ContinuousLinearMap.ext; intro w; simp [Complex.real_smul]; ring }
          exact T.continuous_of_finiteDimensional
        exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℂ) ℂ ℂ |>.flip
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))).continuous.comp hlin
      exact (h1.comp hg).continuousOn
    have hprod_c : Continuous (fun p : ((ℝ × ℝ × ℂ) →L[ℝ] ℂ) × ((ℝ × ℝ × ℂ) →L[ℝ] ℂ) =>
        ContinuousLinearMap.prod p.1 p.2) := by
      let P : (((ℝ × ℝ × ℂ) →L[ℝ] ℂ) × ((ℝ × ℝ × ℂ) →L[ℝ] ℂ)) →ₗ[ℝ] ((ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
        { toFun := fun p => ContinuousLinearMap.prod p.1 p.2
          map_add' := fun p q => by apply ContinuousLinearMap.ext; intro v; rfl
          map_smul' := fun r p => by apply ContinuousLinearMap.ext; intro v; rfl }
      exact P.continuous_of_finiteDimensional
    refine hprod_c.continuousOn.comp (ContinuousOn.prodMk ?_ ?_) (fun _ _ => mem_univ _)
    · exact ((hsmul_c _ _ (hZt_c.add ((continuous_snd.comp continuous_snd).continuousOn.mul
        (Complex.continuous_ofReal.comp (hnx'_cont.comp continuous_fst)).continuousOn))).add
        (hsmul_c _ _ (continuousOn_const.mul hZt_c))).add
        (hmul_c _ (Complex.continuous_ofReal.comp (hnx_c.comp continuous_fst)))
    · exact ((hsmul_c _ _ (hWt_c.add ((continuous_snd.comp continuous_snd).continuousOn.mul
        (Complex.continuous_ofReal.comp (hny'_cont.comp continuous_fst)).continuousOn))).add
        (hsmul_c _ _ (continuousOn_const.mul hWt_c))).add
        (hmul_c _ (Complex.continuous_ofReal.comp (hny_c.comp continuous_fst)))
  have hΦ_strict : ∀ q : ℝ × ℝ × ℂ, |q.2.1| < s₀ → HasStrictFDerivAt Φ (L q) q := by
    intro q hqs
    have hopen : IsOpen {r : ℝ × ℝ × ℂ | |r.2.1| < s₀} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.eventually_of_mem (hopen.mem_nhds hqs) fun r hr => hΦ_fderiv r hr)
      (hL_cont.continuousAt (hopen.mem_nhds hqs))
  -- 4. Uniform invertibility of `L q` for small `|s|, ‖ζ‖`
  have hZt0_eq : ∀ t, Ztfun x y t 0 = (vx t : ℂ) := fun t => by
    have := (hZW_deriv t 0 (by simpa using hs₀_pos)).2.2.1
    rw [(hZW0 t).1, (hZW0 t).2] at this
    simpa [vx] using this
  have hWt0_eq : ∀ t, Wtfun x y t 0 = (vy t : ℂ) := fun t => by
    have := (hZW_deriv t 0 (by simpa using hs₀_pos)).2.2.2
    rw [(hZW0 t).1] at this
    simpa [vy] using this
  -- Explicit inverse `E_t` of `L (t, 0, 0)`
  let E_inv : ℝ → (ℂ × ℂ) →L[ℝ] (ℝ × ℝ × ℂ) := fun t =>
    let f₁ : (ℂ × ℂ) →L[ℝ] ℂ :=
      (mulR ((ny t / c t : ℝ) : ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ) -
      (mulR ((nx t / c t : ℝ) : ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)
    let f₂ : (ℂ × ℂ) →L[ℝ] ℂ :=
      (mulR ((-vy t / c t : ℝ) : ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      (mulR ((vx t / c t : ℝ) : ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)
    ContinuousLinearMap.prod (Complex.reCLM.comp f₁)
      (ContinuousLinearMap.prod (Complex.imCLM.comp f₁) f₂)
  have hE_left : ∀ t v, E_inv t (L (t, 0, 0) v) = v := by
    intro t ⟨dt, ds, dζ⟩
    have hc0 : (c t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_pos t).ne'
    have hdet : (vx t : ℂ) * (ny t : ℂ) - (vy t : ℂ) * (nx t : ℂ) = (c t : ℂ) := by
      exact_mod_cast hdet_vn t
    rw [hL_apply, hZt0_eq, hWt0_eq]
    simp only [zero_mul, add_zero, E_inv, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', mulR_apply, one_mul, Complex.reCLM_apply,
      Complex.imCLM_apply]
    have h1 : (((dt : ℂ) * (vx t : ℂ) + (ds : ℂ) * (Complex.I * (vx t : ℂ)) + dζ * (nx t : ℂ)) *
        ((ny t / c t : ℝ) : ℂ) -
        ((dt : ℂ) * (vy t : ℂ) + (ds : ℂ) * (Complex.I * (vy t : ℂ)) + dζ * (ny t : ℂ)) *
        ((nx t / c t : ℝ) : ℂ)) = (dt : ℂ) + (ds : ℂ) * Complex.I := by
      push_cast
      field_simp [hc0]
      linear_combination ((dt : ℂ) + (ds : ℂ) * Complex.I) * hdet
    have h2 : (((dt : ℂ) * (vx t : ℂ) + (ds : ℂ) * (Complex.I * (vx t : ℂ)) + dζ * (nx t : ℂ)) *
        ((-vy t / c t : ℝ) : ℂ) +
        ((dt : ℂ) * (vy t : ℂ) + (ds : ℂ) * (Complex.I * (vy t : ℂ)) + dζ * (ny t : ℂ)) *
        ((vx t / c t : ℝ) : ℂ)) = dζ := by
      push_cast
      field_simp [hc0]
      linear_combination dζ * hdet
    rw [h1, h2]
    ext <;> simp
  have hE_right : ∀ t w, L (t, 0, 0) (E_inv t w) = w := by
    intro t ⟨w₁, w₂⟩
    have hc0 : (c t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_pos t).ne'
    have hdet : (vx t : ℂ) * (ny t : ℂ) - (vy t : ℂ) * (nx t : ℂ) = (c t : ℂ) := by
      exact_mod_cast hdet_vn t
    rw [hL_apply, hZt0_eq, hWt0_eq]
    simp only [zero_mul, add_zero, E_inv, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', mulR_apply, one_mul, Complex.reCLM_apply,
      Complex.imCLM_apply]
    set z₁ := w₁ * ((ny t / c t : ℝ) : ℂ) - w₂ * ((nx t / c t : ℝ) : ℂ)
    set z₂ := w₁ * ((-vy t / c t : ℝ) : ℂ) + w₂ * ((vx t / c t : ℝ) : ℂ)
    have hreim : (z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I = z₁ := Complex.re_add_im z₁
    have hcalc1 : (z₁.re : ℂ) * (vx t : ℂ) + (z₁.im : ℂ) * (Complex.I * (vx t : ℂ)) + z₂ * (nx t : ℂ) = w₁ := by
      have hfac : (z₁.re : ℂ) * (vx t : ℂ) + (z₁.im : ℂ) * (Complex.I * (vx t : ℂ)) = z₁ * (vx t : ℂ) := by
        calc (z₁.re : ℂ) * (vx t : ℂ) + (z₁.im : ℂ) * (Complex.I * (vx t : ℂ))
            = ((z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I) * (vx t : ℂ) := by ring
          _ = z₁ * (vx t : ℂ) := by rw [hreim]
      rw [hfac]
      simp only [z₁, z₂]; push_cast; field_simp [hc0]
      linear_combination w₁ * hdet
    have hcalc2 : (z₁.re : ℂ) * (vy t : ℂ) + (z₁.im : ℂ) * (Complex.I * (vy t : ℂ)) + z₂ * (ny t : ℂ) = w₂ := by
      have hfac : (z₁.re : ℂ) * (vy t : ℂ) + (z₁.im : ℂ) * (Complex.I * (vy t : ℂ)) = z₁ * (vy t : ℂ) := by
        calc (z₁.re : ℂ) * (vy t : ℂ) + (z₁.im : ℂ) * (Complex.I * (vy t : ℂ))
            = ((z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I) * (vy t : ℂ) := by ring
          _ = z₁ * (vy t : ℂ) := by rw [hreim]
      rw [hfac]
      simp only [z₁, z₂]; push_cast; field_simp [hc0]
      linear_combination w₂ * hdet
    exact Prod.ext hcalc1 hcalc2
  -- Uniform bounds on periodic functions `nx, ny, nx', ny', atilde, 1/c, vx, vy`
  have hnx_c : Continuous nx := continuous_iff_continuousAt.mpr fun t => (hnx_deriv t).continuousAt
  have hny_c : Continuous ny := continuous_iff_continuousAt.mpr fun t => (hny_deriv t).continuousAt
  have hvx_c : Continuous vx := hy_cont.sub ((hx_cont.pow 3).sub hx_cont)
  have hvy_c : Continuous vy := hx_cont.neg
  have hc_c : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc_deriv t).continuousAt
  have hden_c : Continuous denom := (hvx_c.pow 2).add (hvy_c.pow 2)
  have hatilde_c : Continuous atilde :=
    ((((((continuous_const.sub (continuous_const.mul (hx_cont.pow 2))).mul hnx_c).add hny_c).sub hnx'_cont).add
      (continuous_const.mul hnx_c)).mul hvx_c |>.add
      (((hnx_c.neg.sub hny'_cont).add (continuous_const.mul hny_c)).mul hvy_c)).div hden_c fun t => (hdenom_pos t).ne'
  have hnx'_per : Function.Periodic nx' p := fun t => by
    have h1 : HasDerivAt (fun s => nx (s + p)) (nx' (t + p)) t := by
      exact HasDerivAt.comp_add_const t p (hnx_deriv (t + p))
    have h2 : (fun s => nx (s + p)) = nx := funext hnx_per
    rw [h2] at h1
    exact h1.unique (hnx_deriv t)
  have hny'_per : Function.Periodic ny' p := fun t => by
    have h1 : HasDerivAt (fun s => ny (s + p)) (ny' (t + p)) t := by
      exact HasDerivAt.comp_add_const t p (hny_deriv (t + p))
    have h2 : (fun s => ny (s + p)) = ny := funext hny_per
    rw [h2] at h1
    exact h1.unique (hny_deriv t)
  have hatilde_per : Function.Periodic atilde p := fun t => by
    simp only [atilde, denom, vx, vy, (hper t).1, (hper t).2, hnx_per t, hny_per t, hnx'_per t, hny'_per t]
  obtain ⟨B_n, hBn_pos, hBn_x⟩ := periodic_bound hnx_c hp hnx_per
  obtain ⟨B_ny, hBny_pos, hBny⟩ := periodic_bound hny_c hp hny_per
  obtain ⟨B_n', hBn'_pos, hBn'_x⟩ := periodic_bound hnx'_cont hp hnx'_per
  obtain ⟨B_ny', hBny'_pos, hBny'⟩ := periodic_bound hny'_cont hp hny'_per
  obtain ⟨B_a, hBa_pos, hBa⟩ := periodic_bound hatilde_c hp hatilde_per
  obtain ⟨B_vx, hBvx_pos, hBvx⟩ := periodic_bound hvx_c hp (fun t => by simp only [vx, (hper t).1, (hper t).2])
  obtain ⟨B_vy, hBvy_pos, hBvy⟩ := periodic_bound hvy_c hp (fun t => by simp only [vy, (hper t).1])
  obtain ⟨B_cinv, hBcinv_pos, hBcinv⟩ := periodic_bound
    (continuous_const.div hc_c fun t => (hc_pos t).ne') hp (fun t => by simp [hc_per t])
  set Bn := max B_n B_ny
  set Bn' := max B_n' B_ny'
  set Bv := max B_vx B_vy
  have hBn_pos' : 0 < Bn := lt_of_lt_of_le hBn_pos (le_max_left _ _)
  have hBn'_pos' : 0 < Bn' := lt_of_lt_of_le hBn'_pos (le_max_left _ _)
  have hBv_pos' : 0 < Bv := lt_of_lt_of_le hBvx_pos (le_max_left _ _)
  -- Uniform bound `B_E` on `‖E_inv t w‖ ≤ B_E * ‖w‖`
  set B_E := 2 * (Bn + Bv) * B_cinv + 1
  have hBE_pos : 0 < B_E := by positivity
  have hE_norm : ∀ t w, ‖E_inv t w‖ ≤ B_E * ‖w‖ := by
    intro t ⟨w₁, w₂⟩
    have hw1 : ‖w₁‖ ≤ ‖(w₁, w₂)‖ := le_max_left _ _
    have hw2 : ‖w₂‖ ≤ ‖(w₁, w₂)‖ := le_max_right _ _
    have hcinv_bd : |1 / c t| ≤ B_cinv := hBcinv t
    have hcinv_pos : 0 < 1 / c t := by positivity
    rw [abs_of_pos hcinv_pos] at hcinv_bd
    have hny_bd : |ny t| ≤ Bn := (hBny t).trans (le_max_right _ _)
    have hnx_bd : |nx t| ≤ Bn := (hBn_x t).trans (le_max_left _ _)
    have hvx_bd : |vx t| ≤ Bv := (hBvx t).trans (le_max_left _ _)
    have hvy_bd : |vy t| ≤ Bv := (hBvy t).trans (le_max_right _ _)
    have hEval : E_inv t (w₁, w₂) =
        ((w₁ * ((ny t / c t : ℝ) : ℂ) - w₂ * ((nx t / c t : ℝ) : ℂ)).re,
         (w₁ * ((ny t / c t : ℝ) : ℂ) - w₂ * ((nx t / c t : ℝ) : ℂ)).im,
         w₁ * ((-vy t / c t : ℝ) : ℂ) + w₂ * ((vx t / c t : ℝ) : ℂ)) := by
      simp only [E_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', mulR_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [hEval]
    set z₁ := w₁ * ((ny t / c t : ℝ) : ℂ) - w₂ * ((nx t / c t : ℝ) : ℂ)
    set z₂ := w₁ * ((-vy t / c t : ℝ) : ℂ) + w₂ * ((vx t / c t : ℝ) : ℂ)
    have hz1 : ‖z₁‖ ≤ B_E * ‖(w₁, w₂)‖ := by
      calc ‖z₁‖ ≤ ‖w₁ * ((ny t / c t : ℝ) : ℂ)‖ + ‖w₂ * ((nx t / c t : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖w₁‖ * |ny t / c t| + ‖w₂‖ * |nx t / c t| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = ‖w₁‖ * (|ny t| * (1 / c t)) + ‖w₂‖ * (|nx t| * (1 / c t)) := by
            rw [abs_div, abs_div, abs_of_pos (hc_pos t), div_eq_mul_one_div (|ny t|), div_eq_mul_one_div (|nx t|)]
        _ ≤ ‖(w₁, w₂)‖ * (Bn * B_cinv) + ‖(w₁, w₂)‖ * (Bn * B_cinv) := by
            gcongr
        _ ≤ B_E * ‖(w₁, w₂)‖ := by
            have hwn : 0 ≤ ‖(w₁, w₂)‖ := norm_nonneg _
            have hle_c : 2 * (Bn * B_cinv) ≤ B_E := by
              have : 0 ≤ Bv * B_cinv := by positivity
              simp only [B_E]; linarith
            calc ‖(w₁, w₂)‖ * (Bn * B_cinv) + ‖(w₁, w₂)‖ * (Bn * B_cinv)
                = (2 * (Bn * B_cinv)) * ‖(w₁, w₂)‖ := by ring
              _ ≤ B_E * ‖(w₁, w₂)‖ := mul_le_mul_of_nonneg_right hle_c hwn
    have hz2 : ‖z₂‖ ≤ B_E * ‖(w₁, w₂)‖ := by
      calc ‖z₂‖ ≤ ‖w₁ * ((-vy t / c t : ℝ) : ℂ)‖ + ‖w₂ * ((vx t / c t : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖w₁‖ * |-vy t / c t| + ‖w₂‖ * |vx t / c t| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = ‖w₁‖ * (|vy t| * (1 / c t)) + ‖w₂‖ * (|vx t| * (1 / c t)) := by
            rw [abs_div, abs_div, abs_neg, abs_of_pos (hc_pos t), div_eq_mul_one_div (|vy t|), div_eq_mul_one_div (|vx t|)]
        _ ≤ ‖(w₁, w₂)‖ * (Bv * B_cinv) + ‖(w₁, w₂)‖ * (Bv * B_cinv) := by gcongr
        _ ≤ B_E * ‖(w₁, w₂)‖ := by
            have hwn : 0 ≤ ‖(w₁, w₂)‖ := norm_nonneg _
            have hle_c : 2 * (Bv * B_cinv) ≤ B_E := by
              have : 0 ≤ Bn * B_cinv := by positivity
              simp only [B_E]; linarith
            calc ‖(w₁, w₂)‖ * (Bv * B_cinv) + ‖(w₁, w₂)‖ * (Bv * B_cinv)
                = (2 * (Bv * B_cinv)) * ‖(w₁, w₂)‖ := by ring
              _ ≤ B_E * ‖(w₁, w₂)‖ := mul_le_mul_of_nonneg_right hle_c hwn
    have hre : ‖z₁.re‖ ≤ ‖z₁‖ := Complex.abs_re_le_norm z₁
    have him : ‖z₁.im‖ ≤ ‖z₁‖ := Complex.abs_im_le_norm z₁
    change max ‖z₁.re‖ (max ‖z₁.im‖ ‖z₂‖) ≤ B_E * ‖(w₁, w₂)‖
    exact max_le (hre.trans hz1) (max_le (him.trans hz1) hz2)
  -- Bound on `‖(L q - L (q.1, 0, 0)) v‖`
  set C_L := 2 * C_Z + Bn'
  have hCL_pos : 0 < C_L := by positivity
  have hL_diff : ∀ q : ℝ × ℝ × ℂ, |q.2.1| < s₀ → ∀ v,
      ‖(L q - L (q.1, 0, 0)) v‖ ≤ C_L * (|q.2.1| + ‖q.2.2‖) * ‖v‖ := by
    intro ⟨t, s, ζ⟩ hs ⟨dt, ds, dζ⟩
    have hdt : |dt| ≤ ‖(dt, ds, dζ)‖ := le_max_left _ _
    have hds : |ds| ≤ ‖(dt, ds, dζ)‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hlip := hZW_lip t s hs
    have hnx'_bd : |nx' t| ≤ Bn' := (hBn'_x t).trans (le_max_left _ _)
    have hny'_bd : |ny' t| ≤ Bn' := (hBny' t).trans (le_max_right _ _)
    rw [ContinuousLinearMap.sub_apply, hL_apply, hL_apply, Prod.mk_sub_mk]
    dsimp only
    change max _ _ ≤ _
    apply max_le
    · have heq : ((dt : ℂ) * (Ztfun x y t s + ζ * (nx' t : ℂ)) + (ds : ℂ) * (Complex.I * Ztfun x y t s) + dζ * (nx t : ℂ)) -
          ((dt : ℂ) * (Ztfun x y t 0 + 0 * (nx' t : ℂ)) + (ds : ℂ) * (Complex.I * Ztfun x y t 0) + dζ * (nx t : ℂ)) =
          (dt : ℂ) * (Ztfun x y t s - Ztfun x y t 0) + (dt : ℂ) * (ζ * (nx' t : ℂ)) +
          (ds : ℂ) * Complex.I * (Ztfun x y t s - Ztfun x y t 0) := by ring
      rw [heq]
      calc _ ≤ ‖(dt : ℂ) * (Ztfun x y t s - Ztfun x y t 0) + (dt : ℂ) * (ζ * (nx' t : ℂ))‖ +
              ‖(ds : ℂ) * Complex.I * (Ztfun x y t s - Ztfun x y t 0)‖ := norm_add_le _ _
        _ ≤ ‖(dt : ℂ) * (Ztfun x y t s - Ztfun x y t 0)‖ + ‖(dt : ℂ) * (ζ * (nx' t : ℂ))‖ +
              ‖(ds : ℂ) * Complex.I * (Ztfun x y t s - Ztfun x y t 0)‖ := by
              have h3 := norm_add_le ((dt : ℂ) * (Ztfun x y t s - Ztfun x y t 0)) ((dt : ℂ) * (ζ * (nx' t : ℂ)))
              linarith
        _ = |dt| * ‖Ztfun x y t s - Ztfun x y t 0‖ + |dt| * (‖ζ‖ * |nx' t|) +
              |ds| * ‖Ztfun x y t s - Ztfun x y t 0‖ := by
              simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        _ ≤ ‖(dt, ds, dζ)‖ * (C_Z * |s|) + ‖(dt, ds, dζ)‖ * (‖ζ‖ * Bn') +
              ‖(dt, ds, dζ)‖ * (C_Z * |s|) := by
              gcongr
              · exact hlip.2.2.1
              · exact hlip.2.2.1
        _ ≤ C_L * (|s| + ‖ζ‖) * ‖(dt, ds, dζ)‖ := by
              have hfac : ‖(dt, ds, dζ)‖ * (C_Z * |s|) + ‖(dt, ds, dζ)‖ * (‖ζ‖ * Bn') + ‖(dt, ds, dζ)‖ * (C_Z * |s|) =
                  (2 * C_Z * |s| + Bn' * ‖ζ‖) * ‖(dt, ds, dζ)‖ := by ring
              rw [hfac]
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              simp only [C_L]
              nlinarith [hCZ_pos, hBn'_pos', abs_nonneg s, norm_nonneg ζ]
    · have heq : ((dt : ℂ) * (Wtfun x y t s + ζ * (ny' t : ℂ)) + (ds : ℂ) * (Complex.I * Wtfun x y t s) + dζ * (ny t : ℂ)) -
          ((dt : ℂ) * (Wtfun x y t 0 + 0 * (ny' t : ℂ)) + (ds : ℂ) * (Complex.I * Wtfun x y t 0) + dζ * (ny t : ℂ)) =
          (dt : ℂ) * (Wtfun x y t s - Wtfun x y t 0) + (dt : ℂ) * (ζ * (ny' t : ℂ)) +
          (ds : ℂ) * Complex.I * (Wtfun x y t s - Wtfun x y t 0) := by ring
      rw [heq]
      calc _ ≤ ‖(dt : ℂ) * (Wtfun x y t s - Wtfun x y t 0) + (dt : ℂ) * (ζ * (ny' t : ℂ))‖ +
              ‖(ds : ℂ) * Complex.I * (Wtfun x y t s - Wtfun x y t 0)‖ := norm_add_le _ _
        _ ≤ ‖(dt : ℂ) * (Wtfun x y t s - Wtfun x y t 0)‖ + ‖(dt : ℂ) * (ζ * (ny' t : ℂ))‖ +
              ‖(ds : ℂ) * Complex.I * (Wtfun x y t s - Wtfun x y t 0)‖ := by
              have h3 := norm_add_le ((dt : ℂ) * (Wtfun x y t s - Wtfun x y t 0)) ((dt : ℂ) * (ζ * (ny' t : ℂ)))
              linarith
        _ = |dt| * ‖Wtfun x y t s - Wtfun x y t 0‖ + |dt| * (‖ζ‖ * |ny' t|) +
              |ds| * ‖Wtfun x y t s - Wtfun x y t 0‖ := by
              simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        _ ≤ ‖(dt, ds, dζ)‖ * (C_Z * |s|) + ‖(dt, ds, dζ)‖ * (‖ζ‖ * Bn') +
              ‖(dt, ds, dζ)‖ * (C_Z * |s|) := by
              gcongr
              · exact hlip.2.2.2.1
              · exact hlip.2.2.2.1
        _ ≤ C_L * (|s| + ‖ζ‖) * ‖(dt, ds, dζ)‖ := by
              have hfac : ‖(dt, ds, dζ)‖ * (C_Z * |s|) + ‖(dt, ds, dζ)‖ * (‖ζ‖ * Bn') + ‖(dt, ds, dζ)‖ * (C_Z * |s|) =
                  (2 * C_Z * |s| + Bn' * ‖ζ‖) * ‖(dt, ds, dζ)‖ := by ring
              rw [hfac]
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              simp only [C_L]
              nlinarith [hCZ_pos, hBn'_pos', abs_nonneg s, norm_nonneg ζ]
  -- Lower bound `‖L q v‖ ≥ (1 / (2 * B_E)) * ‖v‖` when `|s| + ‖ζ‖ ≤ δ_inv`
  set δ_inv := min (s₀ / 2) (1 / (2 * B_E * C_L))
  have hδinv_pos : 0 < δ_inv := lt_min (half_pos hs₀_pos) (by positivity)
  have hL_lower : ∀ q : ℝ × ℝ × ℂ, |q.2.1| + ‖q.2.2‖ ≤ δ_inv → ∀ v,
      ‖v‖ ≤ 2 * B_E * ‖L q v‖ := by
    intro q hq v
    have hqs : |q.2.1| < s₀ := by linarith [norm_nonneg q.2.2, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
    have h1 : ‖v‖ ≤ B_E * ‖L (q.1, 0, 0) v‖ := by
      calc ‖v‖ = ‖E_inv q.1 (L (q.1, 0, 0) v)‖ := by rw [hE_left q.1 v]
        _ ≤ B_E * ‖L (q.1, 0, 0) v‖ := hE_norm q.1 (L (q.1, 0, 0) v)
    have h2 : ‖L (q.1, 0, 0) v‖ ≤ ‖L q v‖ + ‖(L q - L (q.1, 0, 0)) v‖ := by
      have : L (q.1, 0, 0) v = L q v - (L q - L (q.1, 0, 0)) v := by simp
      rw [this]; exact norm_sub_le _ _
    have h3 : ‖(L q - L (q.1, 0, 0)) v‖ ≤ (1 / (2 * B_E)) * ‖v‖ := by
      calc ‖(L q - L (q.1, 0, 0)) v‖
          ≤ C_L * (|q.2.1| + ‖q.2.2‖) * ‖v‖ := hL_diff q hqs v
        _ ≤ C_L * (1 / (2 * B_E * C_L)) * ‖v‖ := by
            gcongr; exact hq.trans (min_le_right _ _)
        _ = (1 / (2 * B_E)) * ‖v‖ := by field_simp [hCL_pos.ne', hBE_pos.ne']
    have h4 : B_E * ((1 / (2 * B_E)) * ‖v‖) = (1 / 2) * ‖v‖ := by field_simp [hBE_pos.ne']
    nlinarith
  -- Construct `ContinuousLinearEquiv` for `L q` whenever `|q.2.1| + ‖q.2.2‖ ≤ δ_inv`
  have hL_equiv : ∀ q : ℝ × ℝ × ℂ, |q.2.1| + ‖q.2.2‖ ≤ δ_inv →
      ∃ e : (ℝ × ℝ × ℂ) ≃L[ℝ] (ℂ × ℂ), (e : (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) = L q := by
    intro q hq
    let E0 : (ℝ × ℝ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
      ContinuousLinearEquiv.equivOfInverse (L (q.1, 0, 0)) (E_inv q.1) (hE_left q.1) (hE_right q.1)
    let T : (ℝ × ℝ × ℂ) →L[ℝ] (ℝ × ℝ × ℂ) := E0.symm.toContinuousLinearMap.comp (L q)
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hLq0 : L q v = 0 := by
        have := congrArg E0 hv
        simpa [T] using this
      have := hL_lower q hq v
      rw [hLq0, norm_zero, mul_zero] at this
      exact norm_le_zero_iff.mp this
    have hT_surj : Function.Surjective T :=
      LinearMap.injective_iff_surjective.mp hT_inj
    let T_lin : (ℝ × ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℝ × ℂ) :=
      LinearEquiv.ofBijective T.toLinearMap ⟨hT_inj, hT_surj⟩
    let Te : (ℝ × ℝ × ℂ) ≃L[ℝ] (ℝ × ℝ × ℂ) :=
      ContinuousLinearEquiv.equivOfInverse T T_lin.symm.toLinearMap.toContinuousLinearMap
        (fun v => T_lin.symm_apply_apply v) (fun v => T_lin.apply_symm_apply v)
    refine ⟨Te.trans E0, ?_⟩
    apply ContinuousLinearMap.ext; intro v
    simp [Te, T, E0]
    exact hE_right q.1 _
  -- 5. ODE error bound in coordinates `(t, s, ζ)`
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (p.2 - (p.1 ^ 3 - p.1), -p.1)
  set C_err := C_L * B_a + 3 * (C_Z + M) * C_Z * Bn + 3 * C_Z * Bn ^ 2 + Bn ^ 3 * (δ_inv + 1)
  have hCerr_pos : 0 < C_err := by positivity
  have hF_approx : ∀ q : ℝ × ℝ × ℂ, |q.2.1| + ‖q.2.2‖ ≤ δ_inv →
      ‖F (Φ q) - L q (1 + (q.2.2 * (atilde q.1 : ℂ)).re, (q.2.2 * (atilde q.1 : ℂ)).im, -(α : ℂ) * q.2.2)‖ ≤
      C_err * (|q.2.1| + ‖q.2.2‖) * ‖q.2.2‖ := by
    intro ⟨t, s, ζ⟩ hq
    have hs : |s| < s₀ := by linarith [norm_nonneg ζ, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
    have hlip := hZW_lip t s hs
    have hZt_ode := (hZW_deriv t s hs).2.2.1
    have hWt_ode := (hZW_deriv t s hs).2.2.2
    have hreim : ((ζ * (atilde t : ℂ)).re : ℂ) + ((ζ * (atilde t : ℂ)).im : ℂ) * Complex.I =
        ζ * (atilde t : ℂ) := Complex.re_add_im _
    -- Split `L q v_lin = L q (1, 0, -α ζ) + L (t, 0, 0) (Re, Im, 0) + (L q - L (t, 0, 0)) (Re, Im, 0)`
    set v_shift : ℝ × ℝ × ℂ := ((ζ * (atilde t : ℂ)).re, (ζ * (atilde t : ℂ)).im, 0)
    set v_base : ℝ × ℝ × ℂ := (1, 0, -(α : ℂ) * ζ)
    have hv_eq : (1 + (ζ * (atilde t : ℂ)).re, (ζ * (atilde t : ℂ)).im, -(α : ℂ) * ζ) = v_base + v_shift := by
      ext <;> simp [v_base, v_shift]
    rw [hv_eq, map_add]
    have hsplit : F (Φ (t, s, ζ)) - (L (t, s, ζ) v_base + L (t, s, ζ) v_shift) =
        (F (Φ (t, s, ζ)) - L (t, s, ζ) v_base - L (t, 0, 0) v_shift) -
        (L (t, s, ζ) - L (t, 0, 0)) v_shift := by simp; abel
    rw [hsplit]
    have hpart2 : ‖(L (t, s, ζ) - L (t, 0, 0)) v_shift‖ ≤ C_L * B_a * (|s| + ‖ζ‖) * ‖ζ‖ := by
      have hv_norm : ‖v_shift‖ ≤ B_a * ‖ζ‖ := by
        have h1 : ‖ζ * (atilde t : ℂ)‖ ≤ B_a * ‖ζ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hBa t) (norm_nonneg ζ)
        change max ‖(ζ * (atilde t : ℂ)).re‖ (max ‖(ζ * (atilde t : ℂ)).im‖ ‖(0 : ℂ)‖) ≤ B_a * ‖ζ‖
        exact max_le ((Complex.abs_re_le_norm _).trans h1)
          (max_le ((Complex.abs_im_le_norm _).trans h1) (by simp; positivity))
      calc ‖(L (t, s, ζ) - L (t, 0, 0)) v_shift‖
          ≤ C_L * (|s| + ‖ζ‖) * ‖v_shift‖ := hL_diff (t, s, ζ) hs v_shift
        _ ≤ C_L * (|s| + ‖ζ‖) * (B_a * ‖ζ‖) := mul_le_mul_of_nonneg_left hv_norm (by positivity)
        _ = C_L * B_a * (|s| + ‖ζ‖) * ‖ζ‖ := by ring
    have hpart1 : ‖F (Φ (t, s, ζ)) - L (t, s, ζ) v_base - L (t, 0, 0) v_shift‖ ≤
        (3 * (C_Z + M) * C_Z * Bn + 3 * C_Z * Bn ^ 2 + Bn ^ 3 * (δ_inv + 1)) * (|s| + ‖ζ‖) * ‖ζ‖ := by
      have hL_shift : L (t, 0, 0) v_shift = (ζ * (atilde t : ℂ) * (vx t : ℂ), ζ * (atilde t : ℂ) * (vy t : ℂ)) := by
        rw [hL_apply, hZt0_eq, hWt0_eq]
        ext
        · simp only [v_shift, zero_mul, add_zero]
          calc ((ζ * (atilde t : ℂ)).re : ℂ) * (vx t : ℂ) + ((ζ * (atilde t : ℂ)).im : ℂ) * (Complex.I * (vx t : ℂ))
              = (((ζ * (atilde t : ℂ)).re : ℂ) + ((ζ * (atilde t : ℂ)).im : ℂ) * Complex.I) * (vx t : ℂ) := by ring
            _ = _ := by rw [hreim]
        · simp only [v_shift, zero_mul, add_zero]
          calc ((ζ * (atilde t : ℂ)).re : ℂ) * (vy t : ℂ) + ((ζ * (atilde t : ℂ)).im : ℂ) * (Complex.I * (vy t : ℂ))
              = (((ζ * (atilde t : ℂ)).re : ℂ) + ((ζ * (atilde t : ℂ)).im : ℂ) * Complex.I) * (vy t : ℂ) := by ring
            _ = _ := by rw [hreim]
      have hL_base : L (t, s, ζ) v_base =
          (Ztfun x y t s + ζ * (nx' t : ℂ) - (α : ℂ) * ζ * (nx t : ℂ),
           Wtfun x y t s + ζ * (ny' t : ℂ) - (α : ℂ) * ζ * (ny t : ℂ)) := by
        rw [hL_apply]; ext <;> simp [v_base] <;> ring
      rw [hL_base, hL_shift]
      have hfx : ((1 - 3 * x t ^ 2 : ℝ) : ℂ) * (nx t : ℂ) + (ny t : ℂ) - (nx' t : ℂ) + (α : ℂ) * (nx t : ℂ) =
          (atilde t : ℂ) * (vx t : ℂ) := by exact_mod_cast hfloq_x t
      have hfy : -(nx t : ℂ) - (ny' t : ℂ) + (α : ℂ) * (ny t : ℂ) =
          (atilde t : ℂ) * (vy t : ℂ) := by exact_mod_cast hfloq_y t
      have hcomp2 : (F (Φ (t, s, ζ))).2 - (Wtfun x y t s + ζ * (ny' t : ℂ) - (α : ℂ) * ζ * (ny t : ℂ)) -
          ζ * (atilde t : ℂ) * (vy t : ℂ) = 0 := by
        simp only [F, Φ, hWt_ode]
        linear_combination ζ * hfy
      have hcomp1 : (F (Φ (t, s, ζ))).1 - (Ztfun x y t s + ζ * (nx' t : ℂ) - (α : ℂ) * ζ * (nx t : ℂ)) -
          ζ * (atilde t : ℂ) * (vx t : ℂ) =
          -3 * (Zfun x y t s - (x t : ℂ)) * (Zfun x y t s + (x t : ℂ)) * (nx t : ℂ) * ζ -
          3 * Zfun x y t s * (nx t : ℂ) ^ 2 * ζ ^ 2 - (nx t : ℂ) ^ 3 * ζ ^ 3 := by
        simp only [F, Φ, hZt_ode]
        push_cast at hfx
        linear_combination ζ * hfx
      change max _ _ ≤ _
      apply max_le
      · simp only [Prod.fst_sub]
        rw [hcomp1]
        have hnx_bd : |nx t| ≤ Bn := (hBn_x t).trans (le_max_left _ _)
        have hx_bd : ‖(x t : ℂ)‖ ≤ M := by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hxy_bd t).1
        have hZ_bd : ‖Zfun x y t s‖ ≤ C_Z := hlip.2.2.2.2
        have hζ_le : ‖ζ‖ ≤ δ_inv := by linarith [abs_nonneg s]
        calc ‖-3 * (Zfun x y t s - (x t : ℂ)) * (Zfun x y t s + (x t : ℂ)) * (nx t : ℂ) * ζ -
              3 * Zfun x y t s * (nx t : ℂ) ^ 2 * ζ ^ 2 - (nx t : ℂ) ^ 3 * ζ ^ 3‖
            ≤ ‖-3 * (Zfun x y t s - (x t : ℂ)) * (Zfun x y t s + (x t : ℂ)) * (nx t : ℂ) * ζ -
                3 * Zfun x y t s * (nx t : ℂ) ^ 2 * ζ ^ 2‖ + ‖(nx t : ℂ) ^ 3 * ζ ^ 3‖ := norm_sub_le _ _
          _ ≤ ‖-3 * (Zfun x y t s - (x t : ℂ)) * (Zfun x y t s + (x t : ℂ)) * (nx t : ℂ) * ζ‖ +
              ‖3 * Zfun x y t s * (nx t : ℂ) ^ 2 * ζ ^ 2‖ + ‖(nx t : ℂ) ^ 3 * ζ ^ 3‖ := by
              linarith [norm_sub_le (-3 * (Zfun x y t s - (x t : ℂ)) * (Zfun x y t s + (x t : ℂ)) * (nx t : ℂ) * ζ)
                (3 * Zfun x y t s * (nx t : ℂ) ^ 2 * ζ ^ 2)]
          _ = 3 * ‖Zfun x y t s - (x t : ℂ)‖ * ‖Zfun x y t s + (x t : ℂ)‖ * |nx t| * ‖ζ‖ +
              3 * ‖Zfun x y t s‖ * |nx t| ^ 2 * ‖ζ‖ ^ 2 + |nx t| ^ 3 * ‖ζ‖ ^ 3 := by
              simp [norm_mul, norm_pow, Complex.norm_real]
          _ ≤ 3 * (C_Z * |s|) * (C_Z + M) * Bn * ‖ζ‖ +
              3 * C_Z * Bn ^ 2 * ‖ζ‖ ^ 2 + Bn ^ 3 * (δ_inv + 1) * ‖ζ‖ ^ 2 := by
              have hadd : ‖Zfun x y t s + (x t : ℂ)‖ ≤ C_Z + M := (norm_add_le _ _).trans (add_le_add hZ_bd hx_bd)
              have hcub : |nx t| ^ 3 * ‖ζ‖ ^ 3 ≤ Bn ^ 3 * (δ_inv + 1) * ‖ζ‖ ^ 2 := by
                have h1 : |nx t| ^ 3 ≤ Bn ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hnx_bd 3
                have h2 : ‖ζ‖ ^ 3 = ‖ζ‖ * ‖ζ‖ ^ 2 := by ring
                rw [h2]
                have h3 : ‖ζ‖ ≤ δ_inv + 1 := by linarith
                calc |nx t| ^ 3 * (‖ζ‖ * ‖ζ‖ ^ 2) ≤ Bn ^ 3 * ((δ_inv + 1) * ‖ζ‖ ^ 2) :=
                      mul_le_mul h1 (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
                        (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (pow_nonneg hBn_pos'.le 3)
                  _ = Bn ^ 3 * (δ_inv + 1) * ‖ζ‖ ^ 2 := by ring
              have hCs : 0 ≤ C_Z * |s| := mul_nonneg hCZ_pos.le (abs_nonneg s)
              have hCM : 0 ≤ C_Z + M := by linarith [hCZ_pos, hM1]
              have hA : ‖Zfun x y t s - (x t : ℂ)‖ * ‖Zfun x y t s + (x t : ℂ)‖ ≤ (C_Z * |s|) * (C_Z + M) :=
                mul_le_mul hlip.1 hadd (norm_nonneg _) hCs
              have hB : ‖Zfun x y t s - (x t : ℂ)‖ * ‖Zfun x y t s + (x t : ℂ)‖ * |nx t| ≤
                  (C_Z * |s|) * (C_Z + M) * Bn :=
                mul_le_mul hA hnx_bd (abs_nonneg _) (mul_nonneg hCs hCM)
              have hC := mul_le_mul_of_nonneg_right hB (norm_nonneg ζ)
              have hD : ‖Zfun x y t s‖ * |nx t| ^ 2 ≤ C_Z * Bn ^ 2 :=
                mul_le_mul hZ_bd (pow_le_pow_left₀ (abs_nonneg _) hnx_bd 2) (pow_nonneg (abs_nonneg _) 2)
                  hCZ_pos.le
              have hE := mul_le_mul_of_nonneg_right hD (sq_nonneg ‖ζ‖)
              linarith [hC, hE, hcub]
          _ ≤ (3 * (C_Z + M) * C_Z * Bn + 3 * C_Z * Bn ^ 2 + Bn ^ 3 * (δ_inv + 1)) * (|s| + ‖ζ‖) * ‖ζ‖ := by
              have hfac : 3 * (C_Z * |s|) * (C_Z + M) * Bn * ‖ζ‖ +
                  3 * C_Z * Bn ^ 2 * ‖ζ‖ ^ 2 + Bn ^ 3 * (δ_inv + 1) * ‖ζ‖ ^ 2 =
                  (3 * (C_Z + M) * C_Z * Bn * |s| + (3 * C_Z * Bn ^ 2 + Bn ^ 3 * (δ_inv + 1)) * ‖ζ‖) * ‖ζ‖ := by ring
              rw [hfac]
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg ζ)
              have hA : 0 ≤ 3 * (C_Z + M) * C_Z * Bn := by positivity
              have hB : 0 ≤ 3 * C_Z * Bn ^ 2 + Bn ^ 3 * (δ_inv + 1) := by positivity
              nlinarith [abs_nonneg s, norm_nonneg ζ]
      · simp only [Prod.snd_sub]
        rw [hcomp2, norm_zero]; positivity
    exact (norm_sub_le _ _).trans (by linarith)
  -- 6. Choose `δ` and `K` for the positively invariant region `R_set`
  set C₁ := B_a + 2 * B_E * C_err * δ_inv + 1
  have hC₁_pos : 0 < C₁ := by positivity
  set K := max 1 (4 * C₁ / α)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by positivity
  set δ := min δ_inv (α / (8 * B_E * C_err + 1))
  have hδ_pos : 0 < δ := lt_min hδinv_pos (by positivity)
  have hδ_le_inv : δ ≤ δ_inv := min_le_left _ _
  have hδ_small : 4 * B_E * C_err * δ ≤ α / 2 := by
    have h1 : δ ≤ α / (8 * B_E * C_err + 1) := min_le_right _ _
    have hpos : 0 < 8 * B_E * C_err + 1 := by positivity
    have h2 : δ * (8 * B_E * C_err + 1) ≤ α := (le_div_iff₀ hpos).mp h1
    nlinarith [hδ_pos]
  let R_set : Set (ℝ × ℝ × ℂ) := {q | |q.2.1| + K * ‖q.2.2‖ < δ}
  have hR_open : IsOpen R_set :=
    isOpen_lt ((continuous_abs.comp (continuous_fst.comp continuous_snd)).add
      (continuous_const.mul (continuous_norm.comp (continuous_snd.comp continuous_snd))))
      continuous_const
  have hR_sub_inv : ∀ q ∈ R_set, |q.2.1| + ‖q.2.2‖ ≤ δ_inv := fun q hq => by
    have h1 : ‖q.2.2‖ ≤ K * ‖q.2.2‖ := le_mul_of_one_le_left (norm_nonneg _) hK_ge1
    have hq' : |q.2.1| + K * ‖q.2.2‖ < δ := hq
    linarith [hq', hδ_le_inv]
  -- Define `U = Φ '' R_set`
  let U : Set (ℂ × ℂ) := Φ '' R_set
  -- Show `U` is open
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨q, hqR, rfl⟩
    obtain ⟨e, he⟩ := hL_equiv q (hR_sub_inv q hqR)
    have hqs : |q.2.1| < s₀ := by
      have := hR_sub_inv q hqR
      linarith [norm_nonneg q.2.2, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
    have hstrict : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) q := by
      rw [he]; exact hΦ_strict q hqs
    have hmap := hstrict.map_nhds_eq_of_equiv
    have hmem : R_set ∈ 𝓝 q := hR_open.mem_nhds hqR
    rw [← hmap]
    exact Filter.image_mem_map hmem
  -- Show `U` is bounded (by periodicity in `t`, `U = Φ '' (R_set ∩ {0 ≤ t ≤ p})`)
  have hΦ_per : ∀ t s ζ, Φ (t + p, s, ζ) = Φ (t, s, ζ) := fun t s ζ => by
    simp only [Φ, (hZW_per t s).1, (hZW_per t s).2.1, hnx_per t, hny_per t]
  have hU_bdd : Bornology.IsBounded U := by
    let K_box : Set (ℝ × ℝ × ℂ) := Icc 0 p ×ˢ (Icc (-δ) δ ×ˢ Metric.closedBall 0 δ)
    have hK_cpt : IsCompact K_box :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 δ))
    have hΦ_cont : ContinuousOn Φ K_box := by
      intro q hq
      have hqs : |q.2.1| < s₀ := by
        have h1 : |q.2.1| ≤ δ := abs_le.mpr hq.2.1
        linarith [hδ_le_inv, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
      exact (hΦ_fderiv q hqs).continuousAt.continuousWithinAt
    refine (hK_cpt.image_of_continuousOn hΦ_cont).isBounded.subset ?_
    rintro w ⟨⟨t, s, ζ⟩, hqR, rfl⟩
    set t' := t - ⌊t / p⌋ * p
    have ht'_mem : t' ∈ Icc 0 p := by
      have h1 : (⌊t / p⌋ : ℝ) ≤ t / p := Int.floor_le (t / p)
      have h2 : t / p < (⌊t / p⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / p)
      exact ⟨by have := (le_div_iff₀ hp).mp h1; linarith, by have := (div_lt_iff₀ hp).mp h2; linarith⟩
    have hΦ_eq : Φ (t', s, ζ) = Φ (t, s, ζ) := by
      have hper_t : Function.Periodic (fun r => Φ (r, s, ζ)) p := fun r => hΦ_per r s ζ
      have hsub : t' = t + (-⌊t / p⌋ : ℤ) • p := by simp [t', zsmul_eq_mul]; ring
      change (fun r => Φ (r, s, ζ)) t' = (fun r => Φ (r, s, ζ)) t
      rw [hsub, hper_t.zsmul]
    refine ⟨(t', s, ζ), ⟨ht'_mem, ?_, ?_⟩, hΦ_eq⟩
    · have hqR' : |s| + K * ‖ζ‖ < δ := hqR
      have hKζ := mul_nonneg hK_pos.le (norm_nonneg ζ)
      exact abs_le.mp (show |s| ≤ δ by linarith)
    · have hqR' : |s| + K * ‖ζ‖ < δ := hqR
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖ζ‖ ≤ K * ‖ζ‖ := le_mul_of_one_le_left (norm_nonneg _) hK_ge1
      show ‖ζ‖ ≤ δ
      linarith [abs_nonneg s]
  -- Show `γ ⊆ U`
  have hγ_sub : ∀ t : ℝ, ((x t : ℂ), (y t : ℂ)) ∈ U := fun t =>
    ⟨(t, 0, 0), by simp [R_set, hδ_pos], by simp [Φ, (hZW0 t).1, (hZW0 t).2]⟩
  -- 7. Positive invariance of `U` via coordinate lifting
  refine ⟨U, hU_open, hU_bdd, hγ_sub, ?_⟩
  intro z w T hsol h0_mem
  by_cases hT0 : T < 0
  · intro t ht; exfalso; linarith [ht.1, ht.2]
  push_neg at hT0
  obtain ⟨p₀, hp₀_R, hp₀_eq⟩ := h0_mem
  have hzw_cont : ContinuousOn (fun τ => (z τ, w τ)) (Icc 0 T) := fun τ hτ =>
    ((hsol τ hτ).1.continuousAt.prodMk (hsol τ hτ).2.continuousAt).continuousWithinAt
  -- Bound on the lift speed `M_γ`
  set M_γ := 1 + C₁ * δ + α * δ + 2 * B_E * C_err * δ ^ 2 + 1
  have hMγ_pos : 0 < M_γ := by positivity
  -- Define `Good u γ`
  let Good : ℝ → (ℝ → ℝ × ℝ × ℂ) → Prop := fun u γ =>
    γ 0 = p₀ ∧ ContinuousOn γ (Icc 0 u) ∧
    ∀ τ ∈ Icc 0 u, Φ (γ τ) = (z τ, w τ) ∧ γ τ ∈ R_set
  -- Helper: any `Good u γ` is differentiable within `Icc 0 u` and obeys the ODE estimates
  have hGood_deriv : ∀ {u} {γ}, 0 ≤ u → u ≤ T → Good u γ →
      ∀ τ ∈ Icc 0 u, ∃ v : ℝ × ℝ × ℂ, HasDerivWithinAt γ v (Icc 0 u) τ ∧ L (γ τ) v = F (Φ (γ τ)) := by
    intro u γ hu0 huT hG τ hτ
    have hτR : γ τ ∈ R_set := (hG.2.2 τ hτ).2
    obtain ⟨e, he⟩ := hL_equiv (γ τ) (hR_sub_inv (γ τ) hτR)
    have hqs : |(γ τ).2.1| < s₀ := by
      have := hR_sub_inv (γ τ) hτR
      linarith [norm_nonneg (γ τ).2.2, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
    have hstrict : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) (γ τ) := by
      rw [he]; exact hΦ_strict (γ τ) hqs
    let φ := hstrict.toOpenPartialHomeomorph Φ
    have hinv_fderiv : HasFDerivAt φ.symm (e.symm : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ × ℂ)) (Φ (γ τ)) :=
      hstrict.to_localInverse.hasFDerivAt
    have hzw_deriv : HasDerivAt (fun r => (z r, w r)) (F (z τ, w τ)) τ :=
      (hsol τ ⟨hτ.1, hτ.2.trans huT⟩).1.prodMk (hsol τ ⟨hτ.1, hτ.2.trans huT⟩).2
    have hcomp : HasDerivAt (fun r => φ.symm (z r, w r)) (e.symm (F (z τ, w τ))) τ := by
      have h1 := hinv_fderiv
      rw [(hG.2.2 τ hτ).1] at h1
      exact h1.comp_hasDerivAt τ hzw_deriv
    have hev : ∀ᶠ r in 𝓝[Icc 0 u] τ, γ r = φ.symm (z r, w r) := by
      have hsrc : φ.source ∈ 𝓝 (γ τ) := φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
      have hpre := (hG.2.1 τ hτ).eventually hsrc
      filter_upwards [hpre, self_mem_nhdsWithin] with r hr_src hr_icc
      rw [← (hG.2.2 r hr_icc).1]
      exact (φ.left_inv hr_src).symm
    refine ⟨e.symm (F (z τ, w τ)), hcomp.hasDerivWithinAt.congr_of_eventuallyEq hev (by
      rw [← (hG.2.2 τ hτ).1]; exact (φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source).symm), ?_⟩
    rw [← he, (hG.2.2 τ hτ).1]
    exact e.apply_symm_apply _
  -- Uniqueness of `Good u γ`
  have hGood_unique : ∀ {u} {γ₁ γ₂}, 0 ≤ u → u ≤ T → Good u γ₁ → Good u γ₂ →
      EqOn γ₁ γ₂ (Icc 0 u) := by
    intro u γ₁ γ₂ hu0 huT hG₁ hG₂
    have hγ₁_r : Continuous (fun τ : Icc 0 u => γ₁ τ.1) := continuousOn_iff_continuous_restrict.mp hG₁.2.1
    have hγ₂_r : Continuous (fun τ : Icc 0 u => γ₂ τ.1) := continuousOn_iff_continuous_restrict.mp hG₂.2.1
    have hA_closed : IsClosed {τ : Icc 0 u | γ₁ τ.1 = γ₂ τ.1} :=
      isClosed_eq hγ₁_r hγ₂_r
    have hA_open : IsOpen {τ : Icc 0 u | γ₁ τ.1 = γ₂ τ.1} := by
      rw [isOpen_iff_mem_nhds]
      intro ⟨τ, hτ⟩ heq
      change γ₁ τ = γ₂ τ at heq
      have hτR : γ₁ τ ∈ R_set := (hG₁.2.2 τ hτ).2
      obtain ⟨e, he⟩ := hL_equiv (γ₁ τ) (hR_sub_inv (γ₁ τ) hτR)
      have hqs : |(γ₁ τ).2.1| < s₀ := by
        have := hR_sub_inv (γ₁ τ) hτR
        linarith [norm_nonneg (γ₁ τ).2.2, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
      have hstrict : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) (γ₁ τ) := by
        rw [he]; exact hΦ_strict (γ₁ τ) hqs
      let φ := hstrict.toOpenPartialHomeomorph Φ
      have hsrc : φ.source ∈ 𝓝 (γ₁ τ) := φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
      have h1 : ∀ᶠ r : Icc 0 u in 𝓝 ⟨τ, hτ⟩, γ₁ r.1 ∈ φ.source :=
        (hγ₁_r.continuousAt).eventually hsrc
      have h2 : ∀ᶠ r : Icc 0 u in 𝓝 ⟨τ, hτ⟩, γ₂ r.1 ∈ φ.source := by
        have hsrc2 : φ.source ∈ 𝓝 (γ₂ τ) := heq ▸ hsrc
        exact (hγ₂_r.continuousAt).eventually hsrc2
      filter_upwards [h1, h2] with r hr1 hr2
      exact φ.injOn hr1 hr2 ((hG₁.2.2 r.1 r.2).1.trans (hG₂.2.2 r.1 r.2).1.symm)
    haveI : PreconnectedSpace (Icc 0 u) := Subtype.preconnectedSpace isPreconnected_Icc
    have hclopen : IsClopen {τ : Icc 0 u | γ₁ τ.1 = γ₂ τ.1} := ⟨hA_closed, hA_open⟩
    have hne : ({τ : Icc 0 u | γ₁ τ.1 = γ₂ τ.1}).Nonempty :=
      ⟨⟨0, le_rfl, hu0⟩, hG₁.1.trans hG₂.1.symm⟩
    have hall : {τ : Icc 0 u | γ₁ τ.1 = γ₂ τ.1} = univ :=
      hclopen.eq_univ hne
    intro τ hτ
    have : (⟨τ, hτ⟩ : Icc 0 u) ∈ ({r : Icc 0 u | γ₁ r.1 = γ₂ r.1}) := by rw [hall]; trivial
    exact this
  -- Lyapunov contraction + Lipschitz bound for any `Good u γ`
  have hGood_bounds : ∀ {u} {γ}, 0 ≤ u → u ≤ T → Good u γ →
      (∀ τ ∈ Icc 0 u, |(γ τ).2.1| + K * ‖(γ τ).2.2‖ ≤ |p₀.2.1| + K * ‖p₀.2.2‖) ∧
      (∀ τ₁ ∈ Icc 0 u, ∀ τ₂ ∈ Icc 0 u, dist (γ τ₁) (γ τ₂) ≤ M_γ * |τ₁ - τ₂|) := by
    intro u γ hu0 huT hG
    -- First, at every `τ ∈ Icc 0 u`, get the derivative `v` and its bounds
    have hv_bounds : ∀ τ ∈ Icc 0 u, ∃ v : ℝ × ℝ × ℂ,
        HasDerivWithinAt γ v (Icc 0 u) τ ∧
        ‖v.2.2 + (α : ℂ) * (γ τ).2.2‖ ≤ (α / 4) * ‖(γ τ).2.2‖ ∧
        |v.2.1| ≤ C₁ * ‖(γ τ).2.2‖ ∧
        ‖v‖ ≤ M_γ := by
      intro τ hτ
      obtain ⟨v, hv_d, hv_eq⟩ := hGood_deriv hu0 huT hG τ hτ
      have hτR : γ τ ∈ R_set := (hG.2.2 τ hτ).2
      have hτ_inv : |(γ τ).2.1| + ‖(γ τ).2.2‖ ≤ δ_inv := hR_sub_inv (γ τ) hτR
      have hτ_lt : |(γ τ).2.1| + ‖(γ τ).2.2‖ < δ := by
        have h1 : ‖(γ τ).2.2‖ ≤ K * ‖(γ τ).2.2‖ := le_mul_of_one_le_left (norm_nonneg _) hK_ge1
        have hτR' : |(γ τ).2.1| + K * ‖(γ τ).2.2‖ < δ := hτR
        linarith [hτR']
      set v_lin : ℝ × ℝ × ℂ :=
        (1 + ((γ τ).2.2 * (atilde (γ τ).1 : ℂ)).re, ((γ τ).2.2 * (atilde (γ τ).1 : ℂ)).im, -(α : ℂ) * (γ τ).2.2)
      have hdiff_norm : ‖v - v_lin‖ ≤ 2 * B_E * C_err * (|(γ τ).2.1| + ‖(γ τ).2.2‖) * ‖(γ τ).2.2‖ := by
        have hLsub : L (γ τ) (v - v_lin) = F (Φ (γ τ)) - L (γ τ) v_lin := by rw [map_sub, hv_eq]
        calc ‖v - v_lin‖ ≤ 2 * B_E * ‖L (γ τ) (v - v_lin)‖ := hL_lower (γ τ) hτ_inv (v - v_lin)
          _ = 2 * B_E * ‖F (Φ (γ τ)) - L (γ τ) v_lin‖ := by rw [hLsub]
          _ ≤ 2 * B_E * (C_err * (|(γ τ).2.1| + ‖(γ τ).2.2‖) * ‖(γ τ).2.2‖) :=
              mul_le_mul_of_nonneg_left (hF_approx (γ τ) hτ_inv) (by positivity)
          _ = _ := by ring
      have hζ_err : ‖v.2.2 + (α : ℂ) * (γ τ).2.2‖ ≤ (α / 4) * ‖(γ τ).2.2‖ := by
        have hcomp : ‖v.2.2 + (α : ℂ) * (γ τ).2.2‖ ≤ ‖v - v_lin‖ := by
          have : v.2.2 + (α : ℂ) * (γ τ).2.2 = (v - v_lin).2.2 := by simp [v_lin]
          rw [this]; exact (le_max_right _ _).trans (le_max_right _ _)
        calc ‖v.2.2 + (α : ℂ) * (γ τ).2.2‖
            ≤ 2 * B_E * C_err * (|(γ τ).2.1| + ‖(γ τ).2.2‖) * ‖(γ τ).2.2‖ := hcomp.trans hdiff_norm
          _ ≤ 2 * B_E * C_err * δ * ‖(γ τ).2.2‖ := by gcongr
          _ ≤ (α / 4) * ‖(γ τ).2.2‖ := by nlinarith [hδ_small, norm_nonneg (γ τ).2.2]
      have hs_err : |v.2.1| ≤ C₁ * ‖(γ τ).2.2‖ := by
        have hcomp : |v.2.1 - v_lin.2.1| ≤ ‖v - v_lin‖ :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hvlin_s : |v_lin.2.1| ≤ B_a * ‖(γ τ).2.2‖ := by
          calc |v_lin.2.1| ≤ ‖(γ τ).2.2 * (atilde (γ τ).1 : ℂ)‖ := Complex.abs_im_le_norm _
            _ = ‖(γ τ).2.2‖ * |atilde (γ τ).1| := by simp [norm_mul, Complex.norm_real]
            _ ≤ B_a * ‖(γ τ).2.2‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBa _) (norm_nonneg _)
        calc |v.2.1| ≤ |v_lin.2.1| + |v.2.1 - v_lin.2.1| := by
              have h3 := abs_add_le (v_lin.2.1) (v.2.1 - v_lin.2.1)
              rwa [add_sub_cancel] at h3
          _ ≤ B_a * ‖(γ τ).2.2‖ + 2 * B_E * C_err * (|(γ τ).2.1| + ‖(γ τ).2.2‖) * ‖(γ τ).2.2‖ :=
              add_le_add hvlin_s (hcomp.trans hdiff_norm)
          _ ≤ B_a * ‖(γ τ).2.2‖ + 2 * B_E * C_err * δ_inv * ‖(γ τ).2.2‖ := by gcongr
          _ ≤ C₁ * ‖(γ τ).2.2‖ := by
              have hC₁ : C₁ = B_a + 2 * B_E * C_err * δ_inv + 1 := rfl
              rw [hC₁]; nlinarith [norm_nonneg (γ τ).2.2]
      have hv_norm : ‖v‖ ≤ M_γ := by
        have hζ_le : ‖(γ τ).2.2‖ ≤ δ := by linarith [abs_nonneg (γ τ).2.1]
        have hvlin_norm : ‖v_lin‖ ≤ 1 + C₁ * δ + α * δ := by
          have ha_bd : ‖(γ τ).2.2 * (atilde (γ τ).1 : ℂ)‖ ≤ B_a * δ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul (hBa _) hζ_le (norm_nonneg _) hBa_pos.le
          have h1 : |v_lin.1| ≤ 1 + B_a * δ := by
            calc |1 + ((γ τ).2.2 * (atilde (γ τ).1 : ℂ)).re|
                ≤ 1 + |((γ τ).2.2 * (atilde (γ τ).1 : ℂ)).re| := by
                  have h3 := abs_add_le (1 : ℝ) (((γ τ).2.2 * (atilde (γ τ).1 : ℂ)).re)
                  rwa [abs_one] at h3
              _ ≤ 1 + B_a * δ := by
                  linarith [(Complex.abs_re_le_norm ((γ τ).2.2 * (atilde (γ τ).1 : ℂ))).trans ha_bd]
          have h2 : |v_lin.2.1| ≤ B_a * δ := (Complex.abs_im_le_norm _).trans ha_bd
          have h3 : ‖v_lin.2.2‖ ≤ α * δ := by
            simp only [v_lin, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
            exact mul_le_mul_of_nonneg_left hζ_le hα_pos.le
          have hBa_le_C1 : B_a ≤ C₁ := by
            have : 0 ≤ 2 * B_E * C_err * δ_inv := by positivity
            simp only [C₁]; linarith
          change max ‖v_lin.1‖ (max ‖v_lin.2.1‖ ‖v_lin.2.2‖) ≤ 1 + C₁ * δ + α * δ
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
        calc ‖v‖ ≤ ‖v_lin‖ + ‖v - v_lin‖ := by linarith [norm_sub_norm_le v v_lin]
          _ ≤ (1 + C₁ * δ + α * δ) + 2 * B_E * C_err * δ * δ := by
              gcongr
              exact hdiff_norm.trans (by gcongr)
          _ ≤ M_γ := by
              have : 2 * B_E * C_err * δ * δ = 2 * B_E * C_err * δ ^ 2 := by ring
              simp only [M_γ]; linarith
      exact ⟨v, hv_d, hζ_err, hs_err, hv_norm⟩
    -- Exponential decay of `‖(γ τ).2.2‖`
    have hζ_decay : ∀ τ ∈ Icc 0 u, ‖(γ τ).2.2‖ ≤ Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖ := by
      let E_ζ : ℝ → ℝ := fun τ => Real.exp (α * τ) * (((γ τ).2.2).re ^ 2 + ((γ τ).2.2).im ^ 2)
      have hE_anti : AntitoneOn E_ζ (Icc 0 u) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (((Complex.continuous_re.comp_continuousOn ((continuous_snd.comp continuous_snd).comp_continuousOn hG.2.1)).pow 2).add
             ((Complex.continuous_im.comp_continuousOn ((continuous_snd.comp continuous_snd).comp_continuousOn hG.2.1)).pow 2))
        · intro τ hτ
          rw [interior_Icc] at hτ
          obtain ⟨v, hv_d, _, _, _⟩ := hv_bounds τ (Ioo_subset_Icc_self hτ)
          have hv_at : HasDerivAt γ v τ := hv_d.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
          have hζ_at : HasDerivAt (fun r => (γ r).2.2) v.2.2 τ :=
            hasDerivAt_clm_comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hv_at
          have hre_at : HasDerivAt (fun r => ((γ r).2.2).re) v.2.2.re τ :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hζ_at
          have him_at : HasDerivAt (fun r => ((γ r).2.2).im) v.2.2.im τ :=
            Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hζ_at
          have hexp_at : HasDerivAt (fun r => Real.exp (α * r)) (α * Real.exp (α * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id τ).const_mul α).exp
          exact (hexp_at.mul ((hre_at.pow 2).add (him_at.pow 2))).differentiableAt.differentiableWithinAt
        · intro τ hτ
          rw [interior_Icc] at hτ
          obtain ⟨v, hv_d, hζ_err, _, _⟩ := hv_bounds τ (Ioo_subset_Icc_self hτ)
          have hv_at : HasDerivAt γ v τ := hv_d.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
          have hζ_at : HasDerivAt (fun r => (γ r).2.2) v.2.2 τ :=
            hasDerivAt_clm_comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hv_at
          have hre_at : HasDerivAt (fun r => ((γ r).2.2).re) v.2.2.re τ :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hζ_at
          have him_at : HasDerivAt (fun r => ((γ r).2.2).im) v.2.2.im τ :=
            Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hζ_at
          have hexp_at : HasDerivAt (fun r => Real.exp (α * r)) (α * Real.exp (α * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id τ).const_mul α).exp
          have hE_at : HasDerivAt E_ζ (α * Real.exp (α * τ) * (((γ τ).2.2).re ^ 2 + ((γ τ).2.2).im ^ 2) +
              Real.exp (α * τ) * (2 * ((γ τ).2.2).re * v.2.2.re + 2 * ((γ τ).2.2).im * v.2.2.im)) τ := by
            have h2 := hexp_at.mul ((hre_at.pow 2).add (him_at.pow 2))
            refine h2.congr_deriv ?_
            simp only [Pi.add_apply, Pi.pow_apply]
            ring
          rw [hE_at.deriv]
          set ζ := (γ τ).2.2
          set r := v.2.2 + (α : ℂ) * ζ
          have hsq_eq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hdot : 2 * ζ.re * v.2.2.re + 2 * ζ.im * v.2.2.im =
              -2 * α * ‖ζ‖ ^ 2 + 2 * (ζ.re * r.re + ζ.im * r.im) := by
            have hr1 : r.re = v.2.2.re + α * ζ.re := by simp [r]
            have hr2 : r.im = v.2.2.im + α * ζ.im := by simp [r]
            rw [hr1, hr2, ← hsq_eq]; ring
          have hcs : ζ.re * r.re + ζ.im * r.im ≤ ‖ζ‖ * ‖r‖ := by
            have h1 : (ζ.re * r.re + ζ.im * r.im) ^ 2 ≤ (ζ.re ^ 2 + ζ.im ^ 2) * (r.re ^ 2 + r.im ^ 2) := by
              nlinarith [sq_nonneg (ζ.re * r.im - ζ.im * r.re)]
            have h2 : (ζ.re ^ 2 + ζ.im ^ 2) * (r.re ^ 2 + r.im ^ 2) = (‖ζ‖ * ‖r‖) ^ 2 := by
              rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply]; ring
            rw [h2] at h1
            exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
          have hinner : α * (ζ.re ^ 2 + ζ.im ^ 2) + (2 * ζ.re * v.2.2.re + 2 * ζ.im * v.2.2.im) ≤ 0 := by
            rw [hdot, hsq_eq]
            nlinarith [hcs, mul_le_mul_of_nonneg_left hζ_err (norm_nonneg ζ), norm_nonneg ζ, hα_pos,
              sq_nonneg ‖ζ‖]
          have hcalc : α * Real.exp (α * τ) * (ζ.re ^ 2 + ζ.im ^ 2) +
              Real.exp (α * τ) * (2 * ζ.re * v.2.2.re + 2 * ζ.im * v.2.2.im) =
              Real.exp (α * τ) * (α * (ζ.re ^ 2 + ζ.im ^ 2) + (2 * ζ.re * v.2.2.re + 2 * ζ.im * v.2.2.im)) := by
            ring
          rw [hcalc]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
      intro τ hτ
      have hle := hE_anti ⟨le_rfl, hu0⟩ hτ hτ.1
      simp only [E_ζ, mul_zero, Real.exp_zero, one_mul, hG.1] at hle
      have hsq1 : ((γ τ).2.2).re ^ 2 + ((γ τ).2.2).im ^ 2 = ‖(γ τ).2.2‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsq0 : p₀.2.2.re ^ 2 + p₀.2.2.im ^ 2 = ‖p₀.2.2‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq1, hsq0] at hle
      have hsq_le : ‖(γ τ).2.2‖ ^ 2 ≤ (Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp_eq : (2 : ℕ) * (-(α / 2) * τ) = -(α * τ) := by push_cast; ring
        rw [hexp_eq, Real.exp_neg]
        have hpos := Real.exp_pos (α * τ)
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_le
    -- Drift bound on `|(γ τ).2.1 - p₀.2.1|` using barrier function `g`
    have hs_drift : ∀ τ ∈ Icc 0 u,
        |(γ τ).2.1 - p₀.2.1| ≤ (2 * C₁ / α) * (1 - Real.exp (-(α / 2) * τ)) * ‖p₀.2.2‖ := by
      let g : ℝ → ℝ := fun τ => (2 * C₁ / α) * (1 - Real.exp (-(α / 2) * τ)) * ‖p₀.2.2‖
      have hg_deriv : ∀ τ, HasDerivAt g (C₁ * Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖) τ := fun τ => by
        have h1 : HasDerivAt (fun r => Real.exp (-(α / 2) * r)) (-(α / 2) * Real.exp (-(α / 2) * τ)) τ := by
          simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-(α / 2))).exp
        have h2 := ((hasDerivAt_const τ (1 : ℝ)).sub h1).const_mul (2 * C₁ / α) |>.mul_const ‖p₀.2.2‖
        exact h2.congr_deriv (by field_simp [hα_pos.ne']; ring)
      have h1_anti : AntitoneOn (fun τ => (γ τ).2.1 - g τ) (Icc 0 u) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact ((continuous_fst.comp continuous_snd).comp_continuousOn hG.2.1).sub
            (fun τ _ => (hg_deriv τ).continuousAt.continuousWithinAt)
        · intro τ hτ
          rw [interior_Icc] at hτ
          obtain ⟨v, hv_d, _, _, _⟩ := hv_bounds τ (Ioo_subset_Icc_self hτ)
          have hv_at := hv_d.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
          have hs_at : HasDerivAt (fun r => (γ r).2.1) v.2.1 τ :=
            hasDerivAt_clm_comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hv_at
          exact (hs_at.sub (hg_deriv τ)).differentiableAt.differentiableWithinAt
        · intro τ hτ
          rw [interior_Icc] at hτ
          obtain ⟨v, hv_d, _, hs_err, _⟩ := hv_bounds τ (Ioo_subset_Icc_self hτ)
          have hv_at := hv_d.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
          have hs_at : HasDerivAt (fun r => (γ r).2.1) v.2.1 τ :=
            hasDerivAt_clm_comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hv_at
          have hd : deriv (fun τ => (γ τ).2.1 - g τ) τ =
              v.2.1 - C₁ * Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖ := (hs_at.sub (hg_deriv τ)).deriv
          rw [hd]
          have hdec := hζ_decay τ (Ioo_subset_Icc_self hτ)
          have : v.2.1 ≤ |v.2.1| := le_abs_self _
          nlinarith [mul_le_mul_of_nonneg_left hdec hC₁_pos.le]
      have h2_anti : AntitoneOn (fun τ => -(γ τ).2.1 - g τ) (Icc 0 u) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact (((continuous_fst.comp continuous_snd).comp_continuousOn hG.2.1).neg).sub
            (fun τ _ => (hg_deriv τ).continuousAt.continuousWithinAt)
        · intro τ hτ
          rw [interior_Icc] at hτ
          obtain ⟨v, hv_d, _, _, _⟩ := hv_bounds τ (Ioo_subset_Icc_self hτ)
          have hv_at := hv_d.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
          have hs_at : HasDerivAt (fun r => (γ r).2.1) v.2.1 τ :=
            hasDerivAt_clm_comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hv_at
          exact (hs_at.neg.sub (hg_deriv τ)).differentiableAt.differentiableWithinAt
        · intro τ hτ
          rw [interior_Icc] at hτ
          obtain ⟨v, hv_d, _, hs_err, _⟩ := hv_bounds τ (Ioo_subset_Icc_self hτ)
          have hv_at := hv_d.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
          have hs_at : HasDerivAt (fun r => (γ r).2.1) v.2.1 τ :=
            hasDerivAt_clm_comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hv_at
          have hd : deriv (fun τ => -(γ τ).2.1 - g τ) τ =
              -v.2.1 - C₁ * Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖ := (hs_at.neg.sub (hg_deriv τ)).deriv
          rw [hd]
          have hdec := hζ_decay τ (Ioo_subset_Icc_self hτ)
          have : -v.2.1 ≤ |v.2.1| := neg_le_abs _
          nlinarith [mul_le_mul_of_nonneg_left hdec hC₁_pos.le]
      intro τ hτ
      have ha := h1_anti ⟨le_rfl, hu0⟩ hτ hτ.1
      have hb := h2_anti ⟨le_rfl, hu0⟩ hτ hτ.1
      simp only [g, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_mul, sub_zero, hG.1] at ha hb
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · intro τ hτ
      have h1 := hs_drift τ hτ
      have h2 := hζ_decay τ hτ
      have hK_ge : 4 * C₁ / α ≤ K := le_max_right _ _
      have hexp_le1 : Real.exp (-(α / 2) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hα_pos, hτ.1])
      have hexp_pos : 0 < Real.exp (-(α / 2) * τ) := Real.exp_pos _
      calc |(γ τ).2.1| + K * ‖(γ τ).2.2‖
          ≤ |p₀.2.1| + |(γ τ).2.1 - p₀.2.1| + K * ‖(γ τ).2.2‖ := by
            linarith [abs_sub_abs_le_abs_sub (γ τ).2.1 p₀.2.1]
        _ ≤ |p₀.2.1| + (2 * C₁ / α) * (1 - Real.exp (-(α / 2) * τ)) * ‖p₀.2.2‖ +
            K * (Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖) := by
            gcongr
        _ ≤ |p₀.2.1| + (K / 2) * (1 - Real.exp (-(α / 2) * τ)) * ‖p₀.2.2‖ +
            K * (Real.exp (-(α / 2) * τ) * ‖p₀.2.2‖) := by
            have hhalf : 2 * C₁ / α ≤ K / 2 := by
              have e : 2 * C₁ / α = (4 * C₁ / α) / 2 := by ring
              rw [e]; linarith
            have : 0 ≤ (1 - Real.exp (-(α / 2) * τ)) * ‖p₀.2.2‖ :=
              mul_nonneg (by linarith) (norm_nonneg _)
            nlinarith
        _ = |p₀.2.1| + ((1 + Real.exp (-(α / 2) * τ)) / 2) * (K * ‖p₀.2.2‖) := by ring
        _ ≤ |p₀.2.1| + 1 * (K * ‖p₀.2.2‖) := by
            have h12 : (1 + Real.exp (-(α / 2) * τ)) / 2 ≤ 1 := by linarith
            gcongr
        _ = |p₀.2.1| + K * ‖p₀.2.2‖ := by ring
    · -- Lipschitz bound on `Icc 0 u` via `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`
      intro τ₁ hτ₁ τ₂ hτ₂
      rw [dist_eq_norm]
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (C := M_γ)
        (f' := fun τ => if hτ : τ ∈ Icc 0 u then Classical.choose (hv_bounds τ hτ) else 0)
        (s := Icc 0 u)
        (fun τ hτ => by
          simp only [hτ, ↓reduceDIte]
          exact (Classical.choose_spec (hv_bounds τ hτ)).1)
        (fun τ hτ => by
          simp only [hτ, ↓reduceDIte]
          exact (Classical.choose_spec (hv_bounds τ hτ)).2.2.2)
        (convex_Icc 0 u) hτ₂ hτ₁
      simpa [Real.norm_eq_abs] using hlip
  -- 8. Supremum argument to show `T ∈ S`
  let S : Set ℝ := {u ∈ Icc 0 T | ∃ γ, Good u γ}
  have h0_S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT0⟩, fun _ => p₀, rfl, continuousOn_const, fun τ hτ => ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    exact ⟨hp₀_eq, hp₀_R⟩
  have hS_bdd : BddAbove S := ⟨T, fun u hu => hu.1.2⟩
  set ustar := sSup S
  have hustar_mem : ustar ∈ Icc 0 T := ⟨le_csSup hS_bdd h0_S, csSup_le ⟨0, h0_S⟩ fun u hu => hu.1.2⟩
  -- Prove `ustar ∈ S`
  have hustar_S : ustar ∈ S := by
    by_cases hu0 : ustar = 0
    · rw [hu0]; exact h0_S
    have hustar_pos : 0 < ustar := lt_of_le_of_ne hustar_mem.1 (Ne.symm hu0)
    -- For each `τ ∈ Ico 0 ustar`, there is `u ∈ S` with `τ < u`
    have hex_u : ∀ τ ∈ Ico 0 ustar, ∃ u ∈ S, τ < u := fun τ hτ => by
      obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup ⟨0, h0_S⟩ hτ.2
      exact ⟨u, huS, htu⟩
    let γ_star : ℝ → ℝ × ℝ × ℂ := fun τ =>
      if hτ : τ ∈ Ico 0 ustar then
        Classical.choose (Classical.choose_spec (hex_u τ hτ)).1.2 τ
      else p₀
    -- `γ_star` agrees with any witness `γ` of `u ∈ S` on `Icc 0 u ∩ Ico 0 ustar`
    have hagree : ∀ {u} {γ}, u ∈ S → Good u γ → ∀ τ ∈ Icc 0 u, τ < ustar → γ_star τ = γ τ := by
      intro u γ huS hG τ hτ hτlt
      have hτ_ico : τ ∈ Ico 0 ustar := ⟨hτ.1, hτlt⟩
      simp only [γ_star, hτ_ico, ↓reduceDIte]
      set u' := Classical.choose (hex_u τ hτ_ico)
      have hu'_spec := Classical.choose_spec (hex_u τ hτ_ico)
      set γ' := Classical.choose hu'_spec.1.2
      have hG' : Good u' γ' := Classical.choose_spec hu'_spec.1.2
      set m := min u u'
      have hm0 : 0 ≤ m := le_min huS.1.1 hu'_spec.1.1.1
      have hmT : m ≤ T := (min_le_left _ _).trans huS.1.2
      have hGm1 : Good m γ' := ⟨hG'.1, hG'.2.1.mono (Icc_subset_Icc_right (min_le_right _ _)),
        fun r hr => hG'.2.2 r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩⟩
      have hGm2 : Good m γ := ⟨hG.1, hG.2.1.mono (Icc_subset_Icc_right (min_le_left _ _)),
        fun r hr => hG.2.2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩⟩
      exact hGood_unique hm0 hmT hGm1 hGm2 ⟨hτ.1, le_min hτ.2 hu'_spec.2.le⟩
    -- `γ_star` is `M_γ`-Lipschitz on `Ico 0 ustar`
    have hγstar_lip : ∀ τ₁ ∈ Ico 0 ustar, ∀ τ₂ ∈ Ico 0 ustar,
        dist (γ_star τ₁) (γ_star τ₂) ≤ M_γ * |τ₁ - τ₂| := by
      intro τ₁ hτ₁ τ₂ hτ₂
      set m := max τ₁ τ₂
      have hm_ico : m ∈ Ico 0 ustar := ⟨le_max_of_le_left hτ₁.1, max_lt hτ₁.2 hτ₂.2⟩
      obtain ⟨u, huS, hmu⟩ := hex_u m hm_ico
      obtain ⟨γ, hG⟩ := huS.2
      have h1 : τ₁ ∈ Icc 0 u := ⟨hτ₁.1, (le_max_left _ _).trans hmu.le⟩
      have h2 : τ₂ ∈ Icc 0 u := ⟨hτ₂.1, (le_max_right _ _).trans hmu.le⟩
      rw [hagree huS hG τ₁ h1 hτ₁.2, hagree huS hG τ₂ h2 hτ₂.2]
      exact (hGood_bounds huS.1.1 huS.1.2 hG).2 τ₁ h1 τ₂ h2
    -- Construct the limit `p_end` as `τ → ustar⁻` via a sequence `τ_n = ustar - ustar / (n + 2)`
    let seq : ℕ → ℝ := fun n => ustar - ustar / ((n : ℝ) + 2)
    have hseq_mem : ∀ n, seq n ∈ Ico 0 ustar := fun n => by
      simp only [seq, mem_Ico]
      have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ustar / ((n : ℝ) + 2) ≤ ustar / 2 := div_le_div_of_nonneg_left hustar_pos.le (by norm_num) h1
      have h3 : 0 < ustar / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hseq_tendsto : Tendsto seq atTop (𝓝 ustar) := by
      have hdiv : Tendsto (fun n : ℕ => ustar / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    have hcauchy : CauchySeq (fun n => γ_star (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hseq_c := hseq_tendsto.cauchySeq
      rw [Metric.cauchySeq_iff] at hseq_c
      obtain ⟨N, hN⟩ := hseq_c (ε / M_γ) (div_pos hε hMγ_pos)
      refine ⟨N, fun m hm n hn => ?_⟩
      calc dist (γ_star (seq m)) (γ_star (seq n))
          ≤ M_γ * |seq m - seq n| := hγstar_lip _ (hseq_mem m) _ (hseq_mem n)
        _ = M_γ * dist (seq m) (seq n) := by rw [Real.dist_eq]
        _ < M_γ * (ε / M_γ) := mul_lt_mul_of_pos_left (hN m hm n hn) hMγ_pos
        _ = ε := mul_div_cancel₀ ε hMγ_pos.ne'
    obtain ⟨p_end, hp_end⟩ := cauchySeq_tendsto_of_complete hcauchy
    let γ_full : ℝ → ℝ × ℝ × ℂ := fun τ => if τ < ustar then γ_star τ else p_end
    have hγfull_tendsto : Tendsto γ_star (𝓝[<] ustar) (𝓝 p_end) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      rw [Metric.tendsto_atTop] at hp_end hseq_tendsto
      obtain ⟨N₁, hN₁⟩ := hp_end (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hseq_tendsto (ε / (4 * M_γ)) (by positivity)
      set N := max N₁ N₂
      refine ⟨min ustar (ε / (4 * M_γ)), lt_min hustar_pos (by positivity), fun τ hτlt hdist => ?_⟩
      have hτ_ico : τ ∈ Ico 0 ustar := by
        rw [Real.dist_eq, abs_lt] at hdist
        exact ⟨by linarith [min_le_left ustar (ε / (4 * M_γ))], hτlt⟩
      have h1 : dist (γ_star (seq N)) p_end < ε / 2 := hN₁ N (le_max_left _ _)
      have h2 : dist (seq N) ustar < ε / (4 * M_γ) := hN₂ N (le_max_right _ _)
      have h3 : dist τ (seq N) < ε / (2 * M_γ) := by
        calc dist τ (seq N) ≤ dist τ ustar + dist ustar (seq N) := dist_triangle _ _ _
          _ = dist τ ustar + dist (seq N) ustar := by rw [dist_comm ustar]
          _ < ε / (4 * M_γ) + ε / (4 * M_γ) :=
              add_lt_add (lt_of_lt_of_le hdist (min_le_right _ _)) h2
          _ = ε / (2 * M_γ) := by ring
      calc dist (γ_star τ) p_end
          ≤ dist (γ_star τ) (γ_star (seq N)) + dist (γ_star (seq N)) p_end := dist_triangle _ _ _
        _ ≤ M_γ * |τ - seq N| + dist (γ_star (seq N)) p_end := by
            linarith [hγstar_lip τ hτ_ico (seq N) (hseq_mem N)]
        _ = M_γ * dist τ (seq N) + dist (γ_star (seq N)) p_end := by rw [Real.dist_eq]
        _ < M_γ * (ε / (2 * M_γ)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left h3 hMγ_pos) h1
        _ = ε := by field_simp [hMγ_pos.ne']; ring
    have hγfull_cont : ContinuousOn γ_full (Icc 0 ustar) := by
      intro τ hτ
      by_cases hlt : τ < ustar
      · obtain ⟨u, huS, htu⟩ := hex_u τ ⟨hτ.1, hlt⟩
        obtain ⟨γ, hG⟩ := huS.2
        have hcont_at : ContinuousWithinAt γ (Icc 0 ustar) τ := by
          have hsub : Icc 0 u ∈ 𝓝[Icc 0 ustar] τ := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Iio u, Iio_mem_nhds htu, fun r ⟨hr1, hr2⟩ => ⟨hr2.1, hr1.le⟩⟩
          exact (hG.2.1 τ ⟨hτ.1, htu.le⟩).mono_of_mem_nhdsWithin hsub
        refine hcont_at.congr_of_eventuallyEq ?_ (by
          simp only [γ_full, hlt, ↓reduceIte]; exact hagree huS hG τ ⟨hτ.1, htu.le⟩ hlt)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min htu hlt)), self_mem_nhdsWithin] with r hr1 hr2
        have hr_lt : r < ustar := lt_of_lt_of_le hr1 (min_le_right _ _)
        have hr_u : r ≤ u := (lt_of_lt_of_le hr1 (min_le_left _ _)).le
        simp only [γ_full, hr_lt, ↓reduceIte]
        exact hagree huS hG r ⟨hr2.1, hr_u⟩ hr_lt
      · have heq : τ = ustar := le_antisymm hτ.2 (not_lt.mp hlt)
        subst heq
        rw [ContinuousWithinAt]
        simp only [γ_full, lt_irrefl, ↓reduceIte]
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        rw [Metric.tendsto_nhdsWithin_nhds] at hγfull_tendsto
        obtain ⟨η, hη, hball⟩ := hγfull_tendsto ε hε
        refine ⟨η, hη, fun r hr hdist => ?_⟩
        by_cases hrlt : r < ustar
        · simp only [hrlt, ↓reduceIte]; exact hball hrlt hdist
        · simp only [hrlt, ↓reduceIte, dist_self]; exact hε
    have hp_end_R : p_end ∈ R_set := by
      have hbound_seq : ∀ n, |(γ_star (seq n)).2.1| + K * ‖(γ_star (seq n)).2.2‖ ≤ |p₀.2.1| + K * ‖p₀.2.2‖ := by
        intro n
        obtain ⟨u, huS, hsu⟩ := hex_u (seq n) (hseq_mem n)
        obtain ⟨γ, hG⟩ := huS.2
        rw [hagree huS hG (seq n) ⟨(hseq_mem n).1, hsu.le⟩ (hseq_mem n).2]
        exact (hGood_bounds huS.1.1 huS.1.2 hG).1 (seq n) ⟨(hseq_mem n).1, hsu.le⟩
      have hcont_f : Continuous (fun q : ℝ × ℝ × ℂ => |q.2.1| + K * ‖q.2.2‖) :=
        (continuous_abs.comp (continuous_fst.comp continuous_snd)).add
          (continuous_const.mul (continuous_norm.comp (continuous_snd.comp continuous_snd)))
      have hlim := (hcont_f.tendsto p_end).comp hp_end
      have hle : |p_end.2.1| + K * ‖p_end.2.2‖ ≤ |p₀.2.1| + K * ‖p₀.2.2‖ :=
        le_of_tendsto hlim (Filter.Eventually.of_forall hbound_seq)
      exact lt_of_le_of_lt hle hp₀_R
    have hp_end_Φ : Φ p_end = (z ustar, w ustar) := by
      have hqs : |p_end.2.1| < s₀ := by
        have := hR_sub_inv p_end hp_end_R
        linarith [norm_nonneg p_end.2.2, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
      have h1 : Tendsto (fun n => Φ (γ_star (seq n))) atTop (𝓝 (Φ p_end)) :=
        ((hΦ_fderiv p_end hqs).continuousAt.tendsto).comp hp_end
      have h2 : Tendsto (fun n => (z (seq n), w (seq n))) atTop (𝓝 (z ustar, w ustar)) := by
        have hc := hzw_cont ustar hustar_mem
        refine hc.tendsto.comp ?_
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hseq_tendsto, Filter.Eventually.of_forall fun n => ⟨(hseq_mem n).1, (hseq_mem n).2.le.trans hustar_mem.2⟩⟩
      have heq_seq : ∀ n, Φ (γ_star (seq n)) = (z (seq n), w (seq n)) := fun n => by
        obtain ⟨u, huS, hsu⟩ := hex_u (seq n) (hseq_mem n)
        obtain ⟨γ, hG⟩ := huS.2
        rw [hagree huS hG (seq n) ⟨(hseq_mem n).1, hsu.le⟩ (hseq_mem n).2]
        exact (hG.2.2 (seq n) ⟨(hseq_mem n).1, hsu.le⟩).1
      simp_rw [heq_seq] at h1
      exact tendsto_nhds_unique h1 h2
    refine ⟨hustar_mem, γ_full, ?_, hγfull_cont, ?_⟩
    · simp only [γ_full, hustar_pos, ↓reduceIte]
      obtain ⟨u, huS, h0u⟩ := hex_u 0 ⟨le_rfl, hustar_pos⟩
      obtain ⟨γ, hG⟩ := huS.2
      rw [hagree huS hG 0 ⟨le_rfl, h0u.le⟩ hustar_pos, hG.1]
    · intro τ hτ
      by_cases hlt : τ < ustar
      · simp only [γ_full, hlt, ↓reduceIte]
        obtain ⟨u, huS, htu⟩ := hex_u τ ⟨hτ.1, hlt⟩
        obtain ⟨γ, hG⟩ := huS.2
        rw [hagree huS hG τ ⟨hτ.1, htu.le⟩ hlt]
        exact hG.2.2 τ ⟨hτ.1, htu.le⟩
      · have heq : τ = ustar := le_antisymm hτ.2 (not_lt.mp hlt)
        subst heq
        simp only [γ_full, lt_irrefl, ↓reduceIte]
        exact ⟨hp_end_Φ, hp_end_R⟩
  -- Prove `ustar = T` (otherwise extend past `ustar`)
  have hustar_eq_T : ustar = T := by
    by_contra hne
    have hlt : ustar < T := lt_of_le_of_ne hustar_mem.2 hne
    obtain ⟨γ, hG⟩ := hustar_S.2
    have hpR : γ ustar ∈ R_set := (hG.2.2 ustar ⟨hustar_mem.1, le_rfl⟩).2
    obtain ⟨e, he⟩ := hL_equiv (γ ustar) (hR_sub_inv (γ ustar) hpR)
    have hqs : |(γ ustar).2.1| < s₀ := by
      have := hR_sub_inv (γ ustar) hpR
      linarith [norm_nonneg (γ ustar).2.2, min_le_left (s₀ / 2) (1 / (2 * B_E * C_L))]
    have hstrict : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) (γ ustar) := by
      rw [he]; exact hΦ_strict (γ ustar) hqs
    let φ := hstrict.toOpenPartialHomeomorph Φ
    have hV_open : IsOpen (φ.target ∩ φ.symm ⁻¹' R_set) :=
      φ.isOpen_inter_preimage_symm hR_open
    have hV_mem : (z ustar, w ustar) ∈ φ.target ∩ φ.symm ⁻¹' R_set := by
      rw [← (hG.2.2 ustar ⟨hustar_mem.1, le_rfl⟩).1]
      refine ⟨hstrict.image_mem_toOpenPartialHomeomorph_target, ?_⟩
      change φ.symm (Φ (γ ustar)) ∈ R_set
      have h5 : φ.symm (Φ (γ ustar)) = γ ustar := φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source
      rw [h5]
      exact hpR
    have hev := (hzw_cont ustar hustar_mem).eventually (hV_open.mem_nhds hV_mem)
    replace hev := ev_within hev
    obtain ⟨η, hη_pos, hη⟩ := hev
    set u' := min T (ustar + η / 2)
    have hu'_gt : ustar < u' := lt_min hlt (by linarith)
    have hu'_le : u' ≤ T := min_le_left _ _
    let γ' : ℝ → ℝ × ℝ × ℂ := fun τ => if τ ≤ ustar then γ τ else φ.symm (z τ, w τ)
    have hγ'_ext : ∀ τ ∈ Icc ustar u', (z τ, w τ) ∈ φ.target ∩ φ.symm ⁻¹' R_set := fun τ hτ => by
      apply hη
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : τ ≤ ustar + η / 2 := hτ.2.trans (min_le_right _ _)
        exact ⟨by linarith [hτ.1], by linarith⟩
      · exact ⟨hustar_mem.1.trans hτ.1, hτ.2.trans hu'_le⟩
    have hγ'_at_u : φ.symm (z ustar, w ustar) = γ ustar := by
      rw [← (hG.2.2 ustar ⟨hustar_mem.1, le_rfl⟩).1]
      exact φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source
    have hγ'_cont : ContinuousOn γ' (Icc 0 u') := by
      have h1 : ContinuousOn γ' (Icc 0 ustar) :=
        hG.2.1.congr fun τ hτ => by simp [γ', hτ.2]
      have h2 : ContinuousOn γ' (Icc ustar u') := by
        have hc : ContinuousOn (fun τ => φ.symm (z τ, w τ)) (Icc ustar u') :=
          φ.continuousOn_symm.comp (hzw_cont.mono fun τ hτ => ⟨hustar_mem.1.trans hτ.1, hτ.2.trans hu'_le⟩)
            fun τ hτ => (hγ'_ext τ hτ).1
        refine hc.congr fun τ hτ => ?_
        by_cases hle : τ ≤ ustar
        · have heq : τ = ustar := le_antisymm hle hτ.1
          subst heq; simp [γ', hγ'_at_u]
        · simp [γ', hle]
      rw [← Icc_union_Icc_eq_Icc hustar_mem.1 hu'_gt.le]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hu'_S : u' ∈ S := by
      refine ⟨⟨hustar_mem.1.trans hu'_gt.le, hu'_le⟩, γ', ?_, hγ'_cont, ?_⟩
      · simp [γ', hustar_mem.1, hG.1]
      · intro τ hτ
        by_cases hle : τ ≤ ustar
        · simp only [γ', hle, ↓reduceIte]; exact hG.2.2 τ ⟨hτ.1, hle⟩
        · simp only [γ', hle, ↓reduceIte]
          have hmem := hγ'_ext τ ⟨(not_le.mp hle).le, hτ.2⟩
          exact ⟨φ.right_inv hmem.1, hmem.2⟩
    linarith [le_csSup hS_bdd hu'_S]
  -- Conclude!
  rw [hustar_eq_T] at hustar_S
  obtain ⟨γ, hG⟩ := hustar_S.2
  intro t ht
  exact ⟨γ t, (hG.2.2 t ht).2, (hG.2.2 t ht).1⟩

end OMA.P_mo_264454

theorem OMA.solution : type_of% @OMA.S_mo_264454.main :=
  OMA.P_mo_264454.main_proof
