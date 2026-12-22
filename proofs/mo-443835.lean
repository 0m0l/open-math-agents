import OMAStatements.S_mo_443835

section Proof

open OMA.S_mo_443835 Set Filter Topology

private lemma wpos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) fun h0 => hx (funext fun i => ?_)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp
    h0.symm i (Finset.mem_univ i))

private lemma contW (n : ℕ) : Continuous (weight (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private lemma contU {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Continuous (Function.update x i) :=
  continuous_pi fun j => by
    by_cases hj : j = i
    · subst hj; exact continuous_id.congr fun t => by simp
    · exact (continuous_const (y := x j)).congr fun t => by simp [Function.update_of_ne hj]

private lemma cl_upd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    coordLine f (Function.update x i t) i = coordLine f x i :=
  funext fun _ => by simp [coordLine]

private lemma hdW {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (coordLine weight x i) (2 * t) t := by
  have heq : coordLine weight x i = fun s => s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    funext fun s => by
      unfold coordLine weight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [heq]; simpa using (hasDerivAt_pow 2 t).add_const (∑ j ∈ Finset.univ.erase i, x j ^ 2)

private noncomputable def bar {n : ℕ} (x : Fin n → ℝ) : ℝ := weight x ^ (-(1 / 4 : ℝ))

private lemma rpow54 {w : ℝ} (hw : 0 < w) : w * w ^ (-(5 / 4 : ℝ)) = w ^ (-(1 / 4 : ℝ)) := by
  have h := Real.rpow_add hw 1 (-(5 / 4 : ℝ)); rw [Real.rpow_one] at h; rw [← h]; norm_num

private lemma hdB {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (coordLine bar x i) (-(1 / 2 : ℝ) * weight x ^ (-(5 / 4 : ℝ)) * x i) (x i) := by
  have hw : coordLine weight x i (x i) = weight x := by simp [coordLine]
  refine ((hdW x i (x i)).rpow_const (p := -(1 / 4 : ℝ))
    (Or.inl (hw.symm ▸ (wpos hx).ne'))).congr_deriv ?_
  rw [hw, show (-(1 / 4 : ℝ)) - 1 = -(5 / 4 : ℝ) by norm_num]; ring

private lemma fluxB {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) (i : Fin n) :
    flux bar i y = -(1 / 2 : ℝ) * weight y ^ (-(1 / 4 : ℝ)) * y i := by
  unfold flux; rw [(hdB hy i).deriv]
  calc weight y * (-(1 / 2 : ℝ) * weight y ^ (-(5 / 4 : ℝ)) * y i)
      = -(1 / 2 : ℝ) * (weight y * weight y ^ (-(5 / 4 : ℝ))) * y i := by ring
    _ = _ := by rw [rpow54 (wpos hy)]

private lemma hdFB {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (coordLine (flux bar i) x i)
      (-(1 / 2 : ℝ) * weight x ^ (-(1 / 4 : ℝ)) +
        (1 / 4 : ℝ) * weight x ^ (-(5 / 4 : ℝ)) * x i ^ 2) (x i) := by
  have hev : ∀ᶠ t in 𝓝 (x i), Function.update x i t ≠ 0 :=
    (contU x i).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  have heq : coordLine (flux bar i) x i =ᶠ[𝓝 (x i)]
      fun t => (-(1 / 2 : ℝ) * coordLine weight x i t ^ (-(1 / 4 : ℝ))) * t := by
    filter_upwards [hev] with t ht
    simp [coordLine, fluxB ht i]
  have hw : coordLine weight x i (x i) = weight x := by simp [coordLine]
  have hdp := (hdW x i (x i)).rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (hw.symm ▸ (wpos hx).ne'))
  refine (((hdp.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_id (x i))).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hw, show (-(1 / 4 : ℝ)) - 1 = -(5 / 4 : ℝ) by norm_num]; simp only [id_eq]; ring

private lemma sumFB {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < -∑ i : Fin n, deriv (coordLine (flux bar i) x i) (x i) := by
  have hw := wpos hx
  have hsum : ∑ i : Fin n, deriv (coordLine (flux bar i) x i) (x i) =
      -((2 * (n : ℝ) - 1) / 4) * weight x ^ (-(1 / 4 : ℝ)) := by
    simp_rw [fun i => (hdFB hx i).deriv, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    change (n : ℝ) * (-(1 / 2 : ℝ) * weight x ^ (-(1 / 4 : ℝ))) +
        (1 / 4 : ℝ) * weight x ^ (-(5 / 4 : ℝ)) * weight x = _
    rw [show (1 / 4 : ℝ) * weight x ^ (-(5 / 4 : ℝ)) * weight x =
      (1 / 4 : ℝ) * (weight x * weight x ^ (-(5 / 4 : ℝ))) by ring, rpow54 hw]
    ring
  rw [hsum]
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hrp : 0 < weight x ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hw _
  nlinarith

private lemma flux_nonpos {g W F : ℝ → ℝ} {t₀ : ℝ}
    (hmax : IsLocalMax g t₀) (hW : ∀ᶠ t in 𝓝 t₀, 0 < W t)
    (hgd : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g t) (hF : ∀ᶠ t in 𝓝 t₀, F t = W t * deriv g t)
    (hFd : DifferentiableAt ℝ F t₀) : deriv F t₀ ≤ 0 := by
  by_contra hlt
  have hF0 : F t₀ = 0 := by rw [hF.self_of_nhds, hmax.deriv_eq_zero, mul_zero]
  have hall : ∀ᶠ t in 𝓝 t₀, g t ≤ g t₀ ∧ 0 < W t ∧ DifferentiableAt ℝ g t ∧ F t = W t * deriv g t := by
    filter_upwards [hmax, hW, hgd, hF] with _ a b c d using ⟨a, b, c, d⟩
  obtain ⟨ε₁, hε₁, hb1⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨ε₂, hε₂, hb2⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hFd.hasDerivAt.tendsto_slope_zero_right.eventually
      (lt_mem_nhds (lt_of_not_ge hlt))))
  set η := min (ε₁ / 2) (ε₂ / 2)
  have hη : 0 < η := lt_min (half_pos hε₁) (half_pos hε₂)
  have hsub1 : ∀ t ∈ Icc t₀ (t₀ + η), dist t t₀ < ε₁ := fun t ht => by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_left (ε₁ / 2) (ε₂ / 2)]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope g (lt_add_of_pos_right t₀ hη)
    (fun t ht => (hb1 (hsub1 t ht)).2.2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hb1 (hsub1 t (Ioo_subset_Icc_self ht))).2.2.1.differentiableWithinAt)
  have hξb := hb1 (hsub1 ξ (Ioo_subset_Icc_self hξ))
  have hh : 0 < ξ - t₀ := sub_pos.mpr hξ.1
  have hFξ : 0 < (ξ - t₀)⁻¹ • (F (t₀ + (ξ - t₀)) - F t₀) := hb2
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; linarith [hξ.2, min_le_right (ε₁ / 2) (ε₂ / 2)]) hh
  rw [add_sub_cancel, hF0, sub_zero, smul_eq_mul, hξb.2.2.2] at hFξ
  have hdg : 0 < deriv g ξ := pos_of_mul_pos_right (pos_of_mul_pos_right hFξ (inv_pos.mpr hh).le) hξb.2.1.le
  have htop := (hb1 (hsub1 (t₀ + η) (right_mem_Icc.mpr (le_add_of_nonneg_right hη.le)))).1
  have hslope : (g (t₀ + η) - g t₀) / (t₀ + η - t₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htop) (by linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hΩo hΩb huc hud hus hub
  have h_away : ∀ x ∈ Ω, x ≠ 0 → u x ≤ 0 := by
    intro xs hxs hxs0
    by_contra hnl
    have hux : 0 < u xs := lt_of_not_ge hnl
    have hws : 0 < weight xs := wpos hxs0
    have hbs : 0 < bar xs := Real.rpow_pos_of_pos hws _
    let δ : ℝ := u xs / (2 * bar xs)
    have hδ : 0 < δ := div_pos hux (by linarith)
    let w (y : Fin n → ℝ) : ℝ := u y - δ * bar y
    have hwxs : 0 < w xs := by
      dsimp [w, δ]; rw [show u xs - u xs / (2 * bar xs) * bar xs = u xs / 2 by field_simp [hbs.ne']; ring]
      linarith
    have hKc : IsCompact (closure Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure
    obtain ⟨yM, _, hyM⟩ := hKc.exists_isMaxOn ⟨xs, subset_closure hxs⟩ huc
    let M : ℝ := max 1 (u yM)
    let B : ℝ := M / δ + 1
    have hB : 0 < B := by dsimp [B, M]; positivity
    let r : ℝ := min (weight xs / 2) (B ^ (-4 : ℝ))
    have hr : 0 < r := lt_min (half_pos hws) (Real.rpow_pos_of_pos hB _)
    have hsm : ∀ y ∈ closure Ω, 0 < weight y → weight y ≤ B ^ (-4 : ℝ) → w y < 0 := fun y hy hwy hwle => by
      have hbar : B ≤ bar y := by
        calc B = (B ^ (-4 : ℝ)) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hB.le]; norm_num
          _ ≤ bar y := Real.rpow_le_rpow_of_nonpos hwy hwle (by norm_num)
      have huy : u y ≤ M := (hyM hy).trans (le_max_right _ _)
      have hδB : δ * B = M + δ := by dsimp [B]; field_simp [hδ.ne']
      dsimp [w]; nlinarith
    let Kr : Set (Fin n → ℝ) := closure Ω ∩ {y | r ≤ weight y}
    have hxsK : xs ∈ Kr := ⟨subset_closure hxs, (min_le_left (weight xs / 2) _).trans (by linarith)⟩
    have hwK : ContinuousOn w Kr := (huc.mono inter_subset_left).sub (continuousOn_const.mul fun y hy =>
      ((contW n).continuousAt.rpow_const (Or.inl (lt_of_lt_of_le hr hy.2).ne')).continuousWithinAt)
    obtain ⟨x₀, hx₀K, hx₀m⟩ := (hKc.inter_right (isClosed_le continuous_const (contW n))).exists_isMaxOn
      ⟨xs, hxsK⟩ hwK
    have hwx₀ : 0 < w x₀ := lt_of_lt_of_le hwxs (hx₀m hxsK)
    have hwx₀p : 0 < weight x₀ := lt_of_lt_of_le hr hx₀K.2
    have hx₀0 : x₀ ≠ 0 := fun h0 => by simp [h0, weight] at hwx₀p
    have hx₀mΩ : x₀ ∈ Ω := by
      rcases (closure_eq_interior_union_frontier (s := Ω) ▸ hx₀K.1) with hi | hf
      · rwa [hΩo.interior_eq] at hi
      · exfalso; have := Real.rpow_pos_of_pos hwx₀p (-(1 / 4 : ℝ))
        dsimp [w, bar] at hwx₀; rw [hub x₀ hf] at hwx₀; nlinarith
    have hrlt : r < weight x₀ := lt_of_le_of_lt (min_le_right _ _)
      (by by_contra hle; exact absurd hwx₀ (not_lt.mpr (hsm x₀ hx₀K.1 hwx₀p (not_lt.mp hle)).le))
    have hloc : ∀ᶠ y in 𝓝 x₀, w y ≤ w x₀ := by
      filter_upwards [(hΩo.inter (isOpen_lt continuous_const (contW n))).mem_nhds ⟨hx₀mΩ, hrlt⟩] with y hy
      exact hx₀m ⟨subset_closure hy.1, le_of_lt (show r < weight y from hy.2)⟩
    have hcn : ∀ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i) -
        δ * deriv (coordLine (flux bar i) x₀ i) (x₀ i) ≤ 0 := fun i => by
      let g (t : ℝ) : ℝ := coordLine u x₀ i t - δ * coordLine bar x₀ i t
      let F (t : ℝ) : ℝ := coordLine (flux u i) x₀ i t - δ * coordLine (flux bar i) x₀ i t
      have hev : ∀ᶠ t in 𝓝 (x₀ i), Function.update x₀ i t ∈ Ω ∧ Function.update x₀ i t ≠ 0 :=
        (contU x₀ i).continuousAt.preimage_mem_nhds
          ((hΩo.inter isOpen_compl_singleton).mem_nhds (by simpa using ⟨hx₀mΩ, hx₀0⟩))
      have hmaxg : IsLocalMax g (x₀ i) := by
        have hupd : Function.update x₀ i (x₀ i) = x₀ := by simp
        filter_upwards [(contU x₀ i).continuousAt.tendsto.eventually (hupd.symm ▸ hloc)] with t ht
        simpa [g, w, coordLine] using ht
      have hdiff_both : ∀ᶠ t in 𝓝 (x₀ i), DifferentiableAt ℝ (coordLine u x₀ i) t ∧
          DifferentiableAt ℝ (coordLine bar x₀ i) t := by
        filter_upwards [hev] with t ht
        exact ⟨by simpa [cl_upd] using (hud _ ht.1 ht.2 i).1,
          by simpa [cl_upd] using (hdB ht.2 i).differentiableAt⟩
      have hF_eq : ∀ᶠ t in 𝓝 (x₀ i), F t = coordLine weight x₀ i t * deriv g t := by
        filter_upwards [hdiff_both] with t ⟨hu_t, hb_t⟩
        have hdg : deriv g t = deriv (coordLine u x₀ i) t - δ * deriv (coordLine bar x₀ i) t :=
          (hu_t.hasDerivAt.sub (hb_t.hasDerivAt.const_mul δ)).deriv
        have hfu : coordLine (flux u i) x₀ i t = coordLine weight x₀ i t * deriv (coordLine u x₀ i) t := by
          change flux u i (Function.update x₀ i t) = _; unfold flux; rw [cl_upd]; simp [coordLine]
        have hfb : coordLine (flux bar i) x₀ i t = coordLine weight x₀ i t * deriv (coordLine bar x₀ i) t := by
          change flux bar i (Function.update x₀ i t) = _; unfold flux; rw [cl_upd]; simp [coordLine]
        dsimp [F]; rw [hfu, hfb, hdg]; ring
      have hduf := (hud x₀ hx₀mΩ hx₀0 i).2
      have hdbf := (hdFB hx₀0 i).differentiableAt
      have hle := flux_nonpos hmaxg (hev.mono fun _ ht => wpos ht.2)
        (hdiff_both.mono fun _ h => h.1.sub (h.2.const_mul δ)) hF_eq (hduf.sub (hdbf.const_mul δ))
      have hdF : deriv F (x₀ i) = deriv (coordLine (flux u i) x₀ i) (x₀ i) -
          δ * deriv (coordLine (flux bar i) x₀ i) (x₀ i) :=
        (hduf.hasDerivAt.sub (hdbf.hasDerivAt.const_mul δ)).deriv
      linarith
    have hsum : ∑ i : Fin n, (deriv (coordLine (flux u i) x₀ i) (x₀ i) -
        δ * deriv (coordLine (flux bar i) x₀ i) (x₀ i)) ≤ 0 := Finset.sum_nonpos fun i _ => hcn i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hsubu : 0 ≤ ∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i) := by
      have h := mul_nonpos_of_nonpos_of_nonneg (hus x₀ hx₀mΩ hx₀0) hwx₀p.le
      rw [div_mul_cancel₀ _ hwx₀p.ne'] at h; linarith
    nlinarith [sumFB hx₀0]
  intro x hx
  by_cases hx0 : x ≠ 0
  · exact h_away x hx hx0
  · push Not at hx0; subst hx0
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hseq : Tendsto (fun k : ℕ => Function.update (0 : Fin n → ℝ) i₀ (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have ht : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hu0 : Tendsto (Function.update (0 : Fin n → ℝ) i₀) (𝓝 0) (𝓝 0) := by
        simpa using ((contU (0 : Fin n → ℝ) i₀).continuousAt (x := 0)).tendsto
      exact hu0.comp ht
    refine le_of_tendsto ((huc.continuousAt (Filter.mem_of_superset (hΩo.mem_nhds hx) subset_closure)).tendsto.comp hseq) ?_
    filter_upwards [hseq.eventually (hΩo.mem_nhds hx)] with k hk
    exact h_away _ hk fun h0 => by
      have := congrFun h0 i₀; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]

end Proof
