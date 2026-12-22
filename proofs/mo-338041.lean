import OMAStatements.S_mo_338041

open OMA.S_mo_338041
open Set Filter
open scoped Topology RealInnerProductSpace

namespace OMA.P_mo_338041

/-- At a local maximum, a positive second derivative would make the function increase
immediately to the right by the mean value theorem. -/
private lemma second_nonpos {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hm : IsLocalMax f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! hd
  have hd' : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin le_rfl
  have hlim := (hd'.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
  have hquot : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (deriv f t - deriv f 0) / t := by
    have h := hlim.eventually (eventually_gt_nhds hd)
    simpa [div_eq_inv_mul, smul_eq_mul] using h
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t := hf.eventually (by norm_num)
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < (deriv f t - deriv f 0) / t ∧ ContDiffAt ℝ 2 f t ∧ f t ≤ f 0 :=
    hquot.and ((hdiff.and hm).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b, hb, hinterval⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hevent
  let t := b / 2
  have ht : t ∈ Ioo 0 b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hcont : ContinuousOn f (Icc 0 t) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst y
      exact hf.continuousAt.continuousWithinAt
    · exact (hinterval ⟨h, hy.2.trans_lt ht.2⟩).2.1.continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ f (Ioo 0 t) := by
    intro y hy
    exact ((hinterval ⟨hy.1, hy.2.trans ht.2⟩).2.1.differentiableAt
      (by norm_num)).differentiableWithinAt
  obtain ⟨y, hy, hslope⟩ := exists_deriv_eq_slope f ht.1 hcont hdiffOn
  have hypos := (hinterval ⟨hy.1, hy.2.trans ht.2⟩).1
  rw [hm.deriv_eq_zero, sub_zero] at hypos
  have hdy := (div_pos_iff_of_pos_right hy.1).mp hypos
  have hn := (hinterval ht).2.2
  rw [hslope, sub_zero] at hdy
  exact (not_lt_of_ge hn) (sub_pos.mp ((div_pos_iff_of_pos_right ht.1).mp hdy))

/-- A unit-speed tangent at a local maximum of squared distance is orthogonal to
the radius, and the radial component of its acceleration is at most minus one. -/
private lemma curve_at_max {c : ℝ → Space} {p : Space} (hc : ContDiffAt ℝ 2 c 0)
    (hp : c 0 = p) (hv : ‖deriv c 0‖ = 1)
    (hm : IsLocalMax (fun t => ⟪c t, c t⟫) 0) :
    ⟪p, deriv c 0⟫ = 0 ∧ ⟪p, deriv (deriv c) 0⟫ ≤ -1 := by
  have hcurve := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hh := hm.hasDerivAt_eq_zero (hcurve.inner ℝ hcurve)
  rw [hp, real_inner_comm p (deriv c 0)] at hh
  refine ⟨by linarith, ?_⟩
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 c t := hc.eventually (by norm_num)
  have hderiv :
      deriv (fun t => ⟪c t, c t⟫) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => 2 * ⟪c t, deriv c t⟫) := by
    filter_upwards [hdiff] with t ht
    have hd := (ht.differentiableAt (by norm_num)).hasDerivAt
    rw [(hd.inner ℝ hd).deriv, real_inner_comm (c t) (deriv c t), two_mul]
  have hcurve' : ContDiffAt ℝ 1 (deriv c) 0 := hc.derivWithin le_rfl
  have ha := (hcurve'.differentiableAt (by norm_num)).hasDerivAt
  have hacc := (((hcurve.inner ℝ ha).const_mul 2).congr_of_eventuallyEq hderiv).deriv
  have hnonpos := second_nonpos (hc.inner ℝ hc) hm
  rw [hacc, hp, real_inner_self_eq_norm_sq, hv] at hnonpos
  linarith

private lemma no_surface :
    ¬ ∃ s : Set Space, s.Nonempty ∧ IsCompact s ∧ HasVanishingNullExpansion s := by
  rintro ⟨s, hs, hcompact, hsurface⟩
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hs
    ((continuous_id.inner continuous_id).continuousOn :
      ContinuousOn (fun x : Space => ⟪x, x⟫) s)
  obtain ⟨U, V, X, hU, h0, _, _, hX0, _, himage, hsmooth, _, hu, hv, _, a, b, htrace⟩ :=
    hsurface p hp
  have hX := hsmooth.contDiffAt (hU.mem_nhds h0)
  have along (g : ℝ → ℝ × ℝ) (hg : ContDiff ℝ 2 g) (hg0 : g 0 = (0, 0))
      (hunit : ‖deriv (X ∘ g) 0‖ = 1) :
      ⟪p, deriv (X ∘ g) 0⟫ = 0 ∧ ⟪p, deriv (deriv (X ∘ g)) 0⟫ ≤ -1 := by
    have hgU : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ U :=
      hg.continuous.continuousAt.eventually_mem (by rw [hg0]; exact hU.mem_nhds h0)
    have hcenter : (X ∘ g) 0 = p := by rw [Function.comp_apply, hg0, hX0]
    have hcomp : ContDiffAt ℝ 2 (X ∘ g) 0 :=
      (show ContDiffAt ℝ 2 X (g 0) by rw [hg0]; exact hX).comp 0 hg.contDiffAt
    refine curve_at_max hcomp hcenter hunit ?_
    filter_upwards [hgU] with t ht
    have hmem : X (g t) ∈ X '' U := mem_image_of_mem X ht
    rw [himage] at hmem
    simpa only [Function.comp_apply, hg0, hX0, id_eq] using
      (isMaxOn_iff.mp hmax _ hmem.1)
  obtain ⟨hup, hua⟩ := along (fun t => (t, 0)) (contDiff_id.prodMk contDiff_const) rfl hu
  obtain ⟨hvp, hva⟩ := along (fun t => (0, t)) (contDiff_const.prodMk contDiff_id) rfl hv
  have hradial := congrArg (fun w : Space => ⟪p, w⟫) htrace
  change ⟪p, deriv (deriv (firstCurve X)) 0 + deriv (deriv (secondCurve X)) 0⟫ =
    ⟪p, a • deriv (firstCurve X) 0 + b • deriv (secondCurve X) 0⟫ at hradial
  change ⟪p, deriv (firstCurve X) 0⟫ = 0 at hup
  change ⟪p, deriv (secondCurve X) 0⟫ = 0 at hvp
  change ⟪p, deriv (deriv (firstCurve X)) 0⟫ ≤ -1 at hua
  change ⟪p, deriv (deriv (secondCurve X)) 0⟫ ≤ -1 at hva
  simp only [inner_add_right, real_inner_smul_right, hup, hvp, mul_zero, add_zero] at hradial
  linarith

end OMA.P_mo_338041

theorem OMA.solution : type_of% @OMA.S_mo_338041.main := OMA.P_mo_338041.no_surface
