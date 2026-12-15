import OMAStatements.S_mo_231663
import Mathlib

open Filter Topology Set

namespace MO231663

-- 1-D necessary second-order condition at a local minimum.
theorem deriv2_nonneg_of_isLocalMin {g : ℝ → ℝ} (hmin : IsLocalMin g 0) (hc : ContinuousAt g 0) :
    0 ≤ deriv (deriv g) 0 := by
  by_contra hneg
  push Not at hneg
  have hd : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hd
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hs.and hmin)
  have hderiv : ∀ x ∈ Ioo (0:ℝ) ε, deriv g x < 0 := by
    intro x hx
    have h1 := (hball (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)).1
    have : SignType.sign (0 - x) = -1 := by
      rw [sign_eq_neg_one_iff]; linarith [hx.1]
    rw [this, sign_eq_neg_one_iff] at h1
    exact h1
  have hcont : ContinuousOn g (Ico 0 ε) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0]; exact hc.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero
        (hderiv x ⟨h0, hx.2⟩).ne).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Ico 0 ε) :=
    strictAntiOn_of_deriv_neg (convex_Ico 0 ε) hcont (by
      intro x hx
      rw [interior_Ico] at hx
      exact hderiv x hx)
  have h2 : g (ε/2) < g 0 := hanti ⟨le_refl _, hε⟩ ⟨by positivity, by linarith⟩ (by positivity)
  have h3 := (hball (y := ε/2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).2
  linarith

theorem iteratedFDeriv_two_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) (hmin : IsLocalMin f p)
    (e : E) : 0 ≤ iteratedFDeriv ℝ 2 f p ![e, e] := by
  set L : ℝ → E := fun t => p + t • e with hL
  have hL0 : L 0 = p := by simp [hL]
  have hLc : Continuous L := by fun_prop
  have hLd : ∀ t, HasDerivAt L e t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const e).const_add p
    simp only [id_eq, one_smul] at h
    exact h
  set g : ℝ → ℝ := f ∘ L with hg
  have hgmin : IsLocalMin g 0 := by
    apply IsLocalMin.comp_continuous _ hLc.continuousAt
    rw [hL0]; exact hmin
  have hgc : ContinuousAt g 0 := by
    apply ContinuousAt.comp _ hLc.continuousAt
    rw [hL0]; exact hf.continuousAt
  have h1 := deriv2_nonneg_of_isLocalMin hgmin hgc
  have hev : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have hev' : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f (L t) := by
    have : Tendsto L (𝓝 0) (𝓝 p) := by rw [← hL0]; exact hLc.continuousAt
    exact this.eventually hev
  have hderiv : deriv g =ᶠ[𝓝 0] fun t => fderiv ℝ f (L t) e := by
    filter_upwards [hev'] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hLd t)).deriv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun t => fderiv ℝ f (L t)) (fderiv ℝ (fderiv ℝ f) p e) 0 := by
    have := (hL0 ▸ hf'.hasFDerivAt : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (L 0))
    exact this.comp_hasDerivAt 0 (hLd 0)
  have h3 : HasDerivAt (fun t => fderiv ℝ f (L t) e) (fderiv ℝ (fderiv ℝ f) p e e) 0 := by
    simpa using h2.clm_apply (hasDerivAt_const 0 e)
  rw [hderiv.deriv_eq, h3.deriv] at h1
  rw [iteratedFDeriv_two_apply]
  simpa using h1

theorem laplacian_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) (hmin : IsLocalMin f p) :
    0 ≤ Laplacian.laplacian f p := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonneg fun i _ => iteratedFDeriv_two_nonneg_of_isLocalMin hf hmin _

theorem min_principle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {f : E → ℝ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U)
    (hc : ContinuousOn f (closure U)) (hd : ContDiffOn ℝ 2 f U)
    (hlap : ∀ x ∈ U, Laplacian.laplacian f x < 0) (m : ℝ)
    (hfr : ∀ x ∈ frontier U, m ≤ f x) : ∀ x ∈ U, m ≤ f x := by
  intro x hx
  have hcomp : IsCompact (closure U) := hb.isCompact_closure
  obtain ⟨p, hp, hpmin⟩ := hcomp.exists_isMinOn ⟨x, subset_closure hx⟩ hc
  have hpx : f p ≤ f x := hpmin (subset_closure hx)
  by_cases hpU : p ∈ U
  · exfalso
    have hloc : IsLocalMin f p := by
      filter_upwards [hU.mem_nhds hpU] with y hy
      exact hpmin (subset_closure hy)
    have := laplacian_nonneg_of_isLocalMin ((hd p hpU).contDiffAt (hU.mem_nhds hpU)) hloc
    linarith [hlap p hpU]
  · have : p ∈ frontier U := ⟨hp, by rwa [hU.interior_eq]⟩
    linarith [hfr p this]

theorem laplacian_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (z x : E) :
    Laplacian.laplacian (fun w : E => ‖w - z‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h1 : fderiv ℝ (fun w : E => ‖w - z‖ ^ 2) = fun w => 2 • innerSL ℝ (w - z) := by
    funext w
    have := (hasStrictFDerivAt_norm_sq (w - z)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const z)
    exact this.fderiv
  have h2 : ∀ w, fderiv ℝ (fderiv ℝ (fun w : E => ‖w - z‖ ^ 2)) w = 2 • innerSL ℝ := by
    intro w
    rw [h1]
    have h := ((2 • innerSL ℝ (E := E)).hasFDerivAt (x := w - z)).comp w
      ((hasFDerivAt_id w).sub_const z)
    exact h.fderiv
  simp only [iteratedFDeriv_two_apply, h2]
  simp [innerSL_apply_apply ℝ, mul_comm]

theorem ball_compare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hN : 0 < Module.finrank ℝ E) {Ω : Set E} {u : E → ℝ} {K : ℝ}
    (hK : 0 < K) (hΩ : IsOpen Ω) (hc : ContinuousOn u (closure Ω)) (hd : ContDiffOn ℝ 2 u Ω)
    (hlap : ∀ x ∈ Ω, Laplacian.laplacian u x = -K) (hpos : ∀ x ∈ closure Ω, 0 ≤ u x)
    {z : E} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball z ρ ⊆ Ω) :
    ∀ w ∈ Metric.ball z ρ,
      K / (4 * (Module.finrank ℝ E : ℝ)) * (ρ ^ 2 - ‖w - z‖ ^ 2) ≤ u w := by
  have hNpos : (0:ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hN
  set c : ℝ := K / (4 * (Module.finrank ℝ E : ℝ)) with hcdef
  have hcpos : 0 < c := by positivity
  have hcN : c * (2 * (Module.finrank ℝ E : ℝ)) = K / 2 := by
    rw [hcdef]; field_simp; ring
  set q : E → ℝ := fun w => ‖w - z‖ ^ 2 with hq
  have hqd : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have key := min_principle (U := Metric.ball z ρ) (f := u + c • q) Metric.isOpen_ball
    Metric.isBounded_ball ?_ ?_ ?_ (c * ρ ^ 2) ?_
  · intro w hw
    have := key w hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq] at this
    linarith
  · exact (hc.mono (closure_mono hball)).add (hqd.continuous.continuousOn.const_smul c)
  · exact (hd.mono hball).add (hqd.contDiffOn.const_smul c)
  · intro w hw
    have huw : ContDiffAt ℝ 2 u w := (hd w (hball hw)).contDiffAt (hΩ.mem_nhds (hball hw))
    have hcq : ContDiffAt ℝ 2 (c • q) w := hqd.contDiffAt.const_smul c
    rw [huw.laplacian_add hcq, InnerProductSpace.laplacian_smul c hqd.contDiffAt,
      hlap w (hball hw), laplacian_norm_sub_sq, smul_eq_mul, hcN]
    linarith
  · intro w hw
    rw [frontier_ball z hρ.ne'] at hw
    have h1 : ‖w - z‖ = ρ := by rw [← dist_eq_norm]; exact hw
    have h2 : 0 ≤ u w := hpos w (closure_mono hball (by
      rw [closure_ball z hρ.ne']; exact Metric.sphere_subset_closedBall hw))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq, h1]
    linarith

theorem geom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y z z' : E}
    {d r : ℝ} (hxy : dist x y = d) (hzy : dist z y = r) (hz'y : dist z' y = r)
    (h1 : d + r ≤ dist x z') (h2 : r + r ≤ dist z z') (hd : 0 ≤ d) (hr : 0 < r) :
    ‖x - z‖ ^ 2 ≤ (r - d) ^ 2 := by
  have ha : ‖y - x‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hxy
  have hb : ‖z' - y‖ = r := by rw [← dist_eq_norm]; exact hz'y
  have hc : ‖y - z‖ = r := by rw [← dist_eq_norm, dist_comm]; exact hzy
  have hab : d + r ≤ ‖(y - x) + (z' - y)‖ := by
    have : (y - x) + (z' - y) = z' - x := by abel
    rw [this, ← dist_eq_norm, dist_comm]; exact h1
  have hcb : r + r ≤ ‖(y - z) + (z' - y)‖ := by
    have : (y - z) + (z' - y) = z' - z := by abel
    rw [this, ← dist_eq_norm, dist_comm]; exact h2
  have e1 := norm_add_sq_real (y - x) (z' - y)
  have e2 := norm_add_sq_real (y - z) (z' - y)
  have e3 := norm_sub_sq_real (y - z) (z' - y)
  have e4 := norm_sub_sq_real (y - z) (y - x)
  have i1 : d * r ≤ inner ℝ (y - x) (z' - y) := by
    have : (d + r) ^ 2 ≤ ‖(y - x) + (z' - y)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hab 2
    rw [e1, ha, hb] at this; nlinarith
  have i2 : r * r ≤ inner ℝ (y - z) (z' - y) := by
    have : (r + r) ^ 2 ≤ ‖(y - z) + (z' - y)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hcb 2
    rw [e2, hc, hb] at this; nlinarith
  have hcb' : y - z = z' - y := by
    have h5 : ‖(y - z) - (z' - y)‖ ^ 2 ≤ 0 := by rw [e3, hc, hb]; nlinarith
    have h6 : ‖(y - z) - (z' - y)‖ = 0 := by
      nlinarith [norm_nonneg ((y - z) - (z' - y))]
    exact sub_eq_zero.mp (norm_eq_zero.mp h6)
  have hxz : x - z = (y - z) - (y - x) := by abel
  have i3 := real_inner_comm (y - x) (z' - y)
  rw [hxz, e4, hc, ha, hcb']
  nlinarith

end MO231663

theorem OMA.solution : type_of% @OMA.S_mo_231663.main := by
  intro n hn Ω K r hK hr hΩ hbdd hballs u hc hd hfr hlap
  have hu0 : ∀ x ∈ Ω, 0 ≤ u x :=
    MO231663.min_principle hΩ hbdd hc hd (fun x hx => by rw [hlap x hx]; linarith) 0
      (fun x hx => (hfr x hx).ge)
  have hpos : ∀ x ∈ closure Ω, 0 ≤ u x := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact hu0 x hx
    · exact (hfr x hx).ge
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have cmp : ∀ (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ → Metric.ball z ρ ⊆ Ω →
      ∀ w ∈ Metric.ball z ρ, K / (4 * (n:ℝ)) * (ρ ^ 2 - ‖w - z‖ ^ 2) ≤ u w := by
    intro z ρ hρ hb
    have := MO231663.ball_compare (by rw [hN]; exact hn) hK hΩ hc hd hlap hpos hρ hb
    rw [hN] at this
    exact this
  refine ⟨K * r / (4 * (n:ℝ)), by positivity, ?_⟩
  intro x hx
  rcases (frontier Ω).eq_empty_or_nonempty with he | hfne
  · rw [he, Metric.infDist_empty, mul_zero]; exact hu0 x hx
  have hne : Ω ≠ Set.univ := by
    rintro rfl
    simp at hfne
  obtain ⟨y, hy, hxy⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  have hsub : frontier Ω ⊆ Ωᶜ := by
    intro w hw hwΩ
    exact hw.2 (by rw [hΩ.interior_eq]; exact hwΩ)
  have hdeq : Metric.infDist x (frontier Ω) = dist x y := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem hy)
    rw [← hxy]
    exact Metric.infDist_le_infDist_of_subset hsub hfne
  have hball : Metric.ball x (Metric.infDist x (frontier Ω)) ⊆ Ω := by
    rw [hdeq, ← hxy]; exact Metric.ball_infDist_compl_subset
  have hdpos : 0 < Metric.infDist x (frontier Ω) := by
    rw [hdeq]; apply dist_pos.mpr; rintro rfl; exact hsub hy hx
  generalize Metric.infDist x (frontier Ω) = d at hdeq hball hdpos ⊢
  rcases le_or_gt d r with hdr | hdr
  · obtain ⟨⟨z, hz, hzb⟩, ⟨z', hz', hz'b⟩⟩ := hballs y hy
    have h1 : d + r ≤ dist x z' := by
      apply (disjoint_ball_ball_iff hdpos hr).mp
      exact Set.disjoint_of_subset hball hz'b disjoint_compl_right
    have h2 : r + r ≤ dist z z' := by
      apply (disjoint_ball_ball_iff hr hr).mp
      exact Set.disjoint_of_subset hzb hz'b disjoint_compl_right
    have hg := MO231663.geom hdeq.symm hz hz' h1 h2 hdpos.le hr
    have hxmem : x ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith)
    have h3 := cmp z r hr hzb x hxmem
    have h4 : r * d ≤ r ^ 2 - ‖x - z‖ ^ 2 := by nlinarith
    calc K * r / (4 * (n:ℝ)) * d = K / (4 * (n:ℝ)) * (r * d) := by ring
      _ ≤ K / (4 * (n:ℝ)) * (r ^ 2 - ‖x - z‖ ^ 2) := by gcongr
      _ ≤ u x := h3
  · have h3 := cmp x d hdpos hball x (Metric.mem_ball_self hdpos)
    simp only [sub_self, norm_zero] at h3
    have h4 : r * d ≤ d ^ 2 - 0 ^ 2 := by nlinarith
    calc K * r / (4 * (n:ℝ)) * d = K / (4 * (n:ℝ)) * (r * d) := by ring
      _ ≤ K / (4 * (n:ℝ)) * (d ^ 2 - 0 ^ 2) := by gcongr
      _ ≤ u x := h3
