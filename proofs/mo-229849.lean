import OMAStatements.S_mo_229849
import Mathlib

/-!
Problem: https://lefttosolve.com/p/mo-229849
Upstream: https://mathoverflow.net/questions/229849
Credit: @agi2029

The disk is cut by the six arcs into six slices. Each slice is mapped to a 60 degree sector by a
Riemann map (extended across the analytic arcs by reflection) followed by a fixed boundary
correction, so that neighbours agree on each arc. A third order flat change of coordinates in thin
tubes about the arcs, and very flat radial maps at the seven corner points, then make the glued
homeomorphism twice continuously differentiable up to the boundary.
-/
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate NNReal ENNReal
def I01:Set ℂ:=Complex.ofReal '' Icc 0 1
noncomputable def dir (i:Fin 6):ℂ:=exp ((((i.val:ℝ) * π / 3:ℝ):ℂ) * I)
lemma isCompact_I01:IsCompact I01:=isCompact_Icc.image continuous_ofReal
lemma mem_I01 {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):(t:ℂ) ∈ I01:=⟨t,ht,rfl⟩
theorem complexify (a:ℝ -> ℂ) (ha:AnalyticOnNhd ℝ a (Icc 0 1)) :
 ∃ (A:ℂ -> ℂ) (V:Set ℂ),IsOpen V ∧ I01 ⊆ V ∧ AnalyticOnNhd ℂ A V ∧
  ∀ t ∈ Icc (0:ℝ) 1,∀ᶠ s:ℝ in 𝓝 t,A s = a s:=by
 have loc:∀ t ∈ Icc (0:ℝ) 1,∃ ρ:ℝ,0 < ρ ∧ ∃ B:ℂ -> ℂ,AnalyticOnNhd ℂ B (ball (t:ℂ) ρ) ∧
  ∀ s:ℝ,|s - t| < ρ -> B s = a s:=by
  intro t ht
  obtain ⟨p,r,hp⟩:=ha t ht
  obtain ⟨ρ,hρ0,hρr⟩:∃ ρ:ℝ≥0,0 < ρ ∧ (ρ:ℝ≥0∞) < r:=by
   rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos with ⟨ρ,h1,h2⟩
   exact ⟨ρ,by exact_mod_cast h1,h2⟩
  set q:FormalMultilinearSeries ℂ ℂ ℂ:=FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff n)
   with hq
  have hqr:(ρ:ℝ≥0∞) ≤ q.radius:=by
   have hρp:(ρ:ℝ≥0∞) < p.radius:=lt_of_lt_of_le hρr hp.r_le
   obtain ⟨C,_,hC⟩:=p.norm_mul_pow_le_of_lt_radius hρp
   refine q.le_radius_of_bound C (fun n => ?_)
   have:‖q n‖ = ‖p n‖:=by
    rw [hq,FormalMultilinearSeries.ofScalars_norm,p.norm_apply_eq_norm_coef]
   rw [this]; exact hC n
  have hρq:0 < q.radius:=lt_of_lt_of_le (by exact_mod_cast hρ0) hqr
  refine ⟨ρ,by exact_mod_cast hρ0,fun z => q.sum (z - t),?_,?_⟩
  · intro z hz
    have h1:=(q.hasFPowerSeriesOnBall hρq).comp_sub (t:ℂ)
    rw [zero_add] at h1
    refine h1.analyticAt_of_mem ?_
    rw [Metric.mem_eball,edist_dist]
    refine lt_of_lt_of_le ?_ hqr
    rw [<-ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ0)).2 hz
  · intro s hs
    have hmem:(s - t) ∈ eball (0:ℝ) r:=by
     rw [Metric.mem_eball,edist_dist]
     refine lt_trans ?_ hρr
     rw [<-ENNReal.ofReal_coe_nnreal]
     refine (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ0)).2 ?_
     simpa [Real.dist_eq] using hs
    have h2:=hp.hasSum hmem
    rw [add_sub_cancel] at h2
    have h3:(fun n => p n fun _ => (s - t)) = fun n => q n (fun _ => ((s:ℂ) - t)):=by
     funext n
     rw [hq,FormalMultilinearSeries.ofScalars_apply_eq,p.apply_eq_pow_smul_coeff,
      Complex.real_smul,smul_eq_mul]
     push_cast; ring
    rw [h3] at h2
    exact h2.tsum_eq
 choose ρ hρ B hB hBa using loc
 set V:Set ℂ:=⋃ t:Icc (0:ℝ) 1,ball ((t:ℝ):ℂ) (ρ t.1 t.2) with hV
 have agree:∀ t t':Icc (0:ℝ) 1,EqOn (B t.1 t.2) (B t'.1 t'.2)
  (ball ((t:ℝ):ℂ) (ρ t.1 t.2) ∩ ball ((t':ℝ):ℂ) (ρ t'.1 t'.2)):=by
  intro t t' z hz
  set W:=ball ((t:ℝ):ℂ) (ρ t.1 t.2) ∩ ball ((t':ℝ):ℂ) (ρ t'.1 t'.2) with hW
  have hWo:IsOpen W:=isOpen_ball.inter isOpen_ball
  have hWc:IsPreconnected W:=((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hre:∀ s:ℝ,dist z (s:ℂ) < ρ t.1 t.2 -> dist (z.re:ℂ) (s:ℂ) < ρ t.1 t.2:=by
   intro s h
   refine lt_of_le_of_lt ?_ h
   rw [dist_eq_norm,dist_eq_norm,<-ofReal_sub,norm_real]
   simpa using abs_re_le_norm (z - s)
  have hre':∀ s:ℝ,dist z (s:ℂ) < ρ t'.1 t'.2 -> dist (z.re:ℂ) (s:ℂ) < ρ t'.1 t'.2:=by
   intro s h
   refine lt_of_le_of_lt ?_ h
   rw [dist_eq_norm,dist_eq_norm,<-ofReal_sub,norm_real]
   simpa using abs_re_le_norm (z - s)
  have hx:((z.re:ℝ):ℂ) ∈ W:=⟨hre _ hz.1,hre' _ hz.2⟩
  have hf:AnalyticOnNhd ℂ (B t.1 t.2) W:=(hB t.1 t.2).mono inter_subset_left
  have hg:AnalyticOnNhd ℂ (B t'.1 t'.2) W:=(hB t'.1 t'.2).mono inter_subset_right
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hWc hx ?_ hz
  have hev:∀ᶠ s:ℝ in 𝓝 z.re,B t.1 t.2 s = B t'.1 t'.2 s:=by
   have h1:∀ᶠ s:ℝ in 𝓝 z.re,(s:ℂ) ∈ W:=
    continuous_ofReal.continuousAt.preimage_mem_nhds (hWo.mem_nhds hx)
   filter_upwards [h1] with s hs
   have e1:|s - t.1| < ρ t.1 t.2:=by
    have:=hs.1
    rwa [mem_ball,dist_eq_norm,<-ofReal_sub,norm_real] at this
   have e2:|s - t'.1| < ρ t'.1 t'.2:=by
    have:=hs.2
    rwa [mem_ball,dist_eq_norm,<-ofReal_sub,norm_real] at this
   rw [hBa _ _ s e1,hBa _ _ s e2]
  have htd:Tendsto (fun s:ℝ => (s:ℂ)) (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)):=by
   refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds) ?_
   filter_upwards [self_mem_nhdsWithin] with s hs
   simpa using hs
  exact htd.frequently (hev.filter_mono nhdsWithin_le_nhds).frequently
 classical
 set A:ℂ -> ℂ:=fun z => if h:∃ t:Icc (0:ℝ) 1,z ∈ ball ((t:ℝ):ℂ) (ρ t.1 t.2) then
  B h.choose.1 h.choose.2 z else 0 with hA
 have hAB:∀ t:Icc (0:ℝ) 1,EqOn A (B t.1 t.2) (ball ((t:ℝ):ℂ) (ρ t.1 t.2)):=by
  intro t z hz
  have h:∃ t:Icc (0:ℝ) 1,z ∈ ball ((t:ℝ):ℂ) (ρ t.1 t.2):=⟨t,hz⟩
  rw [hA]; simp only [dif_pos h]
  exact agree _ _ ⟨h.choose_spec,hz⟩
 refine ⟨A,V,isOpen_iUnion (fun _ => isOpen_ball),?_,?_,?_⟩
 · rintro z ⟨t,ht,rfl⟩
   exact mem_iUnion.2 ⟨⟨t,ht⟩,mem_ball_self (hρ t ht)⟩
 · intro z hz
   obtain ⟨t,ht⟩:=mem_iUnion.1 hz
   exact (hB t.1 t.2 z ht).congr
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht) (hAB t).symm)
 · intro t ht
   have:∀ᶠ s:ℝ in 𝓝 t,|s - t| < ρ t ht:=by
    filter_upwards [ball_mem_nhds t (hρ t ht)] with s hs
    simpa [Real.dist_eq] using hs
   filter_upwards [this] with s hs
   have:(s:ℂ) ∈ ball ((t:ℝ):ℂ) (ρ t ht):=by
    rwa [mem_ball,dist_eq_norm,<-ofReal_sub,norm_real]
   rw [hAB ⟨t,ht⟩ this,hBa t ht s hs]
theorem inj_near (A:ℂ -> ℂ) (V:Set ℂ) (hV:IsOpen V) (hI:I01 ⊆ V) (hA:AnalyticOnNhd ℂ A V)
 (hinj:InjOn A I01) (hder:∀ z ∈ I01,deriv A z ≠ 0) :
 ∃ δ > 0,thickening δ I01 ⊆ V ∧ InjOn A (thickening δ I01) ∧
  ∀ z ∈ thickening δ I01,deriv A z ≠ 0:=by
 have hc:∀ x ∈ I01,ContinuousAt A x:=fun x hx => (hA x (hI hx)).continuousAt
 have hloc:∀ x ∈ I01,∃ u ∈ 𝓝 x,InjOn A u:=by
  intro x hx
  have hs:HasStrictDerivAt A (deriv A x) x:=(hA x (hI hx)).hasStrictDerivAt
  have hf:=hs.hasStrictFDerivAt_equiv (hder x hx)
  refine ⟨_,(hf.toOpenPartialHomeomorph A).open_source.mem_nhds
   hf.mem_toOpenPartialHomeomorph_source,?_⟩
  exact (hf.toOpenPartialHomeomorph A).injOn
 obtain ⟨u,hu,huinj⟩:=hinj.exists_mem_nhdsSet isCompact_I01 hc hloc
 have hW:IsOpen (V ∩ deriv A ⁻¹' {0}ᶜ):=
  hA.deriv.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
 have hIW:I01 ⊆ interior u ∩ (V ∩ deriv A ⁻¹' {0}ᶜ):=by
  intro x hx
  exact ⟨subset_interior_iff_mem_nhdsSet.2 hu hx,hI hx,hder x hx⟩
 obtain ⟨δ,hδ,hsub⟩:=isCompact_I01.exists_thickening_subset_open (isOpen_interior.inter hW) hIW
 refine ⟨δ,hδ,fun z hz => (hsub hz).2.1,huinj.mono fun z hz => interior_subset (hsub hz).1,
  fun z hz => (hsub hz).2.2⟩
theorem polar (B:ℂ -> ℂ) (r:ℝ) (hr:0 < r) (hB:AnalyticOnNhd ℂ B (ball 0 r)) (h0:B 0 = 0)
 (h1:deriv B 0 ≠ 0) :
 ∃ σ > 0,σ < r ∧ ∃ ρ > 0,∃ s θ:ℝ -> ℝ,
  ContinuousOn s (Icc 0 ρ) ∧ ContinuousOn θ (Icc 0 ρ) ∧
  (∀ x ∈ Icc 0 ρ,s x ∈ Icc 0 σ ∧ ‖B (s x)‖ = x ∧ |θ x| ≤ 1/10 ∧
   B (s x) = x * exp (((arg (deriv B 0) + θ x:ℝ):ℂ) * I)) ∧
  (∀ t ∈ Icc 0 σ,‖B t‖ ≤ ρ -> s ‖B t‖ = t) ∧
  (∀ z:ℂ,z ≠ 0 -> ‖z‖ ≤ σ -> |arg z| ≤ 1/20 →
   ∃ e:ℝ,|e| ≤ 1/10 ∧ B z = ‖B z‖ * exp (((arg (deriv B 0) + e:ℝ):ℂ) * I) ∧
    (‖B z‖ ≤ ρ -> (0 < z.im -> θ ‖B z‖ < e) ∧ (z.im < 0 -> e < θ ‖B z‖))):=by
 set h:=deriv B 0 with hh
 have h0m:(0:ℂ) ∈ ball (0:ℂ) r:=mem_ball_self hr
 have hH:DifferentiableOn ℂ (dslope B 0) (ball 0 r):=
  (differentiableOn_dslope (ball_mem_nhds 0 hr)).2 hB.differentiableOn
 have hBH:∀ z,B z = z * dslope B 0 z:=by
  intro z
  have:=sub_smul_dslope B 0 z
  simpa [h0] using this.symm
 have hH0:dslope B 0 0 = h:=by rw [dslope_same,hh]
 set k:ℂ -> ℂ:=fun z => dslope B 0 z / h with hk
 have hk0:k 0 = 1:=by rw [hk]; simp only [hH0]; exact div_self h1
 have hkd:DifferentiableOn ℂ k (ball 0 r):=hH.div_const h
 have hkc:ContinuousAt k 0:=(hkd.differentiableAt (ball_mem_nhds 0 hr)).continuousAt
 have hsl:∀ᶠ z in 𝓝 (0:ℂ),k z ∈ slitPlane ∧ z ∈ ball (0:ℂ) r:=by
  refine Filter.Eventually.and ?_ (ball_mem_nhds 0 hr)
  exact hkc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (by rw [hk0]; exact one_mem_slitPlane))
 obtain ⟨r1,hr1,hr1s⟩:=Metric.eventually_nhds_iff_ball.1 hsl
 set g:ℂ -> ℂ:=fun z => log (k z) with hg
 have hga:AnalyticOnNhd ℂ g (ball 0 r1):=by
  have:DifferentiableOn ℂ g (ball 0 r1):=by
   intro z hz
   exact ((hkd.differentiableAt (isOpen_ball.mem_nhds (hr1s z hz).2)).clog
    (hr1s z hz).1).differentiableWithinAt
  exact this.analyticOnNhd isOpen_ball
 have hg0:g 0 = 0:=by rw [hg]; simp [hk0]
 have hr2:(0:ℝ) < r1/2:=by positivity
 have hsub:closedBall (0:ℂ) (r1/2) ⊆ ball 0 r1:=closedBall_subset_ball (by linarith)
 obtain ⟨K,hK⟩:∃ K:ℝ,∀ x ∈ closedBall (0:ℂ) (r1/2),‖deriv g x‖ ≤ K:=
  (isCompact_closedBall (0:ℂ) (r1/2)).exists_bound_of_continuousOn
   (hga.deriv.continuousOn.mono hsub)
 have hK0:0 ≤ K:=le_trans (norm_nonneg _) (hK 0 (mem_closedBall_self hr2.le))
 have hlip:∀ z ∈ closedBall (0:ℂ) (r1/2),∀ w ∈ closedBall (0:ℂ) (r1/2),
  ‖g z - g w‖ ≤ K * ‖z - w‖:=by
  intro z hz w hw
  exact (convex_closedBall (0:ℂ) (r1/2)).norm_image_sub_le_of_norm_deriv_le
   (fun x hx => (hga x (hsub hx)).differentiableAt) hK hw hz
 set σ:ℝ:=min (min (r1/2) (r/2)) (1 / (40 * (K+1))) with hσ
 have hσ0:0 < σ:=by rw [hσ]; refine lt_min (lt_min hr2 (by positivity)) (by positivity)
 have hσ1:σ ≤ r1/2:=le_trans (min_le_left _ _) (min_le_left _ _)
 have hσr:σ < r:=lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
 have hKσ:K * σ ≤ 1/40:=by
  have:σ ≤ 1 / (40 * (K+1)):=min_le_right _ _
  calc K * σ ≤ K * (1 / (40 * (K+1))):=mul_le_mul_of_nonneg_left this hK0
   _ ≤ 1/40:=by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
 have hmemσ:∀ z:ℂ,‖z‖ ≤ σ -> z ∈ closedBall (0:ℂ) (r1/2):=by
  intro z hz
  rw [mem_closedBall_zero_iff]; linarith
 have hgsmall:∀ z:ℂ,‖z‖ ≤ σ -> ‖g z‖ ≤ 1/40:=by
  intro z hz
  have:=hlip z (hmemσ z hz) 0 (mem_closedBall_self hr2.le)
  rw [hg0,sub_zero,sub_zero] at this
  exact le_trans this (le_trans (mul_le_mul_of_nonneg_left hz hK0) hKσ)
 have hexp:∀ z:ℂ,‖z‖ ≤ σ -> Real.exp (g z).re ≤ 2 ∧ 1/2 ≤ Real.exp (g z).re:=by
  intro z hz
  have h2:|(g z).re| ≤ 1/40:=le_trans (abs_re_le_norm _) (hgsmall z hz)
  rw [abs_le] at h2
  constructor
  · have:=Real.abs_exp_sub_one_le (x:=(g z).re) (by rw [abs_le]; constructor <;> linarith)
    have h3:|(g z).re| ≤ 1/40:=by rw [abs_le]; exact h2
    rw [abs_le] at this; linarith [this.2]
  · have:=Real.add_one_le_exp (g z).re; linarith
 have hBg:∀ z:ℂ,‖z‖ ≤ σ -> B z = z * h * exp (g z):=by
  intro z hz
  have hz1:z ∈ ball (0:ℂ) r1:=hsub (hmemσ z hz)
  have hkz:k z ≠ 0:=slitPlane_ne_zero (hr1s z hz1).1
  have:exp (g z) = k z:=exp_log hkz
  rw [this,hk,hBH z]; field_simp
 have hhn:0 < ‖h‖:=norm_pos_iff.2 h1
 have hnB:∀ z:ℂ,‖z‖ ≤ σ -> ‖B z‖ = ‖h‖ * (‖z‖ * Real.exp (g z).re):=by
  intro z hz
  rw [hBg z hz,norm_mul,norm_mul,norm_exp]; ring
 set φ:ℝ -> ℝ:=fun t => t * Real.exp (g t).re with hφ
 have hnt:∀ t ∈ Icc 0 σ,‖(t:ℂ)‖ ≤ σ:=by
  intro t ht; rw [norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2
 have hgd:∀ t ∈ Icc 0 σ,HasDerivAt (fun t:ℝ => (g t).re) (deriv g t).re t:=by
  intro t ht
  have:=((hga t (hsub (hmemσ _ (hnt t ht)))).differentiableAt.hasDerivAt).comp_ofReal
  exact reCLM.hasFDerivAt.comp_hasDerivAt t this
 have hφd:∀ t ∈ Icc 0 σ,HasDerivAt φ
  (Real.exp (g t).re * (1 + t * (deriv g t).re)) t:=by
  intro t ht
  have:=(hasDerivAt_id t).mul (hgd t ht).exp
  refine this.congr_deriv ?_
  simp only [id_eq]; ring
 have hφ':∀ t ∈ Icc 0 σ,1/4 ≤ Real.exp (g t).re * (1 + t * (deriv g t).re):=by
  intro t ht
  have h2:=(hexp t (hnt t ht)).2
  have h3:|t * (deriv g t).re| ≤ 1/40:=by
   rw [abs_mul,abs_of_nonneg ht.1]
   have:|(deriv g t).re| ≤ K:=le_trans (abs_re_le_norm _) (hK _ (hmemσ _ (hnt t ht)))
   calc t * |(deriv g t).re| ≤ σ * K:=mul_le_mul ht.2 this (abs_nonneg _) hσ0.le
    _ ≤ 1/40:=by rw [mul_comm]; exact hKσ
  rw [abs_le] at h3
  calc (1:ℝ)/4 ≤ (1/2) * (1/2):=by norm_num
   _ ≤ _:=mul_le_mul h2 (by linarith) (by norm_num) (Real.exp_nonneg _)
 have hφc:ContinuousOn φ (Icc 0 σ):=fun t ht => (hφd t ht).continuousAt.continuousWithinAt
 have hmv:∀ a ∈ Icc 0 σ,∀ b ∈ Icc 0 σ,a ≤ b -> (1/4) * (b - a) ≤ φ b - φ a:=by
  intro a ha b hb hab
  refine (convex_Icc 0 σ).mul_sub_le_image_sub_of_le_deriv hφc ?_ ?_ a ha b hb hab
  · intro t ht
    exact (hφd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hφd t (interior_subset ht)).deriv]; exact hφ' t (interior_subset ht)
 have hexpand:∀ a ∈ Icc 0 σ,∀ b ∈ Icc 0 σ,|a - b| ≤ 4 * |φ a - φ b|:=by
  intro a ha b hb
  rcases le_total a b with hab | hab
  · have:=hmv a ha b hb hab
    rw [abs_sub_comm a b,abs_sub_comm (φ a),abs_of_nonneg (by linarith:(0:ℝ) ≤ b - a)]
    have h5:=le_abs_self (φ b - φ a)
    linarith
  · have:=hmv b hb a ha hab
    rw [abs_of_nonneg (by linarith:(0:ℝ) ≤ a - b)]
    have h5:=le_abs_self (φ a - φ b)
    linarith
 set ρ:=‖h‖ * φ σ with hρ
 have hφσ:0 < φ σ:=mul_pos hσ0 (Real.exp_pos _)
 have hρ0:0 < ρ:=mul_pos hhn hφσ
 have hex:∀ x:ℝ,∃ t ∈ Icc 0 σ,x ∈ Icc 0 ρ -> ‖h‖ * φ t = x:=by
  intro x
  by_cases hx:x ∈ Icc 0 ρ
  · have hmem:x / ‖h‖ ∈ Icc (φ 0) (φ σ):=by
     have e0:φ 0 = 0:=by simp [hφ]
     rw [e0]
     refine ⟨div_nonneg hx.1 hhn.le,?_⟩
     rw [div_le_iff₀ hhn,mul_comm]; exact hx.2
    obtain ⟨t,ht,e⟩:=intermediate_value_Icc hσ0.le hφc hmem
    exact ⟨t,ht,fun _ => by rw [e]; field_simp⟩
  · exact ⟨0,⟨le_rfl,hσ0.le⟩,fun h => absurd h hx⟩
 choose s hs hsx using hex
 have hsc:ContinuousOn s (Icc 0 ρ):=by
  have:LipschitzOnWith (Real.toNNReal (4 / ‖h‖)) s (Icc 0 ρ):=by
   refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
   rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,Real.dist_eq]
   refine le_trans (hexpand _ (hs x) _ (hs y)) (le_of_eq ?_)
   have e:x - y = ‖h‖ * (φ (s x) - φ (s y)):=by
    rw [mul_sub,hsx x hx,hsx y hy]
   rw [e,abs_mul,abs_of_pos hhn]; field_simp
  exact this.continuousOn
 set θ:ℝ -> ℝ:=fun x => (g (s x)).im with hθ
 have hθc:ContinuousOn θ (Icc 0 ρ):=by
  refine continuous_im.comp_continuousOn (hga.continuousOn.comp
   (continuous_ofReal.comp_continuousOn hsc) (fun x _ => ?_))
  exact hsub (hmemσ _ (hnt _ (hs x)))
 have hpolar:∀ z:ℂ,‖z‖ ≤ σ →
  B z = ‖B z‖ * exp (((arg h + (arg z + (g z).im):ℝ):ℂ) * I):=by
  intro z hz
  have e1:exp (g z) = (Real.exp (g z).re:ℂ) * exp (((g z).im:ℂ) * I):=by
   rw [ofReal_exp,<-exp_add,re_add_im]
  have e2:z * h = ((‖z‖:ℂ) * exp ((arg z:ℂ) * I)) * ((‖h‖:ℂ) * exp ((arg h:ℂ) * I)):=by
   rw [norm_mul_exp_arg_mul_I,norm_mul_exp_arg_mul_I]
  rw [hnB z hz,hBg z hz,e2]
  conv_lhs => arg 2; rw [e1]
  push_cast
  rw [add_mul,add_mul,exp_add,exp_add]
  ring
 refine ⟨σ,hσ0,hσr,ρ,hρ0,s,θ,hsc,hθc,?_,?_,?_⟩
 · intro x hx
   have hsn:=hnt _ (hs x)
   have hn:‖B (s x)‖ = x:=by
    rw [hnB _ hsn,norm_real,Real.norm_eq_abs,abs_of_nonneg (hs x).1]
    exact hsx x hx
   refine ⟨hs x,hn,?_,?_⟩
   · exact le_trans (abs_im_le_norm _) (le_trans (hgsmall _ hsn) (by norm_num))
   · have:=hpolar _ hsn
     rw [hn,arg_ofReal_of_nonneg (hs x).1,zero_add] at this
     exact this
 · intro t ht htρ
   have hn:‖B t‖ = ‖h‖ * φ t:=by
    rw [hnB _ (hnt t ht),norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
   have hx:‖B t‖ ∈ Icc 0 ρ:=⟨norm_nonneg _,htρ⟩
   have e:=hsx _ hx
   nth_rewrite 2 [hn] at e
   have e2:φ (s ‖B t‖) = φ t:=mul_left_cancel₀ hhn.ne' e
   have:=hexpand _ (hs ‖B t‖) t ht
   rw [e2,sub_self,abs_zero,mul_zero] at this
   have:=abs_nonpos_iff.1 this
   linarith
 · intro z hz0 hz harg
   have him:|(g z).im| ≤ 1/40:=le_trans (abs_im_le_norm _) (hgsmall z hz)
   refine ⟨arg z + (g z).im,?_,hpolar z hz,?_⟩
   · calc |arg z + (g z).im| ≤ |arg z| + |(g z).im|:=abs_add_le _ _
      _ ≤ 1/10:=by linarith
   intro hzρ
   have hx:‖B z‖ ∈ Icc 0 ρ:=⟨norm_nonneg _,hzρ⟩
   set x:=‖B z‖ with hxdef
   have hsn:=hnt _ (hs x)
   have hnz:‖z‖ ∈ Icc 0 σ:=⟨norm_nonneg _,hz⟩
   have hnzc:=hnt _ hnz
   have hφsx:φ (s x) = ‖z‖ * Real.exp (g z).re:=by
    exact mul_left_cancel₀ hhn.ne' ((hsx x hx).trans (hnB z hz))
   have hzz:‖z - (‖z‖:ℂ)‖ ≤ ‖z‖ * |arg z|:=by
    have e:z - (‖z‖:ℂ) = (‖z‖:ℂ) * (exp (((arg z:ℝ):ℂ) * I) - 1):=by
     rw [mul_sub,mul_one,norm_mul_exp_arg_mul_I]
    rw [e,norm_mul,norm_real,norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_comm]
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=arg z)
   have hre:|(g z).re - (g ‖z‖).re| ≤ K * (‖z‖ * |arg z|):=by
    have:=hlip z (hmemσ z hz) _ (hmemσ _ hnzc)
    rw [<-sub_re]
    exact le_trans (abs_re_le_norm _) (le_trans this (mul_le_mul_of_nonneg_left hzz hK0))
   have hsmall:K * (‖z‖ * |arg z|) ≤ 1:=by
    have:K * ‖z‖ ≤ 1/40:=le_trans (mul_le_mul_of_nonneg_left hz hK0) hKσ
    calc K * (‖z‖ * |arg z|) = (K * ‖z‖) * |arg z|:=by ring
     _ ≤ (1/40) * (1/20):=mul_le_mul this harg (abs_nonneg _) (by norm_num)
     _ ≤ 1:=by norm_num
   have hediff:|Real.exp (g z).re - Real.exp (g ‖z‖).re| ≤ 4 * (K * (‖z‖ * |arg z|)):=by
    have e:Real.exp (g z).re - Real.exp (g ‖z‖).re
     = Real.exp (g ‖z‖).re * (Real.exp ((g z).re - (g ‖z‖).re) - 1):=by
     rw [mul_sub,<-Real.exp_add]; ring_nf
    rw [e,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h3:=Real.abs_exp_sub_one_le (x:=(g z).re - (g ‖z‖).re) (le_trans hre hsmall)
    calc Real.exp (g ‖z‖).re * |Real.exp ((g z).re - (g ‖z‖).re) - 1|
     ≤ 2 * (2 * |(g z).re - (g ‖z‖).re|):=
      mul_le_mul (hexp _ hnzc).1 h3 (abs_nonneg _) (by norm_num)
     _ ≤ 4 * (K * (‖z‖ * |arg z|)):=by nlinarith [hre]
   have hsz:|s x - ‖z‖| ≤ 16 * K * ‖z‖ * (‖z‖ * |arg z|):=by
    refine le_trans (hexpand _ (hs x) _ hnz) ?_
    have e:φ (s x) - φ ‖z‖ = ‖z‖ * (Real.exp (g z).re - Real.exp (g ‖z‖).re):=by
     rw [hφsx,hφ]; ring
    rw [e,abs_mul,abs_of_nonneg (norm_nonneg z)]
    have:=mul_le_mul_of_nonneg_left hediff (norm_nonneg z)
    nlinarith [this]
   have hdiff:|(g z).im - (g (s x)).im| ≤ |arg z| / 4:=by
    have h4:=hlip z (hmemσ z hz) _ (hmemσ _ hsn)
    have h5:‖z - (s x:ℂ)‖ ≤ ‖z‖ * |arg z| + |s x - ‖z‖|:=by
     refine le_trans (norm_sub_le_norm_sub_add_norm_sub z (‖z‖:ℂ) (s x)) (add_le_add hzz ?_)
     rw [<-ofReal_sub,norm_real,Real.norm_eq_abs,abs_sub_comm]
    have hKz:K * ‖z‖ ≤ 1/40:=le_trans (mul_le_mul_of_nonneg_left hz hK0) hKσ
    have hKz0:0 ≤ K * ‖z‖:=mul_nonneg hK0 (norm_nonneg _)
    have h6:K * ‖z - (s x:ℂ)‖ ≤ (K * ‖z‖) * (1 + 16 * (K * ‖z‖)) * |arg z|:=by
     refine le_trans (mul_le_mul_of_nonneg_left (le_trans h5 (add_le_add le_rfl hsz)) hK0)
      (le_of_eq ?_)
     ring
    have h7:(K * ‖z‖) * (1 + 16 * (K * ‖z‖)) ≤ 1/4:=by nlinarith
    rw [<-sub_im]
    refine le_trans (abs_im_le_norm _) (le_trans h4 (le_trans h6 ?_))
    have:=mul_le_mul_of_nonneg_right h7 (abs_nonneg (arg z))
    linarith
   rw [abs_le] at hdiff
   constructor
   · intro hzim
     have hapos:0 < arg z:=by
      have h8:0 ≤ arg z:=arg_nonneg_iff.2 hzim.le
      rcases lt_or_eq_of_le h8 with h9 | h9
      · exact h9
      · exact absurd (arg_eq_zero_iff.1 h9.symm).2 (ne_of_gt hzim)
     rw [abs_of_pos hapos] at hdiff
     simp only [hθ]; linarith [hdiff.1]
   · intro hzim
     have haneg:arg z < 0:=arg_neg_iff.2 hzim
     rw [abs_of_neg haneg] at hdiff
     simp only [hθ]; linarith [hdiff.2]
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
def Inc (f:ℝ -> ℂ) (a b:ℝ) (v:ℂ):Prop:=
 ∃ l:ℝ -> ℂ,ContinuousOn l (Icc a b) ∧ (∀ t ∈ Icc a b,exp (l t) = f t) ∧ l b - l a = v
lemma eq_const_of_exp_eq {l1 l2:ℝ -> ℂ} {a b:ℝ} (h1:ContinuousOn l1 (Icc a b))
 (h2:ContinuousOn l2 (Icc a b)) (h:∀ t ∈ Icc a b,exp (l1 t) = exp (l2 t))
 (hab:a ≤ b):l1 b - l2 b = l1 a - l2 a:=by
 set g:ℝ -> ℝ:=fun t => (l1 t - l2 t).im / (2 * π) with hg
 have hint:∀ t ∈ Icc a b,∃ n:ℤ,l1 t - l2 t = n * (2 * π * I):=by
  intro t ht
  obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.1 (h t ht)
  exact ⟨n,by rw [hn]; ring⟩
 have hgn:∀ t ∈ Icc a b,∀ n:ℤ,l1 t - l2 t = n * (2 * π * I) -> g t = n:=by
  intro t _ n hn
  have:(l1 t - l2 t).im = n * (2 * π):=by rw [hn]; simp
  simp only [hg,this]; field_simp
 have hgc:ContinuousOn g (Icc a b):=
  (continuous_im.comp_continuousOn (h1.sub h2)).div_const _
 have hconst:g b = g a:=by
  by_contra hne
  obtain ⟨na,hna⟩:=hint a (left_mem_Icc.2 hab)
  obtain ⟨nb,hnb⟩:=hint b (right_mem_Icc.2 hab)
  have ga:=hgn a (left_mem_Icc.2 hab) na hna
  have gb:=hgn b (right_mem_Icc.2 hab) nb hnb
  have hn:na ≠ nb:=fun e => hne (by rw [ga,gb,e])
  have:∃ c ∈ Icc a b,g c = min na nb + 1/2:=by
   rcases lt_or_gt_of_ne hn with hlt | hlt
   · have hmem:((min na nb:ℤ):ℝ) + 1/2 ∈ Icc (g a) (g b):=by
      rw [min_eq_left hlt.le,ga,gb]
      have:(na:ℝ) + 1 ≤ nb:=by exact_mod_cast hlt
      constructor <;> linarith
     obtain ⟨c,hc,e⟩:=intermediate_value_Icc hab hgc hmem
     exact ⟨c,hc,by exact_mod_cast e⟩
   · have hmem:((min na nb:ℤ):ℝ) + 1/2 ∈ Icc (g b) (g a):=by
      rw [min_eq_right hlt.le,ga,gb]
      have:(nb:ℝ) + 1 ≤ na:=by exact_mod_cast hlt
      constructor <;> linarith
     obtain ⟨c,hc,e⟩:=intermediate_value_Icc' hab hgc hmem
     exact ⟨c,hc,by exact_mod_cast e⟩
  obtain ⟨c,hc,e⟩:=this
  obtain ⟨n,hn'⟩:=hint c hc
  rw [hgn c hc n hn'] at e
  have h3:(2:ℤ) * n = 2 * min na nb + 1:=by
   have:(2:ℝ) * n = 2 * (min na nb:ℤ) + 1:=by rw [e]; push_cast; ring
   exact_mod_cast this
  omega
 obtain ⟨na,hna⟩:=hint a (left_mem_Icc.2 hab)
 obtain ⟨nb,hnb⟩:=hint b (right_mem_Icc.2 hab)
 have ga:=hgn a (left_mem_Icc.2 hab) na hna
 have gb:=hgn b (right_mem_Icc.2 hab) nb hnb
 have:na = nb:=by
  have:(na:ℝ) = nb:=by rw [<-ga,<-gb,hconst]
  exact_mod_cast this
 rw [hna,hnb,this]
lemma Inc.unique {f:ℝ -> ℂ} {a b:ℝ} {v w:ℂ} (hab:a ≤ b) (h:Inc f a b v)
 (h':Inc f a b w):v = w:=by
 obtain ⟨l1,c1,e1,d1⟩:=h
 obtain ⟨l2,c2,e2,d2⟩:=h'
 have:=eq_const_of_exp_eq c1 c2 (fun t ht => by rw [e1 t ht,e2 t ht]) hab
 linear_combination -d1 + d2 + this
lemma Inc.congr {f g:ℝ -> ℂ} {a b:ℝ} {v:ℂ} (h:Inc f a b v) (e:∀ t ∈ Icc a b,f t = g t) :
 Inc g a b v:=by
 obtain ⟨l,c,el,d⟩:=h
 exact ⟨l,c,fun t ht => by rw [el t ht,e t ht],d⟩
lemma Inc.mul {f g:ℝ -> ℂ} {a b:ℝ} {v w:ℂ} (h:Inc f a b v) (h':Inc g a b w) :
 Inc (fun t => f t * g t) a b (v + w):=by
 obtain ⟨l1,c1,e1,d1⟩:=h
 obtain ⟨l2,c2,e2,d2⟩:=h'
 refine ⟨fun t => l1 t + l2 t,c1.add c2,fun t ht => ?_,?_⟩
 · rw [exp_add,e1 t ht,e2 t ht]
 · linear_combination d1 + d2
lemma Inc.trans {f:ℝ -> ℂ} {a b c:ℝ} {v w:ℂ} (hab:a ≤ b) (hbc:b ≤ c) (h:Inc f a b v)
 (h':Inc f b c w):Inc f a c (v + w):=by
 obtain ⟨l1,c1,e1,d1⟩:=h
 obtain ⟨l2,c2,e2,d2⟩:=h'
 set l:ℝ -> ℂ:=fun t => if t ≤ b then l1 t else l2 t + (l1 b - l2 b) with hl
 have hexp:exp (l1 b - l2 b) = 1:=by
  rw [exp_sub,e1 b (right_mem_Icc.2 hab),e2 b (left_mem_Icc.2 hbc),div_self]
  rw [<-e2 b (left_mem_Icc.2 hbc)]; exact exp_ne_zero _
 have hl1:EqOn l l1 (Icc a b):=fun t ht => by simp only [hl,if_pos ht.2]
 have hl2:EqOn l (fun t => l2 t + (l1 b - l2 b)) (Icc b c):=by
  intro t ht
  by_cases htb:t ≤ b
  · have:t = b:=le_antisymm htb ht.1
    subst this; simp only [hl,if_pos le_rfl]; ring
  · simp only [hl,if_neg htb]
 refine ⟨l,?_,?_,?_⟩
 · rw [<-Icc_union_Icc_eq_Icc hab hbc]
   exact (c1.congr hl1).union_of_isClosed ((c2.add continuousOn_const).congr hl2) isClosed_Icc
    isClosed_Icc
 · intro t ht
   rcases le_total t b with htb | htb
   · rw [hl1 ⟨ht.1,htb⟩,e1 t ⟨ht.1,htb⟩]
   · rw [hl2 ⟨htb,ht.2⟩,exp_add,hexp,mul_one,e2 t ⟨htb,ht.2⟩]
 · rw [hl2 (right_mem_Icc.2 hbc),hl1 (left_mem_Icc.2 hab)]
   linear_combination d1 + d2
lemma Inc.exists {f:ℝ -> ℂ} {a b:ℝ} (hab:a ≤ b) (hf:ContinuousOn f (Icc a b))
 (h0:∀ t ∈ Icc a b,f t ≠ 0):∃ v,Inc f a b v:=by
 have:Fact (a ≤ b):=⟨hab⟩
 have:SimplyConnectedSpace (Icc a b):=by
  have:=(convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  infer_instance
 have:LocallyPathConnectedSpace (Icc a b):=(convex_Icc a b).locallyPathConnectedSpace
 set F:C(Icc a b,{z:ℂ // z ≠ 0}):=
  ⟨fun t => ⟨f t,h0 t t.2⟩,(hf.comp_continuous continuous_subtype_val (fun t => t.2)).subtype_mk _⟩
  with hF
 set x0:Icc a b:=⟨a,left_mem_Icc.2 hab⟩ with hx0
 have he:(⟨exp (log (f a)),exp_ne_zero _⟩:{z:ℂ // z ≠ 0}) = F x0:=by
  exact Subtype.ext (exp_log (h0 a (left_mem_Icc.2 hab)))
 obtain ⟨G,⟨_,hG⟩,_⟩:=Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F x0
  (log (f a)) he
 refine ⟨_,fun t => G (projIcc a b hab t),(G.continuous.comp continuous_projIcc).continuousOn,
  fun t ht => ?_,rfl⟩
 have:=congrFun hG (projIcc a b hab t)
 have e:=congrArg Subtype.val this
 simpa [hF,projIcc_of_mem hab ht] using e
lemma Inc.homotopy {H:ℝ -> ℝ -> ℂ} {a b:ℝ} {v:ℂ} (hab:a ≤ b)
 (hH:ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ Icc a b))
 (h0:∀ x ∈ Icc (0:ℝ) 1,∀ t ∈ Icc a b,H x t ≠ 0)
 (hloop:∀ x ∈ Icc (0:ℝ) 1,H x a = H x b) (h:Inc (H 0) a b v):Inc (H 1) a b v:=by
 set S:Set (ℝ × ℝ):=Icc (0:ℝ) 1 ×ˢ Icc a b with hS
 have hSc:Convex ℝ S:=(convex_Icc _ _).prod (convex_Icc _ _)
 have hSn:S.Nonempty:=(nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 hab)
 have:SimplyConnectedSpace S:=by
  have:=hSc.contractibleSpace hSn
  infer_instance
 have:LocallyPathConnectedSpace S:=hSc.locallyPathConnectedSpace
 have hmem:((0:ℝ),a) ∈ S:=⟨left_mem_Icc.2 zero_le_one,left_mem_Icc.2 hab⟩
 set F:C(S,{z:ℂ // z ≠ 0}):=
  ⟨fun p => ⟨H p.1.1 p.1.2,h0 _ p.2.1 _ p.2.2⟩,
   (hH.comp_continuous continuous_subtype_val (fun p => p.2)).subtype_mk _⟩ with hF
 set x0:S:=⟨(0,a),hmem⟩ with hx0
 have he:(⟨exp (log (H 0 a)),exp_ne_zero _⟩:{z:ℂ // z ≠ 0}) = F x0:=by
  exact Subtype.ext (exp_log (h0 0 hmem.1 a hmem.2))
 obtain ⟨G,⟨_,hG⟩,_⟩:=Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F x0
  (log (H 0 a)) he
 set G':ℝ × ℝ -> ℂ:=fun p => G (if hp:p ∈ S then ⟨p,hp⟩ else x0) with hG'
 have hG'c:ContinuousOn G' S:=by
  rw [continuousOn_iff_continuous_domRestrict]
  have:S.domRestrict G' = G:=by
   funext p; simp [hG',Set.domRestrict_apply,p.2]
  rw [this]; exact G.continuous
 have hG'e:∀ p ∈ S,exp (G' p) = H p.1 p.2:=by
  intro p hp
  have:=congrArg Subtype.val (congrFun hG ⟨p,hp⟩)
  simp only [hG',dif_pos hp]
  exact this
 have hsl:∀ x ∈ Icc (0:ℝ) 1,ContinuousOn (fun t => G' (x,t)) (Icc a b):=fun x hx =>
  hG'c.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx,ht⟩)
 have htl:∀ t ∈ Icc a b,ContinuousOn (fun x => G' (x,t)) (Icc 0 1):=fun t ht =>
  hG'c.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx,ht⟩)
 have hinc:∀ x ∈ Icc (0:ℝ) 1,Inc (H x) a b (G' (x,b) - G' (x,a)):=fun x hx =>
  ⟨fun t => G' (x,t),hsl x hx,fun t ht => hG'e (x,t) ⟨hx,ht⟩,rfl⟩
 have key:(G' (1,b) - G' (1,a)) - (0:ℂ) = (G' (0,b) - G' (0,a)) - 0:=by
  have:=eq_const_of_exp_eq (l1:=fun x => G' (x,b) - G' (x,a)) (l2:=fun _ => 0)
   (a:=0) (b:=1) ((htl b (right_mem_Icc.2 hab)).sub (htl a (left_mem_Icc.2 hab)))
   continuousOn_const (fun x hx => by
    rw [exp_sub,hG'e _ ⟨hx,right_mem_Icc.2 hab⟩,hG'e _ ⟨hx,left_mem_Icc.2 hab⟩,
     hloop x hx,exp_zero,div_self (h0 x hx b (right_mem_Icc.2 hab))]) zero_le_one
  exact this
 rw [sub_zero,sub_zero] at key
 have h00:=(hinc 0 (left_mem_Icc.2 zero_le_one)).unique hab h
 rw [<-h00,<-key]
 exact hinc 1 (right_mem_Icc.2 zero_le_one)
lemma Inc.of_exp {g:ℝ -> ℂ} {a b:ℝ} (hg:ContinuousOn g (Icc a b)) :
 Inc (fun t => exp (g t)) a b (g b - g a):=⟨g,hg,fun _ _ => rfl,rfl⟩
lemma Inc.const {c:ℂ} (hc:c ≠ 0) (a b:ℝ):Inc (fun _ => c) a b 0:=
 ⟨fun _ => log c,continuousOn_const,fun _ _ => exp_log hc,sub_self _⟩
lemma Inc.reverse {f:ℝ -> ℂ} {a b:ℝ} {v:ℂ} (hab:a ≤ b) (h:Inc f a b v) :
 Inc (fun t => f (a + b - t)) a b (-v):=by
 obtain ⟨l,c,e,d⟩:=h
 have hm:MapsTo (fun t => a + b - t) (Icc a b) (Icc a b):=fun t ht =>
  ⟨by linarith [ht.2],by linarith [ht.1]⟩
 refine ⟨fun t => l (a + b - t),c.comp (continuousOn_const.sub continuousOn_id) hm,
  fun t ht => e _ (hm ht),?_⟩
 simp only [show a + b - b = a by ring,show a + b - a = b by ring]
 linear_combination -d
lemma Inc.affine {f:ℝ -> ℂ} {m c a b:ℝ} {v:ℂ} (hm:0 ≤ m)
 (h:Inc f (m * a + c) (m * b + c) v):Inc (fun t => f (m * t + c)) a b v:=by
 obtain ⟨l,cl,e,d⟩:=h
 have hmt:MapsTo (fun t => m * t + c) (Icc a b) (Icc (m * a + c) (m * b + c)):=by
  intro t ht
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ht.1 hm],
   by nlinarith [mul_le_mul_of_nonneg_left ht.2 hm]⟩
 exact ⟨fun t => l (m * t + c),cl.comp (by fun_prop) hmt,fun t ht => e _ (hmt ht),d⟩
lemma Inc.zero_of_near {f:ℝ -> ℂ} {a b:ℝ} {c:ℂ} (hc:c ≠ 0)
 (hf:ContinuousOn f (Icc a b)) (hn:∀ t ∈ Icc a b,‖f t - c‖ < ‖c‖) (hl:f a = f b) :
 Inc f a b 0:=by
 have hs:∀ t ∈ Icc a b,f t / c ∈ slitPlane:=by
  intro t ht
  refine ball_one_subset_slitPlane ?_
  rw [mem_ball,dist_eq_norm,div_sub_one hc,norm_div,div_lt_one (norm_pos_iff.2 hc)]
  exact hn t ht
 refine ⟨fun t => log c + log (f t / c),
  continuousOn_const.add ((hf.div_const c).clog hs),fun t ht => ?_,?_⟩
 · rw [exp_add,exp_log hc,exp_log (slitPlane_ne_zero (hs t ht))]; field_simp
 · simp only [hl,sub_self]
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
structure Corner where
 q:ℂ
 r:ℝ
 lo:ℝ -> ℝ
 hi:ℝ -> ℝ
 hr:0 < r
 clo:ContinuousOn lo (Icc 0 r)
 chi:ContinuousOn hi (Icc 0 r)
 lt:∀ x ∈ Ioo 0 r,lo x < hi x
 wide:∀ x ∈ Ioo 0 r,hi x < lo x + 2 * π
namespace Corner
variable (C:Corner)
noncomputable def pt (x φ:ℝ):ℂ:=C.q + (x:ℂ) * exp ((φ:ℂ) * I)
noncomputable def wedge:Set ℂ:={z | ∃ x φ:ℝ,x ∈ Ioo 0 C.r ∧ φ ∈ Ioo (C.lo x) (C.hi x) ∧ z = C.pt x φ}
noncomputable def mid (x:ℝ):ℝ:=(C.lo x + C.hi x) / 2
noncomputable def ang (z:ℂ):ℝ:=
 C.mid ‖z - C.q‖ + arg ((z - C.q) * exp (-((C.mid ‖z - C.q‖:ℝ):ℂ) * I))
lemma norm_pt {x:ℝ} (hx:0 ≤ x) (φ:ℝ):‖C.pt x φ - C.q‖ = x:=by
 rw [pt,add_sub_cancel_left,norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,
  Real.norm_eq_abs,abs_of_nonneg hx]
lemma ang_pt {x φ:ℝ} (hx:x ∈ Ioo 0 C.r) (hφ:φ ∈ Icc (C.lo x) (C.hi x)) :
 C.ang (C.pt x φ) = φ:=by
 have hw:=C.wide x hx
 unfold ang
 rw [C.norm_pt hx.1.le]
 have e:(C.pt x φ - C.q) * exp (-((C.mid x:ℝ):ℂ) * I)
  = (x:ℂ) * exp (((φ - C.mid x:ℝ):ℂ) * I):=by
  rw [pt,add_sub_cancel_left,mul_assoc,<-exp_add]; push_cast; ring_nf
 rw [e,arg_real_mul _ hx.1,arg_exp_mul_I]
 have h1:φ - C.mid x ∈ Ioc (-π) (-π + 2 * π):=by
  unfold mid; constructor <;> linarith [hφ.1,hφ.2]
 rw [(toIocMod_eq_self Real.two_pi_pos).2 h1]; ring
lemma pt_ang {z:ℂ}:C.pt ‖z - C.q‖ (C.ang z) = z:=by
 unfold pt ang
 set m:=C.mid ‖z - C.q‖
 set w:=(z - C.q) * exp (-((m:ℝ):ℂ) * I) with hw
 have hwn:‖w‖ = ‖z - C.q‖:=by
  rw [hw,norm_mul,<-ofReal_neg,norm_exp_ofReal_mul_I,mul_one]
 have e:(‖z - C.q‖:ℂ) * exp (((m + arg w:ℝ):ℂ) * I) = z - C.q:=by
  have:(‖w‖:ℂ) * exp ((arg w:ℂ) * I) = w:=norm_mul_exp_arg_mul_I w
  rw [hwn] at this
  push_cast
  rw [add_mul,exp_add,mul_left_comm,this,hw,mul_left_comm,<-exp_add]
  ring_nf
  rw [exp_zero]; ring
 rw [e]; ring
lemma mem_wedge {z:ℂ}:z ∈ C.wedge ↔ ‖z - C.q‖ ∈ Ioo 0 C.r ∧
 C.ang z ∈ Ioo (C.lo ‖z - C.q‖) (C.hi ‖z - C.q‖):=by
 constructor
 · rintro ⟨x,φ,hx,hφ,rfl⟩
   rw [C.norm_pt hx.1.le,C.ang_pt hx (Ioo_subset_Icc_self hφ)]
   exact ⟨hx,hφ⟩
 · rintro ⟨h1,h2⟩
   exact ⟨_,_,h1,h2,C.pt_ang.symm⟩
lemma q_notMem:C.q ∉ C.wedge:=by
 intro h
 have:=(C.mem_wedge.1 h).1.1
 simp at this
lemma lateral_notMem {x:ℝ} (hx:x ∈ Ioo 0 C.r) {φ:ℝ} (hφ:φ = C.lo x ∨ φ = C.hi x) :
 C.pt x φ ∉ C.wedge:=by
 intro h
 have h2:=(C.mem_wedge.1 h).2
 rw [C.norm_pt hx.1.le] at h2
 have h3:φ ∈ Icc (C.lo x) (C.hi x):=by
  have:=C.lt x hx
  rcases hφ with rfl | rfl
  · exact ⟨le_rfl,this.le⟩
  · exact ⟨this.le,le_rfl⟩
 rw [C.ang_pt hx h3] at h2
 rcases hφ with rfl | rfl
 · exact lt_irrefl _ h2.1
 · exact lt_irrefl _ h2.2
lemma wedge_eq_image:C.wedge = (fun p:ℝ × ℝ => C.pt p.1 (C.lo p.1 + p.2 * (C.hi p.1 - C.lo p.1)))
 '' (Ioo 0 C.r ×ˢ Ioo 0 1):=by
 ext z
 constructor
 · rintro ⟨x,φ,hx,hφ,rfl⟩
   have hd:0 < C.hi x - C.lo x:=by linarith [C.lt x hx]
   refine ⟨(x,(φ - C.lo x) / (C.hi x - C.lo x)),⟨hx,div_pos (by linarith [hφ.1]) hd,
    (div_lt_one hd).2 (by linarith [hφ.2])⟩,?_⟩
   simp only
   congr 1
   field_simp
   ring
 · rintro ⟨⟨x,m⟩,⟨hx,hm⟩,rfl⟩
   have hd:0 < C.hi x - C.lo x:=by linarith [C.lt x hx]
   refine ⟨x,_,hx,⟨?_,?_⟩,rfl⟩
   · have:=mul_pos hm.1 hd; simp only; linarith
   · have:=mul_lt_mul_of_pos_right hm.2 hd; simp only; linarith
lemma isPreconnected_wedge:IsPreconnected C.wedge:=by
 rw [C.wedge_eq_image]
 refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ?_
 have h1:ContinuousOn (fun p:ℝ × ℝ => C.lo p.1) (Ioo 0 C.r ×ˢ Ioo 0 1):=
  C.clo.comp continuousOn_fst (fun p hp => Ioo_subset_Icc_self hp.1)
 have h2:ContinuousOn (fun p:ℝ × ℝ => C.hi p.1) (Ioo 0 C.r ×ˢ Ioo 0 1):=
  C.chi.comp continuousOn_fst (fun p hp => Ioo_subset_Icc_self hp.1)
 unfold pt
 refine continuousOn_const.add ((continuous_ofReal.comp_continuousOn continuousOn_fst).mul ?_)
 refine continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const)
 exact continuous_ofReal.comp_continuousOn (h1.add (continuousOn_snd.mul (h2.sub h1)))
lemma continuousAt_mid {x:ℝ} (hx:x ∈ Ioo 0 C.r):ContinuousAt C.mid x:=by
 have h:Icc 0 C.r ∈ 𝓝 x:=Icc_mem_nhds hx.1 hx.2
 exact ((C.clo.continuousAt h).add (C.chi.continuousAt h)).div_const 2
lemma continuousAt_ang {z:ℂ} (hz:z ∈ C.wedge):ContinuousAt C.ang z:=by
 obtain ⟨h1,h2⟩:=C.mem_wedge.1 hz
 have hn:ContinuousAt (fun z => ‖z - C.q‖) z:=(continuousAt_id.sub continuousAt_const).norm
 have hm:ContinuousAt (fun z => C.mid ‖z - C.q‖) z:=
  ContinuousAt.comp (g:=C.mid) (C.continuousAt_mid h1) hn
 have hw:ContinuousAt (fun z => (z - C.q) * exp (-((C.mid ‖z - C.q‖:ℝ):ℂ) * I)) z:=by
  refine (continuousAt_id.sub continuousAt_const).mul ?_
  exact continuous_exp.continuousAt.comp
   (((continuous_ofReal.continuousAt.comp hm).neg).mul continuousAt_const)
 unfold ang
 refine hm.add ((continuousAt_arg ?_).comp hw)
 have hsl:∀ w:ℂ,w ≠ 0 -> |arg w| < π -> w ∈ slitPlane:=by
  intro w hw0 ha
  exact mem_slitPlane_iff_arg.2 ⟨(abs_lt.1 ha).2.ne,hw0⟩
 apply hsl
 · refine mul_ne_zero ?_ (exp_ne_zero _)
   exact norm_pos_iff.1 h1.1
 · have e:arg ((z - C.q) * exp (-((C.mid ‖z - C.q‖:ℝ):ℂ) * I))
    = C.ang z - C.mid ‖z - C.q‖:=by unfold ang; ring
   rw [e,abs_lt]
   have:=C.wide _ h1
   unfold mid; constructor <;> linarith [h2.1,h2.2]
lemma isOpen_wedge:IsOpen C.wedge:=by
 rw [isOpen_iff_mem_nhds]
 intro z hz
 obtain ⟨h1,h2⟩:=C.mem_wedge.1 hz
 have hn:ContinuousAt (fun z => ‖z - C.q‖) z:=(continuousAt_id.sub continuousAt_const).norm
 have e1:∀ᶠ w in 𝓝 z,‖w - C.q‖ ∈ Ioo 0 C.r:=hn.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)
 have hIcc:Icc 0 C.r ∈ 𝓝 ‖z - C.q‖:=Icc_mem_nhds h1.1 h1.2
 have hlo:ContinuousAt (fun w => C.lo ‖w - C.q‖) z:=
  ContinuousAt.comp (g:=C.lo) (C.clo.continuousAt hIcc) hn
 have hhi:ContinuousAt (fun w => C.hi ‖w - C.q‖) z:=
  ContinuousAt.comp (g:=C.hi) (C.chi.continuousAt hIcc) hn
 have e2:∀ᶠ w in 𝓝 z,C.lo ‖w - C.q‖ < C.ang w:=
  hlo.eventually_lt (C.continuousAt_ang hz) h2.1
 have e3:∀ᶠ w in 𝓝 z,C.ang w < C.hi ‖w - C.q‖:=
  (C.continuousAt_ang hz).eventually_lt hhi h2.2
 filter_upwards [e1,e2,e3] with w a b c
 exact C.mem_wedge.2 ⟨a,b,c⟩
lemma wedge_nonempty:C.wedge.Nonempty:=by
 have hx:C.r/2 ∈ Ioo 0 C.r:=⟨by linarith [C.hr],by linarith [C.hr]⟩
 have:=C.lt _ hx
 exact ⟨_,_,C.mid (C.r/2),hx,⟨by unfold mid; linarith,by unfold mid; linarith⟩,rfl⟩
end Corner
def Chart (R:Set ℂ) (B:ℂ -> ℂ) (x:ℝ):Prop:=
 ∃ r > 0,AnalyticOnNhd ℂ B (ball (x:ℂ) r) ∧ InjOn B (ball (x:ℂ) r) ∧
  (∀ z ∈ ball (x:ℂ) r,0 < z.im -> B z ∈ R) ∧
  (∀ s:ℝ,(s:ℂ) ∈ ball (x:ℂ) r -> B s ∉ R) ∧
  ∃ η > 0,R ∩ ball (B x) η ⊆ B '' (ball (x:ℂ) r ∩ {z | 0 < z.im})
structure Region where
 R:Set ℂ
 opn:IsOpen R
 conn:IsPreconnected R
 sub:R ⊆ ball 0 1
 z0:ℂ
 hz0:z0 ∈ R
 Γ:ℝ -> ℂ
 cont:ContinuousOn Γ (Icc 0 3)
 loop:Γ 0 = Γ 3
 cl:closure R = R ∪ Γ '' Icc 0 3
 notin:∀ τ ∈ Icc (0:ℝ) 3,Γ τ ∉ R
 inj:InjOn Γ (Ico 0 3)
 logc:∀ g:ℂ -> ℂ,ContinuousOn g (closure R) -> (∀ z ∈ closure R,g z ≠ 0) →
  ∃ l:ℂ -> ℂ,ContinuousOn l (closure R) ∧ ∀ z ∈ closure R,exp (l z) = g z
 logs:∀ g:ℂ -> ℂ,ContinuousOn g R -> (∀ z ∈ R,g z ≠ 0) →
  ∃ l:ℂ -> ℂ,ContinuousOn l R ∧ ∀ z ∈ R,exp (l z) = g z
 corner:∀ k ∈ ({0,1,2}:Set ℝ),∃ C:Corner,C.q = Γ k ∧ R ∩ ball C.q C.r = C.wedge
 chart:∀ τ ∈ Ioo (0:ℝ) 1 ∪ Ioo 1 2 ∪ Ioo 2 3,∃ (B:ℂ -> ℂ) (x k:ℝ),Chart R B x ∧ 0 < k ∧
  ∀ᶠ s:ℝ in 𝓝 x,Γ (τ + k * (s - x)) = B s
 wind:Inc (fun τ => Γ τ - z0) 0 3 (2 * π * I)
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
structure Arcs where
 A:Fin 6 -> ℂ -> ℂ
 δ:ℝ
 hδ:0 < δ
 an:∀ i,AnalyticOnNhd ℂ (A i) (thickening δ I01)
 inj:∀ i,InjOn (A i) (thickening δ I01)
 der:∀ i,∀ z ∈ thickening δ I01,deriv (A i) z ≠ 0
 zero:∀ i,A i 0 = 0
 one:∀ i,‖A i 1‖ = 1
 lt:∀ i,∀ t ∈ Ioo (0:ℝ) 1,‖A i t‖ < 1
 disj:∀ i j,i ≠ j -> ∀ s ∈ Ioc (0:ℝ) 1,∀ t ∈ Ioc (0:ℝ) 1,A i s ≠ A j t
 tan:∀ i,∃ c:ℝ,0 < c ∧ deriv (A i) 0 = c * dir i
noncomputable def ang6 (i:Fin 6):ℝ:=(i.val:ℝ) * π / 3
lemma dir_eq (i:Fin 6):dir i = exp ((ang6 i:ℂ) * I):=rfl
namespace Arcs
variable (P:Arcs)
lemma mem_thick {z:ℂ} {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) (h:dist z t < P.δ) :
 z ∈ thickening P.δ I01:=mem_thickening_iff.2 ⟨t,mem_I01 ht,h⟩
lemma real_mem {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):(t:ℂ) ∈ thickening P.δ I01:=
 P.mem_thick ht (by simpa using P.hδ)
lemma inj_real {i:Fin 6} {s t:ℝ} (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1)
 (h:P.A i s = P.A i t):s = t:=by
 exact_mod_cast P.inj i (P.real_mem hs) (P.real_mem ht) h
lemma contReal (i:Fin 6):ContinuousOn (fun t:ℝ => P.A i t) (Icc 0 1):=fun t ht =>
 ((P.an i _ (P.real_mem ht)).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
lemma lt_one {i:Fin 6} {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1):‖P.A i t‖ < 1:=by
 rcases eq_or_lt_of_le ht.1 with h | h
 · rw [<-h,ofReal_zero,P.zero,norm_zero]; exact one_pos
 · exact P.lt i t ⟨h,ht.2⟩
lemma le_one {i:Fin 6} {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):‖P.A i t‖ ≤ 1:=by
 rcases eq_or_lt_of_le ht.2 with h | h
 · rw [h,ofReal_one,P.one]
 · exact (P.lt_one ⟨ht.1,h⟩).le
lemma ne_of {i j:Fin 6} (hij:i ≠ j) {s t:ℝ} (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1)
 (h:P.A i s = P.A j t):s = 0 ∧ t = 0:=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 rcases eq_or_lt_of_le hs.1 with h1 | h1
 · refine ⟨h1.symm,(P.inj_real (i:=j) z0 ht ?_).symm⟩
   rw [ofReal_zero,P.zero,<-h,<-h1,ofReal_zero,P.zero]
 · rcases eq_or_lt_of_le ht.1 with h2 | h2
   · refine ⟨P.inj_real (i:=i) hs z0 ?_,h2.symm⟩
     rw [ofReal_zero,P.zero,h,<-h2,ofReal_zero,P.zero]
   · exact absurd h (P.disj i j hij s ⟨h1,hs.2⟩ t ⟨h2,ht.2⟩)
lemma norm_dir_comb {i j:Fin 6} (hij:i ≠ j) {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) :
 (a + b)/2 ≤ ‖(a:ℂ) * dir i - b * dir j‖:=by
 have hcos:Real.cos (ang6 i - ang6 j) ≤ 1/2:=by
  have h6:Real.cos (π/3) = 1/2:=Real.cos_pi_div_three
  have key:∀ n:ℕ,1 ≤ n -> n ≤ 5 -> Real.cos (n * π / 3) ≤ 1/2:=by
   intro n h1 h5
   have hp:=Real.pi_pos
   rw [<-h6]
   rcases le_or_gt n 3 with h | h
   · have c1:(1:ℝ) ≤ n:=by exact_mod_cast h1
     have c3:(n:ℝ) ≤ 3:=by exact_mod_cast h
     exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
   · have c1:(4:ℝ) ≤ n:=by exact_mod_cast h
     have c3:(n:ℝ) ≤ 5:=by exact_mod_cast h5
     rw [<-Real.cos_two_pi_sub (n * π / 3)]
     exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  have hv:i.val ≠ j.val:=fun e => hij (Fin.ext e)
  have hi:=i.isLt
  have hj:=j.isLt
  rcases lt_or_gt_of_ne hv with h | h
  · have:=key (j.val - i.val) (by omega) (by omega)
    rw [<-Real.cos_neg]
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    unfold ang6; rw [Nat.cast_sub h.le]; ring
  · have:=key (i.val - j.val) (by omega) (by omega)
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    unfold ang6; rw [Nat.cast_sub h.le]; ring
 have hsq:‖(a:ℂ) * dir i - b * dir j‖^2
  = a^2 + b^2 - 2*a*b*Real.cos (ang6 i - ang6 j):=by
  rw [Complex.sq_norm,dir_eq,dir_eq,exp_mul_I,exp_mul_I,Real.cos_sub]
  simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,
   cos_ofReal_re,cos_ofReal_im,sin_ofReal_re,sin_ofReal_im,I_re,I_im]
  have h1:=Real.sin_sq_add_cos_sq (ang6 i)
  have h2:=Real.sin_sq_add_cos_sq (ang6 j)
  linear_combination a^2 * h1 + b^2 * h2
 have:((a + b)/2)^2 ≤ ‖(a:ℂ) * dir i - b * dir j‖^2:=by
  rw [hsq]
  nlinarith [mul_le_mul_of_nonneg_left hcos (mul_nonneg ha hb),sq_nonneg (a - b)]
 exact le_of_sq_le_sq this (norm_nonneg _)
lemma sep_pair {i j:Fin 6} (hij:i ≠ j):∃ c > 0,∀ s ∈ Icc (0:ℝ) 1,∀ t ∈ Icc (0:ℝ) 1,
 c * (s + t) ≤ ‖P.A i s - P.A j t‖:=by
 obtain ⟨ci,hci,di⟩:=P.tan i
 obtain ⟨cj,hcj,dj⟩:=P.tan j
 set m:=min ci cj with hm
 have hm0:0 < m:=lt_min hci hcj
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have near:∀ k:Fin 6,∀ c:ℝ,deriv (P.A k) 0 = c * dir k →
  ∀ᶠ s:ℝ in 𝓝 0,‖P.A k s - (c * s:ℝ) * dir k‖ ≤ m/4 * |s|:=by
  intro k c hc
  have h1:HasDerivAt (P.A k) (c * dir k) ((0:ℝ):ℂ):=by
   rw [<-hc,ofReal_zero]
   have:=(P.an k _ (P.real_mem z0)).differentiableAt.hasDerivAt
   rwa [ofReal_zero] at this
  have h2:=h1.comp_ofReal.isLittleO.def (show 0 < m/4 by positivity)
  filter_upwards [h2] with s hs
  rw [ofReal_zero,P.zero,sub_zero,sub_zero,Real.norm_eq_abs] at hs
  refine le_trans (le_of_eq (congrArg _ ?_)) hs
  rw [real_smul]; push_cast; ring
 obtain ⟨η,hη,hη'⟩:=Metric.eventually_nhds_iff.1 ((near i ci di).and (near j cj dj))
 have small:∀ s ∈ Icc (0:ℝ) 1,∀ t ∈ Icc (0:ℝ) 1,s + t < η →
  m/4 * (s + t) ≤ ‖P.A i s - P.A j t‖:=by
  intro s hs t ht hst
  have es:=(hη' (y:=s) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; linarith [ht.1])).1
  have et:=(hη' (y:=t) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith [hs.1])).2
  rw [abs_of_nonneg hs.1] at es
  rw [abs_of_nonneg ht.1] at et
  have h3:=norm_dir_comb hij (mul_nonneg hci.le hs.1) (mul_nonneg hcj.le ht.1)
  have h4:m * (s + t) ≤ ci * s + cj * t:=by
   rw [mul_add]
   exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1)
  have h5:‖((ci * s:ℝ):ℂ) * dir i - ((cj * t:ℝ):ℂ) * dir j‖
   ≤ ‖P.A i s - P.A j t‖ + m/4 * s + m/4 * t:=by
   have e:((ci * s:ℝ):ℂ) * dir i - ((cj * t:ℝ):ℂ) * dir j
    = (P.A i s - P.A j t) - (P.A i s - ((ci * s:ℝ):ℂ) * dir i)
     + (P.A j t - ((cj * t:ℝ):ℂ) * dir j):=by ring
   rw [e]
   exact le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_sub_le _ _)
    (add_le_add le_rfl es)) et)
  nlinarith [h3,h4,h5]
 set S:Set (ℝ × ℝ):=(Icc 0 1 ×ˢ Icc 0 1) ∩ {p | η ≤ p.1 + p.2} with hS
 have hSc:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).inter_right
  (isClosed_le continuous_const (continuous_fst.add continuous_snd))
 have hfc:ContinuousOn (fun p:ℝ × ℝ => ‖P.A i p.1 - P.A j p.2‖) S:=by
  refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
  · exact (P.contReal i).comp continuousOn_fst (fun p hp => hp.1.1)
  · exact (P.contReal j).comp continuousOn_snd (fun p hp => hp.1.2)
 have far:∃ μ > 0,∀ p ∈ S,μ ≤ ‖P.A i p.1 - P.A j p.2‖:=by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1,one_pos,fun p hp => by rw [h] at hp; exact hp.elim⟩
  · obtain ⟨p0,hp0,hmin⟩:=hSc.exists_isMinOn h hfc
    refine ⟨_,norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_),fun p hp => hmin hp⟩
    obtain ⟨e1,e2⟩:=P.ne_of hij hp0.1.1 hp0.1.2 e
    have:=hp0.2
    rw [mem_setOf_eq,e1,e2] at this; linarith
 obtain ⟨μ,hμ,hμ'⟩:=far
 refine ⟨min (m/4) (μ/2),lt_min (by positivity) (by positivity),fun s hs t ht => ?_⟩
 have hst:0 ≤ s + t:=by linarith [hs.1,ht.1]
 rcases lt_or_ge (s + t) η with h | h
 · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hst) (small s hs t ht h)
 · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hst) ?_
   refine le_trans ?_ (hμ' (s,t) ⟨⟨hs,ht⟩,h⟩)
   have:s + t ≤ 2:=by linarith [hs.2,ht.2]
   nlinarith
lemma sep_ex:∃ c > 0,∀ i j,i ≠ j -> ∀ s ∈ Icc (0:ℝ) 1,∀ t ∈ Icc (0:ℝ) 1,
 c * (s + t) ≤ ‖P.A i s - P.A j t‖:=by
 have h:∀ p:{p:Fin 6 × Fin 6 // p.1 ≠ p.2},∃ c > 0,∀ s ∈ Icc (0:ℝ) 1,
  ∀ t ∈ Icc (0:ℝ) 1,c * (s + t) ≤ ‖P.A p.1.1 s - P.A p.1.2 t‖:=fun p => P.sep_pair p.2
 choose c hc hc' using h
 have:Nonempty {p:Fin 6 × Fin 6 // p.1 ≠ p.2}:=⟨⟨(0,1),by decide⟩⟩
 obtain ⟨p0,hp0⟩:=Finite.exists_min c
 refine ⟨c p0,hc p0,fun i j hij s hs t ht => ?_⟩
 refine le_trans (mul_le_mul_of_nonneg_right (hp0 ⟨(i,j),hij⟩) ?_) (hc' ⟨(i,j),hij⟩ s hs t ht)
 linarith [hs.1,ht.1]
lemma lip_ex:∃ L:ℝ,1 ≤ L ∧ ∀ i,∀ z ∈ cthickening (P.δ/2) I01,
 ∀ w ∈ cthickening (P.δ/2) I01,‖P.A i z - P.A i w‖ ≤ L * ‖z - w‖:=by
 have hsub:cthickening (P.δ/2) I01 ⊆ thickening P.δ I01:=
  cthickening_subset_thickening' P.hδ (by linarith [P.hδ]) _
 have hc:IsCompact (cthickening (P.δ/2) I01):=isCompact_I01.cthickening
 have hcv:Convex ℝ (cthickening (P.δ/2) I01):=by
  refine Convex.cthickening ?_ _
  exact (convex_Icc 0 1).linear_image ofRealCLM.toLinearMap
 have h:∀ i,∃ M:ℝ,∀ x ∈ cthickening (P.δ/2) I01,‖deriv (P.A i) x‖ ≤ M:=fun i =>
  hc.exists_bound_of_continuousOn ((P.an i).deriv.continuousOn.mono hsub)
 choose M hM using h
 obtain ⟨i0,hi0⟩:=Finite.exists_max M
 refine ⟨max 1 (M i0),le_max_left _ _,fun i z hz w hw => ?_⟩
 refine hcv.norm_image_sub_le_of_norm_deriv_le
  (fun x hx => (P.an i x (hsub hx)).differentiableAt) (fun x hx => ?_) hw hz
 exact le_trans (hM i x hx) (le_trans (hi0 i) (le_max_right _ _))
end Arcs
structure Data extends Arcs where
 c:ℝ
 L:ℝ
 ε:ℝ
 hc:0 < c
 sep:∀ i j,i ≠ j -> ∀ s ∈ Icc (0:ℝ) 1,∀ t ∈ Icc (0:ℝ) 1,c * (s + t) ≤ ‖A i s - A j t‖
 hL:1 ≤ L
 lip:∀ i,∀ z ∈ cthickening (δ/2) I01,∀ w ∈ cthickening (δ/2) I01,
  ‖A i z - A i w‖ ≤ L * ‖z - w‖
 hε:0 < ε
 ε1:ε ≤ δ/4
 ε2:8 * L * ε ≤ c
 ε3:8 * L * ε ≤ 1
 ε4:ε ≤ 1/100
lemma Arcs.data (P:Arcs):∃ D:Data,D.toArcs = P:=by
 obtain ⟨c,hc,sep⟩:=P.sep_ex
 obtain ⟨L,hL,lip⟩:=P.lip_ex
 have hδ:=P.hδ
 set ε:=min (min (P.δ/4) (1/100)) (min (c/(8*L)) (1/(8*L))) with hε
 have hε0:0 < ε:=by
  refine lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
 have h1:ε ≤ c/(8*L):=le_trans (min_le_right _ _) (min_le_left _ _)
 have h2:ε ≤ 1/(8*L):=le_trans (min_le_right _ _) (min_le_right _ _)
 refine ⟨⟨P,c,L,ε,hc,sep,hL,lip,hε0,le_trans (min_le_left _ _) (min_le_left _ _),
  ?_,?_,le_trans (min_le_left _ _) (min_le_right _ _)⟩,rfl⟩
 · rw [le_div_iff₀ (by positivity)] at h1; linarith
 · rw [le_div_iff₀ (by positivity)] at h2; linarith
namespace Data
variable (D:Data)
noncomputable def dT (i:Fin 6) (t:ℝ):ℝ:=D.ε * t * (1 - normSq (D.A i t))
def T (i:Fin 6) (p:ℝ × ℝ):ℂ:=D.A i ((p.1:ℂ) + (p.2:ℂ) * I)
def E (i:Fin 6):Set (ℝ × ℝ):={p | p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ D.dT i p.1}
def M (i:Fin 6):Set ℂ:=D.T i '' D.E i
def arc (i:Fin 6):Set ℂ:=(fun t:ℝ => D.A i t) '' Icc 0 1
def K:Set ℂ:=⋃ i,D.arc i
def Om:Set ℂ:=ball 0 1 \ D.K
lemma normSq_le (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):normSq (D.A i t) ≤ 1:=by
 rw [<-Complex.sq_norm]
 exact pow_le_one₀ (norm_nonneg _) (D.le_one ht)
lemma dT_nonneg (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):0 ≤ D.dT i t:=
 mul_nonneg (mul_nonneg D.hε.le ht.1) (by linarith [D.normSq_le i ht])
lemma dT_le (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):D.dT i t ≤ D.ε * t:=by
 have h:=normSq_nonneg (D.A i t)
 exact mul_le_of_le_one_right (mul_nonneg D.hε.le ht.1) (by linarith)
lemma dT_le' (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):D.dT i t ≤ D.ε:=
 le_trans (D.dT_le i ht) (mul_le_of_le_one_right D.hε.le ht.2)
lemma dT_pos (i:Fin 6) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1):0 < D.dT i t:=by
 refine mul_pos (mul_pos D.hε ht.1) ?_
 have:normSq (D.A i t) < 1:=by
  rw [<-Complex.sq_norm]
  exact pow_lt_one₀ (norm_nonneg _) (D.lt i t ht) two_ne_zero
 linarith
lemma dT_zero (i:Fin 6):D.dT i 0 = 0:=by simp [dT]
lemma dT_one (i:Fin 6):D.dT i 1 = 0:=by
 unfold dT
 rw [<-Complex.sq_norm,ofReal_one,D.one]; ring
lemma contdT (i:Fin 6):ContinuousOn (D.dT i) (Icc 0 1):=
 (continuousOn_const.mul continuousOn_id).mul
  (continuousOn_const.sub (continuous_normSq.comp_continuousOn (D.contReal i)))
lemma norm_off (p:ℝ × ℝ):‖((p.1:ℂ) + (p.2:ℂ) * I) - (p.1:ℂ)‖ = |p.2|:=by
 rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
lemma mem_cth {p:ℝ × ℝ} (hp:p.1 ∈ Icc (0:ℝ) 1) (h:|p.2| ≤ D.δ/2) :
 (p.1:ℂ) + (p.2:ℂ) * I ∈ cthickening (D.δ/2) I01:=by
 refine mem_cthickening_of_dist_le _ (p.1:ℂ) _ _ (mem_I01 hp) ?_
 rw [dist_eq_norm,norm_off]; exact h
lemma real_mem_cth {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):(t:ℂ) ∈ cthickening (D.δ/2) I01:=
 self_subset_cthickening _ (mem_I01 ht)
lemma cth_sub:cthickening (D.δ/2) I01 ⊆ thickening D.δ I01:=
 cthickening_subset_thickening' D.hδ (by linarith [D.hδ]) _
lemma E_small {i:Fin 6} {p:ℝ × ℝ} (hp:p ∈ D.E i):|p.2| ≤ D.δ/2:=by
 have h1:=le_trans hp.2 (D.dT_le' i hp.1)
 linarith [D.ε1,D.hδ]
lemma E_mem {i:Fin 6} {p:ℝ × ℝ} (hp:p ∈ D.E i) :
 (p.1:ℂ) + (p.2:ℂ) * I ∈ cthickening (D.δ/2) I01:=D.mem_cth hp.1 (D.E_small hp)
lemma T_near {i:Fin 6} {p:ℝ × ℝ} (hp:p ∈ D.E i):‖D.T i p - D.A i p.1‖ ≤ D.L * |p.2|:=by
 have:=D.lip i _ (D.E_mem hp) _ (D.real_mem_cth hp.1)
 rwa [norm_off] at this
lemma T_inj (i:Fin 6):InjOn (D.T i) (D.E i):=by
 intro p hp q hq h
 have h':=D.inj i (D.cth_sub (D.E_mem hp)) (D.cth_sub (D.E_mem hq)) h
 have h1:=congrArg Complex.re h'
 have h2:=congrArg Complex.im h'
 simp at h1 h2
 exact Prod.ext h1 h2
lemma T_norm_lt {i:Fin 6} {p:ℝ × ℝ} (hp:p ∈ D.E i) (h1:p.1 < 1):‖D.T i p‖ < 1:=by
 rcases eq_or_lt_of_le hp.1.1 with h0 | h0
 · have:p.2 = 0:=by
    have:=hp.2
    rw [<-h0,dT_zero] at this
    exact abs_nonpos_iff.1 this
   simp [T,<-h0,this,D.zero]
 · have ha:=D.lt i p.1 ⟨h0,h1⟩
   have h2:=D.T_near hp
   have h3:D.L * |p.2| < 1 - ‖D.A i p.1‖:=by
    have h4:|p.2| ≤ D.ε * (1 - normSq (D.A i p.1)):=by
     refine le_trans hp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith [D.normSq_le i hp.1]))
     exact mul_le_of_le_one_right D.hε.le hp.1.2
    have h5:1 - normSq (D.A i p.1) ≤ 2 * (1 - ‖D.A i p.1‖):=by
     rw [<-Complex.sq_norm]; nlinarith [sq_nonneg (1 - ‖D.A i p.1‖)]
    have h6:D.L * |p.2| ≤ (D.L * D.ε) * (2 * (1 - ‖D.A i p.1‖)):=by
     rw [mul_assoc]
     exact mul_le_mul_of_nonneg_left (le_trans h4 (mul_le_mul_of_nonneg_left h5 D.hε.le))
      (le_trans zero_le_one D.hL)
    have h7:D.L * D.ε ≤ 1/8:=by linarith [D.ε3]
    nlinarith
   have:=norm_le_norm_add_norm_sub' (D.T i p) (D.A i p.1)
   linarith
lemma T_disj {i k:Fin 6} (hik:i ≠ k) {p q:ℝ × ℝ} (hp:p ∈ D.E i) (hq:q ∈ D.E k)
 (h:D.T i p = D.T k q):p.1 = 0 ∧ q.1 = 0:=by
 have h1:=D.sep i k hik p.1 hp.1 q.1 hq.1
 have h2:=D.T_near hp
 have h3:=D.T_near hq
 have hL:=le_trans zero_le_one D.hL
 have h4:D.L * |p.2| ≤ D.L * D.ε * p.1:=by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_trans hp.2 (D.dT_le i hp.1)) hL
 have h5:D.L * |q.2| ≤ D.L * D.ε * q.1:=by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_trans hq.2 (D.dT_le k hq.1)) hL
 have h6:‖D.A i p.1 - D.A k q.1‖ ≤ D.L * D.ε * p.1 + D.L * D.ε * q.1:=by
  have e:D.A i p.1 - D.A k q.1
   = -(D.T i p - D.A i p.1) + (D.T k q - D.A k q.1):=by rw [h]; ring
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ (le_trans h3 h5))
  rw [norm_neg]; exact le_trans h2 h4
 have h7:D.L * D.ε ≤ D.c/8:=by linarith [D.ε2]
 have hs:p.1 + q.1 ≤ 0:=by
  have hn:0 ≤ p.1 + q.1:=add_nonneg hp.1.1 hq.1.1
  nlinarith [mul_le_mul_of_nonneg_right h7 hn,D.hc]
 constructor <;> linarith [hp.1.1,hq.1.1]
lemma T_real (i:Fin 6) (t:ℝ):D.T i (t,0) = D.A i t:=by simp [T]
lemma E_real (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):(t,(0:ℝ)) ∈ D.E i:=
 ⟨ht,by simpa using D.dT_nonneg i ht⟩
lemma T_arc {i:Fin 6} {p:ℝ × ℝ} (hp:p ∈ D.E i) {k:Fin 6} (h:D.T i p ∈ D.arc k) :
 p.2 = 0 ∨ p.1 = 0:=by
 obtain ⟨t,ht,e0⟩:=h
 have e:D.T k (t,0) = D.T i p:=by rw [D.T_real]; exact e0
 by_cases hik:i = k
 · subst hik
   have:=D.T_inj i (D.E_real i ht) hp e
   left; rw [<-this]
 · right
   exact (D.T_disj hik hp (D.E_real k ht) e.symm).1
lemma isCompact_K:IsCompact D.K:=
 isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (D.contReal i)
lemma isOpen_Om:IsOpen D.Om:=isOpen_ball.sdiff D.isCompact_K.isClosed
lemma mem_arc (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):D.A i t ∈ D.arc i:=⟨t,ht,rfl⟩
lemma arc_sub_K (i:Fin 6):D.arc i ⊆ D.K:=subset_iUnion D.arc i
lemma zero_mem_K:(0:ℂ) ∈ D.K:=
 D.arc_sub_K 0 ⟨0,⟨le_rfl,zero_le_one⟩,by simp [D.zero]⟩
end Data
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
structure Origin (D:Data) where
 ρ:ℝ
 σ:ℝ
 s:Fin 6 -> ℝ -> ℝ
 θ:Fin 6 -> ℝ -> ℝ
 hρ:0 < ρ
 hρ1:ρ < 1
 hσ:0 < σ
 hσ1:σ < 1
 hσδ:σ < D.δ
 hρσ:ρ ≤ D.c * σ
 sc:∀ i,ContinuousOn (s i) (Icc 0 ρ)
 θc:∀ i,ContinuousOn (θ i) (Icc 0 ρ)
 spec:∀ i,∀ x ∈ Icc 0 ρ,s i x ∈ Icc 0 σ ∧ ‖D.A i (s i x)‖ = x ∧ |θ i x| ≤ 1/10 ∧
  D.A i (s i x) = x * exp (((ang6 i + θ i x:ℝ):ℂ) * I)
 uniq:∀ i,∀ t ∈ Icc 0 σ,‖D.A i t‖ ≤ ρ -> s i ‖D.A i t‖ = t
 off:∀ i,∀ z:ℂ,z ≠ 0 -> ‖z‖ ≤ σ -> |arg z| ≤ 1/20 →
  ∃ e:ℝ,|e| ≤ 1/10 ∧ D.A i z = ‖D.A i z‖ * exp (((ang6 i + e:ℝ):ℂ) * I) ∧
   (‖D.A i z‖ ≤ ρ -> (0 < z.im -> θ i ‖D.A i z‖ < e) ∧ (z.im < 0 -> e < θ i ‖D.A i z‖))
lemma exp_arg_dir {i:Fin 6} {c:ℝ} (hc:0 < c) (x:ℝ) :
 exp (((arg ((c:ℂ) * dir i) + x:ℝ):ℂ) * I) = exp (((ang6 i + x:ℝ):ℂ) * I):=by
 have h1:exp ((arg ((c:ℂ) * dir i):ℂ) * I) = exp ((ang6 i:ℂ) * I):=by
  have:=norm_mul_exp_arg_mul_I ((c:ℂ) * dir i)
  have hn:‖(c:ℂ) * dir i‖ = c:=by
   rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hc,dir_eq,
    norm_exp_ofReal_mul_I,mul_one]
  rw [hn,dir_eq] at this
  rw [dir_eq]
  exact mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne') this
 push_cast
 rw [add_mul,add_mul,exp_add,exp_add,h1]
lemma origin_ex (D:Data):Nonempty (Origin D):=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have hb:ball (0:ℂ) D.δ ⊆ thickening D.δ I01:=fun z hz =>
  D.mem_thick z0 (by simpa using hz)
 have h:∀ i,∃ σ > 0,σ < D.δ ∧ ∃ ρ > 0,∃ s θ:ℝ -> ℝ,
  ContinuousOn s (Icc 0 ρ) ∧ ContinuousOn θ (Icc 0 ρ) ∧
  (∀ x ∈ Icc 0 ρ,s x ∈ Icc 0 σ ∧ ‖D.A i (s x)‖ = x ∧ |θ x| ≤ 1/10 ∧
   D.A i (s x) = x * exp (((ang6 i + θ x:ℝ):ℂ) * I)) ∧
  (∀ t ∈ Icc 0 σ,‖D.A i t‖ ≤ ρ -> s ‖D.A i t‖ = t) ∧
  (∀ z:ℂ,z ≠ 0 -> ‖z‖ ≤ σ -> |arg z| ≤ 1/20 →
   ∃ e:ℝ,|e| ≤ 1/10 ∧ D.A i z = ‖D.A i z‖ * exp (((ang6 i + e:ℝ):ℂ) * I) ∧
    (‖D.A i z‖ ≤ ρ -> (0 < z.im -> θ ‖D.A i z‖ < e) ∧ (z.im < 0 -> e < θ ‖D.A i z‖))):=by
  intro i
  obtain ⟨c,hc,hd⟩:=D.tan i
  have hd0:deriv (D.A i) 0 ≠ 0:=by
   rw [hd,dir_eq]; exact mul_ne_zero (ofReal_ne_zero.2 hc.ne') (exp_ne_zero _)
  obtain ⟨σ,h1,h2,ρ,h3,s,θ,sc,θc,spec,uniq,off⟩:=
   polar (D.A i) D.δ D.hδ ((D.an i).mono hb) (D.zero i) hd0
  rw [hd] at spec off
  refine ⟨σ,h1,h2,ρ,h3,s,θ,sc,θc,?_,uniq,?_⟩
  · intro x hx
    obtain ⟨a,b,c',e⟩:=spec x hx
    exact ⟨a,b,c',by rw [<-exp_arg_dir hc]; exact e⟩
  · intro z z1 z2 z3
    obtain ⟨e,a,b,c'⟩:=off z z1 z2 z3
    exact ⟨e,a,by rw [<-exp_arg_dir hc]; exact b,c'⟩
 choose σ hσ hσδ ρ hρ s θ sc θc spec uniq off using h
 obtain ⟨i0,hi0⟩:=Finite.exists_min σ
 set σ':=min (σ i0) (1/2) with hσ'
 have hσ'0:0 < σ':=lt_min (hσ i0) (by norm_num)
 have hσ'i:∀ i,σ' ≤ σ i:=fun i => le_trans (min_le_left _ _) (hi0 i)
 obtain ⟨i1,hi1⟩:=Finite.exists_min ρ
 set ρ':=min (min (ρ i1) (1/2)) (D.c * σ') with hρ'
 have hρ'0:0 < ρ':=lt_min (lt_min (hρ i1) (by norm_num)) (mul_pos D.hc hσ'0)
 have hρ'i:∀ i,ρ' ≤ ρ i:=fun i =>
  le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hi1 i)
 have hsub:∀ i,Icc 0 ρ' ⊆ Icc 0 (ρ i):=fun i => Icc_subset_Icc_right (hρ'i i)
 have small:∀ i,∀ t ∈ Icc (0:ℝ) 1,‖D.A i t‖ ≤ D.c * σ' -> t ≤ σ':=by
  intro i t ht h
  obtain ⟨k,hk⟩:∃ k:Fin 6,i ≠ k:=exists_ne i |>.imp fun k hk => hk.symm
  have:=D.sep i k hk t ht 0 z0
  rw [ofReal_zero,D.zero,sub_zero,add_zero] at this
  exact le_of_mul_le_mul_left (le_trans this h) D.hc
 have key:∀ i,∀ x ∈ Icc 0 ρ',s i x ≤ σ':=by
  intro i x hx
  obtain ⟨a,b,-,-⟩:=spec i x (hsub i hx)
  have h1:σ i ≤ 1 ∨ 1 < σ i:=le_or_gt _ _
  have hc:ContinuousOn (fun t:ℝ => ‖D.A i t‖) (Icc 0 σ'):=
   ((D.contReal i).mono (Icc_subset_Icc_right (le_trans (min_le_right _ _)
    (by norm_num)))).norm
  have hmem:x ∈ Icc (‖D.A i ((0:ℝ):ℂ)‖) (‖D.A i σ'‖):=by
   rw [ofReal_zero,D.zero,norm_zero]
   refine ⟨hx.1,le_trans hx.2 (le_trans (min_le_right _ _) ?_)⟩
   obtain ⟨k,hk⟩:∃ k:Fin 6,i ≠ k:=exists_ne i |>.imp fun k hk => hk.symm
   have:=D.sep i k hk σ' ⟨hσ'0.le,le_trans (min_le_right _ _) (by norm_num)⟩ 0 z0
   rwa [ofReal_zero,D.zero,sub_zero,add_zero] at this
  obtain ⟨t,ht,e⟩:=intermediate_value_Icc hσ'0.le hc hmem
  have:=uniq i t ⟨ht.1,le_trans ht.2 (hσ'i i)⟩ (by simp only at e; rw [e]; exact (hsub i hx).2)
  simp only at e
  rw [e] at this
  rw [this]; exact ht.2
 refine ⟨⟨ρ',σ',s,θ,hρ'0,?_,hσ'0,?_,?_,min_le_right _ _,fun i => (sc i).mono (hsub i),
  fun i => (θc i).mono (hsub i),?_,?_,?_⟩⟩
 · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
 · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 · exact lt_of_le_of_lt (hσ'i i0) (hσδ i0)
 · intro i x hx
   obtain ⟨a,b,c,d⟩:=spec i x (hsub i hx)
   exact ⟨⟨a.1,key i x hx⟩,b,c,d⟩
 · intro i t ht h
   exact uniq i t ⟨ht.1,le_trans ht.2 (hσ'i i)⟩ (le_trans h (hρ'i i))
 · intro i z z1 z2 z3
   obtain ⟨e,a,b,c⟩:=off i z z1 (le_trans z2 (hσ'i i)) z3
   exact ⟨e,a,b,fun h => c (le_trans h (hρ'i i))⟩
lemma ang6_succ (j:Fin 6):∃ n:ℤ,ang6 (j+1) = ang6 j + π/3 + n * (2*π):=by
 fin_cases j
 · exact ⟨0,by simp [ang6]⟩
 · exact ⟨0,by simp [ang6]; ring⟩
 · exact ⟨0,by simp [ang6]; ring⟩
 · exact ⟨0,by simp [ang6]; ring⟩
 · exact ⟨0,by simp [ang6]; ring⟩
 · exact ⟨-1,by simp [ang6]; ring⟩
lemma exp_int_two_pi (x:ℝ) (n:ℤ) :
 exp (((x + n * (2*π):ℝ):ℂ) * I) = exp ((x:ℂ) * I):=by
 have:(((x + n * (2*π):ℝ):ℂ) * I) = (x:ℂ) * I + n * (2 * π * I):=by push_cast; ring
 rw [this,exp_add,exp_int_mul_two_pi_mul_I,mul_one]
lemma eq_of_exp_eq {x y:ℝ} (h:exp ((x:ℂ) * I) = exp ((y:ℂ) * I)) :
 ∃ n:ℤ,x = y + n * (2*π):=by
 obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.1 h
 refine ⟨n,?_⟩
 have:=congrArg Complex.im hn
 simpa using this
lemma exp_ne_of_lt {x y:ℝ} (h1:x < y) (h2:y < x + 2*π) :
 exp ((x:ℂ) * I) ≠ exp ((y:ℂ) * I):=by
 intro h
 obtain ⟨n,hn⟩:=eq_of_exp_eq h
 have hp:=Real.pi_pos
 have a:(n:ℝ) < 0:=by
  by_contra hc; push Not at hc
  have:=mul_nonneg hc (by linarith:(0:ℝ) ≤ 2*π); linarith
 have b:(-1:ℝ) < n:=by
  by_contra hc; push Not at hc
  have:=mul_le_mul_of_nonneg_right hc (by linarith:(0:ℝ) ≤ 2*π); linarith
 have a':n < 0:=by exact_mod_cast a
 have b':-1 < n:=by exact_mod_cast b
 omega
namespace Origin
variable {D:Data} (O:Origin D)
noncomputable def corner (j:Fin 6):Corner where
 q:=0
 r:=O.ρ
 lo x:=ang6 j + O.θ j x
 hi x:=ang6 j + π/3 + O.θ (j+1) x
 hr:=O.hρ
 clo:=continuousOn_const.add (O.θc j)
 chi:=continuousOn_const.add (O.θc (j+1))
 lt x hx:=by
  have h1:=(abs_le.1 (O.spec j x (Ioo_subset_Icc_self hx)).2.2.1).2
  have h2:=(abs_le.1 (O.spec (j+1) x (Ioo_subset_Icc_self hx)).2.2.1).1
  have:=Real.pi_gt_three
  linarith
 wide x hx:=by
  have h1:=(abs_le.1 (O.spec j x (Ioo_subset_Icc_self hx)).2.2.1).1
  have h2:=(abs_le.1 (O.spec (j+1) x (Ioo_subset_Icc_self hx)).2.2.1).2
  have:=Real.pi_gt_three
  linarith
lemma arc_small {O:Origin D} {i:Fin 6} {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) (h:‖D.A i t‖ ≤ O.ρ) :
 t ≤ O.σ:=by
 obtain ⟨k,hk⟩:∃ k:Fin 6,i ≠ k:=exists_ne i |>.imp fun k hk => hk.symm
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have:=D.sep i k hk t ht 0 z0
 rw [ofReal_zero,D.zero,sub_zero,add_zero] at this
 exact le_of_mul_le_mul_left (le_trans this (le_trans h O.hρσ)) D.hc
lemma arc_point {i:Fin 6} {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) (h:‖D.A i t‖ ≤ O.ρ) :
 t = O.s i ‖D.A i t‖:=
 (O.uniq i t ⟨ht.1,arc_small ht h⟩ h).symm
lemma wedge_sub_Om (j:Fin 6):(O.corner j).wedge ⊆ D.Om:=by
 rintro z ⟨x,φ,hx,hφ,rfl⟩
 have hx':x ∈ Icc 0 O.ρ:=Ioo_subset_Icc_self hx
 have hn:‖(O.corner j).pt x φ‖ = x:=by
  have:=(O.corner j).norm_pt hx.1.le φ
  rwa [show (O.corner j).q = 0 from rfl,sub_zero] at this
 refine ⟨?_,?_⟩
 · rw [mem_ball_zero_iff,hn]; exact lt_trans hx.2 O.hρ1
 · intro hK
   obtain ⟨i,t,ht,e⟩:=mem_iUnion.1 hK
   simp only at e
   have hn':‖D.A i t‖ = x:=by rw [e,hn]
   have ht':=O.arc_point ht (by rw [hn']; exact hx.2.le)
   rw [hn'] at ht'
   have h1:=(O.spec i x hx').2.2.2
   rw [<-ht',e] at h1
   have h2:exp ((φ:ℂ) * I) = exp (((ang6 i + O.θ i x:ℝ):ℂ) * I):=by
    have e2:(O.corner j).pt x φ = (x:ℂ) * exp ((φ:ℂ) * I):=by
     simp [Corner.pt,corner]
    rw [e2] at h1
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hx.1.ne') h1
   obtain ⟨n,hn2⟩:=eq_of_exp_eq h2
   have hp:=Real.pi_gt_three
   have b1:=abs_le.1 (O.spec j x hx').2.2.1
   have b2:=abs_le.1 (O.spec (j+1) x hx').2.2.1
   have b3:=abs_le.1 (O.spec i x hx').2.2.1
   have hlo:ang6 j + O.θ j x < φ:=hφ.1
   have hhi:φ < ang6 j + π/3 + O.θ (j+1) x:=hφ.2
   by_cases hij:i = j
   · subst hij
     have h3:(0:ℝ) < n * (2*π):=by linarith
     have h4:n * (2*π) < 2*π:=by linarith [b1.1,b1.2,b2.1,b2.2]
     have h5:(0:ℝ) < n:=pos_of_mul_pos_left h3 (by linarith)
     have h6:(n:ℝ) < 1:=by
      by_contra hc; push Not at hc
      have:=mul_le_mul_of_nonneg_right hc (by linarith:(0:ℝ) ≤ 2*π); linarith
     have h7:0 < n:=by exact_mod_cast h5
     have h8:n < 1:=by exact_mod_cast h6
     omega
   ·
    obtain ⟨k,hk1,hk5,m,hm⟩:∃ k:ℕ,1 ≤ k ∧ k ≤ 5 ∧
     ∃ m:ℤ,ang6 i = ang6 j + k * (π/3) + m * (2*π):=by
     have hv:i.val ≠ j.val:=fun e => hij (Fin.ext e)
     have hi:=i.isLt
     have hj:=j.isLt
     rcases lt_or_gt_of_ne hv with h | h
     · refine ⟨6 + i.val - j.val,by omega,by omega,-1,?_⟩
       unfold ang6; rw [Nat.cast_sub (by omega)]; push_cast; ring
     · refine ⟨i.val - j.val,by omega,by omega,0,?_⟩
       unfold ang6; rw [Nat.cast_sub h.le]; push_cast; ring
    rcases eq_or_ne k 1 with hk | hk
    · have hi1:i = j + 1:=by
       have h9:exp ((ang6 i:ℂ) * I) = exp ((ang6 (j+1):ℂ) * I):=by
        obtain ⟨m',hm'⟩:=ang6_succ j
        rw [hm,hm',hk,Nat.cast_one,one_mul,exp_int_two_pi,exp_int_two_pi]
       obtain ⟨n9,hn9⟩:=eq_of_exp_eq h9
       have hlt:∀ a:Fin 6,0 ≤ ang6 a ∧ ang6 a < 2*π:=by
        intro a
        have:(a.val:ℝ) ≤ 5:=by exact_mod_cast Nat.le_of_lt_succ a.isLt
        unfold ang6; constructor
        · positivity
        · nlinarith
       have h10:n9 = 0:=by
        have a1:(n9:ℝ) * (2*π) < 1 * (2*π):=by linarith [(hlt i).2,(hlt (j+1)).1]
        have a2:(-1) * (2*π) < (n9:ℝ) * (2*π):=by linarith [(hlt i).1,(hlt (j+1)).2]
        have a3:(n9:ℝ) < 1:=lt_of_mul_lt_mul_right a1 (by linarith)
        have a4:(-1:ℝ) < n9:=lt_of_mul_lt_mul_right a2 (by linarith)
        have a5:n9 < 1:=by exact_mod_cast a3
        have a6:-1 < n9:=by exact_mod_cast a4
        omega
       rw [h10,Int.cast_zero,zero_mul,add_zero] at hn9
       unfold ang6 at hn9
       have:(i.val:ℝ) = ((j+1).val:ℝ):=by
        have:=Real.pi_pos
        nlinarith
       exact Fin.ext (by exact_mod_cast this)
      have h11:exp ((φ:ℂ) * I)
       = exp (((ang6 j + π/3 + O.θ (j+1) x:ℝ):ℂ) * I):=by
       rw [h2,hi1]
       obtain ⟨m',hm'⟩:=ang6_succ j
       rw [hm']
       have:ang6 j + π / 3 + m' * (2 * π) + O.θ (j + 1) x
        = (ang6 j + π/3 + O.θ (j+1) x) + m' * (2*π):=by ring
       rw [this,exp_int_two_pi]
      exact exp_ne_of_lt hhi (by linarith [b1.1,b1.2,b2.1,b2.2]) h11
    · have hk2:(2:ℝ) ≤ k:=by exact_mod_cast (show 2 ≤ k by omega)
      have hk5':(k:ℝ) ≤ 5:=by exact_mod_cast hk5
      have h3:φ = ang6 j + k * (π/3) + O.θ i x + ((m + n:ℤ):ℝ) * (2*π):=by
       rw [hn2,hm]; push_cast; ring
      have a1:((m+n:ℤ):ℝ) * (2*π) < 0 * (2*π):=by
       have:2 * (π/3) ≤ (k:ℝ) * (π/3):=mul_le_mul_of_nonneg_right hk2 (by linarith)
       linarith [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2]
      have a2:(-1) * (2*π) < ((m+n:ℤ):ℝ) * (2*π):=by
       have:(k:ℝ) * (π/3) ≤ 5 * (π/3):=mul_le_mul_of_nonneg_right hk5' (by linarith)
       linarith [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2]
      have a3:((m+n:ℤ):ℝ) < 0:=lt_of_mul_lt_mul_right a1 (by linarith)
      have a4:(-1:ℝ) < ((m+n:ℤ):ℝ):=lt_of_mul_lt_mul_right a2 (by linarith)
      have a5:m + n < 0:=by exact_mod_cast a3
      have a6:-1 < m + n:=by exact_mod_cast a4
      omega
noncomputable def base (j:Fin 6):ℂ:=(O.corner j).pt (O.ρ/2) (ang6 j + π/6)
lemma half_mem:O.ρ/2 ∈ Ioo 0 O.ρ:=⟨by linarith [O.hρ],by linarith [O.hρ]⟩
lemma base_mem (j:Fin 6):O.base j ∈ (O.corner j).wedge:=by
 refine ⟨O.ρ/2,_,O.half_mem,?_,rfl⟩
 have b1:=abs_le.1 (O.spec j _ (Ioo_subset_Icc_self O.half_mem)).2.2.1
 have b2:=abs_le.1 (O.spec (j+1) _ (Ioo_subset_Icc_self O.half_mem)).2.2.1
 have hp:=Real.pi_gt_three
 simp only [corner]
 exact ⟨by linarith [b1.2],by linarith [b2.1]⟩
def R (j:Fin 6):Set ℂ:=connectedComponentIn D.Om (O.base j)
lemma base_Om (j:Fin 6):O.base j ∈ D.Om:=O.wedge_sub_Om j (O.base_mem j)
lemma base_R (j:Fin 6):O.base j ∈ O.R j:=mem_connectedComponentIn (O.base_Om j)
lemma R_sub (j:Fin 6):O.R j ⊆ D.Om:=connectedComponentIn_subset _ _
lemma isOpen_R (j:Fin 6):IsOpen (O.R j):=D.isOpen_Om.connectedComponentIn
lemma conn_R (j:Fin 6):IsPreconnected (O.R j):=isPreconnected_connectedComponentIn
lemma wedge_sub_R (j:Fin 6):(O.corner j).wedge ⊆ O.R j:=
 (O.corner j).isPreconnected_wedge.subset_connectedComponentIn (O.base_mem j) (O.wedge_sub_Om j)
lemma sub_R {S:Set ℂ} (hS:IsPreconnected S) (hSO:S ⊆ D.Om) {j:Fin 6}
 (h:(S ∩ O.R j).Nonempty):S ⊆ O.R j:=by
 obtain ⟨x,hxS,hxR⟩:=h
 have h1:=hS.subset_connectedComponentIn hxS hSO
 rwa [<-connectedComponentIn_eq hxR] at h1
lemma inc_circle {c:ℂ} {x m:ℝ} (hx:0 < x) :
 (‖c‖ < x -> Inc (fun t:ℝ => (x:ℂ) * exp (((m + 2*π*t:ℝ):ℂ) * I) - c) 0 1 (2*π*I)) ∧
 (x < ‖c‖ -> Inc (fun t:ℝ => (x:ℂ) * exp (((m + 2*π*t:ℝ):ℂ) * I) - c) 0 1 0):=by
 have hn:∀ t:ℝ,‖(x:ℂ) * exp (((m + 2*π*t:ℝ):ℂ) * I)‖ = x:=by
  intro t
  rw [norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hx]
 have hloop:exp (((m + 2*π*(0:ℝ):ℝ):ℂ) * I) = exp (((m + 2*π*(1:ℝ):ℝ):ℂ) * I):=by
  have:m + 2*π*1 = (m + 2*π*0) + (1:ℤ) * (2*π):=by push_cast; ring
  rw [this,exp_int_two_pi]
 constructor
 · intro hc
   have h0:Inc (fun t:ℝ => (x:ℂ) * exp (((m + 2*π*t:ℝ):ℂ) * I)) 0 1 (2*π*I):=by
    have h:=Inc.of_exp (a:=0) (b:=1)
     (g:=fun t:ℝ => (Real.log x:ℂ) + ((m + 2*π*t:ℝ):ℂ) * I) (by fun_prop)
    have e:(((Real.log x:ℂ) + ((m + 2*π*(1:ℝ):ℝ):ℂ) * I)
     - ((Real.log x:ℂ) + ((m + 2*π*(0:ℝ):ℝ):ℂ) * I)) = 2*π*I:=by push_cast; ring
    rw [e] at h
    refine h.congr (fun t _ => ?_)
    rw [exp_add,<-ofReal_exp,Real.exp_log hx]
   have:=Inc.homotopy (H:=fun u t:ℝ => (x:ℂ) * exp (((m + 2*π*t:ℝ):ℂ) * I) - u * c)
    (a:=0) (b:=1) (v:=2*π*I) zero_le_one (by unfold Function.uncurry; fun_prop) ?_ ?_ ?_
   · refine this.congr (fun t _ => ?_)
     simp only [ofReal_one,one_mul]
   · intro u hu t _ h
     have h1:=congrArg norm (sub_eq_zero.1 h)
     rw [hn,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1] at h1
     have:=mul_le_of_le_one_left (norm_nonneg c) hu.2
     linarith
   · intro u _; show _ - _ = _ - _; rw [hloop]
   · refine h0.congr (fun t _ => ?_)
     simp only [ofReal_zero,zero_mul,sub_zero]
 · intro hc
   have hc0:c ≠ 0:=norm_pos_iff.1 (lt_trans hx hc)
   refine Inc.zero_of_near (neg_ne_zero.2 hc0) (by fun_prop) (fun t _ => ?_) ?_
   · rw [sub_neg_eq_add,sub_add_cancel,hn,norm_neg]; exact hc
   · show _ - _ = _ - _; rw [hloop]
lemma disj_aux {j k:Fin 6} (hjk:j.val < k.val) (h:O.base k ∈ O.R j):False:=by
 set x0:=O.ρ/2 with hx0
 have hx0m:x0 ∈ Ioo 0 O.ρ:=O.half_mem
 have hx0c:x0 ∈ Icc 0 O.ρ:=Ioo_subset_Icc_self hx0m
 have hx01:x0 < 1:=lt_trans hx0m.2 O.hρ1
 have hp:=Real.pi_gt_three
 have hpc:IsPathConnected (O.R j):=
  (O.isOpen_R j).isConnected_iff_isPathConnected.1 ⟨⟨_,O.base_R j⟩,O.conn_R j⟩
 obtain ⟨γ,hγ⟩:=hpc.joinedIn _ (O.base_R j) _ h
 set mj:=ang6 j + π/6 with hmj
 set mk:=ang6 k + π/6 with hmk
 have hjk':ang6 j + π/3 ≤ ang6 k:=by
  have:(j.val:ℝ) + 1 ≤ k.val:=by exact_mod_cast hjk
  unfold ang6
  have:=mul_le_mul_of_nonneg_right this (le_of_lt Real.pi_pos)
  linarith
 have hk2:ang6 k ≤ ang6 j + 5*(π/3):=by
  have:(k.val:ℝ) ≤ 5:=by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have h0:(0:ℝ) ≤ j.val:=by positivity
  have:=mul_le_mul_of_nonneg_right this (le_of_lt Real.pi_pos)
  have:=mul_nonneg h0 (le_of_lt Real.pi_pos)
  unfold ang6; linarith
 have hbase:∀ i:Fin 6,O.base i = (x0:ℂ) * exp (((ang6 i + π/6:ℝ):ℂ) * I):=by
  intro i; simp [base,Corner.pt,corner,<-hx0]
 set f:ℝ -> ℂ:=fun t => if t ≤ 1 then γ.extend t
  else (x0:ℂ) * exp (((mk + (t-1) * (mj - mk):ℝ):ℂ) * I) with hf
 have hfc:ContinuousOn f (Icc 0 2):=by
  refine Continuous.continuousOn (Continuous.if_le γ.continuous_extend (by fun_prop)
   continuous_id continuous_const (fun t ht => ?_))
  change t = 1 at ht
  rw [ht,γ.extend_one,sub_self,zero_mul,add_zero,hbase k]
 have hf1:∀ t ∈ Icc (0:ℝ) 1,f t = γ.extend t:=fun t ht => by simp only [hf,if_pos ht.2]
 have hf2:∀ t ∈ Icc (1:ℝ) 2,f t
  = (x0:ℂ) * exp (((mk + (t-1) * (mj - mk):ℝ):ℂ) * I):=by
  intro t ht
  by_cases h1:t ≤ 1
  · have:t = 1:=le_antisymm h1 ht.1
    subst this
    simp only [hf,if_pos le_rfl,γ.extend_one,sub_self,zero_mul,add_zero]
    rw [hbase k]
  · simp only [hf,if_neg h1]
 have hγR:∀ t:ℝ,γ.extend t ∈ O.R j:=by
  intro t
  have:γ.extend t ∈ range γ:=by rw [<-γ.extend_range]; exact mem_range_self t
  obtain ⟨u,hu⟩:=this
  rw [<-hu]; exact hγ u
 have hcirc:∀ φ:ℝ,‖(x0:ℂ) * exp ((φ:ℂ) * I)‖ = x0:=by
  intro φ
  rw [norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_eq_abs,
   abs_of_pos hx0m.1]
 have hfn:∀ t ∈ Icc (0:ℝ) 2,‖f t‖ < 1:=by
  intro t ht
  rcases le_total t 1 with h1 | h1
  · rw [hf1 t ⟨ht.1,h1⟩]; exact mem_ball_zero_iff.1 (O.R_sub j (hγR t)).1
  · rw [hf2 t ⟨h1,ht.2⟩,hcirc]; exact hx01
 have hloop:f 0 = f 2:=by
  rw [hf1 0 ⟨le_rfl,zero_le_one⟩,γ.extend_zero,hf2 2 ⟨one_le_two,le_rfl⟩,hbase j]
  congr 3
  rw [hmj]; push_cast; ring
 have arcx:∀ i:Fin 6,∀ t ∈ Icc (0:ℝ) 1,‖D.A i t‖ = x0 -> t = O.s i x0:=by
  intro i t ht e
  have:=O.arc_point ht (by rw [e]; exact hx0c.2)
  rwa [e] at this
 have arcang:∀ i:Fin 6,∀ φ:ℝ,∀ t ∈ Icc (0:ℝ) 1,
  (x0:ℂ) * exp ((φ:ℂ) * I) = D.A i t -> ∃ n:ℤ,φ = ang6 i + O.θ i x0 + n * (2*π):=by
  intro i φ t ht e
  have hn:‖D.A i t‖ = x0:=by rw [<-e,hcirc]
  have h1:=(O.spec i x0 hx0c).2.2.2
  rw [<-arcx i t ht hn,<-e] at h1
  exact eq_of_exp_eq (mul_left_cancel₀ (ofReal_ne_zero.2 hx0m.1.ne') h1)
 have hne:∀ p:ℂ,(∀ t ∈ Icc (0:ℝ) 2,f t ≠ p) -> ∃ v,Inc (fun t => f t - p) 0 2 v:=
  fun p h => Inc.exists zero_le_two (hfc.sub continuousOn_const)
   (fun t ht => sub_ne_zero.2 (h t ht))
 have move:∀ i:Fin 6,∀ a b:ℝ,a ∈ Icc (0:ℝ) 1 -> b ∈ Icc (0:ℝ) 1 →
  (∀ u ∈ uIcc a b,∀ t ∈ Icc (0:ℝ) 2,f t ≠ D.A i u) -> ∀ v,
  Inc (fun t => f t - D.A i a) 0 2 v -> Inc (fun t => f t - D.A i b) 0 2 v:=by
  intro i a b ha hb hav v hv
  have hu:∀ u ∈ Icc (0:ℝ) 1,a + u * (b - a) ∈ uIcc a b:=by
   intro u hu
   rw [<-segment_eq_uIcc]
   exact ⟨1-u,u,by linarith [hu.2],hu.1,by ring,by simp only [smul_eq_mul]; ring⟩
  have huI:uIcc a b ⊆ Icc (0:ℝ) 1:=uIcc_subset_Icc ha hb
  have:=Inc.homotopy (H:=fun u t:ℝ => f t - D.A i ((a + u * (b - a):ℝ):ℂ))
   (a:=0) (b:=2) (v:=v) zero_le_two ?_ ?_ ?_ ?_
  · refine this.congr (fun t _ => ?_)
    rw [one_mul,add_sub_cancel]
  · refine ContinuousOn.sub (hfc.comp continuousOn_snd (fun p hp => hp.2)) ?_
    exact (D.contReal i).comp (f:=fun p:ℝ × ℝ => a + p.1 * (b - a)) (by fun_prop)
     (fun p hp => huI (hu _ hp.1))
  · intro u hu' t ht
    exact sub_ne_zero.2 (hav _ (hu u hu') t ht)
  · intro u _; change f 0 - _ = f 2 - _; rw [hloop]
  · refine hv.congr (fun t _ => ?_)
    simp only [zero_mul,add_zero]
 have outer:∀ i:Fin 6,(∀ t ∈ Icc (0:ℝ) 2,f t ≠ D.A i 1) ∧
  Inc (fun t => f t - D.A i 1) 0 2 0:=by
  intro i
  have h1:‖D.A i 1‖ = 1:=D.one i
  refine ⟨fun t ht e => ?_,?_⟩
  · have:=hfn t ht; rw [e,h1] at this; exact lt_irrefl _ this
  · have hc:-D.A i 1 ≠ 0:=by
     rw [neg_ne_zero]; exact norm_pos_iff.1 (by rw [h1]; exact one_pos)
    refine Inc.zero_of_near hc (hfc.sub continuousOn_const) (fun t ht => ?_) (by rw [hloop])
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,h1]; exact hfn t ht
 have notj:∀ u ∈ Icc (0:ℝ) 1,∀ t ∈ Icc (0:ℝ) 2,f t ≠ D.A j u:=by
  intro u hu t ht e
  rcases le_total t 1 with h1 | h1
  · rw [hf1 t ⟨ht.1,h1⟩] at e
    exact (O.R_sub j (hγR t)).2 (D.arc_sub_K j ⟨u,hu,e.symm⟩)
  · rw [hf2 t ⟨h1,ht.2⟩] at e
    obtain ⟨n,hn⟩:=arcang j _ u hu e
    have b:=abs_le.1 (O.spec j x0 hx0c).2.2.1
    have t1:(0:ℝ) ≤ t - 1:=by linarith
    have t2:t - 1 ≤ 1:=by linarith [ht.2]
    have e1:mk + (t-1) * (mj - mk) ∈ Icc mj mk:=by
     have hle:mj ≤ mk:=by rw [hmj,hmk]; linarith
     constructor
     · have:=mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 hle); nlinarith
     · have:=mul_nonneg t1 (sub_nonneg.2 hle); nlinarith
    rw [hn] at e1
    have a1:(0:ℝ) * (2*π) < n * (2*π):=by
     have:=e1.1; rw [hmj] at this; linarith [b.2]
    have a2:(n:ℝ) * (2*π) < 1 * (2*π):=by
     have:=e1.2; rw [hmk] at this; linarith [b.1]
    have a3:(0:ℝ) < n:=lt_of_mul_lt_mul_right a1 (by linarith)
    have a4:(n:ℝ) < 1:=lt_of_mul_lt_mul_right a2 (by linarith)
    have a5:0 < n:=by exact_mod_cast a3
    have a6:n < 1:=by exact_mod_cast a4
    omega
 have I0:Inc (fun t => f t - 0) 0 2 0:=by
  have:=move j 1 0 ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ (fun u hu t ht => ?_) 0
   (outer j).2
  · rwa [ofReal_zero,D.zero] at this
  · rw [uIcc_of_ge zero_le_one] at hu; exact notj u hu t ht
 set us:=O.s k x0 with hus
 have husm:=(O.spec k x0 hx0c).1
 have husn:=(O.spec k x0 hx0c).2.1
 have hus1:us ≤ 1:=le_trans husm.2 O.hσ1.le
 have hus0:0 < us:=by
  rcases eq_or_lt_of_le husm.1 with h0 | h0
  · exfalso
    rw [<-h0,ofReal_zero,D.zero,norm_zero] at husn
    linarith [hx0m.1]
  · exact h0
 have husI:us ∈ Icc (0:ℝ) 1:=⟨hus0.le,hus1⟩
 have hus_lt:us < 1:=by
  rcases eq_or_lt_of_le hus1 with h0 | h0
  · exfalso
    rw [<-hus,h0,ofReal_one,D.one] at husn
    linarith
  · exact h0
 have normc:ContinuousOn (fun t:ℝ => ‖D.A k t‖) (Icc 0 1):=(D.contReal k).norm
 have only:∀ u ∈ Icc (0:ℝ) 1,‖D.A k u‖ = x0 -> u = us:=fun u hu e => arcx k u hu e
 set u1:=us/2 with hu1
 set u2:=(us+1)/2 with hu2
 have hu1I:u1 ∈ Icc (0:ℝ) 1:=⟨by rw [hu1]; linarith,by rw [hu1]; linarith⟩
 have hu2I:u2 ∈ Icc (0:ℝ) 1:=⟨by rw [hu2]; linarith,by rw [hu2]; linarith⟩
 have below:∀ u ∈ Icc (0:ℝ) u1,‖D.A k u‖ < x0:=by
  intro u hu
  by_contra hc
  push Not at hc
  have hu':u ∈ Icc (0:ℝ) 1:=⟨hu.1,le_trans hu.2 hu1I.2⟩
  have hmem:x0 ∈ Icc ‖D.A k ((0:ℝ):ℂ)‖ ‖D.A k u‖:=by
   rw [ofReal_zero,D.zero,norm_zero]; exact ⟨hx0m.1.le,hc⟩
  obtain ⟨w,hw,e⟩:=intermediate_value_Icc hu.1
   (normc.mono (Icc_subset_Icc_right hu'.2)) hmem
  have:=only w ⟨hw.1,le_trans hw.2 hu'.2⟩ e
  have h5:=le_trans hw.2 hu.2
  rw [this,hu1] at h5; linarith
 have above:∀ u ∈ Icc u2 (1:ℝ),x0 < ‖D.A k u‖:=by
  intro u hu
  by_contra hc
  push Not at hc
  have hu':u ∈ Icc (0:ℝ) 1:=⟨le_trans hu2I.1 hu.1,hu.2⟩
  have hmem:x0 ∈ Icc ‖D.A k u‖ ‖D.A k ((1:ℝ):ℂ)‖:=by
   rw [ofReal_one,D.one]; exact ⟨hc,hx01.le⟩
  obtain ⟨w,hw,e⟩:=intermediate_value_Icc hu.2
   (normc.mono (Icc_subset_Icc_left hu'.1)) hmem
  have:=only w ⟨le_trans hu'.1 hw.1,hw.2⟩ e
  have h5:=le_trans hu.1 hw.1
  rw [this,hu2] at h5; linarith
 have fnotk:∀ u ∈ Icc (0:ℝ) 1,u ≠ us -> ∀ t ∈ Icc (0:ℝ) 2,f t ≠ D.A k u:=by
  intro u hu hne' t ht e
  rcases le_total t 1 with h1 | h1
  · rw [hf1 t ⟨ht.1,h1⟩] at e
    exact (O.R_sub j (hγR t)).2 (D.arc_sub_K k ⟨u,hu,e.symm⟩)
  · rw [hf2 t ⟨h1,ht.2⟩] at e
    exact hne' (only u hu (by rw [<-e,hcirc]))
 have I1:Inc (fun t => f t - D.A k u1) 0 2 0:=by
  refine move k 0 u1 ⟨le_rfl,zero_le_one⟩ hu1I (fun u hu t ht => ?_) 0 ?_
  · rw [uIcc_of_le hu1I.1] at hu
    refine fnotk u ⟨hu.1,le_trans hu.2 hu1I.2⟩ (fun e => ?_) t ht
    have:=hu.2; rw [e,hu1] at this; linarith
  · rwa [ofReal_zero,D.zero]
 have I2:Inc (fun t => f t - D.A k u2) 0 2 0:=by
  refine move k 1 u2 ⟨zero_le_one,le_rfl⟩ hu2I (fun u hu t ht => ?_) 0 (outer k).2
  rw [uIcc_of_ge hu2I.2] at hu
  refine fnotk u ⟨le_trans hu2I.1 hu.1,hu.2⟩ (fun e => ?_) t ht
  have:=hu.1; rw [e,hu2] at this; linarith
 set c2:ℝ -> ℂ:=fun t => (x0:ℂ) * exp (((mk + (t-1) * (mj + 2*π - mk):ℝ):ℂ) * I) with hc2
 have b:=abs_le.1 (O.spec k x0 hx0c).2.2.1
 have c2k:∀ t ∈ Icc (1:ℝ) 2,∀ u ∈ Icc (0:ℝ) 1,c2 t ≠ D.A k u:=by
  intro t ht u hu e
  obtain ⟨n,hn⟩:=arcang k _ u hu e
  have t1:(0:ℝ) ≤ t - 1:=by linarith [ht.1]
  have t2:t - 1 ≤ 1:=by linarith [ht.2]
  have e1:mk + (t-1) * (mj + 2*π - mk) ∈ Icc mk (mj + 2*π):=by
   have hle:mk ≤ mj + 2*π:=by rw [hmj,hmk]; linarith
   constructor
   · have:=mul_nonneg t1 (sub_nonneg.2 hle); linarith
   · have:=mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 hle); nlinarith
  rw [hn] at e1
  have a1:(0:ℝ) * (2*π) < n * (2*π):=by
   have:=e1.1; rw [hmk] at this; linarith [b.2]
  have a2:(n:ℝ) * (2*π) < 1 * (2*π):=by
   have:=e1.2; rw [hmj] at this; linarith [b.1]
  have a3:(0:ℝ) < n:=lt_of_mul_lt_mul_right a1 (by linarith)
  have a4:(n:ℝ) < 1:=lt_of_mul_lt_mul_right a2 (by linarith)
  have a5:0 < n:=by exact_mod_cast a3
  have a6:n < 1:=by exact_mod_cast a4
  omega
 set g:ℝ -> ℂ:=fun t => if t ≤ 1 then γ.extend t else c2 t with hg
 have hgc:ContinuousOn g (Icc 0 2):=by
  refine Continuous.continuousOn (Continuous.if_le γ.continuous_extend (by fun_prop)
   continuous_id continuous_const (fun t ht => ?_))
  change t = 1 at ht
  rw [hc2]; simp only [ht]
  rw [γ.extend_one,sub_self,zero_mul,add_zero,hbase k]
 have hg1:∀ t ∈ Icc (0:ℝ) 1,g t = γ.extend t:=fun t ht => by simp only [hg,if_pos ht.2]
 have hg2:∀ t ∈ Icc (1:ℝ) 2,g t = c2 t:=by
  intro t ht
  by_cases h1:t ≤ 1
  · have:t = 1:=le_antisymm h1 ht.1
    subst this
    simp only [hg,if_pos le_rfl,γ.extend_one,hc2,sub_self,zero_mul,add_zero]
    rw [hbase k]
  · simp only [hg,if_neg h1]
 have gnotk:∀ u ∈ Icc (0:ℝ) 1,∀ t ∈ Icc (0:ℝ) 2,g t ≠ D.A k u:=by
  intro u hu t ht e
  rcases le_total t 1 with h1 | h1
  · rw [hg1 t ⟨ht.1,h1⟩] at e
    exact (O.R_sub j (hγR t)).2 (D.arc_sub_K k ⟨u,hu,e.symm⟩)
  · rw [hg2 t ⟨h1,ht.2⟩] at e
    exact c2k t ⟨h1,ht.2⟩ u hu e
 have hgloop:g 0 = g 2:=by
  rw [hg1 0 ⟨le_rfl,zero_le_one⟩,γ.extend_zero,hg2 2 ⟨one_le_two,le_rfl⟩,hbase j]
  simp only [hc2]
  have:mk + (2-1) * (mj + 2*π - mk) = mj + (1:ℤ) * (2*π):=by push_cast; ring
  rw [this,exp_int_two_pi]
 obtain ⟨w,hw⟩:=Inc.exists (f:=fun t => g t - D.A k u1) zero_le_two
  (hgc.sub continuousOn_const) (fun t ht => sub_ne_zero.2 (gnotk u1 hu1I t ht))
 have hw2:Inc (fun t => g t - D.A k u2) 0 2 w:=by
  have:=Inc.homotopy (H:=fun u t:ℝ => g t - D.A k ((u1 + u * (u2 - u1):ℝ):ℂ))
   (a:=0) (b:=2) (v:=w) zero_le_two ?_ ?_ ?_ ?_
  · refine this.congr (fun t _ => ?_)
    rw [one_mul,add_sub_cancel]
  · have h12:u1 ≤ u2:=by rw [hu1,hu2]; linarith
    have hm:∀ u ∈ Icc (0:ℝ) 1,u1 + u * (u2 - u1) ∈ Icc (0:ℝ) 1:=by
     intro u hu
     have a:=mul_nonneg hu.1 (sub_nonneg.2 h12)
     have c:=mul_le_of_le_one_left (sub_nonneg.2 h12) hu.2
     exact ⟨by linarith [hu1I.1],by linarith [hu2I.2]⟩
    refine ContinuousOn.sub (hgc.comp continuousOn_snd (fun p hp => hp.2)) ?_
    exact (D.contReal k).comp (f:=fun p:ℝ × ℝ => u1 + p.1 * (u2 - u1)) (by fun_prop)
     (fun p hp => hm _ hp.1)
  · intro u hu t ht
    have h12:u1 ≤ u2:=by rw [hu1,hu2]; linarith
    have a:=mul_nonneg hu.1 (sub_nonneg.2 h12)
    have c:=mul_le_of_le_one_left (sub_nonneg.2 h12) hu.2
    exact sub_ne_zero.2 (gnotk _ ⟨by linarith [hu1I.1],by linarith [hu2I.2]⟩ t ht)
  · intro u _; change g 0 - _ = g 2 - _; rw [hgloop]
  · refine hw.congr (fun t _ => ?_)
    simp only [zero_mul,add_zero]
 have split:∀ p:ℂ,∀ v full:ℂ,(∀ t ∈ Icc (0:ℝ) 2,f t ≠ p) -> (∀ t ∈ Icc (0:ℝ) 2,g t ≠ p) →
  (‖p‖ ≠ x0) -> Inc (fun t:ℝ => (x0:ℂ) * exp (((mj + 2*π*t:ℝ):ℂ) * I) - p) 0 1 full →
  Inc (fun t => f t - p) 0 2 v -> Inc (fun t => g t - p) 0 2 (v + full):=by
  intro p v full hfp hgp hpx hfull hv
  have hsub1:∀ t ∈ Icc (0:ℝ) 1,t ∈ Icc (0:ℝ) 2:=fun t ht => ⟨ht.1,le_trans ht.2 one_le_two⟩
  have hsub2:∀ t ∈ Icc (1:ℝ) 2,t ∈ Icc (0:ℝ) 2:=fun t ht => ⟨le_trans zero_le_one ht.1,ht.2⟩
  have s1:Icc (0:ℝ) 1 ⊆ Icc 0 2:=Icc_subset_Icc_right one_le_two
  have s2:Icc (1:ℝ) 2 ⊆ Icc 0 2:=Icc_subset_Icc_left zero_le_one
  obtain ⟨v1,h1⟩:=Inc.exists (f:=fun t => f t - p) zero_le_one
   ((hfc.mono s1).sub continuousOn_const) (fun t ht => sub_ne_zero.2 (hfp t (s1 ht)))
  obtain ⟨v2,h2⟩:=Inc.exists (f:=fun t => f t - p) one_le_two
   ((hfc.mono s2).sub continuousOn_const) (fun t ht => sub_ne_zero.2 (hfp t (s2 ht)))
  have hv12:v = v1 + v2:=hv.unique zero_le_two (h1.trans zero_le_one one_le_two h2)
  have h1g:Inc (fun t => g t - p) 0 1 v1:=
   h1.congr (fun t ht => by rw [hf1 t ht,hg1 t ht])
  obtain ⟨v3,h3⟩:=Inc.exists (f:=fun t => g t - p) one_le_two
   ((hgc.mono s2).sub continuousOn_const) (fun t ht => sub_ne_zero.2 (hgp t (s2 ht)))
  have h3g:=h1g.trans zero_le_one one_le_two h3
  have rev:Inc (fun t:ℝ => (x0:ℂ) * exp (((mj + (t) * (mk - mj):ℝ):ℂ) * I) - p) 0 1 (-v2):=by
   have a1:Inc (fun t => f t - p) (1 * (0:ℝ) + 1) (1 * 1 + 1) v2:=by
    have e1:(1:ℝ) * 0 + 1 = 1:=by ring
    have e2:(1:ℝ) * 1 + 1 = 2:=by ring
    rw [e1,e2]; exact h2
   have a2:=(a1.affine zero_le_one).reverse zero_le_one
   refine a2.congr (fun t ht => ?_)
   have:(1:ℝ) * (0 + 1 - t) + 1 ∈ Icc (1:ℝ) 2:=by
    constructor <;> linarith [ht.1,ht.2]
   rw [hf2 _ this]
   congr 4
   ring
  have long:Inc (fun t:ℝ => (x0:ℂ) * exp (((mk + (t) * (mj + 2*π - mk):ℝ):ℂ) * I) - p)
   0 1 v3:=by
   have a1:Inc (fun t => g t - p) (1 * (0:ℝ) + 1) (1 * 1 + 1) v3:=by
    have e1:(1:ℝ) * 0 + 1 = 1:=by ring
    have e2:(1:ℝ) * 1 + 1 = 2:=by ring
    rw [e1,e2]; exact h3
   refine (a1.affine zero_le_one).congr (fun t ht => ?_)
   have:(1:ℝ) * t + 1 ∈ Icc (1:ℝ) 2:=by constructor <;> linarith [ht.1,ht.2]
   rw [hg2 _ this]; simp only [hc2]
   congr 4
   ring
  set F:ℝ -> ℂ:=fun t => (x0:ℂ) * exp (((if t ≤ 1 then mj + t * (mk - mj)
   else mk + (t-1) * (mj + 2*π - mk):ℝ):ℂ) * I) - p with hF
  have Frev:Inc F 0 1 (-v2):=rev.congr (fun t ht => by simp only [hF,if_pos ht.2])
  have Flong:Inc F 1 2 v3:=by
   have a1:Inc (fun t:ℝ => (x0:ℂ) * exp (((mk + (t) * (mj + 2*π - mk):ℝ):ℂ) * I) - p)
    (1 * (1:ℝ) + (-1)) (1 * 2 + (-1)) v3:=by
    have e1:(1:ℝ) * 1 + (-1) = 0:=by ring
    have e2:(1:ℝ) * 2 + (-1) = 1:=by ring
    rw [e1,e2]; exact long
   refine (a1.affine zero_le_one).congr (fun t ht => ?_)
   simp only [hF]
   by_cases h9:t ≤ 1
   · have:t = 1:=le_antisymm h9 ht.1
     subst this
     rw [if_pos le_rfl]; congr 4; ring
   · rw [if_neg h9]; congr 4; ring
  have Fall:=Frev.trans zero_le_one one_le_two Flong
  have hmono:Inc (fun t:ℝ => (x0:ℂ) * exp (((mj + 2*π*t:ℝ):ℂ) * I) - p) 0 1
   (-v2 + v3):=by
   set par:ℝ -> ℝ:=fun t => if t ≤ 1 then mj + t * (mk - mj)
    else mk + (t-1) * (mj + 2*π - mk) with hpar
   have hparc:Continuous par:=by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
     (fun t ht => ?_)
    change t = 1 at ht; subst ht; ring
   have p0:par 0 = mj:=by simp [hpar]
   have p2:par 2 = mj + 2*π:=by
    simp only [hpar,if_neg (show ¬ (2:ℝ) ≤ 1 by norm_num)]; ring
   set H:ℝ -> ℝ -> ℂ:=fun u t => (x0:ℂ)
    * exp ((((1-u) * par t + u * (mj + 2*π*(t/2)):ℝ):ℂ) * I) - p with hH
   have h2F:Inc (H 0) 0 2 (-v2 + v3):=by
    refine Fall.congr (fun t _ => ?_)
    simp only [hF,hH,hpar]; rw [sub_zero,one_mul,zero_mul,add_zero]
   have h2G:=Inc.homotopy (H:=H) (a:=0) (b:=2) (v:=-v2 + v3) zero_le_two
    (by
     refine Continuous.continuousOn ?_
     unfold Function.uncurry
     simp only [hH]
     have:Continuous (fun q:ℝ × ℝ => par q.2):=hparc.comp continuous_snd
     fun_prop)
    (fun u _ t _ e => by
     have h9:=congrArg norm (sub_eq_zero.1 e)
     rw [hcirc] at h9
     exact hpx h9.symm)
    (fun u _ => by
     simp only [hH]
     rw [p0,p2]
     have e1:(1-u) * mj + u * (mj + 2*π*(0/2)) = mj:=by ring
     have e2:(1-u) * (mj + 2*π) + u * (mj + 2*π*(2/2)) = mj + (1:ℤ) * (2*π):=by
      push_cast; ring
     rw [e1,e2,exp_int_two_pi])
    h2F
   have a1:Inc (H 1) (2 * (0:ℝ) + 0) (2 * 1 + 0) (-v2 + v3):=by
    have e1:(2:ℝ) * 0 + 0 = 0:=by ring
    have e2:(2:ℝ) * 1 + 0 = 2:=by ring
    rw [e1,e2]; exact h2G
   refine (a1.affine zero_le_two).congr (fun t _ => ?_)
   simp only [hH]; rw [sub_self,zero_mul,zero_add,one_mul]
   congr 4; ring
  have:=hfull.unique zero_le_one hmono
  have e:v + full = v1 + v3:=by rw [hv12,this]; ring
  rw [e]; exact h3g
 have p1n:‖D.A k u1‖ < x0:=below u1 ⟨hu1I.1,le_rfl⟩
 have p2n:x0 < ‖D.A k u2‖:=above u2 ⟨le_rfl,hu2I.2⟩
 have ne1:u1 ≠ us:=by rw [hu1]; intro e; linarith
 have ne2:u2 ≠ us:=by rw [hu2]; intro e; linarith
 have c1:=(inc_circle (c:=D.A k u1) (m:=mj) hx0m.1).1 p1n
 have c2':=(inc_circle (c:=D.A k u2) (m:=mj) hx0m.1).2 p2n
 have r1:=split _ 0 _ (fnotk u1 hu1I ne1) (gnotk u1 hu1I) p1n.ne c1 I1
 have r2:=split _ 0 _ (fnotk u2 hu2I ne2) (gnotk u2 hu2I) p2n.ne' c2' I2
 have e1:=r1.unique zero_le_two hw
 have e2:=r2.unique zero_le_two hw2
 have:(2:ℂ)*π*I = 0:=by linear_combination e1 - e2
 exact two_pi_I_ne_zero this
lemma R_inj {j k:Fin 6} (h:(O.R j ∩ O.R k).Nonempty):j = k:=by
 obtain ⟨z,hj,hk⟩:=h
 have e:O.R j = O.R k:=by
  unfold R at hj hk ⊢
  rw [connectedComponentIn_eq hj,connectedComponentIn_eq hk]
 by_contra hne
 have hv:j.val ≠ k.val:=fun e => hne (Fin.ext e)
 rcases lt_or_gt_of_ne hv with h | h
 · exact O.disj_aux h (e ▸ O.base_R k)
 · exact O.disj_aux h (e.symm ▸ O.base_R j)
end Origin
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
namespace Origin
variable {D:Data} (O:Origin D)
def U (D:Data) (i:Fin 6):Set ℂ:=D.T i '' {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioc 0 (D.dT i p.1)}
def V (D:Data) (i:Fin 6):Set ℂ:=D.T i '' {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ico (-(D.dT i p.1)) 0}
lemma sub_one_add (i:Fin 6):i - 1 + 1 = i:=sub_add_cancel i 1
lemma memE {i:Fin 6} {p:ℝ × ℝ} (h1:p.1 ∈ Ioo (0:ℝ) 1) (h2:|p.2| ≤ D.dT i p.1) :
 p ∈ D.E i:=⟨Ioo_subset_Icc_self h1,h2⟩
lemma T_mem_Om {i:Fin 6} {p:ℝ × ℝ} (h1:p.1 ∈ Ioo (0:ℝ) 1) (h2:|p.2| ≤ D.dT i p.1)
 (h3:p.2 ≠ 0):D.T i p ∈ D.Om:=by
 have hp:=memE h1 h2
 refine ⟨mem_ball_zero_iff.2 (D.T_norm_lt hp h1.2),fun hK => ?_⟩
 obtain ⟨k,hk⟩:=mem_iUnion.1 hK
 rcases D.T_arc hp hk with h | h
 · exact h3 h
 · exact h1.1.ne' h
lemma U_sub_Om (i:Fin 6):U D i ⊆ D.Om:=by
 rintro z ⟨p,⟨h1,h2⟩,rfl⟩
 exact T_mem_Om h1 (by rw [abs_of_pos h2.1]; exact h2.2) h2.1.ne'
lemma V_sub_Om (i:Fin 6):V D i ⊆ D.Om:=by
 rintro z ⟨p,⟨h1,h2⟩,rfl⟩
 exact T_mem_Om h1 (by rw [abs_of_neg h2.2]; linarith [h2.1]) h2.2.ne
lemma contT (i:Fin 6):ContinuousOn (D.T i) (D.E i):=by
 refine (D.an i).continuousOn.comp (by fun_prop:Continuous fun p:ℝ × ℝ =>
  (p.1:ℂ) + (p.2:ℂ) * I).continuousOn (fun p hp => D.cth_sub (D.E_mem hp))
lemma U_preconn (i:Fin 6):IsPreconnected (U D i):=by
 have e:{p:ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioc 0 (D.dT i p.1)}
  = (fun q:ℝ × ℝ => (q.1,q.2 * D.dT i q.1)) '' (Ioo 0 1 ×ˢ Ioc 0 1):=by
  ext p
  constructor
  · rintro ⟨h1,h2⟩
    have hd:=D.dT_pos i h1
    exact ⟨(p.1,p.2 / D.dT i p.1),⟨h1,div_pos h2.1 hd,(div_le_one hd).2 h2.2⟩,
     Prod.ext rfl (div_mul_cancel₀ _ hd.ne')⟩
  · rintro ⟨q,⟨h1,h2⟩,rfl⟩
    have hd:=D.dT_pos i h1
    exact ⟨h1,mul_pos h2.1 hd,mul_le_of_le_one_left hd.le h2.2⟩
 unfold U
 rw [e,image_image]
 refine (isPreconnected_Ioo.prod isPreconnected_Ioc).image _ ?_
 refine (contT i).comp ?_ (fun q hq => ?_)
 · refine continuousOn_fst.prodMk (continuousOn_snd.mul ?_)
   exact (D.contdT i).comp continuousOn_fst (fun q hq => Ioo_subset_Icc_self hq.1)
 · have hd:=D.dT_pos i hq.1
   refine memE hq.1 ?_
   simp only
   rw [abs_of_pos (mul_pos hq.2.1 hd)]
   exact mul_le_of_le_one_left hd.le hq.2.2
lemma V_preconn (i:Fin 6):IsPreconnected (V D i):=by
 have e:{p:ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ico (-(D.dT i p.1)) 0}
  = (fun q:ℝ × ℝ => (q.1,-(q.2 * D.dT i q.1))) '' (Ioo 0 1 ×ˢ Ioc 0 1):=by
  ext p
  constructor
  · rintro ⟨h1,h2⟩
    have hd:=D.dT_pos i h1
    refine ⟨(p.1,-p.2 / D.dT i p.1),⟨h1,div_pos (neg_pos.2 h2.2) hd,
     (div_le_one hd).2 (by linarith [h2.1])⟩,Prod.ext rfl ?_⟩
    simp only; rw [div_mul_cancel₀ _ hd.ne',neg_neg]
  · rintro ⟨q,⟨h1,h2⟩,rfl⟩
    have hd:=D.dT_pos i h1
    have:=mul_le_of_le_one_left hd.le h2.2
    exact ⟨h1,neg_le_neg this,neg_neg_of_pos (mul_pos h2.1 hd)⟩
 unfold V
 rw [e,image_image]
 refine (isPreconnected_Ioo.prod isPreconnected_Ioc).image _ ?_
 refine (contT i).comp ?_ (fun q hq => ?_)
 · refine continuousOn_fst.prodMk (continuousOn_snd.mul ?_).neg
   exact (D.contdT i).comp continuousOn_fst (fun q hq => Ioo_subset_Icc_self hq.1)
 · have hd:=D.dT_pos i hq.1
   refine memE hq.1 ?_
   simp only
   rw [abs_neg,abs_of_pos (mul_pos hq.2.1 hd)]
   exact mul_le_of_le_one_left hd.le hq.2.2
lemma small_arg {a b:ℝ} (ha:0 < a) (hb:|b| ≤ a/100) :
 |arg ((a:ℂ) + (b:ℂ) * I)| ≤ 1/20:=by
 have hre:((a:ℂ) + (b:ℂ) * I).re = a:=by simp
 have him:((a:ℂ) + (b:ℂ) * I).im = b:=by simp
 have h1:|arg ((a:ℂ) + (b:ℂ) * I)| < π/2:=by
  rw [abs_arg_lt_pi_div_two_iff]; left; rw [hre]; exact ha
 have h2:Real.tan (arg ((a:ℂ) + (b:ℂ) * I)) = b / a:=by rw [tan_arg,hre,him]
 set t:=arg ((a:ℂ) + (b:ℂ) * I)
 have h3:|t| ≤ |Real.tan t|:=by
  rcases le_total 0 t with h | h
  · have h4:t < π/2:=by rw [abs_of_nonneg h] at h1; exact h1
    have:=Real.le_tan h h4
    rw [abs_of_nonneg h,abs_of_nonneg (le_trans h this)]; exact this
  · have h4:-t < π/2:=by rw [abs_of_nonpos h] at h1; exact h1
    have:=Real.le_tan (neg_nonneg.2 h) h4
    rw [Real.tan_neg] at this
    rw [abs_of_nonpos h,abs_of_nonpos (by linarith:Real.tan t ≤ 0)]; exact this
 refine le_trans h3 ?_
 rw [h2,abs_div,abs_of_pos ha,div_le_iff₀ ha]
 linarith
lemma near0 (i:Fin 6) {sg:ℝ} (hsg:sg = 1 ∨ sg = -1) :
 ∃ (t n x e:ℝ),t ∈ Ioo (0:ℝ) 1 ∧ 0 < n ∧ n ≤ D.dT i t ∧ x ∈ Ioo 0 O.ρ ∧ |e| ≤ 1/10 ∧
  D.T i (t,sg * n) = (x:ℂ) * exp (((ang6 i + e:ℝ):ℂ) * I) ∧
  (sg = 1 -> O.θ i x < e) ∧ (sg = -1 -> e < O.θ i x):=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have hc:ContinuousAt (D.A i) 0:=by
  have:=(D.an i _ (D.real_mem z0)).continuousAt
  rwa [ofReal_zero] at this
 have hev:∀ᶠ w in 𝓝 (0:ℂ),D.A i w ∈ ball (0:ℂ) O.ρ:=by
  refine hc.preimage_mem_nhds ?_
  rw [D.zero]; exact ball_mem_nhds _ O.hρ
 obtain ⟨η,hη,hη'⟩:=Metric.eventually_nhds_iff.1 hev
 set t:=min (η/4) (min (O.σ/2) (1/2)) with ht
 have ht0:0 < t:=lt_min (by positivity) (lt_min (by linarith [O.hσ]) (by norm_num))
 have ht1:t ∈ Ioo (0:ℝ) 1:=
  ⟨ht0,lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)⟩
 set n:=min (D.dT i t) (t/100) with hn
 have hn0:0 < n:=lt_min (D.dT_pos i ht1) (by positivity)
 set z:ℂ:=(t:ℂ) + ((sg * n:ℝ):ℂ) * I with hz
 have habs:|sg * n| = n:=by
  rcases hsg with rfl | rfl
  · rw [one_mul,abs_of_pos hn0]
  · rw [neg_one_mul,abs_neg,abs_of_pos hn0]
 have hzn:‖z‖ ≤ t + n:=by
  refine le_trans (norm_add_le _ _) (le_of_eq ?_)
  rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
   habs,abs_of_pos ht0]
 have hnt:n ≤ t/100:=min_le_right _ _
 have hz0:z ≠ 0:=by
  intro h
  have:=congrArg Complex.re h
  simp [hz] at this; linarith
 have hzσ:‖z‖ ≤ O.σ:=by
  have:t ≤ O.σ/2:=le_trans (min_le_right _ _) (min_le_left _ _)
  linarith [O.hσ]
 have harg:|arg z| ≤ 1/20:=small_arg ht0 (by rw [habs]; exact hnt)
 have hAz:‖D.A i z‖ < O.ρ:=by
  have h1:dist z 0 < η:=by
   rw [dist_zero_right]
   have:t ≤ η/4:=min_le_left _ _
   linarith
  have:=hη' h1
  rwa [mem_ball_zero_iff] at this
 have hAz0:0 < ‖D.A i z‖:=by
  rw [norm_pos_iff]
  intro h
  have hzm:z ∈ thickening D.δ I01:=by
   refine D.cth_sub (D.mem_cth (p:=(t,sg * n)) (Ioo_subset_Icc_self ht1) ?_)
   simp only; rw [habs]
   have h5:=le_trans (min_le_left (D.dT i t) (t/100))
    (D.dT_le' i (Ioo_subset_Icc_self ht1))
   linarith [D.ε1,D.hδ]
  have h0m:(0:ℂ) ∈ thickening D.δ I01:=by
   have:=D.real_mem z0; rwa [ofReal_zero] at this
  exact hz0 (D.inj i hzm h0m (by rw [h,D.zero]))
 obtain ⟨e,he,hpol,hsign⟩:=O.off i z hz0 hzσ harg
 have hsign':=hsign hAz.le
 have him:z.im = sg * n:=by simp [hz]
 refine ⟨t,n,‖D.A i z‖,e,ht1,hn0,min_le_left _ _,⟨hAz0,hAz⟩,he,hpol,?_,?_⟩
 · intro h; exact hsign'.1 (by rw [him,h,one_mul]; exact hn0)
 · intro h; exact hsign'.2 (by rw [him,h,neg_one_mul]; linarith)
lemma U_sub_R (i:Fin 6):U D i ⊆ O.R i:=by
 refine O.sub_R (U_preconn i) (U_sub_Om i) ?_
 obtain ⟨t,n,x,e,ht,hn,hnd,hx,he,hT,h1,-⟩:=O.near0 i (Or.inl rfl)
 rw [one_mul] at hT
 refine ⟨D.T i (t,n),⟨(t,n),⟨ht,hn,hnd⟩,rfl⟩,O.wedge_sub_R i ⟨x,ang6 i + e,hx,?_,?_⟩⟩
 · have b1:=abs_le.1 he
   have b2:=abs_le.1 (O.spec (i+1) x (Ioo_subset_Icc_self hx)).2.2.1
   have hp:=Real.pi_gt_three
   simp only [corner]
   exact ⟨by linarith [h1 rfl],by linarith [b1.2,b2.1]⟩
 · rw [hT]; simp [Corner.pt,corner]
lemma V_sub_R (i:Fin 6):V D i ⊆ O.R (i-1):=by
 refine O.sub_R (V_preconn i) (V_sub_Om i) ?_
 obtain ⟨t,n,x,e,ht,hn,hnd,hx,he,hT,-,h2⟩:=O.near0 i (Or.inr rfl)
 rw [neg_one_mul] at hT
 refine ⟨D.T i (t,-n),⟨(t,-n),⟨ht,neg_le_neg hnd,neg_neg_of_pos hn⟩,rfl⟩,
  O.wedge_sub_R (i-1) ⟨x,ang6 (i-1) + π/3 + e,hx,?_,?_⟩⟩
 · have b1:=abs_le.1 he
   have b2:=abs_le.1 (O.spec (i-1) x (Ioo_subset_Icc_self hx)).2.2.1
   have hp:=Real.pi_gt_three
   simp only [corner,sub_one_add]
   exact ⟨by linarith [b1.1,b2.2],by linarith [h2 rfl]⟩
 · rw [hT]
   obtain ⟨m,hm⟩:=ang6_succ (i-1)
   rw [sub_one_add] at hm
   have:ang6 i + e = (ang6 (i-1) + π/3 + e) + m * (2*π):=by rw [hm]; ring
   rw [this,exp_int_two_pi]
   simp [Corner.pt,corner]
def W (D:Data) (i:Fin 6):Set ℂ:={z | z.re ∈ Ioo (0:ℝ) 1 ∧ |z.im| < D.dT i z.re}
lemma isOpen_W (i:Fin 6):IsOpen (W D i):=by
 rw [isOpen_iff_mem_nhds]
 intro z ⟨h1,h2⟩
 have e1:∀ᶠ w:ℂ in 𝓝 z,w.re ∈ Ioo (0:ℝ) 1:=
  continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)
 have hd:ContinuousAt (D.dT i) z.re:=(D.contdT i).continuousAt (Icc_mem_nhds h1.1 h1.2)
 have e2:∀ᶠ w:ℂ in 𝓝 z,|w.im| < D.dT i w.re:=
  (continuous_im.abs.continuousAt).eventually_lt
   (ContinuousAt.comp (g:=D.dT i) hd continuous_re.continuousAt) h2
 filter_upwards [e1,e2] with w a b
 exact ⟨a,b⟩
lemma W_sub_thick (i:Fin 6):W D i ⊆ thickening D.δ I01:=by
 intro z ⟨h1,h2⟩
 have h3:=D.cth_sub (D.mem_cth (p:=(z.re,z.im)) (Ioo_subset_Icc_self h1) (by
  have:=le_trans h2.le (D.dT_le' i (Ioo_subset_Icc_self h1))
  simp only; linarith [D.ε1,D.hδ]))
 rwa [re_add_im] at h3
lemma A_image_nhds (i:Fin 6) {S:Set ℂ} {z:ℂ} (hz:z ∈ thickening D.δ I01)
 (hS:S ∈ 𝓝 z):D.A i '' S ∈ 𝓝 (D.A i z):=by
 have hs:HasStrictDerivAt (D.A i) (deriv (D.A i) z) z:=(D.an i z hz).hasStrictDerivAt
 rw [<-hs.map_nhds_eq (D.der i z hz)]
 exact image_mem_map hS
lemma isOpen_AW (i:Fin 6):IsOpen (D.A i '' W D i):=by
 rw [isOpen_iff_mem_nhds]
 rintro w ⟨z,hz,rfl⟩
 exact A_image_nhds i (W_sub_thick i hz) ((isOpen_W i).mem_nhds hz)
lemma arc_mem_AW (i:Fin 6) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1):D.A i t ∈ D.A i '' W D i:=
 ⟨t,⟨by simpa using ht,by simpa using D.dT_pos i ht⟩,rfl⟩
lemma AW_off (i:Fin 6) {z:ℂ} (hz:z ∈ D.A i '' W D i) (hO:z ∈ D.Om) :
 z ∈ U D i ∨ z ∈ V D i:=by
 obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hz
 have e:D.T i (w.re,w.im) = D.A i w:=by simp [Data.T,re_add_im]
 rw [abs_lt] at h2
 rcases lt_trichotomy w.im 0 with h | h | h
 · exact Or.inr ⟨(w.re,w.im),⟨h1,h2.1.le,h⟩,e⟩
 · refine absurd ?_ hO.2
   have:w = (w.re:ℂ):=by
    apply Complex.ext <;> simp [h]
   rw [this]
   exact D.arc_sub_K i (D.mem_arc i (Ioo_subset_Icc_self h1))
 · exact Or.inl ⟨(w.re,w.im),⟨h1,h,h2.2.le⟩,e⟩
lemma arc_sub_closure {i:Fin 6} {S:Set ℂ} (h:∀ t ∈ Ioo (0:ℝ) 1,D.A i t ∈ closure S) :
 D.arc i ⊆ closure S:=by
 rintro z ⟨t,ht,rfl⟩
 have h01:closure (Ioo (0:ℝ) 1) = Icc 0 1:=closure_Ioo zero_ne_one
 have hc:ContinuousOn (fun t:ℝ => D.A i t) (closure (Ioo (0:ℝ) 1)):=by
  rw [h01]; exact D.contReal i
 have:=hc.image_closure (mem_image_of_mem _ (by rw [h01]; exact ht))
 refine closure_minimal ?_ isClosed_closure this
 rintro w ⟨s,hs,rfl⟩
 exact h s hs
lemma arc_sub_U (i:Fin 6):D.arc i ⊆ closure (U D i):=by
 refine arc_sub_closure (fun t ht => ?_)
 have hd:=D.dT_pos i ht
 have h1:Tendsto (fun n:ℝ => D.T i (t,n)) (𝓝[Ioc 0 (D.dT i t)] 0) (𝓝 (D.A i t)):=by
  have hc:ContinuousAt (fun n:ℝ => D.T i (t,n)) 0:=by
   have e:(t:ℂ) + ((0:ℝ):ℂ) * I = (t:ℂ):=by simp
   have ha:ContinuousAt (D.A i) ((t:ℂ) + ((0:ℝ):ℂ) * I):=by
    rw [e]
    exact (D.an i _ (D.real_mem (Ioo_subset_Icc_self ht))).continuousAt
   exact ContinuousAt.comp (g:=D.A i) (f:=fun n:ℝ => (t:ℂ) + (n:ℂ) * I) ha (by fun_prop)
  have:=hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioc 0 (D.dT i t)))
  rwa [D.T_real] at this
 have:(𝓝[Ioc 0 (D.dT i t)] (0:ℝ)).NeBot:=left_nhdsWithin_Ioc_neBot hd
 refine mem_closure_of_tendsto h1 ?_
 filter_upwards [self_mem_nhdsWithin] with n hn
 exact ⟨(t,n),⟨ht,hn⟩,rfl⟩
lemma arc_sub_V (i:Fin 6):D.arc i ⊆ closure (V D i):=by
 refine arc_sub_closure (fun t ht => ?_)
 have hd:=D.dT_pos i ht
 have h1:Tendsto (fun n:ℝ => D.T i (t,n)) (𝓝[Ico (-(D.dT i t)) 0] 0) (𝓝 (D.A i t)):=by
  have hc:ContinuousAt (fun n:ℝ => D.T i (t,n)) 0:=by
   have e:(t:ℂ) + ((0:ℝ):ℂ) * I = (t:ℂ):=by simp
   have ha:ContinuousAt (D.A i) ((t:ℂ) + ((0:ℝ):ℂ) * I):=by
    rw [e]
    exact (D.an i _ (D.real_mem (Ioo_subset_Icc_self ht))).continuousAt
   exact ContinuousAt.comp (g:=D.A i) (f:=fun n:ℝ => (t:ℂ) + (n:ℂ) * I) ha (by fun_prop)
  have:=hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ico (-(D.dT i t)) 0))
  rwa [D.T_real] at this
 have:(𝓝[Ico (-(D.dT i t)) 0] (0:ℝ)).NeBot:=right_nhdsWithin_Ico_neBot (neg_neg_of_pos hd)
 refine mem_closure_of_tendsto h1 ?_
 filter_upwards [self_mem_nhdsWithin] with n hn
 exact ⟨(t,n),⟨ht,hn⟩,rfl⟩
lemma arc_sub_clR (i:Fin 6):D.arc i ⊆ closure (O.R i):=
 (arc_sub_U i).trans (closure_mono (O.U_sub_R i))
lemma arc_sub_clR' (j:Fin 6):D.arc (j+1) ⊆ closure (O.R j):=by
 refine (arc_sub_V (j+1)).trans (closure_mono ?_)
 have:=O.V_sub_R (j+1)
 rwa [add_sub_cancel_right] at this
lemma R_disj_of {j k:Fin 6} {S:Set ℂ} (h1:S ⊆ O.R k) (h2:(S ∩ O.R j).Nonempty) :
 j = k:=by
 obtain ⟨z,hz,hj⟩:=h2
 exact O.R_inj ⟨z,hj,h1 hz⟩
lemma arc_adj {i j:Fin 6} {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1) (h:D.A i t ∈ closure (O.R j)) :
 i = j ∨ i = j + 1:=by
 obtain ⟨z,hz1,hz2⟩:=mem_closure_iff.1 h _ (isOpen_AW i) (arc_mem_AW i ht)
 rcases AW_off i hz1 (O.R_sub j hz2) with h | h
 · exact Or.inl (O.R_disj_of (O.U_sub_R i) ⟨z,h,hz2⟩).symm
 · have:=O.R_disj_of (O.V_sub_R i) ⟨z,h,hz2⟩
   right; rw [this,sub_add_cancel]
lemma punct {z:ℂ} (hz:‖z‖ < O.ρ) (hK:z ∉ D.K):∃ j,z ∈ (O.corner j).wedge:=by
 set x:=‖z‖ with hx
 have hx0:0 < x:=by
  rw [hx,norm_pos_iff]; rintro rfl; exact hK D.zero_mem_K
 have hxI:x ∈ Icc 0 O.ρ:=⟨hx0.le,hz.le⟩
 set lo:Fin 6 -> ℝ:=fun j => ang6 j + O.θ j x with hlo
 set φ:=toIcoMod Real.two_pi_pos (lo 0) (arg z) with hφ
 have hφI:=toIcoMod_mem_Ico Real.two_pi_pos (lo 0) (arg z)
 rw [<-hφ] at hφI
 have hzφ:z = (x:ℂ) * exp ((φ:ℂ) * I):=by
  have h1:exp ((φ:ℂ) * I) = exp ((arg z:ℂ) * I):=by
   have:arg z = φ + (toIcoDiv Real.two_pi_pos (lo 0) (arg z)) * (2*π):=by
    rw [hφ,<-zsmul_eq_mul,toIcoMod_add_toIcoDiv_zsmul]
   conv_rhs => rw [this]
   rw [exp_int_two_pi]
  rw [h1,hx,norm_mul_exp_arg_mul_I]
 have hne:∀ j,φ ≠ lo j:=by
  intro j e
  have h:=(O.spec j x hxI)
  have:z = D.A j (O.s j x):=by rw [h.2.2.2,hzφ,e]
  exact hK (this ▸ D.arc_sub_K j (D.mem_arc j
   ⟨h.1.1,le_trans h.1.2 O.hσ1.le⟩))
 set S:=Finset.univ.filter (fun j:Fin 6 => lo j ≤ φ) with hS
 have hSne:S.Nonempty:=⟨0,by simp [hS,hφI.1]⟩
 set j:=S.max' hSne with hj
 have hjS:lo j ≤ φ:=(Finset.mem_filter.1 (S.max'_mem hSne)).2
 have hlt:lo j < φ:=lt_of_le_of_ne hjS (fun e => hne j e.symm)
 refine ⟨j,x,φ,⟨hx0,hz⟩,⟨hlt,?_⟩,?_⟩
 · change φ < ang6 j + π/3 + O.θ (j+1) x
   by_cases h5:j = 5
   · have:ang6 j + π/3 + O.θ (j+1) x = lo 0 + 2*π:=by
      rw [h5]
      have:(5:Fin 6) + 1 = 0:=by decide
      rw [this]; simp only [hlo,ang6]
      rw [show ((5:Fin 6).val:ℝ) = 5 by norm_num [show (5:Fin 6).val = 5 from rfl],
       show ((0:Fin 6).val:ℝ) = 0 by simp]
      ring
     rw [this]; exact hφI.2
   · have hj5:j.val < 5:=by
      have:=j.isLt
      have:j.val ≠ 5:=fun e => h5 (Fin.ext e)
      omega
     have hsucc:(j+1).val = j.val + 1:=by
      rw [Fin.val_add_one_of_lt]; exact Fin.lt_last_iff_ne_last.2 h5
     have:ang6 j + π/3 + O.θ (j+1) x = lo (j+1):=by
      simp only [hlo,ang6,hsucc]; push_cast; ring
     rw [this]
     by_contra hc
     push Not at hc
     have hmem:j+1 ∈ S:=Finset.mem_filter.2 ⟨Finset.mem_univ _,hc⟩
     have:=S.le_max' _ hmem
     rw [<-hj] at this
     have:(j+1).val ≤ j.val:=this
     omega
 · simpa [Corner.pt,corner] using hzφ
lemma wedge_eq (j:Fin 6):O.R j ∩ ball 0 O.ρ = (O.corner j).wedge:=by
 apply subset_antisymm
 · rintro z ⟨hR,hb⟩
   obtain ⟨k,hk⟩:=O.punct (mem_ball_zero_iff.1 hb) (O.R_sub j hR).2
   have:=O.R_inj ⟨z,hR,O.wedge_sub_R k hk⟩
   rwa [this]
 · intro z hz
   refine ⟨O.wedge_sub_R j hz,?_⟩
   have:=((O.corner j).mem_wedge.1 hz).1.2
   rw [mem_ball_zero_iff]
   simpa [corner] using this
lemma cover {z:ℂ} (hz:z ∈ D.Om):∃ j,z ∈ O.R j:=by
 set C:=connectedComponentIn D.Om z with hC
 have hzC:z ∈ C:=mem_connectedComponentIn hz
 have hCo:IsOpen C:=D.isOpen_Om.connectedComponentIn
 have hCsub:C ⊆ D.Om:=connectedComponentIn_subset _ _
 have eqR:∀ k,(C ∩ O.R k).Nonempty -> ∃ j,z ∈ O.R j:=by
  rintro k ⟨w,hwC,hwR⟩
  refine ⟨k,?_⟩
  have h1:C = connectedComponentIn D.Om w:=connectedComponentIn_eq hwC
  have h2:O.R k = connectedComponentIn D.Om w:=connectedComponentIn_eq hwR
  rw [h2,<-h1]; exact hzC
 have:∃ w ∈ closure C,w ∈ D.K ∧ w ∈ ball (0:ℂ) 1:=by
  by_contra hcon
  push Not at hcon
  have hcl:closure C ∩ ball 0 1 ⊆ C:=by
   rintro w ⟨hw,hb⟩
   have hwO:w ∈ D.Om:=⟨hb,fun hK => hcon w hw hK hb⟩
   have h1:IsPreconnected (insert w C):=by
    refine isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) ?_
    exact insert_subset hw subset_closure
   have:=h1.subset_connectedComponentIn (mem_insert_of_mem _ hzC)
    (insert_subset hwO hCsub)
   exact this (mem_insert _ _)
  have hball:ball (0:ℂ) 1 ⊆ C:=by
   refine (convex_ball (0:ℂ) 1).isPreconnected.subset_of_closure_inter_subset hCo ?_ hcl
   exact ⟨z,(hCsub hzC).1,hzC⟩
  exact (hCsub (hball (mem_ball_self one_pos))).2 D.zero_mem_K
 obtain ⟨w,hwc,hwK,hwb⟩:=this
 obtain ⟨i,t,ht,e⟩:=mem_iUnion.1 hwK
 simp only at e
 have ht1:t < 1:=by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [<-e,h,ofReal_one,mem_ball_zero_iff,D.one] at hwb
    exact absurd hwb (lt_irrefl _)
  · exact h
 rcases eq_or_lt_of_le ht.1 with h0 | h0
 · have hw0:w = 0:=by rw [<-e,<-h0,ofReal_zero,D.zero]
   rw [hw0] at hwc
   obtain ⟨v,hvb,hvC⟩:=mem_closure_iff.1 hwc _ isOpen_ball (mem_ball_self O.hρ)
   obtain ⟨k,hk⟩:=O.punct (mem_ball_zero_iff.1 hvb) (hCsub hvC).2
   exact eqR k ⟨v,hvC,O.wedge_sub_R k hk⟩
 · have htm:t ∈ Ioo (0:ℝ) 1:=⟨h0,ht1⟩
   obtain ⟨v,hv1,hv2⟩:=mem_closure_iff.1 hwc _ (isOpen_AW i) (e ▸ arc_mem_AW i htm)
   rcases AW_off i hv1 (hCsub hv2) with h | h
   · exact eqR i ⟨v,hv2,O.U_sub_R i h⟩
   · exact eqR _ ⟨v,hv2,O.V_sub_R i h⟩
end Origin
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
lemma exp_I_add_pi (x:ℝ):exp (((x + π:ℝ):ℂ) * I) = -exp ((x:ℂ) * I):=by
 push_cast; rw [add_mul,exp_add,exp_pi_mul_I]; ring
lemma normSq_one_add (x u:ℝ) :
 normSq (1 + (x:ℂ) * exp (((π + u:ℝ):ℂ) * I)) = 1 - 2 * x * Real.cos u + x^2:=by
 rw [exp_mul_I,<-ofReal_cos,<-ofReal_sin,add_comm π u,Real.cos_add_pi,Real.sin_add_pi]
 simp only [normSq_apply,add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im,
  I_re,I_im]
 linear_combination x^2 * (Real.sin_sq_add_cos_sq u)
lemma disc_iff {p:ℂ} {ψ x u:ℝ} (hp:exp ((ψ:ℂ) * I) = p) (hx:0 < x) (hx2:x < 2)
 (hu:|u| ≤ π) :
 ‖p + (x:ℂ) * exp (((ψ + π + u:ℝ):ℂ) * I)‖ < 1 ↔ |u| < Real.arccos (x/2):=by
 have e:p + (x:ℂ) * exp (((ψ + π + u:ℝ):ℂ) * I)
  = p * (1 + (x:ℂ) * exp (((π + u:ℝ):ℂ) * I)):=by
  have:((ψ + π + u:ℝ):ℂ) * I = (ψ:ℂ) * I + ((π + u:ℝ):ℂ) * I:=by
   push_cast; ring
  rw [this,exp_add,hp]; ring
 have hpn:‖p‖ = 1:=by rw [<-hp,norm_exp_ofReal_mul_I]
 rw [e,norm_mul,hpn,one_mul]
 have h1:‖1 + (x:ℂ) * exp (((π + u:ℝ):ℂ) * I)‖ < 1 ↔
  normSq (1 + (x:ℂ) * exp (((π + u:ℝ):ℂ) * I)) < 1:=by
  rw [normSq_eq_norm_sq,sq_lt_one_iff₀ (norm_nonneg _)]
 rw [h1,normSq_one_add]
 have h2:1 - 2 * x * Real.cos u + x^2 < 1 ↔ x/2 < Real.cos u:=by
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
 rw [h2,<-Real.cos_abs u]
 have h3:x/2 ∈ Icc (-1:ℝ) 1:=⟨by linarith,by linarith⟩
 have h4:|u| ∈ Icc 0 π:=⟨abs_nonneg _,hu⟩
 have h5:=Real.strictAntiOn_arccos.lt_iff_gt (Real.cos_mem_Icc |u|) h3
 rw [Real.arccos_cos h4.1 h4.2] at h5
 exact h5.symm
namespace Origin
variable {D:Data} (O:Origin D)
def p (D:Data) (j:Fin 6):ℂ:=D.A j 1
noncomputable def ψ (D:Data) (j:Fin 6):ℝ:=arg (p D j)
lemma norm_p (j:Fin 6):‖p D j‖ = 1:=D.one j
lemma exp_ψ (j:Fin 6):exp ((ψ D j:ℂ) * I) = p D j:=by
 have:=norm_mul_exp_arg_mul_I (p D j)
 rwa [norm_p,ofReal_one,one_mul] at this
lemma p_inj {i j:Fin 6} (h:p D i = p D j):i = j:=by
 by_contra hij
 exact D.disj i j hij 1 ⟨one_pos,le_rfl⟩ 1 ⟨one_pos,le_rfl⟩ (by rw [ofReal_one]; exact h)
lemma radial (j:Fin 6):0 ≤ (deriv (D.A j) 1 / p D j).re:=by
 have z1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 have hd:HasDerivAt (D.A j) (deriv (D.A j) 1) ((1:ℝ):ℂ):=by
  rw [ofReal_one]
  have:=(D.an j _ (D.real_mem z1)).differentiableAt.hasDerivAt
  rwa [ofReal_one] at this
 have h2:=hd.comp_ofReal.norm_sq
 have h3:0 ≤ 2 * inner ℝ (D.A j ((1:ℝ):ℂ)) (deriv (D.A j) 1):=by
  have h4:=(hasDerivAt_iff_tendsto_slope.1 h2).mono_left
   (nhdsWithin_mono (1:ℝ) (fun t (ht:t ∈ Iio (1:ℝ)) => ne_of_lt ht))
  refine ge_of_tendsto h4 ?_
  have:Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ):=Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [this] with t ht
  rw [slope_def_field]
  refine div_nonneg_of_nonpos ?_ (by linarith [ht.2])
  have h5:=D.lt j t ht
  have h6:‖D.A j ((1:ℝ):ℂ)‖ = 1:=by rw [ofReal_one]; exact D.one j
  rw [h6]
  have h7:=norm_nonneg (D.A j t)
  nlinarith
 rw [Complex.inner,ofReal_one] at h3
 have e:deriv (D.A j) 1 / p D j = deriv (D.A j) 1 * conj (p D j):=by
  rw [div_eq_mul_inv,inv_def,normSq_eq_norm_sq,norm_p]; simp
 rw [e]
 have:(conj (D.A j 1) * deriv (D.A j) 1).re = (deriv (D.A j) 1 * conj (p D j)).re:=by
  rw [mul_comm]; rfl
 have h8:0 ≤ (deriv (D.A j) 1 * conj (D.A j 1)).re:=by linarith
 exact h8
structure Tip (O:Origin D) (j:Fin 6) where
 r:ℝ
 a:ℝ -> ℝ
 hr:0 < r
 hr1:r ≤ 1/4
 ac:ContinuousOn a (Icc 0 r)
 inside:∀ x ∈ Ioo 0 r,|a x - ψ D j - π| < Real.arccos (x/2)
 arcpt:∀ x ∈ Ioo 0 r,∃ t ∈ Ioo (0:ℝ) 1,D.A j t = p D j + x * exp ((a x:ℂ) * I)
 only:∀ k,∀ t ∈ Icc (0:ℝ) 1,‖D.A k t - p D j‖ ∈ Ioo 0 r →
  D.A k t = p D j + (‖D.A k t - p D j‖:ℂ) * exp ((a ‖D.A k t - p D j‖:ℂ) * I)
 left:∃ z ∈ U D j,∃ x φ:ℝ,x ∈ Ioo 0 r ∧ ψ D j + π - Real.arccos (x/2) < φ ∧ φ < a x ∧
  z = p D j + x * exp ((φ:ℂ) * I)
 right:∃ z ∈ V D j,∃ x φ:ℝ,x ∈ Ioo 0 r ∧ a x < φ ∧ φ < ψ D j + π + Real.arccos (x/2) ∧
  z = p D j + x * exp ((φ:ℂ) * I)
lemma tip_ex (j:Fin 6):Nonempty (Tip O j):=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have z1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 set P:=p D j with hP
 set r0:=min D.δ (1/2) with hr0
 have hr00:0 < r0:=lt_min D.hδ (by norm_num)
 set B:ℂ -> ℂ:=fun w => D.A j (1 - w) - P with hB
 have hmem:∀ w ∈ ball (0:ℂ) r0,1 - w ∈ thickening D.δ I01:=by
  intro w hw
  refine D.mem_thick z1 ?_
  rw [ofReal_one,dist_eq_norm,sub_sub_cancel_left,norm_neg]
  exact lt_of_lt_of_le (mem_ball_zero_iff.1 hw) (min_le_left _ _)
 have hBan:AnalyticOnNhd ℂ B (ball 0 r0):=fun w hw =>
  (AnalyticAt.comp (g:=D.A j) (f:=fun w => 1 - w) (D.an j _ (hmem w hw))
   (analyticAt_const.sub analyticAt_id)).sub analyticAt_const
 have hB0:B 0 = 0:=by simp [hB,hP,p]
 have h1m:(1:ℂ) ∈ thickening D.δ I01:=by
  have:=D.real_mem z1; rwa [ofReal_one] at this
 have hdB:deriv B 0 = -deriv (D.A j) 1:=by
  have h1:HasDerivAt (D.A j) (deriv (D.A j) 1) (1 - 0):=by
   rw [sub_zero]; exact (D.an j _ h1m).differentiableAt.hasDerivAt
  have h2:=(h1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_sub 1)).sub_const P
  rw [mul_neg_one] at h2
  exact h2.deriv
 have hA':deriv (D.A j) 1 ≠ 0:=D.der j _ h1m
 have hdB0:deriv B 0 ≠ 0:=by rw [hdB]; exact neg_ne_zero.2 hA'
 obtain ⟨σ,hσ,hσr,ρ,hρ,s,θ,sc,θc,spec,uniq,off⟩:=polar B r0 hr00 hBan hB0 hdB0
 have hσ2:σ < 1/2:=lt_of_lt_of_le hσr (min_le_right _ _)
 set q:=deriv (D.A j) 1 / P with hq
 have hPn:‖P‖ = 1:=norm_p j
 have hP0:P ≠ 0:=norm_pos_iff.1 (by rw [hPn]; exact one_pos)
 have hq0:q ≠ 0:=div_ne_zero hA' hP0
 have hqa:|arg q| ≤ π/2:=abs_arg_le_pi_div_two_iff.2 (radial j)
 set β:=ψ D j + π + arg q with hβ
 have hdir:∀ x:ℝ,exp (((arg (deriv B 0) + x:ℝ):ℂ) * I)
  = exp (((β + x:ℝ):ℂ) * I):=by
  intro x
  have h1:exp ((arg (deriv B 0):ℂ) * I) = exp ((β:ℂ) * I):=by
   have h2:=norm_mul_exp_arg_mul_I (deriv B 0)
   have h3:=norm_mul_exp_arg_mul_I q
   have hqn:‖q‖ = ‖deriv B 0‖:=by rw [hq,norm_div,hPn,div_one,hdB,norm_neg]
   have h4:exp ((β:ℂ) * I) = -(P * exp ((arg q:ℂ) * I)):=by
    have:((β:ℝ):ℂ) * I = (ψ D j:ℂ) * I + π * I + (arg q:ℂ) * I:=by
     rw [hβ]; push_cast; ring
    rw [this,exp_add,exp_add,exp_pi_mul_I,exp_ψ,<-hP]; ring
   have hn:(‖deriv B 0‖:ℂ) ≠ 0:=by exact_mod_cast (norm_pos_iff.2 hdB0).ne'
   refine mul_left_cancel₀ hn ?_
   rw [h2,h4,mul_neg,mul_left_comm,<-hqn,h3,hq,mul_div_cancel₀ _ hP0,hdB]
  push_cast
  rw [add_mul,add_mul,exp_add,exp_add,h1]
 set a:ℝ -> ℝ:=fun x => β + θ x with ha
 have s0:s 0 = 0:=by
  have h:=spec 0 ⟨le_rfl,hρ.le⟩
  have hs0:((s 0:ℝ):ℂ) ∈ ball (0:ℂ) r0:=by
   rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_of_nonneg h.1.1]
   exact lt_of_le_of_lt h.1.2 hσr
  have h1:B (s 0) = 0:=norm_eq_zero.1 h.2.1
  rw [hB,sub_eq_zero] at h1
  have h2:=D.inj j (hmem _ hs0) h1m h1
  have:((s 0:ℝ):ℂ) = 0:=by linear_combination -h2
  exact_mod_cast this
 have far1:∀ k:{k:Fin 6 // k ≠ j},∃ μ > 0,∀ t ∈ Icc (0:ℝ) 1,μ ≤ ‖D.A k t - P‖:=by
  rintro ⟨k,hk⟩
  obtain ⟨t0,ht0,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
   (((D.contReal k).sub continuousOn_const (s:=Icc (0:ℝ) 1) (g:=fun _ => P)).norm)
  refine ⟨_,norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_),fun t ht => hmin ht⟩
  have h:=(D.ne_of hk ht0 z1 (by rw [ofReal_one]; exact e)).2
  exact one_ne_zero h
 choose μ hμ hμ' using far1
 have:Nonempty {k:Fin 6 // k ≠ j}:=by
  by_cases h:j = 0
  · exact ⟨⟨1,by rw [h]; decide⟩⟩
  · exact ⟨⟨0,fun e => h e.symm⟩⟩
 obtain ⟨k0,hk0⟩:=Finite.exists_min μ
 have far2:∃ ν > 0,∀ t ∈ Icc (0:ℝ) (1 - σ),ν ≤ ‖D.A j t - P‖:=by
  have hsub:Icc (0:ℝ) (1 - σ) ⊆ Icc 0 1:=Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨t0,ht0,hmin⟩:=isCompact_Icc.exists_isMinOn
   (nonempty_Icc.2 (by linarith:(0:ℝ) ≤ 1 - σ))
   ((((D.contReal j).mono hsub).sub continuousOn_const
    (s:=Icc (0:ℝ) (1-σ)) (g:=fun _ => P)).norm)
  refine ⟨_,norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_),fun t ht => hmin ht⟩
  have h:=D.inj_real (hsub ht0) z1 (by rw [ofReal_one]; exact e)
  linarith [ht0.2]
 obtain ⟨ν,hν,hν'⟩:=far2
 set r:=min (min ρ (1/4)) (min (μ k0) ν) with hr
 have hr0':0 < r:=lt_min (lt_min hρ (by norm_num)) (lt_min (hμ k0) hν)
 have hrρ:r ≤ ρ:=le_trans (min_le_left _ _) (min_le_left _ _)
 have hr14:r ≤ 1/4:=le_trans (min_le_left _ _) (min_le_right _ _)
 have hrμ:r ≤ μ k0:=le_trans (min_le_right _ _) (min_le_left _ _)
 have hrν:r ≤ ν:=le_trans (min_le_right _ _) (min_le_right _ _)
 have arcpt:∀ x ∈ Ioo 0 r,∃ t ∈ Ioo (0:ℝ) 1,D.A j t = P + x * exp ((a x:ℂ) * I):=by
  intro x hx
  have hxI:x ∈ Icc 0 ρ:=⟨hx.1.le,le_trans hx.2.le hrρ⟩
  have h:=spec x hxI
  have hs:0 < s x:=by
   refine lt_of_le_of_ne h.1.1 (fun e => ?_)
   have:=h.2.1
   rw [<-e,ofReal_zero,hB0,norm_zero] at this
   exact hx.1.ne this
  refine ⟨1 - s x,⟨by linarith [h.1.2],by linarith⟩,?_⟩
  have e:=h.2.2.2
  rw [hdir] at e
  change D.A j (1 - (s x:ℂ)) - P = _ at e
  push_cast
  rw [sub_eq_iff_eq_add'] at e
  simpa only [ha] using e
 have inside:∀ x ∈ Ioo 0 r,|a x - ψ D j - π| < Real.arccos (x/2):=by
  intro x hx
  obtain ⟨t,ht,e⟩:=arcpt x hx
  have h1:=D.lt j t ht
  have hu:a x - ψ D j - π = arg q + θ x:=by simp only [ha,hβ]; ring
  have hθ:=(spec x ⟨hx.1.le,le_trans hx.2.le hrρ⟩).2.2.1
  have hπ:|arg q + θ x| ≤ π:=by
   refine le_trans (abs_add_le _ _) ?_
   linarith [Real.pi_gt_three]
  rw [hu]
  refine (disc_iff (exp_ψ (D:=D) j) hx.1 (by linarith [hx.2]) hπ).1 ?_
  rw [<-hP]
  have:ψ D j + π + (arg q + θ x) = a x:=by rw [<-hu]; ring
  rw [this,<-e]; exact h1
 have only:∀ k,∀ t ∈ Icc (0:ℝ) 1,‖D.A k t - P‖ ∈ Ioo 0 r →
  D.A k t = P + (‖D.A k t - P‖:ℂ) * exp ((a ‖D.A k t - P‖:ℂ) * I):=by
  intro k t ht hx
  have hkj:k = j:=by
   by_contra h
   have h1:=hμ' ⟨k,h⟩ t ht
   linarith [hk0 ⟨k,h⟩,hx.2]
  subst hkj
  have htσ:1 - σ < t:=by
   by_contra h
   push Not at h
   linarith [hν' t ⟨ht.1,h⟩,hx.2]
  have e1:B ((1 - t:ℝ):ℂ) = D.A k t - P:=by simp [hB]
  have h2:=uniq (1 - t) ⟨by linarith [ht.2],by linarith⟩ (by
   rw [e1]; exact le_trans hx.2.le hrρ)
  rw [e1] at h2
  have h3:=(spec _ ⟨hx.1.le,le_trans hx.2.le hrρ⟩).2.2.2
  rw [hdir,h2,e1,sub_eq_iff_eq_add'] at h3
  simpa only [ha] using h3
 have side:∀ sg:ℝ,sg = 1 ∨ sg = -1 -> ∃ t n x e:ℝ,t ∈ Ioo (0:ℝ) 1 ∧ 0 < n ∧
  n ≤ D.dT j t ∧ x ∈ Ioo 0 r ∧ |e| ≤ 1/10 ∧
  D.T j (t,sg * n) = P + (x:ℂ) * exp (((β + e:ℝ):ℂ) * I) ∧
  (sg = 1 -> e < θ x) ∧ (sg = -1 -> θ x < e):=by
  intro sg hsg
  have hc:ContinuousAt B 0:=(hBan 0 (mem_ball_self hr00)).continuousAt
  have hev:∀ᶠ w in 𝓝 (0:ℂ),B w ∈ ball (0:ℂ) r:=by
   refine hc.preimage_mem_nhds ?_
   rw [hB0]; exact ball_mem_nhds _ hr0'
  obtain ⟨η,hη,hη'⟩:=Metric.eventually_nhds_iff.1 hev
  set s0:=min (η/4) (σ/2) with hs0d
  have hs00:0 < s0:=lt_min (by positivity) (by positivity)
  have hs0σ:s0 ≤ σ/2:=min_le_right _ _
  set t:=1 - s0 with htd
  have ht:t ∈ Ioo (0:ℝ) 1:=⟨by linarith,by linarith⟩
  set n:=min (D.dT j t) (s0/100) with hnd
  have hn0:0 < n:=lt_min (D.dT_pos j ht) (by positivity)
  have hns:n ≤ s0/100:=min_le_right _ _
  set w:ℂ:=(s0:ℂ) + ((-(sg * n):ℝ):ℂ) * I with hw
  have habs:|-(sg * n)| = n:=by
   rcases hsg with rfl | rfl
   · rw [one_mul,abs_neg,abs_of_pos hn0]
   · rw [neg_one_mul,neg_neg,abs_of_pos hn0]
  have hwn:‖w‖ ≤ s0 + n:=by
   refine le_trans (norm_add_le _ _) (le_of_eq ?_)
   rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    habs,abs_of_pos hs00]
  have hw0:w ≠ 0:=by
   intro h
   have:=congrArg Complex.re h
   simp [hw] at this; linarith
  have hwσ:‖w‖ ≤ σ:=by linarith
  have harg:|arg w| ≤ 1/20:=small_arg hs00 (by rw [habs]; exact hns)
  have hwr:w ∈ ball (0:ℂ) r0:=mem_ball_zero_iff.2 (lt_of_le_of_lt hwσ hσr)
  have hBr:‖B w‖ < r:=by
   have h1:dist w 0 < η:=by
    rw [dist_zero_right]
    have:s0 ≤ η/4:=min_le_left _ _
    linarith
   have:=hη' h1
   rwa [mem_ball_zero_iff] at this
  have hB00:0 < ‖B w‖:=by
   rw [norm_pos_iff]
   intro h
   change D.A j (1 - w) - P = 0 at h
   rw [sub_eq_zero] at h
   have h2:=D.inj j (hmem w hwr) h1m h
   exact hw0 (by linear_combination -h2)
  obtain ⟨e,he,hpol,hsign⟩:=off w hw0 hwσ harg
  have hsign':=hsign (le_trans hBr.le hrρ)
  have him:w.im = -(sg * n):=by simp [hw]
  have hT:D.T j (t,sg * n) = D.A j (1 - w):=by
   simp only [Data.T,hw,htd]
   congr 1
   push_cast; ring
  refine ⟨t,n,‖B w‖,e,ht,hn0,min_le_left _ _,⟨hB00,hBr⟩,he,?_,?_,?_⟩
  · rw [hT,<-hdir,<-hpol]; simp [hB]
  · intro h; exact hsign'.2 (by rw [him,h,one_mul]; linarith)
  · intro h; exact hsign'.1 (by rw [him,h,neg_one_mul,neg_neg]; exact hn0)
 have angle:∀ (z:ℂ),z ∈ D.Om -> ∀ x e:ℝ,x ∈ Ioo 0 r -> |e| ≤ 1/10 →
  z = P + (x:ℂ) * exp (((β + e:ℝ):ℂ) * I) -> |β + e - ψ D j - π| < Real.arccos (x/2):=by
  intro z hz x e hx he ez
  have hu:β + e - ψ D j - π = arg q + e:=by simp only [hβ]; ring
  have hπ:|arg q + e| ≤ π:=by
   refine le_trans (abs_add_le _ _) ?_
   linarith [Real.pi_gt_three]
  rw [hu]
  refine (disc_iff (exp_ψ (D:=D) j) hx.1 (by linarith [hx.2]) hπ).1 ?_
  rw [<-hP]
  have:ψ D j + π + (arg q + e) = β + e:=by rw [<-hu]; ring
  rw [this,<-ez]; exact mem_ball_zero_iff.1 hz.1
 refine ⟨⟨r,a,hr0',hr14,?_,inside,arcpt,only,?_,?_⟩⟩
 · exact continuousOn_const.add (θc.mono (Icc_subset_Icc le_rfl hrρ))
 · obtain ⟨t,n,x,e,ht,hn0,hnd,hx,he,hT,h1,-⟩:=side 1 (Or.inl rfl)
   rw [one_mul] at hT
   have hz:D.T j (t,n) ∈ U D j:=⟨(t,n),⟨ht,hn0,hnd⟩,rfl⟩
   have hb:=abs_lt.1 (angle _ (U_sub_Om j hz) x e hx he hT)
   refine ⟨_,hz,x,β + e,hx,by rw [<-hP] at *; linarith [hb.1],?_,hT⟩
   have:=h1 rfl
   simp only [ha]; linarith
 · obtain ⟨t,n,x,e,ht,hn0,hnd,hx,he,hT,-,h2⟩:=side (-1) (Or.inr rfl)
   rw [neg_one_mul] at hT
   have hz:D.T j (t,-n) ∈ V D j:=
    ⟨(t,-n),⟨ht,neg_le_neg hnd,neg_neg_of_pos hn0⟩,rfl⟩
   have hb:=abs_lt.1 (angle _ (V_sub_Om j hz) x e hx he hT)
   refine ⟨_,hz,x,β + e,hx,?_,by linarith [hb.2],hT⟩
   have:=h2 rfl
   simp only [ha]; linarith
end Origin
end PZ
namespace PZ
open Set Metric Filter Complex
open scoped Topology Real ComplexConjugate
lemma exp_sub_one_polar (u:ℝ) :
 exp ((u:ℂ) * I) - 1 = ((2 * Real.sin (u/2):ℝ):ℂ) * exp (((π/2 + u/2:ℝ):ℂ) * I):=by
 rw [exp_mul_I,exp_mul_I,<-ofReal_cos,<-ofReal_sin,<-ofReal_cos,<-ofReal_sin,
  add_comm (π/2),Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
 have h1:Real.cos u = 1 - 2 * Real.sin (u/2)^2:=by
  have h:=Real.cos_two_mul (u/2)
  rw [show 2 * (u/2) = u by ring] at h
  linear_combination h + 2 * Real.sin_sq_add_cos_sq (u/2)
 have h2:Real.sin u = 2 * Real.sin (u/2) * Real.cos (u/2):=by
  have h:=Real.sin_two_mul (u/2)
  rwa [show 2 * (u/2) = u by ring] at h
 rw [h1,h2]; push_cast; ring
namespace Origin
variable {D:Data} {O:Origin D} (T:∀ j,Tip O j)
noncomputable def cP (j:Fin 6):Corner where
 q:=p D j
 r:=(T j).r
 lo x:=ψ D j + π - Real.arccos (x/2)
 hi:=(T j).a
 hr:=(T j).hr
 clo:=by fun_prop
 chi:=(T j).ac
 lt x hx:=by have:=abs_lt.1 ((T j).inside x hx); linarith [this.1]
 wide x hx:=by
  have h1:=abs_lt.1 ((T j).inside x hx)
  have h2:=Real.arccos_le_pi_div_two.2 (by linarith [hx.1]:(0:ℝ) ≤ x/2)
  linarith [h1.2,Real.pi_pos]
noncomputable def cM (j:Fin 6):Corner where
 q:=p D j
 r:=(T j).r
 lo:=(T j).a
 hi x:=ψ D j + π + Real.arccos (x/2)
 hr:=(T j).hr
 clo:=(T j).ac
 chi:=by fun_prop
 lt x hx:=by have:=abs_lt.1 ((T j).inside x hx); linarith [this.2]
 wide x hx:=by
  have h1:=abs_lt.1 ((T j).inside x hx)
  have h2:=Real.arccos_le_pi_div_two.2 (by linarith [hx.1]:(0:ℝ) ≤ x/2)
  linarith [h1.1,Real.pi_pos]
lemma sector_Om {j:Fin 6} {x φ:ℝ} (hx:x ∈ Ioo 0 (T j).r)
 (h1:|φ - ψ D j - π| < Real.arccos (x/2)) (h2:φ ≠ (T j).a x) :
 p D j + (x:ℂ) * exp ((φ:ℂ) * I) ∈ D.Om:=by
 have hx2:x < 2:=by linarith [hx.2,(T j).hr1]
 have hπ:|φ - ψ D j - π| ≤ π:=le_trans h1.le (Real.arccos_le_pi _)
 have hn:‖p D j + (x:ℂ) * exp ((φ:ℂ) * I)‖ < 1:=by
  have h:=(disc_iff (exp_ψ (D:=D) j) hx.1 hx2 hπ).2 h1
  rwa [show ψ D j + π + (φ - ψ D j - π) = φ by ring] at h
 refine ⟨mem_ball_zero_iff.2 hn,fun hK => ?_⟩
 obtain ⟨k,t,ht,e⟩:=mem_iUnion.1 hK
 simp only at e
 have hd:‖D.A k t - p D j‖ = x:=by
  rw [e,add_sub_cancel_left,norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,
   Real.norm_eq_abs,abs_of_pos hx.1]
 have h3:=(T j).only k t ht (by rw [hd]; exact hx)
 rw [hd,e] at h3
 have h4:exp ((φ:ℂ) * I) = exp (((T j).a x:ℂ) * I):=
  mul_left_cancel₀ (ofReal_ne_zero.2 hx.1.ne') (add_left_cancel h3)
 obtain ⟨n,hn'⟩:=eq_of_exp_eq h4
 have h5:=abs_lt.1 h1
 have h6:=abs_lt.1 ((T j).inside x hx)
 have h7:=Real.arccos_le_pi_div_two.2 (by linarith [hx.1]:(0:ℝ) ≤ x/2)
 have hp:=Real.pi_pos
 have h8:|(n:ℝ) * (2*π)| < 2*π:=by
  rw [abs_lt]
  exact ⟨by linarith [h5.1,h6.2],by linarith [h5.2,h6.1]⟩
 rw [abs_mul,abs_of_pos (by positivity:(0:ℝ) < 2*π)] at h8
 have h9:|(n:ℝ)| < 1:=by
  by_contra hc; push Not at hc
  have:=mul_le_mul_of_nonneg_right hc (by positivity:(0:ℝ) ≤ 2*π); linarith
 have h10:n = 0:=by
  have:|n| < 1:=by exact_mod_cast h9
  exact Int.abs_lt_one_iff.1 this
 rw [h10] at hn'; simp at hn'
 exact h2 hn'
lemma cP_Om (j:Fin 6):(cP T j).wedge ⊆ D.Om:=by
 rintro z ⟨x,φ,hx,hφ,rfl⟩
 change x ∈ Ioo 0 (T j).r at hx
 change φ ∈ Ioo (ψ D j + π - Real.arccos (x/2)) ((T j).a x) at hφ
 refine sector_Om T hx ?_ hφ.2.ne
 have h:=abs_lt.1 ((T j).inside x hx)
 rw [abs_lt]; exact ⟨by linarith [hφ.1],by linarith [hφ.2,h.2]⟩
lemma cM_Om (j:Fin 6):(cM T j).wedge ⊆ D.Om:=by
 rintro z ⟨x,φ,hx,hφ,rfl⟩
 change x ∈ Ioo 0 (T j).r at hx
 change φ ∈ Ioo ((T j).a x) (ψ D j + π + Real.arccos (x/2)) at hφ
 refine sector_Om T hx ?_ hφ.1.ne'
 have h:=abs_lt.1 ((T j).inside x hx)
 rw [abs_lt]; exact ⟨by linarith [hφ.1,h.1],by linarith [hφ.2]⟩
lemma cP_R (j:Fin 6):(cP T j).wedge ⊆ O.R j:=by
 refine O.sub_R (cP T j).isPreconnected_wedge (cP_Om T j) ?_
 obtain ⟨z,hz,x,φ,hx,h1,h2,e⟩:=(T j).left
 exact ⟨z,⟨x,φ,hx,⟨h1,h2⟩,e⟩,O.U_sub_R j hz⟩
lemma cM_R (j:Fin 6):(cM T j).wedge ⊆ O.R (j-1):=by
 refine O.sub_R (cM T j).isPreconnected_wedge (cM_Om T j) ?_
 obtain ⟨z,hz,x,φ,hx,h1,h2,e⟩:=(T j).right
 exact ⟨z,⟨x,φ,hx,⟨h1,h2⟩,e⟩,O.V_sub_R j hz⟩
lemma near_tip {j:Fin 6} {z:ℂ} (hz:z ∈ D.Om) (hr:z ∈ ball (p D j) (T j).r) :
 z ∈ (cP T j).wedge ∨ z ∈ (cM T j).wedge:=by
 set x:=‖z - p D j‖ with hxd
 have hx0:0 < x:=by
  rw [hxd,norm_pos_iff,sub_ne_zero]
  rintro rfl
  have:=mem_ball_zero_iff.1 hz.1
  rw [norm_p] at this; exact lt_irrefl _ this
 have hx:x ∈ Ioo 0 (T j).r:=⟨hx0,by rwa [mem_ball,dist_eq_norm] at hr⟩
 set w:=(z - p D j) * exp (-((ψ D j + π:ℝ):ℂ) * I) with hw
 set u:=arg w with hu
 have hwn:‖w‖ = x:=by
  rw [hw,norm_mul,<-ofReal_neg,norm_exp_ofReal_mul_I,mul_one]
 have ez:z = p D j + (x:ℂ) * exp (((ψ D j + π + u:ℝ):ℂ) * I):=by
  have h:=norm_mul_exp_arg_mul_I w
  rw [hwn,<-hu] at h
  have:(((ψ D j + π + u:ℝ)):ℂ) * I
   = (u:ℂ) * I + ((ψ D j + π:ℝ):ℂ) * I:=by push_cast; ring
  rw [this,exp_add,<-mul_assoc,h,hw,mul_assoc,<-exp_add]
  rw [show -((ψ D j + π:ℝ):ℂ) * I + ((ψ D j + π:ℝ):ℂ) * I = 0 by ring,exp_zero]
  ring
 have hua:|u| < Real.arccos (x/2):=by
  refine (disc_iff (exp_ψ (D:=D) j) hx0 (by linarith [hx.2,(T j).hr1]) (abs_arg_le_pi _)).1 ?_
  rw [<-hu,<-ez]; exact mem_ball_zero_iff.1 hz.1
 have hua':=abs_lt.1 hua
 have hne:ψ D j + π + u ≠ (T j).a x:=by
  intro e
  obtain ⟨t,ht,et⟩:=(T j).arcpt x hx
  rw [<-e,<-ez] at et
  exact hz.2 (et ▸ D.arc_sub_K j (D.mem_arc j (Ioo_subset_Icc_self ht)))
 rcases lt_or_gt_of_ne hne with h | h
 · left
   exact ⟨x,_,hx,⟨by change ψ D j + π - Real.arccos (x/2) < _; linarith [hua'.1],h⟩,ez⟩
 · right
   exact ⟨x,_,hx,⟨h,by change _ < ψ D j + π + Real.arccos (x/2); linarith [hua'.2]⟩,ez⟩
lemma wedge_ball (C:Corner):C.wedge ⊆ ball C.q C.r:=by
 rintro z hz
 have:=(C.mem_wedge.1 hz).1.2
 rwa [mem_ball,dist_eq_norm]
lemma sub_one_ne (j:Fin 6):j - 1 ≠ j:=by
 intro h
 have:(1:Fin 6) = 0:=by
  have h2:=congrArg (fun k => j - k) h
  simpa using h2
 exact absurd this (by decide)
lemma R_tipP (j:Fin 6):O.R j ∩ ball (p D j) (T j).r = (cP T j).wedge:=by
 apply subset_antisymm
 · rintro z ⟨hR,hb⟩
   rcases near_tip T (O.R_sub j hR) hb with h | h
   · exact h
   · exact absurd (O.R_inj ⟨z,cM_R T j h,hR⟩) (sub_one_ne j)
 · exact fun z hz => ⟨cP_R T j hz,wedge_ball (cP T j) hz⟩
lemma R_tipM (j:Fin 6):O.R (j-1) ∩ ball (p D j) (T j).r = (cM T j).wedge:=by
 apply subset_antisymm
 · rintro z ⟨hR,hb⟩
   rcases near_tip T (O.R_sub _ hR) hb with h | h
   · exact absurd (O.R_inj ⟨z,hR,cP_R T j h⟩) (sub_one_ne j)
   · exact h
 · exact fun z hz => ⟨cM_R T j hz,wedge_ball (cM T j) hz⟩
variable (O) in
def Cls (k:Fin 6) (q:ℂ):Prop:=∃ ρ > 0,ball q ρ ∩ ball 0 1 ⊆ O.R k
lemma mem_cl_ball {q:ℂ} (hq:‖q‖ = 1):q ∈ closure (ball (0:ℂ) 1):=by
 rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,hq]
lemma cls_ex {q:ℂ} (hq:‖q‖ = 1) (hne:∀ m,q ≠ p D m):∃ k,Cls O k q:=by
 have hK:q ∉ D.K:=by
  intro h
  obtain ⟨i,t,ht,e⟩:=mem_iUnion.1 h
  simp only at e
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact hne i (by rw [<-e,h1,ofReal_one]; rfl)
  · have:=D.lt_one (i:=i) ⟨ht.1,h1⟩
    rw [e,hq] at this; exact lt_irrefl _ this
 obtain ⟨ρ,hρ,hρK⟩:=Metric.isOpen_iff.1 D.isCompact_K.isClosed.isOpen_compl q hK
 have hH:ball q ρ ∩ ball 0 1 ⊆ D.Om:=fun z hz => ⟨hz.2,hρK hz.1⟩
 have hHc:IsPreconnected (ball q ρ ∩ ball (0:ℂ) 1):=
  ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
 obtain ⟨z,hz⟩:=mem_closure_iff.1 (mem_cl_ball hq) _ isOpen_ball (mem_ball_self hρ)
 obtain ⟨k,hk⟩:=O.cover (hH hz)
 exact ⟨k,ρ,hρ,O.sub_R hHc hH ⟨z,hz,hk⟩⟩
lemma cls_cl {k:Fin 6} {q:ℂ} (hq:‖q‖ = 1) (h:Cls O k q):q ∈ closure (O.R k):=by
 obtain ⟨ρ,hρ,hs⟩:=h
 exact closure_mono hs (isOpen_ball.inter_closure ⟨mem_ball_self hρ,mem_cl_ball hq⟩)
lemma cls_eq {k m:Fin 6} {q:ℂ} (h:Cls O k q) (hm:q ∈ closure (O.R m)):m = k:=by
 obtain ⟨ρ,hρ,hs⟩:=h
 obtain ⟨z,hz,hzm⟩:=mem_closure_iff.1 hm _ isOpen_ball (mem_ball_self hρ)
 exact O.R_inj ⟨z,hzm,hs ⟨hz,(O.R_sub m hzm).1⟩⟩
lemma cls_near {k:Fin 6} {q:ℂ} (h:Cls O k q):∀ᶠ q' in 𝓝 q,Cls O k q':=by
 obtain ⟨ρ,hρ,hs⟩:=h
 filter_upwards [ball_mem_nhds q (half_pos hρ)] with q' hq'
 refine ⟨ρ/2,half_pos hρ,fun z hz => hs ⟨?_,hz.2⟩⟩
 have h1:=mem_ball.1 hz.1
 have h2:=mem_ball.1 hq'
 exact mem_ball.2 (by linarith [dist_triangle z q' q])
lemma exp_shift (j:Fin 6) (u:ℝ) :
 exp (((ψ D j + u:ℝ):ℂ) * I)
  = p D j + ((2 * Real.sin (u/2):ℝ):ℂ) * exp (((ψ D j + π/2 + u/2:ℝ):ℂ) * I):=by
 have e1:(((ψ D j + u:ℝ):ℂ)) * I = (ψ D j:ℂ) * I + (u:ℂ) * I:=by push_cast; ring
 have e2:(((ψ D j + π/2 + u/2:ℝ):ℂ)) * I
  = (ψ D j:ℂ) * I + ((π/2 + u/2:ℝ):ℂ) * I:=by push_cast; ring
 rw [e1,e2,exp_add,exp_add,exp_ψ]
 linear_combination (p D j) * exp_sub_one_polar u
lemma arccos_sin_half {u:ℝ} (h0:0 ≤ u) (h1:u ≤ π) :
 Real.arccos (2 * Real.sin (u/2) / 2) = π/2 - u/2:=by
 rw [mul_div_cancel_left₀ _ two_ne_zero,<-Real.cos_pi_div_two_sub]
 exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
lemma small_chord (j:Fin 6) {u:ℝ} (hu:u ∈ Ioo 0 (T j).r) :
 2 * Real.sin (u/2) ∈ Ioo 0 (T j).r ∧ u ≤ π:=by
 have h1:=(T j).hr1
 have hp:=Real.pi_gt_three
 have hs:0 < Real.sin (u/2):=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
 have hs2:=Real.sin_lt (by linarith [hu.1]:0 < u/2)
 exact ⟨⟨by linarith,by linarith [hu.2]⟩,by linarith [hu.2]⟩
lemma wedge_cl (C:Corner) {x φ:ℝ} (hx:x ∈ Ioo 0 C.r) (hφ:φ = C.lo x ∨ φ = C.hi x) :
 C.pt x φ ∈ closure C.wedge:=by
 have hlt:=C.lt x hx
 have hc:Continuous (fun φ => C.pt x φ):=by unfold Corner.pt; fun_prop
 have h1:φ ∈ closure (Ioo (C.lo x) (C.hi x)):=by
  rw [closure_Ioo hlt.ne]
  rcases hφ with h | h <;> rw [h]
  · exact ⟨le_rfl,hlt.le⟩
  · exact ⟨hlt.le,le_rfl⟩
 refine closure_mono ?_ (hc.continuousOn.image_closure (mem_image_of_mem _ h1))
 rintro z ⟨θ,hθ,rfl⟩
 exact ⟨x,θ,hx,hθ,rfl⟩
lemma near_ccw (T:∀ j,Tip O j) (j:Fin 6) {u:ℝ} (hu:u ∈ Ioo 0 (T j).r) :
 exp (((ψ D j + u:ℝ):ℂ) * I) ∈ closure (O.R j):=by
 obtain ⟨hx,huπ⟩:=small_chord T j hu
 have h:=wedge_cl (cP T j) hx (φ:=ψ D j + π/2 + u/2) (Or.inl (by
  change _ = ψ D j + π - Real.arccos (2 * Real.sin (u/2) / 2)
  rw [arccos_sin_half hu.1.le huπ]; ring))
 rw [exp_shift]
 exact closure_mono (cP_R T j) h
lemma near_cw (T:∀ j,Tip O j) (j:Fin 6) {u:ℝ} (hu:u ∈ Ioo 0 (T j).r) :
 exp (((ψ D j - u:ℝ):ℂ) * I) ∈ closure (O.R (j-1)):=by
 obtain ⟨hx,huπ⟩:=small_chord T j hu
 have e:exp (((ψ D j - u:ℝ):ℂ) * I)
  = p D j + ((2 * Real.sin (u/2):ℝ):ℂ)
   * exp (((ψ D j + π + (π/2 - u/2):ℝ):ℂ) * I):=by
  have h:=exp_shift (D:=D) j (-u)
  rw [<-sub_eq_add_neg] at h
  rw [h]; congr 1
  rw [neg_div,Real.sin_neg]
  have:(((ψ D j + π + (π/2 - u/2):ℝ)):ℂ) * I
   = ((ψ D j + π/2 + -(u/2):ℝ):ℂ) * I + π * I:=by push_cast; ring
  rw [this,exp_add,exp_pi_mul_I]; push_cast; ring
 have h:=wedge_cl (cM T j) hx (φ:=ψ D j + π + (π/2 - u/2)) (Or.inr (by
  change _ = ψ D j + π + Real.arccos (2 * Real.sin (u/2) / 2)
  rw [arccos_sin_half hu.1.le huπ]))
 rw [e]
 exact closure_mono (cM_R T j) h
noncomputable def gap (D:Data) (j m:Fin 6):ℝ:=
 toIcoMod Real.two_pi_pos 0 (ψ D m - ψ D j)
lemma gap_mem (j m:Fin 6):gap D j m ∈ Ico 0 (2*π):=by
 have:=toIcoMod_mem_Ico Real.two_pi_pos 0 (ψ D m - ψ D j)
 rwa [zero_add] at this
lemma exp_gap (j m:Fin 6):exp (((ψ D j + gap D j m:ℝ):ℂ) * I) = p D m:=by
 have h:ψ D j + gap D j m = ψ D m
  + (-(toIcoDiv Real.two_pi_pos 0 (ψ D m - ψ D j)):ℤ) * (2*π):=by
  unfold gap toIcoMod
  rw [zsmul_eq_mul]; push_cast; ring
 rw [h,exp_int_two_pi,exp_ψ]
lemma gap_pos {j m:Fin 6} (h:m ≠ j):0 < gap D j m:=by
 refine lt_of_le_of_ne (gap_mem j m).1 (fun e => h (p_inj (D:=D) ?_))
 rw [<-exp_gap j m,<-e,add_zero,exp_ψ]
lemma gap_self (j:Fin 6):gap D j j = 0:=by
 unfold gap; rw [sub_self]
 exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨le_rfl,by simpa using Real.two_pi_pos⟩
lemma gap_unique {j m:Fin 6} {v:ℝ} (hv:v ∈ Ico 0 (2*π))
 (h:exp (((ψ D j + v:ℝ):ℂ) * I) = p D m):gap D j m = v:=by
 unfold gap
 rw [toIcoMod_eq_iff]
 refine ⟨by rwa [zero_add],?_⟩
 rw [<-exp_ψ (D:=D) m] at h
 obtain ⟨n,hn⟩:=eq_of_exp_eq h
 refine ⟨-n,?_⟩
 rw [zsmul_eq_mul]; push_cast; linarith
lemma erase_ne (j:Fin 6):(Finset.univ.erase j).Nonempty:=by
 by_cases h:j = 0
 · exact ⟨1,Finset.mem_erase.2 ⟨by rw [h]; decide,Finset.mem_univ _⟩⟩
 · exact ⟨0,Finset.mem_erase.2 ⟨fun e => h e.symm,Finset.mem_univ _⟩⟩
noncomputable def chi (D:Data) (j:Fin 6):ℝ:=
 (Finset.univ.erase j).inf' (erase_ne j) (gap D j)
lemma chi_min (j:Fin 6):∃ m,m ≠ j ∧ chi D j = gap D j m:=by
 obtain ⟨m,hm,e⟩:=Finset.exists_mem_eq_inf' (erase_ne j) (gap D j)
 exact ⟨m,(Finset.mem_erase.1 hm).1,e⟩
lemma chi_le {j m:Fin 6} (h:m ≠ j):chi D j ≤ gap D j m:=
 Finset.inf'_le _ (Finset.mem_erase.2 ⟨h,Finset.mem_univ _⟩)
lemma chi_pos (j:Fin 6):0 < chi D j:=by
 obtain ⟨m,hm,e⟩:=chi_min (D:=D) j
 rw [e]; exact gap_pos hm
lemma chi_lt (j:Fin 6):chi D j < 2*π:=by
 obtain ⟨m,_,e⟩:=chi_min (D:=D) j
 rw [e]; exact (gap_mem j m).2
lemma free {j m:Fin 6} {u:ℝ} (hu:u ∈ Ioo 0 (chi D j)) :
 exp (((ψ D j + u:ℝ):ℂ) * I) ≠ p D m:=by
 intro h
 have h1:=gap_unique ⟨hu.1.le,lt_trans hu.2 (chi_lt j)⟩ h
 by_cases hm:m = j
 · rw [hm,gap_self] at h1; exact hu.1.ne h1
 · have:=chi_le (D:=D) hm
   rw [h1] at this; exact absurd hu.2 (not_lt.2 this)
lemma norm_expI (x:ℝ):‖exp ((x:ℂ) * I)‖ = 1:=norm_exp_ofReal_mul_I x
lemma free_cls (T:∀ j,Tip O j) (j:Fin 6) {u:ℝ} (hu:u ∈ Ioo 0 (chi D j)) :
 Cls O j (exp (((ψ D j + u:ℝ):ℂ) * I)):=by
 set q:ℝ -> ℂ:=fun u => exp (((ψ D j + u:ℝ):ℂ) * I) with hq
 have hqc:Continuous q:=by rw [hq]; fun_prop
 have hq1:∀ u,‖q u‖ = 1:=fun u => norm_expI _
 have key:Ioo 0 (chi D j) ⊆ {u | Cls O j (q u)}:=by
  refine isPreconnected_Ioo.subset_left_of_subset_union
   (v:={u | ∃ k,k ≠ j ∧ Cls O k (q u)}) ?_ ?_ ?_ ?_ ?_
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    exact hqc.continuousAt.eventually (cls_near hv)
  · rw [isOpen_iff_mem_nhds]
    rintro v ⟨k,hk,hv⟩
    filter_upwards [hqc.continuousAt.eventually (cls_near hv)] with w hw
    exact ⟨k,hk,hw⟩
  · rw [Set.disjoint_left]
    rintro v hv ⟨k,hk,hv'⟩
    exact hk (cls_eq hv (cls_cl (hq1 v) hv'))
  · intro v hv
    obtain ⟨k,hk⟩:=cls_ex (O:=O) (hq1 v) (fun m => free hv)
    by_cases h:k = j
    · exact Or.inl (h ▸ hk)
    · exact Or.inr ⟨k,h,hk⟩
  · set v:=min ((T j).r) (chi D j) / 2 with hv
    have h0:0 < min ((T j).r) (chi D j):=lt_min (T j).hr (chi_pos j)
    have hv0:0 < v:=by positivity
    have hvr:v < (T j).r:=lt_of_lt_of_le (half_lt_self h0) (min_le_left _ _)
    have hvc:v < chi D j:=lt_of_lt_of_le (half_lt_self h0) (min_le_right _ _)
    refine ⟨v,⟨hv0,hvc⟩,?_⟩
    obtain ⟨k,hk⟩:=cls_ex (O:=O) (hq1 v) (fun m => free ⟨hv0,hvc⟩)
    have:=cls_eq hk (near_ccw T j ⟨hv0,hvr⟩)
    exact this ▸ hk
 exact key hu
lemma chi_next (T:∀ j,Tip O j) (j:Fin 6):chi D j = gap D j (j+1):=by
 obtain ⟨m,hm,e⟩:=chi_min (D:=D) j
 set v:=min ((T m).r) (chi D j) / 2 with hv
 have h0:0 < min ((T m).r) (chi D j):=lt_min (T m).hr (chi_pos j)
 have hv0:0 < v:=by positivity
 have hvr:v < (T m).r:=lt_of_lt_of_le (half_lt_self h0) (min_le_left _ _)
 have hvc:v < chi D j:=lt_of_lt_of_le (half_lt_self h0) (min_le_right _ _)
 have hcl:=near_cw T m ⟨hv0,hvr⟩
 have hu:chi D j - v ∈ Ioo 0 (chi D j):=⟨by linarith,by linarith⟩
 have eq:exp (((ψ D m - v:ℝ):ℂ) * I) = exp (((ψ D j + (chi D j - v):ℝ):ℂ) * I):=by
  have h1:exp ((ψ D m:ℂ) * I) = exp (((ψ D j + chi D j:ℝ):ℂ) * I):=by
   rw [e,exp_gap,exp_ψ]
  have a:(((ψ D m - v:ℝ)):ℂ) * I = (ψ D m:ℂ) * I + (-v:ℂ) * I:=by push_cast; ring
  have b:(((ψ D j + (chi D j - v):ℝ)):ℂ) * I
   = ((ψ D j + chi D j:ℝ):ℂ) * I + (-v:ℂ) * I:=by push_cast; ring
  rw [a,b,exp_add,exp_add,h1]
 rw [eq] at hcl
 have h2:=cls_eq (free_cls T j hu) hcl
 have h3:m = j + 1:=by rw [<-h2,sub_add_cancel]
 rw [e,h3]
lemma exp_chi (T:∀ j,Tip O j) (j:Fin 6) :
 exp (((ψ D j + chi D j:ℝ):ℂ) * I) = p D (j+1):=by
 rw [chi_next T j,exp_gap]
noncomputable def ang0 (D:Data) (j:Fin 6):ℝ:=ψ D 0 + gap D 0 j
lemma exp_ang0 (j:Fin 6):exp ((ang0 D j:ℂ) * I) = p D j:=exp_gap 0 j
lemma add_one_ne (j:Fin 6):j + 1 ≠ j:=by
 intro h
 have:(1:Fin 6) = 0:=add_eq_left.1 h
 exact absurd this (by decide)
lemma gap_step (T:∀ j,Tip O j) (j:Fin 6) :
 gap D 0 j + chi D j ∈ Ioc 0 (2*π) ∧
 (j ≠ 5 -> gap D 0 (j+1) = gap D 0 j + chi D j) ∧
 (j = 5 -> gap D 0 j + chi D j = 2*π):=by
 have hg:=gap_mem (D:=D) 0 j
 have hc:=chi_pos (D:=D) j
 have hmem:gap D 0 j + chi D j ∈ Ioc 0 (2*π):=by
  refine ⟨by linarith [hg.1],?_⟩
  by_cases h:j = 0
  · rw [h,gap_self,zero_add]; exact (chi_lt 0).le
  · have h1:=chi_le (D:=D) (j:=j) (m:=0) (fun e => h e.symm)
    have h2:gap D j 0 = 2*π - gap D 0 j:=by
     refine gap_unique ⟨by linarith [hg.2],by linarith [gap_pos (D:=D) (j:=0) h]⟩ ?_
     have e1:(((ψ D j + (2*π - gap D 0 j):ℝ)):ℂ) * I
      = (ψ D j:ℂ) * I + 2 * π * I - (gap D 0 j:ℂ) * I:=by push_cast; ring
     have e2:exp ((ψ D j:ℂ) * I)
      = exp ((ψ D 0:ℂ) * I) * exp ((gap D 0 j:ℂ) * I):=by
      rw [exp_ψ (D:=D) j,<-exp_gap 0 j,<-exp_add]; push_cast; ring_nf
     rw [e1,exp_sub,exp_add,exp_two_pi_mul_I,mul_one,e2,
      mul_div_cancel_right₀ _ (exp_ne_zero _),exp_ψ]
    linarith
 have hexp:exp (((ψ D 0 + (gap D 0 j + chi D j):ℝ):ℂ) * I) = p D (j+1):=by
  have h1:=exp_chi T j
  have h2:exp ((ψ D j:ℂ) * I) = exp (((ψ D 0 + gap D 0 j:ℝ):ℂ) * I):=by
   rw [exp_gap,exp_ψ]
  have a:(((ψ D 0 + (gap D 0 j + chi D j):ℝ)):ℂ) * I
   = ((ψ D 0 + gap D 0 j:ℝ):ℂ) * I + (chi D j:ℂ) * I:=by push_cast; ring
  have b:(((ψ D j + chi D j:ℝ)):ℂ) * I = (ψ D j:ℂ) * I + (chi D j:ℂ) * I:=by
   push_cast; ring
  rw [b,exp_add,h2,<-exp_add,<-a] at h1
  exact h1
 have full:gap D 0 j + chi D j = 2*π -> j + 1 = 0:=by
  intro h
  refine p_inj (D:=D) ?_
  rw [<-hexp,h]
  have:(((ψ D 0 + 2*π:ℝ)):ℂ) * I = (ψ D 0:ℂ) * I + 2 * π * I:=by push_cast; ring
  rw [this,exp_add,exp_two_pi_mul_I,mul_one,exp_ψ]
 have h50:∀ k:Fin 6,k + 1 = 0 ↔ k = 5:=by decide
 refine ⟨hmem,fun h5 => ?_,fun h5 => ?_⟩
 · refine gap_unique ⟨hmem.1.le,lt_of_le_of_ne hmem.2 (fun h => h5 ((h50 j).1 (full h)))⟩ hexp
 · refine le_antisymm hmem.2 ?_
   by_contra h
   push Not at h
   have h1:=gap_unique ⟨hmem.1.le,h⟩ hexp
   rw [(h50 j).2 h5,gap_self] at h1
   exact hmem.1.ne h1
lemma ang0_step (T:∀ j,Tip O j) {j:Fin 6} (h:j ≠ 5) :
 ang0 D (j+1) = ang0 D j + chi D j:=by
 unfold ang0; rw [(gap_step T j).2.1 h]; ring
lemma ang0_last (T:∀ j,Tip O j):ang0 D 5 + chi D 5 = ang0 D 0 + 2*π:=by
 unfold ang0; rw [gap_self,add_assoc,(gap_step T 5).2.2 rfl,add_zero]
lemma circle_cover (T:∀ j,Tip O j) {q:ℂ} (hq:‖q‖ = 1) (hne:∀ m,q ≠ p D m) :
 ∃ k,∃ u ∈ Ioo 0 (chi D k),q = exp (((ψ D k + u:ℝ):ℂ) * I):=by
 have hq':exp ((arg q:ℂ) * I) = q:=by
  have:=norm_mul_exp_arg_mul_I q
  rwa [hq,ofReal_one,one_mul] at this
 set v:=toIcoMod Real.two_pi_pos 0 (arg q - ψ D 0) with hv
 have hvm:=toIcoMod_mem_Ico Real.two_pi_pos 0 (arg q - ψ D 0)
 rw [<-hv,zero_add] at hvm
 have hqv:q = exp (((ψ D 0 + v:ℝ):ℂ) * I):=by
  have h:ψ D 0 + v = arg q
   + (-(toIcoDiv Real.two_pi_pos 0 (arg q - ψ D 0)):ℤ) * (2*π):=by
   rw [hv]; unfold toIcoMod; rw [zsmul_eq_mul]; push_cast; ring
  rw [h,exp_int_two_pi,hq']
 have hvne:∀ m,v ≠ gap D 0 m:=by
  intro m e
  exact hne m (by rw [hqv,e,exp_gap])
 set S:=Finset.univ.filter (fun m:Fin 6 => gap D 0 m ≤ v) with hS
 have hSne:S.Nonempty:=⟨0,by simp [hS,gap_self,hvm.1]⟩
 set k:=S.max' hSne with hk
 have hkS:gap D 0 k ≤ v:=(Finset.mem_filter.1 (S.max'_mem hSne)).2
 have hlt:gap D 0 k < v:=lt_of_le_of_ne hkS (fun e => hvne k e.symm)
 have hup:v < gap D 0 k + chi D k:=by
  by_cases h5:k = 5
  · rw [(gap_step T k).2.2 h5]; exact hvm.2
  · rw [<-(gap_step T k).2.1 h5]
    by_contra hc
    push Not at hc
    have hmem:k+1 ∈ S:=Finset.mem_filter.2 ⟨Finset.mem_univ _,hc⟩
    have h1:=S.le_max' _ hmem
    rw [<-hk] at h1
    have h2:∀ m:Fin 6,m ≠ 5 -> ¬ m + 1 ≤ m:=by decide
    exact h2 k h5 h1
 refine ⟨k,v - gap D 0 k,⟨by linarith,by linarith⟩,?_⟩
 rw [hqv]
 have h2:exp ((ψ D k:ℂ) * I) = exp (((ψ D 0 + gap D 0 k:ℝ):ℂ) * I):=by
  rw [exp_gap,exp_ψ]
 have a:(((ψ D k + (v - gap D 0 k):ℝ)):ℂ) * I
  = (ψ D k:ℂ) * I + ((v - gap D 0 k:ℝ):ℂ) * I:=by push_cast; ring
 rw [a,exp_add,h2,<-exp_add]
 congr 1; push_cast; ring
lemma exp_ang0_add (j:Fin 6) (u:ℝ) :
 exp (((ang0 D j + u:ℝ):ℂ) * I) = exp (((ψ D j + u:ℝ):ℂ) * I):=by
 have a:∀ b:ℝ,(((b + u:ℝ)):ℂ) * I = (b:ℂ) * I + (u:ℂ) * I:=by
  intro b; push_cast; ring
 rw [a,a,exp_add,exp_add,exp_ang0,exp_ψ]
noncomputable def Gam (D:Data) (j:Fin 6) (τ:ℝ):ℂ:=
 if τ ≤ 1 then D.A j τ
 else if τ ≤ 2 then exp (((ang0 D j + (τ-1) * chi D j:ℝ):ℂ) * I)
 else D.A (j+1) ((3 - τ:ℝ):ℂ)
lemma Gam1 {j:Fin 6} {τ:ℝ} (h:τ ≤ 1):Gam D j τ = D.A j τ:=if_pos h
lemma Gam2 (T:∀ j,Tip O j) {j:Fin 6} {τ:ℝ} (h:τ ∈ Icc (1:ℝ) 2) :
 Gam D j τ = exp (((ang0 D j + (τ-1) * chi D j:ℝ):ℂ) * I):=by
 unfold Gam
 split_ifs with h1
 · have:τ = 1:=le_antisymm h1 h.1
   rw [this,sub_self,zero_mul,add_zero,exp_ang0,ofReal_one]; rfl
 · rfl
 · exact absurd h.2 ‹_›
lemma Gam3 (T:∀ j,Tip O j) {j:Fin 6} {τ:ℝ} (h:2 ≤ τ) :
 Gam D j τ = D.A (j+1) ((3 - τ:ℝ):ℂ):=by
 unfold Gam
 split_ifs with h1 h2
 · linarith
 · have e:τ = 2:=le_antisymm h2 h
   have e1:((3 - τ:ℝ):ℂ) = 1:=by rw [e]; norm_num
   have e2:ang0 D j + (τ-1) * chi D j = ang0 D j + chi D j:=by rw [e]; ring
   rw [e1,e2,exp_ang0_add,exp_chi T]; rfl
 · rfl
lemma Gam_cont (T:∀ j,Tip O j) (j:Fin 6):ContinuousOn (Gam D j) (Icc 0 3):=by
 have e:Icc (0:ℝ) 3 = Icc 0 1 ∪ Icc 1 2 ∪ Icc 2 3:=by
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
   Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
 rw [e]
 refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc
  isClosed_Icc) ?_ (isClosed_Icc.union isClosed_Icc) isClosed_Icc
 · exact (D.contReal j).congr (fun τ hτ => Gam1 hτ.2)
 · have:Continuous (fun τ:ℝ => exp (((ang0 D j + (τ-1) * chi D j:ℝ):ℂ) * I)):=by
    fun_prop
   exact this.continuousOn.congr (fun τ hτ => Gam2 T hτ)
 · have:ContinuousOn (fun τ:ℝ => D.A (j+1) ((3 - τ:ℝ):ℂ)) (Icc 2 3):=
    (D.contReal (j+1)).comp (continuous_const.sub continuous_id).continuousOn (fun τ hτ => by
     exact ⟨by simp; linarith [hτ.2],by simp; linarith [hτ.1]⟩)
   exact this.congr (fun τ hτ => Gam3 T hτ.1)
lemma Gam_loop (T:∀ j,Tip O j) (j:Fin 6):Gam D j 0 = Gam D j 3:=by
 rw [Gam1 zero_le_one,Gam3 T (by norm_num),ofReal_zero,D.zero]
 norm_num [D.zero]
lemma Gam_notin (T:∀ j,Tip O j) (j:Fin 6) {τ:ℝ} (hτ:τ ∈ Icc (0:ℝ) 3) :
 Gam D j τ ∉ O.R j:=by
 intro h
 have hO:=O.R_sub j h
 rcases le_or_gt τ 1 with h1 | h1
 · rw [Gam1 h1] at hO
   exact hO.2 (D.arc_sub_K j (D.mem_arc j ⟨hτ.1,h1⟩))
 rcases le_or_gt τ 2 with h2 | h2
 · rw [Gam2 T ⟨h1.le,h2⟩] at hO
   have:=mem_ball_zero_iff.1 hO.1
   rw [norm_expI] at this; exact lt_irrefl _ this
 · rw [Gam3 T h2.le] at hO
   exact hO.2 (D.arc_sub_K _ (D.mem_arc _ ⟨by linarith [hτ.2],by linarith⟩))
lemma Gam_inj (T:∀ j,Tip O j) (j:Fin 6):InjOn (Gam D j) (Ico 0 3):=by
 have hj:j ≠ j + 1:=fun e => add_one_ne j e.symm
 have z1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 have circ1:∀ τ ∈ Ioo (1:ℝ) 2,‖Gam D j τ‖ = 1:=fun τ hτ => by
  rw [Gam2 T (Ioo_subset_Icc_self hτ),norm_expI]
 have c1:∀ s ∈ Ioo (1:ℝ) 2,∀ k:Fin 6,∀ t ∈ Icc (0:ℝ) 1,D.A k t = Gam D j s →
  t = 1 ∧ (k = j ∨ k = j + 1) -> False:=by
  intro s hs k t ht e ⟨ht1,hk⟩
  have hu:(s-1) * chi D j ∈ Ioo 0 (chi D j):=by
   refine ⟨mul_pos (by linarith [hs.1]) (chi_pos j),?_⟩
   exact mul_lt_of_lt_one_left (chi_pos j) (by linarith [hs.2])
  rw [Gam2 T (Ioo_subset_Icc_self hs),exp_ang0_add,ht1,ofReal_one] at e
  exact free hu e.symm
 have end1:∀ k:Fin 6,∀ t ∈ Icc (0:ℝ) 1,∀ s ∈ Ioo (1:ℝ) 2,D.A k t = Gam D j s -> t = 1:=by
  intro k t ht s hs e
  by_contra h
  have:=D.lt_one (i:=k) ⟨ht.1,lt_of_le_of_ne ht.2 h⟩
  rw [e,circ1 s hs] at this; exact lt_irrefl _ this
 have c2:∀ s ∈ Ioo (1:ℝ) 2,∀ k:Fin 6,(k = j ∨ k = j + 1) -> ∀ t ∈ Icc (0:ℝ) 1,
  D.A k t ≠ Gam D j s:=fun s hs k hk t ht e =>
  c1 s hs k t ht e ⟨end1 k t ht s hs e,hk⟩
 intro a ha b hb e
 have three:∀ x ∈ Ico (0:ℝ) 3,x ∈ Icc (0:ℝ) 1 ∨ x ∈ Ioo (1:ℝ) 2 ∨ x ∈ Ico (2:ℝ) 3:=by
  intro x hx
  rcases le_or_gt x 1 with h1 | h1
  · exact Or.inl ⟨hx.1,h1⟩
  rcases lt_or_ge x 2 with h2 | h2
  · exact Or.inr (Or.inl ⟨h1,h2⟩)
  · exact Or.inr (Or.inr ⟨h2,hx.2⟩)
 have m3:∀ x ∈ Ico (2:ℝ) 3,(3 - x) ∈ Ioc (0:ℝ) 1:=fun x hx =>
  ⟨by linarith [hx.2],by linarith [hx.1]⟩
 have v1:∀ x ∈ Icc (0:ℝ) 1,Gam D j x = D.A j x:=fun x hx => Gam1 hx.2
 have v3:∀ x ∈ Ico (2:ℝ) 3,Gam D j x = D.A (j+1) ((3 - x:ℝ):ℂ):=fun x hx => Gam3 T hx.1
 have mix:∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Ico (2:ℝ) 3,D.A j x = D.A (j+1) ((3 - y:ℝ):ℂ) →
  False:=by
  intro x hx y hy h
  have:=(D.ne_of hj hx (Ioc_subset_Icc_self (m3 y hy)) h).2
  linarith [(m3 y hy).1]
 rcases three a ha with ha' | ha' | ha' <;> rcases three b hb with hb' | hb' | hb'
 · rw [v1 a ha',v1 b hb'] at e; exact D.inj_real ha' hb' e
 · rw [v1 a ha'] at e; exact (c2 b hb' j (Or.inl rfl) a ha' e).elim
 · rw [v1 a ha',v3 b hb'] at e; exact (mix a ha' b hb' e).elim
 · rw [v1 b hb'] at e; exact (c2 a ha' j (Or.inl rfl) b hb' e.symm).elim
 · rw [Gam2 T (Ioo_subset_Icc_self ha'),Gam2 T (Ioo_subset_Icc_self hb')] at e
   by_contra hab
   have hc:=chi_pos (D:=D) j
   have hc2:=chi_lt (D:=D) j
   rcases lt_or_gt_of_ne hab with h | h
   · refine exp_ne_of_lt ?_ ?_ e
     · have:=mul_lt_mul_of_pos_right (by linarith:a - 1 < b - 1) hc; linarith
     · have:=mul_lt_of_lt_one_left hc (by linarith [ha'.1,hb'.2]:b - a < 1); linarith
   · refine exp_ne_of_lt ?_ ?_ e.symm
     · have:=mul_lt_mul_of_pos_right (by linarith:b - 1 < a - 1) hc; linarith
     · have:=mul_lt_of_lt_one_left hc (by linarith [hb'.1,ha'.2]:a - b < 1); linarith
 · rw [v3 b hb'] at e
   exact (c2 a ha' (j+1) (Or.inr rfl) _ (Ioc_subset_Icc_self (m3 b hb')) e.symm).elim
 · rw [v3 a ha',v1 b hb'] at e; exact (mix b hb' a ha' e.symm).elim
 · rw [v3 a ha'] at e
   exact (c2 b hb' (j+1) (Or.inr rfl) _ (Ioc_subset_Icc_self (m3 a ha')) e).elim
 · rw [v3 a ha',v3 b hb'] at e
   have:=D.inj_real (Ioc_subset_Icc_self (m3 a ha')) (Ioc_subset_Icc_self (m3 b hb')) e
   linarith
lemma Gam_cl (T:∀ j,Tip O j) (j:Fin 6):closure (O.R j) = O.R j ∪ Gam D j '' Icc 0 3:=by
 have arc1:D.arc j ⊆ Gam D j '' Icc 0 3:=by
  rintro z ⟨t,ht,rfl⟩
  exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,Gam1 ht.2⟩
 have arc2:D.arc (j+1) ⊆ Gam D j '' Icc 0 3:=by
  rintro z ⟨t,ht,rfl⟩
  refine ⟨3 - t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
  rw [Gam3 T (by linarith [ht.2]),sub_sub_cancel]
 have circ:∀ u ∈ Ioo 0 (chi D j),
  exp (((ψ D j + u:ℝ):ℂ) * I) ∈ Gam D j '' Icc 0 3:=by
  intro u hu
  have h1:0 < u / chi D j:=div_pos hu.1 (chi_pos j)
  have h2:u / chi D j < 1:=(div_lt_one (chi_pos j)).2 hu.2
  refine ⟨1 + u / chi D j,⟨by linarith,by linarith⟩,?_⟩
  rw [Gam2 T ⟨by linarith,by linarith⟩,add_sub_cancel_left,
   div_mul_cancel₀ _ (chi_pos j).ne',exp_ang0_add]
 apply subset_antisymm
 · intro w hw
   by_cases hR:w ∈ O.R j
   · exact Or.inl hR
   right
   have hw1:‖w‖ ≤ 1:=by
    have:closure (O.R j) ⊆ closedBall 0 1:=closure_minimal
     (fun z hz => ball_subset_closedBall (O.R_sub j hz).1) isClosed_closedBall
    exact mem_closedBall_zero_iff.1 (this hw)
   rcases lt_or_eq_of_le hw1 with hlt | heq
   · have hK:w ∈ D.K:=by
      by_contra hK
      have hwO:w ∈ D.Om:=⟨mem_ball_zero_iff.2 hlt,hK⟩
      obtain ⟨k,hk⟩:=O.cover hwO
      obtain ⟨z,hz,hzj⟩:=mem_closure_iff.1 hw _ (O.isOpen_R k) hk
      rw [O.R_inj ⟨z,hz,hzj⟩] at hk
      exact hR hk
     obtain ⟨i,t,ht,e⟩:=mem_iUnion.1 hK
     simp only at e
     rcases eq_or_lt_of_le ht.1 with h0 | h0
     · exact arc1 ⟨0,⟨le_rfl,zero_le_one⟩,by rw [<-e,<-h0]; simp [D.zero]⟩
     rcases eq_or_lt_of_le ht.2 with h1 | h1
     · rw [<-e,h1,ofReal_one,D.one] at hlt; exact absurd hlt (lt_irrefl _)
     rcases O.arc_adj (i:=i) (j:=j) ⟨h0,h1⟩ (e ▸ hw) with h | h
     · exact arc1 ⟨t,ht,h ▸ e⟩
     · exact arc2 ⟨t,ht,h ▸ e⟩
   · by_cases hp:∃ m,w = p D m
     · obtain ⟨m,rfl⟩:=hp
       obtain ⟨z,hz,hzj⟩:=mem_closure_iff.1 hw _ isOpen_ball (mem_ball_self (T m).hr)
       rcases near_tip T (O.R_sub j hzj) hz with h | h
       · have:=O.R_inj ⟨z,hzj,cP_R T m h⟩
         rw [<-this]
         exact arc1 (D.mem_arc j ⟨zero_le_one,le_rfl⟩ |> fun h => by
          simpa [p] using h)
       · have:=O.R_inj ⟨z,hzj,cM_R T m h⟩
         have e:m = j + 1:=by rw [this,sub_add_cancel]
         rw [e]
         exact arc2 (by simpa [p] using D.mem_arc (j+1) (t:=1) ⟨zero_le_one,le_rfl⟩)
     · push Not at hp
       obtain ⟨k,u,hu,e⟩:=circle_cover T heq hp
       have hk:Cls O k w:=e ▸ free_cls T k hu
       have:=cls_eq hk hw
       rw [e,<-this]
       exact circ u (this ▸ hu)
 · rintro w (hw | ⟨τ,hτ,rfl⟩)
   · exact subset_closure hw
   rcases le_or_gt τ 1 with h1 | h1
   · rw [Gam1 h1]
     exact O.arc_sub_clR j (D.mem_arc j ⟨hτ.1,h1⟩)
   rcases le_or_gt τ 2 with h2 | h2
   · have hopen:∀ τ ∈ Ioo (1:ℝ) 2,Gam D j τ ∈ closure (O.R j):=by
      intro τ hτ
      have hu:(τ-1) * chi D j ∈ Ioo 0 (chi D j):=
       ⟨mul_pos (by linarith [hτ.1]) (chi_pos j),
        mul_lt_of_lt_one_left (chi_pos j) (by linarith [hτ.2])⟩
      rw [Gam2 T (Ioo_subset_Icc_self hτ),exp_ang0_add]
      exact cls_cl (norm_expI _) (free_cls T j hu)
     have hc:ContinuousOn (Gam D j) (closure (Ioo (1:ℝ) 2)):=by
      rw [closure_Ioo (by norm_num:(1:ℝ) ≠ 2)]
      exact (Gam_cont T j).mono (Icc_subset_Icc (by norm_num) (by norm_num))
     have:=hc.image_closure (mem_image_of_mem _
      (by rw [closure_Ioo (by norm_num:(1:ℝ) ≠ 2)]; exact ⟨h1.le,h2⟩))
     refine closure_minimal ?_ isClosed_closure this
     rintro z ⟨s,hs,rfl⟩
     exact hopen s hs
   · rw [Gam3 T h2.le]
     exact O.arc_sub_clR' j (D.mem_arc _ ⟨by linarith [hτ.2],by linarith⟩)
end Origin
end PZ
namespace PZ
open Set Metric Filter Complex Function
open scoped Topology Real ComplexConjugate
lemma continuousOn_invFunOn_compact {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
 [T2Space Y] [Nonempty X] {f:X -> Y} {s:Set X} (hs:IsCompact s) (hf:ContinuousOn f s)
 (hi:InjOn f s):ContinuousOn (invFunOn f s) (f '' s):=by
 rw [continuousOn_iff_isClosed]
 intro t ht
 refine ⟨f '' (s ∩ t),((hs.inter_right ht).image_of_continuousOn
  (hf.mono inter_subset_left)).isClosed,?_⟩
 ext y
 constructor
 · rintro ⟨h1,x,hx,rfl⟩
   have e:=hi.leftInvOn_invFunOn hx
   rw [mem_preimage,e] at h1
   exact ⟨⟨x,⟨hx,h1⟩,rfl⟩,x,hx,rfl⟩
 · rintro ⟨⟨x,⟨hx,hxt⟩,rfl⟩,h2⟩
   refine ⟨?_,h2⟩
   rw [mem_preimage,hi.leftInvOn_invFunOn hx]; exact hxt
structure Good (S R:Set ℂ) (P:ℝ -> ℂ -> ℂ):Prop where
 cont:ContinuousOn (uncurry P) (Icc (0:ℝ) 1 ×ˢ S)
 mS:∀ ε ∈ Icc (0:ℝ) 1,∀ z ∈ S,P ε z ∈ S
 zero:∀ z ∈ S,P 0 z = z
 mR:∀ ε ∈ Icc (0:ℝ) 1,∀ z ∈ R,P ε z ∈ R
lemma Good.comp {S R:Set ℂ} {P Q:ℝ -> ℂ -> ℂ} (hP:Good S R P) (hQ:Good S R Q) :
 Good S R (fun ε z => Q ε (P ε z)) where
 cont:=by
  have h:ContinuousOn (fun p:ℝ × ℂ => (p.1,P p.1 p.2)) (Icc (0:ℝ) 1 ×ˢ S):=
   continuousOn_fst.prodMk hP.cont
  exact hQ.cont.comp h (fun p hp => ⟨hp.1,hP.mS _ hp.1 _ hp.2⟩)
 mS ε hε z hz:=hQ.mS ε hε _ (hP.mS ε hε z hz)
 zero z hz:=by
  have h0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  simp only [hP.zero z hz,hQ.zero z hz]
 mR ε hε z hz:=hQ.mR ε hε _ (hP.mR ε hε z hz)
namespace Corner
variable (C:Corner)
noncomputable def mu (z:ℂ):ℝ:=
 (C.ang z - C.lo ‖z - C.q‖) / (C.hi ‖z - C.q‖ - C.lo ‖z - C.q‖)
noncomputable def rad (ε:ℝ) (z:ℂ):ℝ:=‖z - C.q‖ + ε * (C.r/2 - ‖z - C.q‖)
noncomputable def mu' (ε:ℝ) (z:ℂ):ℝ:=1/2 + ‖z - C.q‖ / C.rad ε z * (C.mu z - 1/2)
noncomputable def push (ε:ℝ) (z:ℂ):ℂ:=
 if C.r/2 ≤ ‖z - C.q‖ then z else
  C.pt (C.rad ε z) (C.lo (C.rad ε z)
   + C.mu' ε z * (C.hi (C.rad ε z) - C.lo (C.rad ε z)))
lemma clos {z:ℂ} (h:z ∈ closure C.wedge) (hz:‖z - C.q‖ < C.r) (h0:z ≠ C.q) :
 C.mu z ∈ Icc (0:ℝ) 1:=by
 obtain ⟨x0,h1,h2⟩:=exists_between hz
 have hx00:0 ≤ x0:=le_trans (norm_nonneg _) h1.le
 set K:=(fun p:ℝ × ℝ => C.pt p.1 (C.lo p.1 + p.2 * (C.hi p.1 - C.lo p.1)))
  '' (Icc 0 x0 ×ˢ Icc 0 1) with hK
 have hsub:Icc (0:ℝ) x0 ⊆ Icc 0 C.r:=Icc_subset_Icc le_rfl h2.le
 have hKc:IsCompact K:=by
  refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  have a:ContinuousOn (fun p:ℝ × ℝ => C.lo p.1) (Icc 0 x0 ×ˢ Icc 0 1):=
   C.clo.comp continuousOn_fst (fun p hp => hsub hp.1)
  have b:ContinuousOn (fun p:ℝ × ℝ => C.hi p.1) (Icc 0 x0 ×ˢ Icc 0 1):=
   C.chi.comp continuousOn_fst (fun p hp => hsub hp.1)
  unfold pt
  refine continuousOn_const.add ((continuous_ofReal.comp_continuousOn continuousOn_fst).mul ?_)
  refine continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const)
  exact continuous_ofReal.comp_continuousOn (a.add (continuousOn_snd.mul (b.sub a)))
 have hzK:z ∈ K:=by
  have h3:z ∈ closure (ball C.q x0 ∩ C.wedge):=
   isOpen_ball.inter_closure ⟨by rwa [mem_ball,dist_eq_norm],h⟩
  refine closure_minimal ?_ hKc.isClosed h3
  rintro w ⟨hw1,hw2⟩
  rw [C.wedge_eq_image] at hw2
  obtain ⟨p,⟨hp1,hp2⟩,rfl⟩:=hw2
  rw [mem_ball,dist_eq_norm,C.norm_pt hp1.1.le] at hw1
  exact ⟨p,⟨⟨hp1.1.le,hw1.le⟩,Ioo_subset_Icc_self hp2⟩,rfl⟩
 obtain ⟨⟨x,m⟩,⟨hx,hm⟩,e⟩:=hzK
 simp only at e
 have hxn:‖z - C.q‖ = x:=by rw [<-e,C.norm_pt hx.1]
 have hxpos:0 < x:=by rw [<-hxn,norm_pos_iff,sub_ne_zero]; exact h0
 have hxr:x ∈ Ioo 0 C.r:=⟨hxpos,lt_of_le_of_lt hx.2 h2⟩
 have hd:0 < C.hi x - C.lo x:=sub_pos.2 (C.lt x hxr)
 have hang:C.ang z = C.lo x + m * (C.hi x - C.lo x):=by
  rw [<-e,C.ang_pt hxr]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hm.1 hd.le),
   by nlinarith [mul_le_of_le_one_left hd.le hm.2]⟩
 unfold mu
 rw [hxn,hang,add_sub_cancel_left,mul_div_cancel_right₀ _ hd.ne']
 exact hm
lemma push_far {ε:ℝ} {z:ℂ} (h:C.r/2 ≤ ‖z - C.q‖):C.push ε z = z:=if_pos h
lemma push_zero {z:ℂ}:C.push 0 z = z:=by
 unfold push
 split_ifs with h
 · rfl
 have er:C.rad 0 z = ‖z - C.q‖:=by unfold rad; ring
 rw [er]
 rcases eq_or_ne ‖z - C.q‖ 0 with h0 | h0
 · rw [h0]
   have:z = C.q:=by rwa [norm_eq_zero,sub_eq_zero] at h0
   rw [this]; simp [pt]
 have em:C.mu' 0 z = C.mu z:=by unfold mu'; rw [er,div_self h0]; ring
 rw [em]
 have hx:‖z - C.q‖ ∈ Ioo 0 C.r:=
  ⟨lt_of_le_of_ne (norm_nonneg _) h0.symm,by linarith [C.hr]⟩
 have hd:C.hi ‖z - C.q‖ - C.lo ‖z - C.q‖ ≠ 0:=(sub_pos.2 (C.lt _ hx)).ne'
 unfold mu
 rw [div_mul_cancel₀ _ hd,add_sub_cancel,C.pt_ang]
section
variable {ε:ℝ} {z:ℂ} (hε:ε ∈ Icc (0:ℝ) 1) (hz:‖z - C.q‖ ≤ C.r/2)
include hε hz
lemma rad_bounds:‖z - C.q‖ ≤ C.rad ε z ∧ C.rad ε z ≤ C.r/2:=by
 unfold rad
 have h:=sub_nonneg.2 hz
 exact ⟨le_add_of_nonneg_right (mul_nonneg hε.1 h),
  by nlinarith [mul_le_of_le_one_left h hε.2]⟩
lemma ratio_bounds:‖z - C.q‖ / C.rad ε z ∈ Icc (0:ℝ) 1:=by
 have h:=(C.rad_bounds hε hz).1
 have h0:0 ≤ C.rad ε z:=le_trans (norm_nonneg _) h
 exact ⟨div_nonneg (norm_nonneg _) h0,div_le_one_of_le₀ h h0⟩
end
variable {R:Set ℂ} (hR:R ∩ ball C.q C.r = C.wedge)
include hR
lemma wedge_subR:C.wedge ⊆ R:=by
 intro z hz; rw [<-hR] at hz; exact hz.1
lemma mu_cl {z:ℂ} (h:z ∈ closure R) (hz:‖z - C.q‖ < C.r) (h0:z ≠ C.q) :
 C.mu z ∈ Icc (0:ℝ) 1:=by
 refine C.clos ?_ hz h0
 have h1:z ∈ closure (ball C.q C.r ∩ R):=
  isOpen_ball.inter_closure ⟨by rwa [mem_ball,dist_eq_norm],h⟩
 rwa [inter_comm,hR] at h1
lemma mu'_cl {ε:ℝ} {z:ℂ} (hε:ε ∈ Icc (0:ℝ) 1) (h:z ∈ closure R)
 (hz:‖z - C.q‖ ≤ C.r/2):C.mu' ε z ∈ Icc (0:ℝ) 1:=by
 unfold mu'
 rcases eq_or_ne z C.q with h0 | h0
 · rw [h0,sub_self,norm_zero,zero_div,zero_mul,add_zero]; norm_num
 have h1:=C.mu_cl hR h (lt_of_le_of_lt hz (by linarith [C.hr])) h0
 have h2:=C.ratio_bounds hε hz
 set a:=‖z - C.q‖ / C.rad ε z
 constructor
 · nlinarith [mul_nonneg h2.1 h1.1,h2.2]
 · nlinarith [mul_le_mul_of_nonneg_left h1.2 h2.1,h2.2]
lemma push_cont:ContinuousOn (uncurry C.push) (Icc (0:ℝ) 1 ×ˢ closure R):=by
 have hr:=C.hr
 set F:ℝ × ℂ -> ℂ:=fun p => C.pt (C.rad p.1 p.2) (C.lo (C.rad p.1 p.2)
  + C.mu' p.1 p.2 * (C.hi (C.rad p.1 p.2) - C.lo (C.rad p.1 p.2))) with hF
 set A:=(Icc (0:ℝ) 1 ×ˢ closure R) ∩ {p:ℝ × ℂ | C.r/2 ≤ ‖p.2 - C.q‖} with hA
 set B:=(Icc (0:ℝ) 1 ×ˢ closure R) ∩ {p:ℝ × ℂ | ‖p.2 - C.q‖ ≤ C.r/2} with hB
 have hn:Continuous fun p:ℝ × ℂ => ‖p.2 - C.q‖:=by fun_prop
 have hAc:IsClosed A:=(isClosed_Icc.prod isClosed_closure).inter
  (isClosed_le continuous_const hn)
 have hBc:IsClosed B:=(isClosed_Icc.prod isClosed_closure).inter
  (isClosed_le hn continuous_const)
 have hrad:Continuous fun p:ℝ × ℂ => C.rad p.1 p.2:=by unfold rad; fun_prop
 have hradm:MapsTo (fun p:ℝ × ℂ => C.rad p.1 p.2) B (Icc 0 C.r):=fun p hp => by
  have h:=C.rad_bounds hp.1.1 hp.2
  exact ⟨le_trans (norm_nonneg _) h.1,by linarith [h.2]⟩
 have hlo:ContinuousOn (fun p:ℝ × ℂ => C.lo (C.rad p.1 p.2)) B:=
  C.clo.comp hrad.continuousOn hradm
 have hhi:ContinuousOn (fun p:ℝ × ℂ => C.hi (C.rad p.1 p.2)) B:=
  C.chi.comp hrad.continuousOn hradm
 have hFA:ContinuousOn (uncurry C.push) A:=
  continuousOn_snd.congr (fun p hp => C.push_far hp.2)
 have hFB:ContinuousOn F B:=by
  intro p0 hp0
  by_cases h0:p0.2 = C.q
  swap
  ·
   have hx0:0 < ‖p0.2 - C.q‖:=by rwa [norm_pos_iff,sub_ne_zero]
   have hxr:‖p0.2 - C.q‖ ∈ Ioo 0 C.r:=⟨hx0,lt_of_le_of_lt hp0.2 (by linarith)⟩
   have hrp:0 < C.rad p0.1 p0.2:=lt_of_lt_of_le hx0 (C.rad_bounds hp0.1.1 hp0.2).1
   have hmu:ContinuousWithinAt (fun p:ℝ × ℂ => C.mu p.2) B p0:=by
    have hIcc:Icc 0 C.r ∈ 𝓝 ‖p0.2 - C.q‖:=Icc_mem_nhds hxr.1 hxr.2
    have a:ContinuousAt (fun p:ℝ × ℂ => C.lo ‖p.2 - C.q‖) p0:=
     ContinuousAt.comp (g:=C.lo) (C.clo.continuousAt hIcc) hn.continuousAt
    have b:ContinuousAt (fun p:ℝ × ℂ => C.hi ‖p.2 - C.q‖) p0:=
     ContinuousAt.comp (g:=C.hi) (C.chi.continuousAt hIcc) hn.continuousAt
    have m:ContinuousAt (fun p:ℝ × ℂ => C.mid ‖p.2 - C.q‖) p0:=
     ContinuousAt.comp (g:=C.mid) (C.continuousAt_mid hxr) hn.continuousAt
    have hang:ContinuousAt C.ang p0.2:=by
     have hmm:ContinuousAt (fun z => C.mid ‖z - C.q‖) p0.2:=
      ContinuousAt.comp (g:=C.mid) (C.continuousAt_mid hxr)
       (continuousAt_id.sub continuousAt_const).norm
     have hw:ContinuousAt
      (fun z => (z - C.q) * exp (-((C.mid ‖z - C.q‖:ℝ):ℂ) * I)) p0.2:=by
      refine (continuousAt_id.sub continuousAt_const).mul ?_
      exact continuous_exp.continuousAt.comp
       (((continuous_ofReal.continuousAt.comp hmm).neg).mul continuousAt_const)
     unfold ang
     refine hmm.add ((continuousAt_arg ?_).comp hw)
     have hm01:=C.mu_cl hR hp0.1.2 hxr.2 h0
     have hd:0 < C.hi ‖p0.2 - C.q‖ - C.lo ‖p0.2 - C.q‖:=sub_pos.2 (C.lt _ hxr)
     unfold mu at hm01
     have hb1:=(le_div_iff₀ hd).1 hm01.1
     have hb2:=(div_le_one hd).1 hm01.2
     have hwide:=C.wide _ hxr
     refine mem_slitPlane_iff_arg.2 ⟨?_,mul_ne_zero (norm_pos_iff.1 hx0) (exp_ne_zero _)⟩
     have e:arg ((p0.2 - C.q) * exp (-((C.mid ‖p0.2 - C.q‖:ℝ):ℂ) * I))
      = C.ang p0.2 - C.mid ‖p0.2 - C.q‖:=by unfold ang; ring
     rw [e]
     refine (lt_of_le_of_lt (le_refl _) ?_).ne
     unfold mid; linarith
    have hang':ContinuousAt (fun p:ℝ × ℂ => C.ang p.2) p0:=
     ContinuousAt.comp (g:=C.ang) (f:=Prod.snd) hang continuousAt_snd
    unfold mu
    exact ((hang'.sub a).div (b.sub a) (sub_pos.2 (C.lt _ hxr)).ne').continuousWithinAt
   have hm':ContinuousWithinAt (fun p:ℝ × ℂ => C.mu' p.1 p.2) B p0:=by
    unfold mu'
    exact continuousWithinAt_const.add ((hn.continuousWithinAt.div hrad.continuousWithinAt
     hrp.ne').mul (hmu.sub continuousWithinAt_const))
   rw [hF]; unfold pt
   refine continuousWithinAt_const.add ((continuous_ofReal.continuousAt.comp_continuousWithinAt
    hrad.continuousWithinAt).mul ?_)
   refine continuous_exp.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.mul ?_
    continuousWithinAt_const)
   exact continuous_ofReal.continuousAt.comp_continuousWithinAt
    ((hlo p0 hp0).add (hm'.mul ((hhi p0 hp0).sub (hlo p0 hp0))))
  ·
   have hx0:‖p0.2 - C.q‖ = 0:=by rw [h0,sub_self,norm_zero]
   rcases eq_or_lt_of_le hp0.1.1.1 with he | he
   · have hr0:C.rad p0.1 p0.2 = 0:=by unfold rad; rw [hx0,<-he]; ring
     have hF0:F p0 = C.q:=by simp [hF,hr0,pt]
     have h1:Tendsto (fun p:ℝ × ℂ => C.rad p.1 p.2) (𝓝[B] p0) (𝓝 0):=by
      rw [<-hr0]; exact hrad.continuousWithinAt
     rw [ContinuousWithinAt,hF0,tendsto_iff_norm_sub_tendsto_zero]
     refine h1.congr' ?_
     filter_upwards [self_mem_nhdsWithin] with p hp
     rw [hF,C.norm_pt (le_trans (norm_nonneg _) (C.rad_bounds hp.1.1 hp.2).1)]
   · have hrp:0 < C.rad p0.1 p0.2:=by
      unfold rad; rw [hx0,zero_add,sub_zero]; exact mul_pos he (by linarith)
     have h1:Tendsto (fun p:ℝ × ℂ => ‖p.2 - C.q‖ / C.rad p.1 p.2) (𝓝[B] p0) (𝓝 0):=by
      have:=(hn.continuousWithinAt (s:=B) (x:=p0)).div hrad.continuousWithinAt hrp.ne'
      have e:‖p0.2 - C.q‖ / C.rad p0.1 p0.2 = 0:=by rw [hx0,zero_div]
      rwa [ContinuousWithinAt,Pi.div_apply,e] at this
     have h2:Tendsto (fun p:ℝ × ℂ => ‖p.2 - C.q‖ / C.rad p.1 p.2 * (C.mu p.2 - 1/2))
      (𝓝[B] p0) (𝓝 0):=by
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hr:=C.ratio_bounds hp.1.1 hp.2
      rcases eq_or_ne p.2 C.q with hq | hq
      · rw [hq,sub_self,norm_zero,zero_div,zero_mul,norm_zero]
      have hm:=C.mu_cl hR hp.1.2 (lt_of_le_of_lt hp.2 (by linarith)) hq
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hr.1]
      refine mul_le_of_le_one_right hr.1 ?_
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
     have hm':ContinuousWithinAt (fun p:ℝ × ℂ => C.mu' p.1 p.2) B p0:=by
      have e:C.mu' p0.1 p0.2 = 1/2 + 0:=by
       unfold mu'; rw [hx0,zero_div,zero_mul]
      rw [ContinuousWithinAt,e]
      exact tendsto_const_nhds.add h2
     rw [hF]; unfold pt
     refine continuousWithinAt_const.add ((continuous_ofReal.continuousAt.comp_continuousWithinAt
      hrad.continuousWithinAt).mul ?_)
     refine continuous_exp.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.mul ?_
      continuousWithinAt_const)
     exact continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hlo p0 hp0).add (hm'.mul ((hhi p0 hp0).sub (hlo p0 hp0))))
 have hFB':ContinuousOn (uncurry C.push) B:=by
  refine hFB.congr (fun p hp => ?_)
  change C.push p.1 p.2 = F p
  rcases lt_or_eq_of_le (show ‖p.2 - C.q‖ ≤ C.r/2 from hp.2) with h | h
  · unfold push; rw [if_neg (not_le.2 h)]
  · rw [C.push_far h.ge]
    have er:C.rad p.1 p.2 = ‖p.2 - C.q‖:=by unfold rad; rw [h]; ring
    have h0:‖p.2 - C.q‖ ≠ 0:=by rw [h]; exact (half_pos C.hr).ne'
    have em:C.mu' p.1 p.2 = C.mu p.2:=by unfold mu'; rw [er,div_self h0]; ring
    have hx:‖p.2 - C.q‖ ∈ Ioo 0 C.r:=
     ⟨lt_of_le_of_ne (norm_nonneg _) h0.symm,by linarith⟩
    have hd:C.hi ‖p.2 - C.q‖ - C.lo ‖p.2 - C.q‖ ≠ 0:=(sub_pos.2 (C.lt _ hx)).ne'
    rw [hF]; simp only
    rw [er,em]; unfold mu
    rw [div_mul_cancel₀ _ hd,add_sub_cancel,C.pt_ang]
 refine (hFA.union_of_isClosed hFB' hAc hBc).mono (fun p hp => ?_)
 rcases le_total (C.r/2) ‖p.2 - C.q‖ with h | h
 · exact Or.inl ⟨hp,h⟩
 · exact Or.inr ⟨hp,h⟩
lemma push_near {ε:ℝ} {z:ℂ} (hε:ε ∈ Ioc (0:ℝ) 1) (h:z ∈ closure R)
 (hz:‖z - C.q‖ < C.r/2):C.push ε z ∈ C.wedge:=by
 have hr:=C.hr
 have hε':ε ∈ Icc (0:ℝ) 1:=Ioc_subset_Icc_self hε
 have hb:=C.rad_bounds hε' hz.le
 have hlt:‖z - C.q‖ < C.rad ε z:=by
  unfold rad; exact lt_add_of_pos_right _ (mul_pos hε.1 (sub_pos.2 hz))
 have hx:C.rad ε z ∈ Ioo 0 C.r:=
  ⟨lt_of_le_of_lt (norm_nonneg _) hlt,lt_of_le_of_lt hb.2 (by linarith)⟩
 have hrat:‖z - C.q‖ / C.rad ε z < 1:=(div_lt_one hx.1).2 hlt
 have hrat0:=(C.ratio_bounds hε' hz.le).1
 have hm:C.mu' ε z ∈ Ioo (0:ℝ) 1:=by
  unfold mu'
  rcases eq_or_ne z C.q with h0 | h0
  · rw [h0,sub_self,norm_zero,zero_div,zero_mul,add_zero]; norm_num
  have h1:=C.mu_cl hR h (lt_trans hz (by linarith)) h0
  set a:=‖z - C.q‖ / C.rad ε z
  constructor
  · nlinarith [mul_nonneg hrat0 h1.1]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 hrat0]
 unfold push
 rw [if_neg (not_le.2 hz)]
 have hd:0 < C.hi (C.rad ε z) - C.lo (C.rad ε z):=sub_pos.2 (C.lt _ hx)
 refine ⟨_,_,hx,⟨lt_add_of_pos_right _ (mul_pos hm.1 hd),?_⟩,rfl⟩
 have:=mul_lt_of_lt_one_left hd hm.2
 linarith
lemma push_good (hRo:IsOpen R):Good (closure R) R C.push where
 cont:=C.push_cont hR
 zero z _:=C.push_zero
 mR ε hε z hz:=by
  rcases le_or_gt (C.r/2) ‖z - C.q‖ with h | h
  · rwa [C.push_far h]
  rcases eq_or_lt_of_le hε.1 with he | he
  · rwa [<-he,C.push_zero]
  exact C.wedge_subR hR (C.push_near hR ⟨he,hε.2⟩ (subset_closure hz) h)
 mS ε hε z hz:=by
  rcases le_or_gt (C.r/2) ‖z - C.q‖ with h | h
  · rwa [C.push_far h]
  rcases eq_or_lt_of_le hε.1 with he | he
  · rwa [<-he,C.push_zero]
  exact subset_closure (C.wedge_subR hR (C.push_near hR ⟨he,hε.2⟩ hz h))
end Corner
end PZ
namespace PZ
open Set Metric Filter Complex Function
open scoped Topology Real ComplexConjugate
namespace Origin
variable {D:Data} {O:Origin D}
lemma isCompact_E (D:Data) (i:Fin 6):IsCompact (D.E i):=by
 have hb:IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1):=isCompact_Icc.prod isCompact_Icc
 have hcl:IsClosed (D.E i):=by
  have e:D.E i = (Icc (0:ℝ) 1 ×ˢ univ) ∩ {p:ℝ × ℝ | |p.2| ≤ D.dT i p.1}:=by
   ext p; simp [Data.E]
  rw [e]
  have hc:ContinuousOn (fun p:ℝ × ℝ => (|p.2|,D.dT i p.1)) (Icc (0:ℝ) 1 ×ˢ univ):=
   (continuous_snd.abs.continuousOn).prodMk ((D.contdT i).comp continuousOn_fst
    (fun p hp => hp.1))
  exact hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
   isClosed_le_prod
 refine hb.of_isClosed_subset hcl (fun p hp => ⟨hp.1,?_⟩)
 have h1:=le_trans hp.2 (D.dT_le' i hp.1)
 exact abs_le.1 (le_trans h1 (by linarith [D.ε4]))
lemma T_injOn (D:Data) (i:Fin 6):InjOn (D.T i) (D.E i):=D.T_inj i
noncomputable def inv (D:Data) (i:Fin 6):ℂ -> ℝ × ℝ:=invFunOn (D.T i) (D.E i)
noncomputable def M (D:Data) (i:Fin 6):Set ℂ:=D.T i '' D.E i
lemma inv_mem {i:Fin 6} {z:ℂ} (hz:z ∈ M D i) :
 inv D i z ∈ D.E i ∧ D.T i (inv D i z) = z:=invFunOn_pos hz
lemma inv_T {i:Fin 6} {p:ℝ × ℝ} (hp:p ∈ D.E i):inv D i (D.T i p) = p:=
 (T_injOn D i).leftInvOn_invFunOn hp
lemma cont_inv (D:Data) (i:Fin 6):ContinuousOn (inv D i) (M D i):=
 continuousOn_invFunOn_compact (isCompact_E D i) (contT i) (T_injOn D i)
lemma isClosed_M (D:Data) (i:Fin 6):IsClosed (M D i):=
 ((isCompact_E D i).image_of_continuousOn (contT i)).isClosed
noncomputable def nu (D:Data) (i:Fin 6) (sg ε:ℝ) (p:ℝ × ℝ):ℝ:=
 p.2 + sg * (ε/2) * (D.dT i p.1 - |p.2|)
open Classical in
noncomputable def apush (D:Data) (i:Fin 6) (sg ε:ℝ) (z:ℂ):ℂ:=
 if z ∈ M D i then D.T i ((inv D i z).1,nu D i sg ε (inv D i z)) else z
lemma nu_abs {i:Fin 6} {sg ε:ℝ} (hsg:sg = 1 ∨ sg = -1) (hε:ε ∈ Icc (0:ℝ) 1)
 {p:ℝ × ℝ} (hp:p ∈ D.E i):|nu D i sg ε p| ≤ D.dT i p.1:=by
 have h1:0 ≤ D.dT i p.1 - |p.2|:=sub_nonneg.2 hp.2
 have h2:(ε/2) * (D.dT i p.1 - |p.2|) ≤ D.dT i p.1 - |p.2|:=
  mul_le_of_le_one_left h1 (by linarith [hε.2])
 have h3:0 ≤ (ε/2) * (D.dT i p.1 - |p.2|):=mul_nonneg (by linarith [hε.1]) h1
 unfold nu
 refine le_trans (abs_add_le _ _) ?_
 have:|sg * (ε/2) * (D.dT i p.1 - |p.2|)| = (ε/2) * (D.dT i p.1 - |p.2|):=by
  rw [mul_assoc,abs_mul,abs_of_nonneg h3]
  rcases hsg with h | h <;> rw [h] <;> simp
 rw [this]; linarith
lemma apush_eq_self {i:Fin 6} {sg ε:ℝ} {z:ℂ} (hz:z ∉ D.A i '' W D i) :
 apush D i sg ε z = z:=by
 unfold apush
 split_ifs with h
 swap
 · rfl
 obtain ⟨hp,e⟩:=inv_mem h
 set p:=inv D i z
 have h0:D.dT i p.1 - |p.2| = 0:=by
  by_contra hne
  have h1:|p.2| < D.dT i p.1:=lt_of_le_of_ne hp.2 (fun e => hne (by rw [e,sub_self]))
  have h2:p.1 ∈ Ioo (0:ℝ) 1:=by
   have hd:0 < D.dT i p.1:=lt_of_le_of_lt (abs_nonneg _) h1
   refine ⟨lt_of_le_of_ne hp.1.1 (fun e => ?_),lt_of_le_of_ne hp.1.2 (fun e => ?_)⟩
   · rw [<-e,D.dT_zero] at hd; exact lt_irrefl _ hd
   · rw [e,D.dT_one] at hd; exact lt_irrefl _ hd
  refine hz ⟨(p.1:ℂ) + (p.2:ℂ) * I,⟨by simpa using h2,by simpa using h1⟩,e⟩
 have:nu D i sg ε p = p.2:=by unfold nu; rw [h0,mul_zero,add_zero]
 rw [this]; exact e
lemma AW_sub_M (i:Fin 6):D.A i '' W D i ⊆ M D i:=by
 rintro z ⟨w,⟨h1,h2⟩,rfl⟩
 exact ⟨(w.re,w.im),memE h1 h2.le,by simp [Data.T,re_add_im]⟩
lemma apush_cont (i:Fin 6) {sg:ℝ} (hsg:sg = 1 ∨ sg = -1) (S:Set ℂ) :
 ContinuousOn (uncurry (apush D i sg)) (Icc (0:ℝ) 1 ×ˢ S):=by
 set F:ℝ × ℂ -> ℂ:=fun q => D.T i ((inv D i q.2).1,nu D i sg q.1 (inv D i q.2)) with hF
 have hA:IsClosed (Icc (0:ℝ) 1 ×ˢ M D i):=isClosed_Icc.prod (isClosed_M D i)
 have hB:IsClosed (Icc (0:ℝ) 1 ×ˢ (D.A i '' W D i)ᶜ):=
  isClosed_Icc.prod (isOpen_AW i).isClosed_compl
 have h1:ContinuousOn (uncurry (apush D i sg)) (Icc (0:ℝ) 1 ×ˢ M D i):=by
  have hg:ContinuousOn (fun q:ℝ × ℂ => inv D i q.2) (Icc (0:ℝ) 1 ×ˢ M D i):=
   (cont_inv D i).comp continuousOn_snd (fun q hq => hq.2)
  have hg1:=continuous_fst.comp_continuousOn hg
  have hg2:=continuous_snd.comp_continuousOn hg
  have hd:ContinuousOn (fun q:ℝ × ℂ => D.dT i (inv D i q.2).1) (Icc (0:ℝ) 1 ×ˢ M D i):=
   (D.contdT i).comp hg1 (fun q hq => (inv_mem hq.2).1.1)
  have hn:ContinuousOn (fun q:ℝ × ℂ => nu D i sg q.1 (inv D i q.2))
   (Icc (0:ℝ) 1 ×ˢ M D i):=by
   unfold nu
   exact hg2.add ((continuousOn_const.mul (continuousOn_fst.div_const 2)).mul
    (hd.sub hg2.abs))
  have hc:ContinuousOn F (Icc (0:ℝ) 1 ×ˢ M D i):=by
   refine (contT i).comp (hg1.prodMk hn) (fun q hq => ?_)
   have hp:=(inv_mem hq.2).1
   exact ⟨hp.1,nu_abs hsg hq.1 hp⟩
  exact hc.congr (fun q hq => if_pos hq.2)
 have h2:ContinuousOn (uncurry (apush D i sg)) (Icc (0:ℝ) 1 ×ˢ (D.A i '' W D i)ᶜ):=
  continuousOn_snd.congr (fun q hq => apush_eq_self hq.2)
 refine (h1.union_of_isClosed h2 hA hB).mono (fun q hq => ?_)
 by_cases h:q.2 ∈ M D i
 · exact Or.inl ⟨hq.1,h⟩
 · exact Or.inr ⟨hq.1,fun hw => h (AW_sub_M i hw)⟩
lemma apush_zero (i:Fin 6) (sg:ℝ) (z:ℂ):apush D i sg 0 z = z:=by
 unfold apush
 split_ifs with h
 swap
 · rfl
 have:nu D i sg 0 (inv D i z) = (inv D i z).2:=by unfold nu; ring
 rw [this]; exact (inv_mem h).2
section
variable {R:Set ℂ} (hRo:IsOpen R) {i:Fin 6} {sg:ℝ} (hsg:sg = 1 ∨ sg = -1)
 (hpos:∀ p ∈ D.E i,p.1 ∈ Ioo (0:ℝ) 1 -> 0 < sg * p.2 -> D.T i p ∈ R)
 (hneg:∀ p ∈ D.E i,p.1 ∈ Ioo (0:ℝ) 1 -> sg * p.2 < 0 -> D.T i p ∉ closure R)
include hsg hpos hneg
lemma side_ok {z:ℂ} (hz:z ∈ closure R) (hM:z ∈ M D i) :
 sg * (inv D i z).2 = |(inv D i z).2|:=by
 obtain ⟨hp,e⟩:=inv_mem hM
 set p:=inv D i z
 have h0:0 ≤ sg * p.2:=by
  by_contra h
  push Not at h
  have hn:p.2 ≠ 0:=fun e => by rw [e,mul_zero] at h; exact lt_irrefl _ h
  have hd:0 < D.dT i p.1:=lt_of_lt_of_le (abs_pos.2 hn) hp.2
  have ht:p.1 ∈ Ioo (0:ℝ) 1:=by
   refine ⟨lt_of_le_of_ne hp.1.1 (fun e => ?_),lt_of_le_of_ne hp.1.2 (fun e => ?_)⟩
   · rw [<-e,D.dT_zero] at hd; exact lt_irrefl _ hd
   · rw [e,D.dT_one] at hd; exact lt_irrefl _ hd
  exact hneg p hp ht h (e.symm ▸ hz)
 have:|sg * p.2| = |p.2|:=by
  rcases hsg with h | h <;> rw [h] <;> simp
 rw [<-this,abs_of_nonneg h0]
lemma apush_cases {ε:ℝ} (hε:ε ∈ Icc (0:ℝ) 1) {z:ℂ} (hz:z ∈ closure R) :
 apush D i sg ε z = z ∨ apush D i sg ε z ∈ R:=by
 by_cases hM:z ∈ M D i
 swap
 · left; unfold apush; rw [if_neg hM]
 obtain ⟨hp,e⟩:=inv_mem hM
 have hs:=side_ok hsg hpos hneg hz hM
 set p:=inv D i z with hpd
 have hv:apush D i sg ε z = D.T i (p.1,nu D i sg ε p):=by
  unfold apush; rw [if_pos hM]
 have hsn:sg * nu D i sg ε p = |p.2| + (ε/2) * (D.dT i p.1 - |p.2|):=by
  unfold nu
  have:sg * sg = 1:=by rcases hsg with h | h <;> rw [h] <;> norm_num
  linear_combination hs + (ε/2) * (D.dT i p.1 - |p.2|) * this
 have h1:0 ≤ (ε/2) * (D.dT i p.1 - |p.2|):=
  mul_nonneg (by linarith [hε.1]) (sub_nonneg.2 hp.2)
 rcases eq_or_lt_of_le (show 0 ≤ sg * nu D i sg ε p by
  rw [hsn]; exact add_nonneg (abs_nonneg _) h1) with h | h
 · left
   have:nu D i sg ε p = p.2:=by
    have hn:nu D i sg ε p = 0:=by
     rcases mul_eq_zero.1 h.symm with h' | h'
     · rcases hsg with a | a <;> rw [a] at h' <;> norm_num at h'
     · exact h'
    have:|p.2| = 0:=by
     rw [hsn] at h; linarith [abs_nonneg p.2]
    rw [hn,abs_eq_zero.1 this]
   rw [hv,this]; exact e
 · right
   have hab:=nu_abs (D:=D) hsg hε hp
   have hn:nu D i sg ε p ≠ 0:=fun e => by rw [e,mul_zero] at h; exact lt_irrefl _ h
   have hd:0 < D.dT i p.1:=lt_of_lt_of_le (abs_pos.2 hn) hab
   have ht:p.1 ∈ Ioo (0:ℝ) 1:=by
    refine ⟨lt_of_le_of_ne hp.1.1 (fun e => ?_),lt_of_le_of_ne hp.1.2 (fun e => ?_)⟩
    · rw [<-e,D.dT_zero] at hd; exact lt_irrefl _ hd
    · rw [e,D.dT_one] at hd; exact lt_irrefl _ hd
   rw [hv]
   exact hpos _ ⟨hp.1,hab⟩ ht h
include hRo
lemma apush_good:Good (closure R) R (apush D i sg) where
 cont:=apush_cont i hsg _
 zero z _:=apush_zero i sg z
 mS ε hε z hz:=by
  rcases apush_cases hsg hpos hneg hε hz with h | h
  · rwa [h]
  · exact subset_closure h
 mR ε hε z hz:=by
  rcases apush_cases hsg hpos hneg hε (subset_closure hz) with h | h
  · rwa [h]
  · exact h
lemma apush_arc {ε:ℝ} (hε:ε ∈ Ioc (0:ℝ) 1) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1)
 (hz:D.A i t ∈ closure R):apush D i sg ε (D.A i t) ∈ R:=by
 have hd:=D.dT_pos i ht
 have hp:((t,0):ℝ × ℝ) ∈ D.E i:=memE ht (by simpa using hd.le)
 have e:D.T i (t,0) = D.A i t:=D.T_real i t
 have hM:D.A i t ∈ M D i:=⟨_,hp,e⟩
 have hi:inv D i (D.A i t) = (t,0):=by rw [<-e,inv_T hp]
 have hε':=Ioc_subset_Icc_self hε
 have hv:apush D i sg ε (D.A i t) = D.T i (t,nu D i sg ε (t,0)):=by
  unfold apush; rw [if_pos hM,hi]
 have hsn:sg * nu D i sg ε (t,0) = (ε/2) * D.dT i t:=by
  unfold nu
  have:sg * sg = 1:=by rcases hsg with h | h <;> rw [h] <;> norm_num
  simp only [abs_zero,sub_zero,zero_add]
  linear_combination (ε/2) * D.dT i t * this
 rw [hv]
 refine hpos _ ⟨Ioo_subset_Icc_self ht,?_⟩ ht (by
  change 0 < sg * nu D i sg ε (t,0)
  rw [hsn]; exact mul_pos (half_pos hε.1) hd)
 exact nu_abs hsg hε' hp
end
noncomputable def cpush (D:Data) (ε:ℝ) (z:ℂ):ℂ:=
 ((1 - ε/2 * infDist z D.K:ℝ):ℂ) * z
lemma cpush_cont (D:Data):Continuous (uncurry (cpush D)):=by
 refine Continuous.mul ?_ continuous_snd
 exact continuous_ofReal.comp (continuous_const.sub ((continuous_fst.div_const 2).mul
  ((continuous_infDist_pt D.K).comp continuous_snd)))
lemma cpush_zero (D:Data) (z:ℂ):cpush D 0 z = z:=by simp [cpush]
lemma cpush_bounds {ε:ℝ} (hε:ε ∈ Icc (0:ℝ) 1) {z:ℂ} (hz:‖z‖ ≤ 1) :
 ‖z - cpush D ε z‖ ≤ infDist z D.K / 2 ∧ 0 ≤ 1 - ε/2 * infDist z D.K ∧
  (infDist z D.K ≤ 1):=by
 have h0:=infDist_nonneg (x:=z) (s:=D.K)
 have h1:infDist z D.K ≤ 1:=by
  refine le_trans (infDist_le_dist_of_mem D.zero_mem_K) ?_
  rwa [dist_zero_right]
 have h2:ε/2 * infDist z D.K ≤ infDist z D.K / 2:=by
  have:=mul_le_mul_of_nonneg_right hε.2 h0
  linarith
 have h3:0 ≤ ε/2 * infDist z D.K:=mul_nonneg (by linarith [hε.1]) h0
 refine ⟨?_,by linarith,h1⟩
 have e:z - cpush D ε z = ((ε/2 * infDist z D.K:ℝ):ℂ) * z:=by
  unfold cpush; push_cast; ring
 rw [e,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg h3]
 exact le_trans (mul_le_of_le_one_right h3 hz) h2
lemma cpush_R {j:Fin 6} {ε:ℝ} (hε:ε ∈ Icc (0:ℝ) 1) {z:ℂ} (hz:z ∈ O.R j) :
 cpush D ε z ∈ O.R j:=by
 have hO:=O.R_sub j hz
 have hn:‖z‖ < 1:=mem_ball_zero_iff.1 hO.1
 obtain ⟨h1,h2,h3⟩:=cpush_bounds (D:=D) hε hn.le
 have hd:0 < infDist z D.K:=
  (D.isCompact_K.isClosed.notMem_iff_infDist_pos ⟨0,D.zero_mem_K⟩).1 hO.2
 have hc:‖cpush D ε z‖ < 1:=by
  unfold cpush
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg h2]
  have:1 - ε/2 * infDist z D.K ≤ 1:=
   sub_le_self _ (mul_nonneg (by linarith [hε.1]) infDist_nonneg)
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) this) hn
 have hseg:segment ℝ z (cpush D ε z) ⊆ D.Om:=by
  intro w hw
  refine ⟨(convex_ball (0:ℂ) 1).segment_subset hO.1 (mem_ball_zero_iff.2 hc) hw,fun hK => ?_⟩
  have hb:w ∈ ball z (infDist z D.K):=by
   refine (convex_ball z _).segment_subset (mem_ball_self hd) ?_ hw
   rw [mem_ball,dist_comm,dist_eq_norm]
   linarith
  have:=infDist_le_dist_of_mem (x:=z) hK
  rw [mem_ball,dist_comm] at hb
  linarith
 have hpc:IsPreconnected (segment ℝ z (cpush D ε z)):=(convex_segment _ _).isPreconnected
 exact O.sub_R hpc hseg ⟨z,left_mem_segment _ _ _,hz⟩ (right_mem_segment _ _ _)
lemma cpush_good (j:Fin 6):Good (closure (O.R j)) (O.R j) (cpush D) where
 cont:=(cpush_cont D).continuousOn
 zero z _:=cpush_zero D z
 mR ε hε z hz:=cpush_R hε hz
 mS ε hε z hz:=by
  have hc:Continuous (cpush D ε):=
   (cpush_cont D).comp (continuous_const.prodMk continuous_id)
  exact map_mem_closure hc hz (fun w hw => cpush_R hε hw)
lemma cpush_circle {j:Fin 6} {ε:ℝ} (hε:ε ∈ Ioc (0:ℝ) 1) {q:ℂ} (hq:‖q‖ = 1)
 (hne:∀ m,q ≠ p D m) (hcl:q ∈ closure (O.R j)):cpush D ε q ∈ O.R j:=by
 have hε':=Ioc_subset_Icc_self hε
 obtain ⟨h1,h2,h3⟩:=cpush_bounds (D:=D) hε' hq.le
 have hK:q ∉ D.K:=by
  intro h
  obtain ⟨i,t,ht,e⟩:=mem_iUnion.1 h
  simp only at e
  rcases eq_or_lt_of_le ht.2 with a | a
  · exact hne i (by rw [<-e,a,ofReal_one]; rfl)
  · have:=D.lt_one (i:=i) ⟨ht.1,a⟩
    rw [e,hq] at this; exact lt_irrefl _ this
 have hd:0 < infDist q D.K:=
  (D.isCompact_K.isClosed.notMem_iff_infDist_pos ⟨0,D.zero_mem_K⟩).1 hK
 set H:=ball q (infDist q D.K) ∩ ball (0:ℂ) 1 with hH
 have hHO:H ⊆ D.Om:=by
  rintro w ⟨hw,hb⟩
  refine ⟨hb,fun hk => ?_⟩
  have:=infDist_le_dist_of_mem (x:=q) hk
  rw [mem_ball,dist_comm] at hw
  linarith
 have hHc:IsPreconnected H:=((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
 have hmeet:(H ∩ O.R j).Nonempty:=by
  obtain ⟨z,hz,hzj⟩:=mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hd)
  exact ⟨z,⟨hz,(O.R_sub j hzj).1⟩,hzj⟩
 refine O.sub_R hHc hHO hmeet ⟨?_,?_⟩
 · rw [mem_ball,dist_comm,dist_eq_norm]; linarith
 · rw [mem_ball_zero_iff]
   unfold cpush
   rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg h2,hq,mul_one]
   have:=mul_pos (half_pos hε.1) hd
   linarith
variable (T:∀ j,Tip O j)
lemma U_cl (j:Fin 6):∀ p ∈ D.E j,p.1 ∈ Ioo (0:ℝ) 1 -> 0 < (1:ℝ) * p.2 -> D.T j p ∈ O.R j:=by
 intro p hp ht h
 rw [one_mul] at h
 exact O.U_sub_R j ⟨p,⟨ht,h,(le_abs_self _).trans hp.2⟩,rfl⟩
lemma U_out (j:Fin 6):∀ p ∈ D.E j,p.1 ∈ Ioo (0:ℝ) 1 -> (1:ℝ) * p.2 < 0 →
 D.T j p ∉ closure (O.R j):=by
 intro p hp ht h hcl
 rw [one_mul] at h
 have hV:D.T j p ∈ V D j:=⟨p,⟨ht,(abs_le.1 hp.2).1,h⟩,rfl⟩
 have hR:=O.V_sub_R j hV
 obtain ⟨z,hz,hzj⟩:=mem_closure_iff.1 hcl _ (O.isOpen_R (j-1)) hR
 exact sub_one_ne j (O.R_inj ⟨z,hz,hzj⟩)
lemma V_cl (j:Fin 6):∀ p ∈ D.E (j+1),p.1 ∈ Ioo (0:ℝ) 1 -> 0 < (-1:ℝ) * p.2 →
 D.T (j+1) p ∈ O.R j:=by
 intro p hp ht h
 rw [neg_one_mul,neg_pos] at h
 have:=O.V_sub_R (j+1) ⟨p,⟨ht,(abs_le.1 hp.2).1,h⟩,rfl⟩
 rwa [add_sub_cancel_right] at this
lemma V_out (j:Fin 6):∀ p ∈ D.E (j+1),p.1 ∈ Ioo (0:ℝ) 1 -> (-1:ℝ) * p.2 < 0 →
 D.T (j+1) p ∉ closure (O.R j):=by
 intro p hp ht h hcl
 rw [neg_one_mul,neg_lt_zero] at h
 have hR:=O.U_sub_R (j+1) ⟨p,⟨ht,h,(le_abs_self _).trans hp.2⟩,rfl⟩
 obtain ⟨z,hz,hzj⟩:=mem_closure_iff.1 hcl _ (O.isOpen_R (j+1)) hR
 exact add_one_ne j (O.R_inj ⟨z,hz,hzj⟩)
lemma R_tipM' (j:Fin 6):O.R j ∩ ball (cM T (j+1)).q (cM T (j+1)).r = (cM T (j+1)).wedge:=by
 have:=R_tipM T (j+1)
 rwa [add_sub_cancel_right] at this
noncomputable def P (j:Fin 6) (ε:ℝ) (z:ℂ):ℂ:=
 cpush D ε (apush D (j+1) (-1) ε (apush D j 1 ε
  ((cM T (j+1)).push ε ((cP T j).push ε ((O.corner j).push ε z)))))
lemma P_good (j:Fin 6):Good (closure (O.R j)) (O.R j) (P T j):=by
 have g0:=(O.corner j).push_good (R:=O.R j) (O.wedge_eq j) (O.isOpen_R j)
 have g1:=(cP T j).push_good (R:=O.R j) (R_tipP T j) (O.isOpen_R j)
 have g2:=(cM T (j+1)).push_good (R:=O.R j) (R_tipM' T j) (O.isOpen_R j)
 have a1:=apush_good (D:=D) (R:=O.R j) (i:=j) (sg:=1) (O.isOpen_R j) (Or.inl rfl)
  (U_cl j) (U_out j)
 have a2:=apush_good (D:=D) (R:=O.R j) (i:=j+1) (sg:=-1) (O.isOpen_R j) (Or.inr rfl)
  (V_cl j) (V_out j)
 exact ((((g0.comp g1).comp g2).comp a1).comp a2).comp (cpush_good j)
lemma P_R (j:Fin 6) {ε:ℝ} (hε:ε ∈ Ioc (0:ℝ) 1) {z:ℂ} (hz:z ∈ closure (O.R j)) :
 P T j ε z ∈ O.R j:=by
 have hε':=Ioc_subset_Icc_self hε
 have g0:=(O.corner j).push_good (R:=O.R j) (O.wedge_eq j) (O.isOpen_R j)
 have g1:=(cP T j).push_good (R:=O.R j) (R_tipP T j) (O.isOpen_R j)
 have g2:=(cM T (j+1)).push_good (R:=O.R j) (R_tipM' T j) (O.isOpen_R j)
 have a1:=apush_good (D:=D) (R:=O.R j) (i:=j) (sg:=1) (O.isOpen_R j) (Or.inl rfl)
  (U_cl j) (U_out j)
 have a2:=apush_good (D:=D) (R:=O.R j) (i:=j+1) (sg:=-1) (O.isOpen_R j) (Or.inr rfl)
  (V_cl j) (V_out j)
 have g3:=cpush_good (O:=O) j
 have s1:∀ w ∈ O.R j,cpush D ε (apush D (j+1) (-1) ε (apush D j 1 ε w)) ∈ O.R j:=
  fun w hw => g3.mR ε hε' _ (a2.mR ε hε' _ (a1.mR ε hε' _ hw))
 unfold P
 by_cases c0:‖z - (O.corner j).q‖ < (O.corner j).r/2
 · have h:=(O.corner j).wedge_subR (O.wedge_eq j)
    ((O.corner j).push_near (O.wedge_eq j) hε hz c0)
   exact s1 _ (g2.mR ε hε' _ (g1.mR ε hε' _ h))
 rw [(O.corner j).push_far (not_lt.1 c0)]
 by_cases c1:‖z - (cP T j).q‖ < (cP T j).r/2
 · have h:=(cP T j).wedge_subR (R_tipP T j) ((cP T j).push_near (R_tipP T j) hε hz c1)
   exact s1 _ (g2.mR ε hε' _ h)
 rw [(cP T j).push_far (not_lt.1 c1)]
 by_cases c2:‖z - (cM T (j+1)).q‖ < (cM T (j+1)).r/2
 · have h:=(cM T (j+1)).wedge_subR (R_tipM' T j)
    ((cM T (j+1)).push_near (R_tipM' T j) hε hz c2)
   exact s1 _ h
 rw [(cM T (j+1)).push_far (not_lt.1 c2)]
 by_cases hR:z ∈ O.R j
 · exact s1 _ hR
 have n0:z ≠ 0:=by
  rintro rfl
  exact c0 (by
   change ‖(0:ℂ) - 0‖ < O.ρ/2
   rw [sub_zero,norm_zero]; exact half_pos O.hρ)
 have n1:z ≠ p D j:=by
  rintro rfl
  exact c1 (by
   change ‖p D j - p D j‖ < (T j).r/2
   rw [sub_self,norm_zero]; exact half_pos (T j).hr)
 have n2:z ≠ p D (j+1):=by
  rintro rfl
  exact c2 (by
   change ‖p D (j+1) - p D (j+1)‖ < (T (j+1)).r/2
   rw [sub_self,norm_zero]; exact half_pos (T (j+1)).hr)
 have hG:z ∈ Gam D j '' Icc 0 3:=by
  have:=hz
  rw [Gam_cl T j] at this
  exact this.resolve_left hR
 obtain ⟨τ,hτ,e⟩:=hG
 have inner:∀ i:Fin 6,∀ t ∈ Icc (0:ℝ) 1,D.A i t = z -> z ≠ p D i -> t ∈ Ioo (0:ℝ) 1:=by
  intro i t ht e hn
  refine ⟨lt_of_le_of_ne ht.1 (fun h => ?_),lt_of_le_of_ne ht.2 (fun h => ?_)⟩
  · exact n0 (by rw [<-e,<-h,ofReal_zero,D.zero])
  · exact hn (by rw [<-e,h,ofReal_one]; rfl)
 rcases le_or_gt τ 1 with h1 | h1
 · rw [Gam1 h1] at e
   have ht:=inner j τ ⟨hτ.1,h1⟩ e n1
   have h:=apush_arc (D:=D) (R:=O.R j) (i:=j) (sg:=1) (O.isOpen_R j) (Or.inl rfl)
    (U_cl j) (U_out j) hε ht (e.symm ▸ hz)
   rw [e] at h
   exact g3.mR ε hε' _ (a2.mR ε hε' _ h)
 rcases lt_or_ge τ 2 with h2 | h2
 · have hq:‖z‖ = 1:=by rw [<-e,Gam2 T ⟨h1.le,h2.le⟩,norm_expI]
   have hne:∀ m,z ≠ p D m:=by
    intro m hm
    have hu:(τ-1) * chi D j ∈ Ioo 0 (chi D j):=
     ⟨mul_pos (by linarith) (chi_pos j),mul_lt_of_lt_one_left (chi_pos j) (by linarith)⟩
    rw [<-e,Gam2 T ⟨h1.le,h2.le⟩,exp_ang0_add] at hm
    exact free hu hm
   have notM:∀ i:Fin 6,z ∉ M D i:=by
    intro i hM
    obtain ⟨w,hw,ew⟩:=hM
    rcases eq_or_lt_of_le hw.1.2 with h | h
    · have h0:w.2 = 0:=by
       have:=hw.2
       rw [h,D.dT_one] at this
       exact abs_nonpos_iff.1 this
      refine hne i ?_
      have:w = (1,0):=Prod.ext h h0
      rw [this,D.T_real,ofReal_one] at ew
      exact ew.symm
    · have:=D.T_norm_lt hw h
      rw [ew,hq] at this; exact lt_irrefl _ this
   have e1:apush D j 1 ε z = z:=by unfold apush; rw [if_neg (notM j)]
   have e2:apush D (j+1) (-1) ε z = z:=by unfold apush; rw [if_neg (notM (j+1))]
   rw [e1,e2]
   exact cpush_circle hε hq hne hz
 · rw [Gam3 T h2] at e
   have ht:=inner (j+1) (3-τ) ⟨by linarith [hτ.2],by linarith⟩ e n2
   have e1:apush D j 1 ε z = z:=by
    refine apush_eq_self (fun hw => ?_)
    obtain ⟨w,hw,ew⟩:=AW_sub_M j hw
    have h3:((3 - τ,0):ℝ × ℝ) ∈ D.E (j+1):=
     memE ht (by simpa using (D.dT_pos (j+1) ht).le)
    have h4:D.T j w = D.T (j+1) (3 - τ,0):=by rw [ew,D.T_real,e]
    have h5:=(D.T_disj (add_one_ne j).symm hw h3 h4).2
    exact ht.1.ne' h5
   rw [e1]
   have h:=apush_arc (D:=D) (R:=O.R j) (i:=j+1) (sg:=-1) (O.isOpen_R j) (Or.inr rfl)
    (V_cl j) (V_out j) hε ht (e.symm ▸ hz)
   rw [e] at h
   exact g3.mR ε hε' _ h
end Origin
end PZ
namespace PZ
open Set Metric Filter Complex Function
open scoped Topology Real ComplexConjugate
lemma log_univ {G:ℂ -> ℂ} (hG:Continuous G) (h0:∀ z,G z ≠ 0) :
 ∃ l:ℂ -> ℂ,Continuous l ∧ ∀ z,exp (l z) = G z:=by
 have hs:IsSimplyConnected (univ:Set ℂ):=by
  have:ContractibleSpace (univ:Set ℂ):=convex_univ.contractibleSpace univ_nonempty
  exact (inferInstance:SimplyConnectedSpace (univ:Set ℂ))
 obtain ⟨l,hl,he⟩:=Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ hG.continuousOn
  (by rintro ⟨z,-,hz⟩; exact h0 z hz)
 exact ⟨l,continuousOn_univ.1 hl,fun z => he (mem_univ z)⟩
noncomputable def clamp (z:ℂ):ℂ:=((max 1 ‖z‖)⁻¹:ℝ) • z
lemma clamp_cont:Continuous clamp:=by
 have h:Continuous fun z:ℂ => max (1:ℝ) ‖z‖:=continuous_const.max continuous_norm
 refine Continuous.smul (h.inv₀ (fun z => ?_)) continuous_id
 exact (lt_of_lt_of_le one_pos (le_max_left (1:ℝ) ‖z‖)).ne'
lemma clamp_mem (z:ℂ):clamp z ∈ closedBall (0:ℂ) 1:=by
 have h:0 < max 1 ‖z‖:=lt_of_lt_of_le one_pos (le_max_left _ _)
 rw [mem_closedBall_zero_iff,clamp,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 h),
  inv_mul_le_iff₀ h,mul_one]
 exact le_max_right _ _
lemma clamp_id {z:ℂ} (h:‖z‖ ≤ 1):clamp z = z:=by
 rw [clamp,max_eq_left h,inv_one,one_smul]
namespace Origin
variable {D:Data} {O:Origin D} (T:∀ j,Tip O j)
noncomputable def bend (D:Data) (j:Fin 6) (t:ℝ):ℂ:=
 if 0 ≤ t then D.A j t else D.A (j+1) ((-t:ℝ):ℂ)
lemma bend_cont (j:Fin 6):ContinuousOn (bend D j) (Icc (-1) 1):=by
 have e:Icc (-1:ℝ) 1 = Icc (-1) 0 ∪ Icc 0 1:=by
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
 rw [e]
 refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
 · have:ContinuousOn (fun t:ℝ => D.A (j+1) ((-t:ℝ):ℂ)) (Icc (-1) 0):=
    (D.contReal (j+1)).comp continuous_neg.continuousOn (fun t ht =>
     ⟨neg_nonneg.2 ht.2,neg_le.1 ht.1⟩)
   refine this.congr (fun t ht => ?_)
   unfold bend
   split_ifs with h
   · have:t = 0:=le_antisymm ht.2 h
     simp [this,D.zero]
   · rfl
 · exact (D.contReal j).congr (fun t ht => if_pos ht.1)
lemma bend_inj (j:Fin 6):InjOn (bend D j) (Icc (-1) 1):=by
 have hj:j ≠ j + 1:=(add_one_ne j).symm
 have pos:∀ t ∈ Icc (-1:ℝ) 1,0 ≤ t -> t ∈ Icc (0:ℝ) 1:=fun t ht h => ⟨h,ht.2⟩
 have neg:∀ t ∈ Icc (-1:ℝ) 1,¬ 0 ≤ t -> -t ∈ Icc (0:ℝ) 1:=fun t ht h =>
  ⟨by linarith [not_le.1 h],by linarith [ht.1]⟩
 intro a ha b hb e
 unfold bend at e
 split_ifs at e with h1 h2 h2
 · exact D.inj_real (pos a ha h1) (pos b hb h2) e
 · have:=(D.ne_of hj (pos a ha h1) (neg b hb h2) e).2
   linarith [not_le.1 h2]
 · have:=(D.ne_of hj (pos b hb h2) (neg a ha h1) e.symm).2
   linarith [not_le.1 h1]
 · have:=D.inj_real (neg a ha h1) (neg b hb h2) e
   linarith
lemma bend_arcs (j:Fin 6):bend D j '' Icc (-1) 1 = D.arc j ∪ D.arc (j+1):=by
 apply subset_antisymm
 · rintro z ⟨t,ht,rfl⟩
   unfold bend
   split_ifs with h
   · exact Or.inl (D.mem_arc j ⟨h,ht.2⟩)
   · exact Or.inr (D.mem_arc _ ⟨by linarith [not_le.1 h],by linarith [ht.1]⟩)
 · rintro z (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
   · exact ⟨t,⟨by linarith [ht.1],ht.2⟩,if_pos ht.1⟩
   · refine ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
     unfold bend
     split_ifs with h
     · have:t = 0:=le_antisymm (by linarith) ht.1
       simp [this,D.zero]
     · rw [neg_neg]
lemma retract (T:∀ j,Tip O j) (j:Fin 6):∃ r:ℂ -> ℂ,ContinuousOn r (closedBall 0 1) ∧
 MapsTo r (closedBall 0 1) (closure (O.R j)) ∧ EqOn r id (closure (O.R j)):=by
 classical
 set h:=bend D j with hh
 set β:=h '' Icc (-1) 1 with hβ
 have hβc:IsCompact β:=isCompact_Icc.image_of_continuousOn (bend_cont j)
 have hβR:β ⊆ closure (O.R j):=by
  rw [hβ,hh,bend_arcs]
  exact union_subset (O.arc_sub_clR j) (O.arc_sub_clR' j)
 set k:=invFunOn h (Icc (-1) 1) with hk
 have hkc:ContinuousOn k β:=continuousOn_invFunOn_compact isCompact_Icc (bend_cont j)
  (bend_inj j)
 have hkm:∀ z ∈ β,k z ∈ Icc (-1:ℝ) 1 ∧ h (k z) = z:=fun z hz => invFunOn_pos hz
 have hne:(Icc (-1:ℝ) 1).Nonempty:=nonempty_Icc.2 (by norm_num)
 obtain ⟨g,hg,hgk⟩:=ContinuousMap.exists_restrict_eq_forall_mem_of_closed
  (⟨β.domRestrict k,continuousOn_iff_continuous_domRestrict.1 hkc⟩:C(β,ℝ))
  (t:=Icc (-1:ℝ) 1) (fun z => (hkm z.1 z.2).1) hne hβc.isClosed
 set f:ℂ -> ℂ:=fun z => h (g z) with hf
 have hfc:Continuous f:=(bend_cont j).comp_continuous g.continuous hg
 have hfβ:∀ z ∈ β,f z = z:=by
  intro z hz
  have:g z = k z:=by
   have:=DFunLike.congr_fun hgk ⟨z,hz⟩
   exact this
  rw [hf]; simp only [this]; exact (hkm z hz).2
 have hfm:∀ z,f z ∈ β:=fun z => ⟨g z,hg z,rfl⟩
 set S:=closure (closedBall (0:ℂ) 1 \ closure (O.R j)) with hS
 have hSR:S ∩ closure (O.R j) ⊆ β:=by
  rintro z ⟨hzS,hzR⟩
  have notR:z ∉ O.R j:=by
   intro hz
   obtain ⟨w,hw,hw'⟩:=mem_closure_iff.1 hzS _ (O.isOpen_R j) hz
   exact hw'.2 (subset_closure hw)
  have:=hzR
  rw [Gam_cl T j] at this
  obtain ⟨τ,hτ,e⟩:=this.resolve_left notR
  rw [hβ,hh,bend_arcs]
  rcases le_or_gt τ 1 with h1 | h1
  · rw [Gam1 h1] at e
    exact Or.inl (e ▸ D.mem_arc j ⟨hτ.1,h1⟩)
  rcases lt_or_ge τ 2 with h2 | h2
  swap
  · rw [Gam3 T h2] at e
    exact Or.inr (e ▸ D.mem_arc (j+1) ⟨by linarith [hτ.2],by linarith⟩)
  exfalso
  have hu:(τ-1) * chi D j ∈ Ioo 0 (chi D j):=
   ⟨mul_pos (by linarith) (chi_pos j),mul_lt_of_lt_one_left (chi_pos j) (by linarith)⟩
  have hc:=free_cls T j hu
  have ez:exp (((ψ D j + (τ-1) * chi D j:ℝ):ℂ) * I) = z:=by
   rw [<-e,Gam2 T ⟨h1.le,h2.le⟩,exp_ang0_add]
  rw [ez] at hc
  obtain ⟨ρ,hρ,hsub⟩:=hc
  obtain ⟨w,hw,hwb,hwR⟩:=mem_closure_iff.1 hzS _ isOpen_ball (mem_ball_self hρ)
  refine hwR (closure_mono hsub (isOpen_ball.inter_closure ⟨hw,?_⟩))
  rw [closure_ball _ one_ne_zero]; exact hwb
 set r:ℂ -> ℂ:=fun z => if z ∈ closure (O.R j) then z else f z with hr
 have r1:EqOn r id (closure (O.R j)):=fun z hz => if_pos hz
 have r2:EqOn r f S:=by
  intro z hz
  by_cases h':z ∈ closure (O.R j)
  · rw [r1 h',hfβ z (hSR ⟨hz,h'⟩)]; rfl
  · exact if_neg h'
 have hcov:closedBall (0:ℂ) 1 ⊆ closure (O.R j) ∪ S:=by
  intro z hz
  by_cases h':z ∈ closure (O.R j)
  · exact Or.inl h'
  · exact Or.inr (subset_closure ⟨hz,h'⟩)
 refine ⟨r,?_,?_,r1⟩
 · exact ((continuousOn_id.congr r1).union_of_isClosed (hfc.continuousOn.congr r2)
    isClosed_closure isClosed_closure).mono hcov
 · intro z _
   by_cases h':z ∈ closure (O.R j)
   · rw [r1 h']; exact h'
   · rw [hr]; simp only [if_neg h']; exact hβR (hfm z)
lemma cl_sub_disc (j:Fin 6):closure (O.R j) ⊆ closedBall (0:ℂ) 1:=
 closure_minimal (fun _ hz => ball_subset_closedBall (O.R_sub j hz).1) isClosed_closedBall
lemma logc (T:∀ j,Tip O j) (j:Fin 6) (g:ℂ -> ℂ) (hg:ContinuousOn g (closure (O.R j)))
 (h0:∀ z ∈ closure (O.R j),g z ≠ 0) :
 ∃ l:ℂ -> ℂ,ContinuousOn l (closure (O.R j)) ∧ ∀ z ∈ closure (O.R j),exp (l z) = g z:=by
 obtain ⟨r,rc,rm,re⟩:=retract T j
 have hm:∀ z,r (clamp z) ∈ closure (O.R j):=fun z => rm (clamp_mem z)
 have hG:Continuous (fun z => g (r (clamp z))):=
  hg.comp_continuous (rc.comp_continuous clamp_cont clamp_mem) hm
 obtain ⟨l,hl,he⟩:=log_univ hG (fun z => h0 _ (hm z))
 refine ⟨l,hl.continuousOn,fun z hz => ?_⟩
 rw [he,clamp_id (mem_closedBall_zero_iff.1 (cl_sub_disc j hz)),re hz]; rfl
lemma logs (T:∀ j,Tip O j) (j:Fin 6) (g:ℂ -> ℂ) (hg:ContinuousOn g (O.R j))
 (h0:∀ z ∈ O.R j,g z ≠ 0) :
 ∃ l:ℂ -> ℂ,ContinuousOn l (O.R j) ∧ ∀ z ∈ O.R j,exp (l z) = g z:=by
 classical
 obtain ⟨r,rc,rm,re⟩:=retract T j
 have G:=P_good T j
 have one:(1:ℝ) ∈ Ioc (0:ℝ) 1:=⟨one_pos,le_rfl⟩
 have hm:∀ z,r (clamp z) ∈ closure (O.R j):=fun z => rm (clamp_mem z)
 have hP1:Continuous (fun z => P T j 1 (r (clamp z))):=by
  have h1:Continuous (fun z => ((1:ℝ),r (clamp z))):=
   continuous_const.prodMk (rc.comp_continuous clamp_cont clamp_mem)
  exact G.cont.comp_continuous h1 (fun z => ⟨Ioc_subset_Icc_self one,hm z⟩)
 have hPm:∀ z,P T j 1 (r (clamp z)) ∈ O.R j:=fun z => P_R T j one (hm z)
 obtain ⟨L,hL,he⟩:=log_univ (hg.comp_continuous hP1 hPm) (fun z => h0 _ (hPm z))
 have hmem:∀ q:unitInterval × (O.R j),P T j (1 - (q.1:ℝ)) q.2.1 ∈ O.R j:=by
  rintro ⟨s,z⟩
  have hs:=s.2
  rcases eq_or_lt_of_le hs.2 with h | h
  · change P T j (1 - (s:ℝ)) z.1 ∈ O.R j
    rw [h,sub_self,G.zero _ (subset_closure z.2)]; exact z.2
  · exact P_R T j ⟨by linarith,by linarith [hs.1]⟩ (subset_closure z.2)
 have hHc:Continuous (fun q:unitInterval × (O.R j) => P T j (1 - (q.1:ℝ)) q.2.1):=by
  have h1:Continuous (fun q:unitInterval × (O.R j) => ((1 - (q.1:ℝ)),q.2.1)):=
   (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)
  refine G.cont.comp_continuous h1 (fun q => ⟨?_,subset_closure q.2.2⟩)
  exact ⟨by linarith [q.1.2.2],by linarith [q.1.2.1]⟩
 set H:C(unitInterval × (O.R j),{z:ℂ // z ≠ 0}):=
  ⟨fun q => ⟨g (P T j (1 - (q.1:ℝ)) q.2.1),h0 _ (hmem q)⟩,
   (hg.comp_continuous hHc hmem).subtype_mk _⟩ with hH
 set f:C(O.R j,ℂ):=⟨fun z => L z.1,hL.comp continuous_subtype_val⟩ with hf
 have H0:∀ a:O.R j,H (0,a) = (⟨exp (f a),exp_ne_zero _⟩:{z:ℂ // z ≠ 0}):=by
  intro a
  refine Subtype.ext ?_
  change g (P T j (1 - ((0:unitInterval):ℝ)) a.1) = exp (L a.1)
  have ha:‖a.1‖ ≤ 1:=(mem_ball_zero_iff.1 (O.R_sub j a.2).1).le
  rw [Set.Icc.coe_zero,sub_zero,he]
  change _ = g (P T j 1 (r (clamp a.1)))
  rw [clamp_id ha,re (subset_closure a.2)]; rfl
 set F:=Complex.isCoveringMap_exp.liftHomotopy H f H0 with hF
 have hlift:=Complex.isCoveringMap_exp.liftHomotopy_lifts H f H0
 refine ⟨fun z => if hz:z ∈ O.R j then F (1,⟨z,hz⟩) else 0,?_,fun z hz => ?_⟩
 · rw [continuousOn_iff_continuous_domRestrict]
   have:(O.R j).domRestrict (fun z => if hz:z ∈ O.R j then F (1,⟨z,hz⟩) else 0)
    = fun a => F (1,a):=by
    funext a; simp [Set.domRestrict,a.2]
   rw [this]
   exact F.continuous.comp (continuous_const.prodMk continuous_id)
 · simp only [dif_pos hz]
   have:=congrArg Subtype.val (congrFun hlift (1,⟨z,hz⟩))
   change exp (F (1,⟨z,hz⟩)) = g (P T j (1 - ((1:unitInterval):ℝ)) z) at this
   rw [this,Set.Icc.coe_one,sub_self,G.zero _ (subset_closure hz)]
lemma chart_arc1 (j:Fin 6) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1):Chart (O.R j) (D.A j) t:=by
 have htW:(t:ℂ) ∈ W D j:=⟨by simpa using ht,by simpa using D.dT_pos j ht⟩
 obtain ⟨r,hr,hrW⟩:=Metric.isOpen_iff.1 (isOpen_W j) _ htW
 have hsub:ball (t:ℂ) r ⊆ thickening D.δ I01:=hrW.trans (W_sub_thick j)
 have eT:∀ w:ℂ,D.T j (w.re,w.im) = D.A j w:=fun w => by simp [Data.T,re_add_im]
 have onK:∀ w ∈ ball (t:ℂ) r,w.im = 0 -> D.A j w ∈ D.K:=by
  intro w hw h
  have:w = (w.re:ℂ):=by apply Complex.ext <;> simp [h]
  rw [this]
  exact D.arc_sub_K j (D.mem_arc j (Ioo_subset_Icc_self (hrW hw).1))
 refine ⟨r,hr,fun w hw => D.an j w (hsub hw),(D.inj j).mono hsub,?_,?_,?_⟩
 · intro w hw h
   have hW:=hrW hw
   rw [<-eT]
   exact O.U_sub_R j ⟨_,⟨hW.1,h,(le_abs_self _).trans hW.2.le⟩,rfl⟩
 · intro s hs h
   exact (O.R_sub j h).2 (onK _ hs (by simp))
 · have hn:=A_image_nhds j (hsub (mem_ball_self hr)) (ball_mem_nhds (t:ℂ) hr)
   obtain ⟨η,hη,hηs⟩:=Metric.mem_nhds_iff.1 hn
   refine ⟨η,hη,?_⟩
   rintro z ⟨hR,hb⟩
   obtain ⟨w,hw,e⟩:=hηs hb
   refine ⟨w,⟨hw,?_⟩,e⟩
   rcases lt_trichotomy w.im 0 with h | h | h
   · have hW:=hrW hw
     have hV:D.A j w ∈ V D j:=by
      rw [<-eT]; exact ⟨_,⟨hW.1,(abs_le.1 hW.2.le).1,h⟩,rfl⟩
     exact absurd (O.R_inj ⟨z,e ▸ O.V_sub_R j hV,hR⟩) (sub_one_ne j)
   · exact absurd (e ▸ onK w hw h) (O.R_sub j hR).2
   · exact h
lemma chart_arc2 (j:Fin 6) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1) :
 Chart (O.R j) (fun w => D.A (j+1) (-w)) (-t):=by
 have htW:(t:ℂ) ∈ W D (j+1):=⟨by simpa using ht,by simpa using D.dT_pos (j+1) ht⟩
 obtain ⟨r,hr,hrW⟩:=Metric.isOpen_iff.1 (isOpen_W (j+1)) _ htW
 have hsub:ball (t:ℂ) r ⊆ thickening D.δ I01:=hrW.trans (W_sub_thick (j+1))
 have eT:∀ w:ℂ,D.T (j+1) (w.re,w.im) = D.A (j+1) w:=fun w => by simp [Data.T,re_add_im]
 have onK:∀ w ∈ ball (t:ℂ) r,w.im = 0 -> D.A (j+1) w ∈ D.K:=by
  intro w hw h
  have:w = (w.re:ℂ):=by apply Complex.ext <;> simp [h]
  rw [this]
  exact D.arc_sub_K (j+1) (D.mem_arc (j+1) (Ioo_subset_Icc_self (hrW hw).1))
 have hneg:∀ w:ℂ,w ∈ ball ((-t:ℝ):ℂ) r -> -w ∈ ball (t:ℂ) r:=by
  intro w hw
  rw [mem_ball] at hw ⊢
  rwa [show (t:ℂ) = -((-t:ℝ):ℂ) by push_cast; ring,dist_neg_neg]
 refine ⟨r,hr,fun w hw => ?_,fun a ha b hb h => ?_,?_,?_,?_⟩
 · exact AnalyticAt.comp (g:=D.A (j+1)) (f:=Neg.neg) (D.an (j+1) _ (hsub (hneg w hw)))
    analyticAt_id.neg
 · exact neg_injective (D.inj (j+1) (hsub (hneg a ha)) (hsub (hneg b hb)) h)
 · intro w hw h
   have hW:=hrW (hneg w hw)
   have hV:D.A (j+1) (-w) ∈ V D (j+1):=by
    rw [<-eT]
    exact ⟨_,⟨hW.1,(abs_le.1 hW.2.le).1,by simpa using h⟩,rfl⟩
   have:=O.V_sub_R (j+1) hV
   rwa [add_sub_cancel_right] at this
 · intro s hs h
   exact (O.R_sub j h).2 (onK _ (hneg _ hs) (by simp))
 · have hn:=A_image_nhds (j+1) (hsub (mem_ball_self hr)) (ball_mem_nhds (t:ℂ) hr)
   obtain ⟨η,hη,hηs⟩:=Metric.mem_nhds_iff.1 hn
   have eB:D.A (j+1) (-((-t:ℝ):ℂ)) = D.A (j+1) (t:ℂ):=by push_cast; rw [neg_neg]
   refine ⟨η,hη,?_⟩
   rintro z ⟨hR,hb⟩
   simp only [eB] at hb
   obtain ⟨v,hv,e⟩:=hηs hb
   have hvn:-v ∈ ball ((-t:ℝ):ℂ) r:=by
    rw [mem_ball,show ((-t:ℝ):ℂ) = -(t:ℂ) by push_cast; ring,dist_neg_neg]
    exact hv
   refine ⟨-v,⟨hvn,?_⟩,by simp only [neg_neg]; exact e⟩
   change 0 < (-v).im
   rw [neg_im,neg_pos]
   rcases lt_trichotomy v.im 0 with h | h | h
   · exact h
   · exact absurd (e ▸ onK v hv h) (O.R_sub j hR).2
   · have hW:=hrW hv
     have hU:D.A (j+1) v ∈ U D (j+1):=by
      rw [<-eT]; exact ⟨_,⟨hW.1,h,(le_abs_self _).trans hW.2.le⟩,rfl⟩
     exact absurd (O.R_inj ⟨z,e ▸ O.U_sub_R (j+1) hU,hR⟩) (add_one_ne j)
lemma chart_circle (T:∀ j,Tip O j) (j:Fin 6) {u:ℝ} (hu:u ∈ Ioo 0 (chi D j)) :
 Chart (O.R j) (fun w => exp (w * I)) (ang0 D j + u):=by
 set x:=ang0 D j + u with hx
 obtain ⟨ρ,hρ,hsub⟩:=free_cls T j hu
 rw [<-exp_ang0_add,<-hx] at hsub
 have hc:ContinuousAt (fun w:ℂ => exp (w * I)) (x:ℂ):=by fun_prop
 obtain ⟨r1,hr1,h1⟩:=Metric.continuousAt_iff.1 hc ρ hρ
 set r:=min r1 1 with hr
 have hr0:0 < r:=lt_min hr1 one_pos
 have inR:∀ w ∈ ball (x:ℂ) r,0 < w.im -> exp (w * I) ∈ O.R j:=by
  intro w hw h
  refine hsub ⟨h1 (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _)),?_⟩
  rw [mem_ball_zero_iff,norm_exp]
  simpa using h
 refine ⟨r,hr0,fun w _ => ?_,fun a ha b hb h => ?_,inR,?_,?_⟩
 · exact AnalyticAt.cexp (analyticAt_id.mul analyticAt_const)
 · obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.1 h
   have e:a - b = (n:ℂ) * (2 * π):=by
    have h2:(a - b) * I = ((n:ℂ) * (2 * π)) * I:=by linear_combination hn
    exact mul_right_cancel₀ I_ne_zero h2
   have hd:‖a - b‖ < 2:=by
    rw [<-dist_eq_norm]
    have h3:=mem_ball.1 ha
    have h4:=mem_ball.1 hb
    have h5:r ≤ 1:=min_le_right _ _
    linarith [dist_triangle_right a b (x:ℂ)]
   rw [e,norm_mul] at hd
   have h2π:‖(2:ℂ) * π‖ = 2 * π:=by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]; norm_num
   rw [h2π,Complex.norm_intCast] at hd
   have hn0:n = 0:=by
    by_contra hne
    have h6:(1:ℝ) ≤ |(n:ℝ)|:=by
     exact_mod_cast Int.one_le_abs hne
    have:=mul_le_mul_of_nonneg_right h6 (by positivity:(0:ℝ) ≤ 2*π)
    linarith [Real.pi_gt_three]
   rw [hn0,Int.cast_zero,zero_mul,sub_eq_zero] at e
   exact e
 · intro s _ h
   have:=mem_ball_zero_iff.1 (O.R_sub j h).1
   rw [norm_expI] at this; exact lt_irrefl _ this
 · set q:=exp ((x:ℂ) * I) with hq
   set w:ℂ -> ℂ:=fun z => x - I * log (z * exp (-((x:ℂ) * I))) with hw
   have hq1:q * exp (-((x:ℂ) * I)) = 1:=by rw [hq,<-exp_add,add_neg_cancel,exp_zero]
   have hwq:w q = x:=by simp only [hw]; rw [hq1,log_one,mul_zero,sub_zero]
   have hwc:ContinuousAt w q:=by
    refine continuousAt_const.sub (continuousAt_const.mul ?_)
    refine ContinuousAt.clog (continuousAt_id.mul continuousAt_const) ?_
    change q * exp (-((x:ℂ) * I)) ∈ slitPlane
    rw [hq1]; exact one_mem_slitPlane
   have hev:∀ᶠ z in 𝓝 q,w z ∈ ball (x:ℂ) r ∧ z ≠ 0:=by
    refine Filter.Eventually.and (hwc.preimage_mem_nhds ?_) (eventually_ne_nhds (exp_ne_zero _))
    rw [hwq]; exact ball_mem_nhds _ hr0
   obtain ⟨η,hη,hηs⟩:=Metric.eventually_nhds_iff_ball.1 hev
   refine ⟨η,hη,?_⟩
   rintro z ⟨hR,hb⟩
   obtain ⟨hwz,hz0⟩:=hηs z hb
   have ez:exp (w z * I) = z:=by
    have h2:w z * I = (x:ℂ) * I + log (z * exp (-((x:ℂ) * I))):=by
     simp only [hw]
     linear_combination (-log (z * exp (-((x:ℂ) * I)))) * I_mul_I
    rw [h2,exp_add,exp_log (mul_ne_zero hz0 (exp_ne_zero _)),mul_left_comm,<-exp_add,
     add_neg_cancel,exp_zero,mul_one]
   refine ⟨w z,⟨hwz,?_⟩,ez⟩
   have hn:=mem_ball_zero_iff.1 (O.R_sub j hR).1
   rw [<-ez,norm_exp] at hn
   simpa using hn
lemma base_norm (j:Fin 6):‖O.base j‖ < 1:=mem_ball_zero_iff.1 (O.base_Om j).1
lemma wind (T:∀ j,Tip O j) (j:Fin 6) :
 Inc (fun τ => Gam D j τ - O.base j) 0 3 (2 * π * I):=by
 set z0:=O.base j with hz0
 have hzK:z0 ∉ D.K:=(O.base_Om j).2
 have z01:(0:ℝ) ≤ 1:=zero_le_one
 have harc:∀ i,∃ v,Inc (fun t:ℝ => D.A i t - z0) 0 1 v:=by
  intro i
  refine Inc.exists z01 ((D.contReal i).sub continuousOn_const) (fun t ht h => hzK ?_)
  rw [sub_eq_zero] at h
  exact h ▸ D.arc_sub_K i (D.mem_arc i ht)
 choose α hα using harc
 set c:ℝ -> ℂ:=fun θ => exp ((θ:ℂ) * I) - z0 with hc
 have hcc:Continuous c:=by rw [hc]; fun_prop
 have hc0:∀ θ,c θ ≠ 0:=by
  intro θ h
  rw [hc] at h
  simp only [sub_eq_zero] at h
  have:=base_norm (O:=O) j
  rw [<-hz0,<-h,norm_expI] at this; exact lt_irrefl _ this
 have hle:∀ i,ang0 D i ≤ ang0 D i + chi D i:=fun i =>
  le_add_of_nonneg_right (chi_pos i).le
 have hcirc:∀ i,∃ v,Inc c (ang0 D i) (ang0 D i + chi D i) v:=fun i =>
  Inc.exists (hle i) hcc.continuousOn (fun θ _ => hc0 θ)
 choose γ hγ using hcirc
 have loop:∀ k,Inc (fun τ => Gam D k τ - z0) 0 3 (α k + γ k + -α (k+1)):=by
  intro k
  have p1:Inc (fun τ => Gam D k τ - z0) 0 1 (α k):=
   (hα k).congr (fun t ht => by rw [Gam1 ht.2])
  have p2:Inc (fun τ => Gam D k τ - z0) 1 2 (γ k):=by
   have h:Inc c (chi D k * 1 + (ang0 D k - chi D k))
    (chi D k * 2 + (ang0 D k - chi D k)) (γ k):=by
    have e1:chi D k * 1 + (ang0 D k - chi D k) = ang0 D k:=by ring
    have e2:chi D k * 2 + (ang0 D k - chi D k) = ang0 D k + chi D k:=by ring
    rw [e1,e2]; exact hγ k
   refine (Inc.affine (chi_pos k).le h).congr (fun t ht => ?_)
   rw [Gam2 T ht,hc]
   have:chi D k * t + (ang0 D k - chi D k) = ang0 D k + (t-1) * chi D k:=by ring
   simp only [this]
  have p3:Inc (fun τ => Gam D k τ - z0) 2 3 (-α (k+1)):=by
   have h1:=(hα (k+1)).reverse z01
   have h2:Inc (fun t => D.A (k+1) ((0 + 1 - t:ℝ):ℂ) - z0)
    (1 * 2 + -2) (1 * 3 + -2) (-α (k+1)):=by
    have e1:(1:ℝ) * 2 + -2 = 0:=by norm_num
    have e2:(1:ℝ) * 3 + -2 = 1:=by norm_num
    rw [e1,e2]; exact h1
   refine (Inc.affine z01 h2).congr (fun t ht => ?_)
   rw [Gam3 T ht.1]
   have:(0:ℝ) + 1 - (1 * t + -2) = 3 - t:=by ring
   simp only [this]
  exact Inc.trans (by norm_num) (by norm_num) (Inc.trans z01 (by norm_num) p1 p2) p3
 have other:∀ k,k ≠ j -> α k + γ k + -α (k+1) = 0:=by
  intro k hk
  have hz:z0 ∉ closure (O.R k):=by
   intro h
   obtain ⟨w,hw,hwk⟩:=mem_closure_iff.1 h _ (O.isOpen_R j) (O.base_R j)
   exact hk (O.R_inj ⟨w,hw,hwk⟩).symm
  obtain ⟨l,hl,he⟩:=logc T k (fun z => z - z0) (continuousOn_id.sub continuousOn_const)
   (fun z hzc h => hz (by rwa [sub_eq_zero.1 h] at hzc))
  have hm:MapsTo (Gam D k) (Icc 0 3) (closure (O.R k)):=by
   intro τ hτ
   rw [Gam_cl T k]; exact Or.inr ⟨τ,hτ,rfl⟩
  have h1:Inc (fun τ => Gam D k τ - z0) 0 3 (l (Gam D k 3) - l (Gam D k 0)):=
   (Inc.of_exp (hl.comp (Gam_cont T k) hm)).congr (fun t ht => he _ (hm ht))
  rw [<-Gam_loop T k,sub_self] at h1
  exact Inc.unique (by norm_num) (loop k) h1
 have s1:Inc c (ang0 D 0) (ang0 D 0 + 2*π) (γ 0 + γ 1 + γ 2 + γ 3 + γ 4 + γ 5):=by
  have st:∀ i:Fin 6,i ≠ 5 -> ang0 D i + chi D i = ang0 D (i+1):=fun i h =>
   (ang0_step T h).symm
  have h0:=hγ 0
  have h1:=hγ 1
  have h2:=hγ 2
  have h3:=hγ 3
  have h4:=hγ 4
  have h5:=hγ 5
  have l1:=hle 1
  have l2:=hle 2
  have l3:=hle 3
  have l4:=hle 4
  have l5:=hle 5
  have l0:=hle 0
  have e0:ang0 D 0 + chi D 0 = ang0 D 1:=st 0 (by decide)
  have e1:ang0 D 1 + chi D 1 = ang0 D 2:=st 1 (by decide)
  have e2:ang0 D 2 + chi D 2 = ang0 D 3:=st 2 (by decide)
  have e3:ang0 D 3 + chi D 3 = ang0 D 4:=st 3 (by decide)
  have e4:ang0 D 4 + chi D 4 = ang0 D 5:=st 4 (by decide)
  rw [e0] at h0 l0; rw [e1] at h1 l1; rw [e2] at h2 l2; rw [e3] at h3 l3; rw [e4] at h4 l4
  rw [ang0_last T] at h5 l5
  have t1:=Inc.trans l0 l1 h0 h1
  have t2:=Inc.trans (l0.trans l1) l2 t1 h2
  have t3:=Inc.trans ((l0.trans l1).trans l2) l3 t2 h3
  have t4:=Inc.trans (((l0.trans l1).trans l2).trans l3) l4 t3 h4
  exact Inc.trans ((((l0.trans l1).trans l2).trans l3).trans l4) l5 t4 h5
 have s2:γ 0 + γ 1 + γ 2 + γ 3 + γ 4 + γ 5 = 2 * π * I:=by
  have h1:Inc c (2*π * 0 + ang0 D 0) (2*π * 1 + ang0 D 0)
   (γ 0 + γ 1 + γ 2 + γ 3 + γ 4 + γ 5):=by
   have e1:2*π * 0 + ang0 D 0 = ang0 D 0:=by ring
   have e2:2*π * 1 + ang0 D 0 = ang0 D 0 + 2*π:=by ring
   rw [e1,e2]; exact s1
  have h2:=Inc.affine (by positivity:(0:ℝ) ≤ 2*π) h1
  have h3:=(inc_circle (c:=z0) (x:=1) (m:=ang0 D 0) one_pos).1 (base_norm j)
  refine Inc.unique z01 (h2.congr (fun t _ => ?_)) h3
  rw [hc]
  simp only [ofReal_one,one_mul]
  rw [add_comm (2*π*t)]
 have total:∑ k,(α k + γ k + -α (k+1)) = 2 * π * I:=by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  have:∑ k,α (k+1) = ∑ k,α k:=Equiv.sum_comp (Equiv.addRight 1) α
  rw [this,<-s2,Fin.sum_univ_six γ]; ring
 rw [Finset.sum_eq_single j (fun k _ hk => other k hk)
  (fun h => absurd (Finset.mem_univ j) h)] at total
 rw [<-total]; exact loop j
noncomputable def region (T:∀ j,Tip O j) (j:Fin 6):Region where
 R:=O.R j
 opn:=O.isOpen_R j
 conn:=O.conn_R j
 sub z hz:=(O.R_sub j hz).1
 z0:=O.base j
 hz0:=O.base_R j
 Γ:=Gam D j
 cont:=Gam_cont T j
 loop:=Gam_loop T j
 cl:=Gam_cl T j
 notin _ hτ:=Gam_notin T j hτ
 inj:=Gam_inj T j
 logc:=logc T j
 logs:=logs T j
 corner k hk:=by
  have c0:Gam D j 0 = 0:=by rw [Gam1 zero_le_one,ofReal_zero,D.zero]
  have c1:Gam D j 1 = p D j:=by rw [Gam1 le_rfl,ofReal_one]; rfl
  have c2:Gam D j 2 = p D (j+1):=by
   rw [Gam3 T le_rfl]; norm_num [p]
  rcases hk with rfl | rfl | rfl
  · exact ⟨O.corner j,c0.symm,O.wedge_eq j⟩
  · exact ⟨cP T j,c1.symm,R_tipP T j⟩
  · exact ⟨cM T (j+1),c2.symm,R_tipM' T j⟩
 chart τ hτ:=by
  rcases hτ with (h | h) | h
  · refine ⟨D.A j,τ,1,chart_arc1 j h,one_pos,?_⟩
    filter_upwards [Iio_mem_nhds h.2] with s hs
    rw [one_mul,add_sub_cancel,Gam1 (le_of_lt hs)]
  · have hu:(τ-1) * chi D j ∈ Ioo 0 (chi D j):=
     ⟨mul_pos (by linarith [h.1]) (chi_pos j),
      mul_lt_of_lt_one_left (chi_pos j) (by linarith [h.2])⟩
    refine ⟨fun w => exp (w * I),ang0 D j + (τ-1) * chi D j,1 / chi D j,
     chart_circle T j hu,one_div_pos.2 (chi_pos j),?_⟩
    set x:=ang0 D j + (τ-1) * chi D j with hx
    have hc:Continuous (fun s => τ + 1 / chi D j * (s - x)):=by fun_prop
    have hev:∀ᶠ s in 𝓝 x,τ + 1 / chi D j * (s - x) ∈ Ioo (1:ℝ) 2:=by
     refine hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
     rw [sub_self,mul_zero,add_zero]; exact h
    filter_upwards [hev] with s hs
    rw [Gam2 T (Ioo_subset_Icc_self hs)]
    congr 3
    rw [hx]; field_simp [(chi_pos (D:=D) j).ne']; ring
  · have ht:3 - τ ∈ Ioo (0:ℝ) 1:=⟨by linarith [h.2],by linarith [h.1]⟩
    refine ⟨fun w => D.A (j+1) (-w),-(3 - τ),1,chart_arc2 j ht,one_pos,?_⟩
    have hc:Continuous (fun s => τ + 1 * (s - -(3 - τ))):=by fun_prop
    have hev:∀ᶠ s in 𝓝 (-(3 - τ)),2 < τ + 1 * (s - -(3 - τ)):=by
     refine hc.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds ?_)
     rw [sub_self,mul_zero,add_zero]; exact h.1
    filter_upwards [hev] with s hs
    rw [Gam3 T hs.le]
    congr 1
    push_cast; ring
 wind:=wind T j
end Origin
end PZ
namespace PZ
open Set Metric Filter Complex Function
open scoped Topology Real ComplexConjugate
lemma diff_of_exp {U:Set ℂ} (hU:IsOpen U) {l h:ℂ -> ℂ} (hl:ContinuousOn l U)
 (hh:DifferentiableOn ℂ h U) (he:∀ z ∈ U,exp (l z) = h z):DifferentiableOn ℂ l U:=by
 intro z1 hz1
 refine DifferentiableAt.differentiableWithinAt ?_
 have hn:=hU.mem_nhds hz1
 have h0:h z1 ≠ 0:=by rw [<-he z1 hz1]; exact exp_ne_zero _
 have hlc:=hl.continuousAt hn
 have e:l =ᶠ[𝓝 z1] fun z => log (h z / h z1) + l z1:=by
  have h1:∀ᶠ z in 𝓝 z1,(l z - l z1).im ∈ Ioo (-π) π:=by
   have hc:ContinuousAt (fun z => (l z - l z1).im) z1:=
    continuous_im.continuousAt.comp (hlc.sub continuousAt_const)
   refine hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
   simp [Real.pi_pos]
  filter_upwards [h1,hn] with z hz hzU
  rw [<-he z hzU,<-he z1 hz1,<-exp_sub,log_exp hz.1 hz.2.le]; ring
 have hd:DifferentiableAt ℂ (fun z => log (h z / h z1) + l z1) z1:=by
  refine DifferentiableAt.add_const (l z1) (DifferentiableAt.clog
   ((hh.differentiableAt hn).div_const _) ?_)
  rw [div_self h0]; exact one_mem_slitPlane
 exact hd.congr_of_eventuallyEq e
lemma lip_bounded {U:Set ℂ} {f:ℂ -> ℂ} (hU:IsOpen U) (hf:DifferentiableOn ℂ f U)
 (hb:∀ z ∈ U,‖f z‖ ≤ 1) {x:ℂ} {r:ℝ} (hr:0 < r) (hs:closedBall x (2*r) ⊆ U) :
 ∀ a ∈ ball x r,∀ b ∈ ball x r,‖f a - f b‖ ≤ 1/r * ‖a - b‖:=by
 have sub:∀ w ∈ ball x r,closedBall w r ⊆ U:=by
  intro w hw z hz
  refine hs (mem_closedBall.2 ?_)
  linarith [dist_triangle z w x,mem_closedBall.1 hz,mem_ball.1 hw]
 have hd:∀ w ∈ ball x r,‖deriv f w‖ ≤ 1/r:=by
  intro w hw
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hr
   ((hf.mono (sub w hw)).diffContOnCl_ball subset_rfl) (fun z hz => ?_)
  exact hb z (sub w hw (sphere_subset_closedBall hz))
 intro a ha b hb'
 exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
  (fun w hw => hf.differentiableAt (hU.mem_nhds (sub w hw (mem_closedBall_self hr.le))))
  hd hb' ha
lemma exists_disc {U:Set ℂ} (hU:IsOpen U) {x:ℂ} (hx:x ∈ U) :
 ∃ r > 0,closedBall x (2*r) ⊆ U:=by
 obtain ⟨ε,hε,h⟩:=Metric.isOpen_iff.1 hU x hx
 exact ⟨ε/3,by positivity,(closedBall_subset_ball (by linarith)).trans h⟩
lemma montel {U:Set ℂ} (hU:IsOpen U) (f:ℕ -> ℂ -> ℂ) (hf:∀ n,DifferentiableOn ℂ (f n) U)
 (hb:∀ n,∀ z ∈ U,‖f n z‖ ≤ 1):∃ (g:ℂ -> ℂ) (φ:ℕ -> ℕ),StrictMono φ ∧
  TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U:=by
 obtain ⟨S,hSc,hSd⟩:=TopologicalSpace.exists_countable_dense U
 have:Countable S:=hSc.to_subtype
 set v:ℕ -> (S -> closedBall (0:ℂ) 1):=fun n d =>
  ⟨f n (d.1.1),mem_closedBall_zero_iff.2 (hb n _ d.1.2)⟩ with hv
 have:CompactSpace (closedBall (0:ℂ) 1):=
  isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
 obtain ⟨a,-,φ,hφ,ha⟩:=isCompact_univ.tendsto_subseq (x:=v) (fun n => mem_univ _)
 have hconv:∀ d:S,Tendsto (fun n => f (φ n) d.1.1) atTop (𝓝 (a d).1):=fun d =>
  (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 ha d)
 have dense:∀ z ∈ U,∀ δ > 0,∃ d:S,dist z d.1.1 < δ:=by
  intro z hz δ hδ
  obtain ⟨d,hd,hdist⟩:=Metric.dense_iff.1 hSd ⟨z,hz⟩ δ hδ |>.imp
   (fun d h => (⟨h.2,h.1⟩:d ∈ S ∧ d ∈ ball (⟨z,hz⟩:U) δ))
  refine ⟨⟨d,hd⟩,?_⟩
  rw [dist_comm]; exact hdist
 have key:∀ x ∈ U,∀ r > 0,closedBall x (2*r) ⊆ U →
  ∀ ε > 0,∃ N,∀ m ≥ N,∀ n ≥ N,∀ z ∈ ball x (r/2),‖f (φ m) z - f (φ n) z‖ < ε:=by
  intro x hx r hr hs ε hε
  set δ:=min (r/4) (r * ε / 8) with hδ
  have hδ0:0 < δ:=lt_min (by positivity) (by positivity)
  have hcpt:IsCompact (closedBall x (r/2)):=isCompact_closedBall _ _
  obtain ⟨t,ht,htfin,hcov⟩:=finite_cover_balls_of_compact hcpt (half_pos hδ0)
  have htU:∀ y ∈ t,y ∈ U:=fun y hy =>
   hs (closedBall_subset_closedBall (by linarith) (ht hy))
  have:∀ y ∈ t,∃ d:S,dist y d.1.1 < δ/2:=fun y hy => dense y (htU y hy) _ (half_pos hδ0)
  obtain ⟨d0,-⟩:=dense x hx 1 one_pos
  have:Nonempty S:=⟨d0⟩
  choose! d hd using ‹∀ y ∈ t,∃ d:S,dist y d.1.1 < δ/2›
  have hN:∀ᶠ N in atTop,∀ y ∈ t,∀ m ≥ N,∀ n ≥ N,
   ‖f (φ m) (d y).1.1 - f (φ n) (d y).1.1‖ < ε/4:=by
   refine (htfin.eventually_all).2 (fun y _ => ?_)
   have hc:=(hconv (d y)).cauchySeq
   obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.1 hc (ε/4) (by positivity)
   filter_upwards [eventually_ge_atTop N] with M hM m hm n hn
   rw [<-dist_eq_norm]; exact hN m (le_trans hM hm) n (le_trans hM hn)
  obtain ⟨N,hN⟩:=hN.exists
  refine ⟨N,fun m hm n hn z hz => ?_⟩
  obtain ⟨y,hy,hzy⟩:=mem_iUnion₂.1 (hcov (ball_subset_closedBall hz))
  have hzd:dist z (d y).1.1 < δ:=by
   linarith [dist_triangle z y (d y).1.1,mem_ball.1 hzy,hd y hy]
  have hz':z ∈ ball x r:=ball_subset_ball (by linarith) hz
  have hd':(d y).1.1 ∈ ball x r:=by
   rw [mem_ball]
   have h1:=mem_ball.1 hz
   have h2:δ ≤ r/4:=min_le_left _ _
   linarith [dist_triangle (d y).1.1 z x,dist_comm z (d y).1.1]
  have L:∀ k,‖f k z - f k (d y).1.1‖ ≤ ε/8:=by
   intro k
   refine le_trans (lip_bounded hU (hf k) (hb k) hr hs z hz' _ hd') ?_
   have h1:‖z - (d y).1.1‖ ≤ r * ε / 8:=by
    rw [<-dist_eq_norm]; exact le_trans hzd.le (min_le_right _ _)
   calc 1/r * ‖z - (d y).1.1‖ ≤ 1/r * (r * ε / 8):=
    mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε/8:=by field_simp
  have e:f (φ m) z - f (φ n) z = (f (φ m) z - f (φ m) (d y).1.1)
   + (f (φ m) (d y).1.1 - f (φ n) (d y).1.1) - (f (φ n) z - f (φ n) (d y).1.1):=by ring
  rw [e]
  have h1:=hN y hy m hm n hn
  have h2:=L (φ m)
  have h3:=L (φ n)
  have h4:=norm_sub_le ((f (φ m) z - f (φ m) (d y).1.1)
   + (f (φ m) (d y).1.1 - f (φ n) (d y).1.1)) (f (φ n) z - f (φ n) (d y).1.1)
  have h5:=norm_add_le (f (φ m) z - f (φ m) (d y).1.1)
   (f (φ m) (d y).1.1 - f (φ n) (d y).1.1)
  linarith
 have lim:∀ z ∈ U,∃ w,Tendsto (fun n => f (φ n) z) atTop (𝓝 w):=by
  intro z hz
  obtain ⟨r,hr,hs⟩:=exists_disc hU hz
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 (fun ε hε => ?_))
  obtain ⟨N,hN⟩:=key z hz r hr hs ε hε
  exact ⟨N,fun m hm n hn => by
   rw [dist_eq_norm]; exact hN m hm n hn z (mem_ball_self (half_pos hr))⟩
 choose! g hg using lim
 refine ⟨g,φ,hφ,tendstoLocallyUniformlyOn_of_forall_exists_nhds (fun x hx => ?_)⟩
 obtain ⟨r,hr,hs⟩:=exists_disc hU hx
 refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),?_⟩
 rw [Metric.tendstoUniformlyOn_iff]
 intro ε hε
 obtain ⟨N,hN⟩:=key x hx r hr hs (ε/2) (half_pos hε)
 filter_upwards [eventually_ge_atTop N] with n hn z hz
 have hzU:z ∈ U:=hs (mem_closedBall.2 (by linarith [mem_ball.1 hz]))
 have:‖g z - f (φ n) z‖ ≤ ε/2:=by
  refine le_of_tendsto (((hg z hzU).sub_const (f (φ n) z)).norm) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN m hm n hn z hz).le
 rw [dist_eq_norm]; linarith
noncomputable def mob (w z:ℂ):ℂ:=(z - w) / (1 - conj w * z)
lemma mob_den {w z:ℂ} (hw:‖w‖ < 1) (hz:‖z‖ < 1):1 - conj w * z ≠ 0:=by
 intro h
 have:‖conj w * z‖ = 1:=by rw [<-sub_eq_zero.1 h,norm_one]
 rw [norm_mul,RCLike.norm_conj] at this
 have:=mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg w) hw hz.le
 linarith
lemma mob_mem {w z:ℂ} (hw:‖w‖ < 1) (hz:‖z‖ < 1):‖mob w z‖ < 1:=by
 have h1:=norm_pos_iff.2 (mob_den hw hz)
 rw [mob,norm_div,div_lt_one h1,<-sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
  Complex.sq_norm,Complex.sq_norm]
 have e:normSq (1 - conj w * z) - normSq (z - w) = (1 - normSq w) * (1 - normSq z):=by
  simp only [normSq_apply,sub_re,sub_im,one_re,one_im,mul_re,mul_im,conj_re,conj_im]
  ring
 have a:normSq w < 1:=by
  rw [normSq_eq_norm_sq]; exact (sq_lt_one_iff₀ (norm_nonneg _)).2 hw
 have b:normSq z < 1:=by
  rw [normSq_eq_norm_sq]; exact (sq_lt_one_iff₀ (norm_nonneg _)).2 hz
 have:=mul_pos (sub_pos.2 a) (sub_pos.2 b)
 linarith
lemma mob_inj {w a b:ℂ} (hw:‖w‖ < 1) (ha:‖a‖ < 1) (hb:‖b‖ < 1)
 (h:mob w a = mob w b):a = b:=by
 unfold mob at h
 rw [div_eq_div_iff (mob_den hw ha) (mob_den hw hb)] at h
 have h1:(a - b) * (1 - conj w * w) = 0:=by linear_combination h
 rcases mul_eq_zero.1 h1 with h2 | h2
 · exact sub_eq_zero.1 h2
 · exact absurd h2 (mob_den hw hw)
lemma mob_deriv {w z:ℂ} (hw:‖w‖ < 1) (hz:‖z‖ < 1) :
 HasDerivAt (mob w) ((1 - conj w * w) / (1 - conj w * z)^2) z:=by
 have h:=((hasDerivAt_id z).sub_const w).div
  (((hasDerivAt_id z).const_mul (conj w)).const_sub 1) (mob_den hw hz)
 refine h.congr_deriv ?_
 simp only [id_eq]; ring
structure Fam (G:Region) (f:ℂ -> ℂ):Prop where
 d:DifferentiableOn ℂ f G.R
 inj:InjOn f G.R
 maps:∀ z ∈ G.R,‖f z‖ < 1
 zero:f G.z0 = 0
lemma fam_start (G:Region):Fam G (fun z => (z - G.z0)/2) where
 d:=(differentiableOn_id.sub_const _).div_const _
 inj a _ b _ h:=by
  have:a - G.z0 = b - G.z0:=by linear_combination 2 * h
  exact sub_left_injective this
 maps z hz:=by
  have h1:=mem_ball_zero_iff.1 (G.sub hz)
  have h2:=mem_ball_zero_iff.1 (G.sub G.hz0)
  have h3:=norm_sub_le z G.z0
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith
 zero:=by simp
theorem riemann (G:Region):∃ f:ℂ -> ℂ,Fam G f ∧ f '' G.R = ball 0 1 ∧
 deriv f G.z0 ≠ 0:=by
 set z0:=G.z0 with hz0
 have hz0R:z0 ∈ G.R:=G.hz0
 set V:Set ℝ:={v | ∃ f,Fam G f ∧ v = ‖deriv f z0‖} with hV
 have hVne:V.Nonempty:=⟨_,_,fam_start G,rfl⟩
 have hn0:=G.opn.mem_nhds hz0R
 have hVb:BddAbove V:=by
  obtain ⟨r,hr,hs⟩:=exists_disc G.opn hz0R
  refine ⟨1/r,?_⟩
  rintro v ⟨f,hf,rfl⟩
  have hs':closedBall z0 r ⊆ G.R:=(closedBall_subset_closedBall (by linarith)).trans hs
  exact norm_deriv_le_of_forall_mem_sphere_norm_le hr
   ((hf.d.mono hs').diffContOnCl_ball subset_rfl)
   (fun z hz => (hf.maps z (hs' (sphere_subset_closedBall hz))).le)
 set M:=sSup V with hM
 have hMpos:0 < M:=by
  have h1:‖deriv (fun z => (z - z0)/2) z0‖ ≤ M:=
   le_csSup hVb ⟨_,fam_start G,rfl⟩
  have h2:deriv (fun z => (z - z0)/2) z0 = 1/2:=
   (((hasDerivAt_id z0).sub_const z0).div_const 2).deriv
  rw [h2] at h1
  exact lt_of_lt_of_le (by norm_num) h1
 obtain ⟨u,-,hu,huV⟩:=exists_seq_tendsto_sSup hVne hVb
 choose f hf hfu using huV
 obtain ⟨g,φ,hφ,hg⟩:=montel G.opn f (fun n => (hf n).d) (fun n z hz => ((hf n).maps z hz).le)
 have hgd:DifferentiableOn ℂ g G.R:=
  hg.differentiableOn (Eventually.of_forall fun n => (hf _).d) G.opn
 have hpt:∀ z ∈ G.R,Tendsto (fun n => f (φ n) z) atTop (𝓝 (g z)):=fun z hz =>
  hg.tendsto_at hz
 have hg':‖deriv g z0‖ = M:=by
  have h1:=(hg.deriv (Eventually.of_forall fun n => (hf _).d) G.opn).tendsto_at hz0R
  refine tendsto_nhds_unique h1.norm ?_
  have:(fun n => ‖(deriv ∘ fun n => f (φ n)) n z0‖) = u ∘ φ:=by
   funext n; exact (hfu (φ n)).symm
  rw [this]; exact hu.comp hφ.tendsto_atTop
 have hg0:g z0 = 0:=by
  refine tendsto_nhds_unique (hpt z0 hz0R) ?_
  have:(fun n => f (φ n) z0) = fun _ => 0:=by funext n; exact (hf _).zero
  rw [this]; exact tendsto_const_nhds
 have hga:AnalyticOnNhd ℂ g G.R:=hgd.analyticOnNhd G.opn
 have nc:∀ x ∈ G.R,∀ c:ℂ,¬ (∀ᶠ z in 𝓝 x,g z = c):=by
  intro x hx c h
  have h1:EqOn g (fun _ => c) G.R:=
   hga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const G.conn hx h
  have h2:deriv g z0 = 0:=by
   have h3:g =ᶠ[𝓝 z0] fun _ => c:=eventually_of_mem hn0 h1
   rw [h3.deriv_eq,deriv_const]
  rw [h2,norm_zero] at hg'
  exact hMpos.ne hg'
 have hg1:∀ z ∈ G.R,‖g z‖ ≤ 1:=fun z hz =>
  le_of_tendsto (hpt z hz).norm (Eventually.of_forall fun n => ((hf _).maps z hz).le)
 have hgmaps:∀ z ∈ G.R,‖g z‖ < 1:=by
  intro x hx
  refine lt_of_le_of_ne (hg1 x hx) (fun h => ?_)
  rcases (hga x hx).eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · exact nc x hx _ h1
  have h2:g '' G.R ∈ 𝓝 (g x):=h1 (image_mem_map (G.opn.mem_nhds hx))
  have h3:closedBall (0:ℂ) 1 ∈ 𝓝 (g x):=by
   refine mem_of_superset h2 ?_
   rintro w ⟨z,hz,rfl⟩
   exact mem_closedBall_zero_iff.2 (hg1 z hz)
  have h4:=mem_interior_iff_mem_nhds.2 h3
  rw [interior_closedBall _ one_ne_zero,mem_ball_zero_iff,h] at h4
  exact lt_irrefl _ h4
 have hginj:InjOn g G.R:=by
  intro a ha b hb hab
  by_contra hne
  set h:ℂ -> ℂ:=fun z => g z - g a with hh
  have hha:AnalyticAt ℂ h b:=(hga b hb).sub analyticAt_const
  have hev:∀ᶠ z in 𝓝[≠] b,h z ≠ 0:=by
   rcases hha.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
   · exact absurd (h1.mono fun z hz => sub_eq_zero.1 hz) (nc b hb (g a))
   · exact h1
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε,hε,hεs⟩:=Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨r,hr,hs⟩:=exists_disc G.opn hb
  set ρ:=min r (min (ε/2) (dist a b / 2)) with hρ
  have hρ0:0 < ρ:=lt_min hr (lt_min (half_pos hε) (half_pos (dist_pos.2 hne)))
  have hρr:ρ ≤ r:=min_le_left _ _
  have hρε:ρ < ε:=lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
   (half_lt_self hε)
  have hρa:ρ < dist a b:=lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
   (half_lt_self (dist_pos.2 hne))
  have hsR:closedBall b ρ ⊆ G.R:=(closedBall_subset_closedBall (by linarith)).trans hs
  have haout:a ∉ closedBall b ρ:=fun h => by
   rw [mem_closedBall] at h; linarith
  have hsph:∀ z ∈ sphere b ρ,h z ≠ 0:=by
   intro z hz
   rw [mem_sphere] at hz
   refine hεs z (mem_ball.2 (by linarith)) (fun e => ?_)
   rw [mem_singleton_iff] at e
   rw [e,dist_self] at hz; linarith
  have hhc:ContinuousOn h (sphere b ρ):=
   (hgd.continuousOn.mono (sphere_subset_closedBall.trans hsR)).sub continuousOn_const
  obtain ⟨x0,hx0,hmin⟩:=(isCompact_sphere b ρ).exists_isMinOn
   (NormedSpace.sphere_nonempty.2 hρ0.le) hhc.norm
  set m:=‖h x0‖ with hm
  have hm0:0 < m:=norm_pos_iff.2 (hsph x0 hx0)
  have hunif:TendstoUniformlyOn (fun n => f (φ n)) g atTop (sphere b ρ):=
   (tendstoLocallyUniformlyOn_iff_forall_isCompact G.opn).1 hg _
    (sphere_subset_closedBall.trans hsR) (isCompact_sphere _ _)
  have h1:∀ᶠ n in atTop,m/2 ≤ ‖f (φ n) b - f (φ n) a‖:=by
   have e1:=Metric.tendstoUniformlyOn_iff.1 hunif (m/4) (by positivity)
   have e2:=Metric.tendsto_nhds.1 (hpt a ha) (m/4) (by positivity)
   filter_upwards [e1,e2] with n hn hna
   set H:ℂ -> ℂ:=fun z => (f (φ n) z - f (φ n) a)⁻¹ with hH
   have hne0:∀ z ∈ closedBall b ρ,f (φ n) z - f (φ n) a ≠ 0:=by
    intro z hz h0
    rw [sub_eq_zero] at h0
    exact haout ((hf _).inj (hsR hz) ha h0 ▸ hz)
   have hHd:DiffContOnCl ℂ H (ball b ρ):=by
    refine DifferentiableOn.diffContOnCl_ball (U:=closedBall b ρ) ?_ subset_rfl
    exact (((hf _).d.mono hsR).sub_const _).inv hne0
   have hbound:∀ z ∈ frontier (ball b ρ),‖H z‖ ≤ (m/2)⁻¹:=by
    intro z hz
    rw [frontier_ball _ hρ0.ne'] at hz
    rw [hH,norm_inv]
    refine inv_anti₀ (half_pos hm0) ?_
    have h3:m ≤ ‖g z - g a‖:=hmin hz
    have h4:=hn z hz
    rw [dist_eq_norm] at h4 hna
    have e:g z - g a = (g z - f (φ n) z) + (f (φ n) z - f (φ n) a)
     + (f (φ n) a - g a):=by ring
    rw [e] at h3
    have h5:=norm_add_le ((g z - f (φ n) z) + (f (φ n) z - f (φ n) a)) (f (φ n) a - g a)
    have h6:=norm_add_le (g z - f (φ n) z) (f (φ n) z - f (φ n) a)
    linarith
   have h7:=Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hHd hbound
    (subset_closure (mem_ball_self hρ0))
   rw [hH,norm_inv] at h7
   exact (inv_le_inv₀ (norm_pos_iff.2 (hne0 b (mem_closedBall_self hρ0.le)))
    (half_pos hm0)).1 h7
  have h2:Tendsto (fun n => ‖f (φ n) b - f (φ n) a‖) atTop (𝓝 0):=by
   have:=((hpt b hb).sub (hpt a ha)).norm
   rwa [<-hab,sub_self,norm_zero] at this
  have:=ge_of_tendsto h2 h1
  linarith
 have hfam:Fam G g:=⟨hgd,hginj,hgmaps,hg0⟩
 refine ⟨g,hfam,subset_antisymm ?_ ?_,fun h => by
  change deriv g z0 = 0 at h
  rw [h,norm_zero] at hg'; exact hMpos.ne hg'⟩
 · rintro w ⟨z,hz,rfl⟩
   exact mem_ball_zero_iff.2 (hgmaps z hz)
 intro w hw
 rw [mem_ball_zero_iff] at hw
 by_contra hmiss
 have hw0:w ≠ 0:=fun e => hmiss ⟨z0,hz0R,by rw [hg0,e]⟩
 set q:ℂ -> ℂ:=fun z => mob w (g z) with hq
 have hqd:DifferentiableOn ℂ q G.R:=fun z hz =>
  (mob_deriv hw (hgmaps z hz)).differentiableAt.comp_differentiableWithinAt z (hgd z hz)
 have hq0:∀ z ∈ G.R,q z ≠ 0:=by
  intro z hz h
  rw [hq] at h
  simp only [mob,div_eq_zero_iff,sub_eq_zero] at h
  rcases h with h | h
  · exact hmiss ⟨z,hz,h⟩
  · exact mob_den hw (hgmaps z hz) (sub_eq_zero.2 h)
 obtain ⟨l,hl,he⟩:=G.logs q hqd.continuousOn hq0
 have hld:=diff_of_exp G.opn hl hqd he
 set s:ℂ -> ℂ:=fun z => exp (l z / 2) with hs
 have hsq:∀ z ∈ G.R,s z ^ 2 = q z:=by
  intro z hz
  rw [hs,<-he z hz,sq,<-exp_add,add_halves]
 have hsd:DifferentiableOn ℂ s G.R:=(hld.div_const 2).cexp
 have hs1:∀ z ∈ G.R,‖s z‖ < 1:=by
  intro z hz
  refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
  rw [<-norm_pow,hsq z hz]; exact mob_mem hw (hgmaps z hz)
 have hsinj:InjOn s G.R:=by
  intro a ha b hb h
  refine hginj ha hb (mob_inj hw (hgmaps a ha) (hgmaps b hb) ?_)
  change q a = q b
  rw [<-hsq a ha,<-hsq b hb,h]
 set β:=s z0 with hβ
 have hβ1:‖β‖ < 1:=hs1 z0 hz0R
 have hβ2:‖β‖^2 = ‖w‖:=by
  rw [<-norm_pow,hβ,hsq z0 hz0R,hq]
  simp only [hg0,mob]
  simp
 have hβ0:β ≠ 0:=by rw [hβ]; exact exp_ne_zero _
 set F:ℂ -> ℂ:=fun z => mob β (s z) with hF
 have hFfam:Fam G F:=by
  refine ⟨fun z hz => (mob_deriv hβ1 (hs1 z hz)).differentiableAt.comp_differentiableWithinAt z
   (hsd z hz),fun a ha b hb h => hsinj ha hb (mob_inj hβ1 (hs1 a ha) (hs1 b hb) h),
   fun z hz => mob_mem hβ1 (hs1 z hz),?_⟩
  change mob β β = 0
  rw [mob,sub_self,zero_div]
 have hle:‖deriv F z0‖ ≤ M:=le_csSup hVb ⟨F,hFfam,rfl⟩
 have dg:HasDerivAt g (deriv g z0) z0:=(hgd.differentiableAt hn0).hasDerivAt
 have ds:HasDerivAt s (deriv s z0) z0:=(hsd.differentiableAt hn0).hasDerivAt
 have dq:HasDerivAt q ((1 - conj w * w) * deriv g z0) z0:=by
  have h:=(mob_deriv hw (hgmaps z0 hz0R)).comp z0 dg
  rw [hg0,mul_zero,sub_zero,one_pow,div_one] at h
  exact h
 have dsq:2 * β * deriv s z0 = (1 - conj w * w) * deriv g z0:=by
  have h1:HasDerivAt (fun z => s z * s z) (2 * β * deriv s z0) z0:=
   (ds.mul ds).congr_deriv (by rw [hβ]; ring)
  have h2:(fun z => s z * s z) =ᶠ[𝓝 z0] q:=
   eventually_of_mem hn0 (fun z hz => by rw [<-hsq z hz,sq])
  exact (h1.congr_of_eventuallyEq h2.symm).unique dq
 have dF:HasDerivAt F ((1 - conj β * β) / (1 - conj β * β)^2 * deriv s z0) z0:=by
  have h:HasDerivAt (mob β) ((1 - conj β * β) / (1 - conj β * β)^2) (s z0):=
   mob_deriv hβ1 hβ1
  exact h.comp z0 ds
 have hb2:(0:ℝ) < 1 - ‖β‖^2:=by
  have:=(sq_lt_one_iff₀ (norm_nonneg β)).2 hβ1
  linarith
 have cn:∀ c:ℂ,‖c‖ < 1 -> ‖1 - conj c * c‖ = 1 - ‖c‖^2:=by
  intro c hc
  have e:1 - conj c * c = ((1 - ‖c‖^2:ℝ):ℂ):=by
   rw [conj_mul']; push_cast; ring
  have:(0:ℝ) ≤ 1 - ‖c‖^2:=by
   have:=(sq_lt_one_iff₀ (norm_nonneg c)).2 hc
   linarith
  rw [e,norm_real,Real.norm_eq_abs,abs_of_nonneg this]
 have nF:‖deriv F z0‖ = ‖deriv s z0‖ / (1 - ‖β‖^2):=by
  rw [dF.deriv,norm_mul,norm_div,norm_pow,cn β hβ1]
  field_simp
 have ns:2 * ‖β‖ * ‖deriv s z0‖ = (1 - ‖w‖^2) * M:=by
  have:=congrArg norm dsq
  rwa [norm_mul,norm_mul,norm_mul,cn w hw,hg',show ‖(2:ℂ)‖ = 2 by norm_num] at this
 have hbn:0 < ‖β‖:=norm_pos_iff.2 hβ0
 rw [nF,div_le_iff₀ hb2] at hle
 have h1:=mul_le_mul_of_nonneg_left hle (by positivity:(0:ℝ) ≤ 2 * ‖β‖)
 rw [ns,<-hβ2] at h1
 have h2:(1 - (‖β‖^2)^2) * M = (1 - ‖β‖^2) * M * (1 + ‖β‖^2):=by ring
 have h3:2 * ‖β‖ * (M * (1 - ‖β‖^2)) = (1 - ‖β‖^2) * M * (2 * ‖β‖):=by ring
 rw [h2,h3] at h1
 have h4:=le_of_mul_le_mul_left h1 (mul_pos hb2 hMpos)
 have h5:0 < (1 - ‖β‖)^2:=by
  have:0 < 1 - ‖β‖:=by linarith
  positivity
 nlinarith
end PZ
namespace PZ
open Set Metric Filter Complex Function MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal
lemma Corner.cl_pt (C:Corner) {z:ℂ} (h:z ∈ closure C.wedge) (hz:‖z - C.q‖ ∈ Ioo 0 C.r) :
 ∃ φ ∈ Icc (C.lo ‖z - C.q‖) (C.hi ‖z - C.q‖),z = C.pt ‖z - C.q‖ φ:=by
 have h0:z ≠ C.q:=by rw [<-sub_ne_zero,<-norm_pos_iff]; exact hz.1
 have hm:=C.clos h hz.2 h0
 have hd:0 < C.hi ‖z - C.q‖ - C.lo ‖z - C.q‖:=sub_pos.2 (C.lt _ hz)
 refine ⟨C.ang z,?_,C.pt_ang.symm⟩
 unfold Corner.mu at hm
 have h1:=(le_div_iff₀ hd).1 hm.1
 have h2:=(div_le_one hd).1 hm.2
 exact ⟨by linarith,by linarith⟩
lemma open_image {U:Set ℂ} (hU:IsOpen U) {f:ℂ -> ℂ} (hf:DifferentiableOn ℂ f U)
 (hi:InjOn f U) {V:Set ℂ} (hV:IsOpen V) (hs:V ⊆ U):IsOpen (f '' V):=by
 rw [isOpen_iff_mem_nhds]
 rintro w ⟨z,hz,rfl⟩
 rcases (hf.analyticOnNhd hU z (hs hz)).eventually_constant_or_nhds_le_map_nhds with h | h
 · exfalso
   have h1:∀ᶠ y in 𝓝[≠] z,y ∈ U ∧ f y = f z:=
    (Filter.Eventually.and (hU.mem_nhds (hs hz)) h).filter_mono nhdsWithin_le_nhds
   obtain ⟨y,⟨hyU,hy⟩,hne⟩:=(h1.and self_mem_nhdsWithin).exists
   exact hne (hi hyU (hs hz) hy)
 · exact h (image_mem_map (hV.mem_nhds hz))
lemma inv_cont {U:Set ℂ} (hU:IsOpen U) {f:ℂ -> ℂ} (hf:DifferentiableOn ℂ f U)
 (hi:InjOn f U):ContinuousOn (invFunOn f U) (f '' U):=by
 have hV:=open_image hU hf hi hU Subset.rfl
 rw [hV.continuousOn_iff]
 rintro w ⟨z,hz,rfl⟩
 rw [ContinuousAt,hi.leftInvOn_invFunOn hz,_root_.tendsto_nhds]
 intro W hW hzW
 have h1:=(open_image hU hf hi (hW.inter hU) inter_subset_right).mem_nhds
  ⟨z,⟨hzW,hz⟩,rfl⟩
 refine mem_of_superset h1 ?_
 rintro y ⟨v,hv,rfl⟩
 rw [mem_preimage,hi.leftInvOn_invFunOn hv.2]; exact hv.1
lemma proper {U:Set ℂ} (hU:IsOpen U) {f:ℂ -> ℂ} (hf:DifferentiableOn ℂ f U)
 (hi:InjOn f U) (himg:f '' U = ball 0 1) {u:ℕ -> ℂ} (hu:∀ n,u n ∈ U) {a e:ℂ}
 (ha:Tendsto u atTop (𝓝 a)) (haU:a ∉ U) (he:Tendsto (fun n => f (u n)) atTop (𝓝 e)) :
 1 ≤ ‖e‖:=by
 by_contra h
 push Not at h
 have heb:e ∈ f '' U:=by rw [himg,mem_ball_zero_iff]; exact h
 have hc:=(inv_cont hU hf hi).continuousAt ((open_image hU hf hi hU Subset.rfl).mem_nhds heb)
 have h1:=hc.tendsto.comp he
 have h2:(invFunOn f U ∘ fun n => f (u n)) = u:=by
  funext n; exact hi.leftInvOn_invFunOn (hu n)
 rw [h2] at h1
 have e1:=tendsto_nhds_unique ha h1
 exact haU (e1 ▸ invFunOn_mem heb)
lemma cut_disc_preconn {e:ℂ} (he:‖e‖ = 1) {η:ℝ} (h0:0 < η) (h1:η < 1) :
 IsPreconnected (ball (0:ℂ) 1 ∩ (closedBall e η)ᶜ):=by
 set D:=ball (0:ℂ) 1 ∩ (closedBall e η)ᶜ with hD
 have mem:∀ z:ℂ,z ∈ D ↔ ‖z‖ < 1 ∧ η < ‖z - e‖:=by
  intro z
  rw [hD,mem_inter_iff,mem_ball_zero_iff,mem_compl_iff,mem_closedBall,dist_eq_norm,not_le]
 have h0D:(0:ℂ) ∈ D:=by
  rw [mem,norm_zero,zero_sub,norm_neg,he]; exact ⟨one_pos,h1⟩
 have key:∀ w ∈ D,∃ t ⊆ D,(0:ℂ) ∈ t ∧ w ∈ t ∧ IsPreconnected t:=by
  intro w hw
  obtain ⟨hw1,hw2⟩:=(mem w).1 hw
  set v:=w * conj e with hv
  set τ:=arg v with hτ
  have hvn:‖v‖ = ‖w‖:=by rw [hv,norm_mul,RCLike.norm_conj,he,mul_one]
  have hee:e * conj e = 1:=by rw [mul_conj']; simp [he]
  have hwv:w = e * v:=by rw [hv,mul_left_comm,hee,mul_one]
  have dist_e:∀ θ:ℝ,‖e * ((‖w‖:ℂ) * exp ((θ:ℂ) * I)) - e‖^2
   = ‖w‖^2 + 1 - 2 * ‖w‖ * Real.cos θ:=by
   intro θ
   have:e * ((‖w‖:ℂ) * exp ((θ:ℂ) * I)) - e = e * ((‖w‖:ℂ) * exp ((θ:ℂ) * I) - 1):=by ring
   rw [this,norm_mul,he,one_mul,Complex.sq_norm,exp_mul_I,<-ofReal_cos,<-ofReal_sin]
   simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,add_re,add_im,one_re,one_im,
    ofReal_re,ofReal_im,I_re,I_im]
   linear_combination ‖w‖^2 * (Real.sin_sq_add_cos_sq θ)
  have wτ:e * ((‖w‖:ℂ) * exp ((τ:ℂ) * I)) = w:=by
   rw [<-hvn,hτ,norm_mul_exp_arg_mul_I,<-hwv]
  set T:ℝ:=if 0 ≤ τ then π else -π with hT
  set arc:Set ℂ:=(fun θ:ℝ => e * ((‖w‖:ℂ) * exp ((θ:ℂ) * I))) '' uIcc τ T with harc
  set seg:Set ℂ:=segment ℝ (0:ℂ) (-((‖w‖:ℂ) * e)) with hseg
  have hπ:=abs_arg_le_pi v
  have arcD:arc ⊆ D:=by
   rintro z ⟨θ,hθ,rfl⟩
   have habs:|τ| ≤ |θ| ∧ |θ| ≤ π:=by
    rw [<-hτ] at hπ
    have hp:=Real.pi_pos
    have:=abs_le.1 hπ
    rw [hT] at hθ
    split_ifs at hθ with h
    · rw [uIcc_of_le this.2] at hθ
      rw [abs_of_nonneg h,abs_of_nonneg (le_trans h hθ.1)]
      exact ⟨hθ.1,hθ.2⟩
    · push Not at h
      rw [uIcc_of_ge this.1] at hθ
      rw [abs_of_neg h,abs_of_nonpos (le_trans hθ.2 h.le)]
      exact ⟨neg_le_neg hθ.2,neg_le.1 hθ.1⟩
   have hcos:Real.cos θ ≤ Real.cos τ:=by
    rw [<-Real.cos_abs θ,<-Real.cos_abs τ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) habs.2 habs.1
   rw [mem]
   constructor
   · rw [norm_mul,norm_mul,he,one_mul,norm_real,norm_exp_ofReal_mul_I,mul_one,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
     exact hw1
   · have a:=dist_e θ
     have b:=dist_e τ
     rw [wτ] at b
     have:‖w - e‖^2 ≤ ‖e * ((‖w‖:ℂ) * exp ((θ:ℂ) * I)) - e‖^2:=by
      rw [a,b]
      have:=mul_le_mul_of_nonneg_left hcos (by positivity:(0:ℝ) ≤ 2 * ‖w‖)
      linarith
     exact lt_of_lt_of_le hw2 (le_of_sq_le_sq this (norm_nonneg _))
  have segD:seg ⊆ D:=by
   intro z hz
   rw [hseg,segment_eq_image] at hz
   obtain ⟨s,hs,rfl⟩:=hz
   simp only [smul_zero,zero_add]
   have hsw:0 ≤ s * ‖w‖:=mul_nonneg hs.1 (norm_nonneg _)
   have e1:s • (-((‖w‖:ℂ) * e)) = -(((s * ‖w‖:ℝ):ℂ) * e):=by
    rw [real_smul]; push_cast; ring
   rw [e1,mem]
   constructor
   · rw [norm_neg,norm_mul,he,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg hsw]
     exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hw1
   · have e2:-(((s * ‖w‖:ℝ):ℂ) * e) - e = -(((s * ‖w‖ + 1:ℝ):ℂ) * e):=by
      push_cast; ring
     rw [e2,norm_neg,norm_mul,he,mul_one,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
     linarith
  have meet:-((‖w‖:ℂ) * e) ∈ arc:=by
   refine ⟨T,right_mem_uIcc,?_⟩
   have:exp ((T:ℂ) * I) = -1:=by
    rw [hT]; split_ifs
    · exact exp_pi_mul_I
    · push_cast; rw [neg_mul,exp_neg,exp_pi_mul_I]; norm_num
   simp only [this]; ring
  refine ⟨arc ∪ seg,union_subset arcD segD,Or.inr (left_mem_segment _ _ _),
   Or.inl ⟨τ,left_mem_uIcc,wτ⟩,?_⟩
  refine IsPreconnected.union _ meet (right_mem_segment _ _ _)
   (isPreconnected_uIcc.image _ ?_) (convex_segment _ _).isPreconnected
  exact (by fun_prop:Continuous fun θ:ℝ => e * ((‖w‖:ℂ) * exp ((θ:ℂ) * I))).continuousOn
 refine isPreconnected_of_forall 0 (fun w hw => ?_)
 obtain ⟨t,ht,a,b,c⟩:=key w hw
 exact ⟨t,ht,a,b,c⟩
lemma not_fin_inv {δ c:ℝ} (hδ:0 < δ) (hc:0 < c) :
 ∫⁻ r in Ioo 0 δ,ENNReal.ofReal (c / r) = ⊤:=by
 by_contra h
 have h1:IntegrableOn (fun r:ℝ => c / r) (Ioo 0 δ):=by
  refine (lintegral_ofReal_ne_top_iff_integrable
   (measurable_const.div measurable_id).aestronglyMeasurable ?_).1 h
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact div_nonneg hc.le hr.1.le
 have h2:IntegrableOn (fun r:ℝ => r⁻¹) (Ioo 0 δ):=by
  have:=h1.const_mul c⁻¹
  refine IntegrableOn.congr_fun this (fun r _ => ?_) measurableSet_Ioo
  change c⁻¹ * (c / r) = r⁻¹
  rw [div_eq_mul_inv,inv_mul_cancel_left₀ hc.ne']
 have h3:IntervalIntegrable (fun r:ℝ => r⁻¹) volume 0 δ:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).2 h2
 rcases intervalIntegrable_inv_iff.1 h3 with h4 | h4
 · exact hδ.ne h4
 · exact h4 left_mem_uIcc
lemma short_arc (C:Corner) {g:ℂ -> ℂ} {ρ:ℝ} (hρr:ρ ≤ C.r)
 (hg:DifferentiableOn ℂ g (C.wedge ∩ ball C.q ρ)) (hi:InjOn g (C.wedge ∩ ball C.q ρ))
 (hm:∀ z ∈ C.wedge ∩ ball C.q ρ,‖g z‖ < 1) {δ η:ℝ} (hδ:0 < δ) (hδρ:δ ≤ ρ)
 (hη:0 < η):∃ r ∈ Ioo 0 δ,
  ∫⁻ θ in Ioo (C.lo r) (C.hi r),ENNReal.ofReal (‖deriv g (C.pt r θ)‖ * r)
   < ENNReal.ofReal η:=by
 classical
 set Ω:=C.wedge ∩ ball C.q ρ with hΩ
 have hΩo:IsOpen Ω:=C.isOpen_wedge.inter isOpen_ball
 have hga:AnalyticOnNhd ℂ g Ω:=hg.analyticOnNhd hΩo
 set H:ℂ -> ℝ≥0∞:=Ω.indicator (fun z => ENNReal.ofReal (‖deriv g z‖^2)) with hH
 have hHm:Measurable H:=by
  refine Measurable.indicator ?_ hΩo.measurableSet
  exact ((measurable_deriv g).norm.pow_const 2).ennreal_ofReal
 have area:∫⁻ z,H z ≤ ENNReal.ofReal π:=by
  have hd:∀ z ∈ Ω,HasFDerivWithinAt g
   ((ContinuousLinearMap.smulRight (1:ℂ →L[ℂ] ℂ) (deriv g z)).restrictScalars ℝ) Ω z:=by
   intro z hz
   have h:=((hga z hz).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
   exact h.hasFDerivWithinAt
  have h1:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩo.measurableSet hd hi
   (fun _ => 1)
  have h2:∀ z ∈ Ω,ENNReal.ofReal |((ContinuousLinearMap.smulRight (1:ℂ →L[ℂ] ℂ)
   (deriv g z)).restrictScalars ℝ).det| * 1 = ENNReal.ofReal (‖deriv g z‖^2):=by
   intro z _
   rw [mul_one]
   congr 1
   set a:=deriv g z
   have:((ContinuousLinearMap.smulRight (1:ℂ →L[ℂ] ℂ) a).restrictScalars ℝ).det
    = normSq a:=by
    have e:(((ContinuousLinearMap.smulRight (1:ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) :
     ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ a:=by
     ext w <;> simp [mul_comm]
    unfold ContinuousLinearMap.det
    rw [e,<-LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,coe_basisOneI_repr,coe_basisOneI,normSq_apply]
   rw [this,abs_of_nonneg (normSq_nonneg _),normSq_eq_norm_sq]
  rw [setLIntegral_congr_fun hΩo.measurableSet h2] at h1
  rw [setLIntegral_const,one_mul] at h1
  rw [hH,lintegral_indicator hΩo.measurableSet,<-h1]
  refine le_trans (measure_mono (t:=ball (0:ℂ) 1) ?_) (le_of_eq ?_)
  · rintro w ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.2 (hm z hz)
  · rw [Complex.volume_ball,ENNReal.ofReal_one,one_pow,one_mul,<-ENNReal.ofReal_coe_nnreal,
     NNReal.coe_real_pi]
 set G:ℝ × ℝ -> ℝ≥0∞:=fun p => ENNReal.ofReal p.1 * H (C.pt p.1 p.2) with hG
 have hGm:Measurable G:=by
  refine (measurable_fst.ennreal_ofReal).mul (hHm.comp ?_)
  have:Continuous (fun p:ℝ × ℝ => C.pt p.1 p.2):=by unfold Corner.pt; fun_prop
  exact this.measurable
 have polar:∫⁻ r in Ioi 0,∫⁻ θ in Ioo (-π) π,G (r,θ) ≤ ENNReal.ofReal π:=by
  have h1:=Complex.lintegral_comp_polarCoord_symm (fun z => H (C.q + z))
  rw [lintegral_add_left_eq_self H C.q] at h1
  refine le_trans (le_of_eq ?_) area
  rw [<-h1,polarCoord_target,Measure.volume_eq_prod,setLIntegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    simp only [hG,smul_eq_mul,Complex.polarCoord_symm_apply,Corner.pt]
    rw [exp_mul_I,<-ofReal_cos,<-ofReal_sin]
  · have e:(fun p:ℝ × ℝ => ENNReal.ofReal p.1 • H (C.q + Complex.polarCoord.symm p)) = G:=by
     funext p
     simp only [hG,smul_eq_mul,Complex.polarCoord_symm_apply,Corner.pt]
     rw [exp_mul_I,<-ofReal_cos,<-ofReal_sin]
    rw [e]; exact hGm.aemeasurable
 by_contra hcon
 push Not at hcon
 have low:∀ r ∈ Ioo 0 δ,ENNReal.ofReal ((η^2/(2*π)) / r) ≤ ∫⁻ θ in Ioo (-π) π,G (r,θ):=by
  intro r hr
  have hr0:=hr.1
  have hrρ:r < ρ:=lt_of_lt_of_le hr.2 hδρ
  have hrC:r ∈ Ioo 0 C.r:=⟨hr0,lt_of_lt_of_le hrρ hρr⟩
  set I1:=Ioo (C.lo r) (C.hi r) with hI
  have inΩ:∀ θ ∈ I1,C.pt r θ ∈ Ω:=by
   intro θ hθ
   refine ⟨⟨r,θ,hrC,hθ,rfl⟩,?_⟩
   rw [mem_ball,dist_eq_norm,C.norm_pt hr0.le]; exact hrρ
  set a:ℝ -> ℝ≥0∞:=fun θ => ENNReal.ofReal (‖deriv g (C.pt r θ)‖ * r) with ha
  set b:ℝ -> ℝ≥0∞:=fun θ => ENNReal.ofReal (‖deriv g (C.pt r θ)‖^2) with hb
  have hptm:Measurable (fun θ => C.pt r θ):=by
   have:Continuous (fun θ => C.pt r θ):=by unfold Corner.pt; fun_prop
   exact this.measurable
  have hbm:Measurable b:=
   (((measurable_deriv g).comp hptm).norm.pow_const 2).ennreal_ofReal
  have full:∫⁻ θ in I1,b θ ≤ ∫⁻ θ in Ioo (-π) π,H (C.pt r θ):=by
   have per:Function.Periodic (fun θ => H (C.pt r θ)) (2*π):=by
    intro θ
    have:C.pt r (θ + 2*π) = C.pt r θ:=by
     unfold Corner.pt
     have:(((θ + 2*π:ℝ)):ℂ) * I = (θ:ℂ) * I + 2 * π * I:=by push_cast; ring
     rw [this,exp_add,exp_two_pi_mul_I,mul_one]
    simp only [this]
   have:Fact (0 < 2*π):=⟨Real.two_pi_pos⟩
   have e1:∀ t:ℝ,∫⁻ θ in Ioc t (t + 2*π),H (C.pt r θ) = ∫⁻ x,per.lift x:=by
    intro t
    exact AddCircle.lintegral_preimage (2*π) t per.lift
   have e2:∫⁻ θ in Ioo (-π) π,H (C.pt r θ)
    = ∫⁻ θ in Ioc (C.lo r) (C.lo r + 2*π),H (C.pt r θ):=by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have e3:=e1 (-π)
    rw [show -π + 2*π = π by ring] at e3
    rw [e3,e1]
   rw [e2]
   refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)))
    (lintegral_mono_set (fun θ hθ => ⟨hθ.1,?_⟩))
   · rw [hb,hH]; simp only [indicator_of_mem (inΩ θ hθ)]
   · exact le_of_lt (lt_trans hθ.2 (C.wide r hrC))
  set l:=2*π/η with hl
  have hl0:0 < l:=div_pos Real.two_pi_pos hη
  have amgm:∫⁻ θ in I1,a θ ≤ ENNReal.ofReal (l * r^2 / 2) * (∫⁻ θ in I1,b θ)
   + ENNReal.ofReal (1/(2*l)) * volume I1:=by
   rw [<-lintegral_const_mul _ hbm,<-setLIntegral_const,<-lintegral_add_left
    (hbm.const_mul _)]
   refine lintegral_mono (fun θ => ?_)
   rw [ha,hb]
   simp only
   rw [<-ENNReal.ofReal_mul (by positivity),<-ENNReal.ofReal_add (by positivity)
    (by positivity)]
   refine ENNReal.ofReal_le_ofReal ?_
   set x:=‖deriv g (C.pt r θ)‖
   have h:=div_nonneg (sq_nonneg (l * x * r - 1)) (by positivity:(0:ℝ) ≤ 2 * l)
   have e:(l * x * r - 1)^2 / (2*l) = l * r^2 / 2 * x^2 + 1/(2*l) - x * r:=by
    field_simp; ring
   linarith
  have vol:volume I1 ≤ ENNReal.ofReal (2*π):=by
   rw [hI,Real.volume_Ioo]
   exact ENNReal.ofReal_le_ofReal (by linarith [C.wide r hrC])
  set X:=∫⁻ θ in I1,b θ with hX
  have hHpm:Measurable (fun θ => H (C.pt r θ)):=hHm.comp hptm
  have e0:∫⁻ θ in Ioo (-π) π,G (r,θ)
   = ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,H (C.pt r θ):=by
   rw [<-lintegral_const_mul _ hHpm]
  rw [e0]
  refine le_trans ?_ (mul_le_mul_right full _)
  by_cases Xfin:X = ⊤
  · rw [Xfin,ENNReal.mul_top (ENNReal.ofReal_pos.2 hr0).ne']; exact le_top
  set x:=X.toReal with hx
  have hx0:0 ≤ x:=ENNReal.toReal_nonneg
  have eX:X = ENNReal.ofReal x:=(ENNReal.ofReal_toReal Xfin).symm
  have h2:ENNReal.ofReal η ≤ ENNReal.ofReal (l * r^2 / 2 * x + 1/(2*l) * (2*π)):=by
   refine le_trans (hcon r hr) (le_trans amgm ?_)
   rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p:=l * r^2 / 2) (by positivity),
    ENNReal.ofReal_mul (p:=1/(2*l)) (by positivity),<-eX]
   exact add_le_add le_rfl (mul_le_mul_right vol _)
  have h3:=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4:1/(2*l) * (2*π) = η/2:=by
   rw [hl]; field_simp
  have h5:l * r^2 / 2 * x = π * r^2 * x / η:=by rw [hl]; field_simp
  rw [h4,h5] at h3
  have h6:η^2 ≤ 2 * π * r^2 * x:=by
   have h7:η/2 ≤ π * r^2 * x / η:=by linarith
   rw [le_div_iff₀ hη] at h7
   nlinarith
  rw [eX,<-ENNReal.ofReal_mul hr0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hr0,div_le_iff₀ Real.two_pi_pos]
  calc η^2 ≤ 2 * π * r^2 * x:=h6
   _ = r * x * r * (2*π):=by ring
 have h1:∫⁻ r in Ioo 0 δ,ENNReal.ofReal ((η^2/(2*π)) / r) ≤ ENNReal.ofReal π:=by
  refine le_trans (setLIntegral_mono' measurableSet_Ioo low) (le_trans ?_ polar)
  exact lintegral_mono_set Ioo_subset_Ioi_self
 rw [not_fin_inv hδ (by positivity)] at h1
 exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
end PZ
namespace PZ
open Set Metric Filter Complex Function MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal
lemma corner_limit {R:Set ℂ} (hR:IsOpen R) {f:ℂ -> ℂ} (hf:DifferentiableOn ℂ f R)
 (hi:InjOn f R) (himg:f '' R = ball 0 1) {z0:ℂ} (hz0:z0 ∈ R) (hfz:f z0 = 0)
 (C:Corner) {A:ℂ -> ℂ} {ρ:ℝ} (hρ:0 < ρ) (hρr:ρ ≤ C.r)
 (hA:AnalyticOnNhd ℂ A (ball C.q ρ)) (hAi:InjOn A (ball C.q ρ))
 (hin:∀ z ∈ C.wedge ∩ ball C.q ρ,A z ∈ R) (hq:A C.q ∉ R)
 (hlat:∀ x ∈ Ioo 0 ρ,∀ φ,φ = C.lo x ∨ φ = C.hi x -> A (C.pt x φ) ∉ R) :
 ∃ e:ℂ,‖e‖ = 1 ∧ Tendsto (fun z => f (A z)) (𝓝[C.wedge] C.q) (𝓝 e):=by
 classical
 have hAq:ContinuousAt A C.q:=(hA _ (mem_ball_self hρ)).continuousAt
 have hne:A C.q ≠ z0:=fun h => hq (h ▸ hz0)
 obtain ⟨ρ1,hρ1,hρ1s⟩:=Metric.eventually_nhds_iff_ball.1 (hAq.eventually_ne hne)
 set ρ':=min ρ ρ1 with hρ'
 have hρ'0:0 < ρ':=lt_min hρ hρ1
 have hρ'ρ:ρ' ≤ ρ:=min_le_left _ _
 have hρ'C:ρ' ≤ C.r:=le_trans hρ'ρ hρr
 have bsub:ball C.q ρ' ⊆ ball C.q ρ:=ball_subset_ball hρ'ρ
 set g:ℂ -> ℂ:=fun z => f (A z) with hg
 set Ω:=C.wedge ∩ ball C.q ρ' with hΩ
 have hΩo:IsOpen Ω:=C.isOpen_wedge.inter isOpen_ball
 have hin':∀ z ∈ Ω,A z ∈ R:=fun z hz => hin z ⟨hz.1,bsub hz.2⟩
 have hgd:DifferentiableOn ℂ g Ω:=fun z hz =>
  ((hf.differentiableAt (hR.mem_nhds (hin' z hz))).comp z
   (hA z (bsub hz.2)).differentiableAt).differentiableWithinAt
 have hgi:InjOn g Ω:=fun a ha b hb h =>
  hAi (bsub ha.2) (bsub hb.2) (hi (hin' a ha) (hin' b hb) h)
 have hgm:∀ z ∈ Ω,‖g z‖ < 1:=by
  intro z hz
  have:g z ∈ f '' R:=mem_image_of_mem f (hin' z hz)
  rwa [himg,mem_ball_zero_iff] at this
 have hz0':∀ z ∈ Ω,A z ≠ z0:=fun z hz =>
  hρ1s z (ball_subset_ball (min_le_right _ _) hz.2)
 have key:∀ η,0 < η -> η < 1 -> ∃ r ∈ Ioo 0 ρ',∃ e:ℂ,‖e‖ = 1 ∧
  ∀ z ∈ C.wedge ∩ ball C.q r,‖g z - e‖ ≤ η:=by
  intro η hη hη1
  obtain ⟨r,hr,hL⟩:=short_arc C hρ'C hgd hgi hgm hρ'0 le_rfl hη
  have hrC:r ∈ Ioo 0 C.r:=⟨hr.1,lt_of_lt_of_le hr.2 hρ'C⟩
  have hrρ:r ∈ Ioo 0 ρ:=⟨hr.1,lt_of_lt_of_le hr.2 hρ'ρ⟩
  set I1:=Ioo (C.lo r) (C.hi r) with hI
  have hlohi:=C.lt r hrC
  have inΩ:∀ θ ∈ I1,C.pt r θ ∈ Ω:=by
   intro θ hθ
   refine ⟨⟨r,θ,hrC,hθ,rfl⟩,?_⟩
   rw [mem_ball,dist_eq_norm,C.norm_pt hr.1.le]; exact hr.2
  set h:ℝ -> ℂ:=fun θ => g (C.pt r θ) with hh
  have dpt:∀ θ:ℝ,HasDerivAt (fun θ:ℝ => C.pt r θ) ((r:ℂ) * (exp ((θ:ℂ) * I) * I)) θ:=by
   intro θ
   unfold Corner.pt
   have h1:HasDerivAt (fun θ:ℝ => (θ:ℂ) * I) I θ:=by
    have:=(hasDerivAt_id θ).ofReal_comp.mul_const I
    simpa using this
   exact (h1.cexp.const_mul (r:ℂ)).const_add C.q
  have dh:∀ θ ∈ I1,HasDerivAt h
   (deriv g (C.pt r θ) * ((r:ℂ) * (exp ((θ:ℂ) * I) * I))) θ:=by
   intro θ hθ
   have h1:=((hgd.differentiableAt (hΩo.mem_nhds (inΩ θ hθ))).hasDerivAt)
   exact h1.comp θ (dpt θ)
  have dnorm:∀ θ:ℝ,‖deriv g (C.pt r θ) * ((r:ℂ) * (exp ((θ:ℂ) * I) * I))‖
   = ‖deriv g (C.pt r θ)‖ * r:=by
   intro θ
   rw [norm_mul,norm_mul,norm_mul,norm_real,norm_exp_ofReal_mul_I,norm_I,mul_one,mul_one,
    Real.norm_eq_abs,abs_of_pos hr.1]
  have hdc:ContinuousOn (fun θ => deriv g (C.pt r θ) * ((r:ℂ) * (exp ((θ:ℂ) * I) * I))) I1:=by
   refine ContinuousOn.mul ?_ (by fun_prop:Continuous fun θ:ℝ =>
    (r:ℂ) * (exp ((θ:ℂ) * I) * I)).continuousOn
   have:Continuous (fun θ => C.pt r θ):=by unfold Corner.pt; fun_prop
   exact (hgd.analyticOnNhd hΩo).deriv.continuousOn.comp this.continuousOn inΩ
  have diff:∀ a ∈ I1,∀ b ∈ I1,a ≤ b -> ‖h b - h a‖ ≤ η:=by
   intro a ha b hb hab
   have hs:Icc a b ⊆ I1:=Icc_subset_Ioo ha.1 hb.2
   have hs':uIcc a b ⊆ I1:=by rwa [uIcc_of_le hab]
   have e:∫ θ in a..b,deriv g (C.pt r θ) * ((r:ℂ) * (exp ((θ:ℂ) * I) * I)) = h b - h a:=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => dh θ (hs' hθ))
     ((hdc.mono hs').intervalIntegrable)
   rw [<-e]
   refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) ?_
   simp only [dnorm]
   rw [intervalIntegral.integral_of_le hab]
   have hc:ContinuousOn (fun θ => ‖deriv g (C.pt r θ)‖ * r) (Icc a b):=by
    refine (hdc.norm.mono hs).congr (fun θ _ => (dnorm θ).symm)
   have hint:IntegrableOn (fun θ => ‖deriv g (C.pt r θ)‖ * r) (Ioc a b):=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
   have hnn:0 ≤ᵐ[volume.restrict (Ioc a b)] fun θ => ‖deriv g (C.pt r θ)‖ * r:=
    Eventually.of_forall (fun θ => mul_nonneg (norm_nonneg _) hr.1.le)
   refine (ENNReal.ofReal_le_ofReal_iff hη.le).1 ?_
   rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
   exact le_trans (lintegral_mono_set (Ioc_subset_Icc_self.trans hs)) hL.le
  have diff':∀ a ∈ I1,∀ b ∈ I1,‖h a - h b‖ ≤ η:=by
   intro a ha b hb
   rcases le_total a b with hab | hab
   · rw [norm_sub_rev]; exact diff a ha b hb hab
   · exact diff b hb a ha hab
  set θn:ℕ -> ℝ:=fun n => C.lo r + (C.hi r - C.lo r) / (n+2) with hθn
  have hθI:∀ n,θn n ∈ I1:=by
   intro n
   have hd:0 < C.hi r - C.lo r:=sub_pos.2 hlohi
   have h2:(0:ℝ) < n+2:=by positivity
   refine ⟨lt_add_of_pos_right _ (div_pos hd h2),?_⟩
   have:(C.hi r - C.lo r) / (n+2) < C.hi r - C.lo r:=
    div_lt_self hd (by have:=n.cast_nonneg (α:=ℝ); linarith)
   simp only [hθn]; linarith
  have hθt:Tendsto θn atTop (𝓝 (C.lo r)):=by
   have:Tendsto (fun n:ℕ => (C.hi r - C.lo r) / (n+2)) atTop (𝓝 0):=by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
   have:=this.const_add (C.lo r)
   rwa [add_zero] at this
  obtain ⟨e,-,φ,hφ,he⟩:=(isCompact_closedBall (0:ℂ) 1).tendsto_subseq
   (x:=fun n => h (θn n)) (fun n => mem_closedBall_zero_iff.2 (hgm _ (inΩ _ (hθI n))).le)
  have he1:‖e‖ = 1:=by
   refine le_antisymm ?_ ?_
   · exact le_of_tendsto he.norm (Eventually.of_forall fun n => (hgm _ (inΩ _ (hθI _))).le)
   have hcont:Continuous (fun θ => C.pt r θ):=by unfold Corner.pt; fun_prop
   have hend:C.pt r (C.lo r) ∈ ball C.q ρ:=by
    rw [mem_ball,dist_eq_norm,C.norm_pt hr.1.le]; exact hrρ.2
   have hu:Tendsto (fun n => A (C.pt r (θn (φ n)))) atTop (𝓝 (A (C.pt r (C.lo r)))):=
    (hA _ hend).continuousAt.tendsto.comp
     ((hcont.tendsto _).comp (hθt.comp hφ.tendsto_atTop))
   exact proper hR hf hi himg (fun n => hin' _ (inΩ _ (hθI _))) hu
    (hlat r hrρ _ (Or.inl rfl)) he
  have near:∀ θ ∈ I1,‖h θ - e‖ ≤ η:=by
   intro θ hθ
   exact le_of_tendsto (tendsto_const_nhds.sub he).norm
    (Eventually.of_forall fun n => diff' θ hθ _ (hθI _))
  refine ⟨r,hr,e,he1,?_⟩
  set W:=C.wedge ∩ ball C.q r with hW
  have hWΩ:W ⊆ Ω:=inter_subset_inter_right _ (ball_subset_ball hr.2.le)
  set D:=ball (0:ℂ) 1 ∩ (closedBall e η)ᶜ with hD
  have hDc:IsPreconnected D:=cut_disc_preconn he1 hη hη1
  set k:=invFunOn f R with hk
  have hkc:ContinuousOn k D:=by
   have:=inv_cont hR hf hi
   rw [himg] at this
   exact this.mono inter_subset_left
  have hkR:∀ w ∈ D,k w ∈ R ∧ f (k w) = w:=by
   intro w hw
   have:w ∈ f '' R:=by rw [himg]; exact hw.1
   exact invFunOn_pos this
  have hkz:k 0 = z0:=by
   rw [<-hfz]; exact hi.leftInvOn_invFunOn hz0
  set U:=A '' W with hU
  have hUo:IsOpen U:=by
   refine open_image isOpen_ball hA.differentiableOn hAi
    (C.isOpen_wedge.inter isOpen_ball) ?_
   exact inter_subset_right.trans (ball_subset_ball (le_trans hr.2.le hρ'ρ))
  have hcl:∀ w ∈ D,k w ∈ closure U -> k w ∈ U:=by
   intro w hw hc
   have hKc:IsCompact (closure W):=by
    refine (isCompact_closedBall C.q r).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
   have hKρ:closure W ⊆ ball C.q ρ:=by
    refine (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
     isClosed_closedBall).trans (closedBall_subset_ball hrρ.2)
   have hAc:IsCompact (A '' closure W):=
    hKc.image_of_continuousOn (hA.continuousOn.mono hKρ)
   have h1:k w ∈ A '' closure W:=
    closure_minimal (image_mono subset_closure) hAc.isClosed hc
   obtain ⟨z,hz,ez⟩:=h1
   have hzr:‖z - C.q‖ ≤ r:=by
    have:=closure_minimal (inter_subset_right.trans ball_subset_closedBall :
     W ⊆ closedBall C.q r) isClosed_closedBall hz
    rwa [mem_closedBall,dist_eq_norm] at this
   have hzR:A z ∈ R:=by rw [ez]; exact (hkR w hw).1
   have hz0q:z ≠ C.q:=fun h => hq (h ▸ hzR)
   have hx:‖z - C.q‖ ∈ Ioo 0 C.r:=
    ⟨by rwa [norm_pos_iff,sub_ne_zero],lt_of_le_of_lt hzr hrC.2⟩
   obtain ⟨θ,hθ,et⟩:=C.cl_pt (closure_mono inter_subset_left hz) hx
   have hθ':θ ∈ Ioo (C.lo ‖z - C.q‖) (C.hi ‖z - C.q‖):=by
    have nl:∀ φ,φ = C.lo ‖z - C.q‖ ∨ φ = C.hi ‖z - C.q‖ -> θ ≠ φ:=by
     intro φ hφ e'
     have:=hlat ‖z - C.q‖ ⟨hx.1,lt_of_le_of_lt hzr hrρ.2⟩ φ hφ
     rw [<-e',<-et] at this
     exact this hzR
    exact ⟨lt_of_le_of_ne hθ.1 (nl _ (Or.inl rfl)).symm,
     lt_of_le_of_ne hθ.2 (nl _ (Or.inr rfl))⟩
   rcases lt_or_eq_of_le hzr with h2 | h2
   · refine ⟨z,⟨⟨_,θ,hx,hθ',et⟩,?_⟩,ez⟩
     rwa [mem_ball,dist_eq_norm]
   · exfalso
     rw [h2] at hθ' et
     have h3:=near θ hθ'
     have h4:h θ = w:=by
      simp only [hh,hg]; rw [<-et,ez]; exact (hkR w hw).2
     rw [h4] at h3
     exact hw.2 (by rwa [mem_closedBall,dist_eq_norm])
  have h0D:(0:ℂ) ∈ D:=by
   refine ⟨mem_ball_self one_pos,?_⟩
   rw [mem_compl_iff,mem_closedBall,dist_zero_left,he1,not_le]; exact hη1
  have hkD:IsPreconnected (k '' D):=hDc.image k hkc
  have disj:∀ w ∈ D,k w ∉ U:=by
   intro w hw hU'
   have h1:k '' D ⊆ U:=by
    refine hkD.subset_of_closure_inter_subset hUo ⟨k w,mem_image_of_mem k hw,hU'⟩ ?_
    rintro y ⟨hy,v,hv,rfl⟩
    exact hcl v hv hy
   obtain ⟨z,hz,ez⟩:=h1 (mem_image_of_mem k h0D)
   rw [hkz] at ez
   exact hz0' z (hWΩ hz) ez
  intro z hz
  by_contra hcon
  have hzΩ:=hWΩ hz
  have hgD:g z ∈ D:=by
   refine ⟨mem_ball_zero_iff.2 (hgm z hzΩ),?_⟩
   rw [mem_compl_iff,mem_closedBall,dist_eq_norm]; exact hcon
  refine disj _ hgD ?_
  have:k (g z) = A z:=hi.leftInvOn_invFunOn (hin' z hzΩ)
  rw [this]; exact mem_image_of_mem A hz
 have hqcl:C.q ∈ closure C.wedge:=by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set x:=min (ε/2) (C.r/2) with hx
  have hx0:0 < x:=lt_min (half_pos hε) (half_pos C.hr)
  have hxr:x ∈ Ioo 0 C.r:=⟨hx0,lt_of_le_of_lt (min_le_right _ _) (half_lt_self C.hr)⟩
  have hlt:=C.lt x hxr
  refine ⟨C.pt x (C.mid x),⟨x,_,hxr,⟨?_,?_⟩,rfl⟩,?_⟩
  · unfold Corner.mid; linarith
  · unfold Corner.mid; linarith
  · rw [dist_comm,dist_eq_norm,C.norm_pt hx0.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
 have hNB:(𝓝[C.wedge] C.q).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hqcl
 have mem:∀ r > 0,C.wedge ∩ ball C.q r ∈ 𝓝[C.wedge] C.q:=fun r hr =>
  inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
 have hcau:Cauchy (map g (𝓝[C.wedge] C.q)):=by
  rw [Metric.cauchy_iff]
  refine ⟨hNB.map _,fun ε hε => ?_⟩
  obtain ⟨r,hr,e,he,h⟩:=key (min (ε/4) (1/2)) (lt_min (by positivity) (by norm_num))
   (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨g '' (C.wedge ∩ ball C.q r),image_mem_map (mem r hr.1),?_⟩
  rintro a ⟨z,hz,rfl⟩ b ⟨w,hw,rfl⟩
  have h1:=h z hz
  have h2:=h w hw
  have h3:min (ε/4) (1/2) ≤ ε/4:=min_le_left _ _
  rw [<-dist_eq_norm] at h1 h2
  linarith [dist_triangle_right (g z) (g w) e]
 obtain ⟨E,hE⟩:=CompleteSpace.complete hcau
 have hE':Tendsto g (𝓝[C.wedge] C.q) (𝓝 E):=hE
 refine ⟨E,?_,hE'⟩
 have close:∀ η,0 < η -> η < 1 -> |‖E‖ - 1| ≤ η:=by
  intro η hη hη1
  obtain ⟨r,hr,e,he,h⟩:=key η hη hη1
  have h1:‖E - e‖ ≤ η:=by
   refine le_of_tendsto (hE'.sub_const e).norm ?_
   filter_upwards [mem r hr.1] with z hz
   exact h z hz
  rw [<-he]
  exact le_trans (abs_norm_sub_norm_le _ _) h1
 by_contra hcon
 have h1:0 < |‖E‖ - 1|:=abs_pos.2 (sub_ne_zero.2 hcon)
 have h2:=close (min (|‖E‖ - 1| / 2) (1/2)) (lt_min (half_pos h1) (by norm_num))
  (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
 linarith [min_le_left (|‖E‖ - 1| / 2) (1/2)]
end PZ
namespace PZ
open Set Metric Filter Complex Function MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal
noncomputable def half (x:ℝ) (r:ℝ) (hr:0 < r):Corner where
 q:=(x:ℂ)
 r:=r
 lo _:=0
 hi _:=π
 hr:=hr
 clo:=continuousOn_const
 chi:=continuousOn_const
 lt _ _:=Real.pi_pos
 wide _ _:=by simp; linarith [Real.pi_pos]
lemma half_wedge (x r:ℝ) (hr:0 < r) :
 (half x r hr).wedge = ball (x:ℂ) r ∩ {z | 0 < z.im}:=by
 apply subset_antisymm
 · rintro z ⟨t,φ,ht,hφ,rfl⟩
   change t ∈ Ioo 0 r at ht
   change φ ∈ Ioo 0 π at hφ
   change (x:ℂ) + t * exp ((φ:ℂ) * I) ∈ _
   refine ⟨?_,?_⟩
   · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_exp_ofReal_mul_I,mul_one,
      norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
     exact ht.2
   · change 0 < ((x:ℂ) + t * exp ((φ:ℂ) * I)).im
     rw [add_im,ofReal_im,zero_add,im_ofReal_mul,exp_ofReal_mul_I_im]
     exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
 · rintro z ⟨hb,him⟩
   change 0 < z.im at him
   set w:=z - (x:ℂ) with hw
   have hwim:w.im = z.im:=by simp [hw]
   have hw0:w ≠ 0:=by
    intro h; rw [h] at hwim; simp at hwim; linarith
   have ha0:0 ≤ arg w:=arg_nonneg_iff.2 (by rw [hwim]; exact him.le)
   have ha1:arg w ≠ 0:=by
    intro h
    have:=(arg_eq_zero_iff.1 h).2
    rw [hwim] at this; exact him.ne' this
   have ha2:arg w ≠ π:=by
    intro h
    have:=(arg_eq_pi_iff.1 h).2
    rw [hwim] at this; exact him.ne' this
   refine ⟨‖w‖,arg w,⟨norm_pos_iff.2 hw0,?_⟩,⟨lt_of_le_of_ne ha0 ha1.symm,
    lt_of_le_of_ne (arg_le_pi w) ha2⟩,?_⟩
   · change ‖w‖ < r
     rwa [mem_ball,dist_eq_norm] at hb
   · change z = (x:ℂ) + ‖w‖ * exp ((arg w:ℂ) * I)
     rw [norm_mul_exp_arg_mul_I,hw]; ring
lemma rect_zero {g:ℂ -> ℂ} {U:Set ℂ} (hc:ContinuousOn g U)
 (hd:∀ z ∈ U,z.im ≠ 0 -> DifferentiableAt ℂ g z) (z w:ℂ) (hs:Rectangle z w ⊆ U) :
 (∫ x:ℝ in z.re..w.re,g (x + z.im * I)) - (∫ x:ℝ in z.re..w.re,g (x + w.im * I)) +
  I • (∫ y:ℝ in z.im..w.im,g (w.re + y * I)) -
  I • (∫ y:ℝ in z.im..w.im,g (z.re + y * I)) = 0:=by
 have off:∀ z w:ℂ,Rectangle z w ⊆ U -> (0:ℝ) ∉ Ioo (min z.im w.im) (max z.im w.im) →
  (∫ x:ℝ in z.re..w.re,g (x + z.im * I)) - (∫ x:ℝ in z.re..w.re,g (x + w.im * I)) +
  I • (∫ y:ℝ in z.im..w.im,g (w.re + y * I)) -
  I • (∫ y:ℝ in z.im..w.im,g (z.re + y * I)) = 0:=by
  intro z w hs h0
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z w
   (hc.mono hs) (fun v hv => ?_)
  refine (hd v (hs ?_) (fun e => h0 (e ▸ hv.2))).differentiableWithinAt
  exact ⟨Ioo_subset_Icc_self hv.1,Ioo_subset_Icc_self hv.2⟩
 by_cases h0:(0:ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
 swap
 · exact off z w hs h0
 have h0':(0:ℝ) ∈ uIcc z.im w.im:=Ioo_subset_Icc_self h0
 set w1:ℂ:=⟨w.re,0⟩ with hw1
 set z2:ℂ:=⟨z.re,0⟩ with hz2
 have s1:Rectangle z w1 ⊆ U:=by
  refine Subset.trans ?_ hs
  intro v hv
  exact ⟨hv.1,uIcc_subset_uIcc_left h0' hv.2⟩
 have s2:Rectangle z2 w ⊆ U:=by
  refine Subset.trans ?_ hs
  intro v hv
  exact ⟨hv.1,uIcc_subset_uIcc_right h0' hv.2⟩
 have n1:(0:ℝ) ∉ Ioo (min z.im w1.im) (max z.im w1.im):=by
  change (0:ℝ) ∉ Ioo (min z.im 0) (max z.im 0)
  rintro ⟨a,b⟩
  rcases le_total z.im 0 with h | h
  · rw [max_eq_right h] at b; exact lt_irrefl _ b
  · rw [min_eq_right h] at a; exact lt_irrefl _ a
 have n2:(0:ℝ) ∉ Ioo (min z2.im w.im) (max z2.im w.im):=by
  change (0:ℝ) ∉ Ioo (min 0 w.im) (max 0 w.im)
  rintro ⟨a,b⟩
  rcases le_total w.im 0 with h | h
  · rw [max_eq_left h] at b; exact lt_irrefl _ b
  · rw [min_eq_left h] at a; exact lt_irrefl _ a
 have e1:=off z w1 s1 n1
 have e2:=off z2 w s2 n2
 change (∫ x:ℝ in z.re..w.re,g (x + z.im * I)) - (∫ x:ℝ in z.re..w.re,g (x + (0:ℝ) * I)) +
  I • (∫ y:ℝ in z.im..0,g (w.re + y * I)) -
  I • (∫ y:ℝ in z.im..0,g (z.re + y * I)) = 0 at e1
 change (∫ x:ℝ in z.re..w.re,g (x + (0:ℝ) * I)) - (∫ x:ℝ in z.re..w.re,g (x + w.im * I)) +
  I • (∫ y:ℝ in 0..w.im,g (w.re + y * I)) -
  I • (∫ y:ℝ in 0..w.im,g (z.re + y * I)) = 0 at e2
 have int:∀ a:ℝ,a ∈ uIcc z.re w.re →
  IntervalIntegrable (fun y:ℝ => g (a + y * I)) volume z.im 0 ∧
  IntervalIntegrable (fun y:ℝ => g (a + y * I)) volume 0 w.im:=by
  intro a ha
  have hcont:ContinuousOn (fun y:ℝ => g (a + y * I)) (uIcc z.im w.im):=by
   refine hc.comp (by fun_prop:Continuous fun y:ℝ => (a:ℂ) + y * I).continuousOn
    (fun y hy => hs ?_)
   refine ⟨?_,?_⟩
   · simpa using ha
   · simpa using hy
  exact ⟨(hcont.mono (uIcc_subset_uIcc_left h0')).intervalIntegrable,
   (hcont.mono (uIcc_subset_uIcc_right h0')).intervalIntegrable⟩
 have a1:=intervalIntegral.integral_add_adjacent_intervals (int _ right_mem_uIcc).1
  (int _ right_mem_uIcc).2
 have a2:=intervalIntegral.integral_add_adjacent_intervals (int _ left_mem_uIcc).1
  (int _ left_mem_uIcc).2
 rw [<-a1,<-a2,smul_add,smul_add]
 linear_combination e1 + e2
lemma holo_across {g:ℂ -> ℂ} {c:ℂ} {r:ℝ} (hc:ContinuousOn g (ball c r))
 (hd:∀ z ∈ ball c r,z.im ≠ 0 -> DifferentiableAt ℂ g z) :
 DifferentiableOn ℂ g (ball c r):=by
 refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1 ⟨?_,hc⟩
 intro z w hzw
 rw [<-add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
 exact rect_zero hc hd z w hzw
lemma reach {G:ℂ -> ℂ} {s:ℝ} (hG:AnalyticAt ℂ G s) (h1:‖G s‖ = 1)
 (hup:∀ᶠ z in 𝓝 (s:ℂ),0 < z.im -> ‖G z‖ < 1) (hnc:¬ ∀ᶠ z in 𝓝 (s:ℂ),G z = G s) :
 ∃ lam:ℝ,0 < lam ∧ deriv G s = I * lam * G s:=by
 set e:=G s with he
 have ha:AnalyticAt ℂ (fun z => G z - e) s:=hG.sub analyticAt_const
 have hne:¬ ∀ᶠ z in 𝓝 (s:ℂ),G z - e = 0:=fun h => hnc (h.mono fun z hz => sub_eq_zero.1 hz)
 obtain ⟨k,h,hha,hh0,hfac⟩:=ha.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
 have hk0:k ≠ 0:=by
  intro hk
  have:=hfac.self_of_nhds
  rw [hk,pow_zero,one_smul,<-he,sub_self] at this
  exact hh0 this.symm
 set c:=conj e * h s with hc
 have hee:e * conj e = 1:=by rw [mul_conj']; simp [h1]
 have hc0:c ≠ 0:=by
  refine mul_ne_zero ?_ hh0
  rw [Ne,map_eq_zero]
  intro h'; rw [h',zero_mul] at hee; exact zero_ne_one hee
 have dir:∀ θ ∈ Ioo 0 π,(c * exp ((θ:ℂ) * I) ^ k).re ≤ 0:=by
  intro θ hθ
  by_contra hpos
  push Not at hpos
  set u:=exp ((θ:ℂ) * I) with hu
  set p:ℝ -> ℂ:=fun t => (s:ℂ) + t * u with hp
  have hpt:Tendsto p (𝓝[>] 0) (𝓝 s):=by
   have:Continuous p:=by rw [hp]; fun_prop
   have h0:p 0 = s:=by simp [hp]
   exact h0 ▸ (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont:Tendsto (fun t:ℝ => (conj e * h (p t) * u^k).re) (𝓝[>] 0)
   (𝓝 (c * u^k).re):=by
   refine continuous_re.continuousAt.tendsto.comp ?_
   exact ((hha.continuousAt.tendsto.comp hpt).const_mul (conj e)).mul_const (u^k)
  have h2:∀ᶠ t in 𝓝[>] (0:ℝ),0 < (conj e * h (p t) * u^k).re:=
   hcont.eventually (lt_mem_nhds hpos)
  have h3:=(hpt.eventually (hfac.and hup))
  have h4:∀ᶠ t in 𝓝[>] (0:ℝ),(0:ℝ) < t:=self_mem_nhdsWithin
  obtain ⟨t,⟨ht2,ht3,htu⟩,ht⟩:=((h2.and h3).and h4).exists
  have him:0 < (p t).im:=by
   simp only [hp,add_im,ofReal_im,zero_add,im_ofReal_mul,hu,exp_ofReal_mul_I_im]
   exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hlt:=htu him
  have hGp:G (p t) = e + ((t:ℂ)^k) * (u^k * h (p t)):=by
   rw [smul_eq_mul] at ht3
   have:p t - (s:ℂ) = t * u:=by simp [hp]
   rw [this,mul_pow] at ht3
   linear_combination ht3
  have hsq:‖G (p t)‖^2 < 1:=(sq_lt_one_iff₀ (norm_nonneg _)).2 hlt
  have hexp:‖G (p t)‖^2 = 1 + 2 * t^k * (conj e * h (p t) * u^k).re
   + ‖((t:ℂ)^k) * (u^k * h (p t))‖^2:=by
   rw [hGp,Complex.sq_norm,Complex.sq_norm,normSq_add]
   have e1:normSq e = 1:=by rw [normSq_eq_norm_sq,h1,one_pow]
   have e2:(e * conj (((t:ℂ)^k) * (u^k * h (p t)))).re
    = t^k * (conj e * h (p t) * u^k).re:=by
    have:e * conj (((t:ℂ)^k) * (u^k * h (p t)))
     = conj (((t^k:ℝ):ℂ) * (conj e * h (p t) * u^k)):=by
     rw [ofReal_pow]; simp only [map_mul,conj_conj,map_pow,conj_ofReal]; ring
    rw [this,conj_re,re_ofReal_mul]
   rw [e1,e2]; ring
  have h5:0 < 2 * t^k * (conj e * h (p t) * u^k).re:=
   mul_pos (mul_pos two_pos (pow_pos ht k)) ht2
  have:=sq_nonneg ‖((t:ℂ)^k) * (u^k * h (p t))‖
  linarith
 have polar:∀ θ:ℝ,(c * exp ((θ:ℂ) * I) ^ k).re = ‖c‖ * Real.cos (arg c + k * θ):=by
  intro θ
  conv_lhs => rw [<-norm_mul_exp_arg_mul_I c]
  rw [<-exp_nat_mul,mul_assoc,<-exp_add,re_ofReal_mul]
  congr 1
  have:(arg c:ℂ) * I + (k:ℂ) * ((θ:ℂ) * I) = ((arg c + k * θ:ℝ):ℂ) * I:=by
   push_cast; ring
  rw [this,exp_ofReal_mul_I_re]
 have hcn:0 < ‖c‖:=norm_pos_iff.2 hc0
 have cos_le:∀ θ ∈ Ioo 0 π,Real.cos (arg c + k * θ) ≤ 0:=by
  intro θ hθ
  have:=dir θ hθ
  rw [polar] at this
  by_contra h'
  push Not at h'
  exact (mul_pos hcn h').not_ge this
 have hk1:k = 1:=by
  by_contra hk
  have hk2:(2:ℝ) ≤ k:=by exact_mod_cast (show 2 ≤ k by omega)
  have hkp:(0:ℝ) < k:=by linarith
  have hπ:=Real.pi_pos
  have ha1:=neg_pi_lt_arg c
  have ha2:=arg_le_pi c
  have:∃ m:ℤ,arg c < 2*π*m ∧ 2*π*m < arg c + k*π:=by
   rcases lt_or_ge (arg c) 0 with h | h
   · refine ⟨0,by simpa using h,?_⟩
     have:=mul_le_mul_of_nonneg_right hk2 hπ.le
     simp only [Int.cast_zero,mul_zero]; linarith
   rcases lt_or_eq_of_le ha2 with h' | h'
   · refine ⟨1,by simp only [Int.cast_one,mul_one]; linarith,?_⟩
     have:=mul_le_mul_of_nonneg_right hk2 hπ.le
     simp only [Int.cast_one,mul_one]
     rcases lt_or_eq_of_le this with g | g
     · linarith
     rcases lt_or_eq_of_le h with a | a
     · linarith
     · exfalso
       have h0:=cos_le (π/(2*k)) ⟨by positivity,by
        rw [div_lt_iff₀ (by positivity)]; nlinarith⟩
       rw [<-a,zero_add] at h0
       have e:(k:ℝ) * (π/(2*k)) = π/2:=by field_simp
       rw [e,Real.cos_pi_div_two] at h0
       have h1':=cos_le (π/(4*k)) ⟨by positivity,by
        rw [div_lt_iff₀ (by positivity)]; nlinarith⟩
       rw [<-a,zero_add] at h1'
       have e':(k:ℝ) * (π/(4*k)) = π/4:=by field_simp
       rw [e',Real.cos_pi_div_four] at h1'
       have:(0:ℝ) < √2/2:=by positivity
       linarith
   · refine ⟨1,by simp only [Int.cast_one,mul_one]; linarith,?_⟩
     have:=mul_le_mul_of_nonneg_right hk2 hπ.le
     simp only [Int.cast_one,mul_one]; linarith
  obtain ⟨m,m1,m2⟩:=this
  have hθ:(2*π*m - arg c)/k ∈ Ioo 0 π:=by
   refine ⟨div_pos (by linarith) hkp,?_⟩
   rw [div_lt_iff₀ hkp]; linarith
  have:=cos_le _ hθ
  rw [mul_div_cancel₀ _ hkp.ne',add_sub_cancel,show 2*π*(m:ℝ) = m * (2*π) by ring,
   Real.cos_int_mul_two_pi] at this
  linarith
 have harg:arg c = π/2:=by
  have hπ:=Real.pi_pos
  have ha1:=neg_pi_lt_arg c
  have ha2:=arg_le_pi c
  have c1:∀ θ ∈ Ioo 0 π,Real.cos (arg c + θ) ≤ 0:=fun θ hθ => by
   have:=cos_le θ hθ
   rwa [hk1,Nat.cast_one,one_mul] at this
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · set θ:=max ((π/2 - arg c)/2) (-(arg c) ) with hθ
    rcases lt_or_ge (-(π/2)) (arg c) with g | g
    · have hθ1:(π/2 - arg c)/2 ∈ Ioo 0 π:=⟨by linarith,by linarith⟩
      have:=c1 _ hθ1
      have hp:0 < Real.cos (arg c + (π/2 - arg c)/2):=
       Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
      linarith
    · have hθ1:-(arg c) - π/4 ∈ Ioo 0 π:=⟨by linarith,by linarith⟩
      have:=c1 _ hθ1
      have hp:0 < Real.cos (arg c + (-(arg c) - π/4)):=
       Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
      linarith
  · set θ:=2*π - arg c - (π/2 - (arg c - π/2)/2) with hθ
    have hθ1:θ ∈ Ioo 0 π:=⟨by linarith,by linarith⟩
    have:=c1 _ hθ1
    have hp:0 < Real.cos (arg c + θ):=by
     rw [<-Real.cos_sub_two_pi]
     exact Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
    linarith
 refine ⟨‖c‖,hcn,?_⟩
 have hd:deriv G s = h s:=by
  have h1':HasDerivAt (fun z => (z - (s:ℂ)) * h z + e) (h s) s:=by
   have:=((hasDerivAt_id (s:ℂ)).sub_const (s:ℂ)).mul hha.differentiableAt.hasDerivAt
   simpa using this.add_const e
  have h2:G =ᶠ[𝓝 (s:ℂ)] fun z => (z - (s:ℂ)) * h z + e:=by
   filter_upwards [hfac] with z hz
   rw [hk1,pow_one,smul_eq_mul] at hz
   linear_combination hz
  exact (h1'.congr_of_eventuallyEq h2).deriv
 have hcI:c = I * ‖c‖:=by
  conv_lhs => rw [<-norm_mul_exp_arg_mul_I c]
  rw [harg,show ((π/2:ℝ):ℂ) = (π:ℂ)/2 by push_cast; ring,exp_pi_div_two_mul_I,mul_comm]
 rw [hd,<-hcI,hc]
 linear_combination (-(h s)) * hee
lemma chart_ext {R:Set ℂ} (hR:IsOpen R) {f:ℂ -> ℂ} (hf:DifferentiableOn ℂ f R)
 (hi:InjOn f R) (himg:f '' R = ball 0 1) {z0:ℂ} (hz0:z0 ∈ R) (hfz:f z0 = 0)
 {B:ℂ -> ℂ} {x:ℝ} (hc:Chart R B x) :
 ∃ r > 0,∃ G:ℂ -> ℂ,AnalyticOnNhd ℂ B (ball (x:ℂ) r) ∧ InjOn B (ball (x:ℂ) r) ∧
  AnalyticOnNhd ℂ G (ball (x:ℂ) r) ∧
  (∀ z ∈ ball (x:ℂ) r,0 < z.im -> B z ∈ R ∧ G z = f (B z)) ∧
  (∀ s:ℝ,(s:ℂ) ∈ ball (x:ℂ) r -> B s ∉ R ∧ ‖G s‖ = 1 ∧
   ∃ lam:ℝ,0 < lam ∧ deriv G s = I * lam * G s):=by
 classical
 obtain ⟨r0,hr0,hBa,hBi,hup,hre,-⟩:=hc
 have hBx:ContinuousAt B x:=(hBa _ (mem_ball_self hr0)).continuousAt
 have hne:B x ≠ z0:=fun h => hre x (mem_ball_self hr0) (h ▸ hz0)
 obtain ⟨r1,hr1,hr1s⟩:=Metric.eventually_nhds_iff_ball.1 (hBx.eventually_ne hne)
 set r:=min r0 r1 with hr
 have hr':0 < r:=lt_min hr0 hr1
 have hsub:ball (x:ℂ) r ⊆ ball (x:ℂ) r0:=ball_subset_ball (min_le_left _ _)
 set g:ℂ -> ℂ:=fun z => f (B z) with hg
 set A:=ball (x:ℂ) r ∩ {z:ℂ | 0 < z.im} with hA
 set H:=ball (x:ℂ) r ∩ {z:ℂ | 0 ≤ z.im} with hH
 have gd:∀ z ∈ A,DifferentiableAt ℂ g z:=fun z hz =>
  (hf.differentiableAt (hR.mem_nhds (hup z (hsub hz.1) hz.2))).comp z
   (hBa z (hsub hz.1)).differentiableAt
 have lim:∀ s:ℝ,(s:ℂ) ∈ ball (x:ℂ) r →
  ∃ e:ℂ,‖e‖ = 1 ∧ Tendsto g (𝓝[A] (s:ℂ)) (𝓝 e):=by
  intro s hs
  obtain ⟨ρ,hρ,hρs⟩:=Metric.isOpen_iff.1 isOpen_ball _ hs
  set C:=half s ρ hρ with hC
  have hw:C.wedge = ball (s:ℂ) ρ ∩ {z | 0 < z.im}:=half_wedge s ρ hρ
  have hρ0:ball (s:ℂ) ρ ⊆ ball (x:ℂ) r0:=hρs.trans hsub
  obtain ⟨e,he,ht⟩:=corner_limit hR hf hi himg hz0 hfz C (A:=B) (ρ:=ρ) hρ le_rfl
   (fun z hz => hBa z (hρ0 hz)) (hBi.mono hρ0)
   (fun z hz => by
    have h1:=hz.1
    rw [hw] at h1
    exact hup z (hρ0 h1.1) h1.2)
   (hre s (hρ0 (mem_ball_self hρ)))
   (fun t ht φ hφ => by
    have hreal:C.pt t φ = ((s + t * Real.cos φ:ℝ):ℂ):=by
     change (s:ℂ) + t * exp ((φ:ℂ) * I) = _
     have:exp ((φ:ℂ) * I) = (Real.cos φ:ℂ):=by
      rcases hφ with h | h
      · change φ = 0 at h; rw [h]; simp
      · change φ = π at h; rw [h,exp_pi_mul_I]; simp
     rw [this]; push_cast; ring
    rw [hreal]
    refine hre _ (hρ0 ?_)
    rw [<-hreal,mem_ball,dist_eq_norm]
    change ‖C.pt t φ - C.q‖ < ρ
    rw [C.norm_pt ht.1.le]; exact ht.2)
  refine ⟨e,he,?_⟩
  have:𝓝[A] (s:ℂ) = 𝓝[C.wedge] (s:ℂ):=by
   rw [hw,hA,inter_comm,inter_comm (ball (s:ℂ) ρ)]
   rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hs)),
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ))]
  rw [this]; exact ht
 have HsubA:H ⊆ closure A:=by
  rintro z ⟨hb,hz⟩
  rcases lt_or_eq_of_le (show 0 ≤ z.im from hz) with h | h
  · exact subset_closure ⟨hb,h⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hδs⟩:=Metric.isOpen_iff.1 isOpen_ball _ hb
  set t:=min (ε/2) (δ/2) with ht
  have ht0:0 < t:=lt_min (half_pos hε) (half_pos hδ)
  have hd:dist (z + t * I) z = t:=by
   rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,
    Real.norm_eq_abs,abs_of_pos ht0]
  refine ⟨z + t * I,⟨hδs (mem_ball.2 ?_),?_⟩,?_⟩
  · rw [hd]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  · change 0 < (z + t * I).im
    simp [<-h,ht0]
  · rw [dist_comm,hd]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
 have ex:∀ y ∈ H,∃ l,Tendsto g (𝓝[A] y) (𝓝 l):=by
  intro y hy
  rcases lt_or_eq_of_le (show 0 ≤ y.im from hy.2) with h | h
  · exact ⟨g y,(gd y ⟨hy.1,h⟩).continuousAt.continuousWithinAt⟩
  have e:((y.re:ℝ):ℂ) = y:=by apply Complex.ext <;> simp [<-h]
  obtain ⟨l,-,hl⟩:=lim y.re (e ▸ hy.1)
  exact ⟨l,e ▸ hl⟩
 set F:=extendFrom A g with hF
 have Fc:ContinuousOn F H:=continuousOn_extendFrom HsubA ex
 have FA:∀ z ∈ A,F z = g z:=fun z hz =>
  extendFrom_eq (subset_closure hz) (gd z hz).continuousAt.continuousWithinAt
 have Fr:∀ s:ℝ,(s:ℂ) ∈ ball (x:ℂ) r -> ‖F s‖ = 1:=by
  intro s hs
  obtain ⟨e,he,ht⟩:=lim s hs
  have:F s = e:=extendFrom_eq (HsubA ⟨hs,by simp⟩) ht
  rw [this,he]
 have Fn:∀ z ∈ H,F z ≠ 0:=by
  intro z hz h0
  rcases lt_or_eq_of_le (show 0 ≤ z.im from hz.2) with h | h
  · have hzA:z ∈ A:=⟨hz.1,h⟩
    rw [FA z hzA] at h0
    have h1:B z ∈ R:=hup z (hsub hz.1) h
    have h2:B z = z0:=hi h1 hz0 (by rw [hfz]; exact h0)
    exact hr1s z (ball_subset_ball (min_le_right _ _) hz.1) h2
  · have e:((z.re:ℝ):ℂ) = z:=by apply Complex.ext <;> simp [<-h]
    have:=Fr z.re (e ▸ hz.1)
    rw [e,h0,norm_zero] at this
    exact zero_ne_one this
 set G:ℂ -> ℂ:=fun z => if 0 ≤ z.im then F z else (conj (F (conj z)))⁻¹ with hG
 have hsym:∀ z ∈ ball (x:ℂ) r,conj z ∈ ball (x:ℂ) r:=by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz ⊢
  rw [show conj z - (x:ℂ) = conj (z - x) by rw [map_sub,conj_ofReal],RCLike.norm_conj]
  exact hz
 have conjH:∀ z ∈ ball (x:ℂ) r,z.im ≤ 0 -> conj z ∈ H:=fun z hz h =>
  ⟨hsym z hz,by change 0 ≤ (conj z).im; rw [conj_im]; exact neg_nonneg.2 h⟩
 have Gc:ContinuousOn G (ball (x:ℂ) r):=by
  rw [hG]
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro a ⟨ha,hfr⟩
    rw [show {a:ℂ | 0 ≤ a.im} = im ⁻¹' Ici 0 from rfl,frontier_preimage_im,frontier_Ici]
     at hfr
    have h0:a.im = 0:=hfr
    have e:((a.re:ℝ):ℂ) = a:=by apply Complex.ext <;> simp [h0]
    have hc:conj a = a:=by rw [<-e,conj_ofReal]
    have h1:‖F a‖ = 1:=by
     have:=Fr a.re (e ▸ ha)
     rwa [e] at this
    rw [hc]
    exact (inv_eq_of_mul_eq_one_right (by rw [mul_comm,mul_conj',h1]; simp)).symm
  · refine Fc.mono (fun z hz => ⟨hz.1,?_⟩)
    have:=hz.2
    rwa [(isClosed_le continuous_const continuous_im).closure_eq] at this
  · have sub:∀ z ∈ ball (x:ℂ) r ∩ closure {a:ℂ | ¬ 0 ≤ a.im},conj z ∈ H:=by
     intro z hz
     refine conjH z hz.1 ?_
     refine closure_minimal (s:={a:ℂ | ¬ 0 ≤ a.im}) (t:={a:ℂ | a.im ≤ 0})
      (fun a ha => (not_le.1 ha).le) (isClosed_le continuous_im continuous_const) hz.2
    have h1:ContinuousOn (fun z => conj (F (conj z)))
     (ball (x:ℂ) r ∩ closure {a:ℂ | ¬ 0 ≤ a.im}):=
     continuous_conj.comp_continuousOn (Fc.comp continuous_conj.continuousOn sub)
    exact h1.inv₀ (fun z hz => by
     rw [Ne,map_eq_zero]; exact Fn _ (sub z hz))
 have Gup:∀ z ∈ A,G =ᶠ[𝓝 z] g:=by
  intro z hz
  have:A ∈ 𝓝 z:=(isOpen_ball.inter (isOpen_lt continuous_const continuous_im)).mem_nhds hz
  filter_upwards [this] with w hw
  simp only [hG,if_pos (show 0 ≤ w.im from le_of_lt hw.2)]
  exact FA w hw
 have Gd:DifferentiableOn ℂ G (ball (x:ℂ) r):=by
  refine holo_across Gc (fun z hz h0 => ?_)
  rcases lt_or_gt_of_ne h0 with h | h
  swap
  · exact (gd z ⟨hz,h⟩).congr_of_eventuallyEq (Gup z ⟨hz,h⟩)
  have hcz:conj z ∈ A:=⟨hsym z hz,by change 0 < (conj z).im; rw [conj_im]; exact neg_pos.2 h⟩
  have h1:DifferentiableAt ℂ (conj ∘ g ∘ conj) z:=by
   have:=(gd _ hcz).conj_conj
   rwa [conj_conj] at this
  have h2:g (conj z) ≠ 0:=by
   rw [<-FA _ hcz]; exact Fn _ (conjH z hz h.le)
  have h3:DifferentiableAt ℂ (fun w => (conj (g (conj w)))⁻¹) z:=by
   refine DifferentiableAt.inv h1 ?_
   rw [Ne,map_eq_zero]; exact h2
  refine h3.congr_of_eventuallyEq ?_
  have:ball (x:ℂ) r ∩ {w:ℂ | w.im < 0} ∈ 𝓝 z:=
   (isOpen_ball.inter (isOpen_lt continuous_im continuous_const)).mem_nhds ⟨hz,h⟩
  filter_upwards [this] with w hw
  have hw2:¬ 0 ≤ w.im:=not_le.2 hw.2
  simp only [hG,if_neg hw2]
  rw [FA (conj w) ⟨hsym w hw.1,by
   change 0 < (conj w).im
   rw [conj_im]; exact neg_pos.2 hw.2⟩]
 have Ga:=Gd.analyticOnNhd isOpen_ball
 have Gs:∀ s:ℝ,G s = F s:=fun s => by
  simp only [hG,ofReal_im,le_refl,if_true]
 refine ⟨r,hr',G,fun z hz => hBa z (hsub hz),hBi.mono hsub,Ga,fun z hz h => ?_,
  fun s hs => ?_⟩
 · refine ⟨hup z (hsub hz) h,?_⟩
   exact (Gup z ⟨hz,h⟩).self_of_nhds
 have h1:‖G s‖ = 1:=by rw [Gs]; exact Fr s hs
 refine ⟨hre s (hsub hs),h1,reach (Ga _ hs) h1 ?_ ?_⟩
 · filter_upwards [isOpen_ball.mem_nhds hs] with z hz him
   have hzA:z ∈ A:=⟨hz,him⟩
   rw [(Gup z hzA).self_of_nhds]
   have:g z ∈ f '' R:=mem_image_of_mem f (hup z (hsub hz) him)
   rwa [himg,mem_ball_zero_iff] at this
 · intro hcon
   have h2:EqOn G (fun _ => G s) (ball (x:ℂ) r):=
    Ga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
     (convex_ball _ _).isPreconnected hs hcon
   obtain ⟨δ,hδ,hδs⟩:=Metric.isOpen_iff.1 isOpen_ball _ hs
   have mk:∀ t:ℝ,0 < t -> t < δ -> (s:ℂ) + t * I ∈ A:=by
    intro t ht htδ
    refine ⟨hδs ?_,by simpa using ht⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,
     Real.norm_eq_abs,abs_of_pos ht]
    exact htδ
   have p1:=mk (δ/2) (half_pos hδ) (half_lt_self hδ)
   have p2:=mk (δ/3) (by positivity) (by linarith)
   have e:g ((s:ℂ) + (δ/2:ℝ) * I) = g ((s:ℂ) + (δ/3:ℝ) * I):=by
    rw [<-(Gup _ p1).self_of_nhds,<-(Gup _ p2).self_of_nhds,h2 p1.1,h2 p2.1]
   have h3:=hi (hup _ (hsub p1.1) p1.2) (hup _ (hsub p2.1) p2.2) e
   have h4:=hBi (hsub p1.1) (hsub p2.1) h3
   have h5:=congrArg Complex.im h4
   simp at h5
   linarith
end PZ
namespace PZ
open Set Metric Filter Complex Function MeasureTheory
open scoped Topology Real ComplexConjugate ContDiff
lemma inv_holo {U:Set ℂ} (hU:IsOpen U) (hUc:IsPreconnected U) {B:ℂ -> ℂ}
 (hB:AnalyticOnNhd ℂ B U) (hi:InjOn B U) :
 AnalyticOnNhd ℂ (invFunOn B U) (B '' U):=by
 have hd:=hB.differentiableOn
 have hV:=open_image hU hd hi hU Subset.rfl
 refine DifferentiableOn.analyticOnNhd ?_ hV
 have hgc:=inv_cont hU hd hi
 have good:∀ w ∈ B '' U,deriv B (invFunOn B U w) ≠ 0 →
  DifferentiableAt ℂ (invFunOn B U) w:=by
  intro w hw h0
  have hz:=invFunOn_mem hw
  refine (HasDerivAt.of_local_left_inverse (f:=B) (hgc.continuousAt (hV.mem_nhds hw))
   (hB _ hz).differentiableAt.hasDerivAt h0 ?_).differentiableAt
  filter_upwards [hV.mem_nhds hw] with y hy
  exact invFunOn_eq hy
 intro w0 hw0
 refine DifferentiableAt.differentiableWithinAt ?_
 set z0:=invFunOn B U w0 with hz0
 have hz0U:z0 ∈ U:=invFunOn_mem hw0
 have hev:∀ᶠ z in 𝓝[≠] z0,deriv B z ≠ 0:=by
  rcases (hB.deriv z0 hz0U).eventually_eq_zero_or_eventually_ne_zero with h | h
  swap
  · exact h
  exfalso
  have h1:EqOn (deriv B) 0 U:=
   hB.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz0U h
  obtain ⟨δ,hδ,hδs⟩:=Metric.isOpen_iff.1 hU z0 hz0U
  have hc:∀ y ∈ ball z0 δ,B y = B z0:=by
   intro y hy
   refine (convex_ball z0 δ).is_const_of_fderivWithin_eq_zero (𝕜:=ℂ)
    (hd.mono hδs) (fun v hv => ?_) hy (mem_ball_self hδ)
   rw [fderivWithin_of_isOpen isOpen_ball hv]
   have:=((hB v (hδs hv)).differentiableAt.hasDerivAt).hasFDerivAt
   rw [h1 (hδs hv)] at this
   rw [this.fderiv]; simp
  have hm:z0 + (δ/2:ℝ) ∈ ball z0 δ:=by
   rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_eq_abs,
    abs_of_pos (half_pos hδ)]
   exact half_lt_self hδ
  have:=hi (hδs hm) hz0U (hc _ hm)
  rw [add_eq_left,ofReal_eq_zero] at this
  linarith
 rw [eventually_nhdsWithin_iff] at hev
 obtain ⟨ε,hε,hεs⟩:=Metric.eventually_nhds_iff_ball.1 hev
 set W:=B '' U ∩ invFunOn B U ⁻¹' ball z0 ε with hW
 have hWo:IsOpen W:=hgc.isOpen_inter_preimage hV isOpen_ball
 have hwW:w0 ∈ W:=⟨hw0,mem_ball_self hε⟩
 have h1:DifferentiableOn ℂ (invFunOn B U) (W \ {w0}):=by
  rintro w ⟨hw,hne⟩
  refine (good w hw.1 (hεs _ hw.2 (fun h => hne ?_))).differentiableWithinAt
  rw [mem_singleton_iff] at h ⊢
  have:=congrArg B h
  rwa [invFunOn_eq hw.1,hz0,invFunOn_eq hw0] at this
 have h2:=(Complex.differentiableOn_compl_singleton_and_continuousAt_iff
  (hWo.mem_nhds hwW)).1 ⟨h1,hgc.continuousAt (hV.mem_nhds hw0)⟩
 exact h2.differentiableAt (hWo.mem_nhds hwW)
lemma chart_small {R:Set ℂ} {B:ℂ -> ℂ} {x r0 η0:ℝ} (hr0:0 < r0)
 (hBa:AnalyticOnNhd ℂ B (ball (x:ℂ) r0)) (hBi:InjOn B (ball (x:ℂ) r0)) (hη0:0 < η0)
 (hc:R ∩ ball (B x) η0 ⊆ B '' (ball (x:ℂ) r0 ∩ {z | 0 < z.im})) {ρ:ℝ} (hρ:0 < ρ) :
 ∃ η > 0,R ∩ ball (B x) η ⊆ B '' (ball (x:ℂ) ρ ∩ {z | 0 < z.im}):=by
 set ρ':=min ρ r0 with hρ'
 have hρ'0:0 < ρ':=lt_min hρ hr0
 have hsub:ball (x:ℂ) ρ' ⊆ ball (x:ℂ) r0:=ball_subset_ball (min_le_right _ _)
 have hn:B '' ball (x:ℂ) ρ' ∈ 𝓝 (B x):=
  (open_image isOpen_ball hBa.differentiableOn hBi isOpen_ball hsub).mem_nhds
   (mem_image_of_mem B (mem_ball_self hρ'0))
 obtain ⟨η,hη,hηs⟩:=Metric.mem_nhds_iff.1 (inter_mem hn (ball_mem_nhds _ hη0))
 refine ⟨η,hη,?_⟩
 rintro z ⟨hR,hb⟩
 obtain ⟨⟨w1,hw1,e1⟩,h2⟩:=hηs hb
 obtain ⟨w2,⟨hw2,him⟩,e2⟩:=hc ⟨hR,h2⟩
 have:w1 = w2:=hBi (hsub hw1) hw2 (e1.trans e2.symm)
 exact ⟨w1,⟨ball_subset_ball (min_le_left _ _) hw1,this ▸ him⟩,e1⟩
structure DiscMap (G:Region) where
 Φ:ℂ -> ℂ
 φ:ℝ -> ℝ
 cont:ContinuousOn Φ (closure G.R)
 bij:BijOn Φ (closure G.R) (closedBall 0 1)
 smooth:∀ z ∈ closure G.R,z ≠ G.Γ 0 -> z ≠ G.Γ 1 -> z ≠ G.Γ 2 -> ∃ (U:Set ℂ) (E:ℂ -> ℂ),
  IsOpen U ∧ z ∈ U ∧ AnalyticOnNhd ℂ E U ∧ EqOn Φ E (U ∩ closure G.R)
 φc:ContinuousOn φ (Icc 0 3)
 φm:StrictMonoOn φ (Icc 0 3)
 φ3:φ 3 = φ 0 + 2 * π
 φΦ:∀ τ ∈ Icc (0:ℝ) 3,Φ (G.Γ τ) = exp ((φ τ:ℂ) * I)
 φs:∀ τ ∈ Ioo (0:ℝ) 1 ∪ Ioo 2 3,ContDiffAt ℝ 2 φ τ ∧ 0 < deriv φ τ
theorem disc_map (G:Region):Nonempty (DiscMap G):=by
 classical
 obtain ⟨f,hf,himg,hf0'⟩:=riemann G
 set R:=G.R with hR
 have hz0:=G.hz0
 set z0:=G.z0 with hz0d
 have hfz:f z0 = 0:=hf.zero
 have hfm:∀ z ∈ R,‖f z‖ < 1:=hf.maps
 have side:∀ τ ∈ Ioo (0:ℝ) 1 ∪ Ioo 1 2 ∪ Ioo 2 3,∃ (B H:ℂ -> ℂ) (x k r:ℝ),0 < k ∧
  0 < r ∧ (∀ᶠ s:ℝ in 𝓝 x,G.Γ (τ + k * (s - x)) = B s) ∧
  AnalyticOnNhd ℂ B (ball (x:ℂ) r) ∧ InjOn B (ball (x:ℂ) r) ∧
  AnalyticOnNhd ℂ H (ball (x:ℂ) r) ∧
  (∀ z ∈ ball (x:ℂ) r,0 < z.im -> B z ∈ R ∧ H z = f (B z)) ∧
  (∀ z ∈ ball (x:ℂ) r,z.im < 0 -> B z ∉ closure R) ∧
  (∀ s:ℝ,(s:ℂ) ∈ ball (x:ℂ) r -> B s ∉ R ∧ ‖H s‖ = 1 ∧
   ∃ lam:ℝ,0 < lam ∧ deriv H s = I * lam * H s) ∧
  Tendsto f (𝓝[R] (B x)) (𝓝 (H x)):=by
  intro τ hτ
  obtain ⟨B,x,k,hc,hk,hΓ⟩:=G.chart τ hτ
  obtain ⟨r1,hr1,H,hBa1,hBi1,hHa,hup,hre⟩:=chart_ext G.opn hf.d hf.inj himg hz0 hfz hc
  obtain ⟨r0,hr0,hBa,hBi,-,-,η0,hη0,hη⟩:=hc
  obtain ⟨η1,hη1,hη1s⟩:=chart_small hr0 hBa hBi hη0 hη (lt_min hr0 hr1)
  have hBx:ContinuousAt B x:=(hBa _ (mem_ball_self hr0)).continuousAt
  obtain ⟨δ,hδ,hδs⟩:=Metric.continuousAt_iff.1 hBx η1 hη1
  set r:=min (min r0 r1) δ with hr
  have hr':0 < r:=lt_min (lt_min hr0 hr1) hδ
  have s0:ball (x:ℂ) r ⊆ ball (x:ℂ) r0:=
   ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))
  have s1:ball (x:ℂ) r ⊆ ball (x:ℂ) r1:=
   ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))
  have low:∀ z ∈ ball (x:ℂ) r,z.im < 0 -> B z ∉ closure R:=by
   intro z hz him hcl
   have hzl:z ∈ ball (x:ℂ) r ∩ {w:ℂ | w.im < 0}:=⟨hz,him⟩
   have hVo:IsOpen (B '' (ball (x:ℂ) r ∩ {w:ℂ | w.im < 0})):=
    open_image isOpen_ball hBa.differentiableOn hBi
     (isOpen_ball.inter (isOpen_lt continuous_im continuous_const))
     (inter_subset_left.trans s0)
   obtain ⟨y,⟨w,hw,e⟩,hyR⟩:=mem_closure_iff.1 hcl _ hVo (mem_image_of_mem B hzl)
   have h1:dist (B w) (B x) < η1:=
    hδs (lt_of_lt_of_le (mem_ball.1 hw.1) (min_le_right _ _))
   obtain ⟨v,⟨hv,hvim⟩,ev⟩:=hη1s ⟨e ▸ hyR,mem_ball.2 h1⟩
   have:v = w:=hBi (ball_subset_ball (min_le_left _ _) hv) (s0 hw.1) ev
   rw [this] at hvim
   exact lt_asymm hvim (show w.im < 0 from hw.2)
  have lim:Tendsto f (𝓝[R] (B x)) (𝓝 (H x)):=by
   rw [Metric.tendsto_nhdsWithin_nhds]
   intro ε hε
   have hHx:ContinuousAt H x:=(hHa _ (mem_ball_self hr1)).continuousAt
   obtain ⟨δ',hδ',hδ's⟩:=Metric.continuousAt_iff.1 hHx ε hε
   obtain ⟨η,hη,hηs⟩:=chart_small hr0 hBa hBi hη0 hη (lt_min hδ' hr1)
   refine ⟨η,hη,fun z hz hd => ?_⟩
   obtain ⟨w,⟨hw,him⟩,e⟩:=hηs ⟨hz,mem_ball.2 hd⟩
   have hw1:w ∈ ball (x:ℂ) r1:=ball_subset_ball (min_le_right _ _) hw
   rw [<-e,<-(hup w hw1 him).2]
   exact hδ's (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _))
  exact ⟨B,H,x,k,r,hk,hr',hΓ,fun z hz => hBa1 z (s1 hz),hBi1.mono s1,
   fun z hz => hHa z (s1 hz),fun z hz => hup z (s1 hz),low,fun s hs => hre s (s1 hs),lim⟩
 have corn:∀ c ∈ ({0,1,2}:Set ℝ),∃ e:ℂ,‖e‖ = 1 ∧ Tendsto f (𝓝[R] (G.Γ c)) (𝓝 e):=by
  intro c hc
  have hc3:c ∈ Icc (0:ℝ) 3:=by
   rcases hc with rfl | rfl | rfl <;> exact ⟨by norm_num,by norm_num⟩
  obtain ⟨C,hq,hw⟩:=G.corner c hc
  have hwR:C.wedge ⊆ R:=fun z hz => by rw [<-hw] at hz; exact hz.1
  have hqR:C.q ∉ R:=by rw [hq]; exact G.notin c hc3
  obtain ⟨e,he,ht⟩:=corner_limit G.opn hf.d hf.inj himg hz0 hfz C (A:=id) (ρ:=C.r)
   C.hr le_rfl (fun z _ => analyticAt_id) injective_id.injOn
   (fun z hz => hwR hz.1) hqR (fun x hx φ hφ h => by
    have h1:C.pt x φ ∈ R ∩ ball C.q C.r:=by
     refine ⟨h,?_⟩
     rw [mem_ball,dist_eq_norm,C.norm_pt hx.1.le]; exact hx.2
    rw [hw] at h1
    exact C.lateral_notMem hx hφ h1)
  refine ⟨e,he,?_⟩
  have:𝓝[R] C.q = 𝓝[C.wedge] C.q:=by
   rw [<-hw,nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ C.hr))]
  rw [<-hq,this]; exact ht
 have bdry:∀ τ ∈ Icc (0:ℝ) 3,∃ e:ℂ,‖e‖ = 1 ∧ Tendsto f (𝓝[R] (G.Γ τ)) (𝓝 e):=by
  intro τ hτ
  by_cases h:τ ∈ Ioo (0:ℝ) 1 ∪ Ioo 1 2 ∪ Ioo 2 3
  · obtain ⟨B,H,x,k,r,hk,hr,hΓ,-,-,-,-,-,hre,lim⟩:=side τ h
    have e:G.Γ τ = B x:=by
     have:=hΓ.self_of_nhds
     rwa [sub_self,mul_zero,add_zero] at this
    exact ⟨H x,(hre x (mem_ball_self hr)).2.1,e ▸ lim⟩
  have h3:τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3:=by
   simp only [mem_union,mem_Ioo,not_or,not_and,not_lt] at h
   obtain ⟨⟨a,b⟩,c⟩:=h
   rcases eq_or_lt_of_le hτ.1 with h0 | h0
   · exact Or.inl h0.symm
   rcases eq_or_lt_of_le (a h0) with h1 | h1
   · exact Or.inr (Or.inl h1.symm)
   rcases eq_or_lt_of_le (b h1) with h2 | h2
   · exact Or.inr (Or.inr (Or.inl h2.symm))
   exact Or.inr (Or.inr (Or.inr (le_antisymm hτ.2 (c h2))))
  rcases h3 with rfl | rfl | rfl | rfl
  · exact corn 0 (by simp)
  · exact corn 1 (by simp)
  · exact corn 2 (by simp)
  · rw [<-G.loop]; exact corn 0 (by simp)
 have clos:∀ z ∈ closure R,z ∈ R ∨ ∃ τ ∈ Icc (0:ℝ) 3,G.Γ τ = z:=by
  intro z hz
  rw [G.cl] at hz
  rcases hz with h | ⟨τ,hτ,e⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ,hτ,e⟩
 set Φ:=extendFrom R f with hΦ
 have ex:∀ z ∈ closure R,∃ l,Tendsto f (𝓝[R] z) (𝓝 l):=by
  intro z hz
  rcases clos z hz with h | ⟨τ,hτ,rfl⟩
  · exact ⟨f z,(hf.d.differentiableAt (G.opn.mem_nhds h)).continuousAt.continuousWithinAt⟩
  · obtain ⟨e,-,h⟩:=bdry τ hτ
    exact ⟨e,h⟩
 have Φc:ContinuousOn Φ (closure R):=continuousOn_extendFrom Subset.rfl ex
 have Φf:∀ z ∈ R,Φ z = f z:=fun z hz => extendFrom_eq (subset_closure hz)
  (hf.d.differentiableAt (G.opn.mem_nhds hz)).continuousAt.continuousWithinAt
 have Γcl:∀ τ ∈ Icc (0:ℝ) 3,G.Γ τ ∈ closure R:=fun τ hτ => by
  rw [G.cl]; exact Or.inr ⟨τ,hτ,rfl⟩
 have Φ1:∀ τ ∈ Icc (0:ℝ) 3,‖Φ (G.Γ τ)‖ = 1:=by
  intro τ hτ
  obtain ⟨e,he,h⟩:=bdry τ hτ
  have:Φ (G.Γ τ) = e:=extendFrom_eq (Γcl τ hτ) h
  rw [this,he]
 have onChart:∀ (B H:ℂ -> ℂ) (x r:ℝ),AnalyticOnNhd ℂ B (ball (x:ℂ) r) →
  AnalyticOnNhd ℂ H (ball (x:ℂ) r) →
  (∀ z ∈ ball (x:ℂ) r,0 < z.im -> B z ∈ R ∧ H z = f (B z)) →
  ∀ w ∈ ball (x:ℂ) r,0 ≤ w.im -> B w ∈ closure R ∧ Φ (B w) = H w:=by
  intro B H x r hBa hHa hup w hw him
  rcases eq_or_lt_of_le him with h | h
  swap
  · obtain ⟨h1,h2⟩:=hup w hw h
    exact ⟨subset_closure h1,(Φf _ h1).trans h2.symm⟩
  set p:ℝ -> ℂ:=fun t => w + t * I with hp
  have hp0:p 0 = w:=by simp [hp]
  have hpt:Tendsto p (𝓝[>] 0) (𝓝 w):=by
   have:Continuous p:=by rw [hp]; fun_prop
   exact hp0 ▸ (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev:∀ᶠ t in 𝓝[>] (0:ℝ),p t ∈ ball (x:ℂ) r ∧ 0 < (p t).im:=by
   refine (hpt.eventually (isOpen_ball.mem_nhds hw)).and ?_
   filter_upwards [self_mem_nhdsWithin] with t ht
   simp only [hp,add_im,<-h,zero_add,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,
    mul_zero,add_zero]
   exact ht
  have hB:Tendsto (fun t => B (p t)) (𝓝[>] 0) (𝓝 (B w)):=
   (hBa w hw).continuousAt.tendsto.comp hpt
  have hBR:∀ᶠ t in 𝓝[>] (0:ℝ),B (p t) ∈ R:=hev.mono fun t ht => (hup _ ht.1 ht.2).1
  have hcl:B w ∈ closure R:=mem_closure_of_tendsto hB hBR
  refine ⟨hcl,?_⟩
  have h1:Tendsto (fun t => Φ (B (p t))) (𝓝[>] 0) (𝓝 (Φ (B w))):=by
   refine (Φc _ hcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hB,?_⟩)
   exact hBR.mono fun t ht => subset_closure ht
  have h2:Tendsto (fun t => Φ (B (p t))) (𝓝[>] 0) (𝓝 (H w)):=by
   refine Tendsto.congr' ?_ ((hHa w hw).continuousAt.tendsto.comp hpt)
   filter_upwards [hev] with t ht
   obtain ⟨a,b⟩:=hup _ ht.1 ht.2
   exact b.trans (Φf _ a).symm
  exact tendsto_nhds_unique h1 h2
 have smooth:∀ z ∈ closure R,z ≠ G.Γ 0 -> z ≠ G.Γ 1 -> z ≠ G.Γ 2 →
  ∃ (U:Set ℂ) (E:ℂ -> ℂ),IsOpen U ∧ z ∈ U ∧ AnalyticOnNhd ℂ E U ∧
   EqOn Φ E (U ∩ closure R):=by
  intro z hz n0 n1 n2
  rcases clos z hz with h | ⟨τ,hτ,rfl⟩
  · exact ⟨R,f,G.opn,h,hf.d.analyticOnNhd G.opn,fun w hw => Φf w hw.1⟩
  have h:τ ∈ Ioo (0:ℝ) 1 ∪ Ioo 1 2 ∪ Ioo 2 3:=by
   have t0:τ ≠ 0:=fun h => n0 (by rw [h])
   have t1:τ ≠ 1:=fun h => n1 (by rw [h])
   have t2:τ ≠ 2:=fun h => n2 (by rw [h])
   have t3:τ ≠ 3:=fun h => n0 (by rw [h,<-G.loop])
   have a:=lt_of_le_of_ne hτ.1 t0.symm
   have b:=lt_of_le_of_ne hτ.2 t3
   rcases lt_or_gt_of_ne t1 with c | c
   · exact Or.inl (Or.inl ⟨a,c⟩)
   rcases lt_or_gt_of_ne t2 with d | d
   · exact Or.inl (Or.inr ⟨c,d⟩)
   exact Or.inr ⟨d,b⟩
  obtain ⟨B,H,x,k,r,hk,hr,hΓ,hBa,hBi,hHa,hup,low,-,-⟩:=side τ h
  have e:G.Γ τ = B x:=by
   have:=hΓ.self_of_nhds
   rwa [sub_self,mul_zero,add_zero] at this
  have hinv:=inv_holo isOpen_ball (convex_ball (x:ℂ) r).isPreconnected hBa hBi
  have hVo:=open_image isOpen_ball hBa.differentiableOn hBi isOpen_ball Subset.rfl
  refine ⟨B '' ball (x:ℂ) r,H ∘ invFunOn B (ball (x:ℂ) r),hVo,
   e ▸ mem_image_of_mem B (mem_ball_self hr),fun w hw => ?_,?_⟩
  · exact AnalyticAt.comp (g:=H) (f:=invFunOn B (ball (x:ℂ) r))
     (hHa _ (invFunOn_mem hw)) (hinv w hw)
  rintro w ⟨⟨v,hv,rfl⟩,hcl⟩
  have him:0 ≤ v.im:=by
   by_contra h
   push Not at h
   exact low v hv h hcl
  rw [comp_apply,hBi.leftInvOn_invFunOn hv]
  exact (onChart B H x r hBa hHa hup v hv him).2
 set h:ℝ -> ℂ:=fun τ => Φ (G.Γ τ) with hh
 have hc:ContinuousOn h (Icc 0 3):=Φc.comp G.cont Γcl
 have h0:∀ τ ∈ Icc (0:ℝ) 3,h τ ≠ 0:=fun τ hτ e => by
  have:=Φ1 τ hτ
  rw [hh] at e
  simp only at e
  rw [e,norm_zero] at this
  exact zero_ne_one this
 obtain ⟨v,l,hl,hel,-⟩:=Inc.exists (by norm_num:(0:ℝ) ≤ 3) hc h0
 set φ:ℝ -> ℝ:=fun τ => (l τ).im with hφ
 have φc:ContinuousOn φ (Icc 0 3):=continuous_im.comp_continuousOn hl
 have φΦ:∀ τ ∈ Icc (0:ℝ) 3,h τ = exp ((φ τ:ℂ) * I):=by
  intro τ hτ
  have h1:=Φ1 τ hτ
  change ‖h τ‖ = 1 at h1
  rw [<-hel τ hτ] at h1 ⊢
  rw [norm_exp,Real.exp_eq_one_iff] at h1
  congr 1
  apply Complex.ext <;> simp [hφ,h1]
 have loc:∀ τ ∈ Ioo (0:ℝ) 1 ∪ Ioo 1 2 ∪ Ioo 2 3,ContDiffAt ℝ 2 φ τ ∧ 0 < deriv φ τ:=by
  intro τ hτ
  obtain ⟨B,H,x,k,r,hk,hr,hΓ,hBa,hBi,hHa,hup,-,hre,-⟩:=side τ hτ
  have hτI:τ ∈ Ioo (0:ℝ) 3:=by
   rcases hτ with (h | h) | h
   exacts [⟨h.1,by linarith [h.2]⟩,⟨by linarith [h.1],by linarith [h.2]⟩,
    ⟨by linarith [h.1],h.2⟩]
  set m:ℝ -> ℝ:=fun t => x + (t - τ)/k with hm
  have hm0:m τ = x:=by simp [hm]
  have hmc:ContDiffAt ℝ 2 m τ:=by rw [hm]; fun_prop
  have hmd:HasDerivAt m (1/k) τ:=
   (((hasDerivAt_id τ).sub_const τ).div_const k).const_add x
  have hx0:(x:ℂ) ∈ ball (x:ℂ) r:=mem_ball_self hr
  have hHx0:H x ≠ 0:=fun e => by
   have:=(hre x hx0).2.1
   rw [e,norm_zero] at this; exact zero_ne_one this
  have hball:∀ᶠ s:ℝ in 𝓝 x,(s:ℂ) ∈ ball (x:ℂ) r:=
   continuous_ofReal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have hHm:∀ᶠ t in 𝓝 τ,h t = H (m t):=by
   have h1:Tendsto m (𝓝 τ) (𝓝 x):=hm0 ▸ hmc.continuousAt
   filter_upwards [h1.eventually (hΓ.and hball)] with t ⟨ht,hb⟩
   have e:τ + k * (m t - x) = t:=by
    simp only [hm]; field_simp; ring
   rw [e] at ht
   rw [hh]; simp only [ht]
   exact (onChart B H x r hBa hHa hup _ hb (by simp)).2
  set L:ℝ -> ℂ:=fun s => log (H s / H x) with hL
  have hLa:ContDiffAt ℝ 2 L x:=by
   have h1:AnalyticAt ℂ (fun z => log (H z / H x)) x:=by
    refine AnalyticAt.clog ((hHa _ hx0).div analyticAt_const hHx0) ?_
    rw [div_self hHx0]; exact one_mem_slitPlane
   exact (h1.contDiffAt.restrict_scalars ℝ).comp x ofRealCLM.contDiff.contDiffAt
  set ψ:ℝ -> ℝ:=fun t => φ τ + (L (m t)).im with hψ
  have hψc:ContDiffAt ℝ 2 ψ τ:=by
   have h1:ContDiffAt ℝ 2 (fun t => L (m t)) τ:=
    ContDiffAt.comp τ (g:=L) (f:=m) (hm0.symm ▸ hLa) hmc
   have h2:ContDiffAt ℝ 2 (fun t => (L (m t)).im) τ:=
    imCLM.contDiff.contDiffAt.comp τ h1
   exact contDiffAt_const.add h2
  have eq:φ =ᶠ[𝓝 τ] ψ:=by
   have hcont:ContinuousAt φ τ:=φc.continuousAt (Icc_mem_nhds hτI.1 hτI.2)
   have h1:∀ᶠ t in 𝓝 τ,φ t - φ τ ∈ Ioo (-π) π:=by
    refine (hcont.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
    change φ τ - φ τ ∈ Ioo (-π) π
    rw [sub_self]; exact ⟨neg_lt_zero.2 Real.pi_pos,Real.pi_pos⟩
   filter_upwards [h1,hHm,Icc_mem_nhds hτI.1 hτI.2] with t ht hHt htI
   have hHτ:h τ = H x:=by rw [hHm.self_of_nhds,hm0]
   have e:H (m t) / H x = exp (((φ t - φ τ:ℝ):ℂ) * I):=by
    rw [<-hHt,<-hHτ,φΦ t htI,φΦ τ (Ioo_subset_Icc_self hτI),<-exp_sub]
    congr 1; push_cast; ring
   have:L (m t) = ((φ t - φ τ:ℝ):ℂ) * I:=by
    rw [hL]; simp only
    rw [e,log_exp]
    · simpa using ht.1
    · simpa using ht.2.le
   rw [hψ]; simp only [this]
   simp
  refine ⟨hψc.congr_of_eventuallyEq eq,?_⟩
  obtain ⟨-,-,lam,hlam,hd⟩:=hre x hx0
  have hHd:HasDerivAt (fun s:ℝ => H s) (I * lam * H x) x:=by
   rw [<-hd]
   exact ((hHa _ hx0).differentiableAt.hasDerivAt).comp_ofReal
  have hLd:HasDerivAt L (I * lam) x:=by
   have h1:=(hHd.div_const (H x)).clog_real (by
    rw [div_self hHx0]; exact one_mem_slitPlane)
   refine h1.congr_deriv ?_
   rw [div_self hHx0,div_one,mul_div_cancel_right₀ _ hHx0]
  have hψd:HasDerivAt ψ (lam/k) τ:=by
   have h1:HasDerivAt (L ∘ m) ((1/k) • (I * lam)) τ:=
    HasDerivAt.scomp τ (hm0.symm ▸ hLd) hmd
   have h2:=(imCLM.hasFDerivAt.comp_hasDerivAt τ h1).const_add (φ τ)
   refine h2.congr_deriv ?_
   simp; ring
  rw [eq.deriv_eq,hψd.deriv]
  exact div_pos hlam hk
 have mono1:∀ a b:ℝ,0 ≤ a -> b ≤ 3 -> Ioo a b ⊆ Ioo (0:ℝ) 1 ∪ Ioo 1 2 ∪ Ioo 2 3 →
  StrictMonoOn φ (Icc a b):=by
  intro a b ha hb hs
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (φc.mono (Icc_subset_Icc ha hb))
   (fun t ht => ?_)
  rw [interior_Icc] at ht
  exact (loc t (hs ht)).2
 have m1:=mono1 0 1 le_rfl (by norm_num) (fun t ht => Or.inl (Or.inl ht))
 have m2:=mono1 1 2 (by norm_num) (by norm_num) (fun t ht => Or.inl (Or.inr ht))
 have m3:=mono1 2 3 (by norm_num) le_rfl (fun t ht => Or.inr ht)
 have φm:StrictMonoOn φ (Icc 0 3):=by
  have m12:=StrictMonoOn.union m1 m2 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at m12
  have m:=StrictMonoOn.union m12 m3 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at m
 have Φz:Φ z0 = 0:=(Φf z0 hz0).trans hfz
 have hzcl:closure R ∈ 𝓝 z0:=mem_of_superset (G.opn.mem_nhds hz0) subset_closure
 have Φev:Φ =ᶠ[𝓝 z0] f:=eventually_of_mem (G.opn.mem_nhds hz0) Φf
 set K:ℂ -> ℂ:=dslope Φ z0 with hK
 have Kc:ContinuousOn K (closure R):=(continuousOn_dslope hzcl).2
  ⟨Φc,(hf.d.differentiableAt (G.opn.mem_nhds hz0)).congr_of_eventuallyEq Φev⟩
 have ΦK:∀ z,Φ z = (z - z0) * K z:=by
  intro z
  have:=sub_smul_dslope Φ z0 z
  rw [Φz,sub_zero,smul_eq_mul] at this
  exact this.symm
 have K0:∀ z ∈ closure R,K z ≠ 0:=by
  intro z hz e
  by_cases hzz:z = z0
  · rw [hK,hzz,dslope_same,Φev.deriv_eq] at e
    exact hf0' e
  have h1:Φ z = 0:=by rw [ΦK,e,mul_zero]
  rcases clos z hz with h | ⟨τ,hτ,rfl⟩
  · rw [Φf z h,<-hfz] at h1
    exact hzz (hf.inj h hz0 h1)
  · have:=Φ1 τ hτ
    rw [h1,norm_zero] at this
    exact zero_ne_one this
 have φ3:φ 3 = φ 0 + 2 * π:=by
  obtain ⟨m,hm,hem⟩:=G.logc K Kc K0
  have h1:Inc (fun τ => K (G.Γ τ)) 0 3 (m (G.Γ 3) - m (G.Γ 0)):=
   (Inc.of_exp (hm.comp G.cont Γcl)).congr (fun t ht => hem _ (Γcl t ht))
  rw [<-G.loop,sub_self] at h1
  have h2:=(G.wind.mul h1).congr (g:=h) (fun t _ => (ΦK (G.Γ t)).symm)
  have h3:Inc h 0 3 ((φ 3:ℂ) * I - (φ 0:ℂ) * I):=by
   have hg:ContinuousOn (fun τ => (φ τ:ℂ) * I) (Icc 0 3):=
    (continuous_ofReal.comp_continuousOn φc).mul continuousOn_const
   exact (Inc.of_exp hg).congr (fun t ht => (φΦ t ht).symm)
  have h4:=Inc.unique (by norm_num) h3 h2
  rw [add_zero] at h4
  have h5:=congrArg Complex.im h4
  simp at h5
  linarith
 have boundary_of:∀ z ∈ closure R,z ∉ R -> ∃ τ ∈ Ico (0:ℝ) 3,G.Γ τ = z:=by
  intro z hz hn
  obtain ⟨τ,hτ,e⟩:=(clos z hz).resolve_left hn
  rcases lt_or_eq_of_le hτ.2 with h | h
  · exact ⟨τ,⟨hτ.1,h⟩,e⟩
  · exact ⟨0,⟨le_rfl,by norm_num⟩,by rw [G.loop,<-h]; exact e⟩
 have inj:InjOn Φ (closure R):=by
  intro a ha b hb e
  have nb:∀ z ∈ closure R,z ∈ R ↔ ‖Φ z‖ < 1:=by
   intro z hz
   constructor
   · intro h; rw [Φf z h]; exact hfm z h
   · intro h
     by_contra hn
     obtain ⟨τ,hτ,rfl⟩:=boundary_of z hz hn
     rw [Φ1 τ (Ico_subset_Icc_self hτ)] at h
     exact lt_irrefl _ h
  by_cases haR:a ∈ R
  · have hbR:b ∈ R:=(nb b hb).2 (e ▸ (nb a ha).1 haR)
    exact hf.inj haR hbR (by rw [<-Φf a haR,<-Φf b hbR,e])
  have hbR:b ∉ R:=fun h => haR ((nb a ha).2 (e ▸ (nb b hb).1 h))
  obtain ⟨s,hs,rfl⟩:=boundary_of a ha haR
  obtain ⟨t,ht,rfl⟩:=boundary_of b hb hbR
  have hs':=Ico_subset_Icc_self hs
  have ht':=Ico_subset_Icc_self ht
  change h s = h t at e
  rw [φΦ s hs',φΦ t ht'] at e
  obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.1 e
  have hn':φ s = φ t + n * (2*π):=by
   have:=congrArg Complex.im hn
   simpa using this
  have rng:∀ u ∈ Ico (0:ℝ) 3,φ u ∈ Ico (φ 0) (φ 0 + 2*π):=by
   intro u hu
   have z3:(3:ℝ) ∈ Icc (0:ℝ) 3:=⟨by norm_num,le_rfl⟩
   have z0':(0:ℝ) ∈ Icc (0:ℝ) 3:=⟨le_rfl,by norm_num⟩
   refine ⟨(φm.le_iff_le z0' (Ico_subset_Icc_self hu)).2 hu.1,?_⟩
   rw [<-φ3]; exact φm (Ico_subset_Icc_self hu) z3 hu.2
  have h1:=rng s hs
  have h2:=rng t ht
  have h3:|(n:ℝ) * (2*π)| < 2*π:=by
   rw [abs_lt]; exact ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  rw [abs_mul,abs_of_pos Real.two_pi_pos] at h3
  have h4:|(n:ℝ)| < 1:=by
   by_contra hc; push Not at hc
   have:=mul_le_mul_of_nonneg_right hc Real.two_pi_pos.le; linarith
  have h5:n = 0:=Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5,Int.cast_zero,zero_mul,add_zero] at hn'
  rw [φm.injOn hs' ht' hn']
 have maps:MapsTo Φ (closure R) (closedBall 0 1):=by
  intro z hz
  rw [mem_closedBall_zero_iff]
  rcases clos z hz with h | ⟨τ,hτ,rfl⟩
  · rw [Φf z h]; exact (hfm z h).le
  · exact (Φ1 τ hτ).le
 have surj:SurjOn Φ (closure R) (closedBall 0 1):=by
  have hcpt:IsCompact (closure R):=by
   refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure ?_
   exact closure_minimal (G.sub.trans ball_subset_closedBall) isClosed_closedBall
  have h1:ball (0:ℂ) 1 ⊆ Φ '' closure R:=by
   rw [<-himg]
   rintro w ⟨z,hz,rfl⟩
   exact ⟨z,subset_closure hz,Φf z hz⟩
  have h2:=closure_minimal h1 (hcpt.image_of_continuousOn Φc).isClosed
  rwa [closure_ball _ one_ne_zero] at h2
 exact ⟨⟨Φ,φ,Φc,⟨maps,inj,surj⟩,smooth,φc,φm,φ3,φΦ,fun τ hτ => by
  rcases hτ with h | h
  exacts [loc τ (Or.inl (Or.inl h)),loc τ (Or.inr h)]⟩⟩
end PZ
namespace PZ
open Set Metric Filter Function MeasureTheory
open scoped Topology Real
noncomputable def prim (f:ℝ -> ℝ) (s:ℝ):ℝ:=∫ u in (0:ℝ)..s,f u
lemma prim_zero_of {f:ℝ -> ℝ} (h0:∀ s ≤ 0,f s = 0) {s:ℝ} (hs:s ≤ 0):prim f s = 0:=by
 unfold prim
 rw [intervalIntegral.integral_congr (g:=fun _ => 0),intervalIntegral.integral_zero]
 intro u hu
 rw [uIcc_of_ge hs] at hu
 exact h0 u hu.2
lemma prim_bounds {f:ℝ -> ℝ} (hf:Monotone f) (h0:∀ s ≤ 0,f s = 0) {s:ℝ} (hs:0 ≤ s) :
 0 ≤ prim f s ∧ prim f s ≤ s * f s:=by
 have nn:∀ u,0 ≤ f u:=fun u => by
  rcases le_total u 0 with h | h
  · rw [h0 u h]
  · have:=hf h; rwa [h0 0 le_rfl] at this
 refine ⟨intervalIntegral.integral_nonneg hs (fun u _ => nn u),?_⟩
 have h:=intervalIntegral.integral_mono_on hs (μ:=volume) hf.intervalIntegrable
  (intervalIntegrable_const (c:=f s)) (fun u hu => hf hu.2)
 rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
lemma prim_pos {f:ℝ -> ℝ} (hf:Monotone f) (hp:∀ s,0 < s -> 0 < f s) {s:ℝ} (hs:0 < s) :
 0 < prim f s:=
 intervalIntegral.intervalIntegral_pos_of_pos_on hf.intervalIntegrable
  (fun u hu => hp u hu.1) hs
lemma prim_mono {f:ℝ -> ℝ} (hf:Monotone f) (h0:∀ s ≤ 0,f s = 0):Monotone (prim f):=by
 have nn:∀ u,0 ≤ f u:=fun u => by
  rcases le_total u 0 with h | h
  · rw [h0 u h]
  · have:=hf h; rwa [h0 0 le_rfl] at this
 intro a b hab
 unfold prim
 rw [<-intervalIntegral.integral_add_adjacent_intervals (b:=a) (c:=b) hf.intervalIntegrable
  hf.intervalIntegrable]
 exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab (fun u _ => nn u))
lemma prim_cont {f:ℝ -> ℝ} (hf:Monotone f):Continuous (prim f):=
 intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
lemma prim_deriv {f:ℝ -> ℝ} (hf:Continuous f) (s:ℝ):HasDerivAt (prim f) (f s) s:=
 intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
  (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
lemma flat_ex {k:ℝ -> ℝ} (hk:Monotone k) (h0:∀ s ≤ 0,k s = 0) (hp:∀ s,0 < s -> 0 < k s)
 (h1:∀ s,k s ≤ 1):∃ h h' h'':ℝ -> ℝ,(∀ s,HasDerivAt h (h' s) s) ∧
  (∀ s,HasDerivAt h' (h'' s) s) ∧ Continuous h'' ∧ (∀ s ≤ 0,h s = 0 ∧ h' s = 0 ∧ h'' s = 0) ∧
  (∀ s,0 < s -> s ≤ 1 -> 0 < h s ∧ 0 < h' s ∧ h s ≤ k s ∧ h' s ≤ k s ∧ 0 ≤ h'' s ∧
   h'' s ≤ k s) ∧ Monotone h:=by
 set a:=prim k with ha
 set b:=prim a with hb
 set c:=prim b with hc
 have am:Monotone a:=prim_mono hk h0
 have a0:∀ s ≤ 0,a s = 0:=fun s hs => prim_zero_of h0 hs
 have ap:∀ s,0 < s -> 0 < a s:=fun s hs => prim_pos hk hp hs
 have ac:Continuous a:=prim_cont hk
 have bm:Monotone b:=prim_mono am a0
 have b0:∀ s ≤ 0,b s = 0:=fun s hs => prim_zero_of a0 hs
 have bp:∀ s,0 < s -> 0 < b s:=fun s hs => prim_pos am ap hs
 have bc:Continuous b:=prim_cont am
 refine ⟨c,b,a,prim_deriv bc,prim_deriv ac,ac,
  fun s hs => ⟨prim_zero_of b0 hs,b0 s hs,a0 s hs⟩,fun s hs hs1 => ?_,prim_mono bm b0⟩
 have e1:=prim_bounds hk h0 hs.le
 have e2:=prim_bounds am a0 hs.le
 have e3:=prim_bounds bm b0 hs.le
 have A:a s ≤ k s:=le_trans e1.2 (mul_le_of_le_one_left (le_trans e1.1 (le_trans e1.2
  (le_of_eq rfl)) |> fun _ => by
   rcases le_total s 0 with h | h
   · rw [h0 s h]
   · exact (hp s hs).le) hs1)
 have B:b s ≤ k s:=le_trans e2.2 (le_trans (mul_le_of_le_one_left (ap s hs).le hs1) A)
 have C:c s ≤ k s:=le_trans e3.2 (le_trans (mul_le_of_le_one_left (bp s hs).le hs1) B)
 exact ⟨prim_pos bm bp hs,bp s hs,C,B,(ap s hs).le,A⟩
lemma bump_ex {M:ℝ -> ℝ} (hM:ContinuousOn M (Ioo 0 1)) (hp:∀ t ∈ Ioo (0:ℝ) 1,0 < M t)
 (h1:∀ t ∈ Ioo (0:ℝ) 1,M t ≤ 1):∃ ν ν':ℝ -> ℝ,Continuous ν ∧ Continuous ν' ∧
  (∀ t,HasDerivAt ν (ν' t) t) ∧ (∀ t ∈ Ioo (0:ℝ) 1,0 < ν t ∧ ν t ≤ M t ∧ |ν' t| ≤ M t) ∧
  (∀ t,t ∉ Ioo (0:ℝ) 1 -> ν t = 0):=by
 classical
 set J:ℝ -> Set ℝ:=fun s => Icc (min s (1/2)) (1 - min s (1/2)) with hJ
 have Jsub:∀ s,0 < s -> J s ⊆ Ioo 0 1:=by
  intro s hs t ht
  have h:0 < min s (1/2):=lt_min hs (by norm_num)
  exact ⟨lt_of_lt_of_le h ht.1,lt_of_le_of_lt ht.2 (by linarith)⟩
 have Jne:∀ s,(J s).Nonempty:=fun s =>
  ⟨1/2,min_le_right _ _,by have:=min_le_right s (1/2:ℝ); linarith⟩
 set k:ℝ -> ℝ:=fun s => if s ≤ 0 then 0 else sInf (M '' J s) with hk
 have attain:∀ s,0 < s -> ∃ t ∈ J s,k s = M t ∧ ∀ u ∈ J s,M t ≤ M u:=by
  intro s hs
  obtain ⟨t,ht,hmin⟩:=isCompact_Icc.exists_isMinOn (Jne s) (hM.mono (Jsub s hs))
  refine ⟨t,ht,?_,fun u hu => hmin hu⟩
  simp only [hk,if_neg (not_le.2 hs)]
  exact IsLeast.csInf_eq ⟨mem_image_of_mem M ht,by
   rintro y ⟨u,hu,rfl⟩; exact hmin hu⟩
 have kp:∀ s,0 < s -> 0 < k s:=by
  intro s hs
  obtain ⟨t,ht,e,-⟩:=attain s hs
  rw [e]; exact hp t (Jsub s hs ht)
 have knn:∀ s,0 ≤ k s:=by
  intro s
  rcases le_or_gt s 0 with h | h
  · simp [hk,h]
  · exact (kp s h).le
 have k1:∀ s,k s ≤ 1:=by
  intro s
  rcases le_or_gt s 0 with h | h
  · simp [hk,h]
  obtain ⟨t,ht,e,-⟩:=attain s h
  rw [e]; exact h1 t (Jsub s h ht)
 have km:Monotone k:=by
  intro a b hab
  rcases le_or_gt a 0 with h | h
  · have:k a = 0:=by simp [hk,h]
    rw [this]; exact knn b
  have hb:0 < b:=lt_of_lt_of_le h hab
  obtain ⟨t,ht,e,hmin⟩:=attain a h
  obtain ⟨u,hu,e',-⟩:=attain b hb
  have hmono:min a (1/2) ≤ min b (1/2):=min_le_min_right _ hab
  have:u ∈ J a:=⟨le_trans hmono hu.1,le_trans hu.2 (by linarith)⟩
  rw [e,e']; exact hmin u this
 have kM:∀ t ∈ Ioo (0:ℝ) 1,k (min t (1-t)) ≤ M t:=by
  intro t ht
  have hs:0 < min t (1-t):=lt_min ht.1 (by linarith [ht.2])
  obtain ⟨u,hu,e,hmin⟩:=attain _ hs
  have hle:min (min t (1-t)) (1/2) ≤ min t (1-t):=min_le_left _ _
  rw [e]
  exact hmin t ⟨le_trans hle (min_le_left _ _),by
   have:=le_trans hle (min_le_right t (1-t)); linarith⟩
 have k0:∀ s ≤ 0,k s = 0:=fun s hs => by simp [hk,hs]
 set a:=prim k with ha
 set b:=prim a with hb
 have am:Monotone a:=prim_mono km k0
 have a0:∀ s ≤ 0,a s = 0:=fun s hs => prim_zero_of k0 hs
 have ap:∀ s,0 < s -> 0 < a s:=fun s hs => prim_pos km kp hs
 have ac:Continuous a:=prim_cont km
 have bm:Monotone b:=prim_mono am a0
 have bp:∀ s,0 < s -> 0 < b s:=fun s hs => prim_pos am ap hs
 have bc:Continuous b:=prim_cont am
 have bnd:∀ s ∈ Ioc (0:ℝ) 1,a s ≤ k s ∧ b s ≤ k s ∧ a s ≤ 1 ∧ b s ≤ 1:=by
  intro s hs
  have e1:=prim_bounds km k0 hs.1.le
  have e2:=prim_bounds am a0 hs.1.le
  have A:a s ≤ k s:=le_trans e1.2 (mul_le_of_le_one_left (knn s) hs.2)
  have B:b s ≤ k s:=le_trans e2.2 (le_trans (mul_le_of_le_one_left (ap s hs.1).le hs.2) A)
  exact ⟨A,B,le_trans A (k1 s),le_trans B (k1 s)⟩
 set ν:ℝ -> ℝ:=fun t => b t * b (1-t) with hν
 set ν':ℝ -> ℝ:=fun t => a t * b (1-t) - b t * a (1-t) with hν'
 refine ⟨ν,ν',bc.mul (bc.comp (continuous_const.sub continuous_id)),
  (ac.mul (bc.comp (continuous_const.sub continuous_id))).sub
   (bc.mul (ac.comp (continuous_const.sub continuous_id))),fun t => ?_,fun t ht => ?_,
  fun t ht => ?_⟩
 · have h1':=prim_deriv ac t
   have h2:HasDerivAt (fun t => b (1-t)) (a (1-t) * (-1)) t:=
    (prim_deriv ac (1-t)).comp t ((hasDerivAt_id t).const_sub 1)
   refine (h1'.mul h2).congr_deriv ?_
   simp only [hν',<-hb]; ring
 have ht1:t ∈ Ioc (0:ℝ) 1:=⟨ht.1,ht.2.le⟩
 have ht2:1 - t ∈ Ioc (0:ℝ) 1:=⟨by linarith [ht.2],by linarith [ht.1]⟩
 obtain ⟨A1,B1,a1,b1⟩:=bnd t ht1
 obtain ⟨A2,B2,a2,b2⟩:=bnd _ ht2
 have p1:=bp t ht.1
 have p2:=bp _ ht2.1
 have q1:=ap t ht.1
 have q2:=ap _ ht2.1
 refine ⟨mul_pos p1 p2,?_⟩
 have small:k (min t (1-t)) ≤ M t:=kM t ht
 have P:∀ x y:ℝ,0 ≤ x -> 0 ≤ y -> x ≤ 1 -> y ≤ 1 -> (x ≤ k t ∨ True) →
  (min t (1-t) = t -> x ≤ k t) -> (min t (1-t) = 1-t -> y ≤ k (1-t)) -> x * y ≤ M t:=by
  intro x y x0 y0 x1 y1 _ hx hy
  refine le_trans ?_ small
  rcases le_total t (1-t) with h | h
  · rw [min_eq_left h]
    exact le_trans (mul_le_of_le_one_right x0 y1) (hx (min_eq_left h))
  · rw [min_eq_right h]
    exact le_trans (mul_le_of_le_one_left y0 x1) (hy (min_eq_right h))
 refine ⟨P _ _ p1.le p2.le b1 b2 (Or.inr trivial) (fun _ => B1) (fun _ => B2),?_⟩
 have m1:=P _ _ q1.le p2.le a1 b2 (Or.inr trivial) (fun _ => A1) (fun _ => B2)
 have m2:=P _ _ p1.le q2.le b1 a2 (Or.inr trivial) (fun _ => B1) (fun _ => A2)
 have n1:=mul_nonneg q1.le p2.le
 have n2:=mul_nonneg p1.le q2.le
 simp only [hν']
 rw [abs_le]; exact ⟨by linarith,by linarith⟩
 · simp only [hν]
   rcases le_or_gt t 0 with h | h
   · have e:b t = 0:=prim_zero_of a0 h
     rw [e,zero_mul]
   · have:1 ≤ t:=not_lt.1 fun c => ht ⟨h,c⟩
     have e:b (1 - t) = 0:=prim_zero_of a0 (show 1 - t ≤ 0 by linarith)
     rw [e,mul_zero]
end PZ
namespace PZ
open Set Metric Filter Function
open scoped Topology Real
section Flat
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
 [NormedSpace ℝ F]
lemma fderiv_zero_of_tendsto {S:Set E} (hS:Convex ℝ S) {p:E} (hp:p ∈ S) {r:ℝ}
 (hr:0 < r) {f:E -> F} {f':E -> E →L[ℝ] F}
 (hf:∀ z ∈ S ∩ ball p r,z ≠ p -> HasFDerivWithinAt f (f' z) (S ∩ ball p r) z)
 (hc:ContinuousWithinAt f (S ∩ ball p r) p)
 (ht:Tendsto f' (𝓝[(S ∩ ball p r) \ {p}] p) (𝓝 0)) :
 HasFDerivWithinAt f (0:E →L[ℝ] F) (S ∩ ball p r) p:=by
 set U:=S ∩ ball p r with hU
 have hUc:Convex ℝ U:=hS.inter (convex_ball p r)
 have pU:p ∈ U:=⟨hp,mem_ball_self hr⟩
 rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
 intro ε hε
 obtain ⟨δ,hδ,hb⟩:=Metric.tendsto_nhdsWithin_nhds.1 ht ε hε
 have:∀ᶠ z in 𝓝[U] p,dist z p < δ:=nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ)
 filter_upwards [this,self_mem_nhdsWithin] with z hz zU
 simp only [ContinuousLinearMap.zero_apply,sub_zero]
 rcases eq_or_ne z p with rfl | hzp
 · simp
 set x:ℝ -> E:=fun s => p + s • (z - p) with hx
 have xU:∀ s ∈ Icc (0:ℝ) 1,x s ∈ U:=fun s hs => hUc.add_smul_sub_mem pU zU hs
 have key:∀ s ∈ Ioc (0:ℝ) 1,‖f z - f (x s)‖ ≤ ε * ‖z - p‖:=by
  intro s hs
  have seg:segment ℝ (x s) z ⊆ U \ {p}:=by
   intro y hy
   refine ⟨hUc.segment_subset (xU s (Ioc_subset_Icc_self hs)) zU hy,fun e => ?_⟩
   rw [mem_singleton_iff] at e
   rw [segment_eq_image'] at hy
   obtain ⟨u,hu,e'⟩:=hy
   have:(s + u * (1 - s)) • (z - p) = 0:=by
    have:p + (s + u * (1 - s)) • (z - p) = y:=by
     rw [<-e']; simp only [hx]; module
    rw [e] at this
    simpa using this
   rcases smul_eq_zero.1 this with h | h
   · have:=mul_nonneg hu.1 (sub_nonneg.2 hs.2)
     linarith [hs.1]
   · exact hzp (sub_eq_zero.1 h)
  have bnd:∀ y ∈ segment ℝ (x s) z,‖f' y‖ ≤ ε:=by
   intro y hy
   have hy':=seg hy
   have d:dist y p < δ:=by
    have:segment ℝ (x s) z ⊆ ball p δ:=by
     refine (convex_ball p δ).segment_subset ?_ (mem_ball.2 hz)
     rw [mem_ball,dist_eq_norm]
     simp only [hx,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
     rw [dist_eq_norm] at hz
     exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hz
    exact this hy
   have:=hb hy' d
   rw [dist_zero_right] at this
   exact this.le
  have m:=(convex_segment (x s) z).norm_image_sub_le_of_norm_hasFDerivWithin_le
   (f:=f) (f':=f')
   (fun y hy => (hf y (seg hy).1 (by simpa using (seg hy).2)).mono
    (fun a ha => (seg ha).1)) bnd (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  refine le_trans m (mul_le_mul_of_nonneg_left ?_ hε.le)
  have:z - x s = (1 - s) • (z - p):=by simp only [hx]; module
  rw [this,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hs.2])]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
 have lim:Tendsto (fun s => ‖f z - f (x s)‖) (𝓝[Ioc 0 1] 0) (𝓝 ‖f z - f p‖):=by
  have h1:Tendsto x (𝓝[Ioc (0:ℝ) 1] 0) (𝓝[U] p):=by
   refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
   · have:Continuous x:=by fun_prop
     have e:x 0 = p:=by simp [hx]
     have:=this.tendsto 0
     rw [e] at this
     exact this.mono_left nhdsWithin_le_nhds
   · filter_upwards [self_mem_nhdsWithin] with s hs
     exact xU s (Ioc_subset_Icc_self hs)
  exact (tendsto_const_nhds.sub (hc.tendsto.comp h1)).norm
 have:(𝓝[Ioc (0:ℝ) 1] 0).NeBot:=by
  rw [<-mem_closure_iff_nhdsWithin_neBot,closure_Ioc (zero_ne_one)]
  exact ⟨le_rfl,zero_le_one⟩
 exact le_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with s hs using key s hs)
end Flat
abbrev L1:=ℂ →L[ℝ] ℝ
abbrev L2:=ℂ →L[ℝ] ℂ →L[ℝ] ℝ
abbrev M1:=ℂ →L[ℝ] ℂ
abbrev M2:=ℂ →L[ℝ] ℂ →L[ℝ] ℂ
noncomputable abbrev Λ:L1 →L[ℝ] ℂ →L[ℝ] M1:=ContinuousLinearMap.smulRightL ℝ ℂ ℂ
noncomputable def fd1 (m m':ℝ -> ℝ) (ν:ℂ -> ℝ) (γ:ℂ -> ℂ) (ν':ℂ -> L1) (γ':ℂ -> M1)
 (z:ℂ):M1:=m (ν z) • γ' z + Λ (m' (ν z) • ν' z) (γ z)
noncomputable def dd (m' m'':ℝ -> ℝ) (ν:ℂ -> ℝ) (ν':ℂ -> L1) (ν'':ℂ -> L2) (z:ℂ):L2:=
 m' (ν z) • ν'' z + (m'' (ν z) • ν' z).smulRight (ν' z)
noncomputable def fd2 (m m' m'':ℝ -> ℝ) (ν:ℂ -> ℝ) (γ:ℂ -> ℂ) (ν':ℂ -> L1) (ν'':ℂ -> L2)
 (γ':ℂ -> M1) (γ'':ℂ -> M2) (z:ℂ):M2:=
 (m (ν z) • γ'' z + (m' (ν z) • ν' z).smulRight (γ' z)) +
  (Λ.precompR ℂ (m' (ν z) • ν' z) (γ' z) + Λ.precompL ℂ (dd m' m'' ν ν' ν'' z) (γ z))
lemma fd2_apply (m m' m'':ℝ -> ℝ) (ν:ℂ -> ℝ) (γ:ℂ -> ℂ) (ν':ℂ -> L1) (ν'':ℂ -> L2)
 (γ':ℂ -> M1) (γ'':ℂ -> M2) (z v w:ℂ) :
 fd2 m m' m'' ν γ ν' ν'' γ' γ'' z v w = m (ν z) • γ'' z v w + (m' (ν z) * ν' z v) • γ' z w +
  (m' (ν z) * ν' z w) • γ' z v + (dd m' m'' ν ν' ν'' z v w) • γ z:=by
 have e1:((m' (ν z) • ν' z).smulRight (γ' z)) v w = (m' (ν z) * ν' z v) • γ' z w:=rfl
 have e2:(Λ.precompR ℂ (m' (ν z) • ν' z) (γ' z)) v w = (m' (ν z) * ν' z w) • γ' z v:=rfl
 have e3:(Λ.precompL ℂ (dd m' m'' ν ν' ν'' z) (γ z)) v w
  = (dd m' m'' ν ν' ν'' z v w) • γ z:=rfl
 show (m (ν z) • γ'' z v w + ((m' (ν z) • ν' z).smulRight (γ' z)) v w) +
  ((Λ.precompR ℂ (m' (ν z) • ν' z) (γ' z)) v w +
   (Λ.precompL ℂ (dd m' m'' ν ν' ν'' z) (γ z)) v w) = _
 rw [e1,e2,e3]; abel
lemma fd1_deriv {U:Set ℂ} {m m':ℝ -> ℝ} {ν:ℂ -> ℝ} {γ:ℂ -> ℂ} {ν':ℂ -> L1} {γ':ℂ -> M1}
 {z:ℂ} (d1:∀ s,HasDerivAt m (m' s) s) (n1:HasFDerivWithinAt ν (ν' z) U z)
 (g1:HasFDerivWithinAt γ (γ' z) U z) :
 HasFDerivWithinAt (fun z => m (ν z) • γ z) (fd1 m m' ν γ ν' γ' z) U z:=
 ((d1 (ν z)).comp_hasFDerivWithinAt z n1).smul g1
lemma fd2_deriv {U:Set ℂ} {m m' m'':ℝ -> ℝ} {ν:ℂ -> ℝ} {γ:ℂ -> ℂ} {ν':ℂ -> L1}
 {ν'':ℂ -> L2} {γ':ℂ -> M1} {γ'':ℂ -> M2} {z:ℂ} (d1:∀ s,HasDerivAt m (m' s) s)
 (d2:∀ s,HasDerivAt m' (m'' s) s) (n1:HasFDerivWithinAt ν (ν' z) U z)
 (n2:HasFDerivWithinAt ν' (ν'' z) U z) (g1:HasFDerivWithinAt γ (γ' z) U z)
 (g2:HasFDerivWithinAt γ' (γ'' z) U z) :
 HasFDerivWithinAt (fd1 m m' ν γ ν' γ') (fd2 m m' m'' ν γ ν' ν'' γ' γ'' z) U z:=by
 have t1:=((d1 (ν z)).comp_hasFDerivWithinAt z n1).smul g2
 have A:=((d2 (ν z)).comp_hasFDerivWithinAt z n1).smul n2
 have t2:=Λ.hasFDerivWithinAt_of_bilinear A g1
 exact t1.add t2
noncomputable def NN (γ:ℂ -> ℂ) (ν':ℂ -> L1) (ν'':ℂ -> L2) (γ':ℂ -> M1) (γ'':ℂ -> M2)
 (z:ℂ):ℝ:=1 + ‖ν' z‖ + ‖ν'' z‖ + ‖γ z‖ + ‖γ' z‖ + ‖γ'' z‖
lemma NN_parts (γ:ℂ -> ℂ) (ν':ℂ -> L1) (ν'':ℂ -> L2) (γ':ℂ -> M1) (γ'':ℂ -> M2) (z:ℂ) :
 1 ≤ NN γ ν' ν'' γ' γ'' z ∧ ‖ν' z‖ ≤ NN γ ν' ν'' γ' γ'' z ∧
  ‖ν'' z‖ ≤ NN γ ν' ν'' γ' γ'' z ∧ ‖γ z‖ ≤ NN γ ν' ν'' γ' γ'' z ∧
  ‖γ' z‖ ≤ NN γ ν' ν'' γ' γ'' z ∧ ‖γ'' z‖ ≤ NN γ ν' ν'' γ' γ'' z:=by
 have a:=norm_nonneg (ν' z)
 have b:=norm_nonneg (ν'' z)
 have c:=norm_nonneg (γ z)
 have d:=norm_nonneg (γ' z)
 have e:=norm_nonneg (γ'' z)
 unfold NN
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
lemma contOn_norm {α X:Type*} [TopologicalSpace α] [NormedAddCommGroup X] {g:α -> X}
 {T:Set α} (h:ContinuousOn g T):ContinuousOn (fun z => ‖g z‖) T:=h.norm
lemma tendsto_of_le {α X:Type*} [NormedAddCommGroup X] {l:Filter α} {g:α -> X} {b:α -> ℝ}
 (h:∀ᶠ z in l,‖g z‖ ≤ b z) (hb:Tendsto b l (𝓝 0)):Tendsto g l (𝓝 0):=
 squeeze_zero_norm' h hb
lemma fd1_bound (m m':ℝ -> ℝ) (ν:ℂ -> ℝ) (γ:ℂ -> ℂ) (ν':ℂ -> L1) (ν'':ℂ -> L2)
 (γ':ℂ -> M1) (γ'':ℂ -> M2) (z:ℂ) :
 ‖fd1 m m' ν γ ν' γ' z‖ ≤ |m (ν z)| * NN γ ν' ν'' γ' γ'' z ^ 3 +
  |m' (ν z)| * NN γ ν' ν'' γ' γ'' z ^ 3:=by
 obtain ⟨n1,P1,-,P3,P4,-⟩:=NN_parts γ ν' ν'' γ' γ'' z
 set N:=NN γ ν' ν'' γ' γ'' z
 have n0:(0:ℝ) ≤ N:=le_trans zero_le_one n1
 have p1:N ≤ N ^ 3:=le_self_pow₀ n1 (by norm_num)
 have p2:N ^ 2 ≤ N ^ 3:=pow_le_pow_right₀ n1 (by norm_num)
 have x:‖m (ν z) • γ' z‖ ≤ |m (ν z)| * N ^ 3:=by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_trans P4 p1) (abs_nonneg _)
 have y:‖Λ (m' (ν z) • ν' z) (γ z)‖ ≤ |m' (ν z)| * N ^ 3:=by
  have:Λ (m' (ν z) • ν' z) (γ z) = (m' (ν z) • ν' z).smulRight (γ z):=rfl
  rw [this,ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ p2) (abs_nonneg _)
  rw [pow_two]; exact mul_le_mul P1 P3 (norm_nonneg _) n0
 exact norm_add_le_of_le x y
lemma fd2_bound (m m' m'':ℝ -> ℝ) (ν:ℂ -> ℝ) (γ:ℂ -> ℂ) (ν':ℂ -> L1) (ν'':ℂ -> L2)
 (γ':ℂ -> M1) (γ'':ℂ -> M2) (z:ℂ) :
 ‖fd2 m m' m'' ν γ ν' ν'' γ' γ'' z‖ ≤ |m (ν z)| * NN γ ν' ν'' γ' γ'' z ^ 3 +
  3 * (|m' (ν z)| * NN γ ν' ν'' γ' γ'' z ^ 3) +
  |m'' (ν z)| * NN γ ν' ν'' γ' γ'' z ^ 3:=by
 obtain ⟨n1,P1,P2,P3,P4,P5⟩:=NN_parts γ ν' ν'' γ' γ'' z
 set N:=NN γ ν' ν'' γ' γ'' z with hN
 have n0:(0:ℝ) ≤ N:=le_trans zero_le_one n1
 have p1:N ≤ N ^ 3:=le_self_pow₀ n1 (by norm_num)
 have p2:N ^ 2 ≤ N ^ 3:=pow_le_pow_right₀ n1 (by norm_num)
 have n2:(0:ℝ) ≤ N ^ 2:=pow_nonneg n0 2
 have n3:(0:ℝ) ≤ N ^ 3:=pow_nonneg n0 3
 have B0:0 ≤ |m (ν z)| * N ^ 3:=mul_nonneg (abs_nonneg _) n3
 have B1:0 ≤ |m' (ν z)| * N ^ 3:=mul_nonneg (abs_nonneg _) n3
 have B2:0 ≤ |m'' (ν z)| * N ^ 3:=mul_nonneg (abs_nonneg _) n3
 refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun v => ?_)
 refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (norm_nonneg _))
  (fun w => ?_)
 have vw:0 ≤ ‖v‖ * ‖w‖:=mul_nonneg (norm_nonneg _) (norm_nonneg _)
 have h2:∀ u,‖ν' z u‖ ≤ N * ‖u‖:=fun u =>
  le_trans ((ν' z).le_opNorm u) (mul_le_mul_of_nonneg_right P1 (norm_nonneg _))
 have h4:∀ u,‖γ' z u‖ ≤ N * ‖u‖:=fun u =>
  le_trans ((γ' z).le_opNorm u) (mul_le_mul_of_nonneg_right P4 (norm_nonneg _))
 have b1:‖m (ν z) • γ'' z v w‖ ≤ (|m (ν z)| * N ^ 3) * (‖v‖ * ‖w‖):=by
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ((γ'' z v).le_opNorm w) ?_
  rw [<-mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ((γ'' z).le_opNorm v) ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_trans P5 p1) (norm_nonneg _)
 have b2:∀ u u':ℂ,‖(m' (ν z) * ν' z u) • γ' z u'‖
  ≤ (|m' (ν z)| * N ^ 3) * (‖u‖ * ‖u'‖):=by
  intro u u'
  rw [norm_smul,norm_mul,Real.norm_eq_abs,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans (mul_le_mul (h2 u) (h4 u') (norm_nonneg _)
   (mul_nonneg n0 (norm_nonneg _))) ?_
  have e:N * ‖u‖ * (N * ‖u'‖) = N ^ 2 * (‖u‖ * ‖u'‖):=by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right p2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
 have h1:‖ν'' z v w‖ ≤ N * (‖v‖ * ‖w‖):=by
  refine le_trans ((ν'' z v).le_opNorm w) ?_
  rw [<-mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ((ν'' z).le_opNorm v) ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right P2 (norm_nonneg _)
 have h3:‖dd m' m'' ν ν' ν'' z v w‖ ≤ (|m' (ν z)| * N + |m'' (ν z)| * N ^ 2) * (‖v‖ * ‖w‖):=by
  have e0:dd m' m'' ν ν' ν'' z v w
   = m' (ν z) * ν'' z v w + m'' (ν z) * ν' z v * ν' z w:=rfl
  rw [e0,add_mul]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_mul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · rw [norm_mul,norm_mul,Real.norm_eq_abs]
    have e:|m'' (ν z)| * N ^ 2 * (‖v‖ * ‖w‖) = |m'' (ν z)| * (N * ‖v‖) * (N * ‖w‖):=by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h2 v) (abs_nonneg _)) (h2 w)
     (norm_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg n0 (norm_nonneg _)))
 have b4:‖(dd m' m'' ν ν' ν'' z v w) • γ z‖ ≤
  (|m' (ν z)| * N ^ 3 + |m'' (ν z)| * N ^ 3) * (‖v‖ * ‖w‖):=by
  rw [norm_smul]
  refine le_trans (mul_le_mul h3 P3 (norm_nonneg _) (mul_nonneg (add_nonneg
   (mul_nonneg (abs_nonneg _) n0) (mul_nonneg (abs_nonneg _) n2)) vw)) ?_
  have e:(|m' (ν z)| * N + |m'' (ν z)| * N ^ 2) * (‖v‖ * ‖w‖) * N
   = (|m' (ν z)| * N ^ 2 + |m'' (ν z)| * N ^ 3) * (‖v‖ * ‖w‖):=by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) vw
  exact mul_le_mul_of_nonneg_left p2 (abs_nonneg _)
 rw [fd2_apply]
 have s:=norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le b1 (b2 v w)) (b2 w v)) b4
 refine le_trans s (le_of_eq ?_)
 have e:‖w‖ * ‖v‖ = ‖v‖ * ‖w‖:=mul_comm _ _
 rw [e]; ring
lemma k_ex {K:Set ℂ} (Kc:IsCompact K) {p:ℂ} {ν:ℂ -> ℝ} {N:ℂ -> ℝ} (N1:∀ z,1 ≤ N z)
 (hν:ContinuousOn ν K) (h0:ν p = 0) (Ncont:∀ T ⊆ K \ {p},ContinuousOn N T)
 (hpos:∀ z ∈ K,z ≠ p -> 0 < ν z) :
 ∃ k:ℝ -> ℝ,Monotone k ∧ (∀ s ≤ 0,k s = 0) ∧ (∀ s,0 < s -> 0 < k s) ∧ (∀ s,k s ≤ 1) ∧
  ∀ z ∈ K,z ≠ p -> ν z ≤ 1 -> k (ν z) * N z ^ 3 ≤ ν z:=by
 classical
 set L:ℝ -> Set ℂ:=fun s => K ∩ ν ⁻¹' Ici s with hL
 have Lc:∀ s,IsCompact (L s):=fun s => by
  have:IsClosed (L s):=hν.preimage_isClosed_of_isClosed Kc.isClosed isClosed_Ici
  exact Kc.of_isClosed_subset this inter_subset_left
 have Lp:∀ s,0 < s -> L s ⊆ K \ {p}:=by
  intro s hs z hz
  refine ⟨hz.1,fun e => ?_⟩
  rw [mem_singleton_iff] at e
  have:s ≤ ν z:=hz.2
  rw [e,h0] at this; linarith
 set B:ℝ -> ℝ:=fun s => 1 + sSup (N '' L s) with hB
 have bdd:∀ s,0 < s -> BddAbove (N '' L s):=fun s hs =>
  ((Lc s).image_of_continuousOn (Ncont _ (Lp s hs))).bddAbove
 have sn:∀ s,0 ≤ sSup (N '' L s):=by
  intro s
  apply Real.sSup_nonneg
  rintro x ⟨z,-,rfl⟩
  exact le_trans zero_le_one (N1 z)
 have B1:∀ s,1 ≤ B s:=fun s => by simp only [hB]; linarith [sn s]
 have Ba:∀ a b,0 < a -> a ≤ b -> B b ≤ B a:=by
  intro a b ha hab
  simp only [hB]
  refine add_le_add le_rfl ?_
  refine Real.sSup_le ?_ (sn a)
  rintro x ⟨z,hz,rfl⟩
  exact le_csSup (bdd a ha) (mem_image_of_mem N ⟨hz.1,le_trans (mem_Ici.2 hab) hz.2⟩)
 set k:ℝ -> ℝ:=fun s => if s ≤ 0 then 0 else min s 1 / B (min s 1) ^ 3 with hk
 have Bp:∀ s,0 < B s ^ 3:=fun s => pow_pos (lt_of_lt_of_le one_pos (B1 s)) 3
 have kp:∀ s,0 < s -> 0 < k s:=by
  intro s hs
  simp only [hk,if_neg (not_le.2 hs)]
  exact div_pos (lt_min hs one_pos) (Bp _)
 have knn:∀ s,0 ≤ k s:=by
  intro s
  rcases le_or_gt s 0 with h | h
  · simp [hk,h]
  · exact (kp s h).le
 refine ⟨k,?_,fun s hs => by simp [hk,hs],kp,?_,?_⟩
 · intro a b hab
   rcases le_or_gt a 0 with h | h
   · have:k a = 0:=by simp [hk,h]
     rw [this]; exact knn b
   have hb:0 < b:=lt_of_lt_of_le h hab
   simp only [hk,if_neg (not_le.2 h),if_neg (not_le.2 hb)]
   have m:min a 1 ≤ min b 1:=min_le_min_right _ hab
   refine div_le_div₀ (lt_min hb one_pos).le m (Bp _) ?_
   exact pow_le_pow_left₀ (le_trans zero_le_one (B1 _)) (Ba _ _ (lt_min h one_pos) m) 3
 · intro s
   rcases le_or_gt s 0 with h | h
   · simp [hk,h]
   simp only [hk,if_neg (not_le.2 h)]
   rw [div_le_one (Bp _)]
   exact le_trans (min_le_right _ _) (one_le_pow₀ (B1 _))
 · intro z zK hz h1
   have s:=hpos z zK hz
   have NB:N z ≤ B (ν z):=by
    have:N z ≤ sSup (N '' L (ν z)):=le_csSup (bdd _ s)
     (mem_image_of_mem N ⟨zK,mem_preimage.2 (mem_Ici.2 le_rfl)⟩)
    simp only [hB]; linarith
   simp only [hk,if_neg (not_le.2 s),min_eq_left h1]
   rw [div_mul_eq_mul_div,div_le_iff₀ (Bp _)]
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (N1 z)) NB 3) s.le
lemma cont_at_p {U:Set ℂ} {p:ℂ} (pU:p ∈ U) {X:Type*} [NormedAddCommGroup X] (g:ℂ -> X)
 (gp:g p = 0) (h:Tendsto g (𝓝[U \ {p}] p) (𝓝 0)):ContinuousWithinAt g U p:=by
 have insU:insert p (U \ {p}) = U:=by
  rw [insert_sdiff_singleton,insert_eq_of_mem pU]
 rw [<-insU,continuousWithinAt_insert_self,ContinuousWithinAt,gp]; exact h
lemma C2_of_derivs {S U:Set ℂ} {p:ℂ} (hp:p ∈ S) (pU:p ∈ U) (nhdsU:U ∈ 𝓝[S] p)
 {f:ℂ -> ℂ} {f':ℂ -> M1} {f'':ℂ -> M2} (E1:∀ z ∈ U,HasFDerivWithinAt f (f' z) U z)
 (E2:∀ z ∈ U,HasFDerivWithinAt f' (f'' z) U z) (C2:ContinuousOn f'' U) :
 ContDiffWithinAt ℝ 2 f S p:=by
 have nhdsU':U ∈ 𝓝[insert p S] p:=by rwa [insert_eq_of_mem hp]
 rw [show (2:WithTop ℕ∞) = 1 + 1 from by norm_num,
  contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)]
 refine ⟨U,nhdsU',fun h => absurd h (by simp),f',E1,?_⟩
 rw [show (1:WithTop ℕ∞) = 0 + 1 from by norm_num,
  contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)]
 refine ⟨U,by rw [insert_eq_of_mem pU]; exact self_mem_nhdsWithin,fun h => absurd h (by simp),
  f'',E2,?_⟩
 rw [contDiffWithinAt_zero pU]
 exact ⟨U,self_mem_nhdsWithin,by rwa [inter_self]⟩
lemma fd2_cont {U:Set ℂ} {m m' m'':ℝ -> ℝ} {ν:ℂ -> ℝ} {γ:ℂ -> ℂ} {ν':ℂ -> L1}
 {ν'':ℂ -> L2} {γ':ℂ -> M1} {γ'':ℂ -> M2} {z:ℂ} (d1:∀ s,HasDerivAt m (m' s) s)
 (d2:∀ s,HasDerivAt m' (m'' s) s) (cm:Continuous m'')
 (c0:ContinuousWithinAt ν U z) (c1:ContinuousWithinAt ν' U z)
 (c2:ContinuousWithinAt ν'' U z) (g0:ContinuousWithinAt γ U z)
 (g1:ContinuousWithinAt γ' U z) (g2:ContinuousWithinAt γ'' U z) :
 ContinuousWithinAt (fd2 m m' m'' ν γ ν' ν'' γ' γ'') U z:=by
 have cm0:Continuous m:=continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt
 have cm1:Continuous m':=continuous_iff_continuousAt.2 fun s => (d2 s).continuousAt
 have x0:ContinuousWithinAt (fun y => m (ν y)) U z:=cm0.continuousAt.comp_continuousWithinAt c0
 have x1:ContinuousWithinAt (fun y => m' (ν y)) U z:=
  cm1.continuousAt.comp_continuousWithinAt c0
 have x2:ContinuousWithinAt (fun y => m'' (ν y)) U z:=
  cm.continuousAt.comp_continuousWithinAt c0
 refine continuousWithinAt_clm_apply.2 fun v => continuousWithinAt_clm_apply.2 fun w => ?_
 simp only [fd2_apply]
 have q1:∀ u:ℂ,ContinuousWithinAt (fun y => ν' y u) U z:=fun u =>
  continuousWithinAt_clm_apply.1 c1 u
 have q2:∀ u:ℂ,ContinuousWithinAt (fun y => γ' y u) U z:=fun u =>
  continuousWithinAt_clm_apply.1 g1 u
 have r1:ContinuousWithinAt (fun y => γ'' y v w) U z:=
  continuousWithinAt_clm_apply.1 (continuousWithinAt_clm_apply.1 g2 v) w
 have r2:ContinuousWithinAt (fun y => ν'' y v w) U z:=
  continuousWithinAt_clm_apply.1 (continuousWithinAt_clm_apply.1 c2 v) w
 have r3:ContinuousWithinAt (fun y => dd m' m'' ν ν' ν'' y v w) U z:=
  (x1.mul r2).add ((x2.mul (q1 v)).mul (q1 w))
 exact (((x0.smul r1).add ((x1.mul (q1 v)).smul (q2 w))).add ((x1.mul (q1 w)).smul (q2 v))).add
  (r3.smul g0)
structure Sing (S:Set ℂ) (p:ℂ) (r:ℝ) where
 ν:ℂ -> ℝ
 γ:ℂ -> ℂ
 ν':ℂ -> L1
 ν'':ℂ -> L2
 γ':ℂ -> M1
 γ'':ℂ -> M2
 ν1:∀ z ∈ S ∩ closedBall p r,z ≠ p -> HasFDerivWithinAt ν (ν' z) S z
 ν2:∀ z ∈ S ∩ closedBall p r,z ≠ p -> HasFDerivWithinAt ν' (ν'' z) S z
 γ1:∀ z ∈ S ∩ closedBall p r,z ≠ p -> HasFDerivWithinAt γ (γ' z) S z
 γ2:∀ z ∈ S ∩ closedBall p r,z ≠ p -> HasFDerivWithinAt γ' (γ'' z) S z
 cν:ContinuousOn ν'' ((S ∩ closedBall p r) \ {p})
 cγ:ContinuousOn γ'' ((S ∩ closedBall p r) \ {p})
 νc:ContinuousOn ν (S ∩ closedBall p r)
 ν0:ν p = 0
 pos:∀ z ∈ S ∩ closedBall p r,z ≠ p -> 0 < ν z
 bnd:∃ M,∀ z ∈ S ∩ closedBall p r,‖γ z‖ ≤ M
structure Small (k m m' m'':ℝ -> ℝ):Prop where
 d1:∀ s,HasDerivAt m (m' s) s
 d2:∀ s,HasDerivAt m' (m'' s) s
 cm:Continuous m''
 m0:m 0 = 0
 m'0:m' 0 = 0
 m''0:m'' 0 = 0
 le:∃ C:ℝ,∀ s ∈ Ioc (0:ℝ) 1,|m s| ≤ C * k s ∧ |m' s| ≤ C * k s ∧ |m'' s| ≤ C * k s
lemma flatten {S:Set ℂ} (hS:Convex ℝ S) (hSc:IsClosed S) {p:ℂ} (hp:p ∈ S) {r:ℝ}
 (hr:0 < r) (Q:Sing S p r) :
 ∃ k:ℝ -> ℝ,Monotone k ∧ (∀ s ≤ 0,k s = 0) ∧ (∀ s,0 < s -> 0 < k s) ∧ (∀ s,k s ≤ 1) ∧
  ∀ m m' m'':ℝ -> ℝ,Small k m m' m'' →
   ContDiffWithinAt ℝ 2 (fun z => m (Q.ν z) • Q.γ z) S p:=by
 classical
 obtain ⟨ν,γ,ν',ν'',γ',γ'',hν1,hν2,hγ1,hγ2,cν,cγ,hν,h0,hpos,M,hM⟩:=Q
 show ∃ k:ℝ -> ℝ,Monotone k ∧ (∀ s ≤ 0,k s = 0) ∧ (∀ s,0 < s -> 0 < k s) ∧ (∀ s,k s ≤ 1) ∧
  ∀ m m' m'':ℝ -> ℝ,Small k m m' m'' -> ContDiffWithinAt ℝ 2 (fun z => m (ν z) • γ z) S p
 set K:=S ∩ closedBall p r with hK
 have Kc:IsCompact K:=(isCompact_closedBall p r).inter_left hSc
 have KS:K \ {p} ⊆ S:=fun z hz => hz.1.1
 set N:=NN γ ν' ν'' γ' γ'' with hN
 have N1:∀ z,1 ≤ N z:=fun z => (NN_parts γ ν' ν'' γ' γ'' z).1
 have Ncont:∀ T ⊆ K \ {p},ContinuousOn N T:=by
  intro T sub
  have c1:ContinuousOn ν' T:=fun z hz =>
   (hν2 z (sub hz).1 (by simpa using (sub hz).2)).continuousWithinAt.mono (sub.trans KS)
  have c2:ContinuousOn γ T:=fun z hz =>
   (hγ1 z (sub hz).1 (by simpa using (sub hz).2)).continuousWithinAt.mono (sub.trans KS)
  have c3:ContinuousOn γ' T:=fun z hz =>
   (hγ2 z (sub hz).1 (by simpa using (sub hz).2)).continuousWithinAt.mono (sub.trans KS)
  have c4:ContinuousOn (fun z => ‖ν'' z‖) T:=@contOn_norm ℂ L2 _ ContinuousLinearMap.toNormedAddCommGroup ν'' T (cν.mono sub)
  have c5:ContinuousOn (fun z => ‖γ'' z‖) T:=@contOn_norm ℂ M2 _ ContinuousLinearMap.toNormedAddCommGroup γ'' T (cγ.mono sub)
  exact ((((continuousOn_const.add c1.norm).add c4).add c2.norm).add c3.norm).add c5
 obtain ⟨k,km,k0,kp,k1,kN⟩:=k_ex Kc N1 hν h0 Ncont hpos
 refine ⟨k,km,k0,kp,k1,?_⟩
 intro m m' m'' ⟨d1,d2,cm,m0,m'0,m''0,C,hC⟩
 set U:=S ∩ ball p r with hU
 have UK:U ⊆ K:=fun z hz => ⟨hz.1,ball_subset_closedBall hz.2⟩
 have US:U ⊆ S:=inter_subset_left
 have pU:p ∈ U:=⟨hp,mem_ball_self hr⟩
 set f:ℂ -> ℂ:=fun z => m (ν z) • γ z with hf
 set f':=fd1 m m' ν γ ν' γ' with hf'
 set f'':=fd2 m m' m'' ν γ ν' ν'' γ' γ'' with hf''
 have D1:∀ z ∈ U,z ≠ p -> HasFDerivWithinAt f (f' z) U z:=fun z zU hz =>
  fd1_deriv d1 ((hν1 z (UK zU) hz).mono US) ((hγ1 z (UK zU) hz).mono US)
 have D2:∀ z ∈ U,z ≠ p -> HasFDerivWithinAt f' (f'' z) U z:=fun z zU hz =>
  fd2_deriv d1 d2 ((hν1 z (UK zU) hz).mono US) ((hν2 z (UK zU) hz).mono US)
   ((hγ1 z (UK zU) hz).mono US) ((hγ2 z (UK zU) hz).mono US)
 have νlim:Tendsto ν (𝓝[U] p) (𝓝 0):=by
  have:=(hν p (UK pU)).mono UK
  rw [ContinuousWithinAt,h0] at this; exact this
 have small:∀ᶠ z in 𝓝[U \ {p}] p,|m (ν z)| * N z ^ 3 ≤ C * ν z ∧
  |m' (ν z)| * N z ^ 3 ≤ C * ν z ∧ |m'' (ν z)| * N z ^ 3 ≤ C * ν z:=by
  have h1:∀ᶠ z in 𝓝[U \ {p}] p,ν z ≤ 1:=
   (νlim.mono_left (nhdsWithin_mono p sdiff_subset)).eventually (eventually_le_nhds one_pos)
  filter_upwards [h1,self_mem_nhdsWithin] with z hz zU
  obtain ⟨zU,hzp⟩:=zU
  have hzp:z ≠ p:=by simpa using hzp
  have s:=hpos z (UK zU) hzp
  have kv:=kN z (UK zU) hzp hz
  have C0:0 ≤ C:=by
   have:=(hC 1 ⟨one_pos,le_rfl⟩).1
   have:=le_trans (abs_nonneg _) this
   exact nonneg_of_mul_nonneg_left this (kp 1 one_pos)
  have N3:(0:ℝ) ≤ N z ^ 3:=pow_nonneg (le_trans zero_le_one (N1 z)) 3
  have go:∀ x:ℝ,|x| ≤ C * k (ν z) -> |x| * N z ^ 3 ≤ C * ν z:=by
   intro x hx
   calc |x| * N z ^ 3 ≤ (C * k (ν z)) * N z ^ 3:=mul_le_mul_of_nonneg_right hx N3
    _ = C * (k (ν z) * N z ^ 3):=by ring
    _ ≤ C * ν z:=mul_le_mul_of_nonneg_left kv C0
  obtain ⟨e1,e2,e3⟩:=hC (ν z) ⟨s,hz⟩
  exact ⟨go _ e1,go _ e2,go _ e3⟩
 have lin:∀ c:ℝ,Tendsto (fun z => c * ν z) (𝓝[U \ {p}] p) (𝓝 0):=by
  intro c
  have:=(νlim.mono_left (nhdsWithin_mono p (sdiff_subset (t:={p})))).const_mul c
  rwa [mul_zero] at this
 have t0:Tendsto f (𝓝[U \ {p}] p) (𝓝 0):=by
  refine tendsto_of_le ?_ (lin C)
  filter_upwards [small] with z ⟨e1,_,_⟩
  obtain ⟨n1,-,-,P3,-,-⟩:=NN_parts γ ν' ν'' γ' γ'' z
  simp only [hf,norm_smul,Real.norm_eq_abs]
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans P3 (le_self_pow₀ n1 (by norm_num)))
   (abs_nonneg _)) e1
 have t1:Tendsto f' (𝓝[U \ {p}] p) (𝓝 0):=by
  refine tendsto_of_le ?_ (lin (2 * C))
  filter_upwards [small] with z ⟨e1,e2,_⟩
  refine le_trans (fd1_bound m m' ν γ ν' ν'' γ' γ'' z) ?_
  rw [<-hN]; linarith
 have t2:Tendsto f'' (𝓝[U \ {p}] p) (𝓝 0):=by
  refine @tendsto_of_le ℂ M2 ContinuousLinearMap.toNormedAddCommGroup _ f'' _ ?_ (lin (5 * C))
  filter_upwards [small] with z ⟨e1,e2,e3⟩
  refine le_trans (fd2_bound m m' m'' ν γ ν' ν'' γ' γ'' z) ?_
  rw [<-hN]; linarith
 have fp:f p = 0:=by simp [hf,h0,m0]
 have f'p:f' p = 0:=by
  refine ContinuousLinearMap.ext fun v => ?_
  have e:f' p v = m (ν p) • γ' p v + (m' (ν p) * ν' p v) • γ p:=rfl
  rw [e,h0,m0,m'0]
  simp
 have f''p:f'' p = 0:=by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [hf'',fd2_apply]
  have e:dd m' m'' ν ν' ν'' p v w
   = m' (ν p) * ν'' p v w + m'' (ν p) * ν' p v * ν' p w:=rfl
  rw [e,h0,m0,m'0,m''0]
  simp
 have F1:HasFDerivWithinAt f (0:M1) U p:=
  fderiv_zero_of_tendsto hS hp hr D1 (cont_at_p pU f fp t0) t1
 have E1:∀ z ∈ U,HasFDerivWithinAt f (f' z) U z:=by
  intro z zU
  rcases eq_or_ne z p with h | h
  · rw [h,f'p]; exact F1
  · exact D1 z zU h
 have F2:HasFDerivWithinAt f' (0:M2) U p:=
  fderiv_zero_of_tendsto hS hp hr D2 (cont_at_p pU f' f'p t1) t2
 have E2:∀ z ∈ U,HasFDerivWithinAt f' (f'' z) U z:=by
  intro z zU
  rcases eq_or_ne z p with h | h
  · rw [h,f''p]; exact F2
  · exact D2 z zU h
 have C2:ContinuousOn f'' U:=by
  intro z zU
  rcases eq_or_ne z p with h | h
  · rw [h]; exact cont_at_p pU f'' f''p t2
  have c0:ContinuousWithinAt ν U z:=(hν z (UK zU)).mono UK
  have c1:ContinuousWithinAt ν' U z:=((hν2 z (UK zU) h).mono US).continuousWithinAt
  have g0:ContinuousWithinAt γ U z:=((hγ1 z (UK zU) h).mono US).continuousWithinAt
  have g1:ContinuousWithinAt γ' U z:=((hγ2 z (UK zU) h).mono US).continuousWithinAt
  have op:∀ᶠ y in 𝓝[U] z,y ∈ K \ {p}:=by
   have:∀ᶠ y in 𝓝[U] z,y ≠ p:=nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
   filter_upwards [this,self_mem_nhdsWithin] with y hy yU
   exact ⟨UK yU,by simpa using hy⟩
  have le:𝓝[U] z ≤ 𝓝[K \ {p}] z:=le_inf nhdsWithin_le_nhds (le_principal_iff.2 op)
  have zK:z ∈ K \ {p}:=⟨UK zU,by simpa using h⟩
  have c2:ContinuousWithinAt ν'' U z:=Tendsto.mono_left (cν z zK).tendsto le
  have g2:ContinuousWithinAt γ'' U z:=Tendsto.mono_left (cγ z zK).tendsto le
  exact fd2_cont d1 d2 cm c0 c1 c2 g0 g1 g2
 have nhdsU:U ∈ 𝓝[S] p:=
  inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds p hr))
 exact C2_of_derivs hp pU nhdsU E1 E2 C2
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
lemma st_D1:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (deriv Real.smoothTransition):=
 (contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n:=⊤))).2
lemma st_D2:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (deriv (deriv Real.smoothTransition)):=
 (contDiff_infty_iff_deriv.1 st_D1).2
lemma st_bounds:∃ B:ℝ,0 < B ∧ (∀ x,|deriv Real.smoothTransition x| ≤ B) ∧
 (∀ x,|deriv (deriv Real.smoothTransition) x| ≤ B):=by
 have d1:ContDiff ℝ 2 (deriv Real.smoothTransition):=st_D1.of_le (WithTop.coe_le_coe.2 le_top)
 have d2:ContDiff ℝ 1 (deriv (deriv Real.smoothTransition)):=
  st_D2.of_le (WithTop.coe_le_coe.2 le_top)
 have out:∀ x,x ∉ Icc (0:ℝ) 1 -> deriv Real.smoothTransition x = 0 ∧
  deriv (deriv Real.smoothTransition) x = 0:=by
  intro x hx
  have key:∀ y,y ∉ Icc (0:ℝ) 1 -> deriv Real.smoothTransition y = 0:=by
   intro y hy
   rcases not_and_or.1 hy with h | h
   · have e:Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0:=by
      filter_upwards [eventually_lt_nhds (not_le.1 h)] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
     rw [e.deriv_eq,deriv_const]
   · have e:Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1:=by
      filter_upwards [eventually_gt_nhds (not_le.1 h)] with z hz
      exact Real.smoothTransition.one_of_one_le hz.le
     rw [e.deriv_eq,deriv_const]
  refine ⟨key x hx,?_⟩
  have e:deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0:=by
   filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with z hz
   exact key z hz
  rw [e.deriv_eq,deriv_const]
 obtain ⟨B1,h1⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1)
  d1.continuous.continuousOn
 obtain ⟨B2,h2⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1)
  d2.continuous.continuousOn
 refine ⟨max 1 (max B1 B2),lt_of_lt_of_le one_pos (le_max_left _ _),fun x => ?_,fun x => ?_⟩
 · by_cases hx:x ∈ Icc (0:ℝ) 1
   · exact le_trans (h1 x hx) (le_trans (le_max_left _ _) (le_max_right _ _))
   · rw [(out x hx).1,abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
 · by_cases hx:x ∈ Icc (0:ℝ) 1
   · exact le_trans (h2 x hx) (le_trans (le_max_right _ _) (le_max_right _ _))
   · rw [(out x hx).2,abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
lemma st_d1 (x:ℝ):HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x:=
 ((Real.smoothTransition.contDiffAt (n:=1)).differentiableAt (by simp)).hasDerivAt
lemma st_d2 (x:ℝ):HasDerivAt (deriv Real.smoothTransition)
 (deriv (deriv Real.smoothTransition) x) x:=
 (st_D1.differentiable (by simp) x).hasDerivAt
lemma st_d2c:Continuous (deriv (deriv Real.smoothTransition)):=st_D2.continuous
lemma st_le {B:ℝ} (hB:∀ x,|deriv Real.smoothTransition x| ≤ B) {x:ℝ} (hx:0 ≤ x) :
 Real.smoothTransition x ≤ B * x:=by
 have:=(convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
  (f:=Real.smoothTransition) (f':=deriv Real.smoothTransition) (C:=B)
  (fun y _ => (st_d1 y).hasDerivWithinAt) (fun y _ => hB y) (mem_univ 0) (mem_univ x)
 rw [Real.smoothTransition.zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
  abs_of_nonneg hx,abs_of_nonneg (Real.smoothTransition.nonneg x)] at this
 exact this
structure Cut (g g' g'':ℝ -> ℝ):Prop where
 d1:∀ s,HasDerivAt g (g' s) s
 d2:∀ s,HasDerivAt g' (g'' s) s
 cm:Continuous g''
 mono:Monotone g
 zero:∀ s ≤ 0,g s = 0
 pos:∀ s,0 < s -> 0 < g s
 one:∀ s,1/100 ≤ s -> g s = 1
 le:∀ s,g s ≤ 1
structure Prof (m m' m'':ℝ -> ℝ):Prop where
 d1:∀ s,HasDerivAt m (m' s) s
 d2:∀ s,HasDerivAt m' (m'' s) s
 cm:Continuous m''
 strict:StrictMonoOn m (Icc 0 1)
 m0:m 0 = 0
 m1:m 1 = 1
lemma cut_ex {k:ℝ -> ℝ} (hk:Monotone k) (h0:∀ s ≤ 0,k s = 0) (hp:∀ s,0 < s -> 0 < k s)
 (h1:∀ s,k s ≤ 1):∃ g g' g'':ℝ -> ℝ,Cut g g' g'' ∧ Small k g g' g'':=by
 obtain ⟨h,h',h'',d1,d2,cm,z,bd,hm⟩:=flat_ex hk h0 hp h1
 obtain ⟨B,Bp,B1,B2⟩:=st_bounds
 set c:=h (1/100) with hc
 have cp:0 < c:=(bd (1/100) (by norm_num) (by norm_num)).1
 set χ:=Real.smoothTransition with hχ
 set g:ℝ -> ℝ:=fun s => χ (h s / c) with hg
 set g':ℝ -> ℝ:=fun s => deriv χ (h s / c) * (h' s / c) with hg'
 set g'':ℝ -> ℝ:=fun s => deriv (deriv χ) (h s / c) * (h' s / c) * (h' s / c)
  + deriv χ (h s / c) * (h'' s / c) with hg''
 have D1:∀ s,HasDerivAt g (g' s) s:=fun s => by
  have:=(st_d1 (h s / c)).comp s ((d1 s).div_const c)
  exact this
 have D2:∀ s,HasDerivAt g' (g'' s) s:=fun s => by
  have:=((st_d2 (h s / c)).comp s ((d1 s).div_const c)).mul ((d2 s).div_const c)
  exact this
 have hc0:Continuous h:=continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt
 have hc1:Continuous h':=continuous_iff_continuousAt.2 fun s => (d2 s).continuousAt
 have C:Continuous g'':=by
  have a:Continuous fun s => h s / c:=hc0.div_const c
  exact (((st_d2c.comp a).mul (hc1.div_const c)).mul (hc1.div_const c)).add
   ((st_D1.continuous.comp a).mul (cm.div_const c))
 have zg:∀ s ≤ 0,g s = 0:=fun s hs => by
  simp only [hg,(z s hs).1,zero_div]; exact Real.smoothTransition.zero
 refine ⟨g,g',g'',⟨D1,D2,C,?_,zg,?_,?_,fun s => Real.smoothTransition.le_one _⟩,
  ⟨D1,D2,C,zg 0 le_rfl,?_,?_,?_⟩⟩
 · intro a b hab
   exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (hm hab) cp.le)
 · intro s hs
   refine Real.smoothTransition.pos_of_pos (div_pos ?_ cp)
   rcases le_or_gt s 1 with h | h
   · exact (bd s hs h).1
   · exact lt_of_lt_of_le (bd 1 one_pos le_rfl).1 (hm h.le)
 · intro s hs
   exact Real.smoothTransition.one_of_one_le ((one_le_div cp).2 (hm hs))
 · simp [hg',(z 0 le_rfl).2.1]
 · simp [hg'',(z 0 le_rfl).2.1,(z 0 le_rfl).2.2]
 · refine ⟨B / c + (B / c / c + B / c),fun s hs => ?_⟩
   obtain ⟨p0,p1,b0,b1,p2,b2⟩:=bd s hs.1 hs.2
   have kp:=(hp s hs.1).le
   have k1:=h1 s
   have q1:0 ≤ B / c:=(div_pos Bp cp).le
   have q2:0 ≤ B / c / c:=(div_pos (div_pos Bp cp) cp).le
   have e1:|g s| ≤ B / c * k s:=by
    simp only [hg]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    refine le_trans (st_le B1 (div_pos p0 cp).le) ?_
    rw [div_mul_eq_mul_div,<-mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b0 Bp.le) cp.le
   have e2:|g' s| ≤ B / c * k s:=by
    simp only [hg']
    rw [abs_mul,abs_of_pos (div_pos p1 cp),div_mul_eq_mul_div,<-mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul (B1 _) b1 p1.le Bp.le) cp.le
   have e3:|g'' s| ≤ (B / c / c + B / c) * k s:=by
    simp only [hg'']
    rw [add_mul]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_of_pos (div_pos p1 cp)]
      have hh:h' s * h' s ≤ k s:=by
       have:=mul_le_mul b1 (le_trans b1 k1) p1.le kp
       rwa [mul_one] at this
      have:|deriv (deriv χ) (h s / c)| * (h' s / c) * (h' s / c)
       = |deriv (deriv χ) (h s / c)| * (h' s * h' s) / c / c:=by ring
      rw [this,div_mul_eq_mul_div,div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ cp.le) cp.le
      exact mul_le_mul (B2 _) hh (mul_nonneg p1.le p1.le) Bp.le
    · rw [abs_mul,abs_of_nonneg (div_nonneg p2 cp.le),div_mul_eq_mul_div,<-mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul (B1 _) b2 p2 Bp.le) cp.le
   have t:0 ≤ (B / c / c + B / c) * k s:=mul_nonneg (add_nonneg q2 q1) kp
   have t':0 ≤ B / c * k s:=mul_nonneg q1 kp
   refine ⟨?_,?_,?_⟩
   · refine le_trans e1 ?_; rw [add_mul]; linarith
   · refine le_trans e2 ?_; rw [add_mul]; linarith
   · refine le_trans e3 ?_; rw [add_mul (B/c)]; linarith
lemma prof_ex {k:ℝ -> ℝ} (hk:Monotone k) (h0:∀ s ≤ 0,k s = 0) (hp:∀ s,0 < s -> 0 < k s)
 (h1:∀ s,k s ≤ 1):∃ m m' m'':ℝ -> ℝ,Prof m m' m'' ∧ Small k m m' m'':=by
 obtain ⟨h,h',h'',d1,d2,cm,z,bd,hm⟩:=flat_ex hk h0 hp h1
 set c:=h 1 with hc
 have cp:0 < c:=(bd 1 one_pos le_rfl).1
 have D1:∀ s,HasDerivAt (fun s => h s / c) (h' s / c) s:=fun s => (d1 s).div_const c
 have D2:∀ s,HasDerivAt (fun s => h' s / c) (h'' s / c) s:=fun s => (d2 s).div_const c
 refine ⟨_,_,_,⟨D1,D2,cm.div_const c,?_,by simp [(z 0 le_rfl).1],div_self cp.ne'⟩,
  ⟨D1,D2,cm.div_const c,by simp [(z 0 le_rfl).1],by simp [(z 0 le_rfl).2.1],
   by simp [(z 0 le_rfl).2.2],?_⟩⟩
 · refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_iff_continuousAt.2 fun s => (D1 s).continuousAt).continuousOn (fun x hx => ?_)
   rw [interior_Icc] at hx
   rw [(D1 x).deriv]
   exact div_pos (bd x hx.1 hx.2.le).2.1 cp
 · refine ⟨1 / c,fun s hs => ?_⟩
   obtain ⟨p0,p1,b0,b1,p2,b2⟩:=bd s hs.1 hs.2
   have e:∀ x,0 ≤ x -> x ≤ k s -> |x / c| ≤ 1 / c * k s:=by
    intro x x0 xk
    rw [abs_of_nonneg (div_nonneg x0 cp.le),one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right xk cp.le
   exact ⟨e _ p0.le b0,e _ p1.le b1,e _ p2 b2⟩
noncomputable def rad (g:ℝ -> ℝ) (w:ℂ):ℂ:=g (normSq w) • w
namespace Cut
variable {g g' g'':ℝ -> ℝ} (G:Cut g g' g'')
include G
lemma nonneg (s:ℝ):0 ≤ g s:=by
 rcases le_or_gt s 0 with h | h
 · rw [G.zero s h]
 · exact (G.pos s h).le
lemma norm_rad (w:ℂ):‖rad g w‖ = g (‖w‖ ^ 2) * ‖w‖:=by
 rw [rad,norm_smul,Real.norm_eq_abs,abs_of_nonneg (G.nonneg _),Complex.normSq_eq_norm_sq]
lemma strict:StrictMonoOn (fun r => g (r^2) * r) (Ici 0):=by
 intro a ha b hb hab
 have b0:0 < b:=lt_of_le_of_lt ha hab
 have m:g (a^2) ≤ g (b^2):=G.mono (pow_le_pow_left₀ ha hab.le 2)
 have p:0 < g (b^2):=G.pos _ (pow_pos b0 2)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right m ha) (mul_lt_mul_of_pos_left hab p)
lemma rad_inj:Injective (rad g):=by
 intro a b h
 have n:‖a‖ = ‖b‖:=by
  refine G.strict.injOn (norm_nonneg a) (norm_nonneg b) ?_
  simp only [<-G.norm_rad,h]
 by_cases ha:a = 0
 · rw [ha,norm_zero] at n
   rw [ha,norm_eq_zero.1 n.symm]
 have p:0 < g (normSq a):=G.pos _ (normSq_pos.2 ha)
 have e:normSq b = normSq a:=by
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq,n]
 unfold rad at h
 rw [e] at h
 exact smul_right_injective ℂ p.ne' h
lemma rad_surj:Surjective (rad g):=by
 intro y
 by_cases hy:y = 0
 · exact ⟨0,by simp [rad,hy]⟩
 have yp:0 < ‖y‖:=norm_pos_iff.2 hy
 set R:=max 1 ‖y‖ with hR
 have R1:(1:ℝ) ≤ R:=le_max_left _ _
 have c:Continuous fun r => g (r^2) * r:=by
  have:Continuous g:=continuous_iff_continuousAt.2 fun s => (G.d1 s).continuousAt
  fun_prop
 have mem:‖y‖ ∈ Icc (g (0^2) * 0) (g (R^2) * R):=by
  rw [mul_zero,G.one (R^2) (by nlinarith),one_mul]
  exact ⟨norm_nonneg _,le_max_right _ _⟩
 obtain ⟨r,hr,e⟩:=intermediate_value_Icc (le_trans zero_le_one R1) c.continuousOn mem
 refine ⟨(r / ‖y‖) • y,?_⟩
 have n:‖(r / ‖y‖) • y‖ = r:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.1 yp.le),div_mul_cancel₀ _ yp.ne']
 unfold rad
 rw [normSq_eq_norm_sq,n,smul_smul]
 have e':g (r^2) * r = ‖y‖:=e
 have:g (r^2) * (r / ‖y‖) = 1:=by
  rw [<-mul_div_assoc,e']; exact div_self yp.ne'
 rw [this,one_smul]
lemma rad_id {w:ℂ} (h:1/100 ≤ normSq w):rad g w = w:=by rw [rad,G.one _ h,one_smul]
lemma rad_le (w:ℂ):‖rad g w‖ ≤ ‖w‖:=by
 rw [G.norm_rad]; exact mul_le_of_le_one_left (norm_nonneg _) (G.le _)
lemma rad_re (w:ℂ):(rad g w).re = g (normSq w) * w.re:=by simp [rad]
lemma rad_C2:ContDiff ℝ 2 (rad g):=by
 have g2:ContDiff ℝ 2 g:=by
  have h1:ContDiff ℝ 1 g':=by
   refine contDiff_one_iff_deriv.2 ⟨fun s => (G.d2 s).differentiableAt,?_⟩
   have:deriv g' = g'':=funext fun s => (G.d2 s).deriv
   rw [this]; exact G.cm
  rw [show (2:WithTop ℕ∞) = 1 + 1 from by norm_num]
  refine contDiff_succ_iff_deriv.2 ⟨fun s => (G.d1 s).differentiableAt,by simp,?_⟩
  have:deriv g = g':=funext fun s => (G.d1 s).deriv
  rwa [this]
 have n:ContDiff ℝ 2 (fun w:ℂ => normSq w):=by
  have:(fun w:ℂ => normSq w) = fun w => w.re * w.re + w.im * w.im:=funext fun w =>
   normSq_apply w
  rw [this]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
 exact (g2.comp n).smul contDiff_id
lemma rad_zero:rad g 0 = 0:=by simp [rad]
end Cut
lemma normSq_C2:ContDiff ℝ 2 (fun w:ℂ => normSq w):=by
 have:(fun w:ℂ => normSq w) = fun w => w.re * w.re + w.im * w.im:=funext fun w =>
  normSq_apply w
 rw [this]
 exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
lemma flat_corner {S:Set ℂ} (hS:Convex ℝ S) (hSc:IsClosed S) (hSu:UniqueDiffOn ℝ S)
 {p:ℂ} (hp:p ∈ S) {ν:ℂ -> ℝ} {γ:ℂ -> ℂ} (cν:ContDiffOn ℝ 2 ν (S \ {p}))
 (cγ:ContDiffOn ℝ 2 γ (S \ {p})) (νc:ContinuousWithinAt ν S p) (ν0:ν p = 0)
 (pos:∀ z ∈ S,z ≠ p -> 0 < ν z) (bnd:∃ M,∀ z ∈ S ∩ closedBall p 1,‖γ z‖ ≤ M) :
 ∃ k:ℝ -> ℝ,Monotone k ∧ (∀ s ≤ 0,k s = 0) ∧ (∀ s,0 < s -> 0 < k s) ∧ (∀ s,k s ≤ 1) ∧
  ∀ m m' m'':ℝ -> ℝ,Small k m m' m'' →
   ContDiffWithinAt ℝ 2 (fun z => m (ν z) • γ z) S p:=by
 set T:=S \ {p} with hT
 have Tu:UniqueDiffOn ℝ T:=hSu.inter isOpen_compl_singleton
 have nh:∀ z,z ≠ p -> 𝓝[T] z = 𝓝[S] z:=fun z hz =>
  nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz))
 have go:∀ {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f:ℂ -> X),
  ContDiffOn ℝ 2 f T →
  (∀ z ∈ T,HasFDerivWithinAt f (fderivWithin ℝ f T z) S z) ∧
  (∀ z ∈ T,HasFDerivWithinAt (fderivWithin ℝ f T)
   (fderivWithin ℝ (fderivWithin ℝ f T) T z) S z) ∧
  ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f T) T) T:=by
  intro X _ _ f hf
  have h1:ContDiffOn ℝ 1 (fderivWithin ℝ f T) T:=
   hf.fderivWithin Tu (by norm_num)
  refine ⟨fun z hz => ?_,fun z hz => ?_,h1.continuousOn_fderivWithin Tu le_rfl⟩
  · have hz':z ≠ p:=by simpa using hz.2
    have:=((hf.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    unfold HasFDerivWithinAt at this ⊢
    rwa [nh z hz'] at this
  · have hz':z ≠ p:=by simpa using hz.2
    have:=((h1.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    unfold HasFDerivWithinAt at this ⊢
    rwa [nh z hz'] at this
 obtain ⟨n1,n2,n3⟩:=go ν cν
 obtain ⟨g1,g2,g3⟩:=go γ cγ
 have mem:∀ z ∈ S ∩ closedBall p 1,z ≠ p -> z ∈ T:=fun z hz h => ⟨hz.1,by simpa using h⟩
 have sub:(S ∩ closedBall p 1) \ {p} ⊆ T:=fun z hz => ⟨hz.1.1,hz.2⟩
 have νcont:ContinuousOn ν (S ∩ closedBall p 1):=by
  intro z hz
  rcases eq_or_ne z p with h | h
  · rw [h]; exact νc.mono inter_subset_left
  have:=(n1 z (mem z hz h)).continuousWithinAt
  exact this.mono inter_subset_left
 exact flatten hS hSc hp one_pos
  { ν:=ν,γ:=γ,ν':=fderivWithin ℝ ν T
    ν'':=fderivWithin ℝ (fderivWithin ℝ ν T) T
    γ':=fderivWithin ℝ γ T
    γ'':=fderivWithin ℝ (fderivWithin ℝ γ T) T
    ν1:=fun z hz h => n1 z (mem z hz h)
    ν2:=fun z hz h => n2 z (mem z hz h)
    γ1:=fun z hz h => g1 z (mem z hz h)
    γ2:=fun z hz h => g2 z (mem z hz h)
    cν:=n3.mono sub
    cγ:=g3.mono sub
    νc:=νcont
    ν0:=ν0
    pos:=fun z hz h => pos z hz.1 h
    bnd:=bnd }
lemma corner_rad {S:Set ℂ} (hS:Convex ℝ S) (hSc:IsClosed S) (hSu:UniqueDiffOn ℝ S)
 {p:ℂ} (hp:p ∈ S) {V:ℂ -> ℂ} (cV:ContDiffOn ℝ 2 V (S \ {p}))
 (Vc:ContinuousOn V (S ∩ closedBall p 1)) (V0:V p = 0) (ne:∀ z ∈ S,z ≠ p -> V z ≠ 0) :
 ∃ g g' g'':ℝ -> ℝ,Cut g g' g'' ∧ ContDiffWithinAt ℝ 2 (rad g ∘ V) S p:=by
 have pK:p ∈ S ∩ closedBall p 1:=⟨hp,mem_closedBall_self zero_le_one⟩
 have Vp:ContinuousWithinAt V S p:=
  (Vc p pK).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
   (nhdsWithin_le_nhds (closedBall_mem_nhds p one_pos)))
 have Kc:IsCompact (S ∩ closedBall p 1):=(isCompact_closedBall p 1).inter_left hSc
 obtain ⟨k,km,k0,kp,k1,H⟩:=flat_corner hS hSc hSu hp (ν:=fun z => normSq (V z)) (γ:=V)
  (normSq_C2.comp_contDiffOn cV) cV (Complex.continuous_normSq.continuousAt.comp_continuousWithinAt
   Vp) (by simp [V0]) (fun z hz h => normSq_pos.2 (ne z hz h))
  (Kc.exists_bound_of_continuousOn Vc)
 obtain ⟨g,g',g'',C,Sm⟩:=cut_ex km k0 kp k1
 exact ⟨g,g',g'',C,H g g' g'' Sm⟩
end PZ
namespace PZ
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology Real
section Glue
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable def upper (h:ℝ × ℝ -> F) (q:ℝ × ℝ):F:=if 0 ≤ q.2 then h q else 0
lemma upper_deriv {h:ℝ × ℝ -> F} {h':ℝ × ℝ -> ℝ × ℝ →L[ℝ] F} {U:Set (ℝ × ℝ)} (hU:IsOpen U)
 (d:∀ q ∈ U,HasFDerivAt h (h' q) q) (z:∀ q ∈ U,q.2 = 0 -> h q = 0)
 (z':∀ q ∈ U,q.2 = 0 -> h' q = 0) {q:ℝ × ℝ} (hq:q ∈ U) :
 HasFDerivAt (upper h) (if 0 ≤ q.2 then h' q else 0) q:=by
 rcases lt_trichotomy q.2 0 with n | n | n
 · rw [if_neg (not_le.2 n)]
   have e:upper h =ᶠ[𝓝 q] fun _ => 0:=by
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds (show q.2 < 0 from n)] with y hy
    exact if_neg (not_le.2 hy)
   exact (hasFDerivAt_const (0:F) q).congr_of_eventuallyEq e
 · rw [if_pos n.ge,z' q hq n]
   have h0:=d q hq
   rw [z' q hq n] at h0
   rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h0 ⊢
   refine Asymptotics.IsBigO.trans_isLittleO ?_ h0
   refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v => ?_)
   have e0:upper h q = 0:=by simp [upper,z q hq n]
   rw [e0,z q hq n]
   simp only [sub_zero,ContinuousLinearMap.zero_apply,one_mul,upper]
   split_ifs
   · exact le_rfl
   · rw [norm_zero]; exact norm_nonneg _
 · rw [if_pos n.le]
   have e:upper h =ᶠ[𝓝 q] h:=by
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds (show 0 < q.2 from n)] with y hy
    exact if_pos (le_of_lt hy)
   exact (d q hq).congr_of_eventuallyEq e
lemma upper_cont {h:ℝ × ℝ -> F} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (c:ContinuousOn h U)
 (z:∀ q ∈ U,q.2 = 0 -> h q = 0):ContinuousOn (upper h) U:=by
 intro q hq
 have cq:ContinuousAt h q:=c.continuousAt (hU.mem_nhds hq)
 refine ContinuousAt.continuousWithinAt ?_
 rcases lt_trichotomy q.2 0 with n | n | n
 · have e:(fun _ => (0:F)) =ᶠ[𝓝 q] upper h:=by
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds (show q.2 < 0 from n)] with y hy
    exact (if_neg (not_le.2 hy)).symm
   exact continuousAt_const.congr e
 · have e0:upper h q = 0:=by simp [upper,z q hq n]
   rw [ContinuousAt,e0]
   have l:Tendsto h (𝓝 q) (𝓝 0):=by rw [<-z q hq n]; exact cq
   refine squeeze_zero_norm' (Eventually.of_forall fun y => ?_) (by simpa using l.norm)
   unfold upper
   split_ifs
   · exact le_rfl
   · rw [norm_zero]; exact norm_nonneg _
 · have e:h =ᶠ[𝓝 q] upper h:=by
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds (show 0 < q.2 from n)] with y hy
    exact (if_pos (le_of_lt hy)).symm
   exact cq.congr e
lemma line_jets {e:ℝ × ℝ -> F} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (ce:ContDiffOn ℝ 2 e U)
 {C:ℝ} (b:∀ q ∈ U,‖e q‖ ≤ C * |q.2| ^ 3) {q:ℝ × ℝ} (hq:q ∈ U) (n:q.2 = 0) :
 e q = 0 ∧ fderiv ℝ e q = 0 ∧ fderiv ℝ (fderiv ℝ e) q = 0:=by
 have v0:∀ q ∈ U,q.2 = 0 -> e q = 0:=by
  intro q hq n
  have:=b q hq
  rw [n,abs_zero,zero_pow (by norm_num),mul_zero] at this
  exact norm_le_zero_iff.1 this
 have C0:0 ≤ C * 1:=by
  rw [mul_one]
  by_contra h
  push Not at h
  obtain ⟨ε,ε0,hε⟩:=Metric.isOpen_iff.1 hU q hq
  have m:q + (0,ε/2) ∈ U:=hε (by
   rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
   simp [abs_of_pos ε0]; exact ε0)
  have:=le_trans (norm_nonneg _) (b _ m)
  have p:0 < |(q + (0,ε/2)).2| ^ 3:=by
   simp [n,abs_of_pos ε0]; positivity
  exact absurd this (not_le.2 (mul_neg_of_neg_of_pos h p))
 have d0:∀ q ∈ U,q.2 = 0 -> fderiv ℝ e q = 0:=by
  intro q hq n
  refine HasFDerivAt.fderiv ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have o:(fun v:ℝ × ℝ => ‖v‖ ^ 3) =o[𝓝 0] fun v => v:=by
   have:=Asymptotics.isLittleO_norm_pow_id (E':=ℝ × ℝ) (n:=3) (by norm_num)
   exact this
  refine Asymptotics.IsBigO.trans_isLittleO ?_ o
  refine Asymptotics.IsBigO.of_bound C ?_
  have:∀ᶠ v in 𝓝 (0:ℝ × ℝ),q + v ∈ U:=by
   have:Tendsto (fun v => q + v) (𝓝 0) (𝓝 q):=by
    have:=(continuous_const_add q).tendsto 0
    rwa [add_zero] at this
   exact this.eventually (hU.mem_nhds hq)
  filter_upwards [this] with v hv
  rw [v0 q hq n,sub_zero,ContinuousLinearMap.zero_apply,sub_zero]
  refine le_trans (b _ hv) ?_
  have e1:(q + v).2 = v.2:=by simp [n]
  rw [e1,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 3) (by simpa using C0)
  rw [<-Real.norm_eq_abs]; exact norm_snd_le v
 refine ⟨v0 q hq n,d0 q hq n,?_⟩
 have c2:ContDiffAt ℝ 2 e q:=ce.contDiffAt (hU.mem_nhds hq)
 set D:=fderiv ℝ (fderiv ℝ e) q with hD
 have c1:ContDiffOn ℝ 1 (fderiv ℝ e) U:=ce.fderiv_of_isOpen hU (by norm_num)
 have hD':HasFDerivAt (fderiv ℝ e) D q:=
  ((c1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
 have line:∀ (v:ℝ × ℝ),HasDerivAt (fun s:ℝ => q + s • v) v 0:=by
  intro v
  have:=((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  rwa [one_smul] at this
 have q0:q + (0:ℝ) • (1,0) = q:=by simp
 have q1:q + (0:ℝ) • (0,1) = q:=by simp
 have near:∀ v:ℝ × ℝ,∀ᶠ s in 𝓝 (0:ℝ),q + s • v ∈ U:=by
  intro v
  have:Continuous fun s:ℝ => q + s • v:=by fun_prop
  have t:=this.tendsto 0
  rw [zero_smul,add_zero] at t
  exact t.eventually (hU.mem_nhds hq)
 have A:D (1,0) = 0:=by
  have h1:HasDerivAt (fun s:ℝ => fderiv ℝ e (q + s • (1,0))) (D (1,0)) 0:=by
   have:=(q0.symm ▸ hD':HasFDerivAt (fderiv ℝ e) D (q + (0:ℝ) • (1,0))).comp_hasDerivAt
    (0:ℝ) (line (1,0))
   exact this
  have h2:HasDerivAt (fun s:ℝ => fderiv ℝ e (q + s • (1,0))) 0 0:=by
   refine (hasDerivAt_const (0:ℝ) (0:ℝ × ℝ →L[ℝ] F)).congr_of_eventuallyEq ?_
   filter_upwards [near (1,0)] with s hs
   exact d0 _ hs (by simp [n])
  exact h1.unique h2
 have B:D (0,1) (0,1) = 0:=by
  set a:=D (0,1) (0,1) with ha
  set φ:ℝ -> F:=fun s => e (q + s • (0,1)) with hφ
  set φ':ℝ -> F:=fun s => fderiv ℝ e (q + s • (0,1)) (0,1) with hφ'
  have d1:∀ᶠ s in 𝓝 (0:ℝ),HasDerivAt φ (φ' s) s:=by
   filter_upwards [near (0,1)] with s hs
   have h1:HasDerivAt (fun s:ℝ => q + s • ((0:ℝ),(1:ℝ))) (0,1) s:=by
    have:=((hasDerivAt_id s).smul_const ((0:ℝ),(1:ℝ))).const_add q
    rwa [one_smul] at this
   have h2:HasFDerivAt e (fderiv ℝ e (q + s • (0,1))) (q + s • (0,1)):=
    ((ce.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hs)).hasFDerivAt
   exact h2.comp_hasDerivAt s h1
  have d2:HasDerivAt φ' a 0:=by
   have h1:=(q1.symm ▸ hD':HasFDerivAt (fderiv ℝ e) D (q + (0:ℝ) • (0,1))).comp_hasDerivAt
    (0:ℝ) (line (0,1))
   have h2:=h1.clm_apply (hasDerivAt_const (0:ℝ) ((0:ℝ),(1:ℝ)))
   rw [map_zero,add_zero] at h2
   exact h2
  have z0:φ' 0 = 0:=by
   show fderiv ℝ e (q + (0:ℝ) • (0,1)) (0,1) = 0
   rw [q1,d0 q hq n]; rfl
  have φ0:φ 0 = 0:=by
   show e (q + (0:ℝ) • (0,1)) = 0
   rw [q1,v0 q hq n]
  have key:∀ ε > 0,‖a‖ ≤ 4 * ε:=by
   intro ε ε0
   have o:=(hasDerivAt_iff_isLittleO_nhds_zero.1 d2)
   have o':=(Asymptotics.isLittleO_iff.1 o) ε0
   simp only [zero_add,z0,sub_zero] at o'
   have small:∀ᶠ s in 𝓝 (0:ℝ),C * |s| ≤ ε:=by
    have:Tendsto (fun s:ℝ => C * |s|) (𝓝 0) (𝓝 0):=by
     have:Continuous fun s:ℝ => C * |s|:=by fun_prop
     simpa using this.tendsto 0
    exact this.eventually (eventually_le_nhds ε0)
   obtain ⟨δ,δ0,hδ⟩:=Metric.eventually_nhds_iff.1 ((o'.and d1).and ((near (0,1)).and small))
   set s:=δ/2 with hs
   have s0:0 < s:=half_pos δ0
   have mem:∀ t ∈ Icc (0:ℝ) s,dist t 0 < δ:=fun t ht => by
    rw [Real.dist_0_eq_abs,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (half_lt_self δ0)
   set ψ:ℝ -> F:=fun t => φ t - (t^2/2) • a with hψ
   have dψ:∀ t ∈ Icc (0:ℝ) s,HasDerivWithinAt ψ (φ' t - t • a) (Icc 0 s) t:=by
    intro t ht
    have h1:=(hδ (mem t ht)).1.2
    have h2:HasDerivAt (fun t:ℝ => (t^2/2) • a) (t • a) t:=by
     have:=((hasDerivAt_pow 2 t).div_const 2).smul_const a
     refine this.congr_deriv ?_
     congr 1; simp
    exact (h1.sub h2).hasDerivWithinAt
   have bd:∀ t ∈ Icc (0:ℝ) s,‖φ' t - t • a‖ ≤ ε * s:=by
    intro t ht
    have:=(hδ (mem t ht)).1.1
    refine le_trans this ?_
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 ε0.le
   have m:=(convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le dψ bd
    (left_mem_Icc.2 s0.le) (right_mem_Icc.2 s0.le)
   have ψ0:ψ 0 = 0:=by simp [hψ,φ0]
   rw [ψ0,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_pos s0] at m
   obtain ⟨-,sm,sc⟩:=hδ (mem s ⟨s0.le,le_rfl⟩)
   have bφ:‖φ s‖ ≤ ε * s^2:=by
    refine le_trans (b _ sm) ?_
    have e1:(q + s • ((0:ℝ),(1:ℝ))).2 = s:=by simp [n]
    rw [e1,abs_of_pos s0]
    have:C * s ^ 3 = (C * |s|) * s^2:=by rw [abs_of_pos s0]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right sc (sq_nonneg _)
   have tri:‖(s^2/2) • a‖ ≤ ‖φ s‖ + ‖ψ s‖:=by
    have:(s^2/2) • a = φ s - ψ s:=by simp only [hψ]; abel
    rw [this]; exact norm_sub_le _ _
   rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at tri
   have s2:0 < s^2:=pow_pos s0 2
   have:s^2/2 * ‖a‖ ≤ s^2 * (2 * ε):=by
    have e:ε * s * s = ε * s^2:=by ring
    rw [e] at m
    linarith
   have:s^2 * ‖a‖ ≤ s^2 * (4 * ε):=by linarith
   exact le_of_mul_le_mul_left this s2
  refine norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε ε0 => ?_)
  have:=key (ε/8) (by positivity)
  linarith
 have sym:∀ u v,D u v = D v u:=fun u v =>
  (c2.isSymmSndFDerivAt (by simp)) u v
 refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
 have split:∀ w:ℝ × ℝ,w = w.1 • ((1:ℝ),(0:ℝ)) + w.2 • ((0:ℝ),(1:ℝ)):=by
  intro w; ext <;> simp
 have C':D (0,1) (1,0) = 0:=by rw [sym,A]; rfl
 have E:D (0,1) v = 0:=by
  rw [split v,map_add,map_smul,map_smul,C',B,smul_zero,smul_zero,add_zero]
 rw [split u,map_add,map_smul,map_smul,A,smul_zero,zero_add,
  ContinuousLinearMap.smul_apply,E,smul_zero]
 rfl
lemma glue {e:ℝ × ℝ -> F} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (ce:ContDiffOn ℝ 2 e U)
 {C:ℝ} (b:∀ q ∈ U,‖e q‖ ≤ C * |q.2| ^ 3):ContDiffOn ℝ 2 (upper e) U:=by
 have J:=fun q hq n => line_jets hU ce b (q:=q) hq n
 have c1:ContDiffOn ℝ 1 (fderiv ℝ e) U:=ce.fderiv_of_isOpen hU (by norm_num)
 have d1:∀ q ∈ U,HasFDerivAt e (fderiv ℝ e q) q:=fun q hq =>
  ((ce.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
 have d2:∀ q ∈ U,HasFDerivAt (fderiv ℝ e) (fderiv ℝ (fderiv ℝ e) q) q:=fun q hq =>
  ((c1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
 have D1:∀ q ∈ U,HasFDerivAt (upper e) (upper (fderiv ℝ e) q) q:=fun q hq =>
  upper_deriv hU d1 (fun q hq n => (J q hq n).1) (fun q hq n => (J q hq n).2.1) hq
 have D2:∀ q ∈ U,HasFDerivAt (upper (fderiv ℝ e)) (upper (fderiv ℝ (fderiv ℝ e)) q) q:=
  fun q hq => upper_deriv hU d2 (fun q hq n => (J q hq n).2.1) (fun q hq n => (J q hq n).2.2) hq
 have C2:ContinuousOn (upper (fderiv ℝ (fderiv ℝ e))) U:=
  upper_cont hU ((c1.fderiv_of_isOpen (m:=0) hU (by norm_num)).continuousOn)
   (fun q hq n => (J q hq n).2.2)
 have E2:ContDiffOn ℝ 1 (upper (fderiv ℝ e)) U:=by
  rw [show (1:WithTop ℕ∞) = 0 + 1 from by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun q hq => (D2 q hq).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact C2.congr (fun q hq => (D2 q hq).fderiv)
 rw [show (2:WithTop ℕ∞) = 1 + 1 from by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hU]
 refine ⟨fun q hq => (D1 q hq).differentiableAt.differentiableWithinAt,by simp,?_⟩
 exact E2.congr (fun q hq => (D1 q hq).fderiv)
end Glue
noncomputable def bmp (x:ℝ):ℝ:=x^2 * Real.smoothTransition (1 - x^2)
structure Prf (w a:ℝ -> ℝ):Prop where
 C:ContDiff ℝ 2 w
 d:∀ x,HasDerivAt w (a x) x
 odd:∀ x,w (-x) = -w x
 id:∀ x,1 ≤ x -> w x = x
 mono:StrictMono w
 zero:w 0 = 0
 le:∃ L:ℝ,∀ x,|w x| ≤ L * |x|^3
lemma prf_ex:∃ w a:ℝ -> ℝ,Prf w a:=by
 set st:=Real.smoothTransition with hst
 have cb:ContDiff ℝ 2 bmp:=by
  unfold bmp
  exact (contDiff_id.pow 2).mul (Real.smoothTransition.contDiff.comp
   (contDiff_const.sub (contDiff_id.pow 2)))
 have cs:ContDiff ℝ 2 (fun x:ℝ => st (x^2)):=
  Real.smoothTransition.contDiff.comp (contDiff_id.pow 2)
 have ib:0 < ∫ x in (0:ℝ)..1,bmp x:=by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (cb.continuous.intervalIntegrable _ _)
   (fun x hx => ?_) one_pos
  exact mul_pos (pow_pos hx.1 2)
   (Real.smoothTransition.pos_of_pos (by nlinarith [hx.1,hx.2]))
 have is1:∫ x in (0:ℝ)..1,st (x^2) < 1:=by
  have h:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
   (f:=fun x:ℝ => st (x^2)) (g:=fun _ => (1:ℝ)) one_pos cs.continuous.continuousOn
   continuousOn_const (fun x _ => Real.smoothTransition.le_one _)
   ⟨0,left_mem_Icc.2 zero_le_one,by simp [hst,Real.smoothTransition.zero]⟩
  simpa using h
 set μ:=(1 - ∫ x in (0:ℝ)..1,st (x^2)) / ∫ x in (0:ℝ)..1,bmp x with hμ
 have μ0:0 < μ:=div_pos (by linarith) ib
 set a:ℝ -> ℝ:=fun x => st (x^2) + μ * bmp x with ha
 have ca:ContDiff ℝ 2 a:=cs.add (contDiff_const.mul cb)
 set w:ℝ -> ℝ:=prim a with hw
 have dw:∀ x,HasDerivAt w (a x) x:=prim_deriv ca.continuous
 have even:∀ x,a (-x) = a x:=fun x => by simp [ha,bmp]
 have apos:∀ x,x ≠ 0 -> 0 < a x:=by
  intro x hx
  have x2:0 < x^2:=by positivity
  have p:0 < st (x^2):=Real.smoothTransition.pos_of_pos x2
  have:0 ≤ bmp x:=mul_nonneg x2.le (Real.smoothTransition.nonneg _)
  have:=mul_nonneg μ0.le this
  simp only [ha]; linarith
 have w0:w 0 = 0:=by simp [hw,prim]
 have odd:∀ x,w (-x) = -w x:=by
  intro x
  simp only [hw,prim]
  have h:=intervalIntegral.integral_comp_neg (f:=a) (a:=0) (b:=x)
  simp only [even,neg_zero] at h
  rw [h,intervalIntegral.integral_symm]
 have w1:w 1 = 1:=by
  simp only [hw,prim,ha]
  rw [intervalIntegral.integral_add (cs.continuous.intervalIntegrable _ _)
   ((continuous_const.fun_mul cb.continuous).intervalIntegrable _ _),
   intervalIntegral.integral_const_mul,hμ,div_mul_cancel₀ _ ib.ne']
  ring
 have id1:∀ x,1 ≤ x -> w x = x:=by
  intro x hx
  have h:w x = w 1 + ∫ u in (1:ℝ)..x,a u:=by
   simp only [hw,prim]
   rw [intervalIntegral.integral_add_adjacent_intervals (ca.continuous.intervalIntegrable _ _)
    (ca.continuous.intervalIntegrable _ _)]
  have c:∫ u in (1:ℝ)..x,a u = ∫ _ in (1:ℝ)..x,(1:ℝ):=by
   refine intervalIntegral.integral_congr (fun u hu => ?_)
   rw [uIcc_of_le hx] at hu
   have u2:1 ≤ u^2:=by nlinarith [hu.1]
   have e1:st (u^2) = 1:=Real.smoothTransition.one_of_one_le u2
   have e2:bmp u = 0:=by
    unfold bmp
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
   simp only [ha,e1,e2,mul_zero,add_zero]
  rw [h,w1,c,intervalIntegral.integral_const,smul_eq_mul]; ring
 have mono:StrictMono w:=by
  have cw:Continuous w:=continuous_iff_continuousAt.2 fun x => (dw x).continuousAt
  have m1:StrictMonoOn w (Ici 0):=by
   refine strictMonoOn_of_deriv_pos (convex_Ici 0) cw.continuousOn (fun x hx => ?_)
   rw [interior_Ici] at hx
   rw [(dw x).deriv]; exact apos x (ne_of_gt hx)
  have m2:StrictMonoOn w (Iic 0):=by
   refine strictMonoOn_of_deriv_pos (convex_Iic 0) cw.continuousOn (fun x hx => ?_)
   rw [interior_Iic] at hx
   rw [(dw x).deriv]; exact apos x (ne_of_lt hx)
  exact StrictMonoOn.Iic_union_Ici m2 m1
 have cw2:ContDiff ℝ 2 w:=by
  have e:deriv w = a:=funext fun x => (dw x).deriv
  have h3:ContDiff ℝ (2+1) w:=contDiff_succ_iff_deriv.2
   ⟨fun x => (dw x).differentiableAt,by simp,by rw [e]; exact ca⟩
  exact h3.of_le (by norm_num)
 obtain ⟨B,Bp,B1,-⟩:=st_bounds
 have abnd:∀ x,|a x| ≤ (B + μ) * x^2:=by
  intro x
  have s1:st (x^2) ≤ B * x^2:=st_le B1 (sq_nonneg x)
  have b1:bmp x ≤ x^2:=mul_le_of_le_one_right (sq_nonneg x) (Real.smoothTransition.le_one _)
  have b0:0 ≤ bmp x:=mul_nonneg (sq_nonneg x) (Real.smoothTransition.nonneg _)
  have s0:0 ≤ st (x^2):=Real.smoothTransition.nonneg _
  simp only [ha]
  rw [abs_of_nonneg (add_nonneg s0 (mul_nonneg μ0.le b0)),add_mul]
  exact add_le_add s1 (mul_le_mul_of_nonneg_left b1 μ0.le)
 refine ⟨w,a,⟨cw2,dw,odd,id1,mono,w0,B + μ,fun x => ?_⟩⟩
 have m:=(convex_uIcc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
  (f:=w) (f':=a) (C:=(B + μ) * |x|^2) (fun y _ => (dw y).hasDerivWithinAt) (fun y hy => by
   rw [Real.norm_eq_abs]
   refine le_trans (abnd y) (mul_le_mul_of_nonneg_left ?_ (add_pos Bp μ0).le)
   have:|y| ≤ |x|:=by
    have:=abs_sub_left_of_mem_uIcc hy
    simpa using this
   rw [<-sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  left_mem_uIcc right_mem_uIcc
 rw [w0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at m
 have e:(B + μ) * |x|^2 * |x| = (B + μ) * |x|^3:=by ring
 rwa [e] at m
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
structure Par (M lam lam' lam'':ℝ -> ℝ):Prop where
 d1:∀ t,HasDerivAt lam (lam' t) t
 d2:∀ t,HasDerivAt lam' (lam'' t) t
 cm:Continuous lam''
 lo:∀ t ≤ 0,lam t = 0
 hi:∀ t,1 ≤ t -> lam t = 1
 mono:StrictMonoOn lam (Icc 0 1)
 le:∃ C:ℝ,∀ t ∈ Ioo (0:ℝ) 1,|lam' t| ≤ C * M t ∧ |lam'' t| ≤ C * M t
lemma par_ex {M:ℝ -> ℝ} (hM:ContinuousOn M (Ioo 0 1)) (hp:∀ t ∈ Ioo (0:ℝ) 1,0 < M t)
 (h1:∀ t ∈ Ioo (0:ℝ) 1,M t ≤ 1):∃ lam lam' lam'':ℝ -> ℝ,Par M lam lam' lam'':=by
 obtain ⟨ν,ν',c,c',d,b,z⟩:=bump_ex hM hp h1
 set N:=prim ν 1 with hN
 have Np:0 < N:=by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (c.intervalIntegrable _ _)
   (fun x hx => (b x hx).1) one_pos
 have z0:∀ s ≤ 0,ν s = 0:=fun s hs => z s (fun h => absurd h.1 (not_lt.2 hs))
 have lo:∀ t ≤ 0,prim ν t = 0:=fun t ht => prim_zero_of z0 ht
 have hi:∀ t,1 ≤ t -> prim ν t = N:=by
  intro t ht
  have h:prim ν t = prim ν 1 + ∫ u in (1:ℝ)..t,ν u:=by
   unfold prim
   rw [intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _)]
  have e:∫ u in (1:ℝ)..t,ν u = ∫ _ in (1:ℝ)..t,(0:ℝ):=by
   refine intervalIntegral.integral_congr (fun u hu => ?_)
   rw [uIcc_of_le ht] at hu
   exact z u (fun h => absurd h.2 (not_lt.2 hu.1))
  rw [h,e,intervalIntegral.integral_zero,add_zero]
 have D1:∀ t,HasDerivAt (fun t => prim ν t / N) (ν t / N) t:=fun t =>
  (prim_deriv c t).div_const N
 refine ⟨_,_,_,⟨D1,fun t => (d t).div_const N,c'.div_const N,
  fun t ht => by rw [lo t ht,zero_div],fun t ht => by rw [hi t ht,div_self Np.ne'],?_,
  1 / N,fun t ht => ?_⟩⟩
 · refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_iff_continuousAt.2 fun s => (D1 s).continuousAt).continuousOn (fun x hx => ?_)
   rw [interior_Icc] at hx
   rw [(D1 x).deriv]
   exact div_pos (b x hx).1 Np
 · obtain ⟨p,le,le'⟩:=b t ht
   rw [abs_div,abs_div,abs_of_pos p,abs_of_pos Np,one_div_mul_eq_div]
   exact ⟨div_le_div_of_nonneg_right le Np.le,div_le_div_of_nonneg_right le' Np.le⟩
lemma deriv_fill {g g':ℝ -> ℝ} {s:Set ℝ} (hs:s.Finite) (d:∀ x,x ∉ s -> HasDerivAt g (g' x) x)
 (c:Continuous g) (c':Continuous g') (x:ℝ):HasDerivAt g (g' x) x:=by
 by_cases hx:x ∈ s
 swap
 · exact d x hx
 have:(s \ {x})ᶜ ∈ 𝓝 x:=
  ((hs.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
 obtain ⟨r,r0,hr⟩:=Metric.mem_nhds_iff.1 this
 set f:ℝ -> ℝ:=fun y => g y - g' x * y with hf
 have out:∀ z ∈ univ ∩ ball x r,z ≠ x -> HasDerivAt f (g' z - g' x) z:=by
  intro z hz hzx
  have zs:z ∉ s:=fun h => hr hz.2 ⟨h,by simpa using hzx⟩
  have:=(d z zs).sub ((hasDerivAt_id z).const_mul (g' x))
  rwa [mul_one] at this
 have h:=fderiv_zero_of_tendsto (S:=univ) convex_univ (mem_univ x) r0 (f:=f)
  (f':=fun z => ContinuousLinearMap.toSpanSingleton ℝ (g' z - g' x))
  (fun z hz hzx => (out z hz hzx).hasFDerivAt.hasFDerivWithinAt)
  ((c.sub (continuous_const.mul continuous_id)).continuousWithinAt) (by
   have t:Tendsto (fun z => g' z - g' x) (𝓝 x) (𝓝 0):=by
    have:=(c'.tendsto x).sub_const (g' x)
    rwa [sub_self] at this
   have:=(ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ) (E:=ℝ)).continuous.tendsto 0
   rw [map_zero] at this
   exact (this.comp t).mono_left nhdsWithin_le_nhds)
 have h':HasFDerivAt f (0:ℝ →L[ℝ] ℝ) x:=
  h.hasFDerivAt (inter_mem univ_mem (ball_mem_nhds x r0))
 have h'':HasDerivAt f 0 x:=by
  have:=h'.hasDerivAt
  simpa using this
 have:=h''.add ((hasDerivAt_id x).const_mul (g' x))
 rw [zero_add,mul_one] at this
 refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
 simp [hf]
lemma lift {φ M lam lam' lam'':ℝ -> ℝ} (cφ:ContinuousOn φ (Icc 0 1))
 (mφ:StrictMonoOn φ (Icc 0 1))
 (s:∀ t ∈ Ioo (0:ℝ) 1,ContDiffAt ℝ 2 φ t ∧ 0 < deriv φ t)
 (P:Par M lam lam' lam'')
 (hM:∀ t ∈ Ioo (0:ℝ) 1,
  M t ≤ t * (1-t) * (min 1 (deriv φ t) ^ 3 / (1 + |deriv (deriv φ) t|)))
 (M0:∀ t ∈ Ioo (0:ℝ) 1,0 ≤ M t) :
 ∃ c:ℝ -> ℝ,ContDiff ℝ 2 c ∧ (∀ t ∈ Icc (0:ℝ) 1,c (φ t) = lam t) ∧ (∀ θ ≤ φ 0,c θ = 0) ∧
  (∀ θ,φ 1 ≤ θ -> c θ = 1):=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have z1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 have lt01:φ 0 < φ 1:=mφ z0 z1 one_pos
 have img:φ '' Icc 0 1 = Icc (φ 0) (φ 1):=by
  refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one cφ)
  rintro y ⟨t,ht,rfl⟩
  exact ⟨mφ.monotoneOn z0 ht ht.1,mφ.monotoneOn ht z1 ht.2⟩
 set inv:=invFunOn φ (Icc 0 1) with hinv
 have ic:ContinuousOn inv (Icc (φ 0) (φ 1)):=by
  rw [<-img]; exact continuousOn_invFunOn_compact isCompact_Icc cφ mφ.injOn
 have il:∀ t ∈ Icc (0:ℝ) 1,inv (φ t) = t:=fun t ht => mφ.injOn.leftInvOn_invFunOn ht
 set cl:ℝ -> ℝ:=fun θ => max (φ 0) (min θ (φ 1)) with hcl
 have clc:Continuous cl:=by fun_prop
 have clm:∀ θ,cl θ ∈ Icc (φ 0) (φ 1):=fun θ =>
  ⟨le_max_left _ _,max_le lt01.le (min_le_right _ _)⟩
 set τ:ℝ -> ℝ:=fun θ => inv (cl θ) with hτ
 have τm:∀ θ,τ θ ∈ Icc (0:ℝ) 1:=by
  intro θ
  have:cl θ ∈ φ '' Icc 0 1:=by rw [img]; exact clm θ
  exact invFunOn_mem this
 have τc:Continuous τ:=ic.comp_continuous clc clm
 have τlo:∀ θ ≤ φ 0,τ θ = 0:=by
  intro θ h
  have:cl θ = φ 0:=by
   simp only [hcl,min_eq_left (le_trans h lt01.le)]; exact max_eq_left h
  simp only [hτ,this,il 0 z0]
 have τhi:∀ θ,φ 1 ≤ θ -> τ θ = 1:=by
  intro θ h
  have:cl θ = φ 1:=by
   simp only [hcl,min_eq_right h]; exact max_eq_right lt01.le
  simp only [hτ,this,il 1 z1]
 have τin:∀ θ ∈ Ioo (φ 0) (φ 1),τ θ ∈ Ioo (0:ℝ) 1 ∧ φ (τ θ) = θ:=by
  intro θ h
  have e:cl θ = θ:=by
   simp only [hcl,min_eq_left h.2.le]; exact max_eq_right h.1.le
  have mem:θ ∈ φ '' Icc 0 1:=by rw [img]; exact Ioo_subset_Icc_self h
  have e1:φ (τ θ) = θ:=by simp only [hτ,e]; exact invFunOn_eq mem
  have m:=τm θ
  refine ⟨⟨lt_of_le_of_ne m.1 fun c => ?_,lt_of_le_of_ne m.2 fun c => ?_⟩,e1⟩
  · rw [<-c] at e1; exact h.1.ne e1
  · rw [c] at e1; exact h.2.ne' e1
 set D1:=deriv φ with hD1
 set D2:=deriv D1 with hD2
 have cD:∀ t ∈ Ioo (0:ℝ) 1,ContinuousAt D1 t ∧ ContinuousAt D2 t:=by
  intro t ht
  have h2:=(s t ht).1
  obtain ⟨u0,hu0,hu1⟩:=h2.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨u,vu,ou,tu⟩:=_root_.mem_nhds_iff.1 hu0
  have hu:=hu1.mono vu
  have a:ContDiffOn ℝ 1 D1 u:=hu.deriv_of_isOpen ou (by norm_num)
  have b:ContDiffOn ℝ 0 D2 u:=a.deriv_of_isOpen ou (by norm_num)
  exact ⟨a.continuousOn.continuousAt (ou.mem_nhds tu),
   b.continuousOn.continuousAt (ou.mem_nhds tu)⟩
 obtain ⟨C,hC⟩:=P.le
 set F1:ℝ -> ℝ:=fun t => if t ∈ Ioo (0:ℝ) 1 then lam' t / D1 t else 0 with hF1
 set F2:ℝ -> ℝ:=fun t => if t ∈ Ioo (0:ℝ) 1 then
  lam'' t / D1 t ^ 2 - lam' t * D2 t / D1 t ^ 3 else 0 with hF2
 have bnd:∀ t ∈ Ioo (0:ℝ) 1,|F1 t| ≤ |C| * (t * (1-t)) ∧ |F2 t| ≤ 2 * |C| * (t * (1-t)):=by
  intro t ht
  have d0:0 < D1 t:=(s t ht).2
  set x:=D1 t with hx
  set y:=|D2 t| with hy
  have y0:0 ≤ y:=abs_nonneg _
  have q0:0 ≤ t * (1-t):=mul_nonneg ht.1.le (by linarith [ht.2])
  set mn:=min 1 x with hmn
  have mn0:0 < mn:=lt_min one_pos d0
  have mn1:mn ≤ 1:=min_le_left _ _
  have mnx:mn ≤ x:=min_le_right _ _
  have p31:mn^3 ≤ x:=le_trans (pow_le_of_le_one mn0.le mn1 (by norm_num)) mnx
  have p32:mn^3 ≤ x^2:=le_trans (pow_le_pow_of_le_one mn0.le mn1 (by norm_num:2 ≤ 3))
   (pow_le_pow_left₀ mn0.le mnx 2)
  have p33:mn^3 ≤ x^3:=pow_le_pow_left₀ mn0.le mnx 3
  have y1:(0:ℝ) < 1 + y:=by linarith
  have Mb:M t * (1 + y) ≤ t * (1-t) * mn^3:=by
   have:=hM t ht
   rw [<-hx,<-hy,<-hmn,<-mul_div_assoc,le_div_iff₀ y1] at this
   exact this
  have M0':=M0 t ht
  have MM:M t ≤ t * (1-t) * mn^3:=le_trans
   (le_mul_of_one_le_right M0' (by linarith)) Mb
  have CM:∀ z:ℝ,|z| ≤ C * M t -> |z| ≤ |C| * M t:=fun z h =>
   le_trans h (mul_le_mul_of_nonneg_right (le_abs_self C) M0')
  have e1:=CM _ (hC t ht).1
  have e2:=CM _ (hC t ht).2
  have C0:=abs_nonneg C
  constructor
  · simp only [hF1,if_pos ht,<-hx]
    rw [abs_div,abs_of_pos d0,div_le_iff₀ d0]
    refine le_trans e1 ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans MM (mul_le_mul_of_nonneg_left p31 q0)) C0
  · simp only [hF2,if_pos ht,<-hx]
    have a:|lam'' t / x^2| ≤ |C| * (t * (1-t)):=by
     rw [abs_div,abs_of_pos (pow_pos d0 2),div_le_iff₀ (pow_pos d0 2)]
     refine le_trans e2 ?_
     rw [mul_assoc]
     exact mul_le_mul_of_nonneg_left (le_trans MM (mul_le_mul_of_nonneg_left p32 q0)) C0
    have b:|lam' t * D2 t / x^3| ≤ |C| * (t * (1-t)):=by
     rw [abs_div,abs_mul,<-hy,abs_of_pos (pow_pos d0 3),div_le_iff₀ (pow_pos d0 3)]
     refine le_trans (mul_le_mul_of_nonneg_right e1 y0) ?_
     have:M t * y ≤ t * (1-t) * x^3:=by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith:y ≤ 1 + y) M0') ?_
      exact le_trans Mb (mul_le_mul_of_nonneg_left p33 q0)
     have:=mul_le_mul_of_nonneg_left this C0
     rw [mul_assoc |C| (t * (1-t)),mul_assoc |C| (M t)]
     exact this
    have:=abs_sub (lam'' t / x^2) (lam' t * D2 t / x^3)
    linarith
 have cont:∀ (F:ℝ -> ℝ) (K:ℝ),(∀ t ∉ Ioo (0:ℝ) 1,F t = 0) →
  (∀ t ∈ Ioo (0:ℝ) 1,|F t| ≤ K * (t * (1-t))) -> (∀ t ∈ Ioo (0:ℝ) 1,ContinuousAt F t) →
  ContinuousOn F (Icc 0 1):=by
  intro F K o b c t ht
  by_cases h:t ∈ Ioo (0:ℝ) 1
  · exact (c t h).continuousWithinAt
  have e:t = 0 ∨ t = 1:=by
   rcases eq_or_lt_of_le ht.1 with a | a
   · exact Or.inl a.symm
   · exact Or.inr (le_antisymm ht.2 (not_lt.1 fun c => h ⟨a,c⟩))
  have q:t * (1-t) = 0:=by rcases e with e | e <;> rw [e] <;> ring
  rw [ContinuousWithinAt,o t h]
  have l:Tendsto (fun u => |K| * (u * (1-u))) (𝓝[Icc 0 1] t) (𝓝 0):=by
   have:Continuous fun u:ℝ => |K| * (u * (1-u)):=by fun_prop
   have:=(this.tendsto t).mono_left (nhdsWithin_le_nhds (s:=Icc (0:ℝ) 1))
   rwa [q,mul_zero] at this
  refine squeeze_zero_norm' ?_ l
  filter_upwards [self_mem_nhdsWithin] with u hu
  by_cases hu':u ∈ Ioo (0:ℝ) 1
  · refine le_trans (b u hu') (mul_le_mul_of_nonneg_right (le_abs_self K) ?_)
    exact mul_nonneg hu'.1.le (by linarith [hu'.2])
  · rw [o u hu',norm_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg hu.1 (by linarith [hu.2]))
 have cl':Continuous lam':=continuous_iff_continuousAt.2 fun t => (P.d2 t).continuousAt
 have F1c:ContinuousOn F1 (Icc 0 1):=by
  refine cont F1 |C| (fun t ht => if_neg ht) (fun t ht => (bnd t ht).1) (fun t ht => ?_)
  have e:(fun t => lam' t / D1 t) =ᶠ[𝓝 t] F1:=by
   filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
   exact (if_pos hu).symm
  exact (cl'.continuousAt.div (cD t ht).1 (s t ht).2.ne').congr e
 have F2c:ContinuousOn F2 (Icc 0 1):=by
  refine cont F2 (2 * |C|) (fun t ht => if_neg ht) (fun t ht => (bnd t ht).2) (fun t ht => ?_)
  have e:(fun t => lam'' t / D1 t ^ 2 - lam' t * D2 t / D1 t ^ 3) =ᶠ[𝓝 t] F2:=by
   filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
   exact (if_pos hu).symm
  have d0:=(s t ht).2.ne'
  exact ((P.cm.continuousAt.div ((cD t ht).1.pow 2) (pow_ne_zero 2 d0)).sub
   ((cl'.continuousAt.mul (cD t ht).2).div ((cD t ht).1.pow 3) (pow_ne_zero 3 d0))).congr e
 have lc:Continuous lam:=continuous_iff_continuousAt.2 fun t => (P.d1 t).continuousAt
 set c:ℝ -> ℝ:=fun θ => lam (τ θ) with hc
 set c1:ℝ -> ℝ:=fun θ => F1 (τ θ) with hc1
 set c2:ℝ -> ℝ:=fun θ => F2 (τ θ) with hc2
 have cc:Continuous c:=lc.comp τc
 have cc1:Continuous c1:=F1c.comp_continuous τc τm
 have cc2:Continuous c2:=F2c.comp_continuous τc τm
 have fin:({φ 0,φ 1}:Set ℝ).Finite:=toFinite _
 have three:∀ x,x ∉ ({φ 0,φ 1}:Set ℝ) →
  x < φ 0 ∨ x ∈ Ioo (φ 0) (φ 1) ∨ φ 1 < x:=by
  intro x hx
  rw [mem_insert_iff,mem_singleton_iff,not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h | h
  · exact Or.inl h
  rcases lt_or_gt_of_ne hx.2 with h' | h'
  · exact Or.inr (Or.inl ⟨h,h'⟩)
  · exact Or.inr (Or.inr h')
 have out:∀ x,x < φ 0 ∨ φ 1 < x -> HasDerivAt c 0 x ∧ HasDerivAt c1 0 x ∧ c1 x = 0 ∧
  c2 x = 0:=by
  intro x hx
  have e:∃ v ∈ ({0,1}:Set ℝ),∀ᶠ y in 𝓝 x,τ y = v:=by
   rcases hx with h | h
   · exact ⟨0,Or.inl rfl,by
      filter_upwards [eventually_lt_nhds h] with y hy using τlo y hy.le⟩
   · exact ⟨1,Or.inr rfl,by
      filter_upwards [eventually_gt_nhds h] with y hy using τhi y hy.le⟩
  obtain ⟨v,hv,e⟩:=e
  have vn:v ∉ Ioo (0:ℝ) 1:=by
   rcases hv with h | h
   · rw [h]; exact fun c => lt_irrefl _ c.1
   · rw [mem_singleton_iff] at h; rw [h]; exact fun c => lt_irrefl _ c.2
  have v1:F1 v = 0:=if_neg vn
  have v2:F2 v = 0:=if_neg vn
  have ex:τ x = v:=e.self_of_nhds
  refine ⟨(hasDerivAt_const x (lam v)).congr_of_eventuallyEq ?_,
   (hasDerivAt_const x (F1 v)).congr_of_eventuallyEq ?_,by simp [hc1,ex,v1],
   by simp [hc2,ex,v2]⟩
  · filter_upwards [e] with y hy; simp [hc,hy]
  · filter_upwards [e] with y hy; simp [hc1,hy]
 have inn:∀ x ∈ Ioo (φ 0) (φ 1),HasDerivAt c (c1 x) x ∧ HasDerivAt c1 (c2 x) x:=by
  intro x hx
  obtain ⟨t01,e⟩:=τin x hx
  set t:=τ x with ht
  have d0:D1 t ≠ 0:=(s t t01).2.ne'
  have h2:=(s t t01).1
  have dφ:HasDerivAt φ (D1 t) t:=(h2.differentiableAt (by simp)).hasDerivAt
  have dτ:HasDerivAt τ (D1 t)⁻¹ x:=by
   refine HasDerivAt.of_local_left_inverse (f:=φ) τc.continuousAt (ht ▸ dφ) d0 ?_
   filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (τin y hy).2
  have dD:HasDerivAt D1 (D2 t) t:=by
   obtain ⟨u0,hu0,hu1⟩:=h2.contDiffOn (m:=2) le_rfl (by simp)
   obtain ⟨u,vu,ou,tu⟩:=_root_.mem_nhds_iff.1 hu0
   have hu:=hu1.mono vu
   have a:ContDiffOn ℝ 1 D1 u:=hu.deriv_of_isOpen ou (by norm_num)
   exact ((a.differentiableOn (by simp)).differentiableAt (ou.mem_nhds tu)).hasDerivAt
  have ev:∀ᶠ y in 𝓝 x,τ y ∈ Ioo (0:ℝ) 1:=by
   filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (τin y hy).1
  constructor
  · have h:=((ht ▸ P.d1 t:HasDerivAt lam (lam' t) (τ x))).comp x dτ
    refine h.congr_deriv ?_
    simp only [hc1,<-ht,hF1,if_pos t01,div_eq_mul_inv]
  · have a:HasDerivAt (fun y => lam' (τ y)) (lam'' t * (D1 t)⁻¹) x:=
     ((ht ▸ P.d2 t:HasDerivAt lam' (lam'' t) (τ x))).comp x dτ
    have b:HasDerivAt (fun y => D1 (τ y)) (D2 t * (D1 t)⁻¹) x:=
     ((ht ▸ dD:HasDerivAt D1 (D2 t) (τ x))).comp x dτ
    have q:=a.div b (by rw [<-ht]; exact d0)
    have e1:c1 =ᶠ[𝓝 x] fun y => lam' (τ y) / D1 (τ y):=by
     filter_upwards [ev] with y hy
     simp only [hc1,hF1,if_pos hy]
    refine (q.congr_of_eventuallyEq e1).congr_deriv ?_
    simp only [hc2,<-ht,hF2,if_pos t01]
    field_simp
 have H1:∀ x,HasDerivAt c (c1 x) x:=by
  refine deriv_fill fin (fun x hx => ?_) cc cc1
  rcases three x hx with h | h | h
  · rw [(out x (Or.inl h)).2.2.1]; exact (out x (Or.inl h)).1
  · exact (inn x h).1
  · rw [(out x (Or.inr h)).2.2.1]; exact (out x (Or.inr h)).1
 have H2:∀ x,HasDerivAt c1 (c2 x) x:=by
  refine deriv_fill fin (fun x hx => ?_) cc1 cc2
  rcases three x hx with h | h | h
  · rw [(out x (Or.inl h)).2.2.2]; exact (out x (Or.inl h)).2.1
  · exact (inn x h).2
  · rw [(out x (Or.inr h)).2.2.2]; exact (out x (Or.inr h)).2.1
 have C2:ContDiff ℝ 2 c:=by
  have a:ContDiff ℝ 1 c1:=by
   refine contDiff_one_iff_deriv.2 ⟨fun x => (H2 x).differentiableAt,?_⟩
   have:deriv c1 = c2:=funext fun x => (H2 x).deriv
   rw [this]; exact cc2
  rw [show (2:WithTop ℕ∞) = 1 + 1 from by norm_num]
  refine contDiff_succ_iff_deriv.2 ⟨fun x => (H1 x).differentiableAt,by simp,?_⟩
  have:deriv c = c1:=funext fun x => (H1 x).deriv
  rwa [this]
 refine ⟨c,C2,fun t ht => ?_,fun θ h => ?_,fun θ h => ?_⟩
 · have:cl (φ t) = φ t:=by
    have a:φ 0 ≤ φ t:=mφ.monotoneOn z0 ht ht.1
    have b:φ t ≤ φ 1:=mφ.monotoneOn ht z1 ht.2
    simp only [hcl,min_eq_left b]; exact max_eq_right a
   simp only [hc,hτ,this,il t ht]
 · simp only [hc,τlo θ h]; exact P.lo 0 le_rfl
 · simp only [hc,τhi θ h]; exact P.hi 1 le_rfl
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
def Sec:Set ℂ:={z | 0 ≤ z.im ∧ z.im ≤ √3 * z.re ∧ normSq z ≤ 1}
def Bd:Set ℂ:={z | z ∈ Sec ∧ (z.im = 0 ∨ z.im = √3 * z.re ∨ normSq z = 1)}
def Int0:Set ℂ:={z | 0 < z.im ∧ z.im < √3 * z.re ∧ normSq z < 1}
noncomputable def c0:ℂ:=((√3 / 4:ℝ):ℂ) + ((1/4:ℝ):ℂ) * I
lemma c0_re:c0.re = √3 / 4:=by simp [c0]
lemma c0_im:c0.im = 1/4:=by simp [c0]
lemma c0_int:c0 ∈ Int0:=by
 have h:√3 * √3 = 3:=Real.mul_self_sqrt (by norm_num)
 refine ⟨by rw [c0_im]; norm_num,?_,?_⟩
 · rw [c0_im,c0_re]; nlinarith
 · rw [normSq_apply,c0_im,c0_re]; nlinarith
lemma Sec_closed:IsClosed Sec:=by
 refine (isClosed_le continuous_const continuous_im).inter
  ((isClosed_le continuous_im (continuous_const.mul continuous_re)).inter
   (isClosed_le continuous_normSq continuous_const))
lemma Sec_norm {z:ℂ} (hz:z ∈ Sec):‖z‖ ≤ 1:=by
 have:=hz.2.2
 rw [normSq_eq_norm_sq] at this
 nlinarith [norm_nonneg z]
lemma int_combo {x:ℂ} (hx:x ∈ Sec) {s:ℝ} (s0:0 ≤ s) (s1:s < 1) :
 c0 + (s:ℂ) * (x - c0) ∈ Int0:=by
 obtain ⟨a1,a2,a3⟩:=c0_int
 obtain ⟨b1,b2,b3⟩:=hx
 have t:0 < 1 - s:=by linarith
 have re:(c0 + (s:ℂ) * (x - c0)).re = (1-s) * c0.re + s * x.re:=by simp; ring
 have im:(c0 + (s:ℂ) * (x - c0)).im = (1-s) * c0.im + s * x.im:=by simp; ring
 refine ⟨?_,?_,?_⟩
 · rw [im]; exact add_pos_of_pos_of_nonneg (mul_pos t a1) (mul_nonneg s0 b1)
 · rw [re,im]
   have h1:=mul_lt_mul_of_pos_left a2 t
   have h2:=mul_le_mul_of_nonneg_left b2 s0
   nlinarith
 · have n0:‖c0‖ < 1:=by
    rw [normSq_eq_norm_sq] at a3; nlinarith [norm_nonneg c0]
   have n1:‖x‖ ≤ 1:=Sec_norm ⟨b1,b2,b3⟩
   have e:c0 + (s:ℂ) * (x - c0) = ((1-s:ℝ):ℂ) * c0 + (s:ℂ) * x:=by push_cast; ring
   have:‖c0 + (s:ℂ) * (x - c0)‖ < 1:=by
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
     abs_of_pos t,abs_of_nonneg s0]
    have h1:=mul_lt_mul_of_pos_left n0 t
    have h2:=mul_le_mul_of_nonneg_left n1 s0
    linarith
   rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (c0 + (s:ℂ) * (x - c0))]
lemma Int0_Sec:Int0 ⊆ Sec:=fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
lemma Bd_not_int {z:ℂ} (h:z ∈ Bd) (hi:z ∈ Int0):False:=by
 obtain ⟨a,b,c⟩:=hi
 rcases h.2 with e | e | e
 · exact a.ne' e
 · exact b.ne e
 · exact c.ne e
lemma c0_notBd:c0 ∉ Bd:=fun h => Bd_not_int h c0_int
lemma ray {z:ℂ} (hz:z ∈ Sec) (hne:z ≠ c0) :
 ∃ x ∈ Bd,∃ s ∈ Ioc (0:ℝ) 1,z = c0 + (s:ℂ) * (x - c0):=by
 have d0:0 < ‖z - c0‖:=norm_pos_iff.2 (sub_ne_zero.2 hne)
 set T:Set ℝ:={u | 0 ≤ u ∧ c0 + (u:ℂ) * (z - c0) ∈ Sec} with hT
 have cl:IsClosed T:=
  isClosed_Ici.inter (Sec_closed.preimage (by fun_prop:Continuous fun u:ℝ =>
   c0 + (u:ℂ) * (z - c0)))
 have bdd:BddAbove T:=by
  refine ⟨2 / ‖z - c0‖,fun u hu => ?_⟩
  have h1:=Sec_norm hu.2
  have h2:‖c0‖ ≤ 1:=Sec_norm (Int0_Sec c0_int)
  have h3:‖(u:ℂ) * (z - c0)‖ ≤ 2:=by
   have:=norm_sub_le (c0 + (u:ℂ) * (z - c0)) c0
   rw [add_sub_cancel_left] at this; linarith
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1] at h3
  rwa [le_div_iff₀ d0]
 have one:(1:ℝ) ∈ T:=by
  refine ⟨zero_le_one,?_⟩
  have:c0 + ((1:ℝ):ℂ) * (z - c0) = z:=by simp
  rwa [this]
 set u:=sSup T with hu
 have um:u ∈ T:=cl.csSup_mem ⟨1,one⟩ bdd
 have u1:1 ≤ u:=le_csSup bdd one
 have up:0 < u:=lt_of_lt_of_le one_pos u1
 set x:=c0 + (u:ℂ) * (z - c0) with hx
 have xB:x ∈ Bd:=by
  refine ⟨um.2,?_⟩
  by_contra h
  rw [not_or,not_or] at h
  obtain ⟨h1,h2,h3⟩:=h
  have xi:x ∈ Int0:=⟨lt_of_le_of_ne um.2.1 (Ne.symm h1),lt_of_le_of_ne um.2.2.1 h2,
   lt_of_le_of_ne um.2.2.2 h3⟩
  have op:IsOpen Int0:=
   (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im (continuous_const.mul continuous_re)).inter
     (isOpen_lt continuous_normSq continuous_const))
  have c:Continuous fun v:ℝ => c0 + (v:ℂ) * (z - c0):=by fun_prop
  have ev:∀ᶠ v:ℝ in 𝓝 u,c0 + (v:ℂ) * (z - c0) ∈ Int0:=c.continuousAt.eventually
   (op.mem_nhds xi)
  obtain ⟨δ,δ0,hδ⟩:=Metric.eventually_nhds_iff.1 ev
  have m:u + δ/2 ∈ T:=by
   refine ⟨by linarith,Int0_Sec (hδ ?_)⟩
   rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos δ0)]; exact half_lt_self δ0
  have:=le_csSup bdd m
  rw [<-hu] at this; linarith
 refine ⟨x,xB,u⁻¹,⟨inv_pos.2 up,inv_le_one_of_one_le₀ u1⟩,?_⟩
 rw [hx,add_sub_cancel_left,<-mul_assoc,<-ofReal_mul,inv_mul_cancel₀ up.ne',ofReal_one,
  one_mul,add_sub_cancel]
noncomputable def angw (a:ℝ) (w:ℂ):ℝ:=a + π + arg (w * exp (-(((a + π:ℝ):ℂ) * I)))
lemma angw_exp {a θ:ℝ} (h:θ ∈ Ioc a (a + 2*π)) {r:ℝ} (hr:0 < r) :
 angw a ((r:ℂ) * exp ((θ:ℂ) * I)) = θ:=by
 unfold angw
 have e:(r:ℂ) * exp ((θ:ℂ) * I) * exp (-(((a + π:ℝ):ℂ) * I))
  = (r:ℂ) * exp (((θ - (a+π):ℝ):ℂ) * I):=by
  rw [mul_assoc,<-exp_add]; congr 2; push_cast; ring
 rw [e,arg_real_mul _ hr,arg_exp_mul_I,toIocMod_eq_self (hp:=Real.two_pi_pos) |>.2]
 · ring
 · constructor <;> linarith [h.1,h.2,Real.pi_pos]
lemma polar_form (a:ℝ) (w:ℂ):(‖w‖:ℂ) * exp ((angw a w:ℂ) * I) = w:=by
 unfold angw
 set e:=exp (-(((a + π:ℝ):ℂ) * I)) with he
 have en:‖e‖ = 1:=by
  rw [he,<-neg_mul,<-ofReal_neg]; exact norm_exp_ofReal_mul_I _
 have h:=norm_mul_exp_arg_mul_I (w * e)
 rw [norm_mul,en,mul_one] at h
 have:(((a + π + arg (w * e):ℝ)):ℂ) * I = (((a + π:ℝ):ℂ) * I) + (arg (w * e):ℂ) * I:=by
  push_cast; ring
 rw [this,exp_add,mul_left_comm,h,he,mul_comm w,<-mul_assoc,<-exp_add,add_neg_cancel,
  exp_zero,one_mul]
lemma angw_mem (a:ℝ) (w:ℂ):angw a w ∈ Ioc a (a + 2*π):=by
 unfold angw
 have h1:=neg_pi_lt_arg (w * exp (-(((a + π:ℝ):ℂ) * I)))
 have h2:=arg_le_pi (w * exp (-(((a + π:ℝ):ℂ) * I)))
 exact ⟨by linarith,by linarith⟩
lemma arg_C2 {w:ℂ} (h:w ∈ slitPlane):ContDiffAt ℝ 2 arg w:=by
 have:arg = fun z => (log z).im:=funext fun z => (log_im z).symm
 rw [this]
 exact imCLM.contDiff.contDiffAt.comp w
  ((contDiffAt_log h).restrict_scalars ℝ)
lemma angle_C2 {Γ:ℝ -> ℂ} (cΓ:ContDiff ℝ 2 Γ) {a:ℝ}
 (z:∀ θ,θ ≤ a ∨ a + 2*π ≤ θ -> Γ θ = 0) :
 ContDiffOn ℝ 2 (fun w => Γ (angw a w)) ({0}ᶜ:Set ℂ):=by
 intro w hw
 refine ContDiffAt.contDiffWithinAt ?_
 have w0:w ≠ 0:=by simpa using hw
 have smooth:∀ (e:ℂ) (b:ℝ),w * e ∈ slitPlane →
  ContDiffAt ℝ 2 (fun y => b + arg (y * e)) w:=by
  intro e b h
  exact contDiffAt_const.add ((arg_C2 h).comp w (contDiffAt_id.mul contDiffAt_const))
 by_cases h:w * exp (-(((a + π:ℝ):ℂ) * I)) ∈ slitPlane
 · exact cΓ.contDiffAt.comp w (smooth _ (a+π) h)
 set b:ℂ -> ℝ:=fun y => a + arg (y * exp (-((a:ℂ) * I))) with hb
 have shift:exp (-((a:ℂ) * I)) = -exp (-(((a + π:ℝ):ℂ) * I)):=by
  have:-(((a + π:ℝ):ℂ) * I) = -((a:ℂ) * I) + -((π:ℂ) * I):=by push_cast; ring
  rw [this,exp_add,exp_neg ((π:ℂ) * I),exp_pi_mul_I]; simp
 have wn:w * exp (-(((a + π:ℝ):ℂ) * I)) ≠ 0:=mul_ne_zero w0 (exp_ne_zero _)
 have hb':w * exp (-((a:ℂ) * I)) ∈ slitPlane:=by
  rw [shift,mul_neg]
  rcases mem_slitPlane_iff.not.1 h |> not_or.1 with ⟨h1,h2⟩
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have im0:(w * exp (-(((a + π:ℝ):ℂ) * I))).im = 0:=not_not.1 h2
  have re0:(w * exp (-(((a + π:ℝ):ℂ) * I))).re ≠ 0:=fun c =>
   wn (Complex.ext c im0)
  rw [neg_re]
  exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) re0)
 have sb:ContDiffAt ℝ 2 b w:=smooth _ a hb'
 have key:(fun y => Γ (angw a y)) =ᶠ[𝓝 w] fun y => Γ (b y) + Γ (b y + 2*π):=by
  have c:ContinuousAt b w:=sb.continuousAt
  have bw:b w = a:=by
   have:arg (w * exp (-((a:ℂ) * I))) = 0:=by
    rw [arg_eq_zero_iff]
    rcases mem_slitPlane_iff.not.1 h |> not_or.1 with ⟨h1,h2⟩
    rw [shift,mul_neg,neg_re,neg_im]
    exact ⟨neg_nonneg.2 (not_lt.1 h1),by rw [not_not.1 h2,neg_zero]⟩
   simp [hb,this]
  have near:∀ᶠ y in 𝓝 w,b y ∈ Ioo (a - π) (a + π) ∧ y ≠ 0:=by
   refine Filter.Eventually.and (c.eventually (p:=fun t => t ∈ Ioo (a - π) (a + π)) ?_)
    (isOpen_ne.mem_nhds w0)
   rw [bw]
   exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [near] with y ⟨hy,y0⟩
  have yp:0 < ‖y‖:=norm_pos_iff.2 y0
  have form:y = (‖y‖:ℂ) * exp ((b y:ℂ) * I):=by
   have h1:=norm_mul_exp_arg_mul_I (y * exp (-((a:ℂ) * I)))
   have en:‖exp (-((a:ℂ) * I))‖ = 1:=by
    rw [<-neg_mul,<-ofReal_neg]; exact norm_exp_ofReal_mul_I _
   rw [norm_mul,en,mul_one] at h1
   have:((b y:ℝ):ℂ) * I = (a:ℂ) * I + (arg (y * exp (-((a:ℂ) * I))):ℂ) * I:=by
    simp only [hb]; push_cast; ring
   rw [this,exp_add,mul_left_comm,h1,mul_comm y,<-mul_assoc,<-exp_add,add_neg_cancel,
    exp_zero,one_mul]
  rcases lt_or_ge a (b y) with g | g
  · have e:angw a y = b y:=by
     conv_lhs => rw [form]
     exact angw_exp ⟨g,by linarith [hy.2,Real.pi_pos]⟩ yp
    rw [e,z (b y + 2*π) (Or.inr (by linarith)),add_zero]
  · have e:angw a y = b y + 2*π:=by
     have f2:y = (‖y‖:ℂ) * exp (((b y + 2*π:ℝ):ℂ) * I):=by
      have:(((b y + 2*π:ℝ)):ℂ) * I = (b y:ℂ) * I + 2 * π * I:=by push_cast; ring
      rw [this,exp_add,exp_two_pi_mul_I,mul_one]; exact form
     conv_lhs => rw [f2]
     exact angw_exp ⟨by linarith [hy.1,Real.pi_pos],by linarith⟩ yp
    rw [e,z (b y) (Or.inl g),zero_add]
 exact ((cΓ.contDiffAt.comp w sb).add (cΓ.contDiffAt.comp w (sb.add contDiffAt_const))
  ).congr_of_eventuallyEq key
lemma cone {Γ:ℝ -> ℂ} (cΓ:ContDiff ℝ 2 Γ) {a:ℝ}
 (z:∀ θ,θ ≤ a ∨ a + 2*π ≤ θ -> Γ θ = 0) (inj:InjOn Γ (Ico a (a + 2*π)))
 (img:Γ '' Icc a (a + 2*π) = Bd) :
 ∃ Ψ:ℂ -> ℂ,ContDiff ℝ 2 Ψ ∧ BijOn Ψ (closedBall 0 1) Sec ∧
  ∀ θ ∈ Icc a (a + 2*π),Ψ (exp ((θ:ℂ) * I)) = Γ θ:=by
 have tp:=Real.two_pi_pos
 set γ:ℂ -> ℂ:=fun w => Γ (angw a w) - c0 with hγ
 have cγ:ContDiffOn ℝ 2 γ (univ \ {0}):=by
  rw [<-compl_eq_univ_sdiff]
  exact (angle_C2 cΓ z).sub contDiffOn_const
 have bnd:∃ M,∀ w ∈ univ ∩ closedBall (0:ℂ) 1,‖γ w‖ ≤ M:=by
  obtain ⟨M,hM⟩:=(isCompact_Icc (a:=a) (b:=a + 2*π)).exists_bound_of_continuousOn
   cΓ.continuous.continuousOn
  refine ⟨M + ‖c0‖,fun w _ => ?_⟩
  have:=hM _ (Ioc_subset_Icc_self (angw_mem a w))
  exact le_trans (norm_sub_le _ _) (add_le_add this le_rfl)
 obtain ⟨k,km,k0,kp,k1,H⟩:=flat_corner (S:=univ) convex_univ isClosed_univ uniqueDiffOn_univ
  (mem_univ (0:ℂ)) (ν:=fun w => normSq w) (γ:=γ) (normSq_C2.contDiffOn) cγ
  continuous_normSq.continuousWithinAt normSq_zero (fun w _ h => normSq_pos.2 h) bnd
 obtain ⟨m,m',m'',P,Sm⟩:=prof_ex km k0 kp k1
 have mC:ContDiff ℝ 2 m:=by
  have h1:ContDiff ℝ 1 m':=by
   refine contDiff_one_iff_deriv.2 ⟨fun s => (P.d2 s).differentiableAt,?_⟩
   have:deriv m' = m'':=funext fun s => (P.d2 s).deriv
   rw [this]; exact P.cm
  rw [show (2:WithTop ℕ∞) = 1 + 1 from by norm_num]
  refine contDiff_succ_iff_deriv.2 ⟨fun s => (P.d1 s).differentiableAt,by simp,?_⟩
  have:deriv m = m':=funext fun s => (P.d1 s).deriv
  rwa [this]
 set Ψ:ℂ -> ℂ:=fun w => c0 + m (normSq w) • γ w with hΨ
 have CΨ:ContDiff ℝ 2 Ψ:=by
  refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun w => ?_)
  rcases eq_or_ne w 0 with h | h
  · rw [h,<-contDiffWithinAt_univ]; exact H m m' m'' Sm
  · exact (mC.contDiffAt.comp w normSq_C2.contDiffAt).smul
     ((angle_C2 cΓ z).contDiffAt (isOpen_compl_singleton.mem_nhds h) |>.sub contDiffAt_const)
 have sq:∀ w:ℂ,w ∈ closedBall (0:ℂ) 1 -> normSq w ∈ Icc (0:ℝ) 1:=by
  intro w hw
  rw [mem_closedBall_zero_iff] at hw
  refine ⟨normSq_nonneg _,?_⟩
  rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
 have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have o1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 have mr:∀ t ∈ Icc (0:ℝ) 1,m t ∈ Icc (0:ℝ) 1:=fun t ht => by
  rw [<-P.m0,<-P.m1]
  exact ⟨P.strict.monotoneOn o0 ht ht.1,by
   rw [P.m1]; rw [<-P.m1]; exact P.strict.monotoneOn ht o1 ht.2⟩
 have mp:∀ t ∈ Icc (0:ℝ) 1,t ≠ 0 -> 0 < m t:=fun t ht h => by
  rw [<-P.m0]; exact P.strict o0 ht (lt_of_le_of_ne ht.1 h.symm)
 have inB:∀ θ ∈ Icc a (a + 2*π),Γ θ ∈ Bd:=fun θ h => img ▸ mem_image_of_mem Γ h
 have gB:∀ w,Γ (angw a w) ∈ Bd:=fun w => inB _ (Ioc_subset_Icc_self (angw_mem a w))
 have form:∀ w,Ψ w = c0 + (m (normSq w):ℂ) * (Γ (angw a w) - c0):=fun w => by
  simp only [hΨ,hγ,real_smul]
 have atz:Ψ 0 = c0:=by rw [form,normSq_zero,P.m0]; simp
 have val:∀ θ ∈ Icc a (a + 2*π),Ψ (exp ((θ:ℂ) * I)) = Γ θ:=by
  intro θ hθ
  have n:normSq (exp ((θ:ℂ) * I)) = 1:=by
   rw [normSq_eq_norm_sq,norm_exp_ofReal_mul_I,one_pow]
  rw [form,n,P.m1,ofReal_one,one_mul,add_sub_cancel]
  rcases eq_or_lt_of_le hθ.1 with h | h
  · have e:angw a (exp ((θ:ℂ) * I)) = a + 2*π:=by
     have e2:exp ((θ:ℂ) * I) = ((1:ℝ):ℂ) * exp (((a + 2*π:ℝ):ℂ) * I):=by
      have:(((a + 2*π:ℝ)):ℂ) * I = (a:ℂ) * I + 2 * π * I:=by push_cast; ring
      rw [this,exp_add,exp_two_pi_mul_I,mul_one,ofReal_one,one_mul,<-h]
     rw [e2]; exact angw_exp ⟨by linarith,le_rfl⟩ one_pos
    rw [e,z _ (Or.inr le_rfl),z θ (Or.inl h.ge)]
  · have e:angw a (exp ((θ:ℂ) * I)) = θ:=by
     have:=angw_exp (a:=a) (θ:=θ) ⟨h,hθ.2⟩ one_pos
     rwa [ofReal_one,one_mul] at this
    rw [e]
 refine ⟨Ψ,CΨ,⟨?_,?_,?_⟩,val⟩
 ·
  intro w hw
  have h:=mr _ (sq w hw)
  rw [form]
  rcases eq_or_lt_of_le h.2 with e | e
  · rw [e,ofReal_one,one_mul,add_sub_cancel]; exact (gB w).1
  · exact Int0_Sec (int_combo (gB w).1 h.1 e)
 ·
  intro w hw w' hw' e
  have h:=mr _ (sq w hw)
  have h':=mr _ (sq w' hw')
  have zero_case:∀ w w':ℂ,w' ∈ closedBall (0:ℂ) 1 -> Ψ 0 = Ψ w' -> w' = 0:=by
   intro _ w' hw' e
   by_contra hne
   have p:=mp _ (sq w' hw') (fun c => hne (normSq_eq_zero.1 c))
   rw [atz,form] at e
   have:(m (normSq w'):ℂ) * (Γ (angw a w') - c0) = 0:=by
    have:=congrArg (fun t => t - c0) e
    simpa using this.symm
   rcases mul_eq_zero.1 this with q | q
   · exact p.ne' (by exact_mod_cast q)
   · exact c0_notBd (sub_eq_zero.1 q ▸ gB w')
  by_cases h0:w = 0
  · rw [h0] at e ⊢; exact (zero_case 0 w' hw' e).symm
  by_cases h0':w' = 0
  · rw [h0'] at e ⊢; exact zero_case 0 w hw e.symm
  have p:=mp _ (sq w hw) (fun c => h0 (normSq_eq_zero.1 c))
  have p':=mp _ (sq w' hw') (fun c => h0' (normSq_eq_zero.1 c))
  rw [form,form] at e
  replace e:=add_left_cancel e
  have key:∀ (s t:ℝ) (x y:ℂ),0 < s -> s < t -> t ≤ 1 -> x ∈ Bd -> y ∈ Bd →
   (s:ℂ) * (x - c0) = (t:ℂ) * (y - c0) -> False:=by
   intro s t x y s0 st _ hx hy e
   have t0:0 < t:=s0.trans st
   have tc:(t:ℂ) ≠ 0:=by exact_mod_cast t0.ne'
   have:y = c0 + ((s/t:ℝ):ℂ) * (x - c0):=by
    rw [ofReal_div,div_mul_eq_mul_div,e,mul_div_cancel_left₀ _ tc,add_sub_cancel]
   exact Bd_not_int hy (this ▸ int_combo hx.1 (div_pos s0 t0).le ((div_lt_one t0).2 st))
  have meq:m (normSq w) = m (normSq w'):=by
   rcases lt_trichotomy (m (normSq w)) (m (normSq w')) with c | c | c
   · exact (key _ _ _ _ p c h'.2 (gB w) (gB w') e).elim
   · exact c
   · exact (key _ _ _ _ p' c h.2 (gB w') (gB w) e.symm).elim
  have neq:normSq w = normSq w':=P.strict.injOn (sq w hw) (sq w' hw') meq
  rw [meq] at e
  have pc:(m (normSq w'):ℂ) ≠ 0:=by exact_mod_cast p'.ne'
  have geq:Γ (angw a w) = Γ (angw a w'):=sub_left_injective (mul_left_cancel₀ pc e)
  have rep:∀ y:ℂ,∃ θ ∈ Ico a (a + 2*π),Γ θ = Γ (angw a y) ∧
   exp ((θ:ℂ) * I) = exp ((angw a y:ℂ) * I):=by
   intro y
   have m:=angw_mem a y
   rcases eq_or_lt_of_le m.2 with c | c
   · refine ⟨a,⟨le_rfl,by linarith⟩,?_,?_⟩
     · rw [c,z a (Or.inl le_rfl),z _ (Or.inr le_rfl)]
     · have:(((a + 2*π:ℝ)):ℂ) * I = (a:ℂ) * I + 2 * π * I:=by push_cast; ring
       rw [c,this,exp_add,exp_two_pi_mul_I,mul_one]
   · exact ⟨_,⟨m.1.le,c⟩,rfl,rfl⟩
  obtain ⟨θ,hθ,g1,x1⟩:=rep w
  obtain ⟨θ',hθ',g2,x2⟩:=rep w'
  have te:θ = θ':=inj hθ hθ' (by rw [g1,g2,geq])
  have nn:‖w‖ = ‖w'‖:=by
   rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at neq
   exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 neq
  rw [<-polar_form a w,<-polar_form a w',<-x1,<-x2,te,nn]
 ·
  intro y hy
  by_cases h:y = c0
  · exact ⟨0,by simp,by rw [atz,h]⟩
  obtain ⟨x,hx,s,hs,e⟩:=ray hy h
  rw [<-img] at hx
  obtain ⟨θ,hθ,rfl⟩:=hx
  have mc:ContinuousOn m (Icc 0 1):=mC.continuous.continuousOn
  have:s ∈ Icc (m 0) (m 1):=by rw [P.m0,P.m1]; exact ⟨hs.1.le,hs.2⟩
  obtain ⟨t,ht,mt⟩:=intermediate_value_Icc zero_le_one mc this
  have t0:0 < t:=lt_of_le_of_ne ht.1 fun c => by
   rw [<-c,P.m0] at mt; exact hs.1.ne mt
  set r:=√t with hr
  have rp:0 < r:=Real.sqrt_pos.2 t0
  set w:=(r:ℂ) * exp ((θ:ℂ) * I) with hw
  have wn:‖w‖ = r:=by
   rw [hw,norm_mul,norm_real,norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,abs_of_pos rp]
  have nsq:normSq w = t:=by
   rw [normSq_eq_norm_sq,wn,hr,Real.sq_sqrt t0.le]
  refine ⟨w,?_,?_⟩
  · rw [mem_closedBall_zero_iff,wn,hr,Real.sqrt_le_one]; exact ht.2
  have g:Γ (angw a w) = Γ θ:=by
   rcases eq_or_lt_of_le hθ.1 with c | c
   · have e2:w = (r:ℂ) * exp (((a + 2*π:ℝ):ℂ) * I):=by
      have:(((a + 2*π:ℝ)):ℂ) * I = (a:ℂ) * I + 2 * π * I:=by push_cast; ring
      rw [hw,this,exp_add,exp_two_pi_mul_I,mul_one,<-c]
     have:angw a w = a + 2*π:=by
      rw [e2]; exact angw_exp ⟨by linarith,le_rfl⟩ rp
     rw [this,z _ (Or.inr le_rfl),z θ (Or.inl c.ge)]
   · have:angw a w = θ:=angw_exp ⟨c,hθ.2⟩ rp
     rw [this]
  rw [form,nsq,mt,g,<-e]
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
lemma exp_third:exp (((π/3:ℝ):ℂ) * I) = ((1/2:ℝ):ℂ) + ((√3/2:ℝ):ℂ) * I:=by
 rw [exp_mul_I,<-ofReal_cos,<-ofReal_sin,Real.cos_pi_div_three,Real.sin_pi_div_three]
lemma third_re (r:ℝ):((r:ℂ) * exp (((π/3:ℝ):ℂ) * I)).re = r/2:=by
 rw [exp_third]; simp; ring
lemma third_im (r:ℝ):((r:ℂ) * exp (((π/3:ℝ):ℂ) * I)).im = r * (√3/2):=by
 rw [exp_third]; simp
structure Edge (φ lamA lamB:ℝ -> ℝ) (Γ:ℝ -> ℂ):Prop where
 C:ContDiff ℝ 2 Γ
 z:∀ θ,θ ≤ φ 0 ∨ φ 0 + 2*π ≤ θ -> Γ θ = 0
 inj:InjOn Γ (Ico (φ 0) (φ 0 + 2*π))
 img:Γ '' Icc (φ 0) (φ 0 + 2*π) = Bd
 v1:∀ t ∈ Icc (0:ℝ) 1,Γ (φ t) = lamA t
 v3:∀ t ∈ Icc (0:ℝ) 1,Γ (φ (3 - t)) = (lamB t:ℂ) * exp (((π/3:ℝ):ℂ) * I)
lemma edge_ex {φ lamA lamB cA cB:ℝ -> ℝ} (cφ:ContinuousOn φ (Icc 0 3))
 (mφ:StrictMonoOn φ (Icc 0 3)) (φ3:φ 3 = φ 0 + 2*π)
 (lAc:Continuous lamA) (lAm:StrictMonoOn lamA (Icc 0 1)) (lA0:lamA 0 = 0)
 (lA1:lamA 1 = 1)
 (lBc:Continuous lamB) (lBm:StrictMonoOn lamB (Icc 0 1)) (lB0:lamB 0 = 0)
 (lB1:lamB 1 = 1)
 (CA:ContDiff ℝ 2 cA) (A1:∀ t ∈ Icc (0:ℝ) 1,cA (φ t) = lamA t)
 (A0:∀ θ ≤ φ 0,cA θ = 0) (Ahi:∀ θ,φ 1 ≤ θ -> cA θ = 1)
 (CB:ContDiff ℝ 2 cB) (B1:∀ t ∈ Icc (0:ℝ) 1,cB (φ (3 - t)) = lamB t)
 (B0:∀ θ,φ 3 ≤ θ -> cB θ = 0) (Bhi:∀ θ ≤ φ 2,cB θ = 1) :
 ∃ Γ:ℝ -> ℂ,Edge φ lamA lamB Γ:=by
 have m:∀ {a b:ℝ},a ∈ Icc (0:ℝ) 3 -> b ∈ Icc (0:ℝ) 3 -> a < b -> φ a < φ b:=
  fun ha hb h => mφ ha hb h
 have i0:(0:ℝ) ∈ Icc (0:ℝ) 3:=⟨le_rfl,by norm_num⟩
 have i1:(1:ℝ) ∈ Icc (0:ℝ) 3:=⟨by norm_num,by norm_num⟩
 have i2:(2:ℝ) ∈ Icc (0:ℝ) 3:=⟨by norm_num,by norm_num⟩
 have i3:(3:ℝ) ∈ Icc (0:ℝ) 3:=⟨by norm_num,le_rfl⟩
 have l01:=m i0 i1 (by norm_num)
 have l12:=m i1 i2 (by norm_num)
 have l23:=m i2 i3 (by norm_num)
 obtain ⟨κ,κ',κ'',K⟩:=par_ex (M:=fun t => t * (1-t)) (by fun_prop)
  (fun t ht => mul_pos ht.1 (by linarith [ht.2]))
  (fun t ht => by nlinarith [ht.1,ht.2])
 have κc:ContDiff ℝ 2 κ:=by
  have h1:ContDiff ℝ 1 κ':=by
   refine contDiff_one_iff_deriv.2 ⟨fun s => (K.d2 s).differentiableAt,?_⟩
   have:deriv κ' = κ'':=funext fun s => (K.d2 s).deriv
   rw [this]; exact K.cm
  rw [show (2:WithTop ℕ∞) = 1 + 1 from by norm_num]
  refine contDiff_succ_iff_deriv.2 ⟨fun s => (K.d1 s).differentiableAt,by simp,?_⟩
  have:deriv κ = κ':=funext fun s => (K.d1 s).deriv
  rwa [this]
 set u:ℝ -> ℝ:=fun θ => (θ - φ 1) / (φ 2 - φ 1) with hu
 set α:ℝ -> ℝ:=fun θ => π/3 * κ (u θ) with hα
 set Γ:ℝ -> ℂ:=fun θ => (cA θ:ℂ) * (cB θ:ℂ) * exp ((α θ:ℂ) * I) with hΓ
 have d12:0 < φ 2 - φ 1:=sub_pos.2 l12
 have α0:∀ θ ≤ φ 1,α θ = 0:=fun θ h => by
  have:u θ ≤ 0:=div_nonpos_of_nonpos_of_nonneg (by linarith) d12.le
  simp only [hα,K.lo _ this,mul_zero]
 have α1:∀ θ,φ 2 ≤ θ -> α θ = π/3:=fun θ h => by
  have:1 ≤ u θ:=by
   rw [hu]; exact (one_le_div d12).2 (by linarith)
  simp only [hα,K.hi _ this,mul_one]
 have αmem:∀ θ ∈ Icc (φ 1) (φ 2),α θ ∈ Icc 0 (π/3):=by
  intro θ h
  have um:u θ ∈ Icc (0:ℝ) 1:=⟨div_nonneg (by linarith [h.1]) d12.le,
   (div_le_one d12).2 (by linarith [h.2])⟩
  have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have o1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have a:=K.mono.monotoneOn o0 um um.1
  have b:=K.mono.monotoneOn um o1 um.2
  rw [K.lo 0 le_rfl] at a
  rw [K.hi 1 le_rfl] at b
  refine ⟨mul_nonneg (by positivity) a,?_⟩
  exact mul_le_of_le_one_right (by positivity) b
 have P1:∀ t ∈ Icc (0:ℝ) 1,Γ (φ t) = lamA t:=by
  intro t ht
  have t3:t ∈ Icc (0:ℝ) 3:=⟨ht.1,by linarith [ht.2]⟩
  have le1:φ t ≤ φ 1:=mφ.monotoneOn t3 i1 ht.2
  simp only [hΓ,A1 t ht,Bhi _ (le_trans le1 l12.le),α0 _ le1]
  simp
 have P2:∀ θ ∈ Icc (φ 1) (φ 2),Γ θ = exp ((α θ:ℂ) * I):=by
  intro θ h
  simp only [hΓ,Ahi θ h.1,Bhi θ h.2,ofReal_one,one_mul]
 have P3:∀ t ∈ Icc (0:ℝ) 1,Γ (φ (3-t)) = (lamB t:ℂ) * exp (((π/3:ℝ):ℂ) * I):=by
  intro t ht
  have t3:3 - t ∈ Icc (0:ℝ) 3:=⟨by linarith [ht.2],by linarith [ht.1]⟩
  have ge2:φ 2 ≤ φ (3-t):=mφ.monotoneOn i2 t3 (by linarith [ht.2])
  simp only [hΓ,B1 t ht,Ahi _ (le_trans l12.le ge2),α1 _ ge2,ofReal_one,one_mul]
 have pre:∀ a b:ℝ,a ∈ Icc (0:ℝ) 3 -> b ∈ Icc (0:ℝ) 3 -> a ≤ b -> ∀ θ ∈ Icc (φ a) (φ b),
  ∃ t ∈ Icc a b,φ t = θ:=by
  intro a b ha hb hab θ hθ
  exact intermediate_value_Icc hab (cφ.mono (Icc_subset_Icc ha.1 hb.2)) hθ
 have split:∀ θ ∈ Icc (φ 0) (φ 3),
  (∃ t ∈ Icc (0:ℝ) 1,θ = φ t) ∨ (θ ∈ Icc (φ 1) (φ 2)) ∨
  (∃ t ∈ Icc (0:ℝ) 1,θ = φ (3 - t)):=by
  intro θ hθ
  rcases le_or_gt θ (φ 1) with h | h
  · obtain ⟨t,ht,e⟩:=pre 0 1 i0 i1 zero_le_one θ ⟨hθ.1,h⟩
    exact Or.inl ⟨t,ht,e.symm⟩
  rcases le_or_gt θ (φ 2) with h' | h'
  · exact Or.inr (Or.inl ⟨h.le,h'⟩)
  · obtain ⟨t,ht,e⟩:=pre 2 3 i2 i3 (by norm_num) θ ⟨h'.le,hθ.2⟩
    refine Or.inr (Or.inr ⟨3 - t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩)
    rw [sub_sub_cancel]; exact e.symm
 have lamAr:∀ t ∈ Icc (0:ℝ) 1,lamA t ∈ Icc (0:ℝ) 1:=fun t ht => by
  rw [<-lA0,<-lA1]
  have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have o1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  exact ⟨lAm.monotoneOn o0 ht ht.1,by rw [lA1]; rw [<-lA1]; exact lAm.monotoneOn ht o1 ht.2⟩
 have lamBr:∀ t ∈ Icc (0:ℝ) 1,lamB t ∈ Icc (0:ℝ) 1:=fun t ht => by
  rw [<-lB0,<-lB1]
  have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have o1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  exact ⟨lBm.monotoneOn o0 ht ht.1,by rw [lB1]; rw [<-lB1]; exact lBm.monotoneOn ht o1 ht.2⟩
 have s3:√3 * √3 = 3:=Real.mul_self_sqrt (by norm_num)
 have s0:0 < √3:=Real.sqrt_pos.2 (by norm_num)
 have pip:=Real.pi_pos
 have arcRe:∀ a:ℝ,(exp ((a:ℂ) * I)).re = Real.cos a ∧ (exp ((a:ℂ) * I)).im = Real.sin a:=
  fun a => ⟨exp_ofReal_mul_I_re a,exp_ofReal_mul_I_im a⟩
 have normA:∀ a:ℝ,normSq (exp ((a:ℂ) * I)) = 1:=fun a => by
  rw [normSq_eq_norm_sq,norm_exp_ofReal_mul_I,one_pow]
 have inSec:∀ a ∈ Icc (0:ℝ) (π/3),exp ((a:ℂ) * I) ∈ Bd:=by
  intro a ha
  have si:0 ≤ Real.sin a:=Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2])
  have key:Real.sin a ≤ √3 * Real.cos a:=by
   have h:0 ≤ Real.sin (π/3 - a):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.2]) (by linarith [ha.1])
   rw [Real.sin_sub,Real.sin_pi_div_three,Real.cos_pi_div_three] at h
   linarith
  refine ⟨⟨by rw [(arcRe a).2]; exact si,by rw [(arcRe a).1,(arcRe a).2]; exact key,
   (normA a).le⟩,Or.inr (Or.inr (normA a))⟩
 have realB:∀ r ∈ Icc (0:ℝ) 1,(r:ℂ) ∈ Bd:=by
  intro r hr
  refine ⟨⟨by simp,by rw [ofReal_im,ofReal_re]; exact mul_nonneg s0.le hr.1,?_⟩,
   Or.inl (ofReal_im r)⟩
  rw [normSq_ofReal]; nlinarith [hr.1,hr.2]
 have thirdB:∀ r ∈ Icc (0:ℝ) 1,(r:ℂ) * exp (((π/3:ℝ):ℂ) * I) ∈ Bd:=by
  intro r hr
  have e:((r:ℂ) * exp (((π/3:ℝ):ℂ) * I)).im
   = √3 * ((r:ℂ) * exp (((π/3:ℝ):ℂ) * I)).re:=by rw [third_re,third_im]; ring
  refine ⟨⟨by rw [third_im]; exact mul_nonneg hr.1 (by positivity),e.le,?_⟩,
   Or.inr (Or.inl e)⟩
  rw [map_mul,normA,mul_one,normSq_ofReal]; nlinarith [hr.1,hr.2]
 have cont:ContDiff ℝ 2 Γ:=by
  have ca:ContDiff ℝ 2 α:=contDiff_const.mul (κc.comp
   ((contDiff_id.sub contDiff_const).div_const _))
  refine ((ofRealCLM.contDiff.comp CA).mul (ofRealCLM.contDiff.comp CB)).mul ?_
  exact ((ofRealCLM.contDiff.comp ca).mul contDiff_const).cexp
 have zz:∀ θ,θ ≤ φ 0 ∨ φ 0 + 2*π ≤ θ -> Γ θ = 0:=by
  intro θ h
  rcases h with h | h
  · simp only [hΓ,A0 θ h,ofReal_zero,zero_mul]
  · rw [<-φ3] at h
    simp only [hΓ,B0 θ h,ofReal_zero,mul_zero,zero_mul]
 refine ⟨Γ,⟨cont,zz,?_,?_,P1,P3⟩⟩
 ·
  rw [<-φ3]
  intro x hx y hy e
  have part:∀ z ∈ Ico (φ 0) (φ 3),
   (∃ t ∈ Icc (0:ℝ) 1,z = φ t ∧ Γ z = lamA t) ∨
   (z ∈ Ioo (φ 1) (φ 2) ∧ α z ∈ Icc 0 (π/3) ∧ Γ z = exp ((α z:ℂ) * I)) ∨
   (∃ t ∈ Ioc (0:ℝ) 1,z = φ (3 - t) ∧
    Γ z = (lamB t:ℂ) * exp (((π/3:ℝ):ℂ) * I)):=by
   intro z hz
   rcases le_or_gt z (φ 1) with h | h
   · obtain ⟨t,ht,e⟩:=pre 0 1 i0 i1 zero_le_one z ⟨hz.1,h⟩
     exact Or.inl ⟨t,ht,e.symm,e ▸ P1 t ht⟩
   rcases lt_or_ge z (φ 2) with h' | h'
   · exact Or.inr (Or.inl ⟨⟨h,h'⟩,αmem z ⟨h.le,h'.le⟩,P2 z ⟨h.le,h'.le⟩⟩)
   obtain ⟨t,ht,e⟩:=pre 2 3 i2 i3 (by norm_num) z ⟨h',hz.2.le⟩
   have t3:t ≠ 3:=fun c => by rw [c] at e; exact hz.2.ne e.symm
   have tl:t < 3:=lt_of_le_of_ne ht.2 t3
   refine Or.inr (Or.inr ⟨3 - t,⟨by linarith,by linarith [ht.1]⟩,?_,?_⟩)
   · rw [sub_sub_cancel]; exact e.symm
   · have:=P3 (3 - t) ⟨by linarith,by linarith [ht.1]⟩
     rwa [sub_sub_cancel,e] at this
  have αio:∀ z ∈ Ioo (φ 1) (φ 2),α z ∈ Ioo 0 (π/3):=by
   intro z h
   have um:u z ∈ Ioo (0:ℝ) 1:=⟨div_pos (by linarith [h.1]) d12,
    (div_lt_one d12).2 (by linarith [h.2])⟩
   have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
   have o1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
   have a:=K.mono o0 (Ioo_subset_Icc_self um) um.1
   have b:=K.mono (Ioo_subset_Icc_self um) o1 um.2
   rw [K.lo 0 le_rfl] at a
   rw [K.hi 1 le_rfl] at b
   refine ⟨mul_pos (by positivity) a,?_⟩
   exact mul_lt_of_lt_one_right (by positivity) b
  have AB:∀ (t:ℝ),t ∈ Icc (0:ℝ) 1 -> ∀ z ∈ Ioo (φ 1) (φ 2),
   (lamA t:ℂ) = exp ((α z:ℂ) * I) -> False:=by
   intro t _ z hz h
   have:=congrArg im h
   rw [ofReal_im,(arcRe _).2] at this
   have a:=αio z hz
   exact (Real.sin_pos_of_pos_of_lt_pi a.1 (by linarith [a.2])).ne this
  have AC:∀ (t:ℝ),t ∈ Icc (0:ℝ) 1 -> ∀ s ∈ Ioc (0:ℝ) 1,
   (lamA t:ℂ) = (lamB s:ℂ) * exp (((π/3:ℝ):ℂ) * I) -> False:=by
   intro t _ s hs h
   have:=congrArg im h
   rw [ofReal_im,third_im] at this
   have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
   have p:=lBm o0 (Ioc_subset_Icc_self hs) hs.1
   rw [lB0] at p
   exact (mul_pos p (by positivity:(0:ℝ) < √3/2)).ne this
  have BC:∀ z ∈ Ioo (φ 1) (φ 2),∀ s ∈ Ioc (0:ℝ) 1,
   exp ((α z:ℂ) * I) = (lamB s:ℂ) * exp (((π/3:ℝ):ℂ) * I) -> False:=by
   intro z hz s hs h
   have r:=lamBr s (Ioc_subset_Icc_self hs)
   have n:=congrArg (‖·‖) h
   simp only [norm_exp_ofReal_mul_I,norm_mul,norm_real,Real.norm_eq_abs,mul_one,
    abs_of_nonneg r.1] at n
   rw [<-n,ofReal_one,one_mul] at h
   have a:=αio z hz
   exact exp_ne_of_lt a.2 (by linarith [a.1]) h
  rcases part x hx with ⟨t,ht,xt,xv⟩ | ⟨xi,xa,xv⟩ | ⟨t,ht,xt,xv⟩ <;>
   rcases part y hy with ⟨s,hs,ys,yv⟩ | ⟨yi,ya,yv⟩ | ⟨s,hs,ys,yv⟩ <;>
   rw [xv,yv] at e
  · rw [xt,ys,lAm.injOn ht hs (ofReal_injective e)]
  · exact (AB t ht y yi e).elim
  · exact (AC t ht s hs e).elim
  · exact (AB s hs x xi e.symm).elim
  · have a1:=αio x xi
    have a2:=αio y yi
    have ae:α x = α y:=by
     by_contra h
     rcases lt_or_gt_of_ne h with h | h
     · exact exp_ne_of_lt h (by linarith [a1.1,a2.2]) e
     · exact exp_ne_of_lt h (by linarith [a2.1,a1.2]) e.symm
    have um:∀ z ∈ Ioo (φ 1) (φ 2),u z ∈ Icc (0:ℝ) 1:=fun z h =>
     ⟨(div_pos (by linarith [h.1]) d12).le,((div_lt_one d12).2 (by linarith [h.2])).le⟩
    have ke:κ (u x) = κ (u y):=mul_left_cancel₀ (by positivity:π/3 ≠ 0) ae
    have:=K.mono.injOn (um x xi) (um y yi) ke
    simp only [hu] at this
    have:=(div_left_inj' d12.ne').1 this
    linarith
  · exact (BC x xi s hs e).elim
  · exact (AC s hs t ht e.symm).elim
  · exact (BC y yi t ht e.symm).elim
  · have e':lamB t = lamB s:=ofReal_injective (mul_right_cancel₀ (exp_ne_zero _) e)
    rw [xt,ys,lBm.injOn (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hs) e']
 ·
  rw [<-φ3]
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨θ,hθ,rfl⟩
    rcases split θ hθ with ⟨t,ht,e⟩ | h | ⟨t,ht,e⟩
    · rw [e,P1 t ht]; exact realB _ (lamAr t ht)
    · rw [P2 θ h]; exact inSec _ (αmem θ h)
    · rw [e,P3 t ht]; exact thirdB _ (lamBr t ht)
  · intro w hw
    obtain ⟨⟨w1,w2,w3⟩,c⟩:=hw
    have wre:0 ≤ w.re:=nonneg_of_mul_nonneg_right (le_trans w1 w2) s0
    have o0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
    have mem1:∀ t ∈ Icc (0:ℝ) 1,φ t ∈ Icc (φ 0) (φ 3):=fun t ht => by
     have t3:t ∈ Icc (0:ℝ) 3:=⟨ht.1,by linarith [ht.2]⟩
     exact ⟨mφ.monotoneOn i0 t3 ht.1,mφ.monotoneOn t3 i3 t3.2⟩
    have mem3:∀ t ∈ Icc (0:ℝ) 1,φ (3-t) ∈ Icc (φ 0) (φ 3):=fun t ht => by
     have t3:3 - t ∈ Icc (0:ℝ) 3:=⟨by linarith [ht.2],by linarith [ht.1]⟩
     exact ⟨mφ.monotoneOn i0 t3 t3.1,mφ.monotoneOn t3 i3 t3.2⟩
    rcases c with c | c | c
    · have:w.re ∈ Icc (lamA 0) (lamA 1):=by
       rw [lA0,lA1]
       rw [normSq_apply,c] at w3
       exact ⟨wre,by nlinarith⟩
      obtain ⟨t,ht,e⟩:=intermediate_value_Icc zero_le_one lAc.continuousOn this
      refine ⟨φ t,mem1 t ht,?_⟩
      rw [P1 t ht,e]; exact Complex.ext (by simp) (by simp [c])
    · have:2 * w.re ∈ Icc (lamB 0) (lamB 1):=by
       rw [lB0,lB1]
       rw [normSq_apply,c] at w3
       have e:√3 * w.re * (√3 * w.re) = 3 * (w.re * w.re):=by
        calc √3 * w.re * (√3 * w.re) = (√3 * √3) * (w.re * w.re):=by ring
         _ = 3 * (w.re * w.re):=by rw [s3]
       exact ⟨by linarith,by nlinarith⟩
      obtain ⟨t,ht,e⟩:=intermediate_value_Icc zero_le_one lBc.continuousOn this
      refine ⟨φ (3-t),mem3 t ht,?_⟩
      rw [P3 t ht,e]
      refine Complex.ext ?_ ?_
      · rw [third_re]; ring
      · rw [third_im,c]; ring
    · have wn:‖w‖ = 1:=by
       rw [normSq_eq_norm_sq] at c
       exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 c
      have form:w = exp ((arg w:ℂ) * I):=by
       have:=norm_mul_exp_arg_mul_I w
       rw [wn,ofReal_one,one_mul] at this; exact this.symm
      have a0:0 ≤ arg w:=arg_nonneg_iff.2 w1
      have a3:arg w ≤ π/3:=by
       by_contra h
       rw [not_le] at h
       have api:arg w ≤ π:=arg_le_pi w
       have h1:w.re = Real.cos (arg w):=by
        conv_lhs => rw [form]
        exact exp_ofReal_mul_I_re _
       have h2:w.im = Real.sin (arg w):=by
        conv_lhs => rw [form]
        exact exp_ofReal_mul_I_im _
       have:0 < Real.sin (arg w - π/3):=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
       rw [Real.sin_sub,Real.sin_pi_div_three,Real.cos_pi_div_three,<-h1,<-h2] at this
       linarith
      have o1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
      have:arg w / (π/3) ∈ Icc (κ 0) (κ 1):=by
       rw [K.lo 0 le_rfl,K.hi 1 le_rfl]
       exact ⟨div_nonneg a0 (by positivity),(div_le_one (by positivity)).2 a3⟩
      have κcont:Continuous κ:=κc.continuous
      obtain ⟨s,hs,e⟩:=intermediate_value_Icc zero_le_one κcont.continuousOn this
      set θ:=φ 1 + s * (φ 2 - φ 1) with hθ
      have θm:θ ∈ Icc (φ 1) (φ 2):=by
       have a:=mul_nonneg hs.1 d12.le
       have b:=mul_le_of_le_one_left d12.le hs.2
       exact ⟨by linarith,by linarith⟩
      have ue:u θ = s:=by
       simp only [hu,hθ,add_sub_cancel_left]
       exact mul_div_cancel_right₀ _ d12.ne'
      refine ⟨θ,⟨le_trans l01.le θm.1,le_trans θm.2 l23.le⟩,?_⟩
      rw [P2 θ θm]
      have:α θ = arg w:=by
       simp only [hα,ue,e]
       exact mul_div_cancel₀ _ (by positivity:π/3 ≠ 0)
      rw [this,<-form]
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
open Origin
section Glue6
variable {D:Data} (O:Origin D) (T:∀ j,Tip O j)
lemma near_R {z:ℂ} {j:Fin 6} (hK:z ∉ D.K) (hz:z ∈ closure (O.R j)) :
 ∃ η > 0,ball z η ∩ ball 0 1 ⊆ O.R j ∧ ball z η ∩ closedBall 0 1 ⊆ closure (O.R j):=by
 obtain ⟨η,η0,hη⟩:=Metric.isOpen_iff.1 D.isCompact_K.isClosed.isOpen_compl z hK
 have sub:ball z η ∩ ball 0 1 ⊆ O.R j:=by
  refine O.sub_R ((convex_ball z η).inter (convex_ball 0 1)).isPreconnected
   (fun y hy => ⟨hy.2,hη hy.1⟩) ?_
  obtain ⟨y,y1,y2⟩:=mem_closure_iff.1 hz (ball z η) isOpen_ball (mem_ball_self η0)
  exact ⟨y,⟨y1,(O.R_sub j y2).1⟩,y2⟩
 refine ⟨η,η0,sub,fun y ⟨y1,y2⟩ => ?_⟩
 refine closure_mono sub ?_
 set f:ℝ -> ℂ:=fun s => ((1 - s:ℝ):ℂ) * y with hf
 have c:Continuous f:=by fun_prop
 have lim:Tendsto f (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 y):=by
  have:=(c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioo (0:ℝ) 1))
  simpa [hf] using this
 have:(𝓝[Ioo (0:ℝ) 1] 0).NeBot:=by
  rw [<-mem_closure_iff_nhdsWithin_neBot,closure_Ioo zero_ne_one]
  exact ⟨le_rfl,zero_le_one⟩
 refine mem_closure_of_tendsto lim ?_
 have h1:∀ᶠ s in 𝓝[Ioo (0:ℝ) 1] 0,f s ∈ ball z η:=lim.eventually (isOpen_ball.mem_nhds y1)
 filter_upwards [h1,self_mem_nhdsWithin] with s hs s01
 refine ⟨hs,?_⟩
 rw [mem_ball_zero_iff,hf]
 simp only
 rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.2 s01.2)]
 rw [mem_closedBall_zero_iff] at y2
 refine lt_of_le_of_lt (mul_le_of_le_one_right (sub_pos.2 s01.2).le y2) ?_
 linarith [s01.1]
lemma in_K_of_two {z:ℂ} {j k:Fin 6} (hj:z ∈ closure (O.R j)) (hk:z ∈ closure (O.R k))
 (h:j ≠ k):z ∈ D.K:=by
 by_contra hK
 obtain ⟨η,η0,-,-⟩:=near_R O hK hj
 obtain ⟨η1,η10,s1,-⟩:=near_R O hK hj
 obtain ⟨η2,η20,s2,-⟩:=near_R O hK hk
 set ε:=min η1 η2 with hε
 have ε0:0 < ε:=lt_min η10 η20
 have zb:z ∈ closedBall (0:ℂ) 1:=O.cl_sub_disc j hj
 have zc:z ∈ closure (ball (0:ℂ) 1):=by rwa [closure_ball (0:ℂ) one_ne_zero]
 obtain ⟨y,y1,y2⟩:=mem_closure_iff.1 zc (ball z ε) isOpen_ball (mem_ball_self ε0)
 refine h (O.R_inj ⟨y,?_,?_⟩)
 · exact s1 ⟨ball_subset_ball (min_le_left _ _) y1,y2⟩
 · exact s2 ⟨ball_subset_ball (min_le_right _ _) y1,y2⟩
lemma cl_union {z:ℂ} (hz:z ∈ closedBall (0:ℂ) 1):∃ j,z ∈ closure (O.R j):=by
 have c:IsClosed (⋃ j,closure (O.R j)):=isClosed_iUnion_of_finite fun _ => isClosed_closure
 have sub:ball (0:ℂ) 1 ⊆ ⋃ j,closure (O.R j):=by
  intro y hy
  by_cases hK:y ∈ D.K
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hK
    exact mem_iUnion.2 ⟨i,O.arc_sub_clR i hi⟩
  · obtain ⟨j,hj⟩:=O.cover (z:=y) ⟨hy,hK⟩
    exact mem_iUnion.2 ⟨j,subset_closure hj⟩
 have:=closure_minimal sub c
 rw [closure_ball (0:ℂ) one_ne_zero] at this
 exact mem_iUnion.1 (this hz)
lemma arc_which (T:∀ j,Tip O j) {m j:Fin 6} {t:ℝ} (ht:t ∈ Ioc (0:ℝ) 1)
 (h:D.A m t ∈ closure (O.R j)):m = j ∨ m = j + 1:=by
 rcases lt_or_eq_of_le ht.2 with t1 | t1
 · exact O.arc_adj ⟨ht.1,t1⟩ h
 have tI:t ∈ Icc (0:ℝ) 1:=⟨ht.1.le,ht.2⟩
 rw [O.Gam_cl T j] at h
 rcases h with h | ⟨τ,hτ,e⟩
 · exact absurd (D.arc_sub_K m (D.mem_arc m tI)) (O.R_sub j h).2
 rcases le_or_gt τ 1 with h1 | h1
 · rw [Gam1 h1] at e
   by_cases hm:m = j
   · exact Or.inl hm
   have:=(D.ne_of (Ne.symm hm) ⟨hτ.1,h1⟩ tI e).2
   exact absurd this ht.1.ne'
 rcases lt_or_ge τ 2 with h2 | h2
 · rw [Gam2 T ⟨h1.le,h2.le⟩,exp_ang0_add,t1,ofReal_one] at e
   have hu:(τ-1) * chi D j ∈ Ioo 0 (chi D j):=
    ⟨mul_pos (by linarith) (chi_pos j),mul_lt_of_lt_one_left (chi_pos j) (by linarith)⟩
   exact absurd e (free hu)
 · rw [Gam3 T h2] at e
   by_cases hm:m = j + 1
   · exact Or.inr hm
   have:=(D.ne_of (Ne.symm hm) ⟨by linarith [hτ.2],by linarith⟩ tI e).2
   exact absurd this ht.1.ne'
lemma dir_succ (j:Fin 6):dir (j+1) = dir j * exp (((π/3:ℝ):ℂ) * I):=by
 obtain ⟨n,e⟩:=ang6_succ j
 rw [dir_eq,dir_eq,e,exp_int_two_pi,<-exp_add]
 congr 1; push_cast; ring
lemma norm_dir (j:Fin 6):‖dir j‖ = 1:=by rw [dir_eq]; exact norm_exp_ofReal_mul_I _
lemma dir_ne (j:Fin 6):dir j ≠ 0:=by rw [dir_eq]; exact exp_ne_zero _
structure Six where
 M:∀ j,DiscMap (O.region T j)
 lam:Fin 6 -> ℝ -> ℝ
 Γ:Fin 6 -> ℝ -> ℂ
 Ψ:Fin 6 -> ℂ -> ℂ
 lc:∀ i,Continuous (lam i)
 lm:∀ i,StrictMonoOn (lam i) (Icc 0 1)
 l0:∀ i,lam i 0 = 0
 l1:∀ i,lam i 1 = 1
 edge:∀ j,Edge (M j).φ (lam j) (lam (j+1)) (Γ j)
 CΨ:∀ j,ContDiff ℝ 2 (Ψ j)
 bΨ:∀ j,BijOn (Ψ j) (closedBall 0 1) Sec
 vΨ:∀ j,∀ θ ∈ Icc ((M j).φ 0) ((M j).φ 0 + 2*π),Ψ j (exp ((θ:ℂ) * I)) = Γ j θ
lemma six_ex:Nonempty (Six O T):=by
 classical
 have M:∀ j,DiscMap (O.region T j):=fun j => Classical.choice (disc_map _)
 set α:(ℝ -> ℝ) -> ℝ -> ℝ:=fun f t => min 1 (deriv f t) ^ 3 / (1 + |deriv (deriv f) t|) with hα
 set φa:Fin 6 -> ℝ -> ℝ:=fun i => (M i).φ with hφa
 set φb:Fin 6 -> ℝ -> ℝ:=fun i t => -(M (i-1)).φ (3 - t) with hφb
 have Ja:∀ i,∀ t ∈ Ioo (0:ℝ) 1,ContDiffAt ℝ 2 (φa i) t ∧ 0 < deriv (φa i) t:=
  fun i t ht => (M i).φs t (Or.inl ht)
 have mem23:∀ t ∈ Ioo (0:ℝ) 1,(3 - t) ∈ Ioo (2:ℝ) 3:=fun t ht =>
  ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have Jb:∀ i,∀ t ∈ Ioo (0:ℝ) 1,ContDiffAt ℝ 2 (φb i) t ∧ 0 < deriv (φb i) t:=by
  intro i t ht
  obtain ⟨c,p⟩:=(M (i-1)).φs (3-t) (Or.inr (mem23 t ht))
  refine ⟨(c.comp t (contDiffAt_const.sub contDiffAt_id)).neg,?_⟩
  have d:=(c.differentiableAt (by simp)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub 3)
  have d':HasDerivAt (φb i) (deriv (M (i-1)).φ (3-t)) t:=by
   refine d.neg.congr_deriv ?_
   ring
  rw [d'.deriv]; exact p
 have αc:∀ f:ℝ -> ℝ,(∀ t ∈ Ioo (0:ℝ) 1,ContDiffAt ℝ 2 f t ∧ 0 < deriv f t) →
  ContinuousOn (α f) (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1,0 < α f t ∧ α f t ≤ 1:=by
  intro f hf
  refine ⟨fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨u0,hu0,hu1⟩:=(hf t ht).1.contDiffOn (m:=2) le_rfl (by simp)
    obtain ⟨u,vu,ou,tu⟩:=_root_.mem_nhds_iff.1 hu0
    have a:ContDiffOn ℝ 1 (deriv f) u:=(hu1.mono vu).deriv_of_isOpen ou (by norm_num)
    have b:ContDiffOn ℝ 0 (deriv (deriv f)) u:=a.deriv_of_isOpen ou (by norm_num)
    have ca:=a.continuousOn.continuousAt (ou.mem_nhds tu)
    have cb:=b.continuousOn.continuousAt (ou.mem_nhds tu)
    refine ContinuousAt.continuousWithinAt ?_
    refine ((continuousAt_const.min ca).pow 3).div (continuousAt_const.add cb.abs) ?_
    have:=abs_nonneg (deriv (deriv f) t)
    exact (by linarith:(0:ℝ) < 1 + |deriv (deriv f) t|).ne'
  · have d0:=(hf t ht).2
    have a0:=abs_nonneg (deriv (deriv f) t)
    have m0:0 < min 1 (deriv f t):=lt_min one_pos d0
    have m1:min 1 (deriv f t) ≤ 1:=min_le_left _ _
    refine ⟨div_pos (pow_pos m0 3) (by linarith),?_⟩
    simp only [hα]
    rw [div_le_one (by linarith)]
    exact le_trans (pow_le_one₀ m0.le m1) (by linarith)
 set Mf:Fin 6 -> ℝ -> ℝ:=fun i t => t * (1-t) * α (φa i) t * α (φb i) t with hMf
 have q01:∀ t ∈ Ioo (0:ℝ) 1,0 < t * (1-t) ∧ t * (1-t) ≤ 1:=fun t ht =>
  ⟨mul_pos ht.1 (by linarith [ht.2]),by nlinarith [ht.1,ht.2]⟩
 have Mc:∀ i,ContinuousOn (Mf i) (Ioo 0 1):=fun i =>
  (((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (αc _ (Ja i)).1).mul
   (αc _ (Jb i)).1)
 have Mp:∀ i,∀ t ∈ Ioo (0:ℝ) 1,0 < Mf i t:=fun i t ht =>
  mul_pos (mul_pos (q01 t ht).1 ((αc _ (Ja i)).2 t ht).1) ((αc _ (Jb i)).2 t ht).1
 have Ma:∀ i,∀ t ∈ Ioo (0:ℝ) 1,Mf i t ≤ t * (1-t) * α (φa i) t:=by
  intro i t ht
  exact mul_le_of_le_one_right (mul_pos (q01 t ht).1 ((αc _ (Ja i)).2 t ht).1).le
   ((αc _ (Jb i)).2 t ht).2
 have Mb:∀ i,∀ t ∈ Ioo (0:ℝ) 1,Mf i t ≤ t * (1-t) * α (φb i) t:=by
  intro i t ht
  have e:Mf i t = t * (1-t) * α (φb i) t * α (φa i) t:=by simp only [hMf]; ring
  rw [e]
  exact mul_le_of_le_one_right (mul_pos (q01 t ht).1 ((αc _ (Jb i)).2 t ht).1).le
   ((αc _ (Ja i)).2 t ht).2
 have M1:∀ i,∀ t ∈ Ioo (0:ℝ) 1,Mf i t ≤ 1:=by
  intro i t ht
  refine le_trans (Ma i t ht) (le_trans (mul_le_of_le_one_right (q01 t ht).1.le
   ((αc _ (Ja i)).2 t ht).2) (q01 t ht).2)
 have par:∀ i,∃ lam lam' lam'':ℝ -> ℝ,Par (Mf i) lam lam' lam'':=fun i =>
  par_ex (Mc i) (Mp i) (M1 i)
 choose lam lam' lam'' P using par
 have s01:Icc (0:ℝ) 1 ⊆ Icc 0 3:=Icc_subset_Icc le_rfl (by norm_num)
 have r3:∀ t ∈ Icc (0:ℝ) 1,(3 - t) ∈ Icc (0:ℝ) 3:=fun t ht =>
  ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have La:∀ i,∃ c:ℝ -> ℝ,ContDiff ℝ 2 c ∧ (∀ t ∈ Icc (0:ℝ) 1,c (φa i t) = lam i t) ∧
  (∀ θ ≤ φa i 0,c θ = 0) ∧ (∀ θ,φa i 1 ≤ θ -> c θ = 1):=fun i =>
  lift ((M i).φc.mono s01) ((M i).φm.mono s01) (Ja i) (P i) (Ma i)
   (fun t ht => (Mp i t ht).le)
 have Lb:∀ i,∃ c:ℝ -> ℝ,ContDiff ℝ 2 c ∧ (∀ t ∈ Icc (0:ℝ) 1,c (φb i t) = lam i t) ∧
  (∀ θ ≤ φb i 0,c θ = 0) ∧ (∀ θ,φb i 1 ≤ θ -> c θ = 1):=by
  intro i
  refine lift ?_ ?_ (Jb i) (P i) (Mb i) (fun t ht => (Mp i t ht).le)
  · exact ((M (i-1)).φc.comp (continuous_const.sub continuous_id).continuousOn
     (fun t ht => r3 t ht)).neg
  · intro a ha b hb h
    exact neg_lt_neg ((M (i-1)).φm (r3 b hb) (r3 a ha) (by linarith))
 choose cA CA A1 A0 Ahi using La
 choose cB CB B1 B0 Bhi using Lb
 have lc:∀ i,Continuous (lam i):=fun i =>
  continuous_iff_continuousAt.2 fun t => ((P i).d1 t).continuousAt
 have l0:∀ i,lam i 0 = 0:=fun i => (P i).lo 0 le_rfl
 have l1:∀ i,lam i 1 = 1:=fun i => (P i).hi 1 le_rfl
 have E:∀ j,∃ Γ:ℝ -> ℂ,Edge (M j).φ (lam j) (lam (j+1)) Γ:=by
  intro j
  have pb:∀ x:ℝ,φb (j+1) x = -(M j).φ (3 - x):=by
   intro x
   show -(M (j+1-1)).φ (3 - x) = _
   have h:∀ k,k = j -> -(M k).φ (3 - x) = -(M j).φ (3 - x):=fun k hk => by rw [hk]
   exact h _ (add_sub_cancel_right j 1)
  refine edge_ex (M j).φc (M j).φm (M j).φ3 (lc j) (P j).mono (l0 j) (l1 j) (lc (j+1))
   (P (j+1)).mono (l0 (j+1)) (l1 (j+1)) (cA:=cA j) (cB:=fun θ => cB (j+1) (-θ)) (CA j)
   (A1 j) (A0 j) (Ahi j) ((CB (j+1)).comp contDiff_neg) ?_ ?_ ?_
  · intro t ht
    have:=B1 (j+1) t ht
    rwa [pb] at this
  · intro θ h
    refine B0 (j+1) (-θ) ?_
    rw [pb,sub_zero]; linarith
  · intro θ h
    refine Bhi (j+1) (-θ) ?_
    rw [pb,show (3:ℝ) - 1 = 2 by norm_num]; linarith
 choose Γ Γe using E
 have C:∀ j,∃ Ψ:ℂ -> ℂ,ContDiff ℝ 2 Ψ ∧ BijOn Ψ (closedBall 0 1) Sec ∧
  ∀ θ ∈ Icc ((M j).φ 0) ((M j).φ 0 + 2*π),Ψ (exp ((θ:ℂ) * I)) = Γ j θ:=fun j =>
  cone (Γe j).C (Γe j).z (Γe j).inj (Γe j).img
 choose Ψ CΨ bΨ vΨ using C
 exact ⟨⟨M,lam,Γ,Ψ,lc,fun i => (P i).mono,l0,l1,Γe,CΨ,bΨ,vΨ⟩⟩
namespace Six
variable {O T} (S:Six O T)
noncomputable def G (j:Fin 6) (z:ℂ):ℂ:=dir j * S.Ψ j ((S.M j).Φ z)
lemma G_gam (j:Fin 6) {τ:ℝ} (hτ:τ ∈ Icc (0:ℝ) 3) :
 S.G j (Gam D j τ) = dir j * S.Γ j ((S.M j).φ τ):=by
 have a:(S.M j).Φ (Gam D j τ) = exp (((S.M j).φ τ:ℂ) * I):=(S.M j).φΦ τ hτ
 have i0:(0:ℝ) ∈ Icc (0:ℝ) 3:=⟨le_rfl,by norm_num⟩
 have i3:(3:ℝ) ∈ Icc (0:ℝ) 3:=⟨by norm_num,le_rfl⟩
 unfold G
 rw [a,S.vΨ j]
 rw [<-(S.M j).φ3]
 exact ⟨(S.M j).φm.monotoneOn i0 hτ hτ.1,(S.M j).φm.monotoneOn hτ i3 hτ.2⟩
lemma G_arc (T:∀ j,Tip O j) (S:Six O T) (j:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
 S.G j (D.A j t) = dir j * (S.lam j t:ℂ):=by
 have t3:t ∈ Icc (0:ℝ) 3:=⟨ht.1,by linarith [ht.2]⟩
 have h:=S.G_gam j t3
 rw [Gam1 ht.2] at h
 rw [h,(S.edge j).v1 t ht]
lemma G_arc' (j:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
 S.G j (D.A (j+1) t) = dir (j+1) * (S.lam (j+1) t:ℂ):=by
 have t3:3 - t ∈ Icc (0:ℝ) 3:=⟨by linarith [ht.2],by linarith [ht.1]⟩
 have h:=S.G_gam j t3
 rw [Gam3 T (by linarith [ht.2]:(2:ℝ) ≤ 3 - t),sub_sub_cancel] at h
 rw [h,(S.edge j).v3 t ht,dir_succ]; ring
lemma G_on {m j:Fin 6} {t:ℝ} (ht:t ∈ Ioc (0:ℝ) 1) (h:D.A m t ∈ closure (O.R j)) :
 S.G j (D.A m t) = dir m * (S.lam m t:ℂ):=by
 have tI:t ∈ Icc (0:ℝ) 1:=⟨ht.1.le,ht.2⟩
 rcases arc_which O T ht h with e | e
 · rw [e]; exact G_arc T S j tI
 · rw [e]; exact S.G_arc' j tI
lemma G_zero (j:Fin 6):S.G j 0 = 0:=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have:=G_arc T S j z0
 rwa [ofReal_zero,D.zero,S.l0,ofReal_zero,mul_zero] at this
lemma G_agree {z:ℂ} {j k:Fin 6} (hj:z ∈ closure (O.R j)) (hk:z ∈ closure (O.R k)) :
 S.G j z = S.G k z:=by
 by_cases h:j = k
 · rw [h]
 obtain ⟨m,hm⟩:=mem_iUnion.1 (in_K_of_two O hj hk h)
 obtain ⟨t,ht,rfl⟩:=hm
 rcases eq_or_lt_of_le ht.1 with t0 | t0
 · show S.G j (D.A m t) = S.G k (D.A m t)
   rw [<-t0,ofReal_zero,D.zero,S.G_zero,S.G_zero]
 · rw [S.G_on ⟨t0,ht.2⟩ hj,S.G_on ⟨t0,ht.2⟩ hk]
noncomputable def F0 (z:ℂ):ℂ:=by
 classical
 exact if h:∃ j,z ∈ closure (O.R j) then S.G h.choose z else 0
lemma F0_eq {z:ℂ} {j:Fin 6} (h:z ∈ closure (O.R j)):S.F0 z = S.G j z:=by
 have e:∃ j,z ∈ closure (O.R j):=⟨j,h⟩
 unfold F0
 rw [dif_pos e]
 exact S.G_agree e.choose_spec h
lemma F0_arc (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
 S.F0 (D.A i t) = dir i * (S.lam i t:ℂ):=by
 rw [S.F0_eq (O.arc_sub_clR i (D.mem_arc i ht))]
 exact G_arc T S i ht
lemma F0_cont:ContinuousOn S.F0 (closedBall 0 1):=by
 have c:∀ j,ContinuousOn S.F0 (closure (O.R j)):=by
  intro j
  have h:ContinuousOn (S.G j) (closure (O.R j)):=
   continuousOn_const.mul ((S.CΨ j).continuous.comp_continuousOn (S.M j).cont)
  exact h.congr (fun z hz => S.F0_eq hz)
 have u:ContinuousOn S.F0 (⋃ j,closure (O.R j)):=
  (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_closure) c
 exact u.mono (fun z hz => mem_iUnion.2 (cl_union O hz))
end Six
lemma sec_meet {j k:Fin 6} (h:j ≠ k) {a b:ℂ} (ha:a ∈ Sec) (hb:b ∈ Sec)
 (e:dir j * a = dir k * b) (a0:a ≠ 0) :
 (k = j + 1 ∧ a = (‖a‖:ℂ) * exp (((π/3:ℝ):ℂ) * I) ∧ b = (‖a‖:ℂ)) ∨
 (j = k + 1 ∧ a = (‖a‖:ℂ) ∧ b = (‖a‖:ℂ) * exp (((π/3:ℝ):ℂ) * I)):=by
 have pip:=Real.pi_pos
 have nab:‖b‖ = ‖a‖:=by
  have:=congrArg (‖·‖) e
  simp only [norm_mul,norm_dir,one_mul] at this
  exact this.symm
 have na:(‖a‖:ℂ) ≠ 0:=by exact_mod_cast (norm_pos_iff.2 a0).ne'
 have rng:∀ c:ℂ,c ∈ Sec -> c ≠ 0 -> arg c ∈ Icc 0 (π/3):=by
  intro c hc c0
  obtain ⟨c1,c2,-⟩:=hc
  refine ⟨arg_nonneg_iff.2 c1,?_⟩
  by_contra h
  rw [not_le] at h
  have h1:c.re = ‖c‖ * Real.cos (arg c):=(norm_mul_cos_arg c).symm
  have h2:c.im = ‖c‖ * Real.sin (arg c):=(norm_mul_sin_arg c).symm
  have api:arg c ≤ π:=arg_le_pi c
  have:0 < Real.sin (arg c - π/3):=
   Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub,Real.sin_pi_div_three,Real.cos_pi_div_three] at this
  have p:=mul_pos (norm_pos_iff.2 c0) this
  have:‖c‖ * (Real.sin (arg c) * (1 / 2) - Real.cos (arg c) * (√3 / 2))
   = (c.im - √3 * c.re) / 2:=by rw [h1,h2]; ring
  rw [this] at p
  linarith
 have b0:b ≠ 0:=fun c => a0 (norm_eq_zero.1 (by rw [<-nab,c,norm_zero]))
 have A:=rng a ha a0
 have B:=rng b hb b0
 have fa:a = (‖a‖:ℂ) * exp ((arg a:ℂ) * I):=(norm_mul_exp_arg_mul_I a).symm
 have fb:b = (‖a‖:ℂ) * exp ((arg b:ℂ) * I):=by
  rw [<-nab]; exact (norm_mul_exp_arg_mul_I b).symm
 have ee:exp (((ang6 j + arg a:ℝ):ℂ) * I) = exp (((ang6 k + arg b:ℝ):ℂ) * I):=by
  refine mul_left_cancel₀ na ?_
  have s:∀ (i:Fin 6) (x:ℝ),(‖a‖:ℂ) * exp (((ang6 i + x:ℝ):ℂ) * I)
   = dir i * ((‖a‖:ℂ) * exp ((x:ℂ) * I)):=by
   intro i x
   rw [dir_eq,mul_left_comm,<-exp_add]; congr 2; push_cast; ring
  rw [s,s,<-fa,<-fb]; exact e
 obtain ⟨n,hn⟩:=eq_of_exp_eq ee
 have jl:=j.isLt
 have kl:=k.isLt
 have key:arg a - arg b = ((k.val:ℤ) - j.val + 6 * n:ℤ) * (π/3):=by
  unfold ang6 at hn
  push_cast
  linear_combination hn
 set q:ℤ:=(k.val:ℤ) - j.val + 6 * n with hq
 have q1:-1 ≤ q ∧ q ≤ 1:=by
  have l:-(π/3) ≤ (q:ℝ) * (π/3):=by rw [<-key]; linarith [A.1,B.2]
  have r:(q:ℝ) * (π/3) ≤ π/3:=by rw [<-key]; linarith [A.2,B.1]
  have p3:0 < π/3:=by positivity
  constructor
  · have:(-1:ℝ) ≤ q:=le_of_mul_le_mul_right (by linarith) p3
    exact_mod_cast this
  · have:(q:ℝ) ≤ 1:=le_of_mul_le_mul_right (by linarith) p3
    exact_mod_cast this
 have jk:j.val ≠ k.val:=fun c => h (Fin.ext c)
 have succ:∀ x y:Fin 6,(y.val = x.val + 1 ∨ (x.val = 5 ∧ y.val = 0)) -> y = x + 1:=by
  intro x y h
  apply Fin.ext
  rw [Fin.val_add]
  have:=x.isLt
  rcases h with h | ⟨h1,h2⟩
  · rw [h]; simp only [Fin.val_one]; omega
  · rw [h1,h2]; rfl
 have q3:q = 1 ∨ q = -1:=by omega
 rcases q3 with c | c
 · have e1:arg a = π/3 ∧ arg b = 0:=by
    rw [c] at key; push_cast at key
    constructor <;> linarith [A.1,A.2,B.1,B.2]
   refine Or.inl ⟨succ j k (by omega),?_,?_⟩
   · conv_lhs => rw [fa,e1.1]
   · conv_lhs => rw [fb,e1.2]
     simp
 · have e1:arg a = 0 ∧ arg b = π/3:=by
    rw [c] at key; push_cast at key
    constructor <;> linarith [A.1,A.2,B.1,B.2]
   refine Or.inr ⟨succ k j (by omega),?_,?_⟩
   · conv_lhs => rw [fa,e1.1]
     simp
   · conv_lhs => rw [fb,e1.2]
lemma sec_cover {w:ℂ} (hw:w ∈ closedBall (0:ℂ) 1):∃ j:Fin 6,∃ a ∈ Sec,w = dir j * a:=by
 have pip:=Real.pi_pos
 rw [mem_closedBall_zero_iff] at hw
 set θ:=toIcoMod Real.two_pi_pos 0 (arg w) with hθ
 have θm:θ ∈ Ico (0:ℝ) (0 + 2*π):=toIcoMod_mem_Ico _ _ _
 rw [zero_add] at θm
 have p3:0 < π/3:=by positivity
 set n:=⌊θ / (π/3)⌋₊ with hn
 have n0:(n:ℝ) ≤ θ / (π/3):=Nat.floor_le (div_nonneg θm.1 p3.le)
 have n1:θ / (π/3) < n + 1:=Nat.lt_floor_add_one _
 rw [le_div_iff₀ p3] at n0
 rw [div_lt_iff₀ p3] at n1
 have n6:n < 6:=by
  have:(n:ℝ) < 6:=by
   by_contra h
   rw [not_lt] at h
   have:=mul_le_mul_of_nonneg_right h p3.le
   linarith [θm.2]
  exact_mod_cast this
 set j:Fin 6:=⟨n,n6⟩ with hj
 set α:=θ - ang6 j with hα
 have aj:ang6 j = n * (π/3):=by simp only [ang6,hj]; ring
 have α0:0 ≤ α:=by rw [hα,aj]; linarith
 have α1:α ≤ π/3:=by rw [hα,aj]; linarith
 set a:=(‖w‖:ℂ) * exp ((α:ℂ) * I) with ha
 have are:a.re = ‖w‖ * Real.cos α:=by
  rw [ha,re_ofReal_mul,exp_ofReal_mul_I_re]
 have aim:a.im = ‖w‖ * Real.sin α:=by
  rw [ha,im_ofReal_mul,exp_ofReal_mul_I_im]
 refine ⟨j,a,⟨?_,?_,?_⟩,?_⟩
 · rw [aim]
   exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi α0 (by linarith))
 · have h:0 ≤ Real.sin (π/3 - α):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
   rw [Real.sin_sub,Real.sin_pi_div_three,Real.cos_pi_div_three] at h
   have:=mul_nonneg (norm_nonneg w) h
   rw [aim,are]
   nlinarith
 · rw [normSq_eq_norm_sq,ha,norm_mul,norm_real,norm_exp_ofReal_mul_I,mul_one,
    Real.norm_eq_abs,abs_norm]
   nlinarith [norm_nonneg w]
 · have e:dir j * a = (‖w‖:ℂ) * exp ((θ:ℂ) * I):=by
    rw [ha,dir_eq,mul_left_comm,<-exp_add]; congr 2; rw [hα]; push_cast; ring
   rw [e]
   have:exp ((θ:ℂ) * I) = exp ((arg w:ℂ) * I):=by
    have h:=toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (arg w)
    rw [<-hθ,zsmul_eq_mul] at h
    conv_rhs => rw [<-h]
    rw [<-exp_int_two_pi θ (toIcoDiv Real.two_pi_pos 0 (arg w))]
    try push_cast
   rw [this,norm_mul_exp_arg_mul_I]
namespace Six
variable {O T} (S:Six O T)
lemma F0_maps:MapsTo S.F0 (closedBall 0 1) (closedBall 0 1):=by
 intro z hz
 obtain ⟨j,hj⟩:=cl_union O hz
 rw [S.F0_eq hj,mem_closedBall_zero_iff]
 have m:(S.M j).Φ z ∈ closedBall (0:ℂ) 1:=(S.M j).bij.mapsTo hj
 unfold G
 rw [norm_mul,norm_dir,one_mul]
 exact Sec_norm ((S.bΨ j).mapsTo m)
lemma piece_inj (j:Fin 6):InjOn (fun z => S.Ψ j ((S.M j).Φ z)) (closure (O.R j)):=by
 intro x hx y hy e
 exact (S.M j).bij.injOn hx hy
  ((S.bΨ j).injOn ((S.M j).bij.mapsTo hx) ((S.M j).bij.mapsTo hy) e)
lemma F0_inj:InjOn S.F0 (closedBall 0 1):=by
 intro x hx y hy e
 obtain ⟨j,hj⟩:=cl_union O hx
 obtain ⟨k,hk⟩:=cl_union O hy
 rw [S.F0_eq hj,S.F0_eq hk] at e
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have zc:∀ i,(0:ℂ) ∈ closure (O.R i):=by
  intro i
  have:=O.arc_sub_clR i (D.mem_arc i z0)
  rwa [ofReal_zero,D.zero] at this
 have sect:∀ i,∀ z ∈ closure (O.R i),S.Ψ i ((S.M i).Φ z) ∈ Sec:=fun i z h =>
  (S.bΨ i).mapsTo ((S.M i).bij.mapsTo h)
 by_cases h:j = k
 · subst h
   exact S.piece_inj j hj hk (mul_left_cancel₀ (dir_ne j) e)
 set a:=S.Ψ j ((S.M j).Φ x) with ha
 set b:=S.Ψ k ((S.M k).Φ y) with hb
 have e':dir j * a = dir k * b:=e
 by_cases a0:a = 0
 · have b0:b = 0:=by
    rw [a0,mul_zero] at e'
    exact (mul_eq_zero.1 e'.symm).resolve_left (dir_ne k)
   have zero:∀ i,∀ z ∈ closure (O.R i),S.Ψ i ((S.M i).Φ z) = 0 -> z = 0:=by
    intro i z hz h
    refine S.piece_inj i hz (zc i) ?_
    have g:=S.G_zero i
    unfold G at g
    simp only
    rw [h,(mul_eq_zero.1 g).resolve_left (dir_ne i)]
   rw [zero j x hj (by rw [<-ha,a0]),zero k y hk (by rw [<-hb,b0])]
 have n1:‖a‖ ≤ 1:=Sec_norm (sect j x hj)
 have common:∀ m:Fin 6,∀ r:ℝ,r ∈ Icc (0:ℝ) 1 -> ∃ t ∈ Icc (0:ℝ) 1,S.lam m t = r:=by
  intro m r hr
  have:r ∈ Icc (S.lam m 0) (S.lam m 1):=by rw [S.l0,S.l1]; exact hr
  obtain ⟨t,ht,e⟩:=intermediate_value_Icc zero_le_one (S.lc m).continuousOn this
  exact ⟨t,ht,e⟩
 have finish:∀ i i':Fin 6,i' = i + 1 -> ∀ z ∈ closure (O.R i),∀ w ∈ closure (O.R i'),
  ∀ r:ℝ,r ∈ Icc (0:ℝ) 1 →
  S.Ψ i ((S.M i).Φ z) = (r:ℂ) * exp (((π/3:ℝ):ℂ) * I) →
  S.Ψ i' ((S.M i').Φ w) = (r:ℂ) -> z = w:=by
  intro i i' hi z hz w hw r hr h1 h2
  obtain ⟨t,ht,lt⟩:=common i' r hr
  have c1:D.A i' t ∈ closure (O.R i):=by
   rw [hi]; exact O.arc_sub_clR' i (D.mem_arc _ ht)
  have c2:D.A i' t ∈ closure (O.R i'):=O.arc_sub_clR i' (D.mem_arc _ ht)
  have z1:z = D.A i' t:=by
   refine S.piece_inj i hz c1 (mul_left_cancel₀ (dir_ne i) ?_)
   have g:=S.G_arc' i ht
   rw [<-hi] at g
   unfold G at g
   simp only
   rw [g,h1,lt,hi,dir_succ]; ring
  have w1:w = D.A i' t:=by
   refine S.piece_inj i' hw c2 (mul_left_cancel₀ (dir_ne i') ?_)
   have g:=G_arc T S i' ht
   unfold G at g
   simp only
   rw [g,h2,lt]
  rw [z1,w1]
 have nr:‖a‖ ∈ Icc (0:ℝ) 1:=⟨norm_nonneg _,n1⟩
 rcases sec_meet h (sect j x hj) (sect k y hk) e' a0 with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
 · exact finish j k h1 x hj y hk ‖a‖ nr h2 h3
 · exact (finish k j h1 y hk x hj ‖a‖ nr h3 h2).symm
lemma F0_surj:SurjOn S.F0 (closedBall 0 1) (closedBall 0 1):=by
 intro w hw
 obtain ⟨j,a,ha,e⟩:=sec_cover hw
 obtain ⟨v,hv,e1⟩:=(S.bΨ j).surjOn ha
 obtain ⟨z,hz,e2⟩:=(S.M j).bij.surjOn hv
 have zd:z ∈ closedBall (0:ℂ) 1:=O.cl_sub_disc j hz
 refine ⟨z,zd,?_⟩
 rw [S.F0_eq hz]
 unfold G
 rw [e2,e1,e]
end Six
end Glue6
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
open Origin
section Tubes
variable (D:Data) {w a:ℝ -> ℝ} (P:Prf w a)
noncomputable def Wc (w:ℝ -> ℝ) (i:Fin 6) (q:ℝ × ℝ):ℝ × ℝ:=
 (q.1,D.dT i q.1 * w (q.2 / D.dT i q.1))
include P
lemma w_one:w 1 = 1:=P.id 1 le_rfl
lemma w_bound {x:ℝ} (hx:|x| ≤ 1):|w x| ≤ 1:=by
 rw [abs_le] at hx ⊢
 have h1:=P.mono.monotone hx.1
 have h2:=P.mono.monotone hx.2
 rw [P.odd,w_one P] at h1
 rw [w_one P] at h2
 exact ⟨h1,h2⟩
lemma Wc_le {i:Fin 6} {q:ℝ × ℝ} (h:|q.2| ≤ D.dT i q.1):|(Wc D w i q).2| ≤ D.dT i q.1:=by
 have d0:0 ≤ D.dT i q.1:=le_trans (abs_nonneg _) h
 unfold Wc
 simp only
 rw [abs_mul,abs_of_nonneg d0]
 refine mul_le_of_le_one_right d0 (w_bound P ?_)
 rcases eq_or_lt_of_le d0 with c | c
 · rw [<-c,div_zero,abs_zero]; exact zero_le_one
 · rw [abs_div,abs_of_pos c,div_le_one c]; exact h
lemma Wc_edge {i:Fin 6} {q:ℝ × ℝ} (h:|q.2| = D.dT i q.1):Wc D w i q = q:=by
 unfold Wc
 refine Prod.ext rfl ?_
 simp only
 rcases eq_or_lt_of_le (le_trans (abs_nonneg _) h.le) with c | c
 · rw [<-c,zero_mul]
   rw [<-c] at h
   exact (abs_eq_zero.1 h).symm
 · rcases (abs_eq c.le).1 h with e | e
   · rw [e,div_self c.ne',w_one P,mul_one]
   · rw [e,neg_div,div_self c.ne',P.odd,w_one P]; ring
lemma Wc_out {i:Fin 6} {q:ℝ × ℝ} (d0:0 < D.dT i q.1) (h:D.dT i q.1 ≤ |q.2|) :
 Wc D w i q = q:=by
 unfold Wc
 refine Prod.ext rfl ?_
 simp only
 have key:∀ x:ℝ,1 ≤ |x| -> w x = x:=by
  intro x hx
  rcases le_abs.1 hx with c | c
  · exact P.id x c
  · have:=P.id (-x) c
    rw [P.odd] at this; linarith
 rw [key _ (by rw [abs_div,abs_of_pos d0,one_le_div d0]; exact h),mul_div_cancel₀ _ d0.ne']
lemma Wc_zero (i:Fin 6) (t:ℝ):Wc D w i (t,0) = (t,0):=by
 unfold Wc
 simp [P.zero]
lemma Wc_inj {i:Fin 6}:InjOn (Wc D w i) (D.E i):=by
 intro x hx y hy e
 have e1:x.1 = y.1:=(Prod.ext_iff.1 e).1
 have e2:=(Prod.ext_iff.1 e).2
 unfold Wc at e2
 simp only at e2
 rw [<-e1] at e2
 refine Prod.ext e1 ?_
 have d0:0 ≤ D.dT i x.1:=le_trans (abs_nonneg _) hx.2
 rcases eq_or_lt_of_le d0 with c | c
 · have a:|x.2| ≤ 0:=c ▸ hx.2
   have b:|y.2| ≤ 0:=by rw [c,e1]; exact hy.2
   rw [abs_nonpos_iff.1 a,abs_nonpos_iff.1 b]
 · have:=P.mono.injective (mul_left_cancel₀ c.ne' e2)
   exact (div_left_inj' c.ne').1 this
lemma Wc_maps {i:Fin 6}:MapsTo (Wc D w i) (D.E i) (D.E i):=fun q hq =>
 ⟨hq.1,Wc_le D P hq.2⟩
lemma Wc_surj {i:Fin 6}:SurjOn (Wc D w i) (D.E i) (D.E i):=by
 intro q hq
 have d0:0 ≤ D.dT i q.1:=le_trans (abs_nonneg _) hq.2
 rcases eq_or_lt_of_le d0 with c | c
 · have:q.2 = 0:=abs_nonpos_iff.1 (c ▸ hq.2)
   have e:q = (q.1,0):=Prod.ext rfl this
   refine ⟨q,hq,?_⟩
   rw [e,Wc_zero D P]
 · have cw:Continuous w:=P.C.continuous
   have m:q.2 / D.dT i q.1 ∈ Icc (w (-1)) (w 1):=by
    rw [P.odd,w_one P]
    have:=abs_le.1 hq.2
    constructor
    · rw [le_div_iff₀ c]; linarith [this.1]
    · rw [div_le_one c]; exact this.2
   obtain ⟨x,hx,e⟩:=intermediate_value_Icc (by norm_num:(-1:ℝ) ≤ 1) cw.continuousOn m
   refine ⟨(q.1,D.dT i q.1 * x),⟨hq.1,?_⟩,?_⟩
   · simp only
     rw [abs_mul,abs_of_pos c]
     exact mul_le_of_le_one_right c.le (abs_le.2 hx)
   · unfold Wc
     refine Prod.ext rfl ?_
     simp only
     rw [mul_div_cancel_left₀ _ c.ne',e,mul_div_cancel₀ _ c.ne']
lemma Wc_cont (i:Fin 6):ContinuousOn (Wc D w i) (D.E i):=by
 refine continuousOn_fst.prodMk (fun q hq => ?_)
 have d0:0 ≤ D.dT i q.1:=le_trans (abs_nonneg _) hq.2
 have dc:ContinuousWithinAt (fun q:ℝ × ℝ => D.dT i q.1) (D.E i) q:=
  ((D.contdT i).comp continuousOn_fst (fun p hp => hp.1)) q hq
 have cw:Continuous w:=P.C.continuous
 rcases eq_or_lt_of_le d0 with c | c
 · have v:D.dT i q.1 * w (q.2 / D.dT i q.1) = 0:=by rw [<-c,zero_mul]
   rw [ContinuousWithinAt,v]
   have l:Tendsto (fun q:ℝ × ℝ => D.dT i q.1) (𝓝[D.E i] q) (𝓝 0):=by
    have:=dc.tendsto
    rwa [<-c] at this
   refine squeeze_zero_norm' ?_ l
   filter_upwards [self_mem_nhdsWithin] with p hp
   exact Wc_le D P (i:=i) (q:=p) hp.2
 · exact dc.mul (cw.continuousAt.comp_continuousWithinAt
    (continuous_snd.continuousWithinAt.div dc c.ne'))
omit P in
noncomputable def inv (i:Fin 6):ℂ -> ℝ × ℝ:=invFunOn (D.T i) (D.E i)
omit P in
lemma inv_T {i:Fin 6} {q:ℝ × ℝ} (hq:q ∈ D.E i):inv D i (D.T i q) = q:=
 (D.T_inj i).leftInvOn_invFunOn hq
noncomputable def Wm (w:ℝ -> ℝ) (i:Fin 6) (z:ℂ):ℂ:=D.T i (Wc D w i (inv D i z))
lemma Wm_T {i:Fin 6} {q:ℝ × ℝ} (hq:q ∈ D.E i):Wm D w i (D.T i q) = D.T i (Wc D w i q):=by
 unfold Wm; rw [inv_T D hq]
lemma Wm_M {i:Fin 6}:MapsTo (Wm D w i) (D.M i) (D.M i):=by
 rintro z ⟨q,hq,rfl⟩
 rw [Wm_T D P hq]
 exact ⟨_,Wc_maps D P hq,rfl⟩
lemma Wm_zero (i:Fin 6):Wm D w i 0 = 0:=by
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have e:D.T i (0,0) = 0:=by rw [D.T_real,ofReal_zero,D.zero]
 have:=Wm_T D P (i:=i) (D.E_real i z0)
 rwa [Wc_zero D P,e] at this
omit P in
lemma M_meet {i k:Fin 6} (h:i ≠ k) {z:ℂ} (hi:z ∈ D.M i) (hk:z ∈ D.M k):z = 0:=by
 obtain ⟨p,hp,rfl⟩:=hi
 obtain ⟨q,hq,e⟩:=hk
 have h0:=(D.T_disj h hp hq e.symm).1
 have d0:D.dT i p.1 = 0:=by rw [h0,D.dT_zero]
 have p2:p.2 = 0:=abs_nonpos_iff.1 (d0 ▸ hp.2)
 have:p = (0,0):=Prod.ext h0 p2
 rw [this,D.T_real,ofReal_zero,D.zero]
noncomputable def Wf (w:ℝ -> ℝ) (z:ℂ):ℂ:=by
 classical
 exact if h:∃ i,z ∈ D.M i then Wm D w h.choose z else z
lemma Wf_M {i:Fin 6} {z:ℂ} (h:z ∈ D.M i):Wf D w z = Wm D w i z:=by
 have e:∃ i,z ∈ D.M i:=⟨i,h⟩
 unfold Wf
 rw [dif_pos e]
 by_cases c:e.choose = i
 · rw [c]
 have z0:=M_meet D c e.choose_spec h
 exact (congrArg (Wm D w e.choose) z0).trans ((Wm_zero D P e.choose).trans
  ((Wm_zero D P i).symm.trans (congrArg (Wm D w i) z0).symm))
omit P in
lemma Wf_off {z:ℂ} (h:∀ i,z ∉ D.M i):Wf D w z = z:=by
 unfold Wf
 exact dif_neg (not_exists.2 h)
lemma Wf_T {i:Fin 6} {q:ℝ × ℝ} (hq:q ∈ D.E i):Wf D w (D.T i q) = D.T i (Wc D w i q):=by
 rw [Wf_M D P (i:=i) ⟨q,hq,rfl⟩,Wm_T D P hq]
lemma Wf_arc (i:Fin 6) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1):Wf D w (D.A i t) = D.A i t:=by
 have:=Wf_T D P (D.E_real i ht)
 rwa [Wc_zero D P,D.T_real] at this
omit P in
lemma M_disc (i:Fin 6):D.M i ⊆ closedBall 0 1:=by
 rintro z ⟨q,hq,rfl⟩
 rw [mem_closedBall_zero_iff]
 rcases lt_or_eq_of_le hq.1.2 with h | h
 · exact (D.T_norm_lt hq h).le
 · have d0:D.dT i q.1 = 0:=by rw [h,D.dT_one]
   have q2:q.2 = 0:=abs_nonpos_iff.1 (d0 ▸ hq.2)
   have:q = (1,0):=Prod.ext h q2
   rw [this,D.T_real,ofReal_one,D.one]
lemma Wf_maps:MapsTo (Wf D w) (closedBall 0 1) (closedBall 0 1):=by
 intro z hz
 by_cases h:∃ i,z ∈ D.M i
 · obtain ⟨i,hi⟩:=h
   rw [Wf_M D P hi]
   exact M_disc D i (Wm_M D P hi)
 · rw [Wf_off D (not_exists.1 h)]; exact hz
lemma Wf_surj:SurjOn (Wf D w) (closedBall 0 1) (closedBall 0 1):=by
 intro y hy
 by_cases h:∃ i,y ∈ D.M i
 · obtain ⟨i,q',hq',rfl⟩:=h
   obtain ⟨q,hq,e⟩:=Wc_surj D P hq'
   refine ⟨D.T i q,M_disc D i ⟨q,hq,rfl⟩,?_⟩
   rw [Wf_T D P hq,e]
 · exact ⟨y,hy,Wf_off D (not_exists.1 h)⟩
lemma Wf_inj:Injective (Wf D w):=by
 intro x y e
 have pre:∀ (i:Fin 6) (z:ℂ),z ∈ D.M i -> Wm D w i z = 0 -> z = 0:=by
  rintro i z ⟨q,hq,rfl⟩ h
  have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have o:D.T i (0,0) = 0:=by rw [D.T_real,ofReal_zero,D.zero]
  rw [Wm_T D P hq] at h
  have:Wc D w i q = (0,0):=
   D.T_inj i (Wc_maps D P hq) (D.E_real i z0) (by rw [h,o])
  have:q = (0,0):=Wc_inj D P hq (D.E_real i z0) (by rw [this,Wc_zero D P])
  rw [this,o]
 by_cases hx:∃ i,x ∈ D.M i <;> by_cases hy:∃ i,y ∈ D.M i
 · obtain ⟨i,hi⟩:=hx
   obtain ⟨k,hk⟩:=hy
   rw [Wf_M D P hi,Wf_M D P hk] at e
   by_cases c:i = k
   · subst c
     obtain ⟨p,hp,rfl⟩:=hi
     obtain ⟨q,hq,rfl⟩:=hk
     rw [Wm_T D P hp,Wm_T D P hq] at e
     have:=D.T_inj i (Wc_maps D P hp) (Wc_maps D P hq) e
     rw [Wc_inj D P hp hq this]
   · have m1:=Wm_M D P hi
     have m2:=Wm_M D P hk
     rw [<-e] at m2
     have o:=M_meet D c m1 m2
     rw [pre i x hi o,pre k y hk (e ▸ o)]
 · obtain ⟨i,hi⟩:=hx
   rw [Wf_M D P hi,Wf_off D (not_exists.1 hy)] at e
   exact absurd ⟨i,e ▸ Wm_M D P hi⟩ hy
 · obtain ⟨i,hi⟩:=hy
   rw [Wf_M D P hi,Wf_off D (not_exists.1 hx)] at e
   exact absurd ⟨i,e.symm ▸ Wm_M D P hi⟩ hx
 · rwa [Wf_off D (not_exists.1 hx),Wf_off D (not_exists.1 hy)] at e
omit P in
lemma isCompact_M (i:Fin 6):IsCompact (D.M i):=
 (isCompact_E D i).image_of_continuousOn (contT i)
omit P in
lemma tube_sub_M (i:Fin 6):D.A i '' Origin.W D i ⊆ D.M i:=by
 rintro z ⟨s,⟨h1,h2⟩,rfl⟩
 refine ⟨(s.re,s.im),⟨Ioo_subset_Icc_self h1,h2.le⟩,?_⟩
 simp [Data.T,re_add_im]
lemma Wf_cont:Continuous (Wf D w):=by
 set C:Set ℂ:=closure (⋃ i,D.M i)ᶜ with hC
 set f:Option (Fin 6) -> Set ℂ:=fun o => o.elim C D.M with hf
 have cover:⋃ o,f o = univ:=by
  refine eq_univ_of_forall (fun z => ?_)
  by_cases h:∃ i,z ∈ D.M i
  · obtain ⟨i,hi⟩:=h
    exact mem_iUnion.2 ⟨some i,hi⟩
  · refine mem_iUnion.2 ⟨none,subset_closure ?_⟩
    simpa using h
 have closed:∀ o,IsClosed (f o):=by
  rintro (_ | i)
  · exact isClosed_closure
  · exact (isCompact_M D i).isClosed
 refine (locallyFinite_of_finite f).continuous cover closed ?_
 rintro (_ | i)
 · have:EqOn (Wf D w) id C:=by
    intro z hz
    by_cases h:∃ i,z ∈ D.M i
    swap
    · exact Wf_off D (not_exists.1 h)
    obtain ⟨i,q,hq,rfl⟩:=h
    have edge:|q.2| = D.dT i q.1:=by
     refine le_antisymm hq.2 (not_lt.1 fun c => ?_)
     have d0:0 < D.dT i q.1:=lt_of_le_of_lt (abs_nonneg _) c
     have t0:q.1 ≠ 0:=fun e => by rw [e,D.dT_zero] at d0; exact lt_irrefl _ d0
     have t1:q.1 ≠ 1:=fun e => by rw [e,D.dT_one] at d0; exact lt_irrefl _ d0
     have t01:q.1 ∈ Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne hq.1.1 (Ne.symm t0),
      lt_of_le_of_ne hq.1.2 t1⟩
     have mem:D.T i q ∈ D.A i '' Origin.W D i:=by
      refine ⟨(q.1:ℂ) + (q.2:ℂ) * I,⟨by simpa using t01,?_⟩,rfl⟩
      simpa using c
     obtain ⟨y,y1,y2⟩:=mem_closure_iff.1 hz _ (isOpen_AW i) mem
     exact y2 (mem_iUnion.2 ⟨i,tube_sub_M D i y1⟩)
    rw [Wf_T D P hq,Wc_edge D P edge]; rfl
   exact continuousOn_id.congr this
 · have ic:ContinuousOn (inv D i) (D.M i):=
    continuousOn_invFunOn_compact (isCompact_E D i) (contT i) (D.T_inj i)
   have im:MapsTo (inv D i) (D.M i) (D.E i):=fun z hz => invFunOn_mem hz
   have h:ContinuousOn (Wm D w i) (D.M i):=
    (contT i).comp ((Wc_cont D P i).comp ic im) (fun z hz => Wc_maps D P (im hz))
   exact h.congr (fun z hz => Wf_M D P hz)
end Tubes
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real
open Origin
section Zed
variable {D:Data} {O:Origin D} {T:∀ j,Tip O j} (S:Six O T) {w a:ℝ -> ℝ} (P:Prf w a)
def Cor (D:Data):Set ℂ:=insert 0 (range fun i => D.A i 1)
lemma Cor_sub_K:Cor D ⊆ D.K:=by
 rintro z (h | ⟨i,rfl⟩)
 · rw [h]; exact D.zero_mem_K
 · have:=D.arc_sub_K i (D.mem_arc i (t:=1) ⟨zero_le_one,le_rfl⟩)
   rwa [ofReal_one] at this
lemma nc {j:Fin 6} {z:ℂ} (h:z ∉ Cor D) (T:∀ j,Tip O j) :
 z ≠ Gam D j 0 ∧ z ≠ Gam D j 1 ∧ z ≠ Gam D j 2:=by
 refine ⟨fun c => h ?_,fun c => h ?_,fun c => h ?_⟩
 · rw [c,Gam1 zero_le_one,ofReal_zero,D.zero]; exact mem_insert _ _
 · rw [c,Gam1 le_rfl,ofReal_one]; exact mem_insert_of_mem _ ⟨j,rfl⟩
 · rw [c,Gam3 T le_rfl,show (3:ℝ) - 2 = 1 by norm_num,ofReal_one]
   exact mem_insert_of_mem _ ⟨j+1,rfl⟩
include S in
lemma G_smooth {j:Fin 6} {z:ℂ} (hz:z ∈ closure (O.R j)) (h:z ∉ Cor D) :
 ∃ (U:Set ℂ) (H:ℂ -> ℂ),IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 2 H U ∧
  EqOn (S.G j) H (U ∩ closure (O.R j)):=by
 obtain ⟨c1,c2,c3⟩:=nc (j:=j) h T
 obtain ⟨U,E,oU,zU,an,eq⟩:=(S.M j).smooth z hz c1 c2 c3
 refine ⟨U,fun y => dir j * S.Ψ j (E y),oU,zU,?_,fun y hy => ?_⟩
 · have e:ContDiffOn ℝ 2 E U:=
    (an.contDiffOn (n:=2) oU.uniqueDiffOn).restrict_scalars ℝ
   exact contDiffOn_const.mul ((S.CΨ j).comp_contDiffOn e)
 · show dir j * S.Ψ j ((S.M j).Φ y) = dir j * S.Ψ j (E y)
   rw [eq hy]
lemma dT_C2 (D:Data) (i:Fin 6) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1):ContDiffAt ℝ 2 (D.dT i) t:=by
 have h:AnalyticAt ℂ (D.A i) (t:ℂ):=D.an i _ (D.real_mem (Ioo_subset_Icc_self ht))
 have h2:ContDiffAt ℝ 2 (fun s:ℝ => D.A i s) t:=
  (h.contDiffAt.restrict_scalars ℝ).comp t ofRealCLM.contDiff.contDiffAt
 have h3:ContDiffAt ℝ 2 (fun s:ℝ => normSq (D.A i s)) t:=normSq_C2.contDiffAt.comp t h2
 exact (contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_const.sub h3)
include P in
lemma Wc_C2 (D:Data) (i:Fin 6) {q:ℝ × ℝ} (h1:q.1 ∈ Ioo (0:ℝ) 1) :
 ContDiffAt ℝ 2 (Wc D w i) q:=by
 have d:ContDiffAt ℝ 2 (fun q:ℝ × ℝ => D.dT i q.1) q:=
  (dT_C2 D i h1).comp q contDiffAt_fst
 have d0:D.dT i q.1 ≠ 0:=(D.dT_pos i h1).ne'
 exact contDiffAt_fst.prodMk (d.mul (P.C.contDiffAt.comp q (contDiffAt_snd.div d d0)))
lemma T_C2 (D:Data) (i:Fin 6) {q:ℝ × ℝ} (h:(q.1:ℂ) + (q.2:ℂ) * I ∈ thickening D.δ I01) :
 ContDiffAt ℝ 2 (D.T i) q:=by
 have a:ContDiffAt ℝ 2 (D.A i) ((q.1:ℂ) + (q.2:ℂ) * I):=
  ((D.an i _ h).contDiffAt).restrict_scalars ℝ
 have b:ContDiffAt ℝ 2 (fun q:ℝ × ℝ => (q.1:ℂ) + (q.2:ℂ) * I) q:=
  (ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_fst).add
   ((ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_snd).mul contDiffAt_const)
 exact a.comp q b
lemma comp_T (D:Data) (i:Fin 6) {H:ℂ -> ℂ} {q:ℝ × ℝ} (h:ContDiffAt ℝ 2 H (D.T i q))
 (hv:(q.1:ℂ) + (q.2:ℂ) * I ∈ thickening D.δ I01) :
 ContDiffAt ℝ 2 (fun q => H (D.T i q)) q:=
 ContDiffAt.comp (g:=H) (f:=D.T i) q h (T_C2 D i hv)
include P in
lemma comp_TW (D:Data) (i:Fin 6) {H:ℂ -> ℂ} {q:ℝ × ℝ} (h1:q.1 ∈ Ioo (0:ℝ) 1)
 (h:ContDiffAt ℝ 2 H (D.T i (Wc D w i q)))
 (hv:((Wc D w i q).1:ℂ) + ((Wc D w i q).2:ℂ) * I ∈ thickening D.δ I01) :
 ContDiffAt ℝ 2 (fun q => H (D.T i (Wc D w i q))) q:=
 ContDiffAt.comp (g:=fun q' => H (D.T i q')) (f:=Wc D w i) q (comp_T D i h hv)
  (Wc_C2 P D i h1)
noncomputable def qf (D:Data) (i:Fin 6) (y:ℂ):ℝ × ℝ:=
 ((invFunOn (D.A i) (thickening D.δ I01) y).re,(invFunOn (D.A i) (thickening D.δ I01) y).im)
lemma EV (D:Data) {i:Fin 6} {q:ℝ × ℝ} (hq:q ∈ D.E i) :
 (q.1:ℂ) + (q.2:ℂ) * I ∈ thickening D.δ I01:=D.cth_sub (D.E_mem hq)
lemma AV_open (D:Data) (i:Fin 6):IsOpen (D.A i '' thickening D.δ I01):=by
 rw [isOpen_iff_mem_nhds]
 rintro y ⟨s,hs,rfl⟩
 exact A_image_nhds i hs (isOpen_thickening.mem_nhds hs)
lemma qf_T (D:Data) (i:Fin 6) {y:ℂ} (hy:y ∈ D.A i '' thickening D.δ I01) :
 D.T i (qf D i y) = y ∧ (((qf D i y).1:ℂ) + ((qf D i y).2:ℂ) * I)
  = invFunOn (D.A i) (thickening D.δ I01) y ∧
  (((qf D i y).1:ℂ) + ((qf D i y).2:ℂ) * I) ∈ thickening D.δ I01:=by
 have e:(((qf D i y).1:ℂ) + ((qf D i y).2:ℂ) * I)
  = invFunOn (D.A i) (thickening D.δ I01) y:=re_add_im _
 refine ⟨?_,e,e ▸ invFunOn_mem hy⟩
 show D.A i (((qf D i y).1:ℂ) + ((qf D i y).2:ℂ) * I) = y
 rw [e]; exact invFunOn_eq hy
lemma qf_of (D:Data) (i:Fin 6) {q:ℝ × ℝ}
 (hq:(q.1:ℂ) + (q.2:ℂ) * I ∈ thickening D.δ I01):qf D i (D.T i q) = q:=by
 have:invFunOn (D.A i) (thickening D.δ I01) (D.T i q) = (q.1:ℂ) + (q.2:ℂ) * I:=
  (D.inj i).leftInvOn_invFunOn hq
 unfold qf
 rw [this]
 refine Prod.ext (by simp) (by simp)
lemma qf_C2 (D:Data) (i:Fin 6) {y:ℂ} (hy:y ∈ D.A i '' thickening D.δ I01) :
 ContDiffAt ℝ 2 (qf D i) y:=by
 have Vc:IsPreconnected (thickening D.δ I01):=by
  have:Convex ℝ I01:=(convex_Icc (0:ℝ) 1).linear_image ofRealCLM.toLinearMap
  exact (this.thickening D.δ).isPreconnected
 have gan:=inv_holo isOpen_thickening Vc (D.an i) (D.inj i)
 have gC:ContDiffAt ℝ 2 (invFunOn (D.A i) (thickening D.δ I01)) y:=
  (gan y hy).contDiffAt.restrict_scalars ℝ
 exact (reCLM.contDiff.contDiffAt.comp y gC).prodMk (imCLM.contDiff.contDiffAt.comp y gC)
include P in
lemma Z_off {z0:ℂ} (hz:z0 ∈ closedBall (0:ℂ) 1) (hc:z0 ∉ Cor D) (hM:∀ i,z0 ∉ D.M i) :
 ContDiffWithinAt ℝ 2 (fun z => S.F0 (Wf D w z)) (closedBall 0 1) z0:=by
 have closedM:∀ k,IsClosed (D.M k):=fun k => (isCompact_M D k).isClosed
 obtain ⟨j,hj⟩:=cl_union O hz
 have hK:z0 ∉ D.K:=by
  intro h
  obtain ⟨i,t,ht,e⟩:=mem_iUnion.1 h
  exact hM i ⟨(t,0),D.E_real i ht,by rw [D.T_real]; exact e⟩
 obtain ⟨η,η0,-,hη⟩:=near_R O hK hj
 obtain ⟨U,H,oU,zU,cH,eq⟩:=G_smooth S hj hc
 have ev:∀ᶠ y in 𝓝 z0,(∀ k,y ∉ D.M k) ∧ y ∈ ball z0 η ∧ y ∈ U:=by
  have h1:∀ᶠ y in 𝓝 z0,∀ k,y ∉ D.M k:=eventually_all.2 fun k =>
   (closedM k).isOpen_compl.mem_nhds (hM k)
  exact h1.and (Filter.Eventually.and (ball_mem_nhds z0 η0) (oU.mem_nhds zU))
 have key:(fun z => S.F0 (Wf D w z)) =ᶠ[𝓝[closedBall 0 1] z0] H:=by
  filter_upwards [nhdsWithin_le_nhds ev,self_mem_nhdsWithin] with y ⟨y1,y2,y3⟩ yb
  have yR:y ∈ closure (O.R j):=hη ⟨y2,yb⟩
  rw [Wf_off D y1,S.F0_eq yR]
  exact eq ⟨y3,yR⟩
 have at0:S.F0 (Wf D w z0) = H z0:=by
  rw [Wf_off D hM,S.F0_eq hj]; exact eq ⟨zU,hj⟩
 exact ((cH.contDiffAt (oU.mem_nhds zU)).contDiffWithinAt).congr_of_eventuallyEq key at0
include P in
lemma Z_beside {i:Fin 6} {q0:ℝ × ℝ} (hq0:q0 ∈ D.E i) (z00:D.T i q0 ≠ 0)
 (t01:q0.1 ∈ Ioo (0:ℝ) 1) (n0:q0.2 ≠ 0) :
 ContDiffAt ℝ 2 (fun z => S.F0 (Wf D w z)) (D.T i q0):=by
 have closedM:∀ k,IsClosed (D.M k):=fun k => (isCompact_M D k).isClosed
 set z0:=D.T i q0 with e0
 have s0V:=EV D hq0
 have zAV:z0 ∈ D.A i '' thickening D.δ I01:=⟨_,s0V,rfl⟩
 have qz:qf D i z0 = q0:=qf_of D i s0V
 have qC:ContDiffAt ℝ 2 (qf D i) z0:=qf_C2 D i zAV
 have Wz:Wf D w z0 = D.T i (Wc D w i q0):=Wf_T D P hq0
 have d0:0 < D.dT i q0.1:=D.dT_pos i t01
 have side:∃ k,Wf D w z0 ∈ O.R k:=by
  have le:=Wc_le D P (i:=i) hq0.2
  rcases lt_or_gt_of_ne n0 with c | c
  · have neg:(Wc D w i q0).2 < 0:=by
     refine mul_neg_of_pos_of_neg d0 ?_
     rw [<-P.zero]; exact P.mono (div_neg_of_neg_of_pos c d0)
    refine ⟨i-1,O.V_sub_R i ?_⟩
    rw [Wz]
    exact ⟨Wc D w i q0,⟨t01,(abs_le.1 le).1,neg⟩,rfl⟩
  · have pos:0 < (Wc D w i q0).2:=by
     refine mul_pos d0 ?_
     rw [<-P.zero]; exact P.mono (div_pos c d0)
    refine ⟨i,O.U_sub_R i ?_⟩
    rw [Wz]
    exact ⟨Wc D w i q0,⟨t01,pos,(abs_le.1 le).2⟩,rfl⟩
 obtain ⟨k,hk⟩:=side
 have nc':Wf D w z0 ∉ Cor D:=fun c => (O.R_sub k hk).2 (Cor_sub_K c)
 obtain ⟨U,H,oU,zU,cH,eq⟩:=G_smooth S (subset_closure hk) nc'
 have formula:∀ᶠ y in 𝓝 z0,Wf D w y = D.T i (Wc D w i (qf D i y)):=by
  have h1:∀ᶠ y in 𝓝 z0,y ∈ D.A i '' thickening D.δ I01:=(AV_open D i).mem_nhds zAV
  have h2:∀ᶠ y in 𝓝 z0,(qf D i y).1 ∈ Ioo (0:ℝ) 1:=by
   have c:ContinuousAt (fun y => (qf D i y).1) z0:=
    continuous_fst.continuousAt.comp qC.continuousAt
   refine c.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
   rw [qz]; exact t01
  have h3:∀ᶠ y in 𝓝 z0,∀ k,k ≠ i -> y ∉ D.M k:=by
   refine eventually_all.2 fun k => ?_
   by_cases c:k = i
   · exact Eventually.of_forall fun _ h => absurd c h
   have:z0 ∉ D.M k:=fun h => z00 (M_meet D c h ⟨q0,hq0,rfl⟩)
   filter_upwards [(closedM k).isOpen_compl.mem_nhds this] with y hy _ using hy
  filter_upwards [h1,h2,h3] with y y1 y2 y3
  obtain ⟨yT,ye,yV⟩:=qf_T D i y1
  by_cases c:|(qf D i y).2| ≤ D.dT i (qf D i y).1
  · have m:qf D i y ∈ D.E i:=⟨Ioo_subset_Icc_self y2,c⟩
    have:=Wf_T D P m
    rwa [yT] at this
  · rw [Wc_out D P (D.dT_pos i y2) (not_le.1 c).le,yT]
    refine Wf_off D (fun k h => ?_)
    by_cases ck:k = i
    · rw [ck] at h
      obtain ⟨q',hq',e'⟩:=h
      have h':qf D i y = q':=by rw [<-e']; exact qf_of D i (EV D hq')
      exact c (h' ▸ hq'.2)
    · exact y3 k ck h
 have comp:ContDiffAt ℝ 2 (fun y => H (D.T i (Wc D w i (qf D i y)))) z0:=by
  have mem:(((Wc D w i (qf D i z0)).1:ℂ) + ((Wc D w i (qf D i z0)).2:ℂ) * I)
   ∈ thickening D.δ I01:=by
   rw [qz]; exact EV D (Wc_maps D P hq0)
  have val:D.T i (Wc D w i (qf D i z0)) = Wf D w z0:=by rw [qz,Wz]
  have c3:ContDiffAt ℝ 2 H (D.T i (Wc D w i (qf D i z0))):=by
   rw [val]; exact cH.contDiffAt (oU.mem_nhds zU)
  have c4:=comp_TW P D i (q:=qf D i z0) (by rw [qz]; exact t01) c3 mem
  exact ContDiffAt.comp (g:=fun q => H (D.T i (Wc D w i q))) (f:=qf D i) z0 c4 qC
 have key:(fun z => S.F0 (Wf D w z)) =ᶠ[𝓝 z0] fun y => H (D.T i (Wc D w i (qf D i y))):=by
  have cw:ContinuousAt (Wf D w) z0:=(Wf_cont D P).continuousAt
  have h1:∀ᶠ y in 𝓝 z0,Wf D w y ∈ U ∩ O.R k:=
   cw.preimage_mem_nhds ((oU.inter (O.isOpen_R k)).mem_nhds ⟨zU,hk⟩)
  filter_upwards [h1,formula] with y y1 y2
  rw [S.F0_eq (subset_closure y1.2),<-y2]
  exact eq ⟨y1.1,subset_closure y1.2⟩
 exact comp.congr_of_eventuallyEq key
include P in
lemma Z_on {i:Fin 6} {t0:ℝ} (t01:t0 ∈ Ioo (0:ℝ) 1) (hc:D.A i t0 ∉ Cor D) :
 ContDiffAt ℝ 2 (fun z => S.F0 (Wf D w z)) (D.A i t0):=by
 set z0:=D.A i t0 with z0arc
 have tI:t0 ∈ Icc (0:ℝ) 1:=Ioo_subset_Icc_self t01
 have cl1:z0 ∈ closure (O.R i):=O.arc_sub_clR i (D.mem_arc i tI)
 have cl2:z0 ∈ closure (O.R (i-1)):=by
  refine O.arc_sub_clR' (i-1) ?_
  rw [sub_add_cancel]; exact D.mem_arc i tI
 obtain ⟨U1,H1,o1,z1,c1,eq1⟩:=G_smooth S cl1 hc
 obtain ⟨U2,H2,o2,z2,c2,eq2⟩:=G_smooth S cl2 hc
 have mem0:((t0:ℂ) + ((0:ℝ):ℂ) * I) ∈ thickening D.δ I01:=by
  simpa using D.real_mem tI
 have Tz:D.T i (t0,0) = z0:=by rw [D.T_real]
 have zAV:z0 ∈ D.A i '' thickening D.δ I01:=⟨_,D.real_mem tI,rfl⟩
 have qz':qf D i z0 = (t0,0):=by rw [<-Tz]; exact qf_of D i (q:=(t0,0)) mem0
 have qC:ContDiffAt ℝ 2 (qf D i) z0:=qf_C2 D i zAV
 set f:ℝ × ℝ -> ℂ:=fun q => H1 (D.T i q) - H2 (D.T i q) with hf
 have ev1:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),q.1 ∈ Ioo (0:ℝ) 1 ∧ ((q.1:ℂ) + (q.2:ℂ) * I) ∈ thickening D.δ I01 ∧
  D.T i q ∈ U1 ∧ D.T i q ∈ U2:=by
  have a:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),q.1 ∈ Ioo (0:ℝ) 1:=
   continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds t01)
  have cs:Continuous fun q:ℝ × ℝ => (q.1:ℂ) + (q.2:ℂ) * I:=by fun_prop
  have b:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),((q.1:ℂ) + (q.2:ℂ) * I) ∈ thickening D.δ I01:=
   cs.continuousAt.preimage_mem_nhds (isOpen_thickening.mem_nhds mem0)
  have cT:ContinuousAt (D.T i) (t0,0):=(T_C2 D i (q:=(t0,0)) mem0).continuousAt
  have d:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),D.T i q ∈ U1:=
   cT.preimage_mem_nhds (o1.mem_nhds (Tz.symm ▸ z1))
  have e:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),D.T i q ∈ U2:=
   cT.preimage_mem_nhds (o2.mem_nhds (Tz.symm ▸ z2))
  filter_upwards [a,b,d,e] with q qa qb qd qe using ⟨qa,qb,qd,qe⟩
 obtain ⟨ε1,ε10,B1⟩:=Metric.eventually_nhds_iff_ball.1 ev1
 have fC:∀ q ∈ ball ((t0,0):ℝ × ℝ) ε1,ContDiffAt ℝ 2 f q:=by
  intro q hq
  obtain ⟨-,qv,q1,q2⟩:=B1 q hq
  exact (comp_T D i (c1.contDiffAt (o1.mem_nhds q1)) qv).sub
   (comp_T D i (c2.contDiffAt (o2.mem_nhds q2)) qv)
 have self:((t0,0):ℝ × ℝ) ∈ ball ((t0,0):ℝ × ℝ) ε1:=mem_ball_self ε10
 obtain ⟨K,t,tn,lip⟩:=((fC _ self).of_le (by norm_num:(1:WithTop ℕ∞) ≤ 2)
  ).exists_lipschitzOnWith
 obtain ⟨ε2,ε20,B2⟩:=Metric.mem_nhds_iff.1 (inter_mem tn (ball_mem_nhds _ ε10))
 have f0:∀ s:ℝ,((s,0):ℝ × ℝ) ∈ ball ((t0,0):ℝ × ℝ) ε1 -> f (s,0) = 0:=by
  intro s hs
  obtain ⟨s01,-,m1,m2⟩:=B1 _ hs
  have sI:s ∈ Icc (0:ℝ) 1:=Ioo_subset_Icc_self s01
  have a1:D.A i s ∈ closure (O.R i):=O.arc_sub_clR i (D.mem_arc i sI)
  have a2:D.A i s ∈ closure (O.R (i-1)):=by
   refine O.arc_sub_clR' (i-1) ?_
   rw [sub_add_cancel]; exact D.mem_arc i sI
  rw [D.T_real] at m1 m2
  show H1 (D.T i (s,0)) - H2 (D.T i (s,0)) = 0
  rw [D.T_real,<-eq1 ⟨m1,a1⟩,<-eq2 ⟨m2,a2⟩,sub_eq_zero]
  exact S.G_agree a1 a2
 have d0:0 < D.dT i t0:=D.dT_pos i t01
 have Wcz:Wc D w i (t0,0) = (t0,0):=Wc_zero D P i t0
 have ev2:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),q.1 ∈ Ioo (0:ℝ) 1 ∧ |q.2| < D.dT i q.1 ∧
  D.dT i t0 / 2 < D.dT i q.1 ∧ Wc D w i q ∈ ball ((t0,0):ℝ × ℝ) ε2 ∧
  ((q.1,0):ℝ × ℝ) ∈ ball ((t0,0):ℝ × ℝ) ε2:=by
  have a:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),q.1 ∈ Ioo (0:ℝ) 1:=
   continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds t01)
  have dc:ContinuousAt (fun q:ℝ × ℝ => D.dT i q.1) (t0,0):=
   (dT_C2 D i t01).continuousAt.comp_of_eq continuous_fst.continuousAt rfl
  have b:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),|q.2| < D.dT i q.1:=
   continuous_snd.abs.continuousAt.eventually_lt dc (by simpa using d0)
  have c:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),D.dT i t0 / 2 < D.dT i q.1:=
   continuousAt_const.eventually_lt dc (half_lt_self d0)
  have d:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),Wc D w i q ∈ ball ((t0,0):ℝ × ℝ) ε2:=by
   have:=(Wc_C2 P D i (q:=(t0,0)) t01).continuousAt
   refine this.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
   rw [Wcz]; exact mem_ball_self ε20
  have e:∀ᶠ q in 𝓝 ((t0,0):ℝ × ℝ),((q.1,0):ℝ × ℝ) ∈ ball ((t0,0):ℝ × ℝ) ε2:=by
   have:Continuous fun q:ℝ × ℝ => ((q.1,0):ℝ × ℝ):=by fun_prop
   exact this.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self ε20))
  filter_upwards [a,b,c,d,e] with q qa qb qc qd qe using ⟨qa,qb,qc,qd,qe⟩
 obtain ⟨ε,ε0,B⟩:=Metric.eventually_nhds_iff_ball.1 ev2
 set N:=ball ((t0,0):ℝ × ℝ) ε with hN
 have sub1:∀ q ∈ N,Wc D w i q ∈ ball ((t0,0):ℝ × ℝ) ε1:=fun q hq =>
  (B2 (B q hq).2.2.2.1).2
 set e:ℝ × ℝ -> ℂ:=fun q => f (Wc D w i q) with he
 have eC:ContDiffOn ℝ 2 e N:=fun q hq =>
  ((fC _ (sub1 q hq)).comp q (Wc_C2 P D i (B q hq).1)).contDiffWithinAt
 obtain ⟨L,hL⟩:=P.le
 have L0:0 ≤ L:=by
  have:=hL 1
  rw [abs_one,one_pow,mul_one] at this
  exact le_trans (abs_nonneg _) this
 have cube:∀ q ∈ N,‖e q‖ ≤ (K * (L / (D.dT i t0 / 2)^2)) * |q.2| ^ 3:=by
  intro q hq
  obtain ⟨q01,qd,qh,qW,qb⟩:=B q hq
  have dq:0 < D.dT i q.1:=D.dT_pos i q01
  have m1:=(B2 qW).1
  have m2:=(B2 qb).1
  have z:f (q.1,0) = 0:=f0 _ (B2 qb).2
  have h:=lip.dist_le_mul _ m1 _ m2
  rw [dist_eq_norm,z,sub_zero] at h
  have d:dist (Wc D w i q) (q.1,0) = |(Wc D w i q).2|:=by
   rw [Prod.dist_eq]
   have:(Wc D w i q).1 = q.1:=rfl
   rw [this,dist_self,Real.dist_eq,sub_zero]
   exact max_eq_right (abs_nonneg _)
  rw [d] at h
  refine le_trans h ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
  have v:|(Wc D w i q).2| = D.dT i q.1 * |w (q.2 / D.dT i q.1)|:=by
   unfold Wc
   simp only
   rw [abs_mul,abs_of_pos dq]
  rw [v]
  have:=mul_le_mul_of_nonneg_left (hL (q.2 / D.dT i q.1)) dq.le
  refine le_trans this ?_
  have e1:D.dT i q.1 * (L * |q.2 / D.dT i q.1| ^ 3) = L / (D.dT i q.1)^2 * |q.2|^3:=by
   rw [abs_div,abs_of_pos dq]
   field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg _) 3)
  exact div_le_div_of_nonneg_left L0 (pow_pos (half_pos d0) 2)
   (pow_le_pow_left₀ (half_pos d0).le qh.le 2)
 have gl:=glue isOpen_ball eC cube
 set Hq:ℝ × ℝ -> ℂ:=fun q => H2 (D.T i (Wc D w i q)) + upper e q with hHq
 have HC:ContDiffOn ℝ 2 Hq N:=by
  refine ContDiffOn.add (fun q hq => ?_) gl
  obtain ⟨-,qv,-,q2⟩:=B1 _ (sub1 q hq)
  exact (comp_TW P D i (B q hq).1 (c2.contDiffAt (o2.mem_nhds q2)) qv).contDiffWithinAt
 have val:∀ q ∈ N,S.F0 (Wf D w (D.T i q)) = Hq q:=by
  intro q hq
  obtain ⟨q01,qd,-,-,-⟩:=B q hq
  have qE:q ∈ D.E i:=⟨Ioo_subset_Icc_self q01,qd.le⟩
  obtain ⟨-,-,m1,m2⟩:=B1 _ (sub1 q hq)
  have le:=Wc_le D P (i:=i) qd.le
  have dq:0 < D.dT i q.1:=D.dT_pos i q01
  rw [Wf_T D P qE]
  rcases le_or_gt 0 q.2 with c | c
  · have mem:D.T i (Wc D w i q) ∈ closure (O.R i):=by
     rcases eq_or_lt_of_le c with c0 | c0
     · have e2:q = (q.1,0):=Prod.ext rfl c0.symm
       have:Wc D w i q = (q.1,0):=(congrArg (Wc D w i) e2).trans (Wc_zero D P i q.1)
       rw [this,D.T_real]
       exact O.arc_sub_clR i (D.mem_arc i (Ioo_subset_Icc_self q01))
     · have pos:0 < (Wc D w i q).2:=by
        refine mul_pos dq ?_
        rw [<-P.zero]; exact P.mono (div_pos c0 dq)
       exact subset_closure (O.U_sub_R i ⟨Wc D w i q,⟨q01,pos,(abs_le.1 le).2⟩,rfl⟩)
    have up:upper e q = e q:=if_pos c
    have E1:S.G i (D.T i (Wc D w i q)) = H1 (D.T i (Wc D w i q)):=eq1 ⟨m1,mem⟩
    rw [S.F0_eq mem,E1]
    show _ = H2 (D.T i (Wc D w i q)) + upper e q
    rw [up]
    show _ = H2 (D.T i (Wc D w i q)) +
     (H1 (D.T i (Wc D w i q)) - H2 (D.T i (Wc D w i q)))
    ring
  · have neg:(Wc D w i q).2 < 0:=by
     refine mul_neg_of_pos_of_neg dq ?_
     rw [<-P.zero]; exact P.mono (div_neg_of_neg_of_pos c dq)
    have mem:D.T i (Wc D w i q) ∈ closure (O.R (i-1)):=
     subset_closure (O.V_sub_R i ⟨Wc D w i q,⟨q01,(abs_le.1 le).1,neg⟩,rfl⟩)
    have up:upper e q = 0:=if_neg (not_le.2 c)
    have E2:S.G (i-1) (D.T i (Wc D w i q)) = H2 (D.T i (Wc D w i q)):=eq2 ⟨m2,mem⟩
    rw [S.F0_eq mem,E2]
    show _ = H2 (D.T i (Wc D w i q)) + upper e q
    rw [up,add_zero]
 have qN:qf D i z0 ∈ N:=by rw [qz']; exact mem_ball_self ε0
 have comp:ContDiffAt ℝ 2 (fun y => Hq (qf D i y)) z0:=
  ContDiffAt.comp (g:=Hq) (f:=qf D i) z0 (HC.contDiffAt (isOpen_ball.mem_nhds qN)) qC
 have key:(fun z => S.F0 (Wf D w z)) =ᶠ[𝓝 z0] fun y => Hq (qf D i y):=by
  have h1:∀ᶠ y in 𝓝 z0,y ∈ D.A i '' thickening D.δ I01:=(AV_open D i).mem_nhds zAV
  have h2:∀ᶠ y in 𝓝 z0,qf D i y ∈ N:=qC.continuousAt.preimage_mem_nhds
   (isOpen_ball.mem_nhds qN)
  filter_upwards [h1,h2] with y y1 y2
  have:=val _ y2
  rwa [(qf_T D i y1).1] at this
 exact comp.congr_of_eventuallyEq key
include P in
lemma Z_smooth {z0:ℂ} (hz:z0 ∈ closedBall (0:ℂ) 1) (hc:z0 ∉ Cor D) :
 ContDiffWithinAt ℝ 2 (fun z => S.F0 (Wf D w z)) (closedBall 0 1) z0:=by
 by_cases hM:∃ i,z0 ∈ D.M i
 swap
 · exact Z_off S P hz hc (not_exists.1 hM)
 obtain ⟨i,q0,hq0,e0⟩:=hM
 have z00:z0 ≠ 0:=fun c => hc (c ▸ mem_insert _ _)
 have t01:q0.1 ∈ Ioo (0:ℝ) 1:=by
  refine ⟨lt_of_le_of_ne hq0.1.1 (fun c => z00 ?_),lt_of_le_of_ne hq0.1.2 (fun c => hc ?_)⟩
  · have d0:D.dT i q0.1 = 0:=by rw [<-c,D.dT_zero]
    have q2:q0.2 = 0:=abs_nonpos_iff.1 (d0 ▸ hq0.2)
    have:q0 = (0,0):=Prod.ext c.symm q2
    rw [<-e0,this,D.T_real,ofReal_zero,D.zero]
  · have d0:D.dT i q0.1 = 0:=by rw [c,D.dT_one]
    have q2:q0.2 = 0:=abs_nonpos_iff.1 (d0 ▸ hq0.2)
    have:q0 = (1,0):=Prod.ext c q2
    rw [<-e0,this,D.T_real,ofReal_one]
    exact mem_insert_of_mem _ ⟨i,rfl⟩
 by_cases n0:q0.2 = 0
 · have e:z0 = D.A i q0.1:=by
    have:q0 = (q0.1,0):=Prod.ext rfl n0
    rw [<-e0]; conv_lhs => rw [this]
    exact D.T_real i q0.1
   rw [e] at hc ⊢
   exact (Z_on S P t01 hc).contDiffWithinAt
 · rw [<-e0]
   exact (Z_beside S P hq0 (e0 ▸ z00) t01 n0).contDiffWithinAt
end Zed
end PZ
namespace PZ
open Set Metric Filter Function Complex
open scoped Topology Real ComplexConjugate
open Origin
noncomputable def cay (d y:ℂ):ℂ:=(d - y) / (d + y)
noncomputable def icay (d u:ℂ):ℂ:=d * ((1 - u) / (1 + u))
section Cay
variable {d:ℂ} (hd:‖d‖ = 1)
include hd
lemma d_ne:d ≠ 0:=fun h => by rw [h,norm_zero] at hd; exact zero_ne_one hd
lemma cay_re {y:ℂ} (hy:‖y‖ ≤ 1):0 ≤ (cay d y).re:=by
 have nd:normSq d = 1:=by rw [normSq_eq_norm_sq,hd,one_pow]
 have ny:normSq y ≤ 1:=by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg y]
 unfold cay
 rw [div_re,<-add_div]
 refine div_nonneg ?_ (normSq_nonneg _)
 rw [normSq_apply] at nd ny
 simp only [sub_re,add_re,sub_im,add_im]
 nlinarith
lemma icay_cay {y:ℂ} (hy:y ≠ -d):icay d (cay d y) = y:=by
 have h:d + y ≠ 0:=fun c => hy (eq_neg_of_add_eq_zero_right c)
 have d0:=d_ne hd
 have a:1 - cay d y = 2 * y / (d + y):=by unfold cay; field_simp; ring
 have b:1 + cay d y = 2 * d / (d + y):=by unfold cay; field_simp; ring
 unfold icay
 rw [a,b,div_div_div_cancel_right₀ h,mul_div_mul_left _ _ two_ne_zero,mul_div_cancel₀ _ d0]
omit hd in
lemma one_add_ne {u:ℂ} (hu:0 ≤ u.re):1 + u ≠ 0:=by
 intro c
 have:=congrArg re c
 rw [add_re,one_re,zero_re] at this
 linarith
lemma cay_icay {u:ℂ} (hu:0 ≤ u.re):cay d (icay d u) = u:=by
 have h:=one_add_ne hu
 have d0:=d_ne hd
 have a:d - icay d u = d * (2 * u) / (1 + u):=by unfold icay; field_simp; ring
 have b:d + icay d u = d * 2 / (1 + u):=by unfold icay; field_simp; ring
 unfold cay
 rw [a,b,div_div_div_cancel_right₀ h,mul_div_mul_left _ _ d0,
  mul_div_cancel_left₀ _ two_ne_zero]
lemma icay_norm {u:ℂ} (hu:0 ≤ u.re):‖icay d u‖ ≤ 1 ∧ icay d u ≠ -d:=by
 have h:=one_add_ne hu
 have d0:=d_ne hd
 refine ⟨?_,fun c => ?_⟩
 · unfold icay
   rw [norm_mul,hd,one_mul,norm_div,div_le_one (norm_pos_iff.2 h)]
   rw [norm_def,norm_def]
   refine Real.sqrt_le_sqrt ?_
   simp only [normSq_apply,sub_re,one_re,sub_im,one_im,add_re,add_im]
   nlinarith
 · unfold icay at c
   have:d * ((1 - u) / (1 + u)) = d * (-1):=by rw [c,mul_neg_one]
   have:=mul_left_cancel₀ d0 this
   rw [div_eq_iff h] at this
   have e:(2:ℂ) = 0:=by linear_combination this
   exact two_ne_zero e
lemma cay_d:cay d d = 0:=by simp [cay]
lemma icay_zero:icay d 0 = d:=by simp [icay]
lemma cay_zero_iff {y:ℂ} (hy:y ≠ -d):cay d y = 0 ↔ y = d:=by
 have h:d + y ≠ 0:=fun c => hy (eq_neg_of_add_eq_zero_right c)
 unfold cay
 rw [div_eq_zero_iff,or_iff_left h,sub_eq_zero,eq_comm]
omit hd in
lemma cay_C2 {y:ℂ} (h:d + y ≠ 0):ContDiffAt ℝ 2 (cay d) y:=
 by
 have a:ContDiffAt ℝ 2 (fun y:ℂ => d - y) y:=contDiffAt_const.sub contDiffAt_id
 have b:ContDiffAt ℝ 2 (fun y:ℂ => (d + y)⁻¹) y:=
  ContDiffAt.comp (g:=Inv.inv) (f:=fun y:ℂ => d + y) y (contDiffAt_inv ℝ h)
   (contDiffAt_const.add contDiffAt_id)
 exact (a.mul b).congr_of_eventuallyEq (Eventually.of_forall fun z => div_eq_mul_inv _ _)
omit hd in
lemma icay_C2 {u:ℂ} (h:1 + u ≠ 0):ContDiffAt ℝ 2 (icay d) u:=
 by
 have a:ContDiffAt ℝ 2 (fun y:ℂ => 1 - y) u:=contDiffAt_const.sub contDiffAt_id
 have b:ContDiffAt ℝ 2 (fun y:ℂ => (1 + y)⁻¹) u:=
  ContDiffAt.comp (g:=Inv.inv) (f:=fun y:ℂ => 1 + y) u (contDiffAt_inv ℝ h)
   (contDiffAt_const.add contDiffAt_id)
 refine (contDiffAt_const (c:=d)).mul ((a.mul b).congr_of_eventuallyEq
  (Eventually.of_forall fun z => div_eq_mul_inv _ _))
end Cay
noncomputable def Hm (d:ℂ) (g:ℝ -> ℝ) (y:ℂ):ℂ:=icay d (rad g (cay d y))
def Bn (d:ℂ):Set ℂ:={y | ‖y‖ ≤ 1 ∧ ‖y - d‖ < 1/5}
section Hmap
variable {d:ℂ} (hd:‖d‖ = 1) {g g' g'':ℝ -> ℝ} (G:Cut g g' g'')
include G
lemma rad_re_nonneg {u:ℂ} (hu:0 ≤ u.re):0 ≤ (rad g u).re:=by
 rw [Cut.rad_re G]; exact mul_nonneg (G.nonneg _) hu
include hd
lemma ne_neg {y:ℂ} (h:‖y - d‖ < 1):y ≠ -d:=by
 intro c
 rw [c,<-neg_add',norm_neg,<-two_mul,norm_mul,hd,mul_one] at h
 norm_num at h
lemma Hm_id {y:ℂ} (hy:‖y‖ ≤ 1) (h:1/5 ≤ ‖y - d‖) (hn:y ≠ -d):Hm d g y = y:=by
 have n:d + y ≠ 0:=fun c => hn (eq_neg_of_add_eq_zero_right c)
 have far:1/100 ≤ normSq (cay d y):=by
  have par:normSq (d + y) + normSq (d - y) ≤ 4:=by
   have nd:normSq d = 1:=by rw [normSq_eq_norm_sq,hd,one_pow]
   have ny:normSq y ≤ 1:=by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg y]
   simp only [normSq_apply,add_re,add_im,sub_re,sub_im] at nd ny ⊢
   nlinarith
  have low:1/25 ≤ normSq (d - y):=by
   rw [normSq_eq_norm_sq,norm_sub_rev]; nlinarith [norm_nonneg (y - d)]
  unfold cay
  rw [map_div₀,le_div_iff₀ (normSq_pos.2 n)]
  nlinarith [normSq_nonneg (d + y)]
 unfold Hm
 rw [G.rad_id far,icay_cay hd hn]
lemma Hm_inj {x y:ℂ} (hx:‖x‖ ≤ 1) (hy:‖y‖ ≤ 1) (nx:x ≠ -d) (ny:y ≠ -d)
 (e:Hm d g x = Hm d g y):x = y:=by
 have a:=rad_re_nonneg G (cay_re hd hx)
 have b:=rad_re_nonneg G (cay_re hd hy)
 have:=congrArg (cay d) e
 unfold Hm at this
 rw [cay_icay hd a,cay_icay hd b] at this
 have:=G.rad_inj this
 have:=congrArg (icay d) this
 rwa [icay_cay hd nx,icay_cay hd ny] at this
lemma Hm_disc {y:ℂ} (hy:‖y‖ ≤ 1):‖Hm d g y‖ ≤ 1 ∧ Hm d g y ≠ -d:=
 icay_norm hd (rad_re_nonneg G (cay_re hd hy))
lemma Hm_bij:BijOn (Hm d g) (Bn d) (Bn d):=by
 have maps:MapsTo (Hm d g) (Bn d) (Bn d):=by
  intro y ⟨y1,y2⟩
  obtain ⟨h1,h2⟩:=Hm_disc hd G y1
  refine ⟨h1,not_le.1 fun c => ?_⟩
  have ny:=ne_neg hd G (lt_trans y2 (by norm_num))
  have e:=Hm_id hd G h1 c h2
  have:=Hm_inj hd G h1 y1 h2 ny e
  rw [this] at c; linarith
 refine ⟨maps,fun x hx y hy e => ?_,fun v hv => ?_⟩
 · exact Hm_inj hd G hx.1 hy.1 (ne_neg hd G (lt_trans hx.2 (by norm_num)))
    (ne_neg hd G (lt_trans hy.2 (by norm_num))) e
 obtain ⟨v1,v2⟩:=hv
 have nv:=ne_neg hd G (lt_trans v2 (by norm_num))
 obtain ⟨u,hu⟩:=G.rad_surj (cay d v)
 have ure:0 ≤ u.re:=by
  rcases eq_or_ne u 0 with h | h
  · rw [h,zero_re]
  have p:0 < g (normSq u):=G.pos _ (normSq_pos.2 h)
  have r:=cay_re hd v1
  rw [<-hu,Cut.rad_re G] at r
  exact nonneg_of_mul_nonneg_right r p
 obtain ⟨y1,y2⟩:=icay_norm hd ure
 have val:Hm d g (icay d u) = v:=by
  unfold Hm
  rw [cay_icay hd ure,hu,icay_cay hd nv]
 refine ⟨icay d u,⟨y1,not_le.1 fun c => ?_⟩,val⟩
 have e:=Hm_id hd G y1 c y2
 rw [val] at e
 rw [<-e] at c; linarith
lemma Hm_C2 {y:ℂ} (hy:‖y‖ ≤ 1) (hn:y ≠ -d):ContDiffAt ℝ 2 (Hm d g) y:=by
 have n:d + y ≠ 0:=fun c => hn (eq_neg_of_add_eq_zero_right c)
 have a:=rad_re_nonneg G (cay_re hd hy)
 have c1:ContDiffAt ℝ 2 (fun y => rad g (cay d y)) y:=
  ContDiffAt.comp (g:=rad g) (f:=cay d) y G.rad_C2.contDiffAt (cay_C2 n)
 exact ContDiffAt.comp (g:=icay d) (f:=fun y => rad g (cay d y)) y
  (icay_C2 (one_add_ne a)) c1
lemma Hm_d:Hm d g d = d:=by
 unfold Hm
 rw [cay_d hd,G.rad_zero,icay_zero hd]
lemma Hm_seg {s:ℝ} (hs:s ∈ Icc (0:ℝ) 1) :
 ∃ t ∈ Icc (0:ℝ) 1,Hm d g ((s:ℂ) * d) = (t:ℂ) * d:=by
 have d0:=d_ne hd
 set u:ℝ:=(1-s)/(1+s) with hu
 have u0:0 ≤ u:=div_nonneg (by linarith [hs.2]) (by linarith [hs.1])
 have e1:cay d ((s:ℂ) * d) = (u:ℂ):=by
  have s1:(1:ℂ) + s ≠ 0:=by
   have:(0:ℝ) < 1 + s:=by linarith [hs.1]
   exact_mod_cast this.ne'
  have e:d + (s:ℂ) * d = d * (1 + s):=by ring
  unfold cay
  rw [e,hu]
  push_cast
  field_simp
 set v:=g (normSq (u:ℂ)) * u with hv
 have v0:0 ≤ v:=mul_nonneg (G.nonneg _) u0
 have u1:u ≤ 1:=by rw [hu,div_le_one (by linarith [hs.1])]; linarith [hs.1]
 have v1:v ≤ 1:=le_trans (mul_le_of_le_one_left u0 (G.le _)) u1
 have e2:rad g (u:ℂ) = (v:ℂ):=by
  rw [rad,real_smul,hv,ofReal_mul]
 refine ⟨(1-v)/(1+v),⟨div_nonneg (by linarith) (by linarith),?_⟩,?_⟩
 · rw [div_le_one (by linarith)]; linarith
 · unfold Hm icay
   rw [e1,e2]
   push_cast; ring
end Hmap
lemma dir_far {j k:Fin 6} (h:j ≠ k):1 ≤ ‖dir j - dir k‖:=by
 have:=Arcs.norm_dir_comb h (a:=1) (b:=1) zero_le_one zero_le_one
 simpa using this
lemma dir_unique {y:ℂ} {j k:Fin 6} (hj:‖y - dir j‖ < 1/4) (hk:‖y - dir k‖ < 1/4) :
 j = k:=by
 by_contra h
 have:=dir_far h
 have t:=norm_sub_le_norm_sub_add_norm_sub (dir j) y (dir k)
 rw [norm_sub_rev (dir j) y] at t
 linarith
noncomputable def Fl (g0:ℝ -> ℝ) (g:Fin 6 -> ℝ -> ℝ) (y:ℂ):ℂ:=by
 classical
 exact if h:∃ j,‖y - dir j‖ < 1/4 then Hm (dir h.choose) (g h.choose) y else rad g0 y
lemma Fl_near {g0:ℝ -> ℝ} {g:Fin 6 -> ℝ -> ℝ} {y:ℂ} {j:Fin 6} (h:‖y - dir j‖ < 1/4) :
 Fl g0 g y = Hm (dir j) (g j) y:=by
 have e:∃ j,‖y - dir j‖ < 1/4:=⟨j,h⟩
 unfold Fl
 rw [dif_pos e,dir_unique e.choose_spec h]
section Flat7
variable {g0 g0' g0'':ℝ -> ℝ} (G0:Cut g0 g0' g0'') {g g' g'':Fin 6 -> ℝ -> ℝ}
 (G:∀ j,Cut (g j) (g' j) (g'' j))
include G0 G
lemma Fl_far {y:ℂ} (hy:‖y‖ ≤ 1) (h:∀ j,y ∉ Bn (dir j)):Fl g0 g y = rad g0 y:=by
 by_cases e:∃ j,‖y - dir j‖ < 1/4
 swap
 · unfold Fl; rw [dif_neg e]
 obtain ⟨j,hj⟩:=e
 have far:1/5 ≤ ‖y - dir j‖:=not_lt.1 fun c => h j ⟨hy,c⟩
 have n:=ne_neg (norm_dir j) (G j) (lt_trans hj (by norm_num))
 rw [Fl_near hj,Hm_id (norm_dir j) (G j) hy far n]
 have:1/100 ≤ normSq y:=by
  have t:=norm_sub_norm_le (dir j) y
  rw [norm_dir,norm_sub_rev] at t
  rw [normSq_eq_norm_sq]
  nlinarith
 rw [G0.rad_id this]
lemma far_maps {y:ℂ} (hy:‖y‖ ≤ 1) (h:∀ j,y ∉ Bn (dir j)) :
 ‖rad g0 y‖ ≤ 1 ∧ ∀ j,rad g0 y ∉ Bn (dir j):=by
 refine ⟨le_trans (G0.rad_le y) hy,fun j c => ?_⟩
 by_cases s:1/100 ≤ normSq y
 · rw [G0.rad_id s] at c; exact h j c
 have n:‖y‖ < 1/10:=by
  rw [not_le,normSq_eq_norm_sq] at s; nlinarith [norm_nonneg y]
 have a:=lt_of_le_of_lt (G0.rad_le y) n
 have t:=norm_sub_norm_le (dir j) (rad g0 y)
 rw [norm_dir,norm_sub_rev] at t
 linarith [c.2]
lemma Fl_cases {y:ℂ} (hy:‖y‖ ≤ 1) :
 (∃ j,y ∈ Bn (dir j) ∧ Fl g0 g y = Hm (dir j) (g j) y ∧ Fl g0 g y ∈ Bn (dir j)) ∨
 ((∀ j,y ∉ Bn (dir j)) ∧ Fl g0 g y = rad g0 y ∧ ‖Fl g0 g y‖ ≤ 1 ∧
  ∀ j,Fl g0 g y ∉ Bn (dir j)):=by
 by_cases h:∃ j,y ∈ Bn (dir j)
 · obtain ⟨j,hj⟩:=h
   have e:=Fl_near (g0:=g0) (g:=g) (lt_trans hj.2 (by norm_num:(1:ℝ)/5 < 1/4))
   exact Or.inl ⟨j,hj,e,e ▸ (Hm_bij (norm_dir j) (G j)).mapsTo hj⟩
 · have h':=not_exists.1 h
   have e:=Fl_far G0 G hy h'
   obtain ⟨a,b⟩:=far_maps G0 G hy h'
   exact Or.inr ⟨h',e,e ▸ a,e ▸ b⟩
omit G0 G in
lemma Bn_unique {y:ℂ} {j k:Fin 6} (hj:y ∈ Bn (dir j)) (hk:y ∈ Bn (dir k)):j = k:=
 dir_unique (lt_trans hj.2 (by norm_num)) (lt_trans hk.2 (by norm_num))
lemma Fl_bij:BijOn (Fl g0 g) (closedBall 0 1) (closedBall 0 1):=by
 refine ⟨fun y hy => ?_,fun x hx y hy e => ?_,fun v hv => ?_⟩
 · rw [mem_closedBall_zero_iff] at hy ⊢
   rcases Fl_cases G0 G hy with ⟨j,-,-,h⟩ | ⟨-,-,h,-⟩
   · exact h.1
   · exact h
 · rw [mem_closedBall_zero_iff] at hx hy
   rcases Fl_cases G0 G hx with ⟨j,xB,xv,xm⟩ | ⟨xB,xv,-,xm⟩ <;>
    rcases Fl_cases G0 G hy with ⟨k,yB,yv,ym⟩ | ⟨yB,yv,-,ym⟩
   · have jk:j = k:=Bn_unique xm (e ▸ ym)
     subst jk
     exact (Hm_bij (norm_dir j) (G j)).injOn xB yB (by rw [<-xv,<-yv,e])
   · exact absurd (e ▸ xm) (ym j)
   · exact absurd (e.symm ▸ ym) (xm k)
   · exact G0.rad_inj (by rw [<-xv,<-yv,e])
 · rw [mem_closedBall_zero_iff] at hv
   by_cases h:∃ j,v ∈ Bn (dir j)
   · obtain ⟨j,hj⟩:=h
     obtain ⟨y,hy,e⟩:=(Hm_bij (norm_dir j) (G j)).surjOn hj
     refine ⟨y,mem_closedBall_zero_iff.2 hy.1,?_⟩
     rw [Fl_near (lt_trans hy.2 (by norm_num:(1:ℝ)/5 < 1/4)),e]
   have h':=not_exists.1 h
   obtain ⟨y,e⟩:=G0.rad_surj v
   have yn:‖y‖ ≤ 1 ∧ ∀ j,y ∉ Bn (dir j):=by
    by_cases s:1/100 ≤ normSq y
    · rw [G0.rad_id s] at e; rw [e]; exact ⟨hv,h'⟩
    have n:‖y‖ < 1/10:=by
     rw [not_le,normSq_eq_norm_sq] at s; nlinarith [norm_nonneg y]
    refine ⟨by linarith,fun j c => ?_⟩
    have t:=norm_sub_norm_le (dir j) y
    rw [norm_dir,norm_sub_rev] at t
    linarith [c.2]
   exact ⟨y,mem_closedBall_zero_iff.2 yn.1,by rw [Fl_far G0 G yn.1 yn.2,e]⟩
lemma Fl_C2:ContDiffOn ℝ 2 (Fl g0 g) (closedBall 0 1):=by
 intro y hy
 rw [mem_closedBall_zero_iff] at hy
 by_cases h:∃ j,‖y - dir j‖ < 1/4
 · obtain ⟨j,hj⟩:=h
   have n:=ne_neg (norm_dir j) (G j) (lt_trans hj (by norm_num))
   refine ((Hm_C2 (norm_dir j) (G j) hy n).contDiffWithinAt).congr_of_eventuallyEq ?_ (Fl_near hj)
   have:∀ᶠ z in 𝓝 y,‖z - dir j‖ < 1/4:=
    (continuous_id.sub continuous_const).norm.continuousAt.eventually (eventually_lt_nhds hj)
   filter_upwards [nhdsWithin_le_nhds this] with z hz
   exact Fl_near hz
 have far:∀ z,‖z - y‖ < 1/20 -> ‖z‖ ≤ 1 -> ∀ j,z ∉ Bn (dir j):=by
  intro z hz _ j c
  have a:=not_lt.1 (not_exists.1 h j)
  have t:=norm_sub_le_norm_sub_add_norm_sub y z (dir j)
  rw [norm_sub_rev y z] at t
  linarith [c.2]
 have ey:Fl g0 g y = rad g0 y:=
  Fl_far G0 G hy (far y (by rw [sub_self,norm_zero]; norm_num) hy)
 refine (G0.rad_C2.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq ?_ ey
 filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds y (show (0:ℝ) < 1/20 by norm_num)),
  self_mem_nhdsWithin] with z hz zb
 rw [mem_closedBall_zero_iff] at zb
 exact Fl_far G0 G zb (far z (by rwa [mem_ball,dist_eq_norm] at hz) zb)
lemma Fl_zero:Fl g0 g 0 = 0:=by
 have h:∀ j:Fin 6,(0:ℂ) ∉ Bn (dir j):=fun j c => by
  have:=c.2
  rw [zero_sub,norm_neg,norm_dir] at this
  norm_num at this
 rw [Fl_far G0 G (by simp) h,G0.rad_zero]
lemma Fl_seg (i:Fin 6) {s:ℝ} (hs:s ∈ Icc (0:ℝ) 1) :
 ∃ t ∈ Icc (0:ℝ) 1,Fl g0 g ((s:ℂ) * dir i) = (t:ℂ) * dir i:=by
 have n:‖(s:ℂ) * dir i‖ ≤ 1:=by
  rw [norm_mul,norm_dir,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact hs.2
 by_cases h:∃ j,(s:ℂ) * dir i ∈ Bn (dir j)
 · obtain ⟨j,hj⟩:=h
   have ij:i = j:=by
    by_contra c
    have:=Arcs.norm_dir_comb c (a:=s) (b:=1) hs.1 zero_le_one
    rw [ofReal_one,one_mul] at this
    linarith [hj.2,hs.1]
   subst ij
   rw [Fl_near (lt_trans hj.2 (by norm_num:(1:ℝ)/5 < 1/4))]
   exact Hm_seg (norm_dir i) (G i) hs
 · rw [Fl_far G0 G n (not_exists.1 h)]
   refine ⟨g0 (normSq ((s:ℂ) * dir i)) * s,⟨mul_nonneg (G0.nonneg _) hs.1,
    le_trans (mul_le_of_le_one_left hs.1 (G0.le _)) hs.2⟩,?_⟩
   rw [rad,real_smul,ofReal_mul,mul_assoc]
lemma Fl_dir (i:Fin 6):Fl g0 g (dir i) = dir i:=by
 rw [Fl_near (by rw [sub_self,norm_zero]; norm_num),Hm_d (norm_dir i) (G i)]
end Flat7
theorem data_main (D:Data):∃ F:ℂ -> ℂ,ContDiffOn ℝ 2 F (closedBall 0 1) ∧
 BijOn F (closedBall 0 1) (closedBall 0 1) ∧ F 0 = 0 ∧
 ∀ i,F '' ((fun t:ℝ => D.A i t) '' Icc 0 1) = segment ℝ 0 (dir i):=by
 obtain ⟨O⟩:=origin_ex D
 have T:∀ j,O.Tip j:=fun j => Classical.choice (O.tip_ex j)
 obtain ⟨S⟩:=six_ex O T
 obtain ⟨w,a,P⟩:=prf_ex
 set Z:ℂ -> ℂ:=fun z => S.F0 (Wf D w z) with hZ
 set B:Set ℂ:=closedBall 0 1 with hB
 have Zbij:BijOn Z B B:=by
  have w1:BijOn (Wf D w) B B:=
   ⟨Wf_maps D P,(Wf_inj D P).injOn,Wf_surj D P⟩
  have f1:BijOn S.F0 B B:=⟨S.F0_maps,S.F0_inj,S.F0_surj⟩
  exact f1.comp w1
 have Zc:ContinuousOn Z B:=S.F0_cont.comp (Wf_cont D P).continuousOn (Wf_maps D P)
 have z0I:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have z1I:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 have Zarc:∀ i,∀ t ∈ Icc (0:ℝ) 1,Z (D.A i t) = dir i * (S.lam i t:ℂ):=by
  intro i t ht
  simp only [hZ,Wf_arc D P i ht]
  exact S.F0_arc i ht
 have Z0:Z 0 = 0:=by
  have:=Zarc 0 0 z0I
  rwa [ofReal_zero,D.zero,S.l0,ofReal_zero,mul_zero] at this
 set p:Fin 6 -> ℂ:=fun j => D.A j 1 with hp
 have pn:∀ j,‖p j‖ = 1:=D.one
 have pB:∀ j,p j ∈ B:=fun j => mem_closedBall_zero_iff.2 (pn j).le
 have Zp:∀ j,Z (p j) = dir j:=by
  intro j
  have:=Zarc j 1 z1I
  rwa [ofReal_one,S.l1,ofReal_one,mul_one] at this
 have pinj:Injective p:=by
  intro j k e
  by_contra c
  have e':D.A j ((1:ℝ):ℂ) = D.A k ((1:ℝ):ℂ):=by rwa [ofReal_one]
  exact one_ne_zero (D.ne_of c z1I z1I e').1
 have b0:(0:ℂ) ∈ B:=mem_closedBall_self zero_le_one
 have Zs:∀ z ∈ B,z ∉ Cor D -> ContDiffWithinAt ℝ 2 Z B z:=fun z hz hc =>
  Z_smooth S P hz hc
 have Cfin:(Cor D).Finite:=(finite_range _).insert 0
 have c0:∃ g g' g'':ℝ -> ℝ,Cut g g' g'' ∧
  ContDiffWithinAt ℝ 2 (rad g ∘ Z) (closedBall 0 (1/2)) 0:=by
  have sub:closedBall (0:ℂ) (1/2) ⊆ B:=closedBall_subset_closedBall (by norm_num)
  have mem0:(0:ℂ) ∈ closedBall (0:ℂ) (1/2):=mem_closedBall_self (by norm_num)
  refine corner_rad (convex_closedBall _ _) isClosed_closedBall
   (uniqueDiffOn_convex (convex_closedBall _ _) ?_) mem0 ?_ (Zc.mono
    (inter_subset_left.trans sub)) Z0 ?_
  · rw [interior_closedBall _ (by norm_num:(1:ℝ)/2 ≠ 0)]
    exact ⟨0,mem_ball_self (by norm_num)⟩
  · intro z ⟨hz,h0⟩
    have nc:z ∉ Cor D:=by
     rintro (h | ⟨j,h⟩)
     · exact h0 h
     rw [mem_closedBall_zero_iff] at hz
     have e:p j = z:=h
     rw [<-e,pn] at hz; norm_num at hz
    exact (Zs z (sub hz) nc).mono (sdiff_subset.trans sub)
  · intro z hz h c
    exact h (Zbij.injOn (sub hz) b0 (by rw [c,Z0]))
 obtain ⟨g0,g0',g0'',G0,H0⟩:=c0
 have cj:∀ j,∃ (r:ℝ) (g g' g'':ℝ -> ℝ),0 < r ∧ Cut g g' g'' ∧
  (∀ z ∈ B,‖z - p j‖ ≤ r -> ‖Z z - dir j‖ < 1/5) ∧
  ContDiffWithinAt ℝ 2 (rad g ∘ fun z => cay (dir j) (Z z)) (B ∩ closedBall (p j) r) (p j):=by
  intro j
  have ev1:∀ᶠ z in 𝓝[B] (p j),‖Z z - dir j‖ < 1/5:=by
   have c:=((Zc (p j) (pB j)).sub (continuousWithinAt_const (b:=dir j))).norm
   refine c.eventually (eventually_lt_nhds ?_)
   simp only [Pi.sub_apply,Zp]; rw [sub_self,norm_zero]; norm_num
  have ev2:∀ᶠ z in 𝓝 (p j),z ∉ Cor D \ {p j}:=by
   have:(Cor D \ {p j})ᶜ ∈ 𝓝 (p j):=
    ((Cfin.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
   exact this
  have ev:=ev1.and (nhdsWithin_le_nhds ev2)
  obtain ⟨ρ,ρ0,hρ⟩:=Metric.mem_nhdsWithin_iff.1 ev
  set r:=min (ρ/2) 1 with hr
  have r0:0 < r:=lt_min (half_pos ρ0) one_pos
  have r1:r ≤ 1:=min_le_right _ _
  have near:∀ z ∈ B,‖z - p j‖ ≤ r -> ‖Z z - dir j‖ < 1/5 ∧ z ∉ Cor D \ {p j}:=by
   intro z zB hz
   refine hρ ⟨?_,zB⟩
   rw [mem_ball,dist_eq_norm]
   exact lt_of_le_of_lt (le_trans hz (min_le_left _ _)) (half_lt_self ρ0)
  set Sj:=B ∩ closedBall (p j) r with hSj
  have pS:p j ∈ Sj:=⟨pB j,mem_closedBall_self r0.le⟩
  have inS:∀ z ∈ Sj,‖Z z - dir j‖ < 1/5 ∧ z ∉ Cor D \ {p j}:=fun z hz =>
   near z hz.1 (by have:=hz.2; rwa [mem_closedBall,dist_eq_norm] at this)
  have cv:Convex ℝ Sj:=(convex_closedBall _ _).inter (convex_closedBall _ _)
  have int:(interior Sj).Nonempty:=by
   refine ⟨((1 - r/2:ℝ):ℂ) * p j,?_⟩
   have a:0 < 1 - r/2:=by linarith
   have n:‖((1 - r/2:ℝ):ℂ) * p j‖ = 1 - r/2:=by
    rw [norm_mul,pn,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos a]
   have d:dist (((1 - r/2:ℝ):ℂ) * p j) (p j) = r/2:=by
    have e:((1 - r/2:ℝ):ℂ) * p j - p j = -(((r/2:ℝ):ℂ) * p j):=by
     push_cast; ring
    rw [dist_eq_norm,e,norm_neg,norm_mul,pn,mul_one,norm_real,Real.norm_eq_abs,
     abs_of_pos (half_pos r0)]
   rw [interior_inter,interior_closedBall _ one_ne_zero,interior_closedBall _ r0.ne']
   refine ⟨?_,?_⟩
   · rw [mem_ball_zero_iff,n]; linarith
   · rw [mem_ball,d]; exact half_lt_self r0
  have ne:∀ z ∈ Sj,dir j + Z z ≠ 0:=by
   intro z hz c
   have:=(inS z hz).1
   exact ne_neg (norm_dir j) G0 (lt_trans this (by norm_num))
    (eq_neg_of_add_eq_zero_right c)
  have Vc:ContinuousOn (fun z => cay (dir j) (Z z)) Sj:=by
   have zc:ContinuousOn Z Sj:=Zc.mono inter_subset_left
   exact (continuousOn_const.sub zc).div (continuousOn_const.add zc) ne
  have res:∃ g g' g'':ℝ -> ℝ,Cut g g' g'' ∧
   ContDiffWithinAt ℝ 2 (rad g ∘ fun z => cay (dir j) (Z z)) Sj (p j):=by
   refine corner_rad cv (isClosed_closedBall.inter isClosed_closedBall)
    (uniqueDiffOn_convex cv int) pS ?_ (Vc.mono inter_subset_left)
    (by simp only [Zp]; exact cay_d (norm_dir j)) ?_
   · intro z ⟨hz,hzp⟩
     have nc:z ∉ Cor D:=fun c => (inS z hz).2 ⟨c,hzp⟩
     have zs:ContDiffWithinAt ℝ 2 Z (Sj \ {p j}) z:=
      (Zs z hz.1 nc).mono (sdiff_subset.trans inter_subset_left)
     exact ContDiffAt.comp_contDiffWithinAt (g:=cay (dir j)) (f:=Z) z
      (cay_C2 (ne z hz)) zs
   · intro z hz h c
     have nn:Z z ≠ -dir j:=fun e => ne z hz (by rw [e,add_neg_cancel])
     have:=(cay_zero_iff (norm_dir j) nn).1 c
     exact h (Zbij.injOn hz.1 (pB j) (by rw [this,Zp]))
  obtain ⟨g,g',g'',G,H⟩:=res
  exact ⟨r,g,g',g'',r0,G,fun z zB hz => (near z zB hz).1,H⟩
 choose r g g' g'' r0 G near H using cj
 set F:ℂ -> ℂ:=Fl g0 g ∘ Z with hF
 have FC:ContDiffOn ℝ 2 F B:=by
  intro z hz
  by_cases hc:z ∈ Cor D
  swap
  · exact ContDiffWithinAt.comp (g:=Fl g0 g) (f:=Z) (t:=B) z
     (Fl_C2 G0 G (Z z) (Zbij.mapsTo hz)) (Zs z hz hc) Zbij.mapsTo
  rcases hc with h | ⟨j,h⟩
  ·
   rw [h]
   have nhds:closedBall (0:ℂ) (1/2) ∈ 𝓝[B] 0:=
    nhdsWithin_le_nhds (closedBall_mem_nhds _ (by norm_num))
   refine (H0.mono_of_mem_nhdsWithin nhds).congr_of_eventuallyEq ?_ ?_
   · have e:∀ᶠ y in 𝓝[B] 0,‖Z y‖ < 1/10:=by
      have c:=(Zc 0 b0).norm
      refine c.eventually (eventually_lt_nhds ?_)
      simp only [Z0]; rw [norm_zero]; norm_num
     filter_upwards [e,self_mem_nhdsWithin] with y hy yB
     have n1:‖Z y‖ ≤ 1:=le_of_lt (lt_trans hy (by norm_num))
     refine Fl_far G0 G n1 (fun k c => ?_)
     have t:=norm_sub_norm_le (dir k) (Z y)
     rw [norm_dir,norm_sub_rev] at t
     linarith [c.2]
   · show Fl g0 g (Z 0) = rad g0 (Z 0)
     rw [Z0,Fl_zero G0 G,G0.rad_zero]
  ·
   have h':p j = z:=h
   rw [<-h']
   have nhds:B ∩ closedBall (p j) (r j) ∈ 𝓝[B] (p j):=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds _ (r0 j)))
   have V0:cay (dir j) (Z (p j)) = 0:=by rw [Zp]; exact cay_d (norm_dir j)
   have c1:ContDiffWithinAt ℝ 2
    (icay (dir j) ∘ (rad (g j) ∘ fun z => cay (dir j) (Z z)))
    (B ∩ closedBall (p j) (r j)) (p j):=by
    refine ContDiffAt.comp_contDiffWithinAt (p j) (icay_C2 ?_) (H j)
    show (1:ℂ) + rad (g j) (cay (dir j) (Z (p j))) ≠ 0
    rw [V0,(G j).rad_zero,add_zero]; exact one_ne_zero
   refine (c1.mono_of_mem_nhdsWithin nhds).congr_of_eventuallyEq ?_ ?_
   · filter_upwards [nhds] with y hy
     have:=near j y hy.1 (by have:=hy.2; rwa [mem_closedBall,dist_eq_norm] at this)
     exact Fl_near (lt_trans this (by norm_num))
   · exact Fl_near (by rw [Zp,sub_self,norm_zero]; norm_num)
 have Fbij:BijOn F B B:=(Fl_bij G0 G).comp Zbij
 have F0:F 0 = 0:=by
  show Fl g0 g (Z 0) = 0
  rw [Z0,Fl_zero G0 G]
 refine ⟨F,FC,Fbij,F0,fun i => ?_⟩
 have seg:∀ y,y ∈ segment ℝ 0 (dir i) ↔ ∃ s ∈ Icc (0:ℝ) 1,y = (s:ℂ) * dir i:=by
  intro y
  rw [segment_eq_image]
  simp only [smul_zero,zero_add,mem_image,real_smul]
  exact exists_congr fun s => and_congr_right fun _ => eq_comm
 have val:∀ t ∈ Icc (0:ℝ) 1,∃ s ∈ Icc (0:ℝ) 1,F (D.A i t) = (s:ℂ) * dir i:=by
  intro t ht
  have lam:S.lam i t ∈ Icc (0:ℝ) 1:=by
   have a:=(S.lm i).monotoneOn z0I ht ht.1
   have b:=(S.lm i).monotoneOn ht z1I ht.2
   rw [S.l0] at a; rw [S.l1] at b; exact ⟨a,b⟩
  obtain ⟨s,hs,e⟩:=Fl_seg G0 G i lam
  refine ⟨s,hs,?_⟩
  show Fl g0 g (Z (D.A i t)) = _
  rw [Zarc i t ht,mul_comm,e]
 have F00:F (D.A i (0:ℝ)) = 0:=by rw [ofReal_zero,D.zero,F0]
 have F1:F (D.A i (1:ℝ)) = dir i:=by
  show Fl g0 g (Z (D.A i (1:ℝ))) = dir i
  rw [ofReal_one]
  rw [show Z (D.A i 1) = dir i from Zp i,Fl_dir G0 G]
 refine Subset.antisymm ?_ ?_
 · rintro y ⟨z,⟨t,ht,rfl⟩,rfl⟩
   exact (seg _).2 (val t ht)
 · intro y hy
   obtain ⟨s,hs,e⟩:=(seg y).1 hy
   have cont:ContinuousOn (fun t:ℝ => (F (D.A i t) * conj (dir i)).re) (Icc 0 1):=by
    have a:ContinuousOn (fun t:ℝ => F (D.A i t)) (Icc 0 1):=
     (FC.continuousOn).comp (D.contReal i) (fun t ht =>
      mem_closedBall_zero_iff.2 (D.le_one ht))
    exact continuous_re.comp_continuousOn (a.mul continuousOn_const)
   have dd:dir i * conj (dir i) = 1:=by
    rw [mul_conj,normSq_eq_norm_sq,norm_dir,one_pow,ofReal_one]
   have proj:∀ r:ℝ,((r:ℂ) * dir i * conj (dir i)).re = r:=by
    intro r; rw [mul_assoc,dd,mul_one,ofReal_re]
   have mem:s ∈ Icc ((fun t:ℝ => (F (D.A i t) * conj (dir i)).re) 0)
    ((fun t:ℝ => (F (D.A i t) * conj (dir i)).re) 1):=by
    simp only [F00,F1,zero_mul,zero_re,dd,one_re]
    exact hs
   obtain ⟨t,ht,et⟩:=intermediate_value_Icc zero_le_one cont mem
   refine ⟨D.A i t,⟨t,ht,rfl⟩,?_⟩
   obtain ⟨s',-,e'⟩:=val t ht
   have:s' = s:=by
    simp only [e',proj] at et; exact et
   rw [e',this,e]
end PZ
namespace PZ
open Set Metric Filter Function Complex OMA.S_mo_229849
open scoped Topology Real ComplexConjugate
theorem final :
 ∀ a:Fin 6 -> ℝ -> ℂ,Pizza a →
 ∃ (h:Disk ≃ₜ Disk) (F:ℂ -> ℂ),ContDiffOn ℝ 2 F Disk ∧
  (∀ x:Disk,F x = (h x:ℂ)) ∧ F 0 = 0 ∧
  ∀ i,(F ∘ a i) '' Set.Icc 0 1 = segment ℝ 0 (direction i):=by
 rintro a ⟨arcs,disj,u,hu,tan⟩
 have uc:conj u * u = 1:=by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; simp
 have cu:‖conj u‖ = 1:=by rw [RCLike.norm_conj,hu]
 have cu0:conj u ≠ 0:=fun h => by rw [h,norm_zero] at cu; exact zero_ne_one cu
 set b:Fin 6 -> ℝ -> ℂ:=fun i t => conj u * a i t with hb
 have ban:∀ i,AnalyticOnNhd ℝ (b i) (Icc 0 1):=fun i =>
  analyticOnNhd_const.mul (arcs i).1
 choose A V hV hI hA hreal using fun i => complexify (b i) (ban i)
 have z0:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 have z1:(1:ℝ) ∈ Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
 have val:∀ i,∀ t ∈ Icc (0:ℝ) 1,A i t = conj u * a i t:=fun i t ht =>
  (hreal i t ht).self_of_nhds
 have der:∀ i,∀ t ∈ Icc (0:ℝ) 1,deriv (A i) t = conj u * deriv (a i) t:=by
  intro i t ht
  have h1:HasDerivAt (fun s:ℝ => A i s) (deriv (A i) t) t:=
   ((hA i t (hI i (mem_I01 ht))).differentiableAt.hasDerivAt).comp_ofReal
  have h2:HasDerivAt (fun s:ℝ => A i s) (conj u * deriv (a i) t) t:=
   (((arcs i).1 t ht).differentiableAt.hasDerivAt.const_mul (conj u)).congr_of_eventuallyEq
    (hreal i t ht)
  exact h1.unique h2
 have inj:∀ i,InjOn (A i) I01:=by
  rintro i x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩ e
  rw [val i s hs,val i t ht] at e
  rw [(arcs i).2.1 hs ht (mul_left_cancel₀ cu0 e)]
 have dne:∀ i,∀ z ∈ I01,deriv (A i) z ≠ 0:=by
  rintro i z ⟨t,ht,rfl⟩
  rw [der i t ht]
  exact mul_ne_zero cu0 ((arcs i).2.2.1 t ht)
 choose δ δ0 thk tinj tder using fun i =>
  inj_near (A i) (V i) (hV i) (hI i) (hA i) (inj i) (dne i)
 set d:ℝ:=Finset.univ.inf' Finset.univ_nonempty δ with hd
 have d0:0 < d:=(Finset.lt_inf'_iff _).2 fun i _ => δ0 i
 have dle:∀ i,d ≤ δ i:=fun i => Finset.inf'_le _ (Finset.mem_univ i)
 let P:Arcs:=
  { A:=A
    δ:=d
    hδ:=d0
    an:=fun i => (hA i).mono ((thickening_mono (dle i) _).trans (thk i))
    inj:=fun i => (tinj i).mono (thickening_mono (dle i) _)
    der:=fun i z hz => tder i z (thickening_mono (dle i) _ hz)
    zero:=fun i => by
     have:=val i 0 z0
     rwa [ofReal_zero,(arcs i).2.2.2.1,mul_zero] at this
    one:=fun i => by
     have:=val i 1 z1
     rw [ofReal_one] at this
     rw [this,norm_mul,cu,one_mul,(arcs i).2.2.2.2.1]
    lt:=fun i t ht => by
     rw [val i t (Ioo_subset_Icc_self ht),norm_mul,cu,one_mul]
     exact (arcs i).2.2.2.2.2 t ht
    disj:=fun i j ij s hs t ht e => by
     rw [val i s (Ioc_subset_Icc_self hs),val j t (Ioc_subset_Icc_self ht)] at e
     have e':=mul_left_cancel₀ cu0 e
     exact Set.disjoint_left.1 (disj i j ij) ⟨s,hs,rfl⟩ ⟨t,ht,e'.symm⟩
    tan:=fun i => by
     obtain ⟨c,c0,e⟩:=tan i
     refine ⟨c,c0,?_⟩
     have:=der i 0 z0
     rw [ofReal_zero,e] at this
     rw [this]
     show conj u * ((c:ℂ) * u * direction i) = (c:ℂ) * direction i
     linear_combination (c:ℂ) * direction i * uc }
 obtain ⟨D,hD⟩:=P.data
 obtain ⟨G,GC,Gbij,G0,Gseg⟩:=data_main D
 have DA:D.A = A:=congrArg Arcs.A hD
 set F:ℂ -> ℂ:=fun z => G (conj u * z) with hF
 have rotm:MapsTo (fun z => conj u * z) (closedBall (0:ℂ) 1) (closedBall 0 1):=by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rwa [norm_mul,cu,one_mul]
 have rot:BijOn (fun z => conj u * z) (closedBall (0:ℂ) 1) (closedBall 0 1):=by
  refine ⟨rotm,(mul_right_injective₀ cu0).injOn,fun y hy => ⟨u * y,?_,?_⟩⟩
  · rw [mem_closedBall_zero_iff] at hy ⊢
    rwa [norm_mul,hu,one_mul]
  · show conj u * (u * y) = y
    rw [<-mul_assoc,uc,one_mul]
 have FC:ContDiffOn ℝ 2 F (closedBall 0 1):=
  GC.comp (contDiff_const.mul contDiff_id).contDiffOn rotm
 have Fbij:BijOn F (closedBall 0 1) (closedBall 0 1):=Gbij.comp rot
 let f:Disk -> Disk:=fun x => ⟨F x,Fbij.mapsTo x.2⟩
 have fc:Continuous f:=
  (continuousOn_iff_continuous_restrict.1 FC.continuousOn).subtype_mk _
 have fb:Bijective f:=by
  refine ⟨fun x y e => Subtype.ext (Fbij.injOn x.2 y.2 (congrArg Subtype.val e)),fun y => ?_⟩
  obtain ⟨x,hx,e⟩:=Fbij.surjOn y.2
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩
 have cs:CompactSpace Disk:=isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
 refine ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f fb) fc,F,FC,
  fun x => rfl,?_,fun i => ?_⟩
 · show G (conj u * 0) = 0
   rw [mul_zero,G0]
 · have:(F ∘ a i) '' Icc 0 1 = G '' ((fun t:ℝ => D.A i t) '' Icc 0 1):=by
    rw [image_image]
    refine image_congr fun t ht => ?_
    show G (conj u * a i t) = G (D.A i t)
    rw [DA,val i t ht]
   rw [this]
   exact Gseg i
end PZ
theorem OMA.solution:type_of% @OMA.S_mo_229849.main:=PZ.final
