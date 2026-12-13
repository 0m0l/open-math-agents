import OMAStatements.S_mo_244018

open scoped Manifold ContDiff Topology Bundle
open Manifold Filter Set Function Bundle

universe u v
section Lift

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- In submersion coordinates a base path can be lifted locally with any prescribed compatible
initial velocity by making its fiber coordinate affine in time. -/
private lemma nearby_lift {p : M → N} {x : M}
    (hp : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p x) {γ : ℝ → N}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) 1 γ) {t : ℝ} (hx : p x = γ t)
    (z : TangentSpace 𝓘(ℝ, E) x)
    (hz : HEq (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x z) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1)) :
    ∃ η : ℝ → M, η t = x ∧
      (∀ᶠ s in 𝓝 t, p (η s) = γ s ∧ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) 1 η s) ∧
      HEq (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1) z := by
  obtain ⟨K, _, _, hp⟩ := hp
  let φ := hp.domChart.extend 𝓘(ℝ, E)
  let ψ := hp.codChart.extend 𝓘(ℝ, F)
  let A := hp.equiv
  have hφx : x ∈ φ.source := by simpa [φ] using hp.mem_domChart_source
  have hψx : p x ∈ ψ.source := by simpa [ψ] using hp.mem_codChart_source
  have hφsmooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source :=
    by simpa [φ] using hp.domChart.contMDiffOn_extend hp.domChart_mem_maximalAtlas
  have hψsmooth : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ ψ ψ.source :=
    by simpa [ψ] using hp.codChart.contMDiffOn_extend hp.codChart_mem_maximalAtlas
  have hφinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := by
    simpa [φ, OpenPartialHomeomorph.extend_target] using
      contMDiffOn_extend_symm hp.domChart_mem_maximalAtlas
  have hφopen : IsOpen φ.source := by simpa [φ] using hp.domChart.open_source
  have hψopen : IsOpen ψ.source := by simpa [ψ] using hp.codChart.open_source
  have hφtopen : IsOpen φ.target := hp.domChart.isOpen_extend_target
  have hφat := (hφsmooth x hφx).contMDiffAt (hφopen.mem_nhds hφx)
  have hψat := (hψsmooth (p x) hψx).contMDiffAt (hψopen.mem_nhds hψx)
  have hφinvAt := (hφinv _ (φ.map_source hφx)).contMDiffAt
    (hφtopen.mem_nhds (φ.map_source hφx))
  let B : E →L[ℝ] F := (ContinuousLinearMap.fst ℝ F K).comp A.toContinuousLinearMap
  have hcoord {a : M} (ha : a ∈ φ.source) : ψ (p a) = B (φ a) := by
    have h := hp.writtenInCharts (φ.map_source ha)
    change ψ (p (φ.symm (φ a))) = B (φ a) at h
    rwa [φ.left_inv ha] at h
  have hcoordEv : (ψ ∘ p) =ᶠ[𝓝 x] (B ∘ φ) :=
    Filter.mem_of_superset (hφopen.mem_nhds hφx) fun _ ha ↦ hcoord ha
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ p) x z =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x z) := by
    rw [mfderiv_comp x (hψat.mdifferentiableAt (by simp)) (hp.contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (B ∘ φ) x z =
      B (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x z) := by
    rw [mfderiv_comp x B.differentiableAt.mdifferentiableAt (hφat.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, B.fderiv]
    rfl
  let b : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x z
  have hψγ : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ ψ (γ t) := hx ▸ hψat
  have hbase : mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (ψ ∘ γ) t 1 = B b := by
    rw [mfderiv_comp t (hψγ.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt one_ne_zero)]
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ (γ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1) = B b
    have transport (q q' : N) (hq : q = q') (v : TangentSpace 𝓘(ℝ, F) q)
        (v' : TangentSpace 𝓘(ℝ, F) q') (hv : HEq v v') :
        HEq (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ q v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ q' v') := by
      subst q'
      cases hv
      rfl
    have ht' : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x z) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1) :=
      eq_of_heq (transport _ _ hx _ _ hz)
    have hh : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ ∘ p) x =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (B ∘ φ) x :=
      hcoordEv.mfderiv_eq
    rw [hh] at h1
    exact ht'.symm.trans (h1.symm.trans h2)
  let coordinate (s : ℝ) : E :=
    A.symm (ψ (γ s), (A (φ x)).2 + (s - t) • (A b).2)
  let η : ℝ → M := φ.symm ∘ coordinate
  have hstart : coordinate t = φ x := by
    have hfirst : ψ (γ t) = (A (φ x)).1 := hx ▸ hcoord hφx
    simp [coordinate, hfirst]
  have hηstart : η t = x := by
    change φ.symm (coordinate t) = x
    rw [hstart, φ.left_inv hφx]
  have hbasesmooth : ∀ᶠ s in 𝓝 t, γ s ∈ ψ.source := by
    apply hγ.continuous.continuousAt.preimage_mem_nhds
    exact hψopen.mem_nhds (hx ▸ hψx)
  have hsmooth : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 coordinate s := by
    filter_upwards [hbasesmooth] with s hs
    have hψs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 1 ψ (γ s) :=
      ((hψsmooth _ hs).contMDiffAt (hψopen.mem_nhds hs)).of_le (by simp)
    have h : ContDiffAt ℝ 1 (ψ ∘ γ) s :=
      contMDiffAt_iff_contDiffAt.mp (hψs.comp s hγ.contMDiffAt)
    exact A.symm.contDiff.contDiffAt.comp s (h.prodMk (by fun_prop))
  have hin : ∀ᶠ s in 𝓝 t, coordinate s ∈ φ.target := by
    have hc := (hsmooth.self_of_nhds : ContDiffAt ℝ 1 coordinate t).continuousAt
    exact hc.preimage_mem_nhds (hφtopen.mem_nhds (hstart.symm ▸ φ.map_source hφx))
  refine ⟨η, hηstart, ?_, ?_⟩
  · filter_upwards [hsmooth, hin, hbasesmooth] with s hsm hi hcod
    refine ⟨?_, ?_⟩
    · have hpη : p (η s) ∈ ψ.source := by
        simpa [ψ] using hp.source_subset_preimage_source
          (show η s ∈ hp.domChart.source by simpa [η, φ] using φ.map_target hi)
      apply ψ.injOn hpη hcod
      have h := hp.writtenInCharts hi
      change ψ (p (η s)) = (A (coordinate s)).1 at h
      rw [h]
      simp [coordinate]
    · exact (((hφinv _ hi).contMDiffAt (hφtopen.mem_nhds hi)).of_le (by simp : 1 ≤ ∞)).comp
        s (contMDiffAt_iff_contDiffAt.mpr hsm)
  · have hφleft : (φ.symm ∘ φ) =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (hφopen.mem_nhds hφx) fun _ ha ↦ φ.left_inv ha
    have hleft : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) b = z := by
      have h := mfderiv_comp x (hφinvAt.mdifferentiableAt (by simp)) (hφat.mdifferentiableAt (by simp))
      rw [hφleft.mfderiv_eq, mfderiv_id] at h
      exact (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L z) h).symm
    have hγ' : HasDerivAt (ψ ∘ γ) (B b) t := by
      rw [mfderiv_eq_fderiv] at hbase
      change deriv (ψ ∘ γ) t = B b at hbase
      rw [← hbase]
      exact ((hψγ.mdifferentiableAt (by simp)).comp t (hγ.mdifferentiableAt one_ne_zero)).differentiableAt.hasDerivAt
    have hsecond : HasDerivAt (fun s : ℝ ↦ (A (φ x)).2 + (s - t) • (A b).2) (A b).2 t := by
      convert (((hasDerivAt_id t).sub_const t).smul_const (A b).2).const_add (A (φ x)).2 using 1 <;> simp
    have hpair : HasDerivAt (fun s : ℝ ↦ (ψ (γ s), (A (φ x)).2 + (s - t) • (A b).2)) (A b) t :=
      hγ'.prodMk hsecond
    have hcderiv : HasDerivAt coordinate b t := by
      have hc := A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpair
      change HasDerivAt coordinate (A.symm (A b)) t at hc
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc
    have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (coordinate t) b := by
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (φ.symm ∘ coordinate) t 1 = _
      rw [mfderiv_comp t (hstart.symm ▸ hφinvAt.mdifferentiableAt (by simp))
        hcderiv.differentiableAt.mdifferentiableAt, ContinuousLinearMap.comp_apply]
      have hc : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) coordinate t 1 = b := by
        rw [mfderiv_eq_fderiv]
        exact hcderiv.deriv
      exact congrArg (fun u : E ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (coordinate t) u) hc
    have transport (u u' : E) (hu : u = u') :
        HEq (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm u b)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm u' b) := by
      subst u'
      rfl
    exact (heq_of_eq hcomp).trans ((transport _ _ hstart).trans (heq_of_eq hleft))

end Lift

section Length

open MeasureTheory
open scoped NNReal ENNReal

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M] {N : Type*} [EMetricSpace N] [ChartedSpace F N]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) (M := M))]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, F) (M := N))]

private lemma norm_eq_of_tangent_heq {x y : M} (hxy : x = y)
    {v : TangentSpace 𝓘(ℝ, E) x} {w : TangentSpace 𝓘(ℝ, E) y} (hv : HEq v w) :
    ‖v‖ = ‖w‖ := by
  subst y
  cases hv
  rfl

variable
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  [IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) (M := M))]
  [IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) (M := N))]

private lemma continuousOn_speed {η : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hη : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η U) :
    ContinuousOn (fun t ↦ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1‖) U := by
  let lift (t : ℝ) : TangentBundle 𝓘(ℝ) ℝ := ⟨t, 1⟩
  have hlift : Continuous lift := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hvelocity : ContinuousOn (fun t ↦
      (⟨η t, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1⟩ : TangentBundle 𝓘(ℝ, E) M)) U := by
    have ht := hη.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn
    have hcomp := ht.comp hlift.continuousOn
      (show MapsTo lift U ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ) ℝ → ℝ) ⁻¹' U) from
        fun t ht ↦ ht)
    apply hcomp.congr
    intro t ht
    change (⟨η t, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨η t, mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) η U t 1⟩
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds ht)]
  simpa only [← norm_eq_sqrt_real_inner] using (hvelocity.inner_bundle hvelocity).sqrt

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- A lift whose initial velocity preserves speed controls the distance of sufficiently short
segments, with an error bounded by the tolerance times the duration of the segment. -/
private lemma local_length_bound {p : M → N} (hp : Function.Surjective p)
    (hsub : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (hlift : ∀ (x : M) (w : TangentSpace 𝓘(ℝ, F) (p x)),
      ∃ v : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v = w ∧ ‖v‖ = ‖w‖)
    {D : N → N → ℝ≥0∞} (hD : ∀ x y, D (p x) (p y) ≤ edist x y)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) 1 γ) (t : ℝ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U : Set ℝ, U ∈ 𝓝 t ∧ ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      D (γ a) (γ b) ≤
        pathELength 𝓘(ℝ, F) γ a b + (ε : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  obtain ⟨x, hx⟩ := hp (γ t)
  let w : TangentSpace 𝓘(ℝ, F) (p x) := hx.symm ▸ mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1
  have hw : HEq w (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1) := by
    unfold w
    exact eqRec_heq _ _
  obtain ⟨z, hz, hnorm⟩ := hlift x w
  obtain ⟨η, hηt, hη, hη'⟩ := nearby_lift (hsub.isSubmersionAt x) hγ hx z (hz ▸ hw)
  obtain ⟨U, hU, hUopen, htU⟩ := eventually_nhds_iff.mp hη
  have hηU : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η U :=
    fun t ht ↦ (hU t ht).2.contMDiffWithinAt
  have hγspeed : Continuous (fun t ↦ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1‖) :=
    continuousOn_univ.mp (continuousOn_speed isOpen_univ hγ.contMDiffOn)
  have hηspeed := (continuousOn_speed hUopen hηU t htU).continuousAt (hUopen.mem_nhds htU)
  have hnormt : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1‖ = ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1‖ :=
    (norm_eq_of_tangent_heq hηt hη').trans (hnorm.trans (norm_eq_of_tangent_heq hx hw))
  have hspeed : ∀ᶠ s in 𝓝 t,
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η s 1‖ <
        ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1‖ + (ε : ℝ) := by
    apply hηspeed.eventually_lt (hγspeed.continuousAt.add continuousAt_const)
    change ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η t 1‖ <
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ t 1‖ + (ε : ℝ)
    rw [hnormt]
    exact lt_add_of_pos_right _ (by exact_mod_cast hε)
  refine ⟨U ∩ {s | ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η s 1‖ <
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1‖ + (ε : ℝ)}, inter_mem (hUopen.mem_nhds htU) hspeed, ?_⟩
  intro a b hab habU
  have ha := hU a (habU (left_mem_Icc.mpr hab)).1
  have hb := hU b (habU (right_mem_Icc.mpr hab)).1
  rw [← ha.1, ← hb.1]
  apply (hD (η a) (η b)).trans
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  apply (riemannianEDist_le_pathELength (hηU.mono (habU.trans inter_subset_left)) rfl rfl hab).trans
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ ≤ ∫⁻ s in Icc a b, ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1‖ₑ + (ε : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
      let v := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η s 1
      let w := mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ s 1
      have hsv : ‖v‖ < ‖w‖ + (ε : ℝ) := (habU hs).2
      change ‖v‖ₑ ≤ ‖w‖ₑ + (ε : ℝ≥0∞)
      calc
        ‖v‖ₑ = ENNReal.ofReal ‖v‖ := (ofReal_norm v).symm
        _ ≤ ENNReal.ofReal (‖w‖ + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hsv.le
        _ = ‖w‖ₑ + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (norm_nonneg w) ε.coe_nonneg,
            ofReal_norm w, ENNReal.ofReal_coe_nnreal]
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc]

/-- A transitive comparison that holds on sufficiently small intervals holds on the whole interval. -/
private lemma interval_comparison {P : ℝ → ℝ → Prop}
    (hrefl : ∀ x, P x x) (htrans : ∀ x y z, x ≤ y → y ≤ z → P x y → P y z → P x z)
    (hnear : ∀ t : ℝ, ∃ U ∈ 𝓝 t, ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → P a b)
    {a b : ℝ} (hab : a ≤ b) : P a b := by
  let S := {t ∈ Icc a b | P a t}
  have ha : a ∈ S := ⟨left_mem_Icc.mpr hab, hrefl a⟩
  have hS : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let c := sSup S
  have hac : a ≤ c := le_csSup hS ha
  have hcb : c ≤ b := csSup_le ⟨a, ha⟩ (fun _ ht ↦ ht.1.2)
  obtain ⟨U, hU, hlocal⟩ := hnear c
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨x, hx, hlx⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ hl
  let y := min b ((c + r) / 2)
  have hxc : x ≤ c := le_csSup hS hx
  have hcy : c ≤ y := le_min hcb (by linarith)
  have hyr : y < r := (min_le_right _ _).trans_lt (by linarith)
  have hxy : x ≤ y := hxc.trans hcy
  have hyP : P a y :=
    htrans a x y hx.1.1 hxy hx.2
      (hlocal x y hxy (fun t ht ↦ hsub ⟨hlx.trans_le ht.1, ht.2.trans_lt hyr⟩))
  have hy : y ∈ S := ⟨⟨hac.trans hcy, min_le_left _ _⟩, hyP⟩
  have hyc : y ≤ c := le_csSup hS hy
  have hc : c = b := by
    by_contra hne
    exact (not_lt_of_ge hyc) (lt_min (lt_of_le_of_ne hcb hne) (by linarith))
  have hyb : y = b := min_eq_left (by linarith)
  simpa only [hyb] using hyP

private lemma distance_le_path_length {p : M → N} (hp : Function.Surjective p)
    (hsub : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (hlift : ∀ (x : M) (w : TangentSpace 𝓘(ℝ, F) (p x)),
      ∃ v : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p x v = w ∧ ‖v‖ = ‖w‖)
    {D : N → N → ℝ≥0∞} (hD : ∀ x y, D (p x) (p y) ≤ edist x y)
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) 1 γ) :
    D (γ 0) (γ 1) ≤ pathELength 𝓘(ℝ, F) γ 0 1 := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let P (a b : ℝ) : Prop := D (γ a) (γ b) ≤
    pathELength 𝓘(ℝ, F) γ a b + (ε : ℝ≥0∞) * ENNReal.ofReal (b - a)
  have hrefl (t : ℝ) : P t t := by
    obtain ⟨x, hx⟩ := hp (γ t)
    simpa only [P, ← hx, pathELength_self, sub_self, ENNReal.ofReal_zero, mul_zero, add_zero,
      edist_self] using hD x x
  have htrans (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (h₁ : P a b) (h₂ : P b c) : P a c := by
    apply (htri _ (γ b) _).trans ((add_le_add h₁ h₂).trans_eq _)
    rw [add_add_add_comm, pathELength_add hab hbc, ← mul_add,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)]
    congr 3
    ring
  have hP : P 0 1 := interval_comparison hrefl htrans
    (fun t ↦ local_length_bound hp hsub hlift hD hγ t hε) zero_le_one
  simpa [P] using hP

end Length

namespace OMA.S_mo_244018

open MeasureTheory
open scoped ENNReal

section Orbit

variable {G M Q : Type*} [EMetricSpace M] [Group G] [MulAction G M] [IsIsometricSMul G M]
  {p : M → Q}

private lemma orbitDistance_le (x y : M) : orbitDistance p (p x) (p y) ≤ edist x y := by
  unfold orbitDistance
  refine iInf_le_of_le (⟨x, rfl⟩ : {x' // p x' = p x}) ?_
  exact iInf_le (fun y' : {y' // p y' = p y} ↦ edist x y'.val) ⟨y, rfl⟩

/-- An isometric action allows the first representative to be fixed in the two-fiber infimum. -/
private lemma orbitDistance_eq_iInf_smul (h : ∀ x y, p x = p y ↔ ∃ g : G, g • x = y)
    (x y : M) : orbitDistance p (p x) (p y) = ⨅ g : G, edist x (g • y) := by
  apply le_antisymm
  · apply le_iInf
    intro g
    have heq : p (g • y) = p y := ((h y (g • y)).2 ⟨g, rfl⟩).symm
    simpa only [heq] using (orbitDistance_le (p := p) x (g • y))
  · unfold orbitDistance
    refine le_iInf fun a ↦ le_iInf fun b ↦ ?_
    obtain ⟨g, hg⟩ := (h x a.val).mp a.property.symm
    obtain ⟨k, hk⟩ := (h y b.val).mp b.property.symm
    have hdist : edist a.val b.val = edist x ((g⁻¹ * k) • y) := by
      rw [← hg, ← hk, mul_smul, ← edist_smul_left g x (g⁻¹ • k • y),
        smul_inv_smul]
    rw [hdist]
    exact iInf_le _ (g⁻¹ * k)

private lemma orbitDistance_triangle (hp : Function.Surjective p)
    (h : ∀ x y, p x = p y ↔ ∃ g : G, g • x = y) (a b c : Q) :
    orbitDistance p a c ≤ orbitDistance p a b + orbitDistance p b c := by
  obtain ⟨x, rfl⟩ := hp a
  obtain ⟨y, rfl⟩ := hp b
  obtain ⟨z, rfl⟩ := hp c
  simp_rw [orbitDistance_eq_iInf_smul h]
  apply ENNReal.le_iInf_add_iInf
  intro g k
  calc
    _ ≤ edist x ((g * k) • z) := iInf_le _ (g * k)
    _ ≤ edist x (g • y) + edist (g • y) ((g * k) • z) := edist_triangle _ _ _
    _ = _ := by rw [mul_smul, edist_smul_left]

end Orbit

section Metric

variable {E F M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [EMetricSpace M] [EMetricSpace Q] [ChartedSpace E M] [ChartedSpace F Q]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) (M := M))]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, F) (M := Q))]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [IsRiemannianManifold 𝓘(ℝ, F) Q]

private lemma project_distance_le {p : M → Q} (hp : IsRiemannianSubmersion (E := E) (F := F) p)
    (x y : M) : edist (p x) (p y) ≤ edist x y := by
  by_contra! h
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))] at h
  obtain ⟨γ, hx, hy, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
  have hproj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 p := hp.1.contMDiff.of_le (by simp)
  have hl₁ : edist (p x) (p y) ≤ pathELength 𝓘(ℝ, F) (p ∘ γ) 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, F))]
    exact riemannianEDist_le_pathELength (hproj.comp hγ).contMDiffOn
      (congrArg p hx) (congrArg p hy) zero_le_one
  have hl₂ : pathELength 𝓘(ℝ, F) (p ∘ γ) 0 1 ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_mono
    intro t
    change ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (p ∘ γ) t 1‖ₑ ≤ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1‖ₑ
    rw [mfderiv_comp t (hproj.mdifferentiableAt one_ne_zero) (hγ.mdifferentiableAt one_ne_zero)]
    rw [ContinuousLinearMap.comp_apply]
    let v := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1
    let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p (γ t) v
    calc
      ‖w‖ₑ = ENNReal.ofReal ‖w‖ := (ofReal_norm w).symm
      _ ≤ ENNReal.ofReal ‖v‖ := ENNReal.ofReal_le_ofReal (hp.2.1 (γ t) v)
      _ = ‖v‖ₑ := ofReal_norm v
  exact (not_lt_of_ge (hl₁.trans hl₂)) hlen

private lemma continuous_of_smooth_metric {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, V) (M := X))]
    [h : IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (TangentSpace 𝓘(ℝ, V) (M := X))] :
    IsContinuousRiemannianBundle V (TangentSpace 𝓘(ℝ, V) (M := X)) := by
  obtain ⟨g, hg, heq⟩ := h.exists_contMDiff
  exact ⟨g, hg.continuous, heq⟩

end Metric

end OMA.S_mo_244018

open OMA.S_mo_244018 in
theorem OMA.solution : type_of% @OMA.S_mo_244018.main := by
  intro E F K _ _ _ _ _ _ _ _ _ M Q G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp hor hsub a b
  let _ := continuous_of_smooth_metric (V := E) (X := M)
  let _ := continuous_of_smooth_metric (V := F) (X := Q)
  apply le_antisymm
  · unfold orbitDistance
    refine le_iInf fun x ↦ le_iInf fun y ↦ ?_
    simpa only [x.property, y.property] using project_distance_le hsub x.val y.val
  · by_contra! h
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, F))] at h
    obtain ⟨γ, ha, hb, hγ, hlen, _, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
    have hpath := distance_le_path_length hp.surjective hsub.1 hsub.2.2
      (orbitDistance_le (p := p)) (orbitDistance_triangle hp.surjective hor) hγ
    rw [ha, hb] at hpath
    exact (not_lt_of_ge hpath) hlen
