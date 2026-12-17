import OMAStatements.S_mo_234389

/- Crux. For all real normed vector spaces F and G, all A : F → G,
   K : F → F →L[ℝ] F, K' : G → G →L[ℝ] G, f s : ℂ → F, and z w : ℂ,
   suppose A and K are smooth at f z, K' is smooth at A (f z), and f and s
   are smooth at z. Suppose for every y near f z and every q : F,
   K' (A y) (fderiv ℝ A y q) = fderiv ℝ A y (K y q), and suppose
   fderiv ℝ f z w + K (f z) (fderiv ℝ f z (Complex.I * w)) = 0.
   Then the linearized Cauchy–Riemann expression for A ∘ f with variation
   t ↦ fderiv ℝ A (f t) (s t), at z on w, is fderiv ℝ A (f z) applied
   to the expression for f with variation s, at z on w. The expression is
   ds(w) + K(f(z)) ds(iw) + dK(s(z)) df(iw), before division by two. -/

open scoped ContDiff Manifold Topology
open Filter OMA.S_mo_234389

noncomputable section

namespace OMA.Mo234389

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem smooth_diff {f : F → G} {z : F} (h : ContDiffAt ℝ ∞ f z) :
    DifferentiableAt ℝ f z :=
  h.differentiableAt (by simp)

private theorem smooth_fderiv {f : F → G} {z : F} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
  h.fderiv_right (by simp)

private def linearCR (K : F → F →L[ℝ] F) (f s : ℂ → F) (z w : ℂ) : F :=
  fderiv ℝ s z w + K (f z) (fderiv ℝ s z (Complex.I * w)) +
    fderiv ℝ K (f z) (s z) (fderiv ℝ f z (Complex.I * w))

private theorem target_covariance (A : F → G) (K : F → F →L[ℝ] F)
    (K' : G → G →L[ℝ] G) (f s : ℂ → F) (z w : ℂ)
    (hA : ContDiffAt ℝ ∞ A (f z)) (hK : ContDiffAt ℝ ∞ K (f z))
    (hK' : ContDiffAt ℝ ∞ K' (A (f z)))
    (hf : ContDiffAt ℝ ∞ f z) (hs : ContDiffAt ℝ ∞ s z)
    (hcompat : ∀ᶠ y in 𝓝 (f z), ∀ q, K' (A y) (fderiv ℝ A y q) =
      fderiv ℝ A y (K y q))
    (hCR : fderiv ℝ f z w + K (f z) (fderiv ℝ f z (Complex.I * w)) = 0) :
    linearCR K' (A ∘ f) (fun t => fderiv ℝ A (f t) (s t)) z w =
      fderiv ℝ A (f z) (linearCR K f s z w) := by
  let y := f z
  let B := fderiv ℝ A
  let H := fderiv ℝ B y
  let q := fderiv ℝ f z (Complex.I * w)
  have hB := (smooth_diff (smooth_fderiv hA)).hasFDerivAt
  have hA' := (smooth_diff hA).hasFDerivAt
  have hK₁ := (smooth_diff hK).hasFDerivAt
  have hK₂ := (smooth_diff hK').hasFDerivAt
  have hf' := (smooth_diff hf).hasFDerivAt
  have hs' := (smooth_diff hs).hasFDerivAt
  have hleft := (hK₂.comp y hA').clm_apply
    (hB.clm_apply (hasFDerivAt_const q y))
  have hright := hB.clm_apply (hK₁.clm_apply (hasFDerivAt_const q y))
  have heq : (fun t => B t (K t q)) =ᶠ[𝓝 y] (fun t => K' (A t) (B t q)) :=
    hcompat.mono fun t ht => (ht q).symm
  have hcompat' := congrArg (fun T : F →L[ℝ] G => T (s z))
    ((hleft.congr_of_eventuallyEq heq).unique hright)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply,
    map_zero, zero_add, add_zero] at hcompat'
  have hsnew := ((hB.comp z hf').clm_apply hs').fderiv
  have hsymm := hA.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; decide)
  have hsnew' (t : ℂ) :
      fderiv ℝ (fun t => B (f t) (s t)) z t =
        H (s z) (fderiv ℝ f z t) + B y (fderiv ℝ s z t) := by
    have hh : fderiv ℝ (fun t => B (f t) (s t)) z = _ := hsnew
    rw [hh]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [hsymm.eq (fderiv ℝ f z t) (s z)]
    exact add_comm _ _
  have hcomm := hcompat.self_of_nhds (fderiv ℝ s z (Complex.I * w))
  have hz : fderiv ℝ f z w = -K y q := eq_neg_iff_add_eq_zero.mpr hCR
  change K' (A y) (H (s z) q) + fderiv ℝ K' (A y) (B y (s z)) (B y q) =
      B y (fderiv ℝ K y (s z) q) + H (s z) (K y q) at hcompat'
  unfold linearCR
  rw [hsnew' w, hsnew' (Complex.I * w), (hA'.comp z hf').fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_add]
  change H (s z) (fderiv ℝ f z w) + B y (fderiv ℝ s z w) +
      (K' (A y) (H (s z) q) + K' (A y) (B y (fderiv ℝ s z (Complex.I * w)))) +
      fderiv ℝ K' (A y) (B y (s z)) (B y q) =
    B y (fderiv ℝ s z w) + B y (K y (fderiv ℝ s z (Complex.I * w))) +
      B y (fderiv ℝ K y (s z) q)
  rw [hz, map_neg, hcomm]
  calc
    _ = B y (fderiv ℝ s z w) + B y (K y (fderiv ℝ s z (Complex.I * w))) +
        (K' (A y) (H (s z) q) +
          fderiv ℝ K' (A y) (B y (s z)) (B y q) - H (s z) (K y q)) := by abel
    _ = _ := by rw [hcompat']; abel

private theorem source_covariance (K : F → F →L[ℝ] F) (f s : ℂ → F) (g : ℂ → ℂ)
    (z w : ℂ) (hf : DifferentiableAt ℝ f (g z)) (hs : DifferentiableAt ℝ s (g z))
    (hg : DifferentiableAt ℝ g z)
    (hi : fderiv ℝ g z (Complex.I * w) = Complex.I * fderiv ℝ g z w) :
    linearCR K (f ∘ g) (s ∘ g) z w = linearCR K f s (g z) (fderiv ℝ g z w) := by
  unfold linearCR
  rw [(hf.hasFDerivAt.comp z hg.hasFDerivAt).fderiv,
    (hs.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hi]

private theorem timesI_eval (w : ℂ) : timesI w = Complex.I * w := by
  apply Complex.ext <;> simp [timesI, Complex.mul_re, Complex.mul_im]

private theorem complex_decompose (w : ℂ) : w.re • (1 : ℂ) + w.im • Complex.I = w := by
  apply Complex.ext <;> simp

private def antiCoeff (K : F →L[ℝ] F) (w : ℂ) (v : F) : F :=
  w.re • v - w.im • K v

private theorem antiCoeff_eval (T : ℂ →L[ℝ] F) (K : F →L[ℝ] F)
    (h : T Complex.I = -K (T 1)) (w : ℂ) :
    T w = antiCoeff K w (T 1) := by
  calc
    T w = T (w.re • 1 + w.im • Complex.I) := congrArg T (complex_decompose w).symm
    _ = _ := by rw [map_add, map_smul, map_smul, h, smul_neg, antiCoeff, sub_eq_add_neg]

private theorem dJ_anticommutes (K : F → F →L[ℝ] F) (y s q : F)
    (hK : DifferentiableAt ℝ K y)
    (hK2 : ∀ᶠ t in 𝓝 y, ∀ v, K t (K t v) = -v) :
    fderiv ℝ K y s (K y q) + K y (fderiv ℝ K y s q) = 0 := by
  have h := hK.hasFDerivAt.clm_apply
    (hK.hasFDerivAt.clm_apply (hasFDerivAt_const q y))
  have he : (fun _ : F => -q) =ᶠ[𝓝 y] (fun t => K t (K t q)) :=
    hK2.mono fun t ht => (ht q).symm
  have hh := congrArg (fun L : F →L[ℝ] F => L s)
    ((h.congr_of_eventuallyEq he).unique (hasFDerivAt_const (-q) y))
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    zero_add, add_comm] using hh

private theorem linearCR_anti (K : F → F →L[ℝ] F) (f s : ℂ → F) (z w : ℂ)
    (hK : DifferentiableAt ℝ K (f z))
    (hK2 : ∀ᶠ t in 𝓝 (f z), ∀ v, K t (K t v) = -v)
    (hCR : fderiv ℝ f z 1 + K (f z) (fderiv ℝ f z Complex.I) = 0) :
    linearCR K f s z w = antiCoeff (K (f z)) w (linearCR K f s z 1) := by
  let ds := fderiv ℝ s z
  let df := fderiv ℝ f z
  let J := K (f z)
  let Q := fderiv ℝ K (f z) (s z)
  let T := ds + J.comp (ds.comp timesI) + Q.comp (df.comp timesI)
  have hT (v : ℂ) : T v = linearCR K f s z v := by
    simp [T, ds, df, J, Q, timesI_eval, linearCR]
  rw [← hT, ← hT]
  apply antiCoeff_eval
  rw [hT, hT]
  unfold linearCR
  have hi : Complex.I * Complex.I = -(1 : ℂ) := Complex.I_mul_I
  have hr : df 1 = -J (df Complex.I) := eq_neg_iff_add_eq_zero.mpr hCR
  simp only [mul_one, hi]
  change ds Complex.I + J (ds (-1)) + Q (df (-1)) =
    -J (ds 1 + J (ds Complex.I) + Q (df Complex.I))
  rw [map_neg ds, map_neg df, hr, neg_neg, map_add, map_add]
  have hsq : J (J (ds Complex.I)) = -ds Complex.I := hK2.self_of_nhds (ds Complex.I)
  rw [hsq]
  have hh := dJ_anticommutes K (f z) (s z) (df Complex.I) hK hK2
  have hh' : Q (J (df Complex.I)) = -J (Q (df Complex.I)) :=
    eq_neg_iff_add_eq_zero.mpr hh
  rw [hh']
  simp only [map_neg]
  abel

private theorem linearCR_chain (K : F → F →L[ℝ] F) (f : ℂ → F) (v : ℂ → ℂ)
    (z : ℂ) (hK : ContDiffAt ℝ ∞ K (f z)) (hf : ContDiffAt ℝ ∞ f z)
    (hv : ContDiffAt ℝ ∞ v z)
    (hhol : ∀ᶠ t in 𝓝 z, ∀ w, fderiv ℝ f t (Complex.I * w) =
      K (f t) (fderiv ℝ f t w)) :
    linearCR K f (fun t => fderiv ℝ f t (v t)) z 1 =
      fderiv ℝ f z (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I) := by
  let L := fderiv ℝ f
  let H := fderiv ℝ L z
  let J := K (f z)
  let Q := fderiv ℝ K (f z)
  have hL := (smooth_diff (smooth_fderiv hf)).hasFDerivAt
  have hK' := (smooth_diff hK).hasFDerivAt
  have hf' := (smooth_diff hf).hasFDerivAt
  have hh := (hL.clm_apply (hasFDerivAt_const 1 z)).add
    ((hK'.comp z hf').clm_apply (hL.clm_apply (hasFDerivAt_const Complex.I z)))
  have he : (fun _ : ℂ => (0 : F)) =ᶠ[𝓝 z]
      (fun t => L t 1 + K (f t) (L t Complex.I)) := by
    filter_upwards [hhol] with t ht
    rw [← ht Complex.I, Complex.I_mul_I, map_neg, add_neg_cancel]
  have hzero := congrArg (fun T : ℂ →L[ℝ] F => T (v z))
    ((hh.congr_of_eventuallyEq he).unique (hasFDerivAt_const 0 z))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    zero_add] at hzero
  have hs := (hL.clm_apply (smooth_diff hv).hasFDerivAt).fderiv
  have hsym := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; decide)
  unfold linearCR
  simp only [mul_one]
  rw [hs]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add]
  rw [hsym.eq 1 (v z), hsym.eq Complex.I (v z)]
  rw [hhol.self_of_nhds (fderiv ℝ v z Complex.I)]
  change L z (fderiv ℝ v z 1) + H (v z) 1 +
    (J (L z (fderiv ℝ v z Complex.I)) + J (H (v z) Complex.I)) +
    Q (L z (v z)) (L z Complex.I) =
    L z (fderiv ℝ v z 1) + J (L z (fderiv ℝ v z Complex.I))
  change H (v z) 1 + (J (H (v z) Complex.I) + Q (L z (v z)) (L z Complex.I)) = 0 at hzero
  calc
    _ = (L z (fderiv ℝ v z 1) + J (L z (fderiv ℝ v z Complex.I))) + (H (v z) 1 +
        (J (H (v z) Complex.I) + Q (L z (v z)) (L z Complex.I))) := by
      abel
    _ = _ := by rw [hzero, add_zero]

section Charts

variable {V M : Type*} [NormedAddCommGroup V] [TopologicalSpace M] [ChartedSpace V M]

private abbrev chart (a : M) : OpenPartialHomeomorph M V := chartAt V a

private abbrev changeChart (a b : M) : V → V :=
  chart (V := V) b ∘ (chart (V := V) a).symm

private theorem chart_tendsto {a x : M} (ha : x ∈ (chart (V := V) a).source) :
    Tendsto (chart (V := V) a).symm (𝓝 (chart (V := V) a x)) (𝓝 x) := by
  simpa only [(chart (V := V) a).left_inv ha] using
    ((chart (V := V) a).continuousAt_symm ((chart (V := V) a).map_source ha)).tendsto

private theorem chart_event {a x : M} (ha : x ∈ (chart (V := V) a).source)
    {P : M → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 (chart (V := V) a x), P ((chart (V := V) a).symm t) :=
  (chart_tendsto ha).eventually h

private theorem chart_event_inv {a x : M} (ha : x ∈ (chart (V := V) a).source) :
    ∀ᶠ t in 𝓝 (chart (V := V) a x), chart (V := V) a ((chart (V := V) a).symm t) = t :=
  Filter.Eventually.mono ((chart (V := V) a).open_target.mem_nhds
    ((chart (V := V) a).map_source ha)) fun _ ht => (chart (V := V) a).right_inv ht

private theorem chart_change_smooth {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] [IsManifold 𝓘(𝕜, V) ∞ M] {a b x : M}
    (ha : x ∈ (chart (V := V) a).source) (hb : x ∈ (chart (V := V) b).source) :
    ContDiffAt 𝕜 ∞ (changeChart a b) (chart (V := V) a x) := by
  let e := (chart (V := V) a).symm.trans (chart (V := V) b)
  have he : chart (V := V) a x ∈ e.source := by
    rw [show e.source = _ from OpenPartialHomeomorph.trans_source _ _]
    refine ⟨(chart (V := V) a).map_source ha, ?_⟩
    change (chart (V := V) a).symm (chart (V := V) a x) ∈ (chart (V := V) b).source
    rwa [(chart (V := V) a).left_inv ha]
  have h := (𝓘(𝕜, V)).contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(𝕜, V)) (n := ∞) a)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(𝕜, V)) (n := ∞) b)
  have h' : ContDiffOn 𝕜 ∞ (changeChart a b) e.source := by
    simpa only [ModelWithCorners.extendCoordChange_source, ModelWithCorners.extendCoordChange,
      PartialEquiv.coe_trans, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.image_id,
      Function.id_comp, Function.comp_id] using h
  exact h'.contDiffAt (e.open_source.mem_nhds he)

variable [NormedSpace ℝ V]

private def RealCharts : Prop :=
  ∀ {a b x : M}, x ∈ (chart (V := V) a).source → x ∈ (chart (V := V) b).source →
    ContDiffAt ℝ ∞ (changeChart a b) (chart (V := V) a x)

private theorem change_self {a x : M} (ha : x ∈ (chart (V := V) a).source) :
    coordinateChange a a x = ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id (chart (V := V) a x)).congr_of_eventuallyEq (chart_event_inv ha)).fderiv

private theorem change_comp (hM : RealCharts (V := V) (M := M)) {a b c x : M}
    (ha : x ∈ (chart (V := V) a).source) (hb : x ∈ (chart (V := V) b).source)
    (hc : x ∈ (chart (V := V) c).source) :
    (coordinateChange (V := V) b c x).comp (coordinateChange a b x) = coordinateChange a c x := by
  have hv : changeChart (V := V) a b (chart (V := V) a x) = chart (V := V) b x :=
    congrArg (chart (V := V) b) ((chart (V := V) a).left_inv ha)
  have hba := (smooth_diff (hM ha hb)).hasFDerivAt
  have hcb := (smooth_diff (hM hb hc)).hasFDerivAt
  rw [← hv] at hcb
  have hG : changeChart (V := V) a c =ᶠ[𝓝 (chart (V := V) a x)]
      changeChart b c ∘ changeChart a b := by
    filter_upwards [chart_event ha ((chart (V := V) b).open_source.mem_nhds hb)] with t ht
    simp only [changeChart, Function.comp_apply, (chart (V := V) b).left_inv ht]
  have h := ((hcb.comp _ hba).congr_of_eventuallyEq hG).fderiv.symm
  rw [hv] at h
  exact h

end Charts

section SourceCharts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S]

private theorem source_real_charts : RealCharts (V := ℂ) (M := S) :=
  fun ha hb => (chart_change_smooth (𝕜 := ℂ) ha hb).restrict_scalars ℝ

private theorem source_change_mul {a b x : S} (ha : x ∈ (chart (V := ℂ) a).source)
    (hb : x ∈ (chart (V := ℂ) b).source) (v : ℂ) :
    coordinateChange a b x v = coordinateChange a b x 1 * v := by
  have hf := (chart_change_smooth (𝕜 := ℂ) ha hb).differentiableAt (by simp)
  change fderiv ℝ (changeChart a b) (chart (V := ℂ) a x) v =
    fderiv ℝ (changeChart a b) (chart (V := ℂ) a x) 1 * v
  rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
  change fderiv ℂ (changeChart a b) (chart (V := ℂ) a x) v =
    fderiv ℂ (changeChart a b) (chart (V := ℂ) a x) 1 * v
  calc
    _ = fderiv ℂ (changeChart a b) (chart (V := ℂ) a x) (v • 1) := by simp
    _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]

private theorem source_change_I {a b x : S} (ha : x ∈ (chart (V := ℂ) a).source)
    (hb : x ∈ (chart (V := ℂ) b).source) (v : ℂ) :
    coordinateChange a b x (Complex.I * v) = Complex.I * coordinateChange a b x v := by
  rw [source_change_mul ha hb, source_change_mul ha hb v]
  ring

end SourceCharts

section MapCharts

variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ, ℂ) ∞ S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

private abbrev mapChart (u : S → X) (a : S) : ℂ → E :=
  chart (V := E) (u a) ∘ u ∘ (chart (V := ℂ) a).symm

private theorem map_chart_value (u : S → X) {a x : S}
    (ha : x ∈ (chart (V := ℂ) a).source) :
    mapChart u a (chart (V := ℂ) a x) = chart (V := E) (u a) (u x) := by
  simp only [mapChart, Function.comp_apply, (chart (V := ℂ) a).left_inv ha]

private theorem target_center (J : X → E →L[ℝ] E) (x : X) :
    targetComplexCoordinates J x (chart (V := E) x x) = J x := by
  unfold targetComplexCoordinates
  simp only [(chart (V := E) x).left_inv (mem_chart_source E x),
    change_self (mem_chart_source E x), ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

private theorem target_square (J : X → E →L[ℝ] E) (hX : RealCharts (V := E) (M := X))
    (hJ : IsAlmostComplex J) {b x : X} (hb : x ∈ (chart (V := E) b).source) :
    ∀ᶠ y in 𝓝 (chart (V := E) b x), ∀ q,
      targetComplexCoordinates J b y (targetComplexCoordinates J b y q) = -q := by
  filter_upwards [chart_event hb ((chart (V := E) b).open_source.mem_nhds hb)] with y hy
  intro q
  let t := (chart (V := E) b).symm y
  have ht := mem_chart_source E t
  have he : ∀ v, coordinateChange b t t (coordinateChange t b t v) = v :=
    fun v => DFunLike.congr_fun ((change_comp hX ht hy ht).trans (change_self ht)) v
  have he' : ∀ v, coordinateChange t b t (coordinateChange b t t v) = v :=
    fun v => DFunLike.congr_fun ((change_comp hX hy ht hy).trans (change_self hy)) v
  change coordinateChange t b t
    (J t (coordinateChange b t t (coordinateChange t b t (J t (coordinateChange b t t q))))) = -q
  rw [he, hJ.1, map_neg, he']

private theorem target_change (J : X → E →L[ℝ] E) (hX : RealCharts (V := E) (M := X))
    {b c x : X} (hc : x ∈ (chart (V := E) c).source)
    (hb : x ∈ (chart (V := E) b).source) :
    ∀ᶠ y in 𝓝 (chart (V := E) c x), ∀ q,
      targetComplexCoordinates J b (changeChart c b y) (fderiv ℝ (changeChart c b) y q) =
      fderiv ℝ (changeChart c b) y (targetComplexCoordinates J c y q) := by
  filter_upwards [chart_event hc ((chart (V := E) c).open_source.mem_nhds hc),
    chart_event hc ((chart (V := E) b).open_source.mem_nhds hb), chart_event_inv hc] with y hyc hyb hy
  intro q
  let t := (chart (V := E) c).symm y
  have ht := mem_chart_source E t
  have hY : fderiv ℝ (changeChart c b) y = coordinateChange c b t := by
    change _ = fderiv ℝ (changeChart c b) (chart (V := E) c t)
    rw [hy]
  have hT : (chart (V := E) b).symm (changeChart c b y) = t := (chart (V := E) b).left_inv hyb
  simp only [hY, targetComplexCoordinates, hT, ContinuousLinearMap.comp_apply]
  rw [show coordinateChange b t t (coordinateChange c b t q) = coordinateChange c t t q from
    DFunLike.congr_fun (change_comp hX hyc hyb ht) q]
  exact (DFunLike.congr_fun (change_comp hX ht hyc hyb)
    (J t (coordinateChange c t t q))).symm

private theorem target_smooth (J : X → E →L[ℝ] E) (hX : RealCharts (V := E) (M := X))
    (hJ : IsAlmostComplex J) {b x : X} (hb : x ∈ (chart (V := E) b).source) :
    ContDiffAt ℝ ∞ (targetComplexCoordinates J b) (chart (V := E) b x) := by
  let B := changeChart (V := E) b x
  let A := changeChart (V := E) x b
  have hx := mem_chart_source E x
  have hval : B (chart (V := E) b x) = chart (V := E) x x :=
    congrArg (chart (V := E) x) ((chart (V := E) b).left_inv hb)
  have hB := hX hb hx
  have hA : ContDiffAt ℝ ∞ (fderiv ℝ A) (B (chart (V := E) b x)) := by
    rw [hval]
    exact smooth_fderiv (hX hx hb)
  have hK : ContDiffAt ℝ ∞ (targetComplexCoordinates J x) (B (chart (V := E) b x)) := by
    rw [hval]
    exact hJ.2 x
  refine ((hA.comp _ hB).clm_comp ((hK.comp _ hB).clm_comp (smooth_fderiv hB))).congr_of_eventuallyEq ?_
  filter_upwards [chart_event hb ((chart (V := E) x).open_source.mem_nhds hx),
    chart_event hb ((chart (V := E) b).open_source.mem_nhds hb),
    chart_event_inv hb] with y hyx hyb hi
  let t := (chart (V := E) b).symm y
  have ht := mem_chart_source E t
  have hBT : (chart (V := E) x).symm (B y) = t := (chart (V := E) x).left_inv hyx
  have hBd : fderiv ℝ B y = coordinateChange b x t := by
    change _ = fderiv ℝ B (chart (V := E) b t)
    rw [hi]
  have hAd : fderiv ℝ A (B y) = coordinateChange x b t := rfl
  ext v
  change targetComplexCoordinates J b y v =
    fderiv ℝ A (B y) (targetComplexCoordinates J x (B y) (fderiv ℝ B y v))
  rw [hAd, hBd]
  simp only [targetComplexCoordinates, hBT, ContinuousLinearMap.comp_apply]
  rw [show coordinateChange x t t (coordinateChange b x t v) = coordinateChange b t t v from
    DFunLike.congr_fun (change_comp hX hyb hyx ht) v]
  exact (DFunLike.congr_fun (change_comp hX ht hyx hyb)
    (J t (coordinateChange b t t v))).symm

private theorem map_chart_change (u : S → X) (hu : Continuous u) {a x : S}
    (ha : x ∈ (chart (V := ℂ) a).source) :
    mapChart u a =ᶠ[𝓝 (chart (V := ℂ) a x)]
      changeChart (V := E) (u x) (u a) ∘ (mapChart u x ∘ changeChart (V := ℂ) a x) := by
  filter_upwards [chart_event ha ((chart (V := ℂ) x).open_source.mem_nhds (mem_chart_source ℂ x)),
    chart_event ha (hu.continuousAt.eventually_mem
      ((chart (V := E) (u x)).open_source.mem_nhds (mem_chart_source E (u x))))] with t ht ht'
  simp only [mapChart, changeChart, Function.comp_apply,
    (chart (V := ℂ) x).left_inv ht, (chart (V := E) (u x)).left_inv ht']

private theorem section_chart_change (u : S → X) (s : S → E) (hu : Continuous u)
    (hX : RealCharts (V := E) (M := X)) {a x : S}
    (ha : x ∈ (chart (V := ℂ) a).source)
    (hua : u x ∈ (chart (V := E) (u a)).source) :
    localSection (pullbackCoordinates u) a s =ᶠ[𝓝 (chart (V := ℂ) a x)]
      fun t => fderiv ℝ (changeChart (V := E) (u x) (u a))
        (mapChart u x (changeChart (V := ℂ) a x t))
        (localSection (pullbackCoordinates u) x s (changeChart (V := ℂ) a x t)) := by
  filter_upwards [chart_event ha ((chart (V := ℂ) x).open_source.mem_nhds (mem_chart_source ℂ x)),
    chart_event ha (hu.continuousAt.eventually_mem
      ((chart (V := E) (u x)).open_source.mem_nhds (mem_chart_source E (u x)))),
    chart_event ha (hu.continuousAt.eventually_mem
      ((chart (V := E) (u a)).open_source.mem_nhds hua))] with t ht hx' ha'
  simp only [localSection, mapChart, Function.comp_apply, changeChart,
    (chart (V := ℂ) x).left_inv ht]
  let q := u ((chart (V := ℂ) a).symm t)
  change coordinateChange q (u a) q (s ((chart (V := ℂ) a).symm t)) =
    coordinateChange (u x) (u a) q
      (coordinateChange q (u x) q (s ((chart (V := ℂ) a).symm t)))
  exact (DFunLike.congr_fun (change_comp hX (mem_chart_source E q) hx' ha') _).symm

private theorem derivative_in_chart (u : S → X) (J : X → E →L[ℝ] E)
    (hu : IsPseudoHolomorphic J u) (hX : RealCharts (V := E) (M := X)) {a x : S}
    (ha : x ∈ (chart (V := ℂ) a).source)
    (hua : u x ∈ (chart (V := E) (u a)).source) :
    fderiv ℝ (mapChart u a) (chart (V := ℂ) a x) =
      (pullbackCoordinates (E := E) u a x).comp
        ((mapDerivative (E := E) u x).comp (coordinateChange a x x)) := by
  have hg := (smooth_diff (source_real_charts ha (mem_chart_source ℂ x))).hasFDerivAt
  have hf := (smooth_diff (hu.2 x).1).hasFDerivAt
  have hA := (smooth_diff (hX (mem_chart_source E (u x)) hua)).hasFDerivAt
  have hgval : changeChart (V := ℂ) a x (chart (V := ℂ) a x) = chart (V := ℂ) x x :=
    congrArg (chart (V := ℂ) x) ((chart (V := ℂ) a).left_inv ha)
  rw [← hgval] at hf
  have hfval : mapChart u x (changeChart (V := ℂ) a x (chart (V := ℂ) a x)) =
      chart (V := E) (u x) (u x) := by rw [hgval, map_chart_value u (mem_chart_source ℂ x)]
  have hfg := hf.comp _ hg
  change HasFDerivAt (mapChart (E := E) u x ∘ changeChart (V := ℂ) a x) _ _ at hfg
  have hz : (mapChart (E := E) u x ∘ changeChart (V := ℂ) a x) (chart (V := ℂ) a x) =
      chart (V := E) (u x) (u x) := hfval
  rw [← hz] at hA
  have h := ((hA.comp _ hfg).congr_of_eventuallyEq
    (map_chart_change (E := E) u hu.1 ha)).fderiv
  rw [hz, hgval] at h
  exact h

private theorem chart_pseudoholomorphic (u : S → X) (J : X → E →L[ℝ] E)
    (hu : IsPseudoHolomorphic J u) (hX : RealCharts (V := E) (M := X)) (a : S) :
    ∀ᶠ t in 𝓝 (chart (V := ℂ) a a), ∀ w,
      fderiv ℝ (mapChart u a) t (Complex.I * w) =
        targetComplexCoordinates J (u a) (mapChart u a t) (fderiv ℝ (mapChart u a) t w) := by
  have ha := mem_chart_source ℂ a
  have hua := mem_chart_source E (u a)
  filter_upwards [chart_event ha ((chart (V := ℂ) a).open_source.mem_nhds ha),
    chart_event ha (hu.1.continuousAt.eventually_mem ((chart (V := E) (u a)).open_source.mem_nhds hua)),
    chart_event_inv ha] with t ht ht' htinv
  intro w
  let x := (chart (V := ℂ) a).symm t
  have hval : chart (V := ℂ) a x = t := htinv
  rw [← hval, derivative_in_chart u J hu hX ht ht', map_chart_value u ht]
  simp only [ContinuousLinearMap.comp_apply, pullbackCoordinates,
    targetComplexCoordinates, (chart (V := E) (u a)).left_inv ht']
  rw [source_change_I ht (mem_chart_source ℂ x), (hu.2 x).2]
  rw [show coordinateChange (u a) (u x) (u x)
        (coordinateChange (u x) (u a) (u x) (mapDerivative u x (coordinateChange a x x w))) =
      mapDerivative u x (coordinateChange a x x w) from
    DFunLike.congr_fun ((change_comp hX (mem_chart_source E (u x)) ht'
      (mem_chart_source E (u x))).trans (change_self (mem_chart_source E (u x)))) _]

private theorem local_center (u : S → X) (s : S → E) (x : S) :
    localSection (pullbackCoordinates u) x s (chart (V := ℂ) x x) = s x := by
  simp only [localSection, (chart (V := ℂ) x).left_inv (mem_chart_source ℂ x), pullbackCoordinates,
    change_self (mem_chart_source E (u x)), ContinuousLinearMap.id_apply]

private theorem linearCR_germ (K : F → F →L[ℝ] F) {f f' s s' : ℂ → F} {z w : ℂ}
    (hf : f =ᶠ[𝓝 z] f') (hs : s =ᶠ[𝓝 z] s') :
    linearCR K f s z w = linearCR K f' s' z w := by
  unfold linearCR
  rw [hf.self_of_nhds, hf.fderiv_eq, hs.self_of_nhds, hs.fderiv_eq]

private theorem smooth_linearCR (K : F → F →L[ℝ] F) (f s : ℂ → F) (z : ℂ)
    (hK : ContDiffAt ℝ ∞ K (f z))
    (hf : ContDiffAt ℝ ∞ f z) (hs : ContDiffAt ℝ ∞ s z) :
    ContDiffAt ℝ ∞ (fun t => linearCR K f s t 1) z := by
  unfold linearCR
  exact (((smooth_fderiv hs).clm_apply contDiffAt_const).add
    ((hK.comp z hf).clm_apply ((smooth_fderiv hs).clm_apply contDiffAt_const))).add
    ((((smooth_fderiv hK).comp z hf).clm_apply hs).clm_apply
      ((smooth_fderiv hf).clm_apply contDiffAt_const))

private theorem form_coeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : S → S → V →L[ℝ] V) (J : S → V →L[ℝ] V) (a x : S) (v : V) :
    formCoordinates L J a x v = L a x (antiCoeff (J x) (coordinateChange a x x 1) v) := by
  simp [formCoordinates, antiCoeff]

private theorem map_dolbeault_center (u : S → X) (J : X → E →L[ℝ] E) (s : S → E) (x : S) :
    mapDolbeault u J s x = (2 : ℝ)⁻¹ •
      linearCR (targetComplexCoordinates J (u x)) (mapChart u x)
        (localSection (pullbackCoordinates u) x s) (chart (V := ℂ) x x) 1 := by
  unfold mapDolbeault linearCR
  rw [map_chart_value u (mem_chart_source ℂ x), target_center, local_center]
  simp only [mul_one]
  rfl

private theorem map_dolbeault_chart (u : S → X) (J : X → E →L[ℝ] E) (s : S → E)
    (hX : RealCharts (V := E) (M := X)) (hJ : IsAlmostComplex J)
    (hu : IsPseudoHolomorphic J u) (hs : s ∈ smoothSections (pullbackCoordinates u)) (a : S) :
    localSection (formCoordinates (pullbackCoordinates u) (J ∘ u)) a (mapDolbeault u J s)
      =ᶠ[𝓝 (chart (V := ℂ) a a)] fun t => (2 : ℝ)⁻¹ • linearCR
        (targetComplexCoordinates J (u a)) (mapChart u a)
        (localSection (pullbackCoordinates u) a s) t 1 := by
  have ha := mem_chart_source ℂ a
  have hua := mem_chart_source E (u a)
  filter_upwards [chart_event ha ((chart (V := ℂ) a).open_source.mem_nhds ha),
    chart_event ha (hu.1.continuousAt.eventually_mem ((chart (V := E) (u a)).open_source.mem_nhds hua)),
    chart_event_inv ha] with t ht ht' htinv
  let x := (chart (V := ℂ) a).symm t
  let g := changeChart (V := ℂ) a x
  let A := changeChart (V := E) (u x) (u a)
  let f := mapChart (E := E) u x
  let v := localSection (pullbackCoordinates u) x s
  let K := targetComplexCoordinates J (u x)
  let K' := targetComplexCoordinates J (u a)
  have ht₀ : chart (V := ℂ) a x = t := htinv
  have hgval : g (chart (V := ℂ) a x) = chart (V := ℂ) x x := congrArg (chart (V := ℂ) x) ((chart (V := ℂ) a).left_inv ht)
  have hfval : f (g (chart (V := ℂ) a x)) = chart (V := E) (u x) (u x) := by
    rw [hgval]
    exact map_chart_value u (mem_chart_source ℂ x)
  have hz : (f ∘ g) (chart (V := ℂ) a x) = chart (V := E) (u x) (u x) := hfval
  have hKc : K (chart (V := E) (u x) (u x)) = J (u x) := target_center J (u x)
  have hAval : A ((f ∘ g) (chart (V := ℂ) a x)) = chart (V := E) (u a) (u x) := by
    rw [hz]
    exact congrArg (chart (V := E) (u a))
      ((chart (V := E) (u x)).left_inv (mem_chart_source E (u x)))
  have hg : ContDiffAt ℝ ∞ g (chart (V := ℂ) a x) :=
    source_real_charts ht (mem_chart_source ℂ x)
  have hi : fderiv ℝ g (chart (V := ℂ) a x) (Complex.I * 1) =
      Complex.I * fderiv ℝ g (chart (V := ℂ) a x) 1 :=
    source_change_I ht (mem_chart_source ℂ x) 1
  have hph (w : ℂ) : fderiv ℝ f (chart (V := ℂ) x x) (Complex.I * w) =
      J (u x) (fderiv ℝ f (chart (V := ℂ) x x) w) := (hu.2 x).2 w
  have hfs : ContDiffAt ℝ ∞ f (g (chart (V := ℂ) a x)) := by rw [hgval]; exact (hu.2 x).1
  have hvs : ContDiffAt ℝ ∞ v (g (chart (V := ℂ) a x)) := by rw [hgval]; exact hs x
  have hKs : ContDiffAt ℝ ∞ K ((f ∘ g) (chart (V := ℂ) a x)) := by
    rw [hz]
    exact hJ.2 (u x)
  have hK's : ContDiffAt ℝ ∞ K' (A ((f ∘ g) (chart (V := ℂ) a x))) := by
    rw [hAval]
    exact target_smooth J hX hJ ht'
  have hAs : ContDiffAt ℝ ∞ A ((f ∘ g) (chart (V := ℂ) a x)) := by
    rw [hz]
    exact hX (mem_chart_source E (u x)) ht'
  have hcomp : ∀ᶠ y in 𝓝 ((f ∘ g) (chart (V := ℂ) a x)), ∀ q,
      K' (A y) (fderiv ℝ A y q) = fderiv ℝ A y (K y q) := by
    rw [hz]
    exact target_change J hX (mem_chart_source E (u x)) ht'
  have hCR : fderiv ℝ (f ∘ g) (chart (V := ℂ) a x) 1 + K ((f ∘ g) (chart (V := ℂ) a x))
      (fderiv ℝ (f ∘ g) (chart (V := ℂ) a x) (Complex.I * 1)) = 0 := by
    rw [((smooth_diff hfs).hasFDerivAt.comp _ (smooth_diff hg).hasFDerivAt).fderiv]
    rw [hz, hKc]
    simp only [ContinuousLinearMap.comp_apply, hi, hgval]
    rw [hph, hJ.1, add_neg_cancel]
  have hanti (w : ℂ) : linearCR K f v (chart (V := ℂ) x x) w =
      antiCoeff (J (u x)) w (linearCR K f v (chart (V := ℂ) x x) 1) := by
    have hfv : f (chart (V := ℂ) x x) = chart (V := E) (u x) (u x) :=
      map_chart_value u (mem_chart_source ℂ x)
    have hsq : ∀ᶠ y in 𝓝 (f (chart (V := ℂ) x x)), ∀ q, K y (K y q) = -q := by
      rw [hfv]
      exact target_square J hX hJ (mem_chart_source E (u x))
    have hdiff : DifferentiableAt ℝ K (f (chart (V := ℂ) x x)) := by
      rw [hfv]; exact smooth_diff (hJ.2 (u x))
    have hc : fderiv ℝ f (chart (V := ℂ) x x) 1 + K (f (chart (V := ℂ) x x))
        (fderiv ℝ f (chart (V := ℂ) x x) Complex.I) = 0 := by
      have h := hph 1
      rw [mul_one] at h
      rw [hfv, hKc, h, hJ.1, add_neg_cancel]
    rw [linearCR_anti K f v _ w hdiff hsq hc, hfv, hKc]
  have he : linearCR K' (mapChart u a) (localSection (pullbackCoordinates u) a s)
      (chart (V := ℂ) a x) 1 =
      linearCR K' (A ∘ (f ∘ g)) (fun y => fderiv ℝ A ((f ∘ g) y) ((v ∘ g) y))
        (chart (V := ℂ) a x) 1 := linearCR_germ K'
    (map_chart_change (E := E) u hu.1 ht) (section_chart_change u s hu.1 hX ht ht')
    (w := 1)
  rw [target_covariance A K K' (f ∘ g) (v ∘ g) _ _ hAs hKs hK's
    (hfs.comp _ hg) (hvs.comp _ hg) hcomp hCR,
    source_covariance K f v g _ _ (smooth_diff hfs) (smooth_diff hvs) (smooth_diff hg) hi,
    hz, hgval, hanti] at he
  change formCoordinates (pullbackCoordinates u) (J ∘ u) a x (mapDolbeault u J s x) = _
  rw [← ht₀, he, form_coeff, map_dolbeault_center]
  let B := fderiv ℝ A (chart (V := E) (u x) (u x))
  let w := fderiv ℝ g (chart (V := ℂ) a x) 1
  let q := linearCR K f v (chart (V := ℂ) x x) 1
  let r : ℝ := (2 : ℝ)⁻¹
  change B (antiCoeff (J (u x)) w (r • q)) = r • B (antiCoeff (J (u x)) w q)
  rw [← B.map_smul]
  apply congrArg B
  unfold antiCoeff
  rw [map_smul, smul_sub, smul_comm w.re r, smul_comm w.im r]

private theorem map_dolbeault_mem (u : S → X) (J : X → E →L[ℝ] E) (s : S → E)
    (hX : RealCharts (V := E) (M := X)) (hJ : IsAlmostComplex J)
    (hu : IsPseudoHolomorphic J u) (hs : s ∈ smoothSections (pullbackCoordinates u)) :
    mapDolbeault u J s ∈ smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u)) := by
  intro a
  have hK : ContDiffAt ℝ ∞ (targetComplexCoordinates J (u a))
      (mapChart u a (chart (V := ℂ) a a)) := by
    rw [map_chart_value u (mem_chart_source ℂ a)]
    exact hJ.2 (u a)
  exact ((smooth_linearCR _ _ _ _ hK (hu.2 a).1 (hs a)).const_smul
    ((2 : ℝ)⁻¹)).congr_of_eventuallyEq (map_dolbeault_chart u J s hX hJ hu hs a)

private def push (u : S → X) (s : S → ℂ) : S → E :=
  fun x => mapDerivative u x (s x)

private theorem push_chart (u : S → X) (J : X → E →L[ℝ] E) (v : S → ℂ)
    (hX : RealCharts (V := E) (M := X)) (hu : IsPseudoHolomorphic J u) (a : S) :
    localSection (pullbackCoordinates (E := E) u) a (push u v)
      =ᶠ[𝓝 (chart (V := ℂ) a a)] fun t =>
        fderiv ℝ (mapChart u a) t (localSection tangentCoordinates a v t) := by
  have ha := mem_chart_source ℂ a
  have hua := mem_chart_source E (u a)
  filter_upwards [chart_event ha ((chart (V := ℂ) a).open_source.mem_nhds ha),
    chart_event ha (hu.1.continuousAt.eventually_mem ((chart (V := E) (u a)).open_source.mem_nhds hua)),
    chart_event_inv ha] with t ht ht' htinv
  let x := (chart (V := ℂ) a).symm t
  have he := derivative_in_chart u J hu hX ht ht'
  have hder : fderiv ℝ (mapChart u a) t = (pullbackCoordinates u a x).comp
      ((mapDerivative (E := E) u x).comp (coordinateChange a x x)) :=
    (congrArg (fderiv ℝ (mapChart u a)) htinv).symm.trans he
  change pullbackCoordinates u a x (mapDerivative u x (v x)) =
    fderiv ℝ (mapChart u a) t (coordinateChange x a x (v x))
  rw [hder]
  simp only [ContinuousLinearMap.comp_apply]
  congr 2
  exact (DFunLike.congr_fun ((change_comp source_real_charts (mem_chart_source ℂ x) ht
    (mem_chart_source ℂ x)).trans (change_self (mem_chart_source ℂ x))) (v x)).symm

private theorem push_form_chart (u : S → X) (J : X → E →L[ℝ] E) (v : S → ℂ)
    (hX : RealCharts (V := E) (M := X)) (hu : IsPseudoHolomorphic J u) (a : S) :
    localSection (formCoordinates (pullbackCoordinates (E := E) u) (J ∘ u)) a (push u v)
      =ᶠ[𝓝 (chart (V := ℂ) a a)] fun t => fderiv ℝ (mapChart u a) t
        (localSection (formCoordinates tangentCoordinates (fun _ => timesI)) a v t) := by
  have ha := mem_chart_source ℂ a
  have hua := mem_chart_source E (u a)
  filter_upwards [chart_event ha ((chart (V := ℂ) a).open_source.mem_nhds ha),
    chart_event ha (hu.1.continuousAt.eventually_mem ((chart (V := E) (u a)).open_source.mem_nhds hua)),
    chart_event_inv ha] with t ht ht' htinv
  let x := (chart (V := ℂ) a).symm t
  have he := derivative_in_chart u J hu hX ht ht'
  have hder : fderiv ℝ (mapChart u a) t = (pullbackCoordinates u a x).comp
      ((mapDerivative (E := E) u x).comp (coordinateChange a x x)) :=
    (congrArg (fderiv ℝ (mapChart u a)) htinv).symm.trans he
  change formCoordinates (pullbackCoordinates u) (J ∘ u) a x (mapDerivative u x (v x)) =
    fderiv ℝ (mapChart u a) t (formCoordinates tangentCoordinates (fun _ => timesI) a x (v x))
  rw [hder, form_coeff, form_coeff]
  simp only [ContinuousLinearMap.comp_apply, tangentCoordinates]
  rw [show ∀ q, coordinateChange a x x (coordinateChange x a x q) = q from
    fun q => DFunLike.congr_fun ((change_comp source_real_charts (mem_chart_source ℂ x) ht
      (mem_chart_source ℂ x)).trans (change_self (mem_chart_source ℂ x))) q]
  simp only [antiCoeff, Function.comp_apply, timesI_eval, map_sub, map_smul, (hu.2 x).2]

private theorem push_chain (u : S → X) (J : X → E →L[ℝ] E) (v : S → ℂ)
    (hX : RealCharts (V := E) (M := X)) (hJ : IsAlmostComplex J)
    (hu : IsPseudoHolomorphic J u) (hv : v ∈ smoothSections tangentCoordinates) (x : S) :
    mapDolbeault u J (push u v) x = push u (domainDolbeault v) x := by
  rw [map_dolbeault_center,
    linearCR_germ _ Filter.EventuallyEq.rfl (push_chart u J v hX hu x)]
  have hK : ContDiffAt ℝ ∞ (targetComplexCoordinates J (u x))
      (mapChart u x (chart (V := ℂ) x x)) := by
    rw [map_chart_value u (mem_chart_source ℂ x)]
    exact hJ.2 (u x)
  rw [linearCR_chain _ _ _ _ hK (hu.2 x).1 (hv x) (chart_pseudoholomorphic u J hu hX x)]
  unfold push domainDolbeault
  rw [map_smul]
  rfl

end MapCharts

section Domain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S]

private theorem domain_target_germ (a : S) :
    targetComplexCoordinates (fun _ : S => timesI) a =ᶠ[𝓝 (chartAt ℂ a a)]
      (fun _ => timesI) := by
  have ha := mem_chart_source ℂ a
  filter_upwards [chart_event ha ((chartAt ℂ a).open_source.mem_nhds ha)] with t ht
  let x := (chartAt ℂ a).symm t
  have hx := mem_chart_source ℂ x
  ext v
  change coordinateChange x a x (timesI (coordinateChange a x x v)) = timesI v
  rw [timesI_eval, timesI_eval, source_change_I hx ht]
  exact congrArg (Complex.I * ·)
    (DFunLike.congr_fun ((change_comp source_real_charts ht hx ht).trans (change_self ht)) v)

private theorem domain_isAC : IsAlmostComplex (fun _ : S => timesI) := by
  refine ⟨fun x v => ?_, fun x => contDiffAt_const.congr_of_eventuallyEq (domain_target_germ x)⟩
  simp only [timesI_eval, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul]

private theorem domain_isPH : IsPseudoHolomorphic (fun _ : S => timesI) (id : S → S) := by
  refine ⟨continuous_id, fun x => ⟨source_real_charts (mem_chart_source ℂ x) (mem_chart_source ℂ x),
    fun v => ?_⟩⟩
  change coordinateChange x x x (Complex.I * v) = timesI (coordinateChange x x x v)
  rw [change_self (mem_chart_source ℂ x)]
  simp only [ContinuousLinearMap.id_apply, timesI_eval]

private def localBar (w : ℂ → ℂ) (t : ℂ) : ℂ :=
  (2 : ℝ)⁻¹ • (fderiv ℝ w t 1 + Complex.I * fderiv ℝ w t Complex.I)

private theorem domain_as_map (s : S → ℂ) :
    mapDolbeault (id : S → S) (fun _ => timesI) s = domainDolbeault s := by
  funext x
  have hJ : fderiv ℝ (targetComplexCoordinates (fun _ : S => timesI) x) (chartAt ℂ x x) = 0 :=
    (domain_target_germ x).fderiv_eq.trans (fderiv_const_apply timesI)
  change (2 : ℝ)⁻¹ • (fderiv ℝ (localSection tangentCoordinates x s) (chartAt ℂ x x) 1 +
      timesI (fderiv ℝ (localSection tangentCoordinates x s) (chartAt ℂ x x) Complex.I) +
      fderiv ℝ (targetComplexCoordinates (fun _ : S => timesI) x) (chartAt ℂ x x) (s x)
        (mapDerivative id x Complex.I)) = _
  rw [hJ]
  simp only [ContinuousLinearMap.zero_apply, add_zero, timesI_eval, domainDolbeault]

private theorem domain_dolbeault_chart (s : S → ℂ)
    (hs : s ∈ smoothSections tangentCoordinates) (a : S) :
    localSection (formCoordinates tangentCoordinates (fun _ => timesI)) a (domainDolbeault s)
      =ᶠ[𝓝 (chartAt ℂ a a)] localBar (localSection tangentCoordinates a s) := by
  rw [← domain_as_map]
  refine (map_dolbeault_chart id (fun _ => timesI) s source_real_charts
    domain_isAC domain_isPH hs a).trans ?_
  have hi : mapChart (id : S → S) a =ᶠ[𝓝 (chartAt ℂ a a)] id :=
    chart_event_inv (mem_chart_source ℂ a)
  filter_upwards [(domain_target_germ a).eventuallyEq_nhds, hi.eventuallyEq_nhds] with t hK hf
  rw [linearCR_germ _ hf Filter.EventuallyEq.rfl]
  have hKt := hK.self_of_nhds
  have hKd := hK.fderiv_eq (𝕜 := ℝ)
  simp only [linearCR, localBar, id_eq, mul_one, hKt, hKd, fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, add_zero, timesI_eval] <;> rfl

private theorem localBar_mul (h : ℂ → ℂ) (c t : ℂ) (hh : DifferentiableAt ℝ h t) :
    localBar (fun z => (z - c) * h z) t = (t - c) * localBar h t := by
  have hd : HasFDerivAt (fun z => (z - c) * h z)
      ((t - c) • fderiv ℝ h t + h t • ContinuousLinearMap.id ℝ ℂ) t :=
    ((hasFDerivAt_id t).sub_const c).mul hh.hasFDerivAt
  unfold localBar
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
  linear_combination (↑(2 : ℝ) : ℂ)⁻¹ * h t * (Complex.I_mul_I)

private theorem domain_dolbeault_mem {k : ℕ} (p : Fin k → S) (s : S → ℂ)
    (hs : s ∈ twistedSections p tangentCoordinates) :
    domainDolbeault s ∈ twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI)) := by
  refine ⟨?_, ?_⟩
  · change domainDolbeault s ∈ smoothSections
      (formCoordinates (pullbackCoordinates (id : S → S)) ((fun _ => timesI) ∘ id))
    rw [← domain_as_map]
    exact map_dolbeault_mem (id : S → S) (fun _ => timesI) s source_real_charts
      domain_isAC domain_isPH hs.1
  · intro i
    obtain ⟨h, hh, he⟩ := hs.2 i
    refine ⟨localBar h, ?_, ?_⟩
    · unfold localBar
      exact (((smooth_fderiv hh).clm_apply contDiffAt_const).add
        (contDiffAt_const.mul ((smooth_fderiv hh).clm_apply contDiffAt_const))).const_smul _
    · have h1 : ContDiffAt ℝ 1 h (chartAt ℂ (p i) (p i)) := contDiffAt_infty.mp hh 1
      have hdiff : ∀ᶠ t in 𝓝 (chartAt ℂ (p i) (p i)), DifferentiableAt ℝ h t :=
        (h1.eventually (by decide)).mono fun t ht => ht.differentiableAt (by simp)
      change localSection tangentCoordinates (p i) s =ᶠ[𝓝 (chartAt ℂ (p i) (p i))]
        (fun z => (z - chartAt ℂ (p i) (p i)) * h z) at he
      filter_upwards [domain_dolbeault_chart s hs.1 (p i), he.eventuallyEq_nhds, hdiff]
        with t ht he' hdt
      refine ht.trans (Eq.trans ?_ (localBar_mul h _ _ hdt))
      unfold localBar
      rw [he'.fderiv_eq (𝕜 := ℝ)]

end Domain

section Operators

variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]

private def pushLinear (u : S → X) : (S → ℂ) →ₗ[ℝ] (S → E) where
  toFun := push u
  map_add' v w := by funext x; simp [push]
  map_smul' r v := by
    funext x
    exact (mapDerivative u x).map_smul r (v x)

private def mapOperator (u : S → X) (J : X → E →L[ℝ] E) :
    smoothSections (pullbackCoordinates (E := E) u) →ₗ[ℝ] (S → E) where
  toFun s := mapDolbeault u J s.val
  map_add' s t := by
    funext x
    have hL : localSection (pullbackCoordinates u) x (s.val + t.val) =
      localSection (pullbackCoordinates u) x s.val +
        localSection (pullbackCoordinates u) x t.val := by
      funext z
      simp [localSection]
    change mapDolbeault u J (s.val + t.val) x =
      mapDolbeault u J s.val x + mapDolbeault u J t.val x
    unfold mapDolbeault
    rw [hL, fderiv_add (smooth_diff (s.property x)) (smooth_diff (t.property x))]
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' r s := by
    funext x
    have hL : localSection (pullbackCoordinates u) x (r • s.val) =
      r • localSection (pullbackCoordinates u) x s.val := by
      funext z
      simp [localSection]
    change mapDolbeault u J (r • s.val) x = r • mapDolbeault u J s.val x
    unfold mapDolbeault
    rw [hL, fderiv_const_smul (smooth_diff (s.property x)) r]
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, map_smul, ← smul_add]
    exact smul_comm _ _ _

end Operators

private theorem quotient_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Submodule ℝ V) (v : V) : P.mkQ v = 0 ↔ v ∈ P := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

private theorem deformation_exact {P₀ P₁ U₀ U₁ : Type*}
    [AddCommGroup P₀] [Module ℝ P₀] [AddCommGroup P₁] [Module ℝ P₁]
    [AddCommGroup U₀] [Module ℝ U₀] [AddCommGroup U₁] [Module ℝ U₁]
    (d : P₀ →ₗ[ℝ] P₁) (D : U₀ →ₗ[ℝ] U₁) (a : P₀ →ₗ[ℝ] U₀) (b : P₁ →ₗ[ℝ] U₁)
    (hd : ∀ v, d v = 0 → v = 0) (hc : D.comp a = b.comp d) :
    HasDeformationExactSequence d D a b := by
  let total := D.comp (LinearMap.fst ℝ U₀ P₁) - b.comp (LinearMap.snd ℝ U₀ P₁)
  let cycles := LinearMap.ker total
  let boundaries := (LinearMap.range (a.prod d)).comap cycles.subtype
  let P := LinearMap.range d
  let U := LinearMap.range D
  let T := LinearMap.range total
  have htotal (s : U₀) (η : P₁) : total (s, η) = D s - b η := rfl
  have hcomm (v : P₀) : D (a v) = b (d v) := DFunLike.congr_fun hc v
  have hcycle (z : cycles) : D z.val.1 = b z.val.2 := sub_eq_zero.mp z.property
  let i₀ : LinearMap.ker D →ₗ[ℝ] cycles :=
    ((LinearMap.inl ℝ U₀ P₁).comp (LinearMap.ker D).subtype).codRestrict cycles
      (fun s => by
        change D s.val - b 0 = 0
        rw [map_zero, sub_zero]
        exact s.property)
  let i := boundaries.mkQ.comp i₀
  let f₀ := P.mkQ.comp ((LinearMap.snd ℝ U₀ P₁).comp cycles.subtype)
  let f := boundaries.liftQ f₀ (by
    intro z hz
    obtain ⟨v, hv⟩ : z.val ∈ LinearMap.range (a.prod d) := hz
    exact (quotient_zero P z.val.2).mpr ⟨v, congrArg Prod.snd hv⟩)
  let c := P.liftQ (U.mkQ.comp b) (by
    rintro _ ⟨v, rfl⟩
    exact (quotient_zero U (b (d v))).mpr ⟨a v, hcomm v⟩)
  let q := U.liftQ T.mkQ (by
    rintro _ ⟨s, rfl⟩
    apply (quotient_zero T (D s)).mpr
    refine ⟨(s, 0), ?_⟩
    rw [htotal, map_zero, sub_zero])
  have hi (s : LinearMap.ker D) : i s = boundaries.mkQ (i₀ s) := rfl
  have hf (z : cycles) : f (boundaries.mkQ z) = P.mkQ z.val.2 := rfl
  have hcon (η : P₁) : c (P.mkQ η) = U.mkQ (b η) := rfl
  have hq (ξ : U₁) : q (U.mkQ ξ) = T.mkQ ξ := rfl
  refine ⟨hc, i, f, c, q, fun s => ⟨i₀ s, rfl, rfl⟩, hf, hcon, hq, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have hz : i (s - t) = 0 := by rw [map_sub, h, sub_self]
    have hm := (quotient_zero boundaries (i₀ (s - t))).mp hz
    obtain ⟨v, hv⟩ : (i₀ (s - t)).val ∈ LinearMap.range (a.prod d) := hm
    have hv₀ : d v = 0 := congrArg Prod.snd hv
    have hs : a v = s.val - t.val := congrArg Prod.fst hv
    rw [hd v hv₀, map_zero] at hs
    exact Subtype.ext (sub_eq_zero.mp hs.symm)
  · intro x
    obtain ⟨z, rfl⟩ := boundaries.mkQ_surjective x
    rw [hf, quotient_zero]
    constructor
    · rintro ⟨v, hv⟩
      let s : LinearMap.ker D := ⟨z.val.1 - a v, by
        change D (z.val.1 - a v) = 0
        rw [map_sub, hcycle, hcomm, hv, sub_self]⟩
      refine ⟨s, ?_⟩
      apply sub_eq_zero.mp
      rw [hi, ← map_sub, quotient_zero]
      change (i₀ s - z).val ∈ LinearMap.range (a.prod d)
      refine ⟨-v, Prod.ext ?_ ?_⟩
      · change a (-v) = z.val.1 - a v - z.val.1
        rw [map_neg]
        abel
      · change d (-v) = 0 - z.val.2
        rw [map_neg, hv, zero_sub]
    · rintro ⟨s, hs⟩
      have he : f (boundaries.mkQ z) = f (i s) := congrArg f hs.symm
      rw [hi, hf, hf] at he
      exact (quotient_zero P z.val.2).mp (he.trans (P.mkQ.map_zero))
  · intro x
    obtain ⟨η, rfl⟩ := P.mkQ_surjective x
    rw [hcon, quotient_zero]
    constructor
    · rintro ⟨s, hs⟩
      let z : cycles := ⟨(s, η), by
        change total (s, η) = 0
        rw [htotal, hs, sub_self]⟩
      exact ⟨boundaries.mkQ z, hf z⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := boundaries.mkQ_surjective y
      have he : c (P.mkQ η) = c (P.mkQ z.val.2) := congrArg c (hy.symm.trans (hf z))
      rw [hcon, hcon] at he
      exact (quotient_zero U (b η)).mp (he.trans
        ((quotient_zero U (b z.val.2)).mpr ⟨z.val.1, hcycle z⟩))
  · intro x
    obtain ⟨ξ, rfl⟩ := U.mkQ_surjective x
    rw [hq, quotient_zero]
    constructor
    · rintro ⟨⟨s, η⟩, h⟩
      refine ⟨P.mkQ (-η), ?_⟩
      rw [hcon, ← h, htotal, map_sub, map_neg]
      rw [(quotient_zero U (D s)).mpr ⟨s, rfl⟩, zero_sub, map_neg]
    · rintro ⟨y, hy⟩
      obtain ⟨η, rfl⟩ := P.mkQ_surjective y
      have he : q (U.mkQ ξ) = q (U.mkQ (b η)) := congrArg q (hy.symm.trans (hcon η))
      rw [hq, hq] at he
      refine (quotient_zero T ξ).mp (he.trans ((quotient_zero T (b η)).mpr ?_))
      refine ⟨(0, -η), ?_⟩
      rw [htotal, map_zero, map_neg, zero_sub, neg_neg]
  · intro y
    obtain ⟨ξ, rfl⟩ := T.mkQ_surjective y
    exact ⟨U.mkQ ξ, hq ξ⟩


end OMA.Mo234389

open OMA.Mo234389 in
theorem OMA.solution : type_of% @OMA.S_mo_234389.main := by
  intro S X E hTopS hChartS hNormE hSpaceE hTopX hChartX
  intro hT2S hCompact hConnected hManS hT2X hSecond hFinite hManX
  intro k p J u _ stable almost holomorphic
  let P₀ := twistedSections p tangentCoordinates
  let P₁ := twistedSections p (formCoordinates tangentCoordinates (fun _ => timesI))
  let U₀ := smoothSections (pullbackCoordinates (E := E) u)
  let U₁ := smoothSections (formCoordinates (pullbackCoordinates u) (J ∘ u))
  have hX : RealCharts (V := E) (M := X) := fun ha hb => chart_change_smooth ha hb
  let j : P₀ →ₗ[ℝ] smoothSections (pullbackCoordinates (id : S → S)) :=
    P₀.subtype.codRestrict _ fun v => v.property.1
  let d : P₀ →ₗ[ℝ] P₁ :=
    ((mapOperator id (fun _ => timesI)).comp j).codRestrict P₁ fun v => by
      change mapDolbeault id (fun _ => timesI) v.val ∈ P₁
      rw [domain_as_map]
      exact domain_dolbeault_mem p v.val v.property
  let D : U₀ →ₗ[ℝ] U₁ :=
    (mapOperator u J).codRestrict U₁ fun s =>
      map_dolbeault_mem u J s.val hX almost holomorphic s.property
  let a : P₀ →ₗ[ℝ] U₀ :=
    ((pushLinear (E := E) u).comp P₀.subtype).codRestrict U₀ fun v => by
      intro x
      exact ((smooth_fderiv (holomorphic.2 x).1).clm_apply (v.property.1 x)).congr_of_eventuallyEq
        (push_chart u J v.val hX holomorphic x)
  let b : P₁ →ₗ[ℝ] U₁ :=
    ((pushLinear (E := E) u).comp P₁.subtype).codRestrict U₁ fun v => by
      intro x
      exact ((smooth_fderiv (holomorphic.2 x).1).clm_apply (v.property.1 x)).congr_of_eventuallyEq
        (push_form_chart u J v.val hX holomorphic x)
  have hd (v : P₀) : (d v).val = domainDolbeault v.val := domain_as_map _
  refine ⟨d, D, a, b, fun v x => congrFun (hd v) x, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, deformation_exact d D a b ?_ ?_⟩
  · intro v hv
    apply stable v
    intro x
    rw [← hd v, hv]
    rfl
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change mapDolbeault u J (push u v.val) x = push u (d v).val x
    rw [hd v]
    exact push_chain u J v.val hX almost holomorphic v.property.1 x
