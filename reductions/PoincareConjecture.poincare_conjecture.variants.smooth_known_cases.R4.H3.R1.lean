import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4
import Mathlib

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R4.H3.R1 of step PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R4.H3
-- Credit: @i-qedaudit

/-!
# Sampling regular fibers of a smooth homotopy five-sphere

Start with a continuous homotopy equivalence from a Hausdorff smooth five-manifold
to the standard sphere. The topological input `H1` gives compactness of the source
and surjectivity of maps with homotopy right inverses. This input follows from the
project's merged top-homology proof for smooth_known_cases.R1.H1 by @timlantin
and the finite-chart argument in the R1 reduction by @suyuuki439425-del.

Smooth a sphere-valued map by approximating its Euclidean coordinates and
radially normalizing. The homotopy can fix a prescribed closed set and stay
inside a prescribed pointwise error bound. The equidimensional Sard estimate
in Euclidean charts gives a dense open set of regular values. Over that set
the smooth representative is a covering with finite nonempty fibers.

The remaining geometric input `H2` asks for a local positive lower bound on
the absolute coordinate Jacobian over one countable dense sample of regular
sphere values for a smooth map with a homotopy section. The condition tests
only the sheets above those sampled values. At a boundary point of the
regular locus the determinant is zero, yet every neighborhood contains
regular points above the sample. Their positive Jacobians become arbitrarily
small. Thus a lower bound closes the nonempty regular locus. Connectedness
makes the map everywhere a local diffeomorphism, and lifting the homotopy
makes the covering one-sheeted. Conversely, a diffeomorphism supplies the
bound near each point for any selection of sample values. The analytic
construction required by `H2` remains open in this reduction.

The covering-lift argument is adapted from the merged R1 reduction.
The inverse-function and chart lemmas follow @i-qedaudit's earlier smooth
sphere recognition calculation. The relative approximation and Sard estimates
use Mathlib's smooth partitions of unity and Euclidean Haar area bounds.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H3_R1

namespace SmoothSphereCover
open Filter Set Function IsManifold
open scoped Topology ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Invertibility at one point persists on a smaller neighborhood. The smoothness
assumption really is on a neighborhood, as smoothness to infinite order is local degree by degree. -/
theorem euclidean_local_diffeomorph_of_derivative [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {a : E} (hs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z)
    (hr : (fderiv ℝ f a).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f a := by
  have h0 := hs.self_of_nhds
  obtain ⟨A, hA⟩ := hr
  have hD : HasFDerivAt f (A : E →L[ℝ] F) a := by
    rw [hA]
    exact (h0.differentiableAt (by simp)).hasFDerivAt
  let e := h0.toOpenPartialHomeomorph f hD (by simp)
  have ha : a ∈ e.source := h0.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hinv : ∀ᶠ z in 𝓝 a, fderiv ℝ f z ∈ range ((↑) : (E ≃L[ℝ] F) → (E →L[ℝ] F)) := by
    apply (h0.continuousAt_fderiv (by simp)).preimage_mem_nhds
    rw [← hA]
    exact ContinuousLinearEquiv.nhds A
  obtain ⟨U, hU, Uopen, aU⟩ := mem_nhds_iff.mp (hs.and hinv)
  let v := e.restrOpen U Uopen
  have hsource (z : E) (hz : z ∈ v.source) :
      ContDiffAt ℝ ∞ f z ∧ ∃ B : E ≃L[ℝ] F, (B : E →L[ℝ] F) = fderiv ℝ f z :=
    hU hz.2
  let d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { toPartialEquiv := v.toPartialEquiv
      open_source := v.open_source
      open_target := v.open_target
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr fun z hz =>
        (hsource z hz).1.contDiffWithinAt
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr fun y hy => by
        obtain ⟨hsm, B, hB⟩ := hsource (v.symm y) (v.map_target hy)
        apply ContDiffAt.contDiffWithinAt
        apply v.contDiffAt_symm hy (f₀' := B) _ hsm
        change HasFDerivAt f (B : E →L[ℝ] F) (v.symm y)
        rw [hB]
        exact (hsm.differentiableAt (by simp)).hasFDerivAt }
  exact ⟨d, ⟨ha, aU⟩, fun _ _ => rfl⟩

end SmoothSphereCover

namespace SmoothSphereCover
open Filter Set Function IsManifold
open scoped Topology ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]

theorem local_diffeomorph_congr {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) (he : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x := by
  obtain ⟨v, hv, hfv⟩ := hf
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp he
  let e := v.toOpenPartialHomeomorph.restrOpen U hopen
  let w : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := v.contMDiffOn_toFun.mono (fun _ hz => hz.1)
      contMDiffOn_invFun := v.contMDiffOn_invFun.mono (fun _ hz => hz.1) }
  exact ⟨w, ⟨hv, hx⟩, fun z hz => (hU hz.2).trans (hfv hz.1)⟩

lemma chart_local_pair (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (a : M) :
    let c := chartAt E a
    (∀ x ∈ c.source, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c x) ∧
      (∀ z ∈ c.target, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm z) := by
  let c : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M E ∞ := {
    toPartialEquiv := (chartAt E a).toPartialEquiv
    open_source := (chartAt E a).open_source
    open_target := (chartAt E a).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  exact ⟨fun x hx => c.isLocalDiffeomorphAt _ _ _ hx,fun z hz => c.symm.isLocalDiffeomorphAt _ _ _ hz⟩
end SmoothSphereCover

namespace SphereSmoothApprox
open Metric NormedSpace Set ContinuousMap
open scoped Manifold ContDiff Topology ContinuousMap

lemma dist_normalize_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q p : F} (hq : q≠0) (hp : ‖p‖=1) :
    dist (normalize q) p ≤ 2*dist q p := by
  have h : dist (normalize q) q = |1-‖q‖| := by
    calc
      _ = ‖(1-‖q‖) • normalize q‖ := by rw [dist_eq_norm,sub_smul,one_smul,norm_smul_normalize]
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,norm_normalize hq,mul_one]
  have hh := abs_norm_sub_norm_le p q
  rw [hp,← dist_eq_norm,dist_comm p q] at hh
  linarith [dist_triangle (normalize q) q p]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- Approximate any sphere-valued continuous map by a smooth map, keeping all of a prescribed
closed set fixed and the entire homotopy within any positive continuous error tolerance. -/
theorem relative_approx {n : ℕ} (f : C(M,sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
    {K U : Set M} (hK : IsClosed K) (hU : U ∈ 𝓝ˢ K)
    (hfU : ContMDiffOn I (𝓡 n) ∞ f U)
    (ε : M → ℝ) (he : Continuous ε) (hepos : ∀ x, 0<ε x) :
    ∃ g : C(M,sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      ContMDiff I (𝓡 n) ∞ g ∧ ∃ H : f.HomotopyRel g K,
        ∀ t x, dist (H (t,x)) (f x) < ε x := by
  let F := EuclideanSpace ℝ (Fin (n+1))
  let : Fact (Module.finrank ℝ F = n+1) := ⟨by simp [F]⟩
  let A (x : M) : F := (f x).val
  let δ (x : M) := min 1 (ε x/2)
  have hA : Continuous A := continuous_subtype_val.comp f.continuous
  have ha (x : M) : ‖A x‖=1 := norm_eq_of_mem_sphere (f x)
  have hd : Continuous δ := continuous_const.min (he.div_const _)
  have hp (x : M) : 0<δ x := lt_min (by norm_num) (by have := hepos x; positivity)
  have hAU : ContMDiffOn I 𝓘(ℝ,F) ∞ A U := (contMDiff_coe_sphere (E := F) (n := n)).comp_contMDiffOn hfU
  obtain ⟨w,hw,hfix,_⟩ := hA.exists_contMDiff_approx_and_eqOn I (⊤ : ℕ∞) hd hp hK hU hAU
  have wn (x : M) : w x≠0 := by
    intro hz
    have hlt := (hw x).trans_le (min_le_left _ _)
    rw [hz,dist_zero_left,ha] at hlt
    exact lt_irrefl _ hlt
  have normSmooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ‖w x‖) :=
    fun x => (contDiffAt_norm ℝ (wn x)).contMDiffAt.comp x (w.contMDiff x)
  have normalized : ContMDiff I 𝓘(ℝ,F) ∞ (fun x => normalize (w x)) :=
    (normSmooth.inv₀ (fun x => norm_ne_zero_iff.mpr (wn x))).smul w.contMDiff
  have member {q : F} (hq : q≠0) : normalize q ∈ sphere (0 : F) 1 := by
    simpa using norm_normalize hq
  let g0 (x : M) : sphere (0 : F) 1 := ⟨normalize (w x),member (wn x)⟩
  have gs : ContMDiff I (𝓡 n) ∞ g0 := normalized.codRestrict_sphere (fun x => member (wn x))
  let g : C(M,sphere (0 : F) 1) := ⟨g0,gs.continuous⟩
  let v (p : unitInterval × M) := A p.2 + (p.1 : ℝ) • (w p.2-A p.2)
  have cv : Continuous v := (hA.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul ((w.contMDiff.continuous.comp continuous_snd).sub (hA.comp continuous_snd)))
  have err (p : unitInterval × M) : dist (v p) (A p.2) < δ p.2 := by
    rw [dist_eq_norm]
    dsimp only [v]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
    have hle := mul_le_mul_of_nonneg_right p.1.property.2 (norm_nonneg (w p.2-A p.2))
    rw [one_mul] at hle
    exact hle.trans_lt (by simpa only [dist_eq_norm] using hw p.2)
  have vn (p : unitInterval × M) : v p≠0 := by
    intro hz
    have hlt := (err p).trans_le (min_le_left _ _)
    rw [hz,dist_zero_left,ha] at hlt
    exact lt_irrefl _ hlt
  let T : f.HomotopyRel g K := {
    toFun := fun p => ⟨normalize (v p),member (vn p)⟩
    continuous_toFun := ((cv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (vn p))).smul cv).subtype_mk _
    map_zero_left := fun x => by
      apply Subtype.ext
      change normalize (v (0,x)) = A x
      simp [v,normalize_eq_self_of_norm_eq_one (ha x)]
    map_one_left := fun x => by
      apply Subtype.ext
      change normalize (v (1,x)) = normalize (w x)
      simp [v]
    prop' := fun t x hx => by
      apply Subtype.ext
      change normalize (v (t,x)) = A x
      simp [v,hfix hx,normalize_eq_self_of_norm_eq_one (ha x)] }
  refine ⟨g,gs,T,?_⟩
  intro t x
  change dist (normalize (v (t,x))) (A x) < ε x
  have hlt := (err (t,x)).trans_le (min_le_right _ _)
  calc
    _ ≤ 2*dist (v (t,x)) (A x) := dist_normalize_le (vn _) (ha x)
    _ < _ := by dsimp only at hlt; linarith

end SphereSmoothApprox

namespace SphereRegularValues
open MeasureTheory Metric Set Filter SmoothSphereCover
open scoped Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma coordinate_data {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (a : M) (b : N) (z : E)
    (hz : z ∈ (chartAt E a).target) (hfz : f ((chartAt E a).symm z) ∈ (chartAt E b).source) :
    let c := chartAt E a
    let d := chartAt E b
    let G := d ∘ f ∘ c.symm
    (∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ G u) ∧
      (IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ G z → IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f (c.symm z)) := by
  intro c d G
  have hx : c.symm z ∈ c.source := c.map_target hz
  have ok : ∀ᶠ u in 𝓝 z, f (c.symm u) ∈ d.source :=
    (hf.continuous.continuousAt.comp (c.symm.continuousAt hz)).preimage_mem_nhds
      (d.open_source.mem_nhds hfz)
  constructor
  · filter_upwards [c.open_target.mem_nhds hz,ok] with u hu hfu
    have cL := (chart_local_pair (E := E) M a).2 _ hu
    have dL := (chart_local_pair (E := E) N b).1 _ hfu
    exact contMDiffAt_iff_contDiffAt.mp <| dL.contMDiffAt.comp u ((hf (c.symm u)).comp u cL.contMDiffAt)
  · intro h
    have cL := (chart_local_pair (E := E) M a).1 _ hx
    have dL := (chart_local_pair (E := E) N b).2 _ (d.map_source hfz)
    have atc : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ G (c (c.symm z)) := by rwa [c.right_inv hz]
    have atd : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm (G (c (c.symm z))) := by
      rw [c.right_inv hz]; exact dL
    have both := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,E)) (P := E) cL atc
    apply local_diffeomorph_congr (IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,E)) (P := N) both atd)
    filter_upwards [c.open_source.mem_nhds hx,hf.continuous.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hfz)] with w hcw hdw
    change f w = d.symm (d (f (c.symm (c w))))
    rw [c.left_inv hcw,d.left_inv hdw]

lemma critical_chart_piece {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (a : M) (b : N) :
    let c := chartAt E a
    let d := chartAt E b
    let G := d ∘ f ∘ c.symm
    let A := {z : E | z∈c.target ∧ f (c.symm z) ∈ d.source ∧ ¬ IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f (c.symm z)}
    μ (G '' A) = 0 := by
  intro c d G A
  apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun z => fderiv ℝ G z)
  · intro z hz
    have loc := (coordinate_data hf a b z hz.1 hz.2.1).1.self_of_nhds
    exact (loc.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  · intro z hz
    by_contra hne
    have u : IsUnit ((fderiv ℝ G z : E →L[ℝ] E).toLinearMap) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have uq : IsUnit (fderiv ℝ G z) := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr u
    have bij := ContinuousLinearMap.isUnit_iff_bijective.mp uq
    have inv : (fderiv ℝ G z).IsInvertible := ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2),rfl⟩
    obtain ⟨smooth,back⟩ := coordinate_data hf a b z hz.1 hz.2.1
    exact hz.2.2 (back (euclidean_local_diffeomorph_of_derivative smooth inv))

end SphereRegularValues

namespace SphereRegularValues
open MeasureTheory Metric Set Filter
open scoped Topology Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]

/-- The target does not need a global measure: the critical values are null separately in each chart. -/
theorem critical_values_chart_null [LindelofSpace M] {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (b : N) :
    let d := chartAt E b
    μ (d '' ((f '' {x | ¬IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x}) ∩ d.source)) = 0 := by
  classical
  intro d
  let c (i : M) := chartAt E i
  obtain ⟨t,ht,hcover⟩ := isLindelof_univ.elim_countable_subcover (fun i => (c i).source)
    (fun i => (c i).open_source) (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source E x⟩)
  have : Countable t := ht.to_subtype
  let A (i : t) := {z : E | z∈(c i).target ∧ f ((c i).symm z) ∈ d.source ∧
    ¬ IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f ((c i).symm z)}
  let T (i : t) := (d ∘ f ∘ (c i).symm) '' A i
  have hnull : μ (⋃ i : t, T i) = 0 :=
    measure_iUnion_null (fun i => critical_chart_piece μ hf i.val b)
  apply measure_mono_null _ hnull
  rintro _ ⟨_,⟨⟨x,hx,rfl⟩,hd⟩,rfl⟩
  obtain ⟨i,hit,hci⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  refine mem_iUnion.mpr ⟨⟨i,hit⟩,(c i) x,?_,?_⟩
  · change (c i) x∈(c i).target ∧ _ ∧ _
    rw [(c i).left_inv hci]
    exact ⟨(c i).map_source hci,hd,hx⟩
  · change d (f ((c i).symm (c i x))) = d (f x)
    rw [(c i).left_inv hci]

include μ in
theorem regular_values_dense [LindelofSpace M] {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) :
    Dense {y : N | ∀ x, f x = y → IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x} := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hu
  obtain ⟨b,hb⟩ := hu
  let d := chartAt E b
  by_contra hh
  have bad (y : N) (hy : y∈U) : y ∈ f '' {x | ¬IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x} := by
    by_contra hn
    apply hh
    exact ⟨y,hy,fun x hx => by by_contra h; exact hn ⟨x,h,hx⟩⟩
  have nonzero := (d.isOpen_image_of_subset_source (hU.inter d.open_source) inter_subset_right).measure_ne_zero μ
    (Set.Nonempty.image _ ⟨b,hb,mem_chart_source E b⟩)
  apply nonzero
  apply measure_mono_null _ (critical_values_chart_null μ hf b)
  exact image_mono (fun y hy => ⟨bad y hy.1,hy.2⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem regular_locus_open (f : M → N) :
    IsOpen {x | IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨v,hx,heq⟩
  filter_upwards [v.open_source.mem_nhds hx] with y hy
  exact ⟨v,hy,heq⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem regular_values_open [CompactSpace M] [T2Space N] {f : M → N} (hf : Continuous f) :
    IsOpen {y : N | ∀ x, f x = y → IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x} := by
  classical
  let R := {x | IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x}
  have hc : IsClosed (f '' Rᶜ) := (((regular_locus_open f).isClosed_compl.isCompact).image hf).isClosed
  convert hc.isOpen_compl using 1
  ext y
  constructor
  · rintro h ⟨x,hbad,hx⟩
    exact hbad (h x hx)
  · intro h x hx
    by_contra hbad
    exact h ⟨x,hbad,hx⟩

end SphereRegularValues

namespace SphereRegularValues
open Set
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [CompactSpace M] [T2Space M] [T2Space N]

theorem covering_regular_values {f : M → N} (hf : Continuous f) :
    IsCoveringMapOn f {y | ∀ x, f x=y → IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x} := by
  apply IsCoveringMapOn.of_isLocalHomeomorphOn hf
  apply IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓘(ℝ,E)) (J := 𝓘(ℝ,E)) (n := ∞)
  exact fun x => x.property x rfl

omit [T2Space M] in
theorem finite_regular_fiber {f : M → N} (hf : Continuous f) (y : N)
    (reg : ∀ x, f x=y → IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) : (f ⁻¹' {y}).Finite := by
  have hh : IsLocalDiffeomorphOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f (f ⁻¹' {y}) := fun x => reg x x.property
  apply (isClosed_singleton.preimage hf).isCompact.finite
  apply IsDiscrete.of_openPartialHomeomorph f (x := y) Subset.rfl
  intro x hx
  obtain ⟨φ,hφ,hfφ⟩ := hh.isLocalHomeomorphOn x hx
  exact ⟨φ,hφ,hfφ.symm⟩

end SphereRegularValues

namespace SphereRegularValues
open Set Filter MeasureTheory SmoothSphereCover
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]

lemma coordinate_regular_iff {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (a : M) (b : N) (z : E) (hz : z ∈ (chartAt E a).target)
    (hd : f ((chartAt E a).symm z) ∈ (chartAt E b).source) :
    let c := chartAt E a
    let d := chartAt E b
    let G := d ∘ f ∘ c.symm
    IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f (c.symm z) ↔ (fderiv ℝ G z).det ≠ 0 := by
  intro c d G
  obtain ⟨smooth,back⟩ := coordinate_data hf a b z hz hd
  constructor
  · intro h
    have cl := (chart_local_pair (E := E) M a).2 _ hz
    have dl := (chart_local_pair (E := E) N b).1 _ hd
    have gl := (cl.comp (𝓘(ℝ,E)) N h).comp (𝓘(ℝ,E)) E dl
    change IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ G z at gl
    let A : E ≃L[ℝ] E := gl.mfderivToContinuousLinearEquiv (by simp)
    have eq : A.toContinuousLinearMap = fderiv ℝ G z := by
      rw [← mfderiv_eq_fderiv]; exact gl.mfderivToContinuousLinearEquiv_coe _
    rw [← eq]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  · intro hd
    have u : IsUnit (fderiv ℝ G z).toLinearMap :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    have bij := ContinuousLinearMap.isUnit_iff_bijective.mp (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr u)
    have inv : (fderiv ℝ G z).IsInvertible :=
      ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2),rfl⟩
    exact back (euclidean_local_diffeomorph_of_derivative smooth inv)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N] in
lemma closure_regular_samples (f : M → N) {V : Set N} (dense : Dense V) :
    let R := {x | IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x}
    closure R ⊆ closure (R ∩ f ⁻¹' V) := by
  intro R x hx
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨a,haU,φ,hφ,heq⟩ := mem_closure_iff.mp hx U hU hxU
  have op := φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU.inter φ.open_source)
    (inter_subset_right : U ∩ φ.source ⊆ φ.source)
  obtain ⟨_,⟨z,⟨hzU,hzφ⟩,rfl⟩,hzV⟩ := dense.inter_open_nonempty _ op ⟨φ a,⟨a,⟨haU,hφ⟩,rfl⟩⟩
  refine ⟨z,hzU,⟨φ,hzφ,heq⟩,?_⟩
  change f z ∈ V
  rw [heq hzφ]
  exact hzV

/-- Testing the Jacobian just over a dense subset of target values still detects degeneracy
at a boundary point of the regular locus. The coordinate charts stay fixed throughout. -/
theorem small_jacobians {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    {V : Set N} (hV : Dense V) {x : M}
    (hx : x ∈ closure {z | IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f z})
    (hcrit : ¬ IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) :
    let c := chartAt E x
    let d := chartAt E (f x)
    let G := d ∘ f ∘ c.symm
    ∀ U ∈ 𝓝 x, ∀ ε : ℝ, 0<ε →
      ∃ w ∈ U, w∈c.source ∧ f w∈d.source ∧ f w∈V ∧
        0 < |(fderiv ℝ G (c w)).det| ∧ |(fderiv ℝ G (c w)).det| < ε := by
  intro c d G U hU ε he
  have hc : x ∈ c.source := mem_chart_source E x
  have hd : f x ∈ d.source := mem_chart_source E (f x)
  have hc' : c x ∈ c.target := c.map_source hc
  have hd' : f (c.symm (c x)) ∈ d.source := by rwa [c.left_inv hc]
  have info := coordinate_data hf x (f x) (c x) hc' hd'
  have iff' := coordinate_regular_iff hf x (f x) (c x) hc' hd'
  change IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f (c.symm (c x)) ↔ (fderiv ℝ G (c x)).det ≠ 0 at iff'
  rw [c.left_inv hc] at iff'
  have zero : (fderiv ℝ G (c x)).det = 0 := Classical.byContradiction (fun h => hcrit (iff'.mpr h))
  have hcont : ContinuousAt (fun w : M => |(fderiv ℝ G (c w)).det|) x :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (info.1.self_of_nhds.continuousAt_fderiv (by simp))).abs.comp (c.continuousAt hc)
  have close : ∀ᶠ w in 𝓝 x, |(fderiv ℝ G (c w)).det| < ε :=
    hcont.eventually_lt_const (by simpa only [zero,abs_zero] using he)
  have reg := closure_regular_samples f hV hx
  obtain ⟨w,⟨hw,hcw,hdw,hsmall⟩,hr,hv⟩ := mem_closure_iff_nhds.mp reg _
    (inter_mem hU (inter_mem (c.open_source.mem_nhds hc)
      (inter_mem (hf.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd)) close)))
  have eq := c.left_inv hcw
  have hw' := coordinate_regular_iff hf x (f x) (c w) (c.map_source hcw) (by rwa [eq])
  refine ⟨w,hw,hcw,hdw,hv,abs_pos.mpr (hw'.mp ?_),hsmall⟩
  rwa [eq]

end SphereRegularValues

namespace SphereRegularValues
open Set Filter
open scoped Topology ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]

theorem regular_of_sample_gap [PreconnectedSpace M] [Nonempty N] {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (onto : Function.Surjective f)
    {D : Set N} (dense : Dense D)
    (sample : ∀ y ∈ D, ∀ x, f x=y → IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x)
    (gap : ∀ x : M,
      let c := chartAt E x
      let d := chartAt E (f x)
      ∃ U ∈ 𝓝 x, ∃ δ : ℝ, 0<δ ∧ ∀ w ∈ U, w∈c.source → f w∈d.source → f w∈D →
        δ ≤ |(fderiv ℝ (d ∘ f ∘ c.symm) (c w)).det|) :
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f := by
  let R := {x | IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x}
  obtain ⟨y,hy⟩ := dense.nonempty
  obtain ⟨w,hw⟩ := onto y
  have ne : R.Nonempty := ⟨w,sample y hy w hw⟩
  have sub : closure R ⊆ R := by
    intro x hx
    by_contra hbad
    obtain ⟨U,hU,δ,hδ,test⟩ := gap x
    obtain ⟨z,hz,hc,hd,hD,_,hsmall⟩ := small_jacobians hf dense hx hbad U hU δ hδ
    exact (test z hz hc hd hD).not_gt hsmall
  have cl : IsClosed R := (subset_antisymm sub subset_closure) ▸ isClosed_closure
  have all := (show IsClopen R from ⟨cl,regular_locus_open f⟩).eq_univ ne
  intro x
  exact (show x∈R from all ▸ mem_univ x)

/-- A local diffeomorphism gives a positive lower bound for the absolute Jacobian
throughout a neighborhood in its source and target charts. -/
theorem gap_at_regular_point {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (x : M) (reg : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) :
    let c := chartAt E x
    let d := chartAt E (f x)
    let G := d ∘ f ∘ c.symm
    ∃ U ∈ 𝓝 x, ∃ δ : ℝ, 0<δ ∧ ∀ w ∈ U, δ ≤ |(fderiv ℝ G (c w)).det| := by
  intro c d G
  have hc : x ∈ c.source := mem_chart_source E x
  have hc' : c x ∈ c.target := c.map_source hc
  have hd' : f (c.symm (c x)) ∈ d.source := by rw [c.left_inv hc]; exact mem_chart_source E _
  have info := coordinate_data hf x (f x) (c x) hc' hd'
  let J (z : M) := |(fderiv ℝ G (c z)).det|
  have cont : ContinuousAt J x := (ContinuousLinearMap.continuous_det.continuousAt.comp
    (info.1.self_of_nhds.continuousAt_fderiv (by simp))).abs.comp (c.continuousAt hc)
  have pos : 0 < J x := abs_pos.mpr ((coordinate_regular_iff hf x (f x) (c x) hc' hd').mp (by
    rwa [c.left_inv hc]))
  have nh : {w | J x/2 < J w} ∈ 𝓝 x := cont.eventually_const_lt (by linarith)
  exact ⟨_,nh,J x/2,by linarith,fun w hw => le_of_lt hw⟩

end SphereRegularValues

open Set Filter Metric ContinuousMap MeasureTheory
open SphereSmoothApprox SphereRegularValues
open scoped Manifold ContDiff Topology ContinuousMap

/-- Compactness of the homotopy sphere and surjectivity onto the standard sphere for maps
with a homotopy right inverse. The topological statement holds without any smoothness of the maps. -/
def H1 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 5)) M]
    [IsManifold (𝓡 5) ∞ M] [SimplyConnectedSpace M], M ≃ₕ S →
    CompactSpace M ∧ ∀ (f : C(M,S)) (q : C(S,M)),
      (f.comp q).Homotopic (ContinuousMap.id S) → Function.Surjective f

/-- Starting with a smooth equivalence that is a finite covering above its regular values,
construct a smooth map with a homotopy section and a countable dense sample of regular values
whose sheet Jacobians have a local positive lower bound in fixed charts. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 5)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold (𝓡 5) ∞ M] [SimplyConnectedSpace M] [CompactSpace M],
    ∀ e : M ≃ₕ S, ContMDiff (𝓡 5) (𝓡 5) ∞ e.toFun →
    let R := {y | ∀ x, e x=y → IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ e.toFun x}
    IsOpen R → Dense R → IsCoveringMapOn e.toFun R →
    (∀ y ∈ R, (e.toFun ⁻¹' {y}).Nonempty ∧ (e.toFun ⁻¹' {y}).Finite) →
    ∃ f : C(M,S), ContMDiff (𝓡 5) (𝓡 5) ∞ f ∧
    (∃ q : C(S,M), (f.comp q).Homotopic (ContinuousMap.id S)) ∧
    ∃ D : Set S, D.Countable ∧ Dense D ∧
      (∀ y ∈ D, ∀ x, f x=y → IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ f x) ∧
      ∀ x : M,
        let c := chartAt E x
        let d := chartAt E (f x)
        ∃ U ∈ 𝓝 x, ∃ δ : ℝ, 0<δ ∧ ∀ w ∈ U, w∈c.source → f w∈d.source → f w∈D →
          δ ≤ |(fderiv ℝ (d ∘ f ∘ c.symm) (c w)).det|

lemma covering_bijective_of_homotopy_right_inverse
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [PreconnectedSpace E]
    (p : C(E, B)) (hp : IsCoveringMap p) (q : C(B, E))
    (h : (p.comp q).Homotopic (ContinuousMap.id B)) : Function.Bijective p := by
  obtain ⟨F⟩ := h
  have hzero : ∀ b, F (0, b) = p (q b) := fun b => F.apply_zero b
  let lift := hp.liftHomotopy F.toContinuousMap q hzero
  let s : B → E := fun b => lift (1, b)
  have hs_cont : Continuous s := lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Function.RightInverse s p := fun b =>
    (congrFun (hp.liftHomotopy_lifts F.toContinuousMap q hzero) (1, b)).trans (F.apply_one b)
  have hs_left : Function.LeftInverse s p := by
    intro x
    have hcomp : (⇑p) ∘ (s ∘ p) = (⇑p) ∘ id := funext fun z => hs (p z)
    have hagree := hp.eq_of_comp_eq (hs_cont.comp p.continuous) continuous_id hcomp
      (s (p x)) (congrArg s (hs (p x)))
    exact congrFun hagree x
  exact ⟨hs_left.injective, hs.surjective⟩

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H3 := by
  intro h1 h2 M _ _ _ _ _ e
  let S := ↥(sphere (0 : EuclideanSpace ℝ (Fin 6)) 1)
  obtain ⟨hcompact,allonto⟩ := h1 M e
  let _ : CompactSpace M := hcompact
  obtain ⟨g,hg,H,_⟩ := relative_approx e.toFun (I := 𝓡 5) (K := ∅) (U := ∅) isClosed_empty
    mem_nhdsSet_empty contMDiffOn_empty (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  have rel : e.toFun.Homotopic g := (show e.toFun.HomotopicRel g ∅ from ⟨H⟩).homotopic
  let e' : M ≃ₕ S := {
    toFun := g
    invFun := e.invFun
    left_inv := ((Homotopic.refl e.invFun).comp rel.symm).trans e.left_inv
    right_inv := (rel.symm.comp (Homotopic.refl e.invFun)).trans e.right_inv }
  have og := allonto g e.invFun e'.right_inv
  obtain ⟨f,hf,⟨q,hq⟩,D,_,hdense,reg,gap⟩ := h2 M e' hg (regular_values_open hg.continuous)
    (regular_values_dense volume hg) (covering_regular_values hg.continuous) (fun y hy => by
      obtain ⟨x,hx⟩ := og y
      exact ⟨⟨x,hx⟩,finite_regular_fiber hg.continuous y hy⟩)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) := ⟨e (Classical.arbitrary M)⟩
  have hloc := regular_of_sample_gap hf (allonto f q hq) hdense reg gap
  have hcov : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hloc.isLocalHomeomorph
  exact ⟨hloc.diffeomorphOfBijective (covering_bijective_of_homotopy_right_inverse f hcov q hq)⟩

/-- A diffeomorphism yields the whole sampled condition, with any countable dense sample.
Thus the geometric residual is necessary as well as sufficient once H1 is supplied. -/
theorem target_implies_sample : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H3 → H2 := by
  intro htarget M _ _ _ _ _ _ e _ _ _ _ _ _
  let S := ↥(sphere (0 : EuclideanSpace ℝ (Fin 6)) 1)
  obtain ⟨v⟩ := htarget M e
  let f : C(M,S) := ⟨v,v.continuous⟩
  let q : C(S,M) := ⟨v.symm,v.symm.continuous⟩
  obtain ⟨D,hs,hd⟩ := TopologicalSpace.exists_countable_dense S
  have iq : f.comp q = ContinuousMap.id S := ContinuousMap.ext (fun y => v.apply_symm_apply y)
  refine ⟨f,v.contMDiff,⟨q,iq ▸ Homotopic.refl _⟩,D,hs,hd,fun _ _ x _ => v.isLocalDiffeomorph x,?_⟩
  intro x
  obtain ⟨U,hU,δ,hδ,test⟩ := gap_at_regular_point v.contMDiff x (v.isLocalDiffeomorph x)
  exact ⟨U,hU,δ,hδ,fun w hw _ _ _ => test w hw⟩

theorem classification_iff_sample (topology : H1) : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H3 ↔ H2 :=
  ⟨target_implies_sample,main topology⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H3_R1
