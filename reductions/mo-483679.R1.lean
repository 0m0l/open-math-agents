import OMAStatements.S_mo_483679

/-!
Reduction for mo-483679 (connectedness of the space of negatively curved metrics on a closed
3-manifold).

Curvature conditions are local median comparisons, as in the statement module: near `p` the
sectional curvature lies between `-(l p)²` and `-(κ p)²`. Sums over finite packings by small balls
replace integrals: the supremum of `∑ ρ x ^ 3 * u x` over packings is comparable with the integral
of `u` over the manifold.

* H1: for some exponent `q > 3/2`, every negatively curved metric is joined, through negatively
  curved metrics, to metrics of bounded volume whose curvature is as close to `-1` as we like in
  the integral `L^q` sense. This step carries the new content. No published proof is known.
* H2: on a fixed closed 3-manifold, a negatively curved metric of bounded volume whose curvature is
  sufficiently close to `-1` in the `L^q` sense, `q > 3/2`, is joined to a metric of constant
  curvature `-1`. Ingredients: volume comparison and compactness under integral curvature bounds
  (Petersen and Wei, Anderson, Yang), hyperbolic Dehn surgery with strict volume decrease
  (Thurston), short-time Ricci flow.
* H3: metrics of constant curvature `-1` are joined to each other (Gabai, Meyerhoff and
  N. Thurston; Gabai; Bamler and Kleiner).

The steps are stated for `M : Type`. The theorem `main` transports the result to `M : Type u`.
-/

open Bundle Manifold MeasureTheory
open scoped Bundle ContDiff Manifold

namespace OMA.R_mo_483679_R1

open OMA.S_mo_483679

universe u v

def H1 : Prop :=
  ∃ q : ℝ, 3 / 2 < q ∧
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (g : NegativeMetric (M := M)), ∃ V : ℝ, ∀ δ : ℝ, 0 < δ →
    ∃ h : NegativeMetric (M := M), Relation.ReflTransGen negativeSegment g h ∧
      let d : M → M → ℝ := riemannianDistance h.val
      ∃ κ l : M → ℝ,
        (∀ p : M, 0 < κ p ∧ κ p ≤ l p ∧ ∃ r : ℝ, 0 < r ∧
          ∀ x y : M, d p x < r → d p y < r →
            ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
              2 * Real.cosh (κ p * (d x y / 2)) * Real.cosh (κ p * d z m) ≤
                  Real.cosh (κ p * d z x) + Real.cosh (κ p * d z y) ∧
                Real.cosh (l p * d z x) + Real.cosh (l p * d z y) ≤
                  2 * Real.cosh (l p * (d x y / 2)) * Real.cosh (l p * d z m)) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ (s : Finset M) (ρ : M → ℝ),
          (∀ x ∈ s, 0 < ρ x ∧ ρ x < r) →
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ x + ρ y ≤ d x y) →
          ∑ x ∈ s, ρ x ^ 3 ≤ V ∧
            ∑ x ∈ s, ρ x ^ 3 * (|l x ^ 4 / κ x ^ 2 - 1| + |κ x ^ 2 - 1|) ^ q ≤ δ

def H2 : Prop :=
  ∀ q : ℝ, 3 / 2 < q →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] (V : ℝ),
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : NegativeMetric (M := M),
      (let d : M → M → ℝ := riemannianDistance g.val
      ∃ κ l : M → ℝ,
        (∀ p : M, 0 < κ p ∧ κ p ≤ l p ∧ ∃ r : ℝ, 0 < r ∧
          ∀ x y : M, d p x < r → d p y < r →
            ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
              2 * Real.cosh (κ p * (d x y / 2)) * Real.cosh (κ p * d z m) ≤
                  Real.cosh (κ p * d z x) + Real.cosh (κ p * d z y) ∧
                Real.cosh (l p * d z x) + Real.cosh (l p * d z y) ≤
                  2 * Real.cosh (l p * (d x y / 2)) * Real.cosh (l p * d z m)) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ (s : Finset M) (ρ : M → ℝ),
          (∀ x ∈ s, 0 < ρ x ∧ ρ x < r) →
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ x + ρ y ≤ d x y) →
          ∑ x ∈ s, ρ x ^ 3 ≤ V ∧
            ∑ x ∈ s, ρ x ^ 3 * (|l x ^ 4 / κ x ^ 2 - 1| + |κ x ^ 2 - 1|) ^ q ≤ δ) →
      ∃ h : NegativeMetric (M := M), Relation.ReflTransGen negativeSegment g h ∧
        let d : M → M → ℝ := riemannianDistance h.val
        ∀ p : M, ∃ r : ℝ, 0 < r ∧ ∀ x y : M, d p x < r → d p y < r →
          ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
            2 * Real.cosh (d x y / 2) * Real.cosh (d z m) = Real.cosh (d z x) + Real.cosh (d z y)

def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (g : Bool → NegativeMetric (M := M)),
    (∀ i : Bool, let d : M → M → ℝ := riemannianDistance (g i).val
      ∀ p : M, ∃ r : ℝ, 0 < r ∧ ∀ x y : M, d p x < r → d p y < r →
        ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
          2 * Real.cosh (d x y / 2) * Real.cosh (d z m) = Real.cosh (d z x) + Real.cosh (d z y)) →
    Relation.ReflTransGen negativeSegment (g false) (g true)

theorem negativeSegment_symm {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] {g h : NegativeMetric (M := M)} (H : negativeSegment g h) :
    negativeSegment h g := by
  intro t ht
  obtain ⟨k, hk⟩ := H (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨k, fun x v w ↦ by rw [hk x v w]; ring⟩

theorem chain_symm {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] {g h : NegativeMetric (M := M)}
    (H : Relation.ReflTransGen negativeSegment g h) :
    Relation.ReflTransGen negativeSegment h g := by
  induction H with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (negativeSegment_symm hbc) ih

theorem ext_symm_apply {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (x : A) (z : E) :
    h ((extChartAt (𝓡 3) x).symm z) = (extChartAt (𝓡 3) (h x)).symm z := by
  simp only [extChartAt, hc x, mfld_simps]
  simp

theorem ext_apply {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (x y : A) :
    extChartAt (𝓡 3) x y = extChartAt (𝓡 3) (h x) (h y) := by
  simp only [extChartAt, hc x, mfld_simps]
  simp

theorem ext_target {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (x : A) :
    (extChartAt (𝓡 3) x).target = (extChartAt (𝓡 3) (h x)).target := by
  simp only [extChartAt, hc x, mfld_simps]
  simp

theorem written_eq {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (x : A) :
    writtenInExtChartAt (𝓡 3) (𝓡 3) x h =ᶠ[nhdsWithin (extChartAt (𝓡 3) x x) (Set.range (𝓡 3))]
      id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 3) x] with z hz
  simp only [writtenInExtChartAt, Function.comp_apply, id]
  rw [ext_symm_apply h hc]
  exact (extChartAt (𝓡 3) (h x)).right_inv (by rwa [← ext_target h hc])

theorem hasMFDerivAt_homeo {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (x : A) :
    HasMFDerivAt (𝓡 3) (𝓡 3) h x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨h.continuous.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (written_eq h hc x) ?_
  simp only [writtenInExtChartAt, Function.comp_apply, id]
  rw [ext_symm_apply h hc, ext_apply h hc]
  exact (extChartAt (𝓡 3) (h x)).right_inv (mem_extChartAt_target (I := 𝓡 3) (h x))

theorem contMDiff_homeo {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x))) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ h := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨h.continuous.continuousAt, ?_⟩
  refine (contDiffWithinAt_id).congr_of_eventuallyEq (written_eq h hc x) ?_
  simp only [Function.comp_apply, id]
  rw [ext_symm_apply h hc, ext_apply h hc]
  exact (extChartAt (𝓡 3) (h x)).right_inv (mem_extChartAt_target (I := 𝓡 3) (h x))


theorem coordChange_eq {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (x y z : A) :
    fderivWithin ℝ (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm) (Set.range (𝓡 3))
        (extChartAt (𝓡 3) x z) =
      fderivWithin ℝ (extChartAt (𝓡 3) (h y) ∘ (extChartAt (𝓡 3) (h x)).symm)
        (Set.range (𝓡 3)) (extChartAt (𝓡 3) (h x) (h z)) := by
  have e1 : (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm : E → E) =
      extChartAt (𝓡 3) (h y) ∘ (extChartAt (𝓡 3) (h x)).symm := by
    funext w
    simp only [Function.comp_apply]
    rw [ext_apply h hc, ext_symm_apply h hc]
  rw [e1, ext_apply h hc]

theorem symm_triv_eq {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    {x₀ x : A} (hx : x ∈ (chartAt E x₀).source) (hx' : h x ∈ (chartAt E (h x₀)).source) (v : E) :
    ((trivializationAt E (TangentSpace (𝓡 3)) x₀).symmL ℝ x v : E) =
      ((trivializationAt E (TangentSpace (𝓡 3)) (h x₀)).symmL ℝ (h x) v : E) := by
  have e1 := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 3) hx
  have e2 := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 3) hx'
  have e3 := congrArg (fun L : E →L[ℝ] E ↦ L v) (coordChange_eq h hc x₀ x x)
  have e4 := congrArg (fun L : E →L[ℝ] E ↦ L v) e1
  have e5 := congrArg (fun L : E →L[ℝ] E ↦ L v) e2
  exact e4.trans (e3.trans e5.symm)

theorem coords_apply {A : Type u} [TopologicalSpace A] [ChartedSpace E A]
    [IsManifold (𝓡 3) ∞ A] {x₀ x : A} (hx : x ∈ (chartAt E x₀).source)
    (φ : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) (v w : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace (𝓡 3)) (E →L[ℝ] ℝ)
        (fun b : A ↦ TangentSpace (𝓡 3) b →L[ℝ] ℝ) x₀ x x₀ x φ v w =
      φ ((trivializationAt E (TangentSpace (𝓡 3)) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace (𝓡 3)) x₀).symmL ℝ x w) := by
  have hb : x ∈ (trivializationAt E (TangentSpace (𝓡 3)) x₀).baseSet := by simpa using hx
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _),
    Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]
  rfl

theorem pullback_contMDiff {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (g : SmoothMetric (M := B)) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : A ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : A ↦ TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ)
        x (g.inner (h x))) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hB := (contMDiffAt_hom_bundle _).1 (g.contMDiff (h x₀))
  have hB2 := hB.2.comp x₀ (contMDiff_homeo h hc x₀)
  refine hB2.congr_of_eventuallyEq ?_
  have hs : (chartAt E x₀).source ∈ nhds x₀ := chart_source_mem_nhds E x₀
  filter_upwards [hs] with x hx
  have hx' : h x ∈ (chartAt E (h x₀)).source := by
    rw [hc x₀] at hx
    exact hx
  ext v w
  have ev := symm_triv_eq h hc hx hx' v
  have ew := symm_triv_eq h hc hx hx' w
  have c1 := coords_apply hx (g.inner (h x)) v w
  have c2 := coords_apply hx' (g.inner (h x)) v w
  have c3 := congrArg₂ (fun a b : E ↦ (g.inner (h x) : E →L[ℝ] E →L[ℝ] ℝ) a b) ev ew
  exact c1.trans (c3.trans c2.symm)

theorem hc_symm {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x))) (y : B) :
    chartAt E y = h.symm.transOpenPartialHomeomorph (chartAt E (h.symm y)) := by
  rw [hc (h.symm y), h.apply_symm_apply]
  ext z
  · simp
  · simp
  · simp

theorem dist_unfold {A : Type u} [TopologicalSpace A] [ChartedSpace E A]
    [IsManifold (𝓡 3) ∞ A] (g : SmoothMetric (M := A)) (x y : A) :
    riemannianDistance g x y =
      (⨅ (γ : Path x y) (_ : ContMDiff (𝓡∂ 1) (𝓡 3) 1 γ), ∫⁻ t : unitInterval,
        ENNReal.ofReal (Real.sqrt (g.inner (γ t)
          (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))
          (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))))).toReal := by
  unfold riemannianDistance
  rw [riemannianEDist]
  let _ : RiemannianBundle (fun p : A ↦ TangentSpace (𝓡 3) p) := ⟨g.toRiemannianMetric⟩
  congr 1
  refine iInf_congr fun γ => iInf_congr fun _ => lintegral_congr fun t => ?_
  rw [← ofReal_norm, @norm_eq_sqrt_real_inner]
  rfl

theorem length_le {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (gA : SmoothMetric (M := A)) (gB : SmoothMetric (M := B))
    (hg : ∀ (x : A) (v w : E), (gA.inner x : E →L[ℝ] E →L[ℝ] ℝ) v w =
      (gB.inner (h x) : E →L[ℝ] E →L[ℝ] ℝ) v w) (x y : A) :
    (⨅ (γ : Path (h x) (h y)) (_ : ContMDiff (𝓡∂ 1) (𝓡 3) 1 γ), ∫⁻ t : unitInterval,
        ENNReal.ofReal (Real.sqrt (gB.inner (γ t)
          (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))
          (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))))) ≤
      ⨅ (γ : Path x y) (_ : ContMDiff (𝓡∂ 1) (𝓡 3) 1 γ), ∫⁻ t : unitInterval,
        ENNReal.ofReal (Real.sqrt (gA.inner (γ t)
          (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))
          (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t)))) := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  have hs : ContMDiff (𝓡∂ 1) (𝓡 3) 1 (γ.map h.continuous) :=
    ((contMDiff_homeo h hc).of_le (by norm_cast)).comp hγ
  refine iInf₂_le_of_le (γ.map h.continuous) hs (le_of_eq (lintegral_congr fun t ↦ ?_))
  have hd : HasMFDerivAt (𝓡∂ 1) (𝓡 3) (γ.map h.continuous) t
      ((ContinuousLinearMap.id ℝ E).comp (mfderiv (𝓡∂ 1) (𝓡 3) γ t)) :=
    (hasMFDerivAt_homeo h hc (γ t)).comp t ((hγ.mdifferentiable (by simp)) t).hasMFDerivAt
  have hd2 : (mfderiv (𝓡∂ 1) (𝓡 3) (γ.map h.continuous) t (1 : TangentSpace (𝓡∂ 1) t) : E) =
      (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t) : E) := by
    rw [hd.mfderiv]
    rfl
  have e1 := hg (γ t) (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))
    (mfderiv (𝓡∂ 1) (𝓡 3) γ t (1 : TangentSpace (𝓡∂ 1) t))
  have e2 := congrArg₂ (fun a b : E ↦ (gB.inner (h (γ t)) : E →L[ℝ] E →L[ℝ] ℝ) a b) hd2 hd2
  exact congrArg (fun s : ℝ ↦ ENNReal.ofReal (Real.sqrt s)) (e2.trans e1.symm)

theorem dist_transport {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (gA : SmoothMetric (M := A)) (gB : SmoothMetric (M := B))
    (hg : ∀ (x : A) (v w : E), (gA.inner x : E →L[ℝ] E →L[ℝ] ℝ) v w =
      (gB.inner (h x) : E →L[ℝ] E →L[ℝ] ℝ) v w) (x y : A) :
    riemannianDistance gA x y = riemannianDistance gB (h x) (h y) := by
  rw [dist_unfold, dist_unfold]
  congr 1
  refine le_antisymm ?_ (length_le h hc gA gB hg x y)
  have key := length_le h.symm (hc_symm h hc) gB gA (fun z v w ↦ by
    have := hg (h.symm z) v w
    rw [this, h.apply_symm_apply]) (h x) (h y)
  rw [h.symm_apply_apply, h.symm_apply_apply] at key
  exact key

theorem curvature_transport {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B) (gA : SmoothMetric (M := A)) (gB : SmoothMetric (M := B))
    (hd : ∀ x y : A, riemannianDistance gA x y = riemannianDistance gB (h x) (h y))
    (H : NegativeSectionalCurvature gB) : NegativeSectionalCurvature gA := by
  obtain ⟨a, ha, H⟩ := H
  refine ⟨a, ha, fun p ↦ ?_⟩
  obtain ⟨r, hr, H'⟩ := H (h p)
  refine ⟨r, hr, fun x y hx hy ↦ ?_⟩
  rw [hd] at hx hy
  obtain ⟨m, h1, h2, h3⟩ := H' (h x) (h y) hx hy
  refine ⟨h.symm m, ?_, ?_, fun z hz ↦ ?_⟩
  · simp only [hd, h.apply_symm_apply]
    exact h1
  · simp only [hd, h.apply_symm_apply]
    exact h2
  · rw [hd] at hz
    have := h3 (h z) hz
    simp only [hd, h.apply_symm_apply]
    exact this

theorem exists_pullback {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x))) :
    ∃ F : NegativeMetric (M := B) → NegativeMetric (M := A),
      ∀ (k : NegativeMetric (M := B)) (x : A) (v w : E),
        ((F k).val.inner x : E →L[ℝ] E →L[ℝ] ℝ) v w =
          (k.val.inner (h x) : E →L[ℝ] E →L[ℝ] ℝ) v w := by
  refine Classical.axiomOfChoice (r := fun (k : NegativeMetric (M := B))
    (l : NegativeMetric (M := A)) ↦ ∀ (x : A) (v w : E),
        (l.val.inner x : E →L[ℝ] E →L[ℝ] ℝ) v w =
          (k.val.inner (h x) : E →L[ℝ] E →L[ℝ] ℝ) v w) fun k ↦ ?_
  let gA : SmoothMetric (M := A) :=
    { inner := fun x ↦ k.val.inner (h x)
      symm := fun x v w ↦ k.val.symm (h x) v w
      pos := fun x v hv ↦ k.val.pos (h x) v hv
      isVonNBounded := fun x ↦ k.val.isVonNBounded (h x)
      contMDiff := pullback_contMDiff h hc k.val }
  exact ⟨⟨gA, curvature_transport h gA k.val
    (dist_transport h hc gA k.val fun _ _ _ ↦ rfl) k.property⟩, fun _ _ _ ↦ rfl⟩

theorem small_zero (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    Small.{0} M := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis M
  have hc : Countable b := hbc.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat b
  have key : Function.Injective (fun x : M ↦ {n : ℕ | ∃ s : b, f s = n ∧ x ∈ s.1}) := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, hU, hxU, hyU⟩ := t1Space_iff_exists_open.1 inferInstance hne
    obtain ⟨s, hs, hxs, hsU⟩ := hb.exists_subset_of_mem_open hxU hU
    have h1 : f ⟨s, hs⟩ ∈ {n : ℕ | ∃ s : b, f s = n ∧ x ∈ s.1} := ⟨⟨s, hs⟩, rfl, hxs⟩
    have h2 : f ⟨s, hs⟩ ∈ {n : ℕ | ∃ s : b, f s = n ∧ y ∈ s.1} := by
      have := congrArg (fun S : Set ℕ ↦ f ⟨s, hs⟩ ∈ S) hxy
      exact this.mp h1
    obtain ⟨s', hs', hys⟩ := h2
    rw [hf hs'] at hys
    exact hyU (hsU hys)
  exact small_of_injective key

theorem exists_model (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold (𝓡 3) ∞ N) (h : M ≃ₜ N),
      ∀ x : M, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)) := by
  have hs : Small.{0} M := small_zero M
  let N : Type := Shrink.{0} M
  let h : M ≃ₜ N := Shrink.homeomorph M
  let cN : ChartedSpace E N :=
    { atlas := (fun c ↦ h.symm.transOpenPartialHomeomorph c) '' atlas E M
      chartAt := fun y ↦ h.symm.transOpenPartialHomeomorph (chartAt E (h.symm y))
      mem_chart_source := fun y ↦ mem_chart_source E (h.symm y)
      chart_mem_atlas := fun y ↦ ⟨_, chart_mem_atlas E (h.symm y), rfl⟩ }
  have mN : IsManifold (𝓡 3) ∞ N := by
    refine { compatible := ?_ }
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    have e1 : (h.symm.transOpenPartialHomeomorph c).symm.trans
        (h.symm.transOpenPartialHomeomorph c') = c.symm.trans c' := by
      ext z
      · simp
      · simp
      · simp
    rw [e1]
    exact HasGroupoid.compatible hc hc'
  refine ⟨N, inferInstance, h.t2Space, h.symm.secondCountableTopology, h.compactSpace,
    h.surjective.connectedSpace h.continuous, cN, mN, h, fun x ↦ ?_⟩
  change chartAt E x = h.transOpenPartialHomeomorph
    (h.symm.transOpenPartialHomeomorph (chartAt E (h.symm (h x))))
  rw [h.symm_apply_apply]
  ext z
  · simp
  · simp
  · simp

theorem metric_ext {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] (a b : NegativeMetric (M := M))
    (hab : ∀ (x : M) (v w : E), (a.val.inner x : E →L[ℝ] E →L[ℝ] ℝ) v w =
      (b.val.inner x : E →L[ℝ] E →L[ℝ] ℝ) v w) : a = b := by
  apply Subtype.ext
  have hi : a.val.inner = b.val.inner := by
    funext x
    exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ hab x v w
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := a
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := b
  simp only at hi
  subst hi
  rfl

theorem chain_transport {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace E B] [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]
    (h : A ≃ₜ B)
    (hc : ∀ x : A, chartAt E x = h.transOpenPartialHomeomorph (chartAt E (h x)))
    (H : ∀ g k : NegativeMetric (M := B), Relation.ReflTransGen negativeSegment g k)
    (g k : NegativeMetric (M := A)) : Relation.ReflTransGen negativeSegment g k := by
  obtain ⟨F, hF⟩ := exists_pullback h hc
  obtain ⟨G, hG⟩ := exists_pullback h.symm (hc_symm h hc)
  have hFG : ∀ l : NegativeMetric (M := A), F (G l) = l := by
    intro l
    refine metric_ext _ _ fun x v w ↦ ?_
    rw [hF, hG, h.symm_apply_apply]
  have key : Relation.ReflTransGen negativeSegment (F (G g)) (F (G k)) :=
    (H (G g) (G k)).lift F (by
    intro a b hab t ht
    obtain ⟨m, hm⟩ := hab t ht
    refine ⟨F m, fun x v w ↦ ?_⟩
    have e1 := hF m x v w
    have e2 := hF a x v w
    have e3 := hF b x v w
    have e4 := hm (h x) v w
    exact e1.trans (e4.trans (by rw [← e2, ← e3])))
  rw [hFG, hFG] at key
  exact key

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_483679.main := by
  intro h1 h2 h3 M _ _ _ _ _ _ _ g h
  obtain ⟨N, _, _, _, _, _, _, _, e, he⟩ := exists_model M
  refine chain_transport e he (fun g h ↦ ?_) g h
  obtain ⟨q, hq, h1⟩ := h1
  have key : ∀ k : NegativeMetric (M := N), ∃ k' : NegativeMetric (M := N),
      Relation.ReflTransGen negativeSegment k k' ∧
        let d : N → N → ℝ := riemannianDistance k'.val
        ∀ p : N, ∃ r : ℝ, 0 < r ∧ ∀ x y : N, d p x < r → d p y < r →
          ∃ m : N, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : N, d p z < r →
            2 * Real.cosh (d x y / 2) * Real.cosh (d z m) =
              Real.cosh (d z x) + Real.cosh (d z y) := by
    intro k
    obtain ⟨V, hV⟩ := h1 N k
    obtain ⟨δ, hδ, hP⟩ := h2 q hq N V
    obtain ⟨k₁, hk₁, pk₁⟩ := hV δ hδ
    obtain ⟨k₂, hk₂, pk₂⟩ := hP k₁ pk₁
    exact ⟨k₂, hk₁.trans hk₂, pk₂⟩
  obtain ⟨g₂, hg₂, pg₂⟩ := key g
  obtain ⟨h₂, hh₂, ph₂⟩ := key h
  have hG := h3 N (fun i ↦ bif i then h₂ else g₂) (by
    intro i
    cases i
    · exact pg₂
    · exact ph₂)
  exact hg₂.trans (hG.trans (chain_symm hh₂))

end OMA.R_mo_483679_R1