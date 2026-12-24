import Mathlib

/-!
# Kernel of the generalized Radon transform

Source: https://mathoverflow.net/questions/202527

Let `X`, `Y`, `Z` be compact smooth manifolds with `dim X > dim Y`, let `p : Z → X` and
`q : Z → Y` be smooth maps (with `q` a submersion), and let `m` be a smooth density on `Z`.
Consider the generalized Radon transform `R : C^∞(X) → M^{-∞}(Y)` given by
`R(φ) = q_* (m · p^* φ)`. The question asks whether `dim X > dim Y` implies that `ker(R)`
is nontrivial and in fact infinite dimensional.
-/

namespace OMA.S_mo_202527

open scoped Manifold ContDiff
open MeasureTheory

/-- A finite Borel measure `m` on a boundaryless smooth manifold `M` is a smooth positive
density if around every point of `M` there is a smooth chart in the maximal atlas under which
`m` has a strictly positive `C^∞` density with respect to a Haar measure on the model space. -/
def IsSmoothPositiveDensity
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] (m : Measure M) : Prop :=
  IsFiniteMeasure m ∧
    ∃ (μE : Measure E), μE.IsAddHaarMeasure ∧
      ∀ z : M, ∃ (e : OpenPartialHomeomorph M H),
        z ∈ e.source ∧ e ∈ IsManifold.maximalAtlas I ∞ M ∧
        ∃ ρ : E → ℝ,
          ContDiffOn ℝ ∞ ρ (e.extend I).target ∧
          (∀ x ∈ (e.extend I).target, 0 < ρ x) ∧
          Measure.map (e.extend I) (m.restrict e.source) =
            (μE.restrict (e.extend I).target).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- Membership of a smooth function `φ : X → ℝ` in the kernel of the generalized Radon
transform `R(φ) = q_* (m · p^* φ) ∈ M^{-∞}(Y)`, tested against all smooth functions on `Y`. -/
def InRadonKernel
    {EX HX X EY HY Y Z : Type}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
    [TopologicalSpace X] [ChartedSpace HX X]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] (IY : ModelWithCorners ℝ EY HY)
    [TopologicalSpace Y] [ChartedSpace HY Y]
    [MeasurableSpace Z]
    (p : Z → X) (q : Z → Y) (m : Measure Z) (φ : X → ℝ) : Prop :=
  CMDiff ∞ φ ∧
    ∀ ψ : Y → ℝ, CMDiff ∞ ψ → ∫ z : Z, φ (p z) * ψ (q z) ∂m = 0

/-- The real vector space of smooth functions in the kernel of the generalized Radon transform. -/
def radonKernelSubmodule
    {EX HX X EY HY Y EZ HZ Z : Type}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
    [TopologicalSpace X] [CompactSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] (IY : ModelWithCorners ℝ EY HY)
    [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ)
    [TopologicalSpace Z] [CompactSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (p : Z → X) (hp : Continuous p)
    (q : Z → Y) (hq : Continuous q)
    (m : Measure Z) (hm : IsFiniteMeasure m) : Submodule ℝ (X → ℝ) where
  carrier := { φ : X → ℝ | InRadonKernel IX IY p q m φ }
  zero_mem' := by
    refine ⟨contMDiff_const, fun ψ _ => ?_⟩
    simp
  add_mem' := by
    rintro φ₁ φ₂ ⟨hφ₁, hk₁⟩ ⟨hφ₂, hk₂⟩
    refine ⟨hφ₁.add hφ₂, fun ψ hψ => ?_⟩
    have hcont₁ : Continuous (fun z : Z => φ₁ (p z) * ψ (q z)) :=
      ((hφ₁.continuous).comp hp).mul ((hψ.continuous).comp hq)
    have hcont₂ : Continuous (fun z : Z => φ₂ (p z) * ψ (q z)) :=
      ((hφ₂.continuous).comp hp).mul ((hψ.continuous).comp hq)
    have hint₁ : Integrable (fun z : Z => φ₁ (p z) * ψ (q z)) m :=
      hcont₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint₂ : Integrable (fun z : Z => φ₂ (p z) * ψ (q z)) m :=
      hcont₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hadd :
        (fun z : Z => (φ₁ + φ₂) (p z) * ψ (q z)) =
          (fun z : Z => φ₁ (p z) * ψ (q z) + φ₂ (p z) * ψ (q z)) := by
      ext z; simp [add_mul]
    rw [hadd, integral_add hint₁ hint₂, hk₁ ψ hψ, hk₂ ψ hψ, add_zero]
  smul_mem' := by
    rintro c φ ⟨hφ, hk⟩
    have hmul : CMDiff ∞ (fun x : X => c • φ x) :=
      (contMDiff_const : CMDiff ∞ (fun _ : X => c)).mul hφ
    refine ⟨hmul, fun ψ hψ => ?_⟩
    have hsmul :
        (fun z : Z => (c • φ) (p z) * ψ (q z)) =
          (fun z : Z => c * (φ (p z) * ψ (q z))) := by
      ext z; simp [smul_eq_mul, mul_assoc]
    rw [hsmul, integral_const_mul, hk ψ hψ, mul_zero]

/-- Does `dim X > dim Y` imply that the kernel of `R(φ) = q_* (m · p^* φ)` is nontrivial and
infinite dimensional for compact smooth manifolds `X, Y, Z`, smooth submersions `p, q`, and a
smooth positive density `m` on `Z`? -/
theorem main :
    ∀ {EX HX X EY HY Y EZ HZ Z : Type}
      [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
      [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
      [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
      [ChartedSpace HX X] [IsManifold IX ∞ X]
      [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
      [TopologicalSpace HY] (IY : ModelWithCorners ℝ EY HY) [IY.Boundaryless]
      [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [Nonempty Y]
      [ChartedSpace HY Y] [IsManifold IY ∞ Y]
      [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
      [MeasurableSpace EZ] [BorelSpace EZ]
      [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ) [IZ.Boundaryless]
      [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] [Nonempty Z]
      [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
      [MeasurableSpace Z] [BorelSpace Z]
      (p : Z → X) (q : Z → Y) (m : Measure Z),
      Module.finrank ℝ EX > Module.finrank ℝ EY →
      0 < Module.finrank ℝ EY →
      (hp : Manifold.IsSubmersion IZ IX ∞ p) → Function.Surjective p →
      (hq : Manifold.IsSubmersion IZ IY ∞ q) → Function.Surjective q →
      (hm : IsSmoothPositiveDensity IZ m) →
        (∃ φ : X → ℝ, InRadonKernel IX IY p q m φ ∧ φ ≠ 0) ∧
        ¬ FiniteDimensional ℝ
          (radonKernelSubmodule IX IY IZ p hp.contMDiff.continuous q hq.contMDiff.continuous m
            hm.1) := by
  sorry

end OMA.S_mo_202527
