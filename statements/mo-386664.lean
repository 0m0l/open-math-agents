import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Infinitely many algebraic fibers implies density

Source: https://mathoverflow.net/questions/386664

Let `φ : X → B^n` be a proper holomorphic submersion where `B^n` is the `n`-dimensional complex
unit ball. If there are infinitely many points `p ∈ B^n` such that `φ⁻¹(p)` is algebraic, are they
dense in `B^n`?
-/

open AlgebraicGeometry CategoryTheory ContDiff Manifold TopologicalSpace

universe u

namespace OMA.S_mo_386664

/-- The `k`-dimensional complex Euclidean space `ℂ^k`. -/
abbrev ComplexSpace (k : ℕ) : Type :=
  EuclideanSpace ℂ (Fin k)

/-- The canonical trivial complex boundaryless model on `ℂ^k`. -/
noncomputable abbrev complexModel (k : ℕ) :
    ModelWithCorners ℂ (ComplexSpace k) (ComplexSpace k) :=
  modelWithCornersSelf ℂ (ComplexSpace k)

/-- The `n`-dimensional open complex unit ball `B^n ⊂ ℂ^n`. -/
def ComplexUnitBall (n : ℕ) : Opens (ComplexSpace n) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- A map `φ : X → B^n` from a complex manifold `X` to the open complex unit ball `B^n` is a
proper holomorphic submersion if it is proper, holomorphic (`ContMDiff` of class `ω` over `ℂ`),
and has surjective complex differential at every point. -/
def IsProperHolomorphicSubmersion {n m : ℕ}
    {X : Type u} [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
    (φ : X → ComplexUnitBall n) : Prop :=
  IsProperMap φ ∧
    ContMDiff (complexModel m) (complexModel n) ω φ ∧
    ∀ x : X, Function.Surjective (mfderiv (complexModel m) (complexModel n) φ x)

/-- The base scheme `Spec ℂ` in universe `u`. -/
noncomputable def baseSpec : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

/-- The unique point of `Spec ℂ`. -/
noncomputable def basePoint : baseSpec.{u} :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ULift.{u} ℂ))

/-- A `ℂ`-valued point of a `ℂ`-scheme `π : Y ⟶ Spec ℂ`. -/
def ComplexPoint {Y : Scheme.{u}} (π : Y ⟶ baseSpec.{u}) : Type u :=
  {y : baseSpec.{u} ⟶ Y // y ≫ π = 𝟙 baseSpec.{u}}

/-- The underlying scheme point of a `ℂ`-valued point of `Y`. -/
noncomputable def pointOf {Y : Scheme.{u}} {π : Y ⟶ baseSpec.{u}} (y : ComplexPoint π) : Y :=
  y.1.base basePoint.{u}

/-- Evaluation of a regular function `f ∈ Γ(Y, U)` at a `ℂ`-valued point `y` (returning `0` outside
`U`). -/
noncomputable def evalRegular {Y : Scheme.{u}} {π : Y ⟶ baseSpec.{u}}
    (U : Y.Opens) (f : Γ(Y, U)) (y : ComplexPoint π) : ℂ :=
  open Classical in
  if h : pointOf y ∈ U then
    ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).hom
      ((baseSpec.{u}.presheaf.map
        (homOfLE (x := (⊤ : baseSpec.{u}.Opens)) (y := y.1 ⁻¹ᵁ U)
          (fun z _ =>
            (show z = basePoint.{u} from
              PrimeSpectrum.ext ((Submodule.eq_bot_iff z.asIdeal).mpr fun a ha =>
                Classical.byContradiction fun hne =>
                  z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal ha
                    ⟨⟨a, ⟨a.down⁻¹⟩,
                      ULift.ext _ _ (mul_inv_cancel₀ fun h0 => hne (ULift.ext _ _ h0)),
                      ULift.ext _ _ (inv_mul_cancel₀ fun h0 => hne (ULift.ext _ _ h0))⟩,
                      rfl⟩))).symm ▸ h)).op)
        (y.1.app U f))).down
  else 0

/-- A `d`-dimensional complex manifold `M` is the complex analytification of a smooth `ℂ`-scheme
`π : Y ⟶ Spec ℂ` if there is a bijection `α : M ≃ Y(ℂ)` such that Zariski-open subsets pull back
to open sets on which every regular function is holomorphic, and around every point of `M` there
are `d` local regular functions whose complex differential is bijective. -/
def IsComplexAnalytification (d : ℕ)
    (M : Type u) [TopologicalSpace M] [ChartedSpace (ComplexSpace d) M]
    {Y : Scheme.{u}} (π : Y ⟶ baseSpec.{u}) : Prop :=
  ∃ α : M ≃ ComplexPoint π,
    (∀ U : Y.Opens,
      IsOpen {x : M | pointOf (α x) ∈ U} ∧
      ∀ f : Γ(Y, U),
        ContMDiffOn (complexModel d) 𝓘(ℂ, ℂ) ω
          (fun x => evalRegular U f (α x)) {x : M | pointOf (α x) ∈ U}) ∧
    ∀ x : M, ∃ U : Y.Opens, pointOf (α x) ∈ U ∧
      ∃ coords : Fin d → Γ(Y, U),
        Function.Bijective
          (mfderiv (complexModel d) (complexModel d)
            (fun z => WithLp.toLp 2 (fun i => evalRegular U (coords i) (α z))) x)

/-- A `d`-dimensional complex manifold `M` is biholomorphic to the complex submanifold fiber
`φ⁻¹(p) ⊂ X` if there is a bijection `e : M ≃ {x : X // φ x = p}` whose inclusion into `X` is
holomorphic and locally admits a holomorphic retraction from open neighborhoods in `X`. -/
def IsBiholomorphicToFiber {n : ℕ} (m d : ℕ)
    {X : Type u} [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
    (φ : X → ComplexUnitBall n) (p : ComplexUnitBall n)
    (M : Type u) [TopologicalSpace M] [ChartedSpace (ComplexSpace d) M] : Prop :=
  ∃ e : M ≃ {x : X // φ x = p},
    ContMDiff (complexModel d) (complexModel m) ω (fun z => (e z).1) ∧
    ∀ x : {x : X // φ x = p}, ∃ U : Set X, IsOpen U ∧ x.1 ∈ U ∧
      ∃ r : X → M, ContMDiffOn (complexModel m) (complexModel d) ω r U ∧
        ∀ y : {x : X // φ x = p}, y.1 ∈ U → r y.1 = e.symm y

/-- The fiber `φ⁻¹(p)` is algebraic if, as a complex manifold, it is the analytification of a
smooth proper (complete) algebraic variety over `ℂ`. -/
def IsAlgebraicFiber {n : ℕ} (m : ℕ)
    {X : Type u} [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
    (φ : X → ComplexUnitBall n) (p : ComplexUnitBall n) : Prop :=
  ∃ (d : ℕ) (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : SecondCountableTopology M) (_ : ChartedSpace (ComplexSpace d) M)
    (_ : IsManifold (complexModel d) ω M),
    IsBiholomorphicToFiber m d φ p M ∧
    ∃ (Y : Scheme.{u}) (π : Y ⟶ baseSpec.{u}),
      IsProper π ∧ Smooth π ∧ IsComplexAnalytification d M π

theorem main :
    ∀ (n m : ℕ), 0 < n →
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (ComplexSpace m) X] [IsManifold (complexModel m) ω X] [ConnectedSpace X]
        (φ : X → ComplexUnitBall n),
        IsProperHolomorphicSubmersion (m := m) φ →
        {p : ComplexUnitBall n | IsAlgebraicFiber m φ p}.Infinite →
        Dense {p : ComplexUnitBall n | IsAlgebraicFiber m φ p} := by
  sorry

end OMA.S_mo_386664
