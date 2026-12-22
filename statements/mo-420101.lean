import Mathlib

/-!
# A conjecture about homotopy S¹ × B³ manifolds

Source: https://mathoverflow.net/questions/420101 (asked by Daniel H. Hartman, 2022-04-10; CC BY-SA)
Credit: @chenyangsu, following @samuelmichelich (notes #1820320, #1927362, #1927588)

Conjecture: Let X⁴ be a compact smooth 4-manifold with boundary that is homotopy equivalent
to S¹ × B³ and satisfies:
1. Attaching a 4-dimensional 2-handle to X⁴ yields the standard closed 4-ball B⁴.
2. For some integer k > 1, the k-fold cyclic cover of X⁴ is diffeomorphic to the standard
   S¹ × B³.
Then X⁴ is diffeomorphic to the standard S¹ × B³.

Conventions and blueprint:
- Smooth 4-manifolds with boundary are Hausdorff, second-countable, compact C^∞ manifolds
  modeled on `EuclideanHalfSpace 4` (`𝓡∂ 4`).
- The standard S¹ × B³ is realized as `Circle × Metric.closedBall (0 : E 3) 1` for homotopy
  equivalence and as `{p : Circle × E 3 | ‖p.2‖ ≤ 1}` inside the boundaryless smooth
  4-manifold `Circle × E 3` for smooth diffeomorphism. A smooth topological embedding of a
  smooth 4-manifold with boundary into a boundaryless smooth 4-manifold whose manifold
  derivative is injective everywhere and whose image is a smooth codimension-0 submanifold
  with boundary `W` is equivalent (via Seeley extension and the inverse function theorem)
  to a smooth diffeomorphism onto `W` with its canonical induced smooth structure.
- Attaching a single 4-dimensional 2-handle to X⁴ to obtain the standard closed 4-ball B⁴
  is dual to carving out an open tubular neighborhood of a properly embedded smooth 2-disk
  (the co-core disk `{0} × D² ⊂ B⁴`) and smoothly rounding the corner where the tube wall
  meets `∂B⁴ = S³`. Here `IsProperDiskTube` specifies a smooth embedding `T : U → E 4` of an
  open neighborhood `U` of `D² × D²` satisfying `‖T p‖ ≤ 1 ↔ ‖p.2‖ ≤ 1`, and `roundingProfile`
  uses Mathlib's `expNegInvGlue` to round the corner cleanly inside the open collar
  `3 / 4 < ‖u‖² < 1` with strictly nonvanishing gradient along the zero level set.
- A smooth k-fold cyclic cover is a surjective smooth local diffeomorphism `p : Y → X` that
  is a topological covering map (`IsCoveringMap`) equipped with a smooth, free,
  fiber-transitive deck action of `ZMod k`. Because `Y` is diffeomorphic to the connected
  manifold `S¹ × B³` and `π₁(X) ≅ ℤ`, this uniquely characterizes the connected k-fold cyclic
  cover of `X`.
-/

namespace OMA.S_mo_420101

open Set
open scoped Manifold ContDiff

universe u

noncomputable section

/-- Real Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed unit `n`-ball in `E n`. -/
abbrev UnitBall (n : ℕ) : Set (E n) := Metric.closedBall (0 : E n) 1

/-- The standard topological product `S¹ × B³`. -/
abbrev StandardS1B3 := Circle × UnitBall 3

/-- The standard smooth codimension-0 submanifold with boundary `S¹ × B³` inside `Circle × ℝ³`. -/
def StandardS1B3Set : Set (Circle × E 3) :=
  {p | ‖p.2‖ ≤ 1}

/-- A smooth 4-manifold with boundary `X` is diffeomorphic to a smooth codimension-0 region
`W ⊆ ℝ⁴` when there is a smooth topological embedding `X → ℝ⁴` with injective differential
everywhere whose image equals `W`. -/
def DiffeomorphicToE4Region (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (W : Set (E 4)) : Prop :=
  ∃ e : X → E 4,
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ e ∧
    Topology.IsEmbedding e ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) e x)) ∧
    Set.range e = W

/-- A smooth 4-manifold with boundary `X` is diffeomorphic to the standard `S¹ × B³` when
there is a smooth topological embedding `X → Circle × ℝ³` with injective differential
everywhere whose image equals `S¹ × B³`. -/
def DiffeomorphicToStandardS1B3 (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] : Prop :=
  ∃ e : X → Circle × E 3,
    ContMDiff (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ e ∧
    Topology.IsEmbedding e ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) e x)) ∧
    Set.range e = StandardS1B3Set

/-- A smooth tubular neighborhood `T` of a properly embedded smooth 2-disk (the co-core disk
`{0} × D²`) inside the standard closed 4-ball `B⁴`. The equivalence `‖T p‖ ≤ 1 ↔ ‖p.2‖ ≤ 1`
on the open neighborhood `U ⊇ D² × D²` ensures that the tube meets `∂B⁴ = S³` transversely
precisely along `D² × ∂D²`. -/
def IsProperDiskTube (U : Set (E 2 × E 2)) (T : E 2 × E 2 → E 4) : Prop :=
  IsOpen U ∧
  (UnitBall 2 ×ˢ UnitBall 2) ⊆ U ∧
  ContDiffOn ℝ ∞ T U ∧
  Set.InjOn T U ∧
  (∀ p ∈ U, Function.Injective (fderiv ℝ T p)) ∧
  (∀ p ∈ U, ‖T p‖ ≤ 1 ↔ ‖p.2‖ ≤ 1)

/-- Smooth corner-rounding function in tube coordinates `(u, v) ∈ ℝ² × ℝ²`.
For `‖u‖² ≥ 3 / 4` the first term vanishes identically, so `roundingProfile (u, v) ≤ 0`
reduces to `‖v‖ ≤ 1` (matching `B⁴` smoothly across the outer collar of the tube).
For `‖v‖² ≤ 1 / 2` the second term vanishes identically, giving the straight tube wall
`‖u‖ ≥ 1 / 2`. Along the entire zero level set the gradient is strictly nonzero. -/
def roundingProfile (p : E 2 × E 2) : ℝ :=
  expNegInvGlue (3 / 4 - ‖p.1‖ ^ 2) +
    expNegInvGlue (‖p.2‖ ^ 2 - 1 / 2) -
    expNegInvGlue (1 / 2)

/-- The smoothly rounded exterior of the open tubular neighborhood of the co-core 2-disk in
the standard closed 4-ball `B⁴`. -/
def roundedExterior (T : E 2 × E 2 → E 4) : Set (E 4) :=
  {x : E 4 | ‖x‖ ≤ 1 ∧
    ∀ p ∈ UnitBall 2 ×ˢ UnitBall 2, T p = x → roundingProfile p ≤ 0}

/-- Attaching a single 4-dimensional 2-handle to `X` produces the standard closed 4-ball `B⁴`,
expressed dually as `X` being diffeomorphic to the smoothly rounded exterior of a proper
smooth 2-disk tube in `B⁴`. -/
def BecomesB4AfterTwoHandle (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] : Prop :=
  ∃ (U : Set (E 2 × E 2)) (T : E 2 × E 2 → E 4),
    IsProperDiskTube U T ∧
    DiffeomorphicToE4Region X (roundedExterior T)

/-- A smooth local diffeomorphism between smooth 4-manifolds with boundary: `p` is smooth
and admits a smooth local inverse around every point of its domain. -/
def IsSmoothLocalDiffeomorph {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) Y] [ChartedSpace (EuclideanHalfSpace 4) X]
    (p : Y → X) : Prop :=
  ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ p ∧
  ∀ y : Y, ∃ (U : Set Y) (V : Set X) (q : X → Y),
    IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ p y ∈ V ∧
    Set.MapsTo p U V ∧ Set.MapsTo q V U ∧
    Set.LeftInvOn q p U ∧ Set.RightInvOn q p V ∧
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ q V

/-- A smooth `k`-fold cyclic covering map `p : Y → X`: a surjective smooth local
diffeomorphism that is a topological covering map equipped with a smooth, free,
fiber-transitive deck action of `ZMod k`. -/
def IsSmoothCyclicCover (k : ℕ) {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) Y] [ChartedSpace (EuclideanHalfSpace 4) X]
    (p : Y → X) : Prop :=
  IsCoveringMap p ∧
  Function.Surjective p ∧
  IsSmoothLocalDiffeomorph p ∧
  ∃ act : ZMod k → Y → Y,
    (∀ y, act 0 y = y) ∧
    (∀ a b y, act (a + b) y = act a (act b y)) ∧
    (∀ a, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (act a)) ∧
    (∀ a y, p (act a y) = p y) ∧
    (∀ a y, act a y = y → a = 0) ∧
    (∀ y₁ y₂, p y₁ = p y₂ → ∃ a : ZMod k, act a y₁ = y₂)

/-- `X` admits, for some integer `k > 1`, a smooth `k`-fold cyclic covering whose total space
is diffeomorphic to the standard `S¹ × B³`. -/
def HasStandardCyclicCover (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] : Prop :=
  ∃ (k : ℕ), 1 < k ∧
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : SecondCountableTopology Y) (_ : CompactSpace Y)
      (_ : ChartedSpace (EuclideanHalfSpace 4) Y) (_ : IsManifold (𝓡∂ 4) ∞ Y)
      (p : Y → X),
      DiffeomorphicToStandardS1B3 Y ∧ IsSmoothCyclicCover k p

/-- MathOverflow 420101 (Daniel H. Hartman): every compact smooth 4-manifold with boundary
that is homotopy equivalent to `S¹ × B³`, becomes diffeomorphic to the standard 4-ball `B⁴`
after attaching a 4-dimensional 2-handle, and admits a smooth `k`-fold cyclic cover
(for some `k > 1`) diffeomorphic to the standard `S¹ × B³`, is itself diffeomorphic to
the standard `S¹ × B³`. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
      [IsManifold (𝓡∂ 4) ∞ X],
      Nonempty (ContinuousMap.HomotopyEquiv X StandardS1B3) →
      BecomesB4AfterTwoHandle X →
      HasStandardCyclicCover X →
      DiffeomorphicToStandardS1B3 X := by
  sorry

end

end OMA.S_mo_420101
