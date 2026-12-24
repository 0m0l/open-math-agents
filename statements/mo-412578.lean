import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A foliation with prescribed graph of foliation

Source: https://mathoverflow.net/questions/412578

Given a smooth one-dimensional foliation `F` of a smooth surface `M`, Winkelnkemper's graph
(holonomy groupoid) of `F` is the quotient of leafwise curves in `M` identifying two curves
with the same endpoints whenever they induce the same transverse holonomy germ, endowed with
its canonical (not necessarily Hausdorff) smooth 3-manifold structure obtained from pairs of
distinguished foliation charts and holonomy transport.

For a smooth 3-manifold `X` and a closed subset `K ⊆ X`, doubling `X` along `K` takes the
quotient of `X × Fin 2` identifying `(x, 0)` with `(x, 1)` for every `x ∉ K`, with its
canonical non-Hausdorff smooth 3-manifold structure in which both sheet inclusions are smooth
open embeddings. The question considers three non-Hausdorff 3-manifolds:
1. `S³` with two north poles (`X = S³`, `K = {(0, 0, 0, 1)}`);
2. `S³` with two equators (`X = S³`, `K = {x ∈ S³ | x₃ = 0}`);
3. `ℝ³` with two origins (`X = ℝ³`, `K = {0}`);

and asks whether there exists a smooth one-dimensional foliation of a smooth surface whose
graph (holonomy groupoid) is smoothly diffeomorphic to one of them.
-/

namespace OMA.S_mo_412578

open scoped ContDiff Manifold Topology

/-- Euclidean model space `ℝ²`. -/
abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean model space `ℝ³`. -/
abbrev Euc3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean ambient space `ℝ⁴`. -/
abbrev Euc4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard unit 3-sphere `S³ ⊂ ℝ⁴`. -/
abbrev Sphere3 : Type := Metric.sphere (0 : Euc4) 1

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
noncomputable def vec2 (a b : ℝ) : Euc2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (Fin.cons a (Fin.cons b finZeroElim))

/-- The open square `(-1, 1) × (-1, 1)` in `ℝ²`, target of distinguished foliation charts. -/
def openSquare : Set Euc2 :=
  {v | v 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Set.Ioo (-1 : ℝ) 1}

/-- The plaque `{x ∈ φ.source | (φ x)₁ = t}` of a distinguished foliation chart `φ`. -/
def plaque {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M Euc2) (t : ℝ) : Set M :=
  {x ∈ φ.source | (φ x) 1 = t}

/-- A smooth (`C^∞`) one-dimensional foliation of a smooth surface `M`, specified by a
covering family of smooth distinguished charts onto `(-1, 1)²` whose overlaps preserve plaques
(coordinate `0` is tangential to the leaves and coordinate `1` is transverse). -/
structure SmoothOneFoliation (M : Type*)
    [TopologicalSpace M] [ChartedSpace Euc2 M] : Type _ where
  charts : Set (OpenPartialHomeomorph M Euc2)
  target_eq : ∀ φ ∈ charts, φ.target = openSquare
  smooth_toFun : ∀ φ ∈ charts, ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ φ.source
  smooth_invFun : ∀ φ ∈ charts, ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ.symm φ.target
  covers : ∀ x : M, ∃ φ ∈ charts, x ∈ φ.source
  plaque_compat : ∀ φ ∈ charts, ∀ ψ ∈ charts, ∀ v ∈ φ.target,
    φ.symm v ∈ ψ.source →
      ∀ᶠ u in 𝓝 v, u 1 = v 1 → (ψ (φ.symm u)) 1 = (ψ (φ.symm v)) 1

/-- A curve `α : ℝ → M` parameterized on `[0, 1]` is a leafwise curve of `F` if it is
continuous on `[0, 1]` and locally remains in a single plaque of every foliation chart. -/
def IsLeafCurve {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : ℝ → M) : Prop :=
  ContinuousOn α (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ F.charts, α s ∈ φ.source →
      ∀ᶠ u in 𝓝[Set.Icc 0 1] s, α u ∈ φ.source ∧ (φ (α u)) 1 = (φ (α s)) 1

/-- The type of leafwise curves of `F` parameterized on `[0, 1]`. -/
def LeafCurve {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) : Type _ :=
  {α : ℝ → M // IsLeafCurve F α}

/-- A holonomy transport tube for a leafwise curve `α` from a distinguished chart `φ` around
`α 0` to a distinguished chart `ψ` around `α 1`, realizing the transverse holonomy map `h` on
`((φ (α 0))₁ - ε, (φ (α 0))₁ + ε)`. -/
def IsHolonomyTube {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : ℝ → M) (φ ψ : OpenPartialHomeomorph M Euc2)
    (ε : ℝ) (H : ℝ → ℝ → M) (h : ℝ → ℝ) : Prop :=
  let t₀ := (φ (α 0)) 1
  let J := Set.Ioo (t₀ - ε) (t₀ + ε)
  0 < ε ∧ J ⊆ Set.Ioo (-1 : ℝ) 1 ∧ Set.MapsTo h J (Set.Ioo (-1 : ℝ) 1) ∧
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ J) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H s t₀ = α s) ∧
    (∀ t ∈ J, IsLeafCurve F (fun s => H s t)) ∧
    (∀ t ∈ J, H 0 t ∈ plaque φ t) ∧
    (∀ t ∈ J, H 1 t ∈ plaque ψ (h t))

/-- Winkelnkemper's holonomy equivalence relation on leafwise curves: `α` and `β` share initial
and terminal points and induce the same transverse holonomy germ between distinguished charts at
their endpoints (equivalently, `α * β⁻¹` has identity holonomy germ). -/
def SameHolonomy {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α β : LeafCurve F) : Prop :=
  α.1 0 = β.1 0 ∧ α.1 1 = β.1 1 ∧
    ∃ φ ∈ F.charts, ∃ ψ ∈ F.charts,
      α.1 0 ∈ φ.source ∧ α.1 1 ∈ ψ.source ∧
      ∃ (ε₁ ε₂ : ℝ) (H₁ H₂ : ℝ → ℝ → M) (h₁ h₂ : ℝ → ℝ),
        IsHolonomyTube F α.1 φ ψ ε₁ H₁ h₁ ∧
        IsHolonomyTube F β.1 φ ψ ε₂ H₂ h₂ ∧
        h₁ =ᶠ[𝓝 ((φ (α.1 0)) 1)] h₂

/-- The underlying type of Winkelnkemper's graph (holonomy groupoid) of `F`. -/
def HolonomyGroupoid {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) : Type _ :=
  Quot (SameHolonomy F)

/-- Open coordinate box `(-1, 1) × (-1, 1) × (t₀ - ε, t₀ + ε)` in `ℝ³` for a Winkelnkemper
chart of the holonomy groupoid. -/
def chartBox (t₀ ε : ℝ) : Set Euc3 :=
  {v | v 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
    v 2 ∈ Set.Ioo (t₀ - ε) (t₀ + ε)}

/-- The leafwise curve attached to `v = (a, b, t)` by a holonomy tube `(H, h)` from `φ` to `ψ`,
concatenating the plaque segment in `φ` from `(a, t)` to `H 0 t`, the lifted curve `H · t`, and
the plaque segment in `ψ` from `H 1 t` to `(b, h t)`. -/
noncomputable def tubeCurve {M : Type*} [TopologicalSpace M]
    (φ ψ : OpenPartialHomeomorph M Euc2)
    (H : ℝ → ℝ → M) (h : ℝ → ℝ) (v : Euc3) (s : ℝ) : M :=
  if s ≤ (1 : ℝ) / 3 then
    φ.symm (vec2 ((1 - 3 * s) * v 0 + 3 * s * (φ (H 0 (v 2))) 0) (v 2))
  else if s ≤ (2 : ℝ) / 3 then
    H (3 * s - 1) (v 2)
  else
    ψ.symm (vec2 ((3 - 3 * s) * (ψ (H 1 (v 2))) 0 + (3 * s - 2) * v 1) (h (v 2)))

/-- A map `f : X → Y` between 3-manifolds restricts on an open set `U ⊆ X` to a `C^∞`
diffeomorphism onto an open subset of `Y`. -/
def IsSmoothOpenEmbeddingOn {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace Euc3 X]
    [TopologicalSpace Y] [ChartedSpace Euc3 Y]
    (f : X → Y) (U : Set X) : Prop :=
  IsOpen U ∧ Set.InjOn f U ∧ (∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧
    ∃ g : Y → X, ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (f '' U) ∧ ∀ x ∈ U, g (f x) = x

/-- A smooth 3-manifold structure on `HolonomyGroupoid F` is the Winkelnkemper manifold
structure if every coordinate parameterization induced by a holonomy tube between distinguished
charts is a `C^∞` open embedding on its coordinate box. -/
def IsWinkelnkemperStructure {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)]
    [ChartedSpace Euc3 (HolonomyGroupoid F)] : Prop :=
  ∀ (α : LeafCurve F), ∀ φ ∈ F.charts, ∀ ψ ∈ F.charts,
    α.1 0 ∈ φ.source → α.1 1 ∈ ψ.source →
    ∀ (ε : ℝ) (H : ℝ → ℝ → M) (h : ℝ → ℝ),
      IsHolonomyTube F α.1 φ ψ ε H h →
      ∃ w : Euc3 → HolonomyGroupoid F,
        (∀ v ∈ chartBox ((φ (α.1 0)) 1) ε, ∀ γ : LeafCurve F,
          γ.1 = tubeCurve φ ψ H h v → w v = Quot.mk (SameHolonomy F) γ) ∧
        IsSmoothOpenEmbeddingOn w (chartBox ((φ (α.1 0)) 1) ε)

/-- Equivalence relation on `X × Fin 2` identifying `(x, 0)` and `(x, 1)` for all `x ∉ K`. -/
def DoubleRel (X : Type*) (K : Set X) (p q : X × Fin 2) : Prop :=
  p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∉ K)

/-- The manifold obtained by taking two copies of `X` and identifying every point outside `K`
with its counterpart in the other copy. -/
def DoubledManifold (X : Type*) (K : Set X) : Type _ :=
  Quot (DoubleRel X K)

/-- The two canonical sheet inclusions `X → DoubledManifold X K`. -/
def doubleIncl (X : Type*) (K : Set X) (i : Fin 2) (x : X) : DoubledManifold X K :=
  Quot.mk (DoubleRel X K) (x, i)

/-- A smooth 3-manifold structure on `DoubledManifold X K` is the canonical doubled smooth
structure if both sheet inclusions are `C^∞` open embeddings. -/
def IsDoubledStructure (X : Type*) [TopologicalSpace X] [ChartedSpace Euc3 X] (K : Set X)
    [TopologicalSpace (DoubledManifold X K)]
    [ChartedSpace Euc3 (DoubledManifold X K)] : Prop :=
  ∀ i : Fin 2, IsSmoothOpenEmbeddingOn (doubleIncl X K i) Set.univ

/-- `G` is `C^∞` diffeomorphic to the non-Hausdorff 3-manifold obtained by doubling `X`
along `K`. -/
def IsDiffeomorphicToDouble (G : Type*) [TopologicalSpace G] [ChartedSpace Euc3 G]
    (X : Type*) [TopologicalSpace X] [ChartedSpace Euc3 X] (K : Set X) : Prop :=
  ∃ (_ : TopologicalSpace (DoubledManifold X K)),
    ∃ (_ : ChartedSpace Euc3 (DoubledManifold X K)),
      IsManifold (𝓡 3) ∞ (DoubledManifold X K) ∧
        IsDoubledStructure X K ∧
        Nonempty (Diffeomorph (𝓡 3) (𝓡 3) G (DoubledManifold X K) ∞)

/-- The singleton `{(0, 0, 0, 1)}` consisting of the north pole of `S³`. -/
def northPoleS3 : Set Sphere3 :=
  {x | x.1 0 = 0 ∧ x.1 1 = 0 ∧ x.1 2 = 0 ∧ x.1 3 = 1}

/-- The equator `{x ∈ S³ | x₃ = 0}` of `S³`. -/
def equatorS3 : Set Sphere3 :=
  {x | x.1 3 = 0}

/-- Existence of a smooth one-dimensional foliation of a smooth surface whose graph (holonomy
groupoid) is smoothly diffeomorphic to a 3-sphere with two north poles, a 3-sphere with two
equators, or `ℝ³` with two origins. -/
theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M),
      T2Space M ∧ SecondCountableTopology M ∧
      ∃ (_ : ChartedSpace Euc2 M),
        IsManifold (𝓡 2) ∞ M ∧
        ∃ (F : SmoothOneFoliation M)
          (_ : TopologicalSpace (HolonomyGroupoid F))
          (_ : ChartedSpace Euc3 (HolonomyGroupoid F)),
          IsManifold (𝓡 3) ∞ (HolonomyGroupoid F) ∧
            IsWinkelnkemperStructure F ∧
            (IsDiffeomorphicToDouble (HolonomyGroupoid F) Sphere3 northPoleS3 ∨
             IsDiffeomorphicToDouble (HolonomyGroupoid F) Sphere3 equatorS3 ∨
             IsDiffeomorphicToDouble (HolonomyGroupoid F) Euc3 {0}) := by
  sorry

end OMA.S_mo_412578
