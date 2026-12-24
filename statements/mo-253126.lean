import Mathlib

/-!
# Aspherical manifold and non-positive curvature

Source: https://mathoverflow.net/questions/253126/aspherical-manifold-and-non-positive-curvature
Author: Jialong Deng (CC BY-SA 3.0)

Question: If the fundamental group of a smooth closed aspherical manifold is a Gromov-hyperbolic
group, does that manifold admit a smooth Riemannian metric with non-positive sectional curvature?

Conventions:
* A smooth closed `n`-manifold is a compact, connected, Hausdorff, second-countable smooth
  manifold without boundary modeled on `EuclideanSpace ℝ (Fin n)`.
* Asphericity means the existence of a covering map from a contractible topological space onto `M`
  (a contractible space is path-connected and simply connected, so it is the universal cover).
* Gromov hyperbolicity of `FundamentalGroup M x₀` is expressed by the standard Gromov four-point
  condition for the word metric induced by some finite symmetric generating set.
* Non-positive sectional curvature of a smooth Riemannian metric on `M` is expressed by the
  equivalent local Alexandrov `CAT(0)` comparison inequality on a neighborhood of every point:
  for `p, x, y, z` in the neighborhood with `d x z + d z y = d x y` and `0 < d x y`, letting
  `t = d x z / d x y`, we have
  `d p z ^ 2 ≤ (1 - t) * d p x ^ 2 + t * d p y ^ 2 - t * (1 - t) * d x y ^ 2`.
  (Equality holds in Euclidean space by Stewart's theorem; strict inequality holds in `H²`.)
* `main` states the affirmative answer to the primary question. The secondary "by the way" remark
  (existence of an aspherical manifold admitting non-negative sectional curvature, e.g., a flat
  torus) is not included in `main`.
-/

namespace OMA.S_mo_253126

open Bundle Manifold
open scoped Bundle ContDiff Manifold Topology

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A space is aspherical if it admits a covering map from a contractible space. -/
def IsAspherical (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (U : Type) (_ : TopologicalSpace U) (_ : ContractibleSpace U) (p : U → M),
    IsCoveringMap p

/-- Word distance in a group `G` with respect to a generating set `S`. -/
noncomputable def wordDist {G : Type} [Group G] (S : Set G) (g h : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g⁻¹ * h}

/-- A group is Gromov hyperbolic if some finite symmetric generating set satisfies the
Gromov four-point inequality. -/
def IsGromovHyperbolic (G : Type) [Group G] : Prop :=
  ∃ S : Finset G,
    (∀ s ∈ S, s⁻¹ ∈ S) ∧
    Subgroup.closure (S : Set G) = ⊤ ∧
    ∃ δ : ℕ, ∀ w x y z : G,
      wordDist (S : Set G) x z + wordDist (S : Set G) y w ≤
        max (wordDist (S : Set G) x y + wordDist (S : Set G) z w)
          (wordDist (S : Set G) x w + wordDist (S : Set G) y z) + 2 * δ

/-- `M` admits a smooth Riemannian metric of non-positive sectional curvature, expressed via the
equivalent local `CAT(0)` comparison inequality for the Riemannian distance. -/
def HasNonPositiveSectionalCurvature (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∃ rb : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x),
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := rb
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (E n) (fun x : M => TangentSpace (𝓡 n) x) ∧
    IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x) ∧
    ∀ x₀ : M, ∃ U ∈ 𝓝 x₀,
      ∀ p x y z : M, p ∈ U → x ∈ U → y ∈ U → z ∈ U →
        let d : M → M → ℝ := fun a b => (riemannianEDist (𝓡 n) a b).toReal
        d x z + d z y = d x y →
        0 < d x y →
        let t := d x z / d x y
        d p z ^ 2 ≤ (1 - t) * d p x ^ 2 + t * d p y ^ 2 - t * (1 - t) * d x y ^ 2

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
      (x₀ : M),
      IsAspherical M →
      IsGromovHyperbolic (FundamentalGroup M x₀) →
      HasNonPositiveSectionalCurvature n M := by
  sorry

end OMA.S_mo_253126
