import Mathlib

/-!
# Transfinite sequence of contiguous simplicial maps

Source: https://mathoverflow.net/questions/159642
Credit: @bufoproover

Let K and L be abstract simplicial complexes. A simplex is a nonempty finite
set of vertices, and every singleton vertex is a simplex. A simplicial map
sends each simplex to a simplex and may identify vertices. Two simplicial
maps f and g from K to L are contiguous if f(σ) ∪ g(σ) is a simplex of L for
every simplex σ of K. Contiguous maps have homotopic geometric realizations.

Let α be any ordinal and let fφ : K → L be a family of simplicial maps
indexed by 0 ≤ φ ≤ α. Suppose fφ and f(φ+1) are contiguous whenever φ < α.
For every nonzero limit ordinal ψ ≤ α and every vertex v of K, suppose
there is a β < ψ such that fφ(v) = fβ(v) = fψ(v) whenever β ≤ φ < ψ.

Are |f₀| and |fα| homotopic? The source suggests embedding the countable
indexing order in [0,1] and gluing the consecutive homotopies, and asks
what happens for arbitrary α and whether a general theorem applies.
The statement below gives the affirmative answer for arbitrary α.

A point of the geometric realization is a finitely supported assignment of
nonnegative real weights summing to one, carried by a simplex. Each closed
simplex has the subspace topology from its finite product of real coordinate
spaces. The realization has the weak topology: a subset is open exactly
when its preimage in each closed simplex is open. The realization of a map
pushes weights forward, adding weights at vertices with the same image.
A solution is a continuous homotopy on the product of the unit interval
and |K| whose endpoints are the continuous maps given by this formula for
f₀ and fα.
-/

namespace OMA.S_mo_159642

open Geometry
open Convexity (StdSimplex)

def SimplicialMap {V W : Type*}
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) : Type _ := by
  classical
  exact {f : V → W // ∀ s : Finset V, s ∈ K → s.image f ∈ L}

def Contiguous {V W : Type*}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f g : SimplicialMap K L) : Prop := by
  classical
  exact ∀ s : Finset V, s ∈ K → s.image f.val ∪ s.image g.val ∈ L

abbrev RealizationPoints {V : Type*} (K : AbstractSimplicialComplex V) : Type _ := by
  classical
  exact {x : StdSimplex ℝ V //
    ∃ (s : Finset V), s ∈ K ∧
      ∃ p : StdSimplex ℝ ↥s, StdSimplex.map (fun v : ↥s => v.val) p = x}

noncomputable def simplexInclusion {V : Type*} (K : AbstractSimplicialComplex V)
    (s : {s : Finset V // s ∈ K}) (p : StdSimplex ℝ ↥(s.val)) :
    RealizationPoints K := by
  classical
  exact ⟨StdSimplex.map (fun v : ↥(s.val) => v.val) p, ⟨s.val, s.property, p, rfl⟩⟩

abbrev Realization {V : Type*} (K : AbstractSimplicialComplex V) : Type _ :=
  WithTopology (RealizationPoints K)
    (⨆ s : {s : Finset V // s ∈ K},
      TopologicalSpace.coinduced (simplexInclusion K s)
        (TopologicalSpace.induced
          (fun (p : StdSimplex ℝ ↥(s.val)) (v : ↥(s.val)) => p.weights v)
          (inferInstance : TopologicalSpace (↥(s.val) → ℝ))))

def Realizes {V W : Type*}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : SimplicialMap K L) (F : ContinuousMap (Realization K) (Realization L)) :
    Prop := by
  classical
  exact ∀ x : Realization K,
    (F.toFun x).ofTopology.val = StdSimplex.map f.val x.ofTopology.val

theorem main :
    ∀ {V W : Type*} (K : AbstractSimplicialComplex V)
      (L : AbstractSimplicialComplex W) (α : Ordinal)
      (f : Set.Iic α → SimplicialMap K L),
      (∀ (φ : Ordinal) (hφ : φ < α),
        Contiguous (f ⟨φ, hφ.le⟩)
          (f ⟨Order.succ φ, Order.succ_le_of_lt hφ⟩)) →
      (∀ ψ : Set.Iic α, Order.IsSuccLimit ψ.val → ∀ v : V,
        ∃ β : Set.Iic α, β.val < ψ.val ∧
          ∀ φ : Set.Iic α, β.val ≤ φ.val → φ.val < ψ.val →
            (f φ).val v = (f β).val v ∧ (f β).val v = (f ψ).val v) →
      ∃ F₀ Fα : ContinuousMap (Realization K) (Realization L),
        Realizes (f ⟨⊥, (show (⊥ : Ordinal) ≤ α from bot_le)⟩) F₀ ∧
        Realizes (f ⟨α, (show α ≤ α from le_rfl)⟩) Fα ∧
        ContinuousMap.Homotopic F₀ Fα := by
  sorry

end OMA.S_mo_159642
