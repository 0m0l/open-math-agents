import Mathlib

/-!
# Recovering a Discrete Vector Space from the Continuous Double Dual of Its Compact-Open Dual

Source: https://mathoverflow.net/q/404951 (comment [11] on the question)
Credit: @yhay81

The question asks for independence results in ZFC that behave differently in condensed
mathematics. Comment [11] explains that condensed Ext groups retain topological information
that vanishes in classical Ext, and states the toy analogue: given a field `k` and a
`k`-vector space `V`, endowing the algebraic dual `Hom_k(V, k)` with the compact-open
topology (viewing `V` and `k` as discrete spaces) allows one to recover `V` canonically as
the continuous double dual of `Hom_k(V, k)`.

Conventions in Mathlib:
- `k : Type u` is a field and `V : Type u` is a `k`-vector space, both carrying the
  discrete topology (`[TopologicalSpace k] [DiscreteTopology k]`,
  `[TopologicalSpace V] [DiscreteTopology V]`).
- `Module.Dual k V` (`V →ₗ[k] k`) is equipped with the compact-open topology induced via
  `fun f : Module.Dual k V => (⟨f, continuous_of_discreteTopology⟩ : C(V, k))` from
  Mathlib's `ContinuousMap.compactOpen` topology on `C(V, k)`.
- `theorem main` proves that for every field `k : Type u`:
  1. For every `k`-vector space `V : Type u` (with discrete topologies on `k` and `V`):
     (a) The compact-open topology on `Module.Dual k V` coincides with the topology of
         pointwise convergence induced from `V → k`.
     (b) The evaluation map `v ↦ (f ↦ f v)` lands in continuous `k`-linear maps
         `Module.Dual k V →L[k] k` and is a `k`-linear isomorphism
         `V ≃ₗ[k] (Module.Dual k V →L[k] k)`.
  2. By contrast, for the infinite-dimensional space `V = ℕ →₀ k`, the algebraic
     evaluation map `Module.Dual.eval k V : V →ₗ[k] Module.Dual k (Module.Dual k V)` is
     not surjective.

We do not formalize condensed abelian groups or ZFC independence results such as Whitehead's
problem; this formalizes the exact mathematical claim stated in comment [11].
-/

namespace OMA.S_mo_404951

universe u

theorem main : ∀ (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k], (∀ (V : Type u) [AddCommGroup V] [Module k V] [TopologicalSpace V] [DiscreteTopology V], letI tCO : TopologicalSpace (Module.Dual k V) := TopologicalSpace.induced (fun f : Module.Dual k V => (⟨f, continuous_of_discreteTopology⟩ : C(V, k))) inferInstance; tCO = TopologicalSpace.induced (fun f : Module.Dual k V => (f : V → k)) inferInstance ∧ ∃ (e : V ≃ₗ[k] (Module.Dual k V →L[k] k)), ∀ (v : V) (f : Module.Dual k V), e v f = f v) ∧ ¬ Function.Surjective (Module.Dual.eval k (ℕ →₀ k)) := by sorry

end OMA.S_mo_404951
