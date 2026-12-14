import Mathlib

/-!
# Pontriagin reflexivity of the character group

Source: https://mathoverflow.net/questions/282005
Credit: @ogaarden

Problem (posed 21.09.2017 by Lydia Aussenhofer, Lviv Scottish Book, Vol. 1, p. 71), as
quoted in the source. For an abelian topological group `G`, `G^∧` is the group of continuous
homomorphisms `G → 𝕋 = {z ∈ ℂ : |z| = 1}`, with the topology of uniform convergence on compact
subsets of `G`. `G` is Pontryagin reflexive if the canonical homomorphism `G → (G^∧)^∧` is a
topological isomorphism.

  Let `G` be a metrizable abelian topological group. Is the Pontryagin dual `G^∧` of `G`
  Pontryagin reflexive?

Translation notes.

* Abelian groups are written multiplicatively (`CommGroup`), as for Mathlib's
  `PontryaginDual G = G →ₜ* Circle`; `Circle` is the unit circle `𝕋`.
* Mathlib gives `PontryaginDual G` the compact-open topology. Since `𝕋` is a metric space,
  this is the topology of uniform convergence on compact subsets of `G`, the topology of the
  source.
* "Metrizable abelian topological group": `CommGroup G`, `IsTopologicalGroup G` and
  `TopologicalSpace.MetrizableSpace G`.
* `H := G^∧` is Pontryagin reflexive when the canonical homomorphism `H → (H^∧)^∧`,
  `x ↦ (φ ↦ φ x)`, is a topological isomorphism: there is a `ContinuousMulEquiv` from `H` to
  `(H^∧)^∧` that agrees with the canonical map at every point (the same formulation as the
  merged statement `mo-45714`).
-/

namespace OMA.S_mo_282005

/-- The source's question: for every metrizable abelian topological group `G`, the
dual `G^∧` is Pontryagin reflexive, i.e. the canonical map `G^∧ → ((G^∧)^∧)^∧` is a
topological isomorphism. -/
theorem main :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace.MetrizableSpace G],
      ∃ e : ContinuousMulEquiv (PontryaginDual G)
          (PontryaginDual (PontryaginDual (PontryaginDual G))),
        ∀ (x : PontryaginDual G) (φ : PontryaginDual (PontryaginDual G)), e x φ = φ x := by
  sorry

end OMA.S_mo_282005
