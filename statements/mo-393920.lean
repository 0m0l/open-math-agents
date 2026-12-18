import Mathlib

/-!
# Continuity of the left regular representation on C(G) with the compact-open topology
Source: https://mathoverflow.net/questions/393920
The asker wants to know whether the translation action of a locally compact group G on
C(G; C) with the compact-open topology is a continuous representation. Claim: for every
locally compact topological group G, the action map (g, f) |-> (x |-> f(g^{-1} x)) is jointly
continuous G x C(G,C) -> C(G,C); moreover, for an arbitrary topological group G every orbit map
g |-> (x |-> f(g^{-1} x)) is continuous (strong continuity), with no local compactness.
-/

namespace OMA.S_mo_393920

theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : C(G, ℂ)),
      Continuous fun g : G =>
        (⟨fun x => f (g⁻¹ * x), by fun_prop⟩ : C(G, ℂ))) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G],
      Continuous fun p : G × C(G, ℂ) =>
        (⟨fun x => p.2 (p.1⁻¹ * x), by fun_prop⟩ : C(G, ℂ))) := by
  sorry

end OMA.S_mo_393920
