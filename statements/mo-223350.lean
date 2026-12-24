import Mathlib

/-!
Source: https://mathoverflow.net/questions/223350
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the simplest representation-theoretic vanishing theorem, proved by the averaging (Matsushima-type) argument: for a finite group G and any complex representation V, every 1-cocycle is a coboundary, i.e. H^1(G, V) = 0. Garland and Matsushima vanishing for discrete subgroups of Lie or p-adic groups, and any comparison with Kodaira vanishing, are not formalized.
-/

namespace OMA.S_mo_223350

theorem main :
  ∀ (G V : Type) [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (c : G → V), (∀ g h, c (g * h) = c g + ρ g (c h)) →
    ∃ v : V, ∀ g, c g = ρ g v - v := by
  sorry

end OMA.S_mo_223350
