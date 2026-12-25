import Mathlib

/-!
# Local Galois Tower `P ⊴ I ⊴ G`: Third Isomorphism Theorem and Ramification Factorization

Source: https://mathoverflow.net/questions/458936 (question body on the
structure of the absolute Galois group `Γ_K` of a non-archimedean local field
with maximal unramified `K^{unr}` and tamely ramified `K^{tame}` subextensions,
and Jannsen-Wingberg's `N + 3` generators).

This statement formalizes three exact group-theoretic facts of the local Galois
tower `P ⊆ I ⊆ G` (wild inertia `P`, inertia `I`, full group `G`):
1. **Quotient tower isomorphism:**
   if `P ≤ I` are normal subgroups of `G`, then `I.map (QuotientGroup.mk' P)` is
   normal in `G ⧸ P`, and `(G ⧸ P) ⧸ I.map (QuotientGroup.mk' P) ≃* G ⧸ I`
   (matching `Gal(K^{tame}/K) / Gal(K^{tame}/K^{unr}) ≃* Gal(K^{unr}/K)`).
2. **Order factorization into wild × tame × unramified:**
   for finite `G` with `P ≤ I` normal in `G`,
   `Nat.card G = Nat.card P * Nat.card (I ⧸ P.subgroupOf I) * Nat.card (G ⧸ I)`.
3. **Wild/tame coprimality & generator count:**
   if `Nat.card P = p ^ a` (wild `p`-group) and `Nat.Coprime (Nat.card (I ⧸ P.subgroupOf I)) p`
   (tame prime-to-`p`), then `Nat.Coprime (Nat.card P) (Nat.card (I ⧸ P.subgroupOf I))`;
   and `1 + 1 + (N + 1) = N + 3` (the `σ, τ, x₀, ..., x_N` Jannsen-Wingberg count).

What is not formalized: profinite cohomology or the Jannsen-Wingberg
presentation of `Γ_K`.

Credit: @yhay81
-/

namespace OMA.S_mo_458936

theorem main : (∀ (G : Type) [Group G] (P I : Subgroup G) [P.Normal] [I.Normal], P ≤ I → (I.map (QuotientGroup.mk' P)).Normal ∧ Nonempty (((G ⧸ P) ⧸ I.map (QuotientGroup.mk' P)) ≃* (G ⧸ I))) ∧ (∀ (G : Type) [Group G] [Finite G] (P I : Subgroup G) [P.Normal] [I.Normal], P ≤ I → Nat.card G = Nat.card P * Nat.card (I ⧸ P.subgroupOf I) * Nat.card (G ⧸ I)) ∧ (∀ (p a m N : ℕ), Nat.Coprime m p → Nat.Coprime (p ^ a) m ∧ 1 + 1 + (N + 1) = N + 3) := by sorry

end OMA.S_mo_458936
