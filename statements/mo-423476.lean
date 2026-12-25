import Mathlib

/-!
# Tate-Shafarevich Group Kernel Equivalence, Functoriality, and Vanishing Criterion

Source: https://mathoverflow.net/questions/423476 (question body giving both
`⋂_v ker(H^1(K, E) → H^1(K_v, E))` and `ker(H^1(K, E) → ∏_v H^1(K_v, E))`,
and defining the Tate-Shafarevich group `Sha^1(K)` of a number field).

This statement formalizes three exact homological/group-theoretic properties:
1. **Intersection equals product-kernel:**
   for any additive abelian group `G`, place type `M`, family `L : M → Type`, and
   localization maps `loc : ∀ v, G →+ L v`,
   `⨅ v, (loc v).ker = (AddMonoidHom.pi loc).ker`.
2. **Functoriality:**
   given a second system `(G', L', loc')` with global map `φ : G →+ G'` and local
   maps `φ_v : ∀ v, L v →+ L' v` commuting with localization
   (`∀ v x, loc' v (φ x) = φ_v v (loc v x)`), `φ` maps `⨅ v, (loc v).ker` into
   `⨅ v, (loc' v).ker`, and restricts to a group homomorphism between them.
3. **Vanishing criterion & local injectivity:**
   if there exists even a single place `v₀ : M` such that `loc v₀` is injective,
   then `⨅ v, (loc v).ker = ⊥`; and in general,
   `⨅ v, (loc v).ker ≤ (loc v₀).ker` and `G ⧸ (AddMonoidHom.pi loc).ker ≃+ (AddMonoidHom.pi loc).range`.

What is not formalized: Galois cohomology `H^1(K, E)` or `H^1(K, O_Kbar^×)` or
class-group bounds relating `Sha^1(K)` and `Sha^1(K, E)`.

Credit: @yhay81
-/

namespace OMA.S_mo_423476

theorem main : (∀ (G M : Type) [AddCommGroup G] (L : M → Type) [∀ v, AddCommGroup (L v)] (loc : ∀ v, G →+ L v), (⨅ v, (loc v).ker) = (AddMonoidHom.pi loc).ker) ∧ (∀ (G G' M : Type) [AddCommGroup G] [AddCommGroup G'] (L L' : M → Type) [∀ v, AddCommGroup (L v)] [∀ v, AddCommGroup (L' v)] (loc : ∀ v, G →+ L v) (loc' : ∀ v, G' →+ L' v) (φ : G →+ G') (φv : ∀ v, L v →+ L' v), (∀ v x, loc' v (φ x) = φv v (loc v x)) → (⨅ v, (loc v).ker).map φ ≤ ⨅ v, (loc' v).ker) ∧ (∀ (G M : Type) [AddCommGroup G] (L : M → Type) [∀ v, AddCommGroup (L v)] (loc : ∀ v, G →+ L v), (∀ v₀ : M, Function.Injective (loc v₀) → (⨅ v, (loc v).ker) = ⊥) ∧ Nonempty ((G ⧸ (AddMonoidHom.pi loc).ker) ≃+ (AddMonoidHom.pi loc).range)) := by sorry

end OMA.S_mo_423476
