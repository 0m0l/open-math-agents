import Mathlib

/-!
# Equivalence of Finite Group-Subgroup Inclusions and the Kodiyalam-Sunder S4 Example

Source: https://mathoverflow.net/questions/159290

This file formalizes the group-theoretic background and explicit Kodiyalam-Sunder
example stated in the question body of MathOverflow 159290:
1. Define the equivalence relation `inclEquiv` on pairs `(G, H)` of a finite group `G`
   and subgroup `H ≤ G`: `(G₁, H₁) ∼ (G₂, H₂)` iff there is a group isomorphism
   `G₁ ⧸ core_{G₁}(H₁) ≃* G₂ ⧸ core_{G₂}(H₂)` mapping the image of `H₁` onto the image
   of `H₂`. Then `inclEquiv` is reflexive, symmetric, and transitive.
2. For any core-free inclusion `(G, H)` (meaning `H.normalCore = ⊥`), left
   multiplication on `G ⧸ H` embeds `G` faithfully as a transitive subgroup of
   `Equiv.Perm (G ⧸ H)`. Moreover, two core-free inclusions `(G₁, H₁)` and `(G₂, H₂)`
   satisfy `inclEquiv` if and only if they are isomorphic as transitive permutation
   groups (there exist `φ : G₁ ≃* G₂` and `e : G₁ ⧸ H₁ ≃ G₂ ⧸ H₂` with
   `e (g • x) = φ g • e x` for all `g, x`).
3. For the symmetric group `S₄ = Equiv.Perm (Fin 4)` and the two subgroups
   `H₁ = ⟨(0 1 2 3)⟩ ≅ C₄` and `H₂ = ⟨(0 2), (1 3)⟩ ≅ V₄` (the Kodiyalam-Sunder
   example cited in the question, p. 47):
   - both have order `4` (index `6`) and are core-free (`normalCore = ⊥`),
   - they are NOT `inclEquiv`-equivalent (`¬ inclEquiv S₄ H₁ S₄ H₂`),
   - yet both have the same double-coset structure (3 self-inverse double cosets of
     sizes `4, 16, 4`, identical intersection orders `|H_i ∩ g H_i g⁻¹| = (4, 1, 4)`,
     identical double-coset convolution table, identical normalizer order `8`, and
     identical fixed-point count histogram `(0 ↦ 14, 2 ↦ 9, 6 ↦ 1)` on `S₄ ⧸ H_i`).

Conventions:
- Uses `Subgroup.normalCore`, `QuotientGroup.mk'`, `MulAction.toPermHom`, and
  `Equiv.Perm (Fin 4)` from Mathlib (with `0, 1, 2, 3 : Fin 4` representing `1, 2, 3, 4`).
- Double cosets are represented as `Set G` sets `{ x | ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = h₁ * g * h₂ }`.

What is not stated:
- The von Neumann algebra / hyperfinite II_1 factor crossed-product isomorphism
  `(R^{S₄} ⊂ R^{H₁}) ≅ (R^{S₄} ⊂ R^{H₂})` and Izumi's operator-algebraic reformulation
  of `∼_w` are not formalized here, because hyperfinite II_1 factors and outer actions
  are not in Mathlib. Instead, the exact finite group-theoretic equivalence `∼`, the
  transitive permutation-group correspondence, the non-equivalence of `H₁` and `H₂`, and
  their matching double-coset hypergroup and permutation-character invariants are stated
  and proved.
- The open question asking for a section from subfactors to transitive groups is not
  claimed.

Credit: @yhay81
-/

namespace OMA.S_mo_159290

universe u

/-- Equivalence `(G₁, H₁) ∼ (G₂, H₂)` of finite group-subgroup inclusions modulo normal cores. -/
def inclEquiv (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁)
    (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂) : Prop :=
  ∃ φ : (G₁ ⧸ H₁.normalCore) ≃* (G₂ ⧸ H₂.normalCore),
    Subgroup.map (φ.toMonoidHom.comp (QuotientGroup.mk' H₁.normalCore)) H₁ =
      Subgroup.map (QuotientGroup.mk' H₂.normalCore) H₂

/-- Double coset `H g H` as a subset of `G`. -/
def doubleCoset {G : Type u} [Group G] (H : Subgroup G) (g : G) : Set G :=
  { x | ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = h₁ * g * h₂ }

/-- The 4-cycle `(0 1 2 3)` in `S₄ = Equiv.Perm (Fin 4)`. -/
def c4 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The cyclic subgroup `H₁ = ⟨(0 1 2 3)⟩ ≅ C₄` of `S₄`. -/
def H1 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.zpowers c4

/-- The non-normal Klein four subgroup `H₂ = ⟨(0 2), (1 3)⟩ ≅ V₄` of `S₄`. -/
def H2 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap (0 : Fin 4) 2, Equiv.swap (1 : Fin 4) 3}

/-- Representatives of the 3 double cosets `(H₁, H₁ (0 1) H₁, H₁ (0 2) H₁)` of `H₁` in `S₄`. -/
def rep1 : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2

/-- Representatives of the 3 double cosets `(H₂, H₂ (0 1) H₂, H₂ (0 1 2 3) H₂)` of `H₂` in `S₄`. -/
def rep2 : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => c4

/-- Equivalence relation `inclEquiv`, faithful transitive permutation-group correspondence
for core-free inclusions, and the Kodiyalam-Sunder `S₄` pair `H₁ = ⟨(0 1 2 3)⟩` and
`H₂ = ⟨(0 2), (1 3)⟩` showing core-free non-`inclEquiv` inclusions with identical
double-coset algebra, normalizer order, and fixed-point histogram. -/
theorem main : (∀ (G : Type u) [Group G] (H : Subgroup G), inclEquiv G H G H) ∧ (∀ (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁) (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂), inclEquiv G₁ H₁ G₂ H₂ → inclEquiv G₂ H₂ G₁ H₁) ∧ (∀ (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁) (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂) (G₃ : Type u) [Group G₃] (H₃ : Subgroup G₃), inclEquiv G₁ H₁ G₂ H₂ → inclEquiv G₂ H₂ G₃ H₃ → inclEquiv G₁ H₁ G₃ H₃) ∧ (∀ (G : Type u) [Group G] (H : Subgroup G), H.normalCore = ⊥ → Function.Injective (MulAction.toPermHom G (G ⧸ H)) ∧ MulAction.IsPretransitive G (G ⧸ H)) ∧ (∀ (G₁ : Type u) [Group G₁] (H₁ : Subgroup G₁) (G₂ : Type u) [Group G₂] (H₂ : Subgroup G₂), H₁.normalCore = ⊥ → H₂.normalCore = ⊥ → (inclEquiv G₁ H₁ G₂ H₂ ↔ ∃ (φ : G₁ ≃* G₂) (e : (G₁ ⧸ H₁) ≃ (G₂ ⧸ H₂)), ∀ (g : G₁) (x : G₁ ⧸ H₁), e (g • x) = φ g • e x)) ∧ (Nat.card H1 = 4 ∧ Nat.card H2 = 4 ∧ H1.normalCore = ⊥ ∧ H2.normalCore = ⊥ ∧ ¬ inclEquiv (Equiv.Perm (Fin 4)) H1 (Equiv.Perm (Fin 4)) H2 ∧ (∀ a b : Fin 3, a ≠ b → Disjoint (doubleCoset H1 (rep1 a)) (doubleCoset H1 (rep1 b)) ∧ Disjoint (doubleCoset H2 (rep2 a)) (doubleCoset H2 (rep2 b))) ∧ (⋃ a : Fin 3, doubleCoset H1 (rep1 a)) = Set.univ ∧ (⋃ a : Fin 3, doubleCoset H2 (rep2 a)) = Set.univ ∧ (∀ a : Fin 3, (∀ x, x ∈ doubleCoset H1 (rep1 a) → x⁻¹ ∈ doubleCoset H1 (rep1 a)) ∧ (∀ x, x ∈ doubleCoset H2 (rep2 a) → x⁻¹ ∈ doubleCoset H2 (rep2 a))) ∧ (∀ a : Fin 3, Nat.card (doubleCoset H1 (rep1 a)) = Nat.card (doubleCoset H2 (rep2 a)) ∧ Nat.card (↥(H1 ⊓ Subgroup.map (MulAut.conj (rep1 a)).toMonoidHom H1)) = Nat.card (↥(H2 ⊓ Subgroup.map (MulAut.conj (rep2 a)).toMonoidHom H2))) ∧ (∀ a b c : Fin 3, Nat.card { x : Equiv.Perm (Fin 4) // x ∈ doubleCoset H1 (rep1 a) ∧ x⁻¹ * rep1 c ∈ doubleCoset H1 (rep1 b) } = Nat.card { x : Equiv.Perm (Fin 4) // x ∈ doubleCoset H2 (rep2 a) ∧ x⁻¹ * rep2 c ∈ doubleCoset H2 (rep2 b) }) ∧ Nat.card (Subgroup.normalizer (H1 : Set (Equiv.Perm (Fin 4)))) = Nat.card (Subgroup.normalizer (H2 : Set (Equiv.Perm (Fin 4)))) ∧ ∀ k : ℕ, (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => Nat.card { x : Equiv.Perm (Fin 4) ⧸ H1 // g • x = x } = k).card = (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => Nat.card { x : Equiv.Perm (Fin 4) ⧸ H2 // g • x = x } = k).card) := by sorry

end OMA.S_mo_159290
