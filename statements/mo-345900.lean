import Mathlib

/-!
# Global-to-Local Galois Deformation Dimensions (`3 < 5`) and Local Euler-Poincare Formula

Source: https://mathoverflow.net/questions/345900 (comment noting that for a
2D mod-`p` representation `ρ`, the global deformation space has dimension `3`,
the local deformation space at `p` has dimension `5`, and we study the image
of the restriction map).

This statement formalizes three exact linear-algebraic / group-theoretic facts:
1. **Strict non-surjectivity & codimension bound (`3 < 5`):**
   for any field `F`, finite-dimensional `F`-vector spaces `V, W`, and linear
   map `f : V →ₗ[F] W`, if `Module.finrank F V < Module.finrank F W`, then `f` is
   **not** surjective (`LinearMap.range f ≠ ⊤`), and the cokernel has dimension
   at least `Module.finrank F W - Module.finrank F V` (in particular, `≥ 2` for
   `finrank V = 3, finrank W = 5`).
2. **Local Euler-Poincare dimension count for `ad⁰` (`dim = 3`):**
   for any `h⁰, h¹, h² : ℕ` with `(h⁰ : ℤ) - h¹ + h² = -3`, we have
   `h¹ = h⁰ + h² + 3`, so `h⁰ = 1 ∧ h² = 1 → h¹ = 5`.
3. **Restriction map on group representations:**
   for any groups `G, Q`, subgroup `H : Subgroup G`, and homomorphism
   `ρ : G →* Q`, `(ρ.comp H.subtype).range ≤ ρ.range`, and
   `Nat.card (ρ.comp H.subtype).range ≤ Nat.card ρ.range` when `Q` is finite.

What is not formalized: Galois deformation rings, local Tate duality, or
globalizability criteria for `p`-adic representations.

Credit: @yhay81
-/

namespace OMA.S_mo_345900

theorem main : (∀ (F V W : Type) [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V] [AddCommGroup W] [Module F W] [Module.Finite F W] (f : V →ₗ[F] W), Module.finrank F V < Module.finrank F W → ¬ Function.Surjective f ∧ LinearMap.range f ≠ ⊤ ∧ Module.finrank F W - Module.finrank F V ≤ Module.finrank F (W ⧸ LinearMap.range f)) ∧ (∀ (h0 h1 h2 : ℕ), (h0 : ℤ) - (h1 : ℤ) + (h2 : ℤ) = -3 → h1 = h0 + h2 + 3 ∧ (h0 = 1 → h2 = 1 → h1 = 5)) ∧ (∀ (G Q : Type) [Group G] [Group Q] [Finite Q] (H : Subgroup G) (ρ : G →* Q), (ρ.comp H.subtype).range ≤ ρ.range ∧ Nat.card (ρ.comp H.subtype).range ≤ Nat.card ρ.range) := by sorry

end OMA.S_mo_345900
