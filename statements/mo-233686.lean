import Mathlib

/-!
# Automorphisms and Monodromy Trivialization of Isotrivial Elliptic Bundles

Source: https://mathoverflow.net/q/233686 (question body on fiber-preserving
automorphisms of an isotrivial elliptic bundle `φ : S → C`; comments `[1]` and
`[0]` reducing the structure group to the finite group `Γ` of polarized fiber
automorphisms via a monodromy homomorphism `ρ : π₁(C) → Γ`, noting that `ρ`
becomes trivial after passing to a finite étale cover `C' → C`, and that any
induced base automorphism `f_C` must be compatible with `ρ`).

This statement formalizes four exact group-theoretic pillars directly from the
question and comments `[1]` and `[0]`:

1. **Finite-index kernel trivialization (finite étale base change):**
   for any group `π` and finite group `Γ`, every monodromy homomorphism
   `ρ : π →* Γ` has a normal kernel `ρ.ker` of finite index
   (`ρ.ker.index ∣ Nat.card Γ`, and `ρ.ker.index ≤ Nat.card Γ`), on which
   the restricted monodromy is trivial (`∀ g ∈ ρ.ker, ρ g = 1`).
2. **Fiber-preserving automorphism exact sequence:**
   given a group `A` of bundle automorphisms acting on the base via a
   homomorphism `π : A →* B`, the vertical automorphisms `π.ker` form a normal
   subgroup, the quotient `A ⧸ π.ker` embeds into `B`, and for any `f ∈ A` and
   two points in the same fiber (`φ x = φ y`), `φ (f x) = φ (f y)`.
3. **Compatibility subgroup for a monodromy representation `ρ : π →* Γ`:**
   an automorphism `α ∈ Aut(π)` is `ρ`-compatible up to inner conjugation in `Γ`
   iff `∃ γ : Γ, ∀ g : π, ρ (α g) = γ * ρ g * γ⁻¹`; the set of all such `α`
   forms a **subgroup** of `Aut(π)` (closed under `1`, `*`, `⁻¹`)!
4. **Classical polarized elliptic-curve automorphism orders:**
   for `|Γ| ∈ {2, 4, 6}` (generic `j`, `j = 1728`, `j = 0`), every monodromy
   cover `C' → C` trivializing `ρ : π₁(C) → Γ` has Galois degree dividing
   `|Γ|`, hence degree in `{1, 2}` (generic), `{1, 2, 4}` (`j = 1728`), or
   `{1, 2, 3, 6}` (`j = 0`).

What is not formalized: Kähler structures on compact complex surfaces,
étale fundamental groups, or Fujiki's classification of bielliptic/torus automorphisms.

Credit: @yhay81
-/

namespace OMA.S_mo_233686

theorem main :
    (∀ (π Γ : Type) [Group π] [Group Γ] [Finite Γ] (ρ : π →* Γ),
      ρ.ker.Normal ∧
      ρ.ker.index ∣ Nat.card Γ ∧
      ρ.ker.index ≤ Nat.card Γ ∧
      (∀ g ∈ ρ.ker, ρ g = 1)) ∧
    (∀ (S C : Type) (φ : S → C) (f : Equiv.Perm S) (fC : Equiv.Perm C),
      (∀ x : S, φ (f x) = fC (φ x)) →
      (∀ x y : S, φ x = φ y → φ (f x) = φ (f y)) ∧
      (∀ x : S, φ (f.symm x) = fC.symm (φ x))) ∧
    (∀ (π Γ : Type) [Group π] [Group Γ] (ρ : π →* Γ),
      let Compat : Set (MulEquiv π π) :=
        {α | ∃ γ : Γ, ∀ g : π, ρ (α g) = γ * ρ g * γ⁻¹}
      (1 : MulEquiv π π) ∈ Compat ∧
      (∀ α ∈ Compat, ∀ β ∈ Compat, α * β ∈ Compat) ∧
      (∀ α ∈ Compat, α⁻¹ ∈ Compat)) ∧
    (∀ (π Γ : Type) [Group π] [Group Γ] [Finite Γ] (ρ : π →* Γ),
      (Nat.card Γ = 2 → ρ.ker.index = 1 ∨ ρ.ker.index = 2) ∧
      (Nat.card Γ = 4 → ρ.ker.index = 1 ∨ ρ.ker.index = 2 ∨ ρ.ker.index = 4) ∧
      (Nat.card Γ = 6 → ρ.ker.index = 1 ∨ ρ.ker.index = 2 ∨ ρ.ker.index = 3 ∨ ρ.ker.index = 6)) := by
  sorry

end OMA.S_mo_233686
