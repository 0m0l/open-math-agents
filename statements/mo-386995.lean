import Mathlib

/-!
# Semigroup homomorphisms between groups are group homomorphisms

Source: https://mathoverflow.net/questions/386995

The question recalls two facts: (1) a semigroup homomorphism φ : G → H between groups automatically
satisfies φ(e) = e and φ(x⁻¹) = φ(x)⁻¹; (2) a semigroup in which every left translation x ↦ ax and every
right translation x ↦ xa is bijective is a group. Formalized: both facts (for (2), a nonempty semigroup
has a two-sided identity and two-sided inverses).
-/

namespace OMA.S_mo_386995
theorem main :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →ₙ* H), f 1 = 1 ∧ ∀ x, f x⁻¹ = (f x)⁻¹) ∧
    (∀ (S : Type*) [Semigroup S] [Nonempty S],
      (∀ a : S, Function.Bijective (fun x => a * x)) →
      (∀ a : S, Function.Bijective (fun x => x * a)) →
      ∃ e : S, (∀ x, e * x = x ∧ x * e = x) ∧ ∀ x, ∃ y, x * y = e ∧ y * x = e) := by
  sorry
end OMA.S_mo_386995
