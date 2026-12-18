import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# The canonical map into the multiplier algebra need not be injective

Source: https://mathoverflow.net/questions/264106, a comment under the question (the question
has no answer). The question defines the multiplier algebra of a non-unital associative
algebra `A` as the endomorphisms of `A` as a right `A`-module, with the canonical map
`A → M(A)`, `a ↦ (b ↦ ab)`. A comment points out that this map is not an embedding in
general: for `A = {0, x}` with trivial multiplication (and `x + x = 0`), left multiplication
by `x` is the zero map.
Credit: @yhay81

Conventions. `A` is a non-unital ring (`NonUnitalRing`, associative). A right
`A`-module endomorphism is an additive map `f : A →+ A` with `f (b * c) = f b * c`; these
form the type `RightEnd A`. The canonical map sends `a` to left multiplication by `a`.

Stated here: (i) the identity `a(bc) = (ab)c` that makes left multiplication by `a` a right
`A`-module endomorphism (used to build the canonical map); (ii) if
the multiplication of `A` is identically zero and `A` has a nonzero element (as for the
comment's `{0, x}`), the canonical map `A → RightEnd A` is not injective.

Not stated: the question's ask (unitalization of higher categories).
-/

namespace OMA.S_mo_264106

/-- Endomorphisms of `A` as a right `A`-module. -/
def RightEnd (A : Type*) [NonUnitalRing A] : Type _ :=
  {f : A →+ A // ∀ b c : A, f (b * c) = f b * c}

/-- The comment's counterexample shape: with zero multiplication and a nonzero element, the
canonical map `a ↦ (b ↦ ab)` into the right-module endomorphisms is not injective. -/
theorem main :
    (∀ (A : Type) [NonUnitalRing A] (a b c : A), a * (b * c) = (a * b) * c) ∧
    (∀ (A : Type) [NonUnitalRing A], (∀ a b : A, a * b = 0) → (∃ x : A, x ≠ 0) →
      ¬ Function.Injective (fun a : A => (⟨AddMonoidHom.mulLeft a,
        fun b c => (mul_assoc a b c).symm⟩ : RightEnd A))) := by
  sorry

end OMA.S_mo_264106
