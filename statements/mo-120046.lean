import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.Data.ZMod.Basic

/-!
Source: https://mathoverflow.net/questions/120046
Credit: @Kay0k1

An application at i = -3, with trivial integral coefficients. Given two
additive characters modulo n and a commuting pair on which their
determinant is one, the negative Tate group of the integers surjects
onto Z/n. The Tate-Nakayama isomorphism therefore gives a cyclic quotient
of order n of degree -1 for the class module C. This applies, for example,
to a bicyclic Galois group C_n times C_n with the coordinate characters.

For the idele class module this is the group of norm-zero classes modulo
the augmentation subgroup (in additive conventions). In particular it
need not vanish. We take the Tate-Nakayama isomorphism as given in the
question; the quotient is detected by an explicit integral bar cycle.
-/

namespace OMA.S_mo_120046

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) [NeZero n]
      (a b : G → ZMod n), (∀ x y, a (x * y) = a x + a y) →
      (∀ x y, b (x * y) = b x + b y) →
      ∀ x y : G, x * y = y * x → a x * b y - a y * b x = 1 →
      (∃ χ : tateCohomology (Rep.trivial ℤ G ℤ) (-3) →+ ZMod n,
        Function.Surjective χ) ∧
      ∀ (C : Rep ℤ G),
        (tateCohomology (Rep.trivial ℤ G ℤ) (-3) ≃ₗ[ℤ] tateCohomology C (-1)) →
        ∃ χ : tateCohomology C (-1) →+ ZMod n, Function.Surjective χ := by
  sorry

end OMA.S_mo_120046
