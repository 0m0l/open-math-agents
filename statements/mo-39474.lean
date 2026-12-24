import Mathlib

/-!
# The ring of finite algebras over Z/p^n

Source: https://mathoverflow.net/questions/39474
Credit: @xor2k

The question (MathOverflow 39474) reads, in the relevant part:
  Now fix such a prime power. If R,S are finite algebras over Z/p^n, then R tensor S and
  R x S are also finite algebras over Z/p^n. If A is the set of isomorphism classes of finite
  algebras over Z/p^n, then A becomes a commutative semiring with addition x, zero element 0,
  multiplication tensor and identity Z/p^n. What is known about the associated ring A-bar?
  Note that the map A -> A-bar is not injective (I don't think that A is cancellative), but
  perhaps this loss of information makes it possible to give a desciription of this ring.

What is stated: the side claim in parentheses, on which the remark that A -> A-bar is not
injective rests. `main` states the opposite of what the asker believes, namely that the additive
monoid of A (isomorphism classes under the direct product) IS cancellative: if R x T and S x T
are isomorphic as Z/p^n-algebras, then so are R and S. The open-ended questions (what is known
about the ring A-bar, how to describe A_n recursively in n) are not stated.

Answers on the page (data dump of April 2024): an answer (score 2) remarks without proof that
for n = 1, indeed over any field, the monoid is cancellative because such rings decompose
uniquely as products of local rings.

Reading choices:
* Rings are commutative and unital, as the first sentence of the post says; a finite algebra
  over Z/p^n is a commutative ring with a `ZMod (p ^ n)`-algebra structure whose underlying type
  is finite. The zero ring is allowed (it is the zero element of A).
* Isomorphism classes: equality in A of the classes of R x T and S x T means a
  `ZMod (p ^ n)`-algebra isomorphism `R × T ≃ₐ S × T`; the conclusion is an algebra isomorphism
  between R and S. All three algebras live in one universe.
* p is a prime and n is at least 1, as in the post (the proof does not use these hypotheses).
-/

namespace OMA.S_mo_39474

universe u

/-- The additive monoid of isomorphism classes of finite commutative `Z/p^n`-algebras under the
direct product is cancellative. -/
theorem main : ∀ (p n : ℕ), p.Prime → 0 < n → ∀ (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra (ZMod (p ^ n)) R] [Algebra (ZMod (p ^ n)) S] [Algebra (ZMod (p ^ n)) T]
    [Finite R] [Finite S] [Finite T],
    ((R × T) ≃ₐ[ZMod (p ^ n)] (S × T)) → Nonempty (R ≃ₐ[ZMod (p ^ n)] S) := by
  sorry

end OMA.S_mo_39474
