import Mathlib

/-!
# The Prime Graph Question for integral group rings

Source: https://arxiv.org/abs/1305.7419 (the Prime Graph Question (PQ), stated unnumbered in the
introduction of the latest revision v3, by A. Bächle and L. Margolis; the question goes back to
W. Kimmerle, 2006)

Let G be a finite group and ℤG its integral group ring: the ring of formal sums ∑_{g ∈ G} a_g g
with a_g ∈ ℤ, with multiplication extended bilinearly from the group law. Let V(ℤG) be the group
of augmentation one units of ℤG, also called normalized units: the units u = ∑_{g ∈ G} a_g g of
ℤG (elements with a two-sided multiplicative inverse) satisfying ∑_{g ∈ G} a_g = 1.

The Prime Graph Question (PQ): let p and q be different primes such that V(ℤG) has a unit of
order pq. Does this imply that G has an element of that order? Here the order of a group element
is the least positive integer m for which its m-th power is the identity. Equivalently: do G and
V(ℤG) have the same prime graph? (The converse implication holds, since every element of G is
itself a unit of augmentation one in ℤG.)

Conventions:
- The question is a yes/no question; main states the affirmative answer, for every finite group
  G (in any universe) and every pair of distinct primes p and q.
- ℤG is Mathlib's MonoidAlgebra ℤ G, whose multiplication is the convolution product, i.e. the
  bilinear extension of the group law; u.coeff g is the coefficient a_g of g in u.
- G is finite through a Fintype instance, so that the augmentation of u is the sum
  ∑ g, u.coeff g over all elements g of G (augmentation below).
- V(ℤG) is normalizedUnits G: the units u of ℤG, as elements of Mathlib's unit group
  (MonoidAlgebra ℤ G)ˣ, with augmentation u = 1.
- The order of an element is Mathlib's orderOf: the least positive n with x ^ n = 1, and 0 when
  there is none. Since p * q > 0, orderOf u = p * q says that u has finite order exactly pq. The
  order of a unit u is taken in the unit group (MonoidAlgebra ℤ G)ˣ; it is the same as its order
  in the subgroup V(ℤG) and in the ring ℤG.
- p and q are natural numbers with Nat.Prime p, Nat.Prime q and p ≠ q.

Not stated here: the converse implication, which the problem statement on the site notes is
immediate.

Credit: @cenyejinxi
-/

namespace OMA.S_prime_graph_question_integral_group_rings

/-- The augmentation ∑_{g ∈ G} a_g of an element u = ∑_{g ∈ G} a_g g of the integral group ring
ℤG = MonoidAlgebra ℤ G of a finite group G. -/
def augmentation {G : Type*} [Fintype G] (u : MonoidAlgebra ℤ G) : ℤ :=
  ∑ g, u.coeff g

/-- V(ℤG), the normalized units of ℤG: the units of ℤG of augmentation one. -/
def normalizedUnits (G : Type*) [Group G] [Fintype G] : Set (MonoidAlgebra ℤ G)ˣ :=
  {u | augmentation (u : MonoidAlgebra ℤ G) = 1}

/-- The Prime Graph Question (PQ), affirmative answer: for every finite group G and all distinct
primes p and q, if V(ℤG) contains an element of order p * q, then G contains an element of
order p * q. -/
theorem main :
    ∀ (G : Type*) [Group G] [Fintype G] (p q : ℕ), p.Prime → q.Prime → p ≠ q →
      (∃ u ∈ normalizedUnits G, orderOf u = p * q) → ∃ g : G, orderOf g = p * q := by
  sorry

end OMA.S_prime_graph_question_integral_group_rings
