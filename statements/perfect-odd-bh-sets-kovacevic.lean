import Mathlib

/-!
# Do perfect B_{2r-1} sets with at least four elements exist for some r ≥ 3?

Source: https://arxiv.org/abs/2612.20231 (Section 1: Definition 1.1 and the conjecture of
Kovačević [4, Conj. 3.9] cited after Theorem 1.3; the question as posed in the Left to Solve
community proposal)

Let G be a finite abelian group and h ≥ 1. A subset A ⊆ G is a B_h set if the sums
a_1 + ... + a_h with a_1, ..., a_h ∈ A are distinct for distinct multisets {a_1, ..., a_h}.
For r ≥ 1, A is a perfect B_{2r-1} set if it is a B_{2r-1} set and rA - (r-1)A = G, where
rA - (r-1)A is the set of all x_1 + ... + x_r - y_1 - ... - y_{r-1} with x_i, y_j ∈ A.
Equivalently (after translating one element of A = {a_0, ..., a_n} to 0), the balanced anticode
Δ^n_r - Δ^n_{r-1}, where Δ^n_h = {x ∈ ℤ^n : x_i ≥ 0, x_1 + ... + x_n ≤ h}, tiles ℤ^n by a
lattice. Perfect B_{2r-1} sets of size 1, 2, 3 exist for every r. Question: is it true that for
every r ≥ 3 (equivalently for every odd h = 2r - 1 ≥ 5) no finite abelian group contains a
perfect B_{2r-1} set with at least 4 elements?

Kovačević conjectured ([4] = arXiv:1409.5276v5, Conj. 3.9, stated for diameter-perfect codes,
which include these tilings) that for r ≥ 2 such tilings exist only for n ∈ {1, 2}, that is,
perfect B_{2r-1} sets have at most 3 elements. The source proves the case r = 2 (Theorem 1.2: a
perfect B_3 set has at most three elements) and, for each fixed r ≥ 2, an ineffective bound
on the size (Theorem 1.3). Size 4 is excluded for every h ≥ 3 by Kovačević ([5] =
arXiv:2607.21037, Cor. 6.2, as cited in the source), so for r ≥ 3 the sizes k ≥ 5 remain
open.

Conventions:
- A finite abelian group is a type G : Type with [AddCommGroup G] and [Finite G], written
  additively. Every finite abelian group is isomorphic to one in Type, so nothing is lost.
- A subset A ⊆ G is a Finset G (G is finite, so every subset is finite); its number of elements
  is A.card, and with at least 4 elements means 4 ≤ A.card.
- B_h set (IsBhSet h A): a multiset of size h drawn from A (repetitions allowed) is an
  s : Multiset G with Multiset.card s = h and every element in A; distinct such multisets
  having distinct sums is stated as: two such multisets with equal Multiset.sum are equal.
- rA - (r-1)A (sumDiff r A) is the set of all values of the sum of x i over i minus the sum of
  y j over j, for x : Fin r → G and y : Fin (r - 1) → G with all values in A (the x_i, y_j need
  not be distinct). The perfect condition rA - (r-1)A = G is sumDiff r A = Set.univ.
- Perfect B_{2r-1} set (IsPerfectOddBhSet r A): IsBhSet (2 * r - 1) A and sumDiff r A = Set.univ.
  In main r ≥ 3, so the natural-number subtractions r - 1 and 2 * r - 1 are exact.
- Polarity: main states the answer Kovačević conjectures, yes to the question as worded above
  (and so no to the title question): for every r ≥ 3, every perfect B_{2r-1} set in every
  finite abelian group has fewer than 4 elements. A perfect B_{2r-1} set with r ≥ 3 and at
  least 4 elements in some finite abelian group would refute main.

Not stated here: the equivalent lattice-tiling form (source, Lemma 2.2), the existence of
perfect sets of sizes 1, 2, 3, the settled case r = 2, and Kovačević's wider conjecture on
diameter-perfect codes, which also covers tilings that are not lattice tilings.

Credit: @cenyejinxi
-/

namespace OMA.S_perfect_odd_bh_sets_kovacevic

/-- `A` is a `B_h` set: two multisets of size `h` with all elements in `A` and the same sum are
equal, that is, distinct such multisets have distinct sums. -/
def IsBhSet {G : Type*} [AddCommGroup G] (h : ℕ) (A : Finset G) : Prop :=
  ∀ s t : Multiset G, Multiset.card s = h → Multiset.card t = h →
    (∀ a ∈ s, a ∈ A) → (∀ a ∈ t, a ∈ A) → s.sum = t.sum → s = t

/-- The set `rA - (r-1)A` of all `x_1 + ... + x_r - y_1 - ... - y_(r-1)` with every `x_i` and
every `y_j` in `A`. -/
def sumDiff {G : Type*} [AddCommGroup G] (r : ℕ) (A : Finset G) : Set G :=
  {g | ∃ x : Fin r → G, ∃ y : Fin (r - 1) → G,
    (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ A) ∧ g = ∑ i, x i - ∑ j, y j}

/-- `A` is a perfect `B_{2r-1}` set: a `B_{2r-1}` set with `rA - (r-1)A = G`. -/
def IsPerfectOddBhSet {G : Type*} [AddCommGroup G] (r : ℕ) (A : Finset G) : Prop :=
  IsBhSet (2 * r - 1) A ∧ sumDiff r A = Set.univ

/-- For every `r ≥ 3`, every perfect `B_{2r-1}` set in a finite abelian group has fewer than
four elements. -/
theorem main :
    ∀ r : ℕ, 3 ≤ r → ∀ (G : Type) [AddCommGroup G] [Finite G] (A : Finset G),
      IsPerfectOddBhSet r A → A.card < 4 := by
  sorry

end OMA.S_perfect_odd_bh_sets_kovacevic
