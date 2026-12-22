import Mathlib

/-!
# A344717: a(n) = (3n - 9/2 - 1/n + 6/(n+1))*binomial(2n-2,n-1).

Source: https://oeis.org/A344717
Credit: @SpicyTrading

The entry (offset 2; data 6, 34, 169, 791, 3576, 15807, 68783, 295867, ...) says: "Conjecture: These
are the number of linear intervals in the tilting posets of type B_n. An interval is linear if it is
isomorphic to a total order." It reports a check up to the term 295867 (n = 9). Its only
cross-reference is A344136 (type A, the Tamari lattices). The entry A344728, the same conjecture
for type D, lists the family: A344136, A344717, A344728 for the tilting posets and A344136,
A344228, A344321 for the Cambrian lattices.

Formalization choices.

* The setting is the one of the statement `oeis-a344228` (Cambrian lattices of type B_n). The
  Coxeter group of type B_n is Mathlib's `(CoxeterMatrix.B n).Group` with its Coxeter system and
  length function `ℓ`. A Coxeter element is given by a word `c` that lists every simple generator
  exactly once (`c.Nodup`, `c.length = n`). The right weak order is
  `u ≤ w ↔ ℓ u + ℓ (u⁻¹ * w) = ℓ w` (a reduced word of u is a prefix of a reduced word of w).
  An element w is c-sortable (N. Reading) when it has a reduced word `c_{K₁} c_{K₂} ... c_{Kₚ}`
  with `K₁ ⊇ K₂ ⊇ ... ⊇ Kₚ`, where `c_K` is the subword of `c` made of the letters in `K`. The
  c-sortable elements with the weak order form the Cambrian lattice.
* The tilting poset. Mathlib has no tilting modules and the entry does not define the posets, so
  a combinatorial model is used. This is a modelling choice. For a hereditary algebra given by a
  Dynkin quiver, the support tilting modules ordered by their torsion classes form the Cambrian
  lattice (Ingalls and Thomas, Noncrossing partitions and representations of quivers), and the
  tilting modules are the sincere ones. They correspond to the c-sortable elements with full
  support, those in which every simple generator occurs (`FullSupport`: every reduced word
  contains every generator). The tilting poset for the word `c` is taken to be this set with the
  order induced from the weak order. Type B is not simply laced: the algebra is then given by a
  valued quiver, and no reference for that case was checked for this file. For type B the
  identification rests on the second computation below.
* Every Coxeter element. The entry does not say which Coxeter element (orientation) is meant, and
  `main` is stated for every word `c`. This is the strongest reading. The posets for different
  `c` are in general not isomorphic (for n = 3 they have 45 or 49 comparable pairs), so `main`
  includes the claim that the count does not depend on `c`. It was chosen because the entry
  singles out no `c`, because the companion statements `oeis-a344228` and `oeis-a344728` are
  stated for every orientation, and because the computations below found no dependence on `c`.
  According to the summary of C. Chenevière's thesis (Enumerative study of intervals in lattices
  of Tamari type, HAL tel-04255439; only its summary was read for this file), the posets of
  tilting modules depend on a Coxeter element, the formulas for types B and D (Conjecture 7.3.7
  there) are due to F. Chapoton, and the independence of the Coxeter element is conjectured too.
* An interval `[x, y]` (x ≤ y, both in the poset) is linear when any two elements of the poset
  lying in it are comparable. Trivial intervals `x = y` count: they are 3 of the 6 for n = 2.
* The formula is stated in ℚ as the entry gives it. The range is n ≥ 2, the entry's offset; at
  n = 1 the expression is 1/2.

Evidence (computations, not proofs).

* A Python port of exactly these definitions, on signed permutations with lengths found by
  breadth-first search, gives 6, 34, 169, 791 for n = 2, ..., 5 for every word `c`; 3576 for
  n = 6 for one word in each of the 32 commutation classes; 15807 for n = 7 for four words.
* Controls: with the left weak order the word 0, 1, ..., n-1 gives 5, 28, 147, 712 instead, and
  without `FullSupport` every orientation gives 17, 84, 393, 1778, the terms of A344228.
* A second model that uses neither the group nor sortable elements: sets of n positive roots that
  are pairwise Ext-orthogonal for the Euler form of the valued quiver of type B_n or C_n, ordered
  by inclusion of the torsion classes they generate. It gives the same numbers, and the same
  numbers of linear intervals of each height, for every orientation and n = 2, ..., 6.
-/

namespace OMA.S_oeis_a344717

/-- The Coxeter group of type `B_n` (Mathlib's presentation; simple generators indexed by `Fin n`,
with the label 4 between the generators `n - 2` and `n - 1`). -/
abbrev W (n : ℕ) : Type := (CoxeterMatrix.B n).Group

/-- Its Coxeter system. -/
abbrev cox (n : ℕ) : CoxeterSystem (CoxeterMatrix.B n) (W n) := (CoxeterMatrix.B n).toCoxeterSystem

/-- The right weak order: `ℓ u + ℓ (u⁻¹ w) = ℓ w`. -/
def WeakLE {n : ℕ} (u w : W n) : Prop :=
  (cox n).length u + (cox n).length (u⁻¹ * w) = (cox n).length w

/-- The word `c_{K₁} c_{K₂} ... c_{Kₚ}`, where `c_K` keeps the letters of `c` that lie in `K`. -/
def blockWord {n : ℕ} (c : List (Fin n)) (Ks : List (Finset (Fin n))) : List (Fin n) :=
  Ks.flatMap fun K => c.filter fun i => decide (i ∈ K)

/-- `w` is `c`-sortable: it has a reduced word `c_{K₁} c_{K₂} ... c_{Kₚ}` with
`K₁ ⊇ K₂ ⊇ ... ⊇ Kₚ`. -/
def Sortable {n : ℕ} (c : List (Fin n)) (w : W n) : Prop :=
  ∃ Ks : List (Finset (Fin n)), Ks.Pairwise (fun A B => B ⊆ A) ∧
    (cox n).IsReduced (blockWord c Ks) ∧ (cox n).wordProd (blockWord c Ks) = w

/-- `w` has full support: every reduced word of `w` contains every simple generator. -/
def FullSupport {n : ℕ} (w : W n) : Prop :=
  ∀ ω : List (Fin n), (cox n).IsReduced ω → (cox n).wordProd ω = w → ∀ i : Fin n, i ∈ ω

/-- The elements of the tilting poset for the Coxeter word `c`: the `c`-sortable elements with full
support. -/
def Tilting {n : ℕ} (c : List (Fin n)) (w : W n) : Prop :=
  Sortable c w ∧ FullSupport w

/-- `[x, y]` is a linear interval of the tilting poset: `x ≤ y` are in the poset and any two
elements of the poset between them are comparable. -/
def LinearInterval {n : ℕ} (c : List (Fin n)) (x y : W n) : Prop :=
  Tilting c x ∧ Tilting c y ∧ WeakLE x y ∧
    ∀ u v : W n, Tilting c u → Tilting c v → WeakLE x u → WeakLE u y → WeakLE x v → WeakLE v y →
      WeakLE u v ∨ WeakLE v u

/-- A344717 (conjecture): for every `n ≥ 2` and every Coxeter element of type `B_n`, the number of
linear intervals of the tilting poset is `(3n - 9/2 - 1/n + 6/(n+1)) * binomial(2n-2, n-1)`. -/
theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ c : List (Fin n), c.Nodup → c.length = n →
    (({p : W n × W n | LinearInterval c p.1 p.2}.ncard : ℕ) : ℚ) =
      (3 * (n : ℚ) - 9 / 2 - 1 / (n : ℚ) + 6 / ((n : ℚ) + 1)) *
        (Nat.choose (2 * n - 2) (n - 1) : ℚ) := by
  sorry

end OMA.S_oeis_a344717
