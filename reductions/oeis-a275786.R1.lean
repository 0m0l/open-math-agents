import OMAStatements.S_oeis_a275786
import Mathlib

open OMA.S_oeis_a275786

/-!
# Reduction R1 for OEIS A275786

The conjecture is that `a(n) = ∏_{d ∣ n} T(d)`, with `T(d) = d (d + 1) / 2` the `d`-th
triangular number, is injective on `n ≥ 1` (see `OMA.S_oeis_a275786.main`).

We split the claim into two independent pieces:

* `H1` is the bounded range `1 ≤ n ≤ 25`: there the injectivity is a finite computation, and
  it is packaged as the single decidable equality `#(image a (Icc 1 25)) = 25` (the finite set
  of the first 25 values of `a` has no repeated entry).
* `H2` is the remaining, genuinely infinite part: as soon as one of the two arguments exceeds
  `25`, the values of `a` still differ.

Each of these is a mathematically meaningful statement about `a`. The reduction shows that they
together imply the full injectivity conjecture; no analytic or asymptotic input is hidden.
-/

namespace OMA.R_oeis_a275786_R1

/-- Bounded case: the values `a 1, a 2, …, a 25` are pairwise distinct (stated as a cardinality
of the image, which is exactly injectivity on that finite set). -/
def H1 : Prop :=
  ((Finset.Icc 1 25).image a).card = (Finset.Icc 1 25).card

/-- Unbounded case: if `a m = a n` with `m, n ≥ 1` and at least one of `m, n` bigger than `25`,
then `m = n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (25 < m ∨ 25 < n) → a m = a n → m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275786.main := by
  intro h1 h2 m n hm hn heq
  have hinj : Set.InjOn a ↑(Finset.Icc 1 25) := Finset.card_image_iff.mp h1
  by_cases hm25 : m ≤ 25
  · by_cases hn25 : n ≤ 25
    · exact hinj (by simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hm, hm25⟩)
        (by simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hn, hn25⟩) heq
    · exact h2 m n hm hn (Or.inr (by omega)) heq
  · exact h2 m n hm hn (Or.inl (by omega)) heq

end OMA.R_oeis_a275786_R1
