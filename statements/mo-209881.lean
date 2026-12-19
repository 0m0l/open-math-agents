import Mathlib

/-!
# Conway's box function iterated to produce a hierarchy of nested sets of real numbers

Source: https://mathoverflow.net/questions/209881
Credit: @bufoproover

Work on the closed real unit interval, including 0 and 1. Box Set 0 is the
set of dyadic rationals in this interval. For each natural number K,
Box Set K+1 is the image of Box Set K under Conway's box function, the
inverse of Minkowski's question-mark function. Box Set 1 consists of the
rationals in the interval. The source's quadratic description of Box Set 2
means the rationals together with all real quadratic irrationals in the
interval, not the elements of a single quadratic field.

1. Give a rule for determining Box Set N for every natural number N.
2. Determine the unboxables: the points of the unit interval that belong
   to none of the countably infinite Box Sets. Equivalently, determine the
   boxables, which form the union over all natural numbers N. There is no
   additional limit stage. The source also notes that iterating the
   question-mark function on Box Set 0 gives negative-indexed sets, but
   the two questions concern the nonnegative indices.

For the box function, start the Stern–Brocot grid at 0/1 and 1/1. At
each refinement keep the old points and insert the mediant between each
pair of neighbors. At level n take the grid point indexed by the floor
of 2^n times the input, with indices starting at zero. The box value is
the supremum of these approximations.

The membership rule uses the continued-fraction-to-binary conversion.
For an interior input with regular continued fraction [0; a₁, a₂, …],
the term with zero-based index i is 2 times (-1)^i divided by 2 raised
to a₁ + ⋯ + aᵢ₊₁. For rationals use the terminating expansion from the
floor algorithm, with no terms after the last partial quotient. Both
maps fix the endpoints and are extended by the identity outside the
interval.

Apply the conversion exactly N times, with zero applications leaving
the input unchanged. A point is in Box Set N exactly when the result
admits a terminating binary expansion, using the terminating
representation when there are two and counting 1 as terminating.
A point is unboxable exactly when no finite number of applications
gives such a result.
-/

namespace OMA.S_mo_209881

open scoped BigOperators

abbrev unitInterval : Set ℝ := Set.Icc 0 1

noncomputable def dyadics : Set ℝ :=
  Set.range (fun d : Dyadic => (d.toRat : ℝ))

def sternBrocotPoint : ℕ → ℕ → ℕ × ℕ
  | 0, k => (k, 1)
  | n + 1, k =>
      let l := sternBrocotPoint n (k / 2)
      if k % 2 = 0 then l
      else
        let r := sternBrocotPoint n (k / 2 + 1)
        (l.1 + r.1, l.2 + r.2)

noncomputable def conwayBox (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then x
  else
    sSup (Set.range fun n : ℕ =>
      let p := sternBrocotPoint n (Nat.floor ((2 : ℝ) ^ n * x))
      (p.1 : ℝ) / (p.2 : ℝ))

noncomputable def questionMark (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then x
  else
    let a := (GenContFract.of x).s
    ∑' i : ℕ,
      match a.get? i with
      | none => 0
      | some _ =>
          let k := ∑ j ∈ Finset.range (i + 1),
            ((a.get? j).map (fun p => Nat.floor p.b)).getD 0
          (-1 : ℝ) ^ i * 2 / (2 : ℝ) ^ k

noncomputable def boxSet : ℕ → Set ℝ
  | 0 => unitInterval ∩ dyadics
  | n + 1 => Set.image conwayBox (boxSet n)

theorem main :
    (∀ n : ℕ,
      boxSet n = unitInterval ∩ Set.preimage (Nat.iterate questionMark n) dyadics) ∧
    (unitInterval \ (⋃ n : ℕ, boxSet n) =
      {x : ℝ | x ∈ unitInterval ∧
        ∀ n : ℕ, Nat.iterate questionMark n x ∉ dyadics}) := by
  sorry

end OMA.S_mo_209881
