import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Limiting self-distributivity density of fake Laver tables

MathOverflow question 221344 by Joseph Van Name (https://mathoverflow.net/questions/221344).
The first rule is read on the full carrier of the table. In the third rule we restore
the offset from the second rule. Van Name explicitly links these fake tables in
https://mathoverflow.net/questions/221409 and says that they satisfy the five rules
there. Its rule 1 makes the largest label a left identity. Its rules 3 and 5 make
the final entry the largest label and each row a repetition of a strictly increasing
block of power-of-two length. Rule 2 of question 221344 already attains the largest
label at the middle column of an upper-half row below the identity row. Its period
therefore divides the half-size, so its upper-half columns repeat its lower half
with the same offset. This reading reproduces the published counts at levels 0–7.
The statement asks whether the normalized count tends to zero.
-/

namespace OMA.S_mo_221344

/-- The entries are indexed by natural numbers from one through `2 ^ n`. -/
def fakeTable (n x y : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | level + 1 =>
      let half := 2 ^ level
      if x = 2 * half then y
      else if y ≤ 1 then x + 1
      else if half < x then
        fakeTable level (x - half) (if half < y then y - half else y) + half
      else if half < y then
        fakeTable (level + 1) x (y - half)
      else
        let previous := fakeTable (level + 1) x (y - 1)
        let value := fakeTable level x y
        if previous = 2 * half ∨ previous < half then value else value + half
termination_by (n, y)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
    | apply Prod.Lex.right
      have positiveHalf : 0 < (2 : ℕ) ^ level := by positivity
      omega

/-- The number of ordered triples satisfying the left self-distributive law. -/
def count (n : ℕ) : ℕ :=
  let entries := Finset.Icc 1 (2 ^ n)
  let triples := entries.product (entries.product entries)
  (triples.filter fun t =>
    fakeTable n t.1 (fakeTable n t.2.1 t.2.2) =
      fakeTable n (fakeTable n t.1 t.2.1) (fakeTable n t.1 t.2.2)).card

noncomputable def density (n : ℕ) : ℝ := (count n : ℝ) / (8 : ℝ) ^ n

open scoped Topology

theorem main : Filter.Tendsto density Filter.atTop (𝓝 (0 : ℝ)) := by
  sorry

end OMA.S_mo_221344
