import Mathlib

/-!
# Computing the zeta transform of a Boolean function: Space-time tradeoff

Source: https://mathoverflow.net/questions/386352
Credit: @marcusbuffett

There is a streamed algorithm for the Boolean zeta transform with time
O((5/2)^n) and auxiliary space O((3/2)^n) in the black-box word model.
It splits the coordinates into two blocks. For each output mask in
the first block it fills one table, indexed by the second-block masks,
then streams the second-block subset sums from that table. The costs
count the terms traversed by both stages and the number of table cells.
-/

namespace OMA.S_mo_386352

open Finset

abbrev Mask (m : ℕ) := Finset (Fin m)

def zeta {m k : ℕ} (f : Mask m × Mask k → ZMod 2) (y : Mask m × Mask k) : ZMod 2 :=
  ∑ x ∈ y.1.powerset ×ˢ y.2.powerset, f x

def row {m k : ℕ} (f : Mask m × Mask k → ZMod 2) (s : Mask m) (v : Mask k) : ZMod 2 :=
  ∑ u ∈ s.powerset, f (u, v)

def emit {k : ℕ} (table : Mask k → ZMod 2) (t : Mask k) : ZMod 2 :=
  ∑ v ∈ t.powerset, table v

def operations (m k : ℕ) : ℕ :=
  ∑ s : Mask m,
    ((∑ _ : Mask k, s.powerset.card) + ∑ t : Mask k, t.powerset.card)

def cells (k : ℕ) : ℕ := Fintype.card (Mask k)

theorem main :
  ∀ n : ℕ, ∃ m k : ℕ, m + k = n ∧
    (∀ (f : Mask m × Mask k → ZMod 2) (y : Mask m × Mask k),
      emit (row f y.1) y.2 = zeta f y) ∧
    (operations m k : ℝ) ≤ 3 * (5 / 2 : ℝ) ^ n ∧
    (cells k : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  sorry

end OMA.S_mo_386352
