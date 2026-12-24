import OMAReductions.R_oeis_a139004_R1
import Mathlib

/-!
# Knuth's phase set from a single returning point

It suffices to find one phase t whose mantissa returns arbitrarily close
to zero modulo one under doubling, with an irrational logarithm of the
local expansion factor. An exit from a long run supplies dyadic copies
of a nonzero offset. Factorials propagate these copies and an irrational
rotation then supplies all scales. The existence in H1 remains open.

Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace OMA.R_oeis_a139004_R1_H3_R1

open OMA.S_oeis_a139004

def H1 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let Omega := fun p : T => ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
  ¬ K.Countable → ∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T) ∧
    Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2))

def H2 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let Omega := fun p : T => ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
  (∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T) ∧
    Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2))) → K = Set.univ

theorem main : H1 → H2 → OMA.R_oeis_a139004_R1.H3 := by
  intro one two h
  exact two (one h)

end OMA.R_oeis_a139004_R1_H3_R1
