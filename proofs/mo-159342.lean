import OMAStatements.S_mo_159342
import Mathlib

/-!
MathOverflow 159342. The displayed equality is Burnside's lemma for the action of the automorphism group
of the lattice graph on the vertex subsets of size k1: the sum of the numbers of fixed subsets over all
automorphisms equals the number of orbits times the order of the group.
-/

open OMA.S_mo_159342 in
theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 k2 _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group _ _
