import OMAStatements.S_mo_309299
import Mathlib

open scoped ENNReal in
open OMA.S_mo_309299 in
theorem Y309299a {V : Type*} (w : V → V → ℝ≥0∞) (x y z : V) (p q : List V) :
    walkCost w x y (p ++ z :: q) = walkCost w x z p + walkCost w z y q := by
  induction p generalizing x with
  | nil => rfl
  | cons a rest ih =>
    show w x a + walkCost w a y (rest ++ z :: q) = (w x a + walkCost w a z rest) + walkCost w z y q
    rw [ih, add_assoc]

open scoped ENNReal in
open OMA.S_mo_309299 in
theorem Y309299b {V : Type*} (w : V → V → ℝ≥0∞) (x y z : V) :
    shortest w x y ≤ shortest w x z + shortest w z y := by
  unfold shortest
  apply ENNReal.le_iInf_add_iInf
  intro p q
  rw [← Y309299a]
  exact iInf_le _ _

open scoped ENNReal in
open OMA.S_mo_309299 in
theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  intro V _ w S h0 hsymm hfin x y
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := hfin x y
    exact lt_of_le_of_lt (iInf_le _ p) hp
  · apply le_antisymm
    · exact iInf_le (fun p => walkCost (terminalWeights w S) x y p) []
    · apply le_iInf
      intro L
      induction L generalizing x with
      | nil => exact le_rfl
      | cons z rest ih =>
        show shortest w x y ≤ terminalWeights w S x z + walkCost (terminalWeights w S) z y rest
        exact (Y309299b w x y z).trans (add_le_add le_rfl (ih z))
