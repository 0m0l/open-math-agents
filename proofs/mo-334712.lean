import OMAStatements.S_mo_334712
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_334712.main := by
  intro C _ _ _
  letI : HasBinaryProducts C := hasBinaryProducts_of_hasTerminal_and_pullbacks C
  letI : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  let m : CartesianMonoidalCategory C := CartesianMonoidalCategory.ofHasFiniteProducts
  letI : CartesianMonoidalCategory C := m
  letI : BraidedCategory C := BraidedCategory.ofCartesianMonoidalCategory
  exact ⟨m, ⟨CartesianMonoidalCategory.toSymmetricCategory⟩⟩
