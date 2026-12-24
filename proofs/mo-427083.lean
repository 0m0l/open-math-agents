import OMAStatements.S_mo_427083
import Mathlib

/-!
The statement is false. Take for `P` the six finsets of `Fin 4` given by empty, {0}, {1}, {2},
{0,1,2}, {0,1,3} ordered by inclusion, `I = J = Bool` and `F i j = {2}` for `j = true`,
`F i false = {0,1,2}` or `{0,1,3}`. The whole family has infimum the empty set, but the
infimum over `i` at `j = false` would have to contain 0 and 1 and lie in both {0,1,2} and
{0,1,3}, which no element of `P` does.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427083.main) := by
  intro h
  obtain ⟨L, hL, -⟩ := (h Bool Bool
      {s : Finset (Fin 4) // s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1, 2} ∨ s = {0, 1, 3}}
      (fun i j => if j then ⟨{2}, by decide⟩ else
        if i then ⟨{0, 1, 2}, by decide⟩ else ⟨{0, 1, 3}, by decide⟩)).mp
    ⟨⟨∅, by decide⟩, fun x => ⟨fun hx i j => by
      have e : x.val = ∅ := Finset.subset_empty.mp hx
      show x.val ⊆ _
      rw [e]
      exact Finset.empty_subset _, fun hx => by
      intro a ha
      have m2 : a ∈ ({0, 1, 3} : Finset (Fin 4)) := hx false false ha
      have m3 : a ∈ ({2} : Finset (Fin 4)) := hx true true ha
      rw [Finset.mem_singleton] at m3
      subst m3
      exact absurd m2 (by decide)⟩⟩
  have hLL := (hL L).mp le_rfl
  have hC : (L false).val ⊆ ({0, 1, 2} : Finset (Fin 4)) := hLL true false
  have hD : (L false).val ⊆ ({0, 1, 3} : Finset (Fin 4)) := hLL false false
  have hA : ({0} : Finset (Fin 4)) ⊆ (L false).val :=
    (hL (fun j => if j then ⟨∅, by decide⟩ else ⟨{0}, by decide⟩)).mpr
      (fun i j => by cases i <;> cases j <;> (show (_ : Finset (Fin 4)) ⊆ _; decide)) false
  have hB : ({1} : Finset (Fin 4)) ⊆ (L false).val :=
    (hL (fun j => if j then ⟨∅, by decide⟩ else ⟨{1}, by decide⟩)).mpr
      (fun i j => by cases i <;> cases j <;> (show (_ : Finset (Fin 4)) ⊆ _; decide)) false
  have hs := (L false).property
  generalize (L false).val = s at hA hB hC hD hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hA hB hC hD <;> decide
