import OMAStatements.S_mo_176749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, -, -, hd⟩ := h ℝ Unit (fun _ => Set.univ) (fun _ => isOpen_univ)
    (Set.iUnion_const Set.univ) 2 (by norm_num) (by decide)
  have h2 := hd 0
  have h3 : Set.ncard {i : Unit | (0 : ℝ) ∈ F i} ≤ Set.ncard (Set.univ : Set Unit) :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have h4 : Set.ncard (Set.univ : Set Unit) = 1 := by simp [Set.ncard_univ]
  omega
