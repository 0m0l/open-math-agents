import OMAStatements.S_mo_176749
import Mathlib

/-! Disproof. Take `X = ι = Unit`, the cover `U _ = univ` and `d = 2`; the hypotheses hold since
`card ι = 1 ≤ 2`. But for the single point `x`, the set `{i | x ∈ F i}` is a subset of `Unit`, so
its cardinality is at most `1 < 2 = d`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, -, -, h2⟩ := h Unit Unit (fun _ => Set.univ) (fun _ => isOpen_univ)
    (Set.iUnion_const _) 2 (by norm_num) (by simp)
  have h3 := h2 ()
  have h4 : Set.ncard {i : Unit | () ∈ F i} ≤ 1 := by
    calc Set.ncard {i : Unit | () ∈ F i} ≤ Nat.card Unit := Set.ncard_le_card _
      _ = 1 := Nat.card_unique
  omega
