import OMAStatements.S_mo_286594
import Mathlib

/-!
Let t be the image of s under complement; it has the same size as s. Both lie in a universe of
2^n sets, so by inclusion-exclusion s and t meet. A common element is a = bᶜ with a, b in s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  have ht : (s.image compl).card = s.card := Finset.card_image_of_injective _ compl_injective
  have hu : (s ∪ s.image compl).card ≤ 2 ^ n := (Finset.card_le_univ _).trans_eq (by simp)
  have hi := Finset.card_union_add_card_inter s (s.image compl)
  have hne : (s ∩ s.image compl).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_inter, Finset.mem_image] at ha
  obtain ⟨has, b, hb, rfl⟩ := ha
  exact ⟨bᶜ, has, b, hb, fun _ => Finset.mem_compl⟩
