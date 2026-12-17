import OMAStatements.S_mo_345253
import Mathlib

/-! Cantor's diagonal argument with constant maps, which are Scott continuous. -/

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote hs
  let S : Set ℕ := {n | n ∉ (denote n).1 ∅}
  have hc : ScottContinuous (fun _ : Set ℕ => S) := by
    intro d hd _ a _
    rw [Set.Nonempty.image_const hd]
    exact isLUB_singleton
  obtain ⟨k, hk⟩ := hs ⟨fun _ => S, hc⟩
  have h1 : (denote k).1 ∅ = S := by rw [hk]
  have h2 : k ∈ S ↔ k ∉ (denote k).1 ∅ := Iff.rfl
  rw [h1] at h2
  exact (iff_not_self h2).elim
