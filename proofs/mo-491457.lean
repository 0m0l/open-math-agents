import OMAStatements.S_mo_491457
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491457.main) := by
  intro h
  obtain ⟨π, -, hu⟩ := h 5 (by norm_num) (by norm_num)
  have h1 : (⟨-1, 2⟩ : GaussianInt) = π := hu _ ⟨by decide, ⟨⟨0, 1⟩, by decide⟩⟩
  have h2 : (⟨-1, -2⟩ : GaussianInt) = π := hu _ ⟨by decide, ⟨⟨-1, 0⟩, by decide⟩⟩
  have := congrArg Zsqrtd.im (h1.trans h2.symm)
  simp at this
