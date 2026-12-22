import OMAStatements.S_mo_197787
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  intro h
  have hs := h 3 4 (by norm_num) (by norm_num)
  have h0 : (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) :
      OMA.S_mo_197787.Overlap ⧸ OMA.S_mo_197787.boundaries ((4:ℕ) - 2 * ((3:ℕ):ℤ))) = 0 :=
    Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hle : OMA.S_mo_197787.boundaries ((4:ℕ) - 2 * ((3:ℕ):ℤ)) ≤
      LinearMap.ker (Finsupp.lapply (R := ℂ) (-1 : ℤ)) := by
    unfold OMA.S_mo_197787.boundaries
    rw [Submodule.span_le]
    rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · simp [Finsupp.single_apply] <;> omega
    · simp [Finsupp.single_apply] <;> omega
  have := hle h0
  simp at this
