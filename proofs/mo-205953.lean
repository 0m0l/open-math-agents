import OMAStatements.S_mo_205953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have mono : StrictMono (fun n : ℕ => 2*n^3+1) := by
    intro a b h
    simp only
    have := Nat.pow_lt_pow_left h (by norm_num : 3 ≠ 0)
    omega
  refine ⟨?_, fun n => mono.le_iff_le⟩
  unfold OMA.S_mo_205953.values
  rw [Finset.card_image_of_injective _ mono.injective]
  simp
