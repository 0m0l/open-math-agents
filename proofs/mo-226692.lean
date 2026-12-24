import OMAStatements.S_mo_226692
import Mathlib

/-!
H ≤ K gives K.index ∣ H.index, and H.index ≠ 0 since H has finite index, so the divisor is
at most H.index.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  have hd : K.index ∣ H.index := Subgroup.index_dvd_of_le h
  exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hd⟩
