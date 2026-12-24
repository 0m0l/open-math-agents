import OMAReductions.R_oeis_a175424_R1
import Mathlib

open OMA.S_oeis_a175424 OMA.R_oeis_a175424_R1

theorem OMA.solution : OMA.R_oeis_a175424_R1.H1 := by
  refine ⟨33, ?_⟩
  dsimp only [a]
  have h4 : step^[4] 33 < 10 := by decide
  have hex : ∃ k : ℕ, step^[k] 33 < 10 := ⟨4, h4⟩
  rw [dif_pos hex]
  have hfind : Nat.find hex = 4 := by
    rw [Nat.find_eq_iff]
    refine ⟨h4, fun m hm => ?_⟩
    interval_cases m <;> decide
  rw [hfind]
  norm_num
