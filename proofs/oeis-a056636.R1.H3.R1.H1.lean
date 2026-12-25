import OMAReductions.R_oeis_a056636_R1_H3_R1
import Mathlib

open OMA.S_oeis_a056636

theorem OMA.solution : OMA.R_oeis_a056636_R1_H3_R1.H1 := by
  have hall : ∀ i ∈ Finset.range terms.length, ∀ m ∈ Finset.range 201,
      m % 2 = 0 → terms.getD i 0 < m → i < r m := by
    decide +kernel
  intro i hi m hm_le ⟨k, hk⟩ hgt
  have hm_mod : m % 2 = 0 := by omega
  exact hall i (Finset.mem_range.mpr hi) m (Finset.mem_range.mpr (by omega)) hm_mod hgt
