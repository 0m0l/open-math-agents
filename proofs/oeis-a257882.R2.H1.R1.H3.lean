import OMAReductions.R_oeis_a257882_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. The bounded selector implements the greedy rule.
-- Uses @Brean0’s structural lemmas in @hafidh561’s reduction #162411.

open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling

/- Uses the optimality alternatives of @Brean0, submitted in R2 by
@hafidh561. If the true step lies in the search window then the
corresponding finite extremum is attained at that step. -/
theorem OMA.solution : OMA.R_oeis_a257882_R2_H1_R1.H3 := by
  intro A D b h a L R
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rcases step_cases A D with ⟨ha, hn, hd, hx, hmax⟩ | ⟨hp, hd, hx, hempty, hmin⟩
  · have mem : step A D ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, by omega⟩, ha, hd, hx⟩
    rw [dif_pos (show L.Nonempty from ⟨_, mem⟩)]
    refine le_antisymm (Finset.le_max' _ _ mem) (Finset.max'_le L _ _ ?_)
    intro t ht
    obtain ⟨htb, htlow, htd, htx⟩ := Finset.mem_filter.mp ht
    have := (Finset.mem_Icc.mp htb).2
    exact hmax t htlow (by omega) htd htx
  · have none : ¬ L.Nonempty := by
      rintro ⟨t, ht⟩
      obtain ⟨htb, htlow, htd, htx⟩ := Finset.mem_filter.mp ht
      have := (Finset.mem_Icc.mp htb).2
      exact hempty t htlow (by omega) htd htx
    have mem : step A D ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi⟩, hd, hx⟩
    rw [dif_neg none, dif_pos (show R.Nonempty from ⟨_, mem⟩)]
    refine le_antisymm (Finset.le_min' R _ _ ?_) (Finset.min'_le _ _ mem)
    intro t ht
    obtain ⟨htb, htd, htx⟩ := Finset.mem_filter.mp ht
    have := (Finset.mem_Icc.mp htb).1
    exact hmin t (by omega) htd htx
