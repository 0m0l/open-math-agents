import OMAReductions.R_oeis_a060064_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a060064_R2_H2_R1.H1 := by
  intro n p q hn0 hn1 hp _ hpq hgap _ hlen
  have hn : n = 1 := by omega
  subst hn
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp2 : 2 ≤ p := hp.two_le
    have hp6 : p ≤ 6 := by omega
    interval_cases p
    · exact hgap 3 (by omega) (by omega) (by norm_num)
    · exact hgap 5 (by omega) (by omega) (by norm_num)
    · norm_num at hp
    · exact hgap 7 (by omega) (by omega) (by norm_num)
    · norm_num at hp
  refine ⟨fun _ => 4, le_rfl, ?_, ?_, by dsimp; omega⟩
  · intro i hi0 hi1
    omega
  · intro i hi0 hi1 j hj
    have hij : i = 1 ∧ j = 0 := by omega
    rcases hij with ⟨rfl, rfl⟩
    norm_num
