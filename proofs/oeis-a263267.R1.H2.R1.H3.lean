import OMAReductions.R_oeis_a263267_R1_H2_R1

open OMA.S_oeis_a263267

/-- Strong induction: above the window, one step of `n ↦ n - d(n)` lands in `[r², m)`. -/
theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H3 := by
  intro bound r z hwin m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hlt : m < (r + 1) ^ 2
    · exact hwin m hm hlt
    · push_neg at hlt
      have hb := bound r m hlt
      have hpos : 0 < m := lt_of_lt_of_le (by positivity) hlt
      have hcard : 0 < (Nat.divisors m).card :=
        Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hpos.ne'⟩⟩
      have hlt' : A049820 m < m := by unfold A049820; omega
      obtain ⟨j, hj, hjz⟩ := ih (A049820 m) hlt' hb
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hjz
