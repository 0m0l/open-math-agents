import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3
import Mathlib

namespace Erdos552Part2R3H1

private theorem solve_H1 : OMA.R_Erdos552_erdos_552_parts_ii_R3.H1 := by
  intro hcore c hc
  let k : ℕ := ⌈c⌉₊
  have hc_le : c ≤ (k : ℝ) := Nat.le_ceil c
  refine (hcore k).mono (fun n hn => ?_)
  set R : ℕ := SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
  have hreal : ((R + k - n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h1 : (((R + k - n) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h1
    exact h1
  have hsqrt : ((R + k - n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact hreal
  have hsub : (R : ℝ) + (k : ℝ) - (n : ℝ) ≤ ((R + k - n : ℕ) : ℝ) := by
    by_cases hle : n ≤ R + k
    · rw [Nat.cast_sub hle]
      push_cast
      linarith
    · have h0 : R + k - n = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero]
      have hlt : (R : ℝ) + (k : ℝ) < (n : ℝ) := by
        have : R + k < n := by omega
        exact_mod_cast this
      linarith
  change (R : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ) - c
  linarith

end Erdos552Part2R3H1

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R3.H1 :=
  Erdos552Part2R3H1.solve_H1
