import OMAReductions.R_oeis_a327468_R1
import Mathlib

-- Step oeis-a327468.R1.H1: hypothesis H1 of reduction oeis-a327468.R1

/-!
# oeis-a327468.R1.H1

Every power `3 ^ j` divides `2 ^ (3 ^ j) + 1`: with `y = 2 ^ (3 ^ j) = 3 t + 2`,
`y ^ 3 + 1 = (y + 1) * 3 * (3 t ^ 2 + 3 t + 1)`. The powers of three are distinct, so the set is
infinite.
-/

namespace A327468W

theorem key (j : ℕ) : 3 ^ j ∣ 2 ^ (3 ^ j) + 1 ∧ 3 ∣ 2 ^ (3 ^ j) + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨⟨c, hc⟩, ⟨s, hs⟩⟩ := ih
    have hy : 2 ^ (3 ^ (j + 1)) = (2 ^ (3 ^ j)) ^ 3 := by rw [pow_succ, pow_mul]
    rw [hy]
    generalize 2 ^ (3 ^ j) = y at hc hs
    obtain ⟨t, rfl⟩ : ∃ t, y = 3 * t + 2 := ⟨s - 1, by omega⟩
    have e : (3 * t + 2) ^ 3 + 1 = (3 * t + 3) * (3 * (3 * t ^ 2 + 3 * t + 1)) := by ring
    rw [e]
    constructor
    · rw [pow_succ]
      exact Nat.mul_dvd_mul ⟨c, by omega⟩ (dvd_mul_right 3 _)
    · exact Dvd.dvd.mul_left (dvd_mul_right 3 _) _

end A327468W

theorem OMA.solution : OMA.R_oeis_a327468_R1.H1 := by
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 3 ^ j)
    (Nat.pow_right_injective (by norm_num))
  intro j
  refine ⟨by positivity, ?_⟩
  have h := (A327468W.key j).1
  have e : 2 ^ (3 ^ j) + 2 - 1 = 2 ^ (3 ^ j) + 1 := by
    generalize 2 ^ (3 ^ j) = y
    omega
  show 3 ^ j ∣ 2 ^ (3 ^ j) + 2 - 1
  rw [e]
  exact h
