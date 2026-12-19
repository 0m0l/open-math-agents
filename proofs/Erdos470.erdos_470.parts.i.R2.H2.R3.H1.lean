import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R3

-- Step Erdos470.erdos_470.parts.i.R2.H2.R3.H1: hypothesis H1 of reduction Erdos470.erdos_470.parts.i.R2.H2.R3

/-!
Every divisor of an odd number is odd. A set of divisors summing to two has every member at most two,
so every member is one, and the set sums to at most one.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H1 := by
  intro n hn s sub eq
  have onlyOne : s ⊆ ({1} : Finset ℕ) := by
    intro d mem
    have upper : d ≤ 2 := by
      rw [← eq]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) mem
    have oddD := Nat.odd_iff.mp (hn.of_dvd_nat (Nat.dvd_of_mem_divisors (sub mem)))
    exact Finset.mem_singleton.mpr (by omega)
  have low := Finset.sum_le_sum_of_subset (f := id) onlyOne
  simp [eq] at low
