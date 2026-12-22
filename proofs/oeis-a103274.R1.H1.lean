import OMAReductions.R_oeis_a103274_R1
import Mathlib
-- Step oeis-a103274.R1.H1: hypothesis H1 of reduction oeis-a103274.R1
-- Credit: @ehsanmok

namespace A103274H1
def primeB (n : ℕ) : Bool := 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0

theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hm hdvd => ?_⟩
  rcases h.2 m hm with h2 | h2
  · interval_cases m
    · rw [zero_dvd_iff] at hdvd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h2

def check : Bool := (List.range 401).all fun p =>
  p < 7 || p % 2 == 0 || (List.range 20).any fun q => primeB q && primeB (p - 2 * q) && 2 * q < p

theorem check_ok : check = true := by decide +kernel

end A103274H1

open A103274H1

theorem OMA.solution : OMA.R_oeis_a103274_R1.H1 := by
  intro p hp hpr h7
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rcases hpr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  have hc := check_ok
  simp only [check, List.all_eq_true, List.mem_range] at hc
  have hp' := hc p (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at hp'
  rcases hp' with (h | h) | ⟨q, -, ⟨hq, hr⟩, hlt⟩
  · omega
  · omega
  · exact ⟨q, p - 2 * q, primeB_sound hq, primeB_sound hr, by omega⟩

