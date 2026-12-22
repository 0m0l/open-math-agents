import OMAStatements.S_oeis_a121860
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open OMA.S_oeis_a121860

theorem OMA.solution : type_of% @OMA.S_oeis_a121860.main := by
  intro k hk
  refine ⟨2*k+4, fun n hn => ?_⟩
  have hs : k ∣ ∑ d ∈ (n.divisors.erase 1).erase n, term n d := Finset.dvd_sum fun d hd => by
    simp only [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hdn, hd1, ⟨m, rfl⟩, -⟩ := hd
    rcases m with _|_|v; simp at hn; simp at hdn
    rcases d with _|_|u; simp at hn; simp at hd1
    unfold term
    rw [Nat.mul_div_cancel_left _ (by omega)]
    exact (Nat.dvd_factorial (by omega) le_rfl).trans (Nat.dvd_div_of_mul_dvd (((mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add _ _) _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans (Nat.factorial_dvd_factorial (by nlinarith [Nat.zero_le (u*v)]))))
  unfold value
  rw [← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.2 (by omega)), ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors_self n (by omega)⟩), Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hs]
  simp [term, Nat.div_self (by omega : 0 < n), Nat.div_self (Nat.factorial_pos n), Nat.mod_eq_of_lt (by omega : 2 < k)]
