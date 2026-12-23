import OMAStatements.S_mo_515546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  constructor
  · intro hp
    have hd : k ∣ Nat.factorial n + k := dvd_add (Nat.dvd_factorial (by omega) hk.2) dvd_rfl
    rcases hp.eq_one_or_self_of_dvd k hd with h | h
    · omega
    · have := Nat.factorial_pos n; omega
  · intro hp
    have hq := Nat.minFac_prime (show k ≠ 1 by omega)
    have hle : k.minFac ≤ k := Nat.minFac_le (by omega)
    have hd1 : k.minFac ∣ primorial n := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq⟩
    have hd : k.minFac ∣ primorial n + k := dvd_add hd1 (Nat.minFac_dvd k)
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact hq.one_lt.ne' h
    · have := primorial_pos n; omega
