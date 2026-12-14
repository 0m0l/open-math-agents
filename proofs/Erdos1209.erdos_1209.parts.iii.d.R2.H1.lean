import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2
import Mathlib.NumberTheory.Fermat

/-!
Erdős 1209(iii)(d), https://www.erdosproblems.com/1209, reduction by Wrosoly.
Shift by one to obtain Fermat numbers. The classical Lucas restriction on
their prime factors is formalized in Mathlib.NumberTheory.Fermat by
Moritz Firsching, Ralf Stephan and Mathlib contributors.
-/

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H1 := by
  refine ⟨1, Set.Ioi 1, Set.Ioi_infinite 1, ?_⟩
  intro k hk p hp hpk hsq
  have hd : p ∣ Nat.fermatNumber k := by
    rw [Nat.fermatNumber, Nat.add_comm]
    exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  obtain ⟨a, ha⟩ := Nat.fermat_primeFactors_one_lt k p hk hp hd
  have hpos : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, zero_mul, zero_add] at ha
    exact hp.ne_one ha
  have hbound : 2 ^ (k + 2) ≤ a * 2 ^ (k + 2) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (k + 2)) hpos
  have hg : k + 2 < 2 ^ (k + 2) := Nat.lt_pow_self (by decide)
  omega
