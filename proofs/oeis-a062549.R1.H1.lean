import OMAReductions.R_oeis_a062549_R1
import Mathlib

namespace OMA.P062549

open OMA.S_oeis_a062549

theorem S_ge (n : ℕ) : 2 ≤ S (n + 1) := by
  unfold S
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : 0 < (n + 1).factorial := Nat.factorial_pos _
  have h2 : 0 < n.factorial := Nat.factorial_pos _
  omega

end OMA.P062549

open OMA.S_oeis_a062549 in
-- The largest prime factor P of S n is attained (the set of prime factors is nonempty and bounded),
-- so P is a prime dividing S n. Any m with S n ∣ m! then has P ∣ m!, hence P ≤ m; and P itself
-- qualifies by hypothesis, so the infimum is exactly P.
theorem OMA.solution : OMA.R_oeis_a062549_R1.H1 := by
  intro n hn hdiv
  have hS : 2 ≤ S n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact OMA.P062549.S_ge k
  have hne : {p : ℕ | p.Prime ∧ p ∣ S n}.Nonempty :=
    ⟨Nat.minFac (S n), Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ S n} :=
    ⟨S n, fun p hp => Nat.le_of_dvd (by omega) hp.2⟩
  have hP : largestPrimeFactor (S n) ∈ {p : ℕ | p.Prime ∧ p ∣ S n} := Nat.sSup_mem hne hbdd
  have hmem : largestPrimeFactor (S n) ∈ {m : ℕ | S n ∣ m.factorial} := hdiv
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have h := Nat.sInf_mem (⟨_, hmem⟩ : {m : ℕ | S n ∣ m.factorial}.Nonempty)
    exact (hP.1.dvd_factorial).1 (hP.2.trans h)
