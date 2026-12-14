import OMAReductions.R_oeis_a354532_R1_H3_R1
import Mathlib

open OMA.S_oeis_a354532

lemma key : ∀ k ∈ Finset.range 50, k % 2 = 1 → ¬ 3 ∣ k → ¬ 5 ∣ k → k ≠ 1 → ¬ k.Prime → k = 49 := by
  decide +kernel

lemma no49 : ¬ A354532 49 := by
  rintro ⟨_, _, hA⟩
  have h1 : (127 : ℕ) ∣ 2 * (2 ^ 49 - 1) := by decide +kernel
  have hs := hA 127 (by norm_num) h1
  have hN : (62874848207 : ℕ) ∣ 2 * (2 ^ 49 - 1) + 127 := by decide +kernel
  have hq : (Nat.minFac 62874848207).Prime := Nat.minFac_prime (by norm_num)
  have hqd : Nat.minFac 62874848207 ∣ 62874848207 := Nat.minFac_dvd _
  have hbig : ∀ p ≤ 127, p.Prime → ¬ p ∣ 62874848207 := by decide +kernel
  have hle := hs _ hq (dvd_trans hqd hN)
  exact hbig _ hle hq hqd

theorem OMA.solution : OMA.R_oeis_a354532_R1_H3_R1.H1 := by
  intro k hodd h3 h5 hk1 hk hA
  by_contra hp
  have := key k (Finset.mem_range.2 hk) (Nat.odd_iff.1 hodd) h3 h5 hk1 hp
  subst this
  exact no49 hA
