import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1_H3_R2
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R1.H3.R2.H1`

Two-adic valuation of a Fermat-type seed. For an odd prime `p`, every power `p ^ e` is odd, so `2` divides
`1 + p ^ e`. The exact exponent comes from mod 4: `p % 4` is 1 or 3 and in both cases `p ^ 2 % 4 = 1`, so
`p ^ e % 4 = 1` (even exponent: `p ^ e = (p ^ 2) ^ k`; odd case: the hypothesis `p % 4 = 1`). Then
`(1 + p ^ e) % 4 = 2`, so `2` divides exactly once: `padicValNat_dvd_iff_of_ne_one` gives `1 <= v` from
`2 ∣ 1 + p ^ e` and `¬ 2 <= v` from `¬ 4 ∣ 1 + p ^ e`, and `Nat.factorization_def` is the bridge.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R1_H3_R2.H1 := by
  intro p e hp h2 hex
  have ho : Odd (p ^ e) := (Nat.Prime.odd_of_ne_two hp h2).pow
  obtain ⟨m, hm⟩ := ho
  have hdvd : 2 ∣ 1 + p ^ e := ⟨m + 1, by rw [hm]; ring⟩
  have h1 : p % 2 = 1 := (Nat.odd_iff (n := p)).mp (Nat.Prime.odd_of_ne_two hp h2)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have lt := Nat.mod_lt p (by decide : 0 < 4)
    omega
  have hsq : p ^ 2 % 4 = 1 := by
    rcases hp4 with hA | hB
    . rw [Nat.pow_two, Nat.mul_mod, hA]
    . rw [Nat.pow_two, Nat.mul_mod, hB]
  have key : p ^ e % 4 = 1 := by
    rcases hex with he | hh
    . obtain ⟨k, hk⟩ := he
      have h2k : e = 2 * k := by omega
      rw [h2k, Nat.pow_mul, Nat.pow_mod, hsq]
      simp
    . rw [Nat.pow_mod, hh]
      simp
  have h20 : (1 + p ^ e) % 4 = 2 := by omega
  have hn4 : ¬ 4 ∣ 1 + p ^ e := by
    intro h
    have hmod := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have hge : 1 ≤ padicValNat 2 (1 + p ^ e) :=
    ((padicValNat_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) 1 (1 + p ^ e)).mp
      (by simpa using hdvd)).resolve_left (by omega)
  have hn2 : ¬ 2 ≤ padicValNat 2 (1 + p ^ e) := by
    intro hc
    exact hn4 ((padicValNat_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) 2 (1 + p ^ e)).mpr (Or.inr hc))
  have hlt : padicValNat 2 (1 + p ^ e) < 2 := by omega
  rw [Nat.factorization_def (1 + p ^ e) Nat.prime_two]
  omega
