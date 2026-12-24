import OMAReductions.R_oeis_a229461_R1

/-!
# Small congruence witnesses for the twice-prime pentagon branch

For odd k, suppose an odd c satisfies c^2 < k and an even y satisfies
0 < y < c with c dividing k + y^2. The odd complementary factor t then
exceeds c. Set z = (t - c)/2 and x = c + z. This gives
x^2 = k + y^2 + z^2 with y + z < x.

This is a formal arithmetic witness in the classical small-divisor
approach to the problem, not a resolution of the possible idoneal
exception (Hertel–Richter, DOI 10.1007/s00454-014-9576-7).
-/

namespace OMA.R_oeis_a229461_R1_H2_R1

open OMA.S_oeis_a229461
open OMA.R_oeis_a229461_R1 (not_noPentagon_of_exists)

private def SmallWitness (k : ℕ) : Prop :=
  ∃ c y : ℕ, Odd c ∧ c ^ 2 < k ∧ 0 < y ∧ y < c ∧ Even y ∧ c ∣ k + y ^ 2

private theorem from_small_witness {k : ℕ} (hk : Odd k) (hs : SmallWitness k) :
    ¬ NoPentagon k := by
  obtain ⟨c, y, hcodd, hcsq, hypos, hyc, hy, t, ht⟩ := hs
  have htot : Odd (k + y ^ 2) := hk.add_even (by
    rw [pow_two]
    exact hy.mul_right y)
  have htodd : Odd t := Odd.of_dvd_nat htot ⟨c, by rw [ht, Nat.mul_comm]⟩
  have hct : c < t := by
    by_contra! h
    have hh := Nat.mul_le_mul_left c h
    rw [← ht, ← pow_two] at hh
    omega
  let z := (t - c) / 2
  have hz : 1 ≤ z := by
    have ho1 := Nat.odd_iff.mp hcodd
    have ho2 := Nat.odd_iff.mp htodd
    dsimp [z]
    omega
  have htz : t = c + 2 * z := by
    have ho1 := Nat.odd_iff.mp hcodd
    have ho2 := Nat.odd_iff.mp htodd
    dsimp [z]
    omega
  apply not_noPentagon_of_exists
  refine ⟨c + z, y, z, hypos, hz, by omega, ?_⟩
  calc
    (c + z) ^ 2 = c * (c + 2 * z) + z ^ 2 := by ring
    _ = c * t + z ^ 2 := by rw [← htz]
    _ = k + y ^ 2 + z ^ 2 := by rw [← ht]

/-- The remaining twice-prime case where k is divisible by three. -/
def H1 : Prop :=
  ∀ k p : ℕ, 1848 < k → p.Prime → k + 1 = 2 * p → 3 ∣ k →
    (∀ c y : ℕ, Odd c → c ^ 2 < k → 0 < y → y < c → Even y → ¬ c ∣ k + y ^ 2) →
    ¬ NoPentagon k

/-- The remaining twice-prime case where k is not divisible by three. -/
def H2 : Prop :=
  ∀ k p : ℕ, 1848 < k → p.Prime → k + 1 = 2 * p → ¬ 3 ∣ k →
    (∀ c y : ℕ, Odd c → c ^ 2 < k → 0 < y → y < c → Even y → ¬ c ∣ k + y ^ 2) →
    ¬ NoPentagon k

theorem main : H1 → H2 → OMA.R_oeis_a229461_R1.H2 := by
  intro h1 h2 k hk hp
  obtain ⟨p, hprime, heq⟩ := hp
  by_cases hw : SmallWitness k
  · exact from_small_witness (Nat.odd_iff.mpr (by omega)) hw
  have hnone (c y : ℕ) (hodd : Odd c) (hcsq : c ^ 2 < k) (hypos : 0 < y)
      (hyc : y < c) (hy : Even y) (hd : c ∣ k + y ^ 2) : False :=
    hw ⟨c, y, hodd, hcsq, hypos, hyc, hy, hd⟩
  by_cases h3 : 3 ∣ k
  · exact h1 k p hk hprime heq h3 hnone
  · exact h2 k p hk hprime heq h3 hnone

end OMA.R_oeis_a229461_R1_H2_R1
