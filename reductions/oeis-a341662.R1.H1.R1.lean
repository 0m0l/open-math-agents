import OMAReductions.R_oeis_a341662_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a341662.R1 at B = 50.
  For every B ≤ 50, N = 50 ≥ B has t = 75 ∈ Ico 50 100 where the four factors are
  9067, 1511, 2267 (all prime) and 8221049 = 1933 * 4253 (product of two primes),
  so minFac ≥ 1511 > 912 = 12 * 76, giving card ≥ 1 and 50^2 ≤ 1^2 * (50.log2 + 1)^9.
  The leftover is every B > 50.
-/

namespace OMA.R_oeis_a341662_R1_H1_R1

private lemma prod_minFac_gt :
    12 * (75 + 1) < ((120 * 75 + 67) * (20 * 75 + 11) * (30 * 75 + 17) *
      (1440 * 75 ^ 2 + 1608 * 75 + 449)).minFac := by
  set M := (120 * 75 + 67) * (20 * 75 + 11) * (30 * 75 + 17) * (1440 * 75 ^ 2 + 1608 * 75 + 449)
  have hM : M = 9067 * 1511 * 2267 * 1933 * 4253 := by norm_num [M]
  have hp : M.minFac.Prime := Nat.minFac_prime (by rw [hM]; norm_num)
  have hd : M.minFac ∣ 9067 * 1511 * 2267 * 1933 * 4253 := hM ▸ Nat.minFac_dvd M
  have hcase : M.minFac ∣ 9067 ∨ M.minFac ∣ 1511 ∨ M.minFac ∣ 2267 ∨ M.minFac ∣ 1933 ∨ M.minFac ∣ 4253 := by
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases hcase with h | h | h | h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; norm_num

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 50 → ∃ N : ℕ, B ≤ N ∧
    N ^ 2 ≤ (((Finset.Ico N (2 * N)).filter fun t =>
      12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac).card) ^ 2 * (N.log2 + 1) ^ 9

def H2 : Prop :=
  ∀ B : ℕ, 50 < B → ∃ N : ℕ, B ≤ N ∧
    N ^ 2 ≤ (((Finset.Ico N (2 * N)).filter fun t =>
      12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac).card) ^ 2 * (N.log2 + 1) ^ 9

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨50, hB, ?_⟩
  have hpos : 1 ≤ (((Finset.Ico 50 (2 * 50)).filter fun t =>
      12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac).card) :=
    Finset.card_pos.mpr ⟨75, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, prod_minFac_gt⟩⟩
  have hlog : (50 : ℕ).log2 = 5 := by decide
  rw [hlog]
  have hsq : 1 ≤ (((Finset.Ico 50 (2 * 50)).filter fun t =>
      12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac).card) ^ 2 := by nlinarith
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a341662_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 50 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a341662_R1_H1_R1
