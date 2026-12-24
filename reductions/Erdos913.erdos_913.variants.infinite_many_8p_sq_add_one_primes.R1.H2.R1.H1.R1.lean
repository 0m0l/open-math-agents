import OMAReductions.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of Erdos913.erdos_913.variants.infinite_many_8p_sq_add_one_primes.R1.H2.R1 at K = 6.
  For every K ≤ 6, k = 6 ≥ K has prime p = 67 ∈ Ico 64 128 with 8 * 67^2 - 1 = 35911 prime,
  so minFac 35911 = 35911 > 64, giving (roughInputs 6).card ≥ 1 and 4^6 = 4096 ≤ 7^5 * 1^2.
  The leftover is every K > 6.
-/

namespace OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H1_R1

private def roughIn (k : ℕ) : Finset ℕ :=
  ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).filter fun p =>
    2 ^ k < (8 * p ^ 2 - 1).minFac

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 6 → ∃ k : ℕ, K ≤ k ∧
    4 ^ k ≤ (k + 1) ^ 5 * (roughIn k).card ^ 2

def H2 : Prop :=
  ∀ K : ℕ, 6 < K → ∃ k : ℕ, K ≤ k ∧
    4 ^ k ≤ (k + 1) ^ 5 * (roughIn k).card ^ 2

theorem H1_holds : H1 := by
  intro K hK
  refine ⟨6, hK, ?_⟩
  have hmem : (67 : ℕ) ∈ roughIn 6 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    have hv : 8 * 67 ^ 2 - 1 = 35911 := by norm_num
    rw [hv, (by norm_num : (35911 : ℕ).Prime).minFac_eq]
    norm_num
  have hpos : 1 ≤ (roughIn 6).card := Finset.card_pos.mpr ⟨67, hmem⟩
  have hsq : 1 ≤ (roughIn 6).card ^ 2 := by nlinarith
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1.H1 := by
  intro h1 h2 K
  rcases Nat.lt_or_ge 6 K with h | h
  · exact h2 K h
  · exact h1 K h

end OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H1_R1
