import OMAStatements.S_mse_948616
import Mathlib
open OMA.S_mse_948616

theorem P2 (n k : ℕ) (hn : Squarefree n) (hk : ∀ q, q.Prime → q ∣ n → q - 1 ∣ k)
    (a : ℤ) : a ^ (k + 1) ≡ a [ZMOD n] := by
  refine (Int.modEq_of_dvd ?_).symm
  rw [← Nat.prod_primeFactors_of_squarefree hn, Int.natCast_dvd]
  refine Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) fun q hq => ?_
  have hp := Nat.prime_of_mem_primeFactors hq
  have := Fact.mk hp
  obtain ⟨j, h⟩ := hk q hp (Nat.dvd_of_mem_primeFactors hq)
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h]
  push_cast
  by_cases ha : (a : ZMod q) = 0
  · simp [ha]
  · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha]; simp

theorem OMA.solution : type_of% @OMA.S_mse_948616.main := fun d => by
  refine ⟨fun hs => ?_, fun hs n hdn hne ⟨hle, hv⟩ => ?_⟩
  · refine (Nat.infinite_setOfPred_prime_and_modEq (Nat.factorial_ne_zero (d + 1)) (Nat.coprime_one_left _)).mono ?_
    rintro p ⟨hp, hpm⟩
    have hp1 := hp.one_le
    have hdvd := (Nat.modEq_iff_dvd' hp1).mp hpm.symm
    have hcop :=
      ((Nat.coprime_self_sub_right hp1).mpr p.coprime_one_right).of_dvd_right
        ((Nat.dvd_factorial (Nat.succ_pos d) le_rfl).trans hdvd)
    refine ⟨hp, by nlinarith, fun a => ?_⟩
    have hexp : p * (d + 1) - d = (d + 1) * (p - 1) + 1 := by
      rcases p with _ | p
      · omega
      · simp only [Nat.add_sub_cancel]; ring_nf; omega
    rw [hexp]
    refine P2 _ _ (Nat.squarefree_mul_iff.2 ⟨hcop, hp.squarefree, hs⟩) (fun q hq hqn => ?_) a
    rcases (Nat.Prime.dvd_mul hq).mp hqn with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
      exact dvd_mul_left _ _
    · exact ((Nat.dvd_factorial (by have := hq.two_le; omega)
        (by have := Nat.le_of_dvd (by omega) h; omega)).trans hdvd).mul_left _
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hpp⟩ := hs
    have hp2 := hp.two_le
    obtain ⟨c, rfl⟩ := hdn
    have hc : 2 ≤ c := by
      rcases c with _ | _ | c
      · simp at hle
      · simp at hne
      · omega
    have hexp : 2 ≤ (d + 1) * c - d := by
      have := Nat.mul_le_mul_left (d + 1) hc
      omega
    have h2 : (p : ℤ) * p ∣ ((d + 1) * c : ℕ) := by exact_mod_cast dvd_mul_of_dvd_left hpp c
    have h3 : (p : ℤ) * p ∣ (p : ℤ) ^ ((d + 1) * c - d) := by
      rw [← sq]
      exact pow_dvd_pow _ hexp
    exact hp.not_isUnit (hp.squarefree p (by exact_mod_cast (dvd_sub_right h3).mp (h2.trans (hv p).symm.dvd)))
