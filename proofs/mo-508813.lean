import OMAStatements.S_mo_508813
import Mathlib

-- MathOverflow 508813, the asker's remark. The cyclotomic polynomial is irreducible over ℚ, so
-- [ℚ(μ_m) : ℚ] = φ(m), and φ(ℓ^n) = ℓ^{n-1}(ℓ - 1). This is 2 only for (ℓ, n) = (3, 1), (2, 2):
-- for ℓ ≥ 5 already ℓ - 1 ≥ 4.

namespace OMA.Proof_mo_508813

lemma finrank_eq (ℓ n : ℕ) (hp : ℓ.Prime) :
    Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = (ℓ ^ n).totient := by
  have hpos : 0 < ℓ ^ n := pow_pos hp.pos n
  haveI : NeZero ((ℓ ^ n : ℕ) : ℚ) := ⟨by exact_mod_cast hpos.ne'⟩
  haveI : NeZero (ℓ ^ n) := ⟨hpos.ne'⟩
  haveI : IsCyclotomicExtension {ℓ ^ n} ℚ (CyclotomicField (ℓ ^ n) ℚ) :=
    CyclotomicField.isCyclotomicExtension (ℓ ^ n) ℚ
  exact IsCyclotomicExtension.finrank (CyclotomicField (ℓ ^ n) ℚ)
    (Polynomial.cyclotomic.irreducible_rat hpos)

lemma arith (ℓ k : ℕ) (hp : ℓ.Prime) :
    ℓ ^ k * (ℓ - 1) = 2 ↔ (ℓ ^ (k + 1) = 3 ∨ ℓ ^ (k + 1) = 4) := by
  have h2 := hp.two_le
  by_cases hl2 : ℓ = 2
  · subst hl2
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ, pow_succ, pow_succ, pow_succ]
      constructor
      · intro h; omega
      · rintro (h | h) <;> omega
  by_cases hl3 : ℓ = 3
  · subst hl3
    rcases k with _ | k
    · norm_num
    · have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ, pow_succ]
      constructor
      · intro h; omega
      · rintro (h | h) <;> omega
  · have h5 : 5 ≤ ℓ := by
      by_contra hc
      interval_cases ℓ <;> simp_all <;> exact absurd hp (by norm_num)
    have hk : 1 ≤ ℓ ^ k := Nat.one_le_pow _ _ hp.pos
    have hA : ℓ - 1 ≤ ℓ ^ k * (ℓ - 1) := Nat.le_mul_of_pos_left _ hk
    have hB : ℓ ≤ ℓ ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ hk
    constructor
    · intro h; omega
    · rintro (h | h) <;> omega

lemma partA (ℓ n : ℕ) (hp : ℓ.Prime) (hn : 1 ≤ n) :
    Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = 2 ↔ (ℓ ^ n = 3 ∨ ℓ ^ n = 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [finrank_eq ℓ (k + 1) hp, Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
  exact arith ℓ k hp

theorem main_proof :
    (∀ ℓ n : ℕ, ℓ.Prime → 1 ≤ n →
      (Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = 2 ↔ (ℓ ^ n = 3 ∨ ℓ ^ n = 4))) ∧
    (∀ ℓ : ℕ, ℓ.Prime →
      ((∃ n : ℕ, 1 ≤ n ∧ Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = 2) ↔
        (ℓ = 2 ∨ ℓ = 3))) := by
  refine ⟨fun ℓ n hp hn => partA ℓ n hp hn, fun ℓ hp => ?_⟩
  constructor
  · rintro ⟨n, hn, h⟩
    have hdvd : ℓ ∣ ℓ ^ n := dvd_pow_self ℓ (by omega)
    rcases (partA ℓ n hp hn).mp h with h3 | h4
    · right
      rw [h3] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
    · left
      rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  · rintro (rfl | rfl)
    · exact ⟨2, by norm_num, (partA 2 2 Nat.prime_two (by norm_num)).mpr (by norm_num)⟩
    · exact ⟨1, le_rfl, (partA 3 1 Nat.prime_three le_rfl).mpr (by norm_num)⟩

end OMA.Proof_mo_508813

open OMA.Proof_mo_508813 in
theorem OMA.solution : type_of% @OMA.S_mo_508813.main := main_proof
