import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Primorial Lifting & Pomerance AP Squarefree Sieve (`R4`) for `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2`

For odd `k ≥ 5`, we lift from the base modulus `(k + 1)! ^ 2` to an arbitrary smooth modulus
`M = (k + 1)! ^ 2 * ∏_{p ≤ B} p` (`k + 1 ≤ B`):
1. (`H1`) Primorial lifting invariant: for odd `k ≥ 5` and any `B ≥ k + 1`, `M = (k + 1)! ^ 2 * ∏_{p ≤ B} p`
   is strictly greater than `k + 1`, is `B`-smooth, satisfies `(k + 1)! ^ 2 ∣ M`, and for every
   `n = M * (t + 1) - 1`, every prime `p` with `k < p ≤ B` divides at most one block entry `n - i`
   with valuation `padicValNat p (n - i) ≤ 1` and enjoys an explicit `j = 1` Legendre carry jump.
2. (`H2`) Pomerance AP squarefree sieve: for any `k, B, M, T` with `2 ≤ B`, `k + 1 < M`, and all
   prime divisors of `M` at most `B`, the bad indices `t < T` having some prime `p > B` and `i ≤ k`
   with `p ^ 2 ∣ M * (t + 1) - 1 - i` satisfy `bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4

open Finset

/-- Primorial lifting for odd `k ≥ 5`: every prime `k < p ≤ B` dividing `n - i` (`i ≤ k`)
has `padicValNat p (n - i) ≤ 1` and a Legendre carry jump at `j = 1`. -/
def H1 : Prop :=
  ∀ k B : ℕ, 5 ≤ k → Odd k → k + 1 ≤ B →
    let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
    (Nat.factorial (k + 1)) ^ 2 ∣ M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k < n ∧
      ∀ p : ℕ, p.Prime → k < p → p ≤ B → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Pomerance AP squarefree sieve for shifted progressions `n - i = M * (t + 1) - 1 - i`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        ¬ p ^ 2 ∣ M * (t + 1) - 1 - i

/-- Open core for odd `k ≥ 5`: dense single-carry candidates on smooth progressions `M`
for large primes `p > B`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∃ B : ℕ, k + 1 ≤ B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
            ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro h1 h2 h3 k hk hodd
  obtain ⟨B, hkB, hM_all⟩ := h3 k hk hodd
  let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hM_gt, hfac_dvd_M, hM_smooth, hsmall⟩ := h1 k B hk hodd hkB
  obtain ⟨T, S, hST, hScard, hcarry⟩ := hM_all M hM_gt hM_smooth
  obtain ⟨E, _, hEcard, hsqfree⟩ := h2 k B M T (by omega) hM_gt hM_smooth
  have hnot_sub : ¬ S ⊆ E := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, htS, htE⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := mem_range.mp (hST htS)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hmid⟩ := hsmall t
  have hn1 : n + 1 = M * (t + 1) := by
    have hM1 : 1 ≤ M * (t + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero t))
    dsimp [n]; omega
  refine ⟨n, hkn, ?_, ?_⟩
  · rw [hn1]
    exact hfac_dvd_M.trans (dvd_mul_right M (t + 1))
  · intro p hp hkp i hik hpdvd
    by_cases hpB : p ≤ B
    · exact hmid p hp hkp hpB i hik hpdvd
    · have hpB' : B < p := by omega
      have : Fact p.Prime := ⟨hp⟩
      have hnsq : ¬ p ^ 2 ∣ n - i := hsqfree t htT htE p hp hpB' i hik
      have hni_ne : n - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_lt hik hkn)
      have hval1 : padicValNat p (n - i) ≤ 1 := by
        by_contra hgt
        exact hnsq ((padicValNat_dvd_iff_le hni_ne).mpr (Nat.lt_of_not_ge hgt))
      obtain ⟨j, hj, hjlt⟩ := hcarry t htS p hp hpB' i hik hpdvd
      have hj1 : 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := Nat.sub_pos_of_lt hjlt
      exact hval1.trans (hj1.trans (Finset.single_le_sum
        (f := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j)) (fun _ _ => Nat.zero_le _) hj))

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4
