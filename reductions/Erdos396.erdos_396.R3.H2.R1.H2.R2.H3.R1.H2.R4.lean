import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Primorial Stability & Pomerance AP Squarefree Sieve (`R4`) for `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2`

We decouple the finite-range smooth-prefix carry criterion into:
1. (`H1`) Primorial-lifted factorial stability: for `2 ≤ B` and `k < B`, taking
   `M = (k + 1)! * ∏_{q ≤ B, prime} q`, every `n = M * (t + 1) - 1` satisfies `k < n`,
   `p ^ (padicValNat p (k + 1)! + 1) ∣ n + 1`, and
   `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1)! + 1` for every prime `p ≤ B`.
2. (`H2`) Single-hit block valuation & Pomerance AP squarefree sieve: outside an explicit bad
   set `E ⊆ range T` of size at most `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`, every prime
   `p > B` dividing some `n - i` (`i ≤ k`) satisfies `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4

open Finset

/-- Primorial-lifted factorial stability for all small primes `p ≤ B`. -/
def H1 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → k < B →
    let M := (k + 1).factorial * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k < n ∧
      ∀ p : ℕ, p.Prime → p ≤ B →
        p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 ∧
        ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1).factorial + 1

/-- Pomerance AP squarefree sieve + unique-hit large-prime valuation bound `≤ 1`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ E → let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1

/-- Open core: dense single-carry candidates on smooth progressions `M` for primes `B < p ≤ n`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → p ≤ n → (∃ i ≤ k, p ∣ n - i) →
            ∃ j ∈ Ico 1 (2 * n + 1), p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h3 k
  let M := (k + 1).factorial * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hM_gt, hM_smooth, hsmall⟩ := h1 k B hB2 hkB
  obtain ⟨T, S, hST, hScard, hcarry⟩ := hM_all M hM_gt hM_smooth
  obtain ⟨E, _, hEcard, hval1⟩ := h2 k B M T hB2 hkB hM_gt hM_smooth
  have hnot_sub : ¬ S ⊆ E := fun hsub => by have := Finset.card_le_card hsub; omega
  obtain ⟨t, htS, htE⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := mem_range.mp (hST htS)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hsm⟩ := hsmall t
  refine ⟨B, n, hkn, fun p => padicValNat p (k + 1).factorial + 1, hsm, fun p hp hpB hpn => ?_⟩
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · have hle1 : ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1 := hval1 t htT htE p hp hpB
    obtain ⟨j, hj, hcj⟩ := hcarry t htS p hp hpB hpn hex
    have hcard : 1 ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card :=
      Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hcj⟩⟩
    exact hle1.trans hcard
  · push Not at hex
    have hsum0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        padicValNat.eq_zero_of_not_dvd (hex i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    rw [hsum0]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4
