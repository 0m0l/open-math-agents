import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Dyadic-square elimination and sub-square Legendre-jump reduction for Erdos396 [62].R3

Eliminates all top-dyadic primes `n < p ^ 2 ≤ 2 * n` unconditionally via `H3`: for any prime
`p > 2 * i` dividing `n - i` in that range, the cofactor `c = (n - i) / p` satisfies
`p / 2 ≤ c < p`, producing an automatic `j = 1` Legendre quotient jump on `c`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ c p j : ℕ, 0 < p → 2 * (c / p ^ j) < (2 * c) / p ^ j → p ^ j ≤ 2 * (c % p ^ j)

def H2 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

def H3 : Prop :=
  ∀ n p i : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i →
    n < p ^ 2 → p ^ 2 ≤ 2 * n →
    2 * (((n - i) / p) / p ^ 1) < (2 * ((n - i) / p)) / p ^ 1

def H4 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T : ℕ,
      let S := (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card →
      (S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧
            2 * (((M * (t + 1) - 1 - i) / p) / p ^ j) <
              (2 * ((M * (t + 1) - 1 - i) / p)) / p ^ j)).card ≤ S.card / 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 k B hB2 hB2k M hkM hMs T
  dsimp only
  intro hScard
  let S := (Finset.range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
      (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
  let A := S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
    (M * (t + 1) - 1) % p = i →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))
  let Bset := S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i : ℕ, i ≤ k →
    p ∣ M * (t + 1) - 1 - i →
      ∃ j : ℕ, 1 ≤ j ∧
        2 * (((M * (t + 1) - 1 - i) / p) / p ^ j) <
          (2 * ((M * (t + 1) - 1 - i) / p)) / p ^ j)
  have hsub : A ⊆ Bset := by
    intro t ht
    obtain ⟨htS, hnotA⟩ := Finset.mem_filter.mp ht
    have hsm := (Finset.mem_filter.mp htS).2
    refine Finset.mem_filter.mpr ⟨htS, fun hBgood => hnotA ?_⟩
    intro p hp hBp i hi hmod
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hdvd := h2 (M * (t + 1) - 1) p i (by omega) (by omega) hmod
    by_cases hsubsq : p ^ 2 ≤ M * (t + 1) - 1
    · obtain ⟨j, hj1, hjump⟩ := hBgood p hp hBp hsubsq i hi hdvd
      exact ⟨j, hj1, h1 ((M * (t + 1) - 1 - i) / p) p j hp.pos hjump⟩
    · have h2n := hsm p hp hBp i hi hmod
      have hjump := h3 (M * (t + 1) - 1) p i hp (by omega) (by omega) hdvd (by omega) h2n
      exact ⟨1, le_rfl, h1 ((M * (t + 1) - 1 - i) / p) p 1 hp.pos hjump⟩
  have h4' := h4 k B hB2 hB2k M hkM hMs T
  dsimp only at h4'
  exact (Finset.card_le_card hsub).trans (h4' hScard)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3
