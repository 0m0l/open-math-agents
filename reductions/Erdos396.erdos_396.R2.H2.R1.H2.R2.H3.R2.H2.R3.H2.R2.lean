import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3
import Mathlib

/-!
# Falling-Factorial and Central-Binomial Reduction for Interior Digit Tests

This reduction splits the interior digit test on smooth windows into two parts:

1. `H1`: Kummer's digit criterion for central binomial coefficients, asserting
   that whenever a prime `p` divides `Nat.centralBinom n`, some base-`p` digit
   of `n` is at least half of `p`.

2. `H2`: the remaining smooth-window density hypothesis phrased directly in
   terms of prime divisibility of `Nat.descFactorial` and `Nat.centralBinom`,
   eliminating both the offset quantifier and the base-`p` digit quantifier.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2

open Finset Classical

private lemma dvd_descFactorial_iff {n k p : ℕ} (hp : p.Prime) :
    p ∣ n.descFactorial (k + 1) ↔ ∃ i ≤ k, p ∣ n - i := by
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff]
  constructor
  · rintro ⟨i, hi, hpi⟩
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hpi⟩
  · rintro ⟨i, hi, hpi⟩
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi), hpi⟩

/-- Kummer digit criterion: any prime dividing `Nat.centralBinom n` forces
a base-`p` digit of `n` to be at least `p / 2`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ∣ Nat.centralBinom n → ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)

/-- Smooth-window density with falling-factorial prime divisibility and
central-binomial divisibility in the interior band. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      ∃ I : Finset ℕ, I ⊆ range (4 ^ m) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
          p ^ 2 ≤ M * (t + 1) - 1 →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          p ∣ Nat.centralBinom (M * (t + 1) - 1)) ∧
        ((range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card ≤ L * I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨L, B₀, hL, hB0, h⟩ := h2 k
  refine ⟨L, B₀, hL, hB0, fun B hB hB2 hkB M hM hMsmooth C hC => ?_⟩
  obtain ⟨H, hH⟩ := h B hB hB2 hkB M hM hMsmooth C hC
  refine ⟨H, fun m hm => ?_⟩
  obtain ⟨I, hIsub, hIsmooth, hIbinom, hIcard⟩ := hH m hm
  refine ⟨I, hIsub, ?_, ?_, ?_⟩
  · intro t ht p hp hBp i hi hpi
    exact hIsmooth t ht p hp hBp ((dvd_descFactorial_iff hp).mpr ⟨i, hi, hpi⟩)
  · intro t ht p hp hBp hpm hsq i hi hpi
    exact h1 p (M * (t + 1) - 1) hp
      (hIbinom t ht p hp hBp hpm hsq ((dvd_descFactorial_iff hp).mpr ⟨i, hi, hpi⟩))
  · have hfilter :
        (range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) =
        (range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) := by
      apply Finset.filter_congr
      intro t _
      constructor
      · intro hs p hp hBp hdvd
        obtain ⟨i, hi, hpi⟩ := (dvd_descFactorial_iff hp).mp hdvd
        exact hs p hp hBp i hi hpi
      · intro hs p hp hBp i hi hpi
        exact hs p hp hBp ((dvd_descFactorial_iff hp).mpr ⟨i, hi, hpi⟩)
    rw [hfilter]
    exact hIcard

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2
