import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1
import Mathlib

/-!
An odd m is sent by two Collatz steps to 3 * (m / 2) + 2, so m ↦ m / 2 injects the odd
non-terminating m in [50000, Y) into the non-terminating k in [25000, 2 ^ K) for K = log₂ Y,
and 2 ^ K ≤ Y.
-/

namespace CollatzOddBridge

open CollatzConjecture
open Classical

theorem two_steps (m : ℕ) (hm : m % 2 = 1) :
    collatzStep (collatzStep m) = 3 * (m / 2) + 2 := by
  have h1 : collatzStep m = 3 * m + 1 := by
    unfold collatzStep
    rw [if_neg (by rw [Nat.even_iff]; omega)]
  have h2 : collatzStep (3 * m + 1) = (3 * m + 1) / 2 := by
    unfold collatzStep
    rw [if_pos (by rw [Nat.even_iff]; omega)]
  rw [h1, h2]
  omega

theorem count_le (Y K : ℕ) (hY : Y ≤ 2 ^ (K + 1)) :
    ((Finset.range Y).filter
      (fun m => 50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)).card ≤
    ((Finset.Ico 25000 (2 ^ K)).filter
      (fun k => ∀ t : ℕ, collatzStep^[t] (3 * k + 2) ≠ 1)).card := by
  apply Finset.card_le_card_of_injOn (fun m => m / 2)
  · intro m hm
    obtain ⟨hmY, h5, hodd, hno⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
    have hmY' := Finset.mem_range.mp hmY
    rw [pow_succ] at hY
    have ha : 25000 ≤ m / 2 := by omega
    have hb : m / 2 < 2 ^ K := by omega
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨ha, hb⟩, fun t ht => hno ⟨t + 2, ?_⟩⟩)
    rw [Function.iterate_add_apply]
    show collatzStep^[t] (collatzStep (collatzStep m)) = 1
    rw [two_steps m hodd]
    exact ht
  · intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.2.1
    simp only at hab
    omega

theorem bridge :
    (∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      4 * d * ((Finset.Ico 25000 (2 ^ K)).filter
        (fun k => ∀ t : ℕ, collatzStep^[t] (3 * k + 2) ≠ 1)).card ≤ 2 ^ K) →
    (∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Y : ℕ, M ≤ Y →
      4 * d * ((Finset.range Y).filter
        (fun m => 50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)).card ≤ Y) := by
  intro h d hd
  obtain ⟨K₀, hK⟩ := h d hd
  refine ⟨2 ^ K₀, fun Y hY => ?_⟩
  have hY0 : Y ≠ 0 := by
    have : 0 < 2 ^ K₀ := by positivity
    omega
  have h1 : 2 ^ Nat.log 2 Y ≤ Y := Nat.pow_log_le_self 2 hY0
  have h2 : Y < 2 ^ (Nat.log 2 Y + 1) := Nat.lt_pow_succ_log_self (by norm_num) Y
  have hKK : K₀ ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by norm_num) hY
  calc 4 * d * ((Finset.range Y).filter
        (fun m => 50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)).card
      ≤ 4 * d * ((Finset.Ico 25000 (2 ^ Nat.log 2 Y)).filter
        (fun k => ∀ t : ℕ, collatzStep^[t] (3 * k + 2) ≠ 1)).card :=
        Nat.mul_le_mul_left _ (count_le Y (Nat.log 2 Y) h2.le)
    _ ≤ 2 ^ Nat.log 2 Y := hK _ hKK
    _ ≤ Y := h1

end CollatzOddBridge

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1.H1 :=
  CollatzOddBridge.bridge
