import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2
import Mathlib

/-!
Split `[1, 2 ^ (K + 1))` into the dyadic blocks `[2 ^ j, 2 ^ (j + 1))`, with `K = log₂ X`.

* Each block has `2 ^ j` terms of size at most `1 / 2 ^ j`, so the full reciprocal sum up to `X`
  is at most `K + 1 ≤ 2 K`.
* On a block every reciprocal is at least `1 / 2 ^ (j + 1)`, so the reciprocal sum over the odd
  elements of `S` below `2 ^ K ≤ X` is at least half of `∑ j < K, |odd S ∩ block j| / 2 ^ j`,
  which the hypothesis bounds below by `K / c`.

Hence `d = 4 c` works from `N = 2 ^ (K₀ + 1)` on.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H3_R2_H1

open Finset

lemma card_block (j : ℕ) : (Ico (2 ^ j : ℕ) (2 ^ (j + 1))).card = 2 ^ j := by
  rw [Nat.card_Ico, pow_succ]
  omega

lemma pow_le_succ (j : ℕ) : 2 ^ j ≤ 2 ^ (j + 1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma block_upper (j : ℕ) :
    ∑ n ∈ Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / (n : ℚ) ≤ 1 := by
  have h : ∀ n ∈ Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / (n : ℚ) ≤ 1 / 2 ^ j := by
    intro n hn
    rw [mem_Ico] at hn
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hn.1
  have := Finset.sum_le_card_nsmul _ _ _ h
  rw [card_block, nsmul_eq_mul] at this
  refine le_trans this (le_of_eq ?_)
  push_cast
  have h2 : (2 : ℚ) ^ j ≠ 0 := by positivity
  field_simp

lemma harmonic_upper (K : ℕ) :
    ∑ n ∈ Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / (n : ℚ) ≤ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow) (pow_le_succ K)]
    have := block_upper K
    push_cast
    linarith

lemma filtered_lower (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ∑ j ∈ range K, (((Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j ≤
      2 * ∑ n ∈ (Ico (1 : ℕ) (2 ^ K)).filter P, (1 : ℚ) / (n : ℚ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← Finset.Ico_union_Ico_eq_Ico (Nat.one_le_two_pow) (pow_le_succ K),
      Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
    have hb : (((Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P).card : ℚ) / 2 ^ K ≤
        2 * ∑ n ∈ (Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P, (1 : ℚ) / (n : ℚ) := by
      have h : ∀ n ∈ (Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P,
          (1 : ℚ) / 2 ^ (K + 1) ≤ (1 : ℚ) / (n : ℚ) := by
        intro n hn
        rw [mem_filter, mem_Ico] at hn
        have h0 : 0 < 2 ^ K := by positivity
        have hpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast hn.1.2.le
      have := Finset.card_nsmul_le_sum _ _ _ h
      rw [nsmul_eq_mul] at this
      have e : (((Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P).card : ℚ) / 2 ^ K =
          2 * ((((Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P).card : ℚ) * (1 / 2 ^ (K + 1))) := by
        rw [pow_succ]
        ring
      rw [e]
      linarith
    linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H3_R2_H1

open Classical OMA.P_CollatzConjecture_collatz_conjecture_R4_H3_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2.H1 := by
  intro S ⟨c, K₀, hc, hK⟩
  refine ⟨4 * c, 2 ^ (K₀ + 1), by omega, fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have := Nat.one_le_two_pow (n := K₀ + 1)
    omega
  have hlow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0
  have hhigh : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hKge : K₀ + 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hX
  have hH : ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤ (Nat.log 2 X : ℚ) + 1 := by
    have := harmonic_upper (Nat.log 2 X + 1)
    push_cast at this
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico le_rfl hhigh.le) ?_) this
    intro i _ _
    positivity
  have hF := filtered_lower (fun m => Odd m ∧ S m) (Nat.log 2 X)
  have hsub : ∑ n ∈ (Finset.Ico 1 (2 ^ Nat.log 2 X)).filter (fun m => Odd m ∧ S m), (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 X).filter S, (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      exact ⟨⟨hn.1.1, lt_of_lt_of_le hn.1.2 hlow⟩, hn.2.2⟩
    · intro i _ _
      positivity
  have hKK := hK (Nat.log 2 X) (by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hK1 : (1 : ℚ) ≤ Nat.log 2 X := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
  have hFS : ∑ j ∈ Finset.range (Nat.log 2 X),
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
        (2 ^ j : ℚ) ≤ 2 * ∑ n ∈ (Finset.Ico 1 X).filter S, (1 : ℚ) / n := by
    linarith [hF, hsub]
  have hmul := mul_le_mul_of_nonneg_left hFS hc'.le
  push_cast
  linarith [hmul, hKK, hH, hK1]
