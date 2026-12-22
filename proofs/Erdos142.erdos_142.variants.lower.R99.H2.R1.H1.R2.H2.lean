import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2
import Mathlib
open Real
open Finset

/-!
# Dyadic summation of log(n + 1)^2 - log(n)^2

every finite A with at most D 2^j / (j + 1)^3 elements in each dyadic block [2^j, 2^(j+1)) has
Σ_{n ∈ A} (log(n + 1)^2 - log(n)^2) ≤ K D. Elementary, with K = 4.

Proof. for n in the block j, log(n + 1) - log n ≤ 1/n ≤ 2^(-j) and log(n + 1) + log n ≤ 2 (j + 1),
so each term is at most 2 (j + 1) / 2^j and the block contributes at most 2 D / (j + 1)^2; Σ_j
1/(j + 1)^2 ≤ 2 by telescoping. The term n = 0 vanishes.
-/

namespace OMADyad

/-- Σ_{j < J} 1/(j + 1)^2 ≤ 2. -/
theorem basel (J : ℕ) : ∑ j ∈ range J, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ J : ℕ, ∑ j ∈ range (J + 1), 1 / ((j : ℝ) + 1) ^ 2
      ≤ 2 - 1 / ((J : ℝ) + 1) := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have ha : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have h1 : 1 / (((J : ℝ) + 1) + 1) ^ 2 ≤ 1 / (((J : ℝ) + 1) * (((J : ℝ) + 1) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have e : 1 / (((J : ℝ) + 1) * (((J : ℝ) + 1) + 1))
          = 1 / ((J : ℝ) + 1) - 1 / (((J : ℝ) + 1) + 1) := by
        field_simp
        ring
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0
    simp
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have h2 := h J'
    have hp : (0 : ℝ) < 1 / ((J' : ℝ) + 1) := by positivity
    linarith

/-- A set with at most D 2^j / (j + 1)^3 elements in each dyadic block has
Σ (log (n + 1)^2 - log n^2) ≤ 4 D. -/
theorem dyad3 (D : ℝ) (hD : 0 ≤ D) (B : Finset ℕ)
    (h : ∀ j : ℕ, ((B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ)
      ≤ D * 2 ^ j / ((j : ℝ) + 1) ^ 3) :
    (∑ n ∈ B, (log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2)) ≤ 4 * D := by
  classical
  have hl2 : log 2 ≤ 1 := by
    have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpt : ∀ n : ℕ, 0 < n → log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2
      ≤ 2 * ((Nat.log 2 n : ℝ) + 1) / 2 ^ (Nat.log 2 n) := by
    intro n hn
    have a1 := Nat.pow_log_le_self 2 hn.ne'
    have a2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have a1R : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := mod_cast a1
    have a2R : (((n + 1 : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := mod_cast a2
    have hn1 : (1 : ℝ) ≤ n := mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hb0 : 0 ≤ log (n : ℝ) := log_nonneg hn1
    have hab : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log hnpos (by rw [hcast]; linarith)
    have hdiff : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ 1 / n := by
      have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      rw [log_div (by positivity) (by positivity)] at h1
      have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      rw [hcast]
      linarith
    have ha : log ((n + 1 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
      have h1 := log_le_log (by rw [hcast]; positivity) a2R
      rw [log_pow] at h1
      push_cast at h1
      have h2 : ((Nat.log 2 n : ℝ) + 1) * log 2 ≤ ((Nat.log 2 n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
      push_cast
      linarith
    calc log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2
        = (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ))
            * (log ((n + 1 : ℕ) : ℝ) + log (n : ℝ)) := by ring
      _ ≤ (1 / n) * (2 * ((Nat.log 2 n : ℝ) + 1)) :=
          mul_le_mul hdiff (by linarith) (by linarith) (by positivity)
      _ = 2 * ((Nat.log 2 n : ℝ) + 1) / n := by ring
      _ ≤ 2 * ((Nat.log 2 n : ℝ) + 1) / 2 ^ (Nat.log 2 n) :=
          div_le_div₀ (by positivity) le_rfl (by positivity) a1R
  obtain ⟨B', hB'⟩ : ∃ B', B' = B.filter (fun n => 0 < n) := ⟨_, rfl⟩
  have hsum0 : ∑ n ∈ B, (log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2)
      = ∑ n ∈ B', (log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2) := by
    rw [hB', sum_filter]
    refine sum_congr rfl (fun n _ => ?_)
    by_cases hn : 0 < n
    · rw [if_pos hn]
    · have h0 : n = 0 := by omega
      rw [if_neg hn, h0]
      simp
  rw [hsum0]
  obtain ⟨J, hJ⟩ : ∃ J, J = B.sup id + 1 := ⟨_, rfl⟩
  have hmaps : ∀ n ∈ B', Nat.log 2 n ∈ range J := by
    intro n hn
    rw [hB'] at hn
    have h1 : n ≤ B.sup id := le_sup (f := id) (mem_filter.mp hn).1
    have h2 := Nat.log_le_self 2 n
    rw [hJ]
    exact mem_range.mpr (by omega)
  calc ∑ n ∈ B', (log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2)
      ≤ ∑ n ∈ B', 2 * ((Nat.log 2 n : ℝ) + 1) / 2 ^ (Nat.log 2 n) := by
        apply sum_le_sum
        intro n hn
        rw [hB'] at hn
        exact hpt n (mem_filter.mp hn).2
    _ = ∑ j ∈ range J, ∑ n ∈ B'.filter (fun n => Nat.log 2 n = j),
          2 * ((Nat.log 2 n : ℝ) + 1) / 2 ^ (Nat.log 2 n) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ range J, 2 * D * (1 / ((j : ℝ) + 1) ^ 2) := by
        apply sum_le_sum
        intro j _
        have hc : ((B'.filter (fun n => Nat.log 2 n = j)).card : ℝ)
            ≤ D * 2 ^ j / ((j : ℝ) + 1) ^ 3 := by
          refine le_trans ?_ (h j)
          exact_mod_cast card_le_card (by
            intro n hn
            obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
            rw [hB'] at hn1
            obtain ⟨hnB, hn0⟩ := mem_filter.mp hn1
            have a1 := Nat.pow_log_le_self 2 hn0.ne'
            have a2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
            rw [hn2] at a1 a2
            exact mem_filter.mpr ⟨hnB, a1, a2⟩)
        have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        calc ∑ n ∈ B'.filter (fun n => Nat.log 2 n = j),
              2 * ((Nat.log 2 n : ℝ) + 1) / 2 ^ (Nat.log 2 n)
            = ∑ _n ∈ B'.filter (fun n => Nat.log 2 n = j), 2 * ((j : ℝ) + 1) / 2 ^ j := by
              refine sum_congr rfl (fun n hn => ?_)
              rw [(mem_filter.mp hn).2]
          _ = ((B'.filter (fun n => Nat.log 2 n = j)).card : ℝ)
                * (2 * ((j : ℝ) + 1) / 2 ^ j) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (D * 2 ^ j / ((j : ℝ) + 1) ^ 3) * (2 * ((j : ℝ) + 1) / 2 ^ j) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 2 * D * (1 / ((j : ℝ) + 1) ^ 2) := by
              field_simp
    _ = 2 * D * ∑ j ∈ range J, 1 / ((j : ℝ) + 1) ^ 2 := by rw [mul_sum]
    _ ≤ 2 * D * 2 := mul_le_mul_of_nonneg_left (basel J) (by positivity)
    _ = 4 * D := by ring

end OMADyad

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2.H2 := by
  exact ⟨4, fun D hD A h => OMADyad.dyad3 D hD A h⟩
