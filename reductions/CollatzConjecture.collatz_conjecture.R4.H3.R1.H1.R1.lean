-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R1

/-! Dyadic shell reduction for the logarithmic predecessor density of the Collatz target `5`. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H1_R1

open CollatzConjecture
open Classical

/-- Upper and lower harmonic estimates for the dyadic shells below `2 ^ K`. -/
def H1 : Prop :=
  ∀ (S : ℕ → Prop) (K : ℕ),
    (∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / n) ≤ (K : ℚ) ∧
    ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
        (2 ^ j : ℚ) ≤
    (2 : ℚ) * ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K)).filter S, (1 : ℚ) / n

/-- The normalized counts of odd predecessors of `5` grow at least linearly in the
number of dyadic shells. -/
def H2 : Prop :=
  ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
    (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = 5)).card : ℚ) / (2 ^ j : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨c, K₀, hc, hbound⟩ := h2
  refine ⟨4 * c, 2 ^ max K₀ 1, by positivity, ?_⟩
  intro X hX
  let S (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 5
  let K := Nat.log 2 X
  have hK : max K₀ 1 ≤ K := Nat.le_log_of_pow_le (by decide) hX
  have hK₀ : K₀ ≤ K := (le_max_left K₀ 1).trans hK
  have hK₁ : (1 : ℚ) ≤ K := by
    exact_mod_cast (le_max_right K₀ 1).trans hK
  have hXpos : 0 < X := (pow_pos (by decide) _).trans_le hX
  have hlower : 2 ^ K ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
  have hupper : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hsum :
      ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K)).filter S, (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter S, (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hlower))
      (fun _ _ _ => by positivity)
  have hweighted :
      (K : ℚ) ≤ (c : ℚ) * (2 * ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter S, (1 : ℚ) / n) :=
    (hbound K hK₀).trans <| mul_le_mul_of_nonneg_left
      ((h1 S K).2.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))) (by positivity)
  change ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / n ≤
    ((4 * c : ℕ) : ℚ) * ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter S, (1 : ℚ) / n
  calc
    ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / n ≤
        ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ (K + 1)), (1 : ℚ) / n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hupper.le)
        (fun _ _ _ => by positivity)
    _ ≤ ((K + 1 : ℕ) : ℚ) := (h1 S (K + 1)).1
    _ ≤ 2 * (K : ℚ) := by push_cast; linarith
    _ ≤ 2 * ((c : ℚ) * (2 * ∑ n ∈ (Finset.Ico (1 : ℕ) X).filter S, (1 : ℚ) / n)) :=
      mul_le_mul_of_nonneg_left hweighted (by norm_num)
    _ = _ := by push_cast; ring

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H1_R1
