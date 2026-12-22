-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2

/-! Bounds for odd starting values control the dyadic-shell weight of all missed targets. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ (S : ℕ → Prop) (K : ℕ), (∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) →
    ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun n => S n) (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤
    (2 : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun m => Odd m ∧ S m) (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ)

def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ K a : ℕ, M ≤ K ∧ 0 < a ∧
    (d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a)
        (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2.H2 := by
  intro h1 h2 d M hd
  obtain ⟨K, a, hMK, ha, hbound⟩ := h2 (2 * d) M (by omega)
  let Q : ℕ → Prop := fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = a
  have hhalve : ∀ n : ℕ, 1 ≤ n → Q (2 * n) → Q n := by
    intro n _ hn ⟨t, ht⟩
    have hstep : collatzStep (2 * n) = n := by
      simpa using R_CollatzConjecture_collatz_conjecture_R4.collatzStep_pow2_mul 1 n
    exact hn ⟨t + 1, by rwa [Function.iterate_succ_apply, hstep]⟩
  let shell (j : ℕ) := Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ)
  let weight (P : ℕ → Prop) : ℚ :=
    ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ P (fun _ => Classical.propDecidable _) (shell j)).card : ℚ) /
        (2 ^ j : ℚ)
  let drops (n : ℕ) : Prop := ∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n
  have hsubset : weight (fun n => drops n ∧ Q n) ≤ weight Q := by
    apply Finset.sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs :
        (@Finset.filter ℕ (fun n => drops n ∧ Q n) (fun _ => Classical.propDecidable _)
          (shell j)) ⊆
        (@Finset.filter ℕ Q (fun _ => Classical.propDecidable _) (shell j)) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.2⟩
    exact_mod_cast Finset.card_le_card hs
  have hodd : weight Q ≤ 2 * weight (fun n => Odd n ∧ Q n) := h1 Q K hhalve
  change ((↑(2 * d) : ℚ) * weight (fun n => Odd n ∧ Q n) ≤ (K : ℚ)) at hbound
  push_cast at hbound
  refine ⟨K, a, hMK, ha, ?_⟩
  change (d : ℚ) * weight (fun n => drops n ∧ Q n) ≤ (K : ℚ)
  have hscaled := mul_le_mul_of_nonneg_left (hsubset.trans hodd) (show (0 : ℚ) ≤ d by positivity)
  linarith only [hscaled, hbound]

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1
