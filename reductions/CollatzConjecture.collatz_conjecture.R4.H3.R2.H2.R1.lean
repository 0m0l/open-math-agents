-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2

/-! Transfer the dyadic-shell lower bound along a four-step Collatz backward lift. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ b : ℕ, b % 432 = 5 →
    ((8 * b - 1) / 3) % 1152 = 13 ∧ Odd ((8 * b - 1) / 3) ∧
      collatzStep^[4] ((8 * b - 1) / 3) = b

def H2 : Prop :=
  ∀ u : ℕ, u % 1152 = 13 → ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
    (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = u)).card : ℚ) / (2 ^ j : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2.H2 := by
  intro h1 h2 b hb
  let u := (8 * b - 1) / 3
  obtain ⟨hu_mod, _, hu_reach⟩ := h1 b hb
  obtain ⟨c, K₀, hc, hbound⟩ := h2 u hu_mod
  refine ⟨c, K₀, hc, fun K hK => (hbound K hK).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
  apply Finset.sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by norm_num) j)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hm_shell, hm_odd, t, ht⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hm_shell, hm_odd, 4 + t, ?_⟩
  rw [Function.iterate_add_apply, ht]
  exact hu_reach

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1
