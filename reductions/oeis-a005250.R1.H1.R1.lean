import OMAReductions.R_oeis_a005250_R1

/-!
# Two moments of the first record crossing a square

Credit: @Zihanbubu. Source: https://oeis.org/A005250.
For the square windows of @Qwert-ly (#286002), measure the first overshoot
from t²+1 in units of 2t+1. Discard the lowest quarter, rescale and cap at
one. The hypotheses bound the ordinary and size-biased means respectively.
Their product controls the mass at the upper endpoint. Neither estimate
is inferred from the finite table.
-/

namespace OMA.R_oeis_a005250_R1_H1_R1

open OMA.S_oeis_a005250 Finset
open scoped Classical

def H1 : Prop :=
  let w (t : ℕ) : ℚ :=
    if h : ∃ j, t^2 < gap j then
      min 1 (((4 * (gap (Nat.find h) - (t^2+1)) - (2*t+1) : ℕ) : ℚ) / (3 * (2*(t:ℚ)+1)))
    else 1
  ∀ n : ℕ, 7 ≤ n → 3 * (∑ t ∈ range n, w t) ≤ (n : ℚ)

def H2 : Prop :=
  let w (t : ℕ) : ℚ :=
    if h : ∃ j, t^2 < gap j then
      min 1 (((4 * (gap (Nat.find h) - (t^2+1)) - (2*t+1) : ℕ) : ℚ) / (3 * (2*(t:ℚ)+1)))
    else 1
  ∀ n : ℕ, 7 ≤ n → 4 * (∑ t ∈ range n, (w t)^2) ≤ 3 * (∑ t ∈ range n, w t)

theorem main : H1 → H2 → OMA.R_oeis_a005250_R1.H1 := by
  intro h₁ h₂ n hn
  let w (t : ℕ) : ℚ :=
    if h : ∃ j, t^2 < gap j then
      min 1 (((4 * (gap (Nat.find h) - (t^2+1)) - (2*t+1) : ℕ) : ℚ) / (3 * (2*(t:ℚ)+1)))
    else 1
  let miss (t : ℕ) := ¬ ∃ j, t^2 < gap j ∧ ∀ i ≤ j, gap i ≤ (t+1)^2
  have full (t : ℕ) (ht : miss t) : w t = 1 := by
    dsimp only [w]
    split
    next h =>
      have hg : (t+1)^2 < gap (Nat.find h) := by
        by_contra! hh
        apply ht
        refine ⟨Nat.find h, Nat.find_spec h, fun i hi => ?_⟩
        rcases hi.eq_or_lt with rfl | hl
        · exact hh
        exact (le_of_not_gt (Nat.find_min h hl)).trans (Nat.pow_le_pow_left (Nat.le_succ t) 2)
      apply min_eq_left
      apply (le_div_iff₀ (by positivity)).2
      rw [one_mul]
      have a : 3 * (2*t+1) ≤ 4 * (gap (Nat.find h) - (t^2+1)) - (2*t+1) := by
        rw [show (t+1)^2 = t^2+2*t+1 by ring] at hg
        omega
      exact_mod_cast a
    next => rfl
  have count (m : ℕ) : (Nat.count miss m : ℚ) ≤ ∑ t ∈ range m, (w t)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, sum_range_succ, Nat.cast_add]
      apply add_le_add ih
      by_cases h : miss m
      · rw [if_pos h, full m h]
        norm_num
      · rw [if_neg h, Nat.cast_zero]
        exact sq_nonneg _
  change Nat.count miss n ≤ n / 4
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  have b : (Nat.count miss n : ℚ) * 4 ≤ (n : ℚ) := by
    have m₁ : 3 * (∑ t ∈ range n, w t) ≤ (n : ℚ) := h₁ n hn
    have m₂ : 4 * (∑ t ∈ range n, (w t)^2) ≤ 3 * (∑ t ∈ range n, w t) := h₂ n hn
    linarith [count n]
  exact_mod_cast b

end OMA.R_oeis_a005250_R1_H1_R1
