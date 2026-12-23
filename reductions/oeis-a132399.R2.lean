import OMAStatements.S_oeis_a132399
import Mathlib

/-!
# Reduction `oeis-a132399.R1`

Split Sun's conjecture `a(n) > 0` for `n ≠ 216` into the even and the odd tail above `216`.
The finite range `n < 216` is proved here by kernel computation (explicit witnesses), so only the
two tails remain as hypotheses.
-/
-- Credit: @hafidh561

namespace OMA.R_oeis_a132399_R2

open OMA.S_oeis_a132399

/-- Even `n > 216` is zero or a prime plus a triangular number. -/
def H1 : Prop :=
  ∀ n : ℕ, 216 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

/-- Odd `n > 216` is zero or a prime plus a triangular number. -/
def H2 : Prop :=
  ∀ n : ℕ, 216 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

/-- `k ≤ T k`, so a triangular summand that fits in `n` has index `k ≤ n`. -/
lemma le_T (k : ℕ) : k ≤ T k := by
  unfold T
  rcases k with _ | k
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    nlinarith

/-- A representation by zero-or-prime plus triangular number gives a positive count. -/
lemma a_pos_of {n p k : ℕ} (hp : p = 0 ∨ p.Prime) (h : p + T k = n) : 0 < a n := by
  simp only [a, Finset.card_pos]
  refine ⟨(p, k), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by have := le_T k; omega⟩, hp, h⟩

/-- Every `n < 216` is zero or a prime plus a triangular number `k(k+1)/2` with `k ≤ 20`. -/
lemma small : ∀ n < 216, ∃ k ≤ 20, T k ≤ n ∧ (n - T k = 0 ∨ (n - T k).Prime) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132399.main := by
  intro h1 h2 n hn
  rcases lt_trichotomy n 216 with hlt | heq | hgt
  · obtain ⟨k, -, hTk, hp⟩ := small n hlt
    exact a_pos_of (p := n - T k) (k := k) hp (by omega)
  · exact absurd heq hn
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨p, k, hp, hpk⟩ := h1 n hgt he
      exact a_pos_of hp hpk
    · obtain ⟨p, k, hp, hpk⟩ := h2 n hgt ho
      exact a_pos_of hp hpk

end OMA.R_oeis_a132399_R2
