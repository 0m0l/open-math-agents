import OMAStatements.S_arxiv_1912_12369
import Mathlib

-- Problem: alternating sum of ξ₀ˡ(0, u) vanishes (arXiv 1912.12369, Appendix lemma SumaEs0)
-- Telescoping: with a_u the u-th term, the partial sum of the first n terms equals
-- a_n ((l - n)(l - n + 1) - l(l + 1)) / (l(l + 1)) for n ≤ l + 1, and a_(l+1) = 0.

namespace OMA.P1912_12369

open OMA.S_arxiv_1912_12369

noncomputable def a (l u : ℕ) : ℝ := (-1 : ℝ) ^ u * xi0 l u / (1 + (l : ℝ) - (u : ℝ))

noncomputable def s (l n : ℕ) : ℝ :=
  a l n * (((l : ℝ) - n) * ((l : ℝ) - n + 1) - (l : ℝ) * (l + 1)) / ((l : ℝ) * (l + 1))

theorem a_last (l : ℕ) : a l (l + 1) = 0 := by
  unfold a xi0
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l)]
  simp

theorem step_mid (l n : ℕ) (hl : 1 ≤ l) (hn : n < l) : s l n + a l n = s l (n + 1) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hnl : (n : ℝ) < l := by exact_mod_cast hn
  have hf1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((2 * l - n).factorial : ℝ) =
      (2 * (l : ℝ) - n) * ((2 * l - (n + 1)).factorial : ℝ) := by
    rw [show 2 * l - n = (2 * l - (n + 1)) + 1 by omega, Nat.factorial_succ]
    rw [show 2 * l - (n + 1) + 1 = 2 * l - n by omega]
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc : (l.choose (n + 1) : ℝ) = (l.choose n : ℝ) * ((l : ℝ) - n) / ((n : ℝ) + 1) := by
    have h := Nat.choose_succ_right_eq l n
    have h' : ((l.choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
        (l.choose n : ℝ) * ((l : ℝ) - n) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
      rw [Nat.cast_sub hn.le] at this
      exact this
    field_simp
    linarith
  unfold s a xi0
  rw [hc]
  push_cast
  rw [hf1, hf2]
  have hfl : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have h1 : (1 + (l : ℝ) - ((n : ℝ) + 1)) ≠ 0 := by linarith
  have h2 : (1 + (l : ℝ) - (n : ℝ)) ≠ 0 := by linarith
  have h3 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  ring

theorem step_last (l : ℕ) (hl : 1 ≤ l) : s l l + a l l = s l (l + 1) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold s
  rw [a_last]
  field_simp
  ring

theorem psum (l : ℕ) (hl : 1 ≤ l) :
    ∀ n, n ≤ l + 1 → ∑ u ∈ Finset.range n, a l u = s l n := by
  intro n
  induction n with
  | zero =>
    intro _
    unfold s
    simp
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, ih (by omega)]
    rcases Nat.lt_or_ge n l with h | h
    · exact step_mid l n hl h
    · have : n = l := by omega
      subst this
      exact step_last n hl

end OMA.P1912_12369

open OMA.S_arxiv_1912_12369 OMA.P1912_12369 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_12369.main := by
  intro l hl
  have h := psum l hl (l + 1) le_rfl
  have e : s l (l + 1) = 0 := by unfold s; rw [a_last]; simp
  rw [e] at h
  exact h
