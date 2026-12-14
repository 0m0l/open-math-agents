import OMAStatements.S_oeis_a001278
import Mathlib

namespace OMA.S_oeis_a001278

def v (m b : ℕ) : ℤ := avoid (m + b) b

lemma v_succ (m b : ℕ) : v m (b + 1) = v (m + 1) b - v m b := by
  unfold v
  simp only [avoid]
  congr 1; congr 1; omega

lemma v_zero (m : ℕ) : v m 0 = (m.factorial : ℤ) := by
  simp [v, avoid]

lemma v_Q (b : ℕ) : ∀ m : ℕ, v (m + 1) (b + 1) = ((m : ℤ) + b + 2) * v m (b + 1) + (b + 1) * v m b := by
  induction b with
  | zero =>
    intro m
    have h4 (k : ℕ) : v (k + 1) 0 = ((k : ℤ) + 1) * v k 0 := by
      simp [v_zero, Nat.factorial_succ]
    have h1 := v_succ m 0
    have h2 := v_succ (m + 1) 0
    have h5 := h4 (m + 1)
    have h4 := h4 m
    push_cast at *
    linear_combination h2 - ((m : ℤ) + 2) * h1 + h5 - h4
  | succ b ih =>
    intro m
    have i1 := ih m
    have i2 := ih (m + 1)
    push_cast at *
    linear_combination v_succ (m + 1) (b + 1) - (↑m + ↑b + 3) * v_succ m (b + 1) + i2 - (↑b + 1) * v_succ m b - i1

def uu (r : ℕ) : ℤ := avoid r (r - 1)

lemma uu_eq (b : ℕ) : uu (b + 1) = v 1 b := by
  simp [uu, v, Nat.add_comm]

lemma hu (r : ℕ) : uu (r + 2) = ((r : ℤ) + 1) * uu (r + 1) + r * uu r := by
  cases r with
  | zero => simp [uu, avoid]
  | succ b =>
    have h1 := v_succ 1 (b + 1)
    have h2 := v_Q b 1
    rw [uu_eq (b + 2), uu_eq (b + 1), uu_eq b]
    push_cast at *
    linear_combination h1 + h2

lemma two_choose (r : ℕ) : 2 * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination ih

lemma two_a (r : ℕ) : 2 * (a (r + 2) - 2 * a (r + 1) + a r) = (r : ℤ) * ((r : ℤ) - 1) * uu r := by
  simp only [a, pre, Finset.sum_range_succ]
  unfold f uu
  linear_combination avoid r (r - 1) * two_choose r

end OMA.S_oeis_a001278

open OMA.S_oeis_a001278

theorem OMA.solution : type_of% @OMA.S_oeis_a001278.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have d0 := two_a m
  have d1 := two_a (m + 1)
  have d2 := two_a (m + 2)
  have d3 := two_a (m + 3)
  have d4 := two_a (m + 4)
  have u0 := hu m
  have u1 := hu (m + 1)
  have u2 := hu (m + 2)
  simp only [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl,
    show m + 6 - 4 = m + 2 from rfl, show m + 6 - 5 = m + 1 from rfl, show m + 6 - 6 = m from rfl]
  push_cast at *
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  linear_combination d4 - ((m : ℤ) + 7) * d3 + ((m : ℤ) - 3) * d2 + (5 * (m : ℤ) + 11) * d1 + (3 * (m : ℤ) + 6) * d0
    + (-3 * (m : ℤ) ^ 2 - 3 * m + 6) * u0 + (-2 * (m : ℤ) ^ 2 - 8 * m - 6) * u1 + ((m : ℤ) ^ 2 + 7 * m + 12) * u2

