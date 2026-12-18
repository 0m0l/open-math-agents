import OMAStatements.S_oeis_a086844
import Mathlib

/-!
Credit: @NoahThatsWack

A periodic difference would put an entire arithmetic progression in the
sequence. Its first iterates would all have odd floor. Consecutive floors
along a progression differ by one of two consecutive integers. Only one is
even, so that difference would be constant, making the slope an integer.
-/

open OMA.S_oeis_a086844

-- y k = y 0 + k x with odd floors: by induction the floors grow by the even one of the two candidate steps, then Archimedes.
theorem L (y : ℕ → ℝ) {x : ℝ} (hx : Irrational x) (hc : ∀ k, y (k+1) = y k + x) (ho : ∀ k, Odd ⌊y k⌋) : False := by
  have P (k : ℕ) : ⌊y k⌋ = ⌊y 0⌋ + k * (2 * ((⌊x⌋ + 1) / 2)) ∧ y k = y 0 + k * x := by
    induction k with
    | zero => simp
    | succ k ih => grind [Int.le_floor_add (y k) x, Int.le_floor_add_floor (y k) x, ho k, ho (k+1)]
  rcases (hx.ne_int (2 * ((⌊x⌋ + 1) / 2))).lt_or_gt with h | h <;>
  obtain ⟨k, hk⟩ := exists_lt_nsmul (sub_pos.2 h) (1:ℝ) <;>
  have := congrArg (Int.cast : ℤ → ℝ) (P k).1 <;> push_cast [nsmul_eq_mul] at this hk <;>
  grind [(P k).2, Int.floor_le (y k), Int.lt_floor_add_one (y k), Int.floor_le (y 0), Int.lt_floor_add_one (y 0)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086844.main) := by
  intro h
  obtain ⟨p, N, hp, -, hper⟩ := h 2 (by decide)
  have H n (hn : n ≥ N) : a 2 (n + p) = a 2 n + 4*p := by grind
  refine L (fun k => r 2 * (a 2 (N + k*p + p) : ℤ)) (x := r 2 * (4*p:ℕ))
    ((by norm_num [r]; exact ((by norm_num : Irrational √12).natCast_add 2).div_natCast two_ne_zero : Irrational (r 2)).mul_natCast (by omega))
    (fun k => ?_) fun k => (Nat.nth_mem_of_ne_zero (p := good 2) ?_).2 1
  · simp only [add_one_mul, ← add_assoc, H _ (by omega : N + k*p + p ≥ N)]; push_cast; ring
  · have := H (N + k*p) (by omega); simp only [a] at this; omega
