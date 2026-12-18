import OMAStatements.S_oeis_a288478
import Mathlib

/-! From word 1 on, every word is `false` followed by blocks `T F^k` (k = 0, 1, 2); the pass acts on
blocks as the substitution `P`, so with block weights 1, 2, 3 the length satisfies T^3 = 3T^2 - T - 1. -/

namespace G288

open OMA.S_oeis_a288478

inductive B | a | b | c

def R : List B → List Bool
  | [] => []
  | .a :: r => true :: R r
  | .b :: r => true :: false :: R r
  | .c :: r => true :: false :: false :: R r

def P : B → List B
  | .a => [.a, .b]
  | .b => [.a, .c]
  | .c => [.a, .c, .b, .a]

def F : List B → List B
  | [] => []
  | x :: r => P x ++ F r

def S : ℕ → List B
  | 0 => [.b, .a]
  | n + 1 => F (S n)

def L : B → ℤ
  | .a => 1
  | .b => 2
  | .c => 3

def W : List B → ℤ
  | [] => 0
  | x :: r => L x + W r

theorem hr (l : List B) :
    rewriteWord (R l) = R (F l) ∧ rewriteWord (false :: R l) = false :: R (F l) := by
  induction l with
  | nil => simp [R, F, rewriteWord]
  | cons x r ih => cases x <;> simp [R, P, F, rewriteWord, ih]

theorem hw (n : ℕ) : word (n + 1) = false :: R (S n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, Function.iterate_succ_apply', ← word, ih, (hr _).2] <;> rfl

theorem hl (l : List B) : ((R l).length : ℤ) = W l := by
  induction l with
  | nil => rfl
  | cons x r ih => cases x <;> simp [R, W, L, ih] <;> omega

theorem h3 (l : List B) : W (F (F (F l))) = 3 * W (F (F l)) - W (F l) - W l := by
  induction l with
  | nil => simp [F, W]
  | cons x r ih => cases x <;> simp [F, P, W, L] <;> linarith

end G288

open OMA.S_oeis_a288478 G288 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288478.main := by
  have h (k : ℕ) : ((word (k + 1)).length : ℤ) = W (S k) + 1 := by
    rw [hw, List.length_cons, Nat.cast_succ, hl]
  have key (n : ℕ) : ((word (n + 1)).length : ℤ) = a (n + 1) ∧
      ((word (n + 2)).length : ℤ) = a (n + 2) ∧ ((word (n + 3)).length : ℤ) = a (n + 3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have e1 := h n
      have e2 : ((word (n + 2)).length : ℤ) = W (S (n + 1)) + 1 := h _
      have e3 : ((word (n + 3)).length : ℤ) = W (S (n + 2)) + 1 := h _
      have e4 : ((word (n + 4)).length : ℤ) = W (S (n + 3)) + 1 := h _
      have ea : a (n + 4) = 3 * a (n + 3) - a (n + 2) - a (n + 1) := rfl
      have : W (S (n + 3)) = 3 * W (S (n + 2)) - W (S (n + 1)) - W (S n) := h3 _
      show ((word (n + 4)).length : ℤ) = a (n + 4)
      linarith [ih.1, ih.2.1, ih.2.2]
  intro n
  cases n with
  | zero => decide
  | succ n => exact (key n).1
