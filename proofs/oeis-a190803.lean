import OMAStatements.S_oeis_a190803
import Mathlib

open OMA.S_oeis_a190803 Gen

theorem P {i k x} (h : Gen i k x) : (-1 ≤ i → -1 ≤ k → 0 < x) ∧
    (i % 2 = 1 → k % 2 = 0 → x % 2 = 1) ∧ (i = -1 → k = 1 → x % 3 = 1) := by
  induction h <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a190803.main := by
  intro n _
  and_intros <;> refine congrArg (Nat.nth · (n-1)) (funext fun b => propext ⟨fun ⟨u, h⟩ => ?_, fun h => ⟨by grind [P h], ?_⟩⟩)
  any_goals
    generalize (b:ℤ) = x at h ⊢
    induction h <;> grind [→ two, → three, one, @one 1 2, @one (-1) 1]
  all_goals
    have := Int.natCast_pos.2 u
    generalize (b:ℤ) = y at *
    generalize e : (_:ℤ) + _ = x at h
    induction h generalizing y with
    | one => grind [one]
    | @two x h a =>
      have := P h
      first
      | convert two (a (x/2+1) (by omega) (by omega)) using 1; omega
      | convert two (a (x/3) (by omega) (by omega)) using 1; omega
    | @three x h a =>
      have := P h
      first
      | convert h using 1; omega
      | convert three (a (x/2+1) (by omega) (by omega)) using 1; omega
      | by_cases 0 < x/3
        · convert three (a (x/3) (by omega) (by omega)) using 1; omega
        · convert one using 1; omega
