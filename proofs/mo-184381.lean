import OMAStatements.S_mo_184381
import Mathlib

open OMA.S_mo_184381

theorem OMA.h_fr4 : List.finRange 4 = [0,1,2,3] := by decide

theorem OMA.h_wc (n : ℕ) (p : List (Fin 4) → Bool) :
    (words (n+1)).countP p = (words n).countP (fun w => p (0::w))
      + (words n).countP (fun w => p (1::w)) + (words n).countP (fun w => p (2::w))
      + (words n).countP (fun w => p (3::w)) := by
  rw [words, OMA.h_fr4]
  simp [List.flatMap, List.countP_append, List.countP_map, Function.comp_def]
  omega

theorem OMA.h_len (n : ℕ) : (words n).length = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, OMA.h_fr4]
    simp [List.flatMap, ih]
    ring

theorem OMA.h_C (n : ℕ) (x : Point) : C (n+1) x = if quadrant x then 0 else
      C n (step x 0) + C n (step x 1) + C n (step x 2) + C n (step x 3) := rfl

theorem OMA.h_safe (n : ℕ) : ∀ x, (words n).countP (safe x) = C n x := by
  induction n with
  | zero => intro x; cases h : quadrant x <;> simp [words, safe, C, h]
  | succ n ih =>
    intro x
    rw [OMA.h_wc, OMA.h_C]
    cases h : quadrant x
    · simp only [safe, h, Bool.not_false, Bool.true_and]
      rw [ih, ih, ih, ih]
      simp
    · simp [safe, h]

theorem OMA.h_hit0 (x : Point) : (words 0).countP (hitAt x) = if quadrant x then 1 else 0 := by
  cases h : quadrant x <;> simp [words, hitAt, h]

theorem OMA.h_hitS (n : ℕ) (x : Point) : (words (n+1)).countP (hitAt x) = if quadrant x then 0 else
    (words n).countP (hitAt (step x 0)) + (words n).countP (hitAt (step x 1))
    + (words n).countP (hitAt (step x 2)) + (words n).countP (hitAt (step x 3)) := by
  rw [OMA.h_wc]
  cases h : quadrant x
  · simp only [hitAt, h, Bool.not_false, Bool.true_and]
    simp
  · simp [hitAt, h]

theorem OMA.h_key (n : ℕ) : ∀ x, (words (n+1)).countP (hitAt x) + C (n+1) x = 4 * C n x := by
  induction n with
  | zero =>
    intro x
    rw [OMA.h_hitS, OMA.h_C]
    cases h : quadrant x
    · simp only [OMA.h_hit0, C, h]
      cases h0 : quadrant (step x 0) <;> cases h1 : quadrant (step x 1) <;>
        cases h2 : quadrant (step x 2) <;> cases h3 : quadrant (step x 3) <;> simp
    · simp [C, h]
  | succ n ih =>
    intro x
    rw [OMA.h_hitS, OMA.h_C (n+1) x, OMA.h_C n x]
    cases h : quadrant x
    · simp only [Bool.false_eq_true, if_false]
      have e0 := ih (step x 0)
      have e1 := ih (step x 1)
      have e2 := ih (step x 2)
      have e3 := ih (step x 3)
      omega
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_184381.main := by
  intro n x
  refine ⟨?_, ?_, ?_⟩
  · unfold survivalProbability
    rw [OMA.h_safe, OMA.h_len]
    push_cast
    rfl
  · unfold hittingProbability
    rw [OMA.h_hit0, OMA.h_len]
    split <;> simp
  · unfold hittingProbability
    rw [OMA.h_len]
    have k := OMA.h_key n x
    have k' : ((words (n+1)).countP (hitAt x) : ℚ) = 4 * (C n x : ℚ) - (C (n+1) x : ℚ) := by
      have : ((words (n+1)).countP (hitAt x) : ℚ) + (C (n+1) x : ℚ) = 4 * (C n x : ℚ) := by
        exact_mod_cast k
      linarith
    rw [k']
    push_cast
    field_simp
    ring
