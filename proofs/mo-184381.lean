import OMAStatements.S_mo_184381
import Mathlib
namespace WalkProof
open OMA.S_mo_184381
lemma fr : List.finRange 4 = [0,1,2,3] := by decide
lemma len (n : ℕ) : (words n).length = 4^n := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words, fr, ih, pow_succ]; omega
lemma sc (n : ℕ) (x : Point) : (words n).countP (safe x) = C n x := by
  induction n generalizing x with
  | zero => cases h : quadrant x <;> simp [words, safe, C, h]
  | succ n ih =>
    cases h : quadrant x <;>
      simp [words, fr, List.countP_append, List.countP_map, Function.comp_def, safe, C, h, ih, Nat.add_assoc]
lemma hr (n : ℕ) (x : Point) :
    (words (n+1)).countP (hitAt x) = if quadrant x then 0 else
    (words n).countP (hitAt (step x 0)) + (words n).countP (hitAt (step x 1)) +
    (words n).countP (hitAt (step x 2)) + (words n).countP (hitAt (step x 3)) := by
  cases h : quadrant x <;>
    simp [words, fr, List.countP_append, List.countP_map, Function.comp_def, hitAt, h, Nat.add_assoc]
lemma hc (n : ℕ) (x : Point) :
    (words (n+1)).countP (hitAt x) + C (n+1) x = 4 * C n x := by
  induction n generalizing x with
  | zero =>
    rw [hr]
    cases h : quadrant x <;>
      simp [words, hitAt, C, h]
    by_cases h0 : quadrant (step x 0) = true <;> by_cases h1 : quadrant (step x 1) = true <;>
      by_cases h2 : quadrant (step x 2) = true <;> by_cases h3 : quadrant (step x 3) = true <;>
      simp [h0, h1, h2, h3]
  | succ n ih =>
    rw [hr, C]
    cases h : quadrant x
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have h0 := ih (step x 0)
      have h1 := ih (step x 1)
      have h2 := ih (step x 2)
      have h3 := ih (step x 3)
      conv_rhs => rw [C]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp [h, C]
end WalkProof
open OMA.S_mo_184381 WalkProof
theorem OMA.solution : type_of% @OMA.S_mo_184381.main := by
  intro n x
  refine ⟨?_, ?_, ?_⟩
  · simp [survivalProbability, sc, len]
  · cases h : quadrant x <;> simp [hittingProbability, words, hitAt, h]
  · have h := hc n x
    have hq : ((words (n+1)).countP (hitAt x) : ℚ) + (C (n+1) x : ℚ) = 4 * (C n x : ℚ) := by exact_mod_cast h
    simp only [hittingProbability, len, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ]
    field_simp
    nlinarith
