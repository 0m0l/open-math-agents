import OMAStatements.S_mo_171438
import Mathlib

open OMA.S_mo_171438 in
theorem OMA.W2320.iter_not171438 (g : Nat) (x : Bool) :
    (boolNotFlow.act g) (not x) = not ((boolNotFlow.act g) x) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    change not ((boolNotFlow.act g) (not x)) = not (not ((boolNotFlow.act g) x))
    rw [ih]

open OMA.S_mo_171438 in
theorem OMA.solution : type_of% @OMA.S_mo_171438.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X; rfl
    · intro F; rfl
    · intro X; rfl
    · intros; rfl
    · intros; rfl
    · intros; rfl
  · intro A step
    refine ⟨rfl, ?_⟩
    intro X hobj hact
    obtain ⟨obj, act, act_one, act_mul⟩ := X
    subst hobj
    have h1 : act (1 : Nat) = step := eq_of_heq hact
    have key : act = (iterFlow obj step).act := by
      funext n
      induction n with
      | zero => exact act_one
      | succ n ih =>
        have := act_mul (n : Nat) (1 : Nat)
        change act (n + 1) = setCat.comp (act n) (act (1 : Nat)) at this
        rw [this, ih, h1]
        rfl
    unfold iterFlow at key ⊢
    congr 1
  · refine ⟨⟨⟨not, ?_⟩, rfl⟩, ?_⟩
    · intro g
      funext x
      exact (OMA.W2320.iter_not171438 g x).symm
    · rintro ⟨φ, hφ⟩
      have := congrFun (φ.equivariant (1 : Nat)) false
      rw [hφ] at this
      change false = true at this
      exact absurd this (by decide)
