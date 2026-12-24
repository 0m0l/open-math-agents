import OMAStatements.S_mo_33585
import Mathlib

/-!
Take the piece of integer degree `n` to be the piece of the given grading at the class of `n`
modulo two. The unit, product and differential conditions follow from the same conditions for the
given grading, because the cast to `ZMod 2` sends `0`, `1` and sums to `0`, `1` and sums. The sign
in the Leibniz rule only depends on the class of the degree modulo two, so that rule is unchanged.
-/

theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  refine ⟨⟨fun a b n => A.piece a b (n : ZMod 2), ?_, ?_, ?_, ?_⟩, fun a b n => rfl⟩
  · intro a
    show T.id a ∈ A.piece a a ((0 : ℤ) : ZMod 2)
    rw [Int.cast_zero]
    exact A.unit_mem a
  · intro a b c i j y x hy hx
    show T.comp y x ∈ A.piece a c ((i + j : ℤ) : ZMod 2)
    rw [Int.cast_add]
    exact A.mul_mem hy hx
  · intro a b i x hx
    show T.d x ∈ A.piece a b ((i + 1 : ℤ) : ZMod 2)
    rw [Int.cast_add, Int.cast_one]
    exact A.d_mem hx
  · intro a b c i y x hy
    exact A.leib x hy
