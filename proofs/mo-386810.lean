import OMAStatements.S_mo_386810
import Mathlib

namespace OMA_Helpers

def toM (A : Type) [Lean.Grind.AddCommGroup A] : _root_.AddCommGroup A where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc := Lean.Grind.AddCommMonoid.add_assoc
  zero_add := Lean.Grind.AddCommMonoid.zero_add
  add_zero := Lean.Grind.AddCommMonoid.add_zero
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := Lean.Grind.AddCommGroup.neg_add_cancel
  add_comm := Lean.Grind.AddCommMonoid.add_comm
  sub_eq_add_neg := Lean.Grind.AddCommGroup.sub_eq_add_neg

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_386810.main := by
  intro X I A _ U c hN
  letI := OMA_Helpers.toM A
  obtain ⟨h1, h2⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i j hi hj a
    obtain ⟨e1, e2⟩ := h1 x i j hi hj
    have e3 := h2 x i j i j hi hj hi hj
    simp only [OMA.S_mo_386810.comp]
    refine ⟨by rw [e1]; abel, by rw [e2]; abel, -a - c i j i, by abel, ?_⟩
    rw [e1, e2] at e3
    have : c i j i = c j i j := by
      have h : c i j i + 0 = c j i j + 0 := e3
      simpa using h
    rw [this]; abel
  · intro x i j k l hi hj hk hl a b d
    have e := h2 x i j k l hi hj hk hl
    simp only [OMA.S_mo_386810.comp]
    calc a + b + c i j k + d + c i k l = a + b + d + (c i j k + c i k l) := by abel
      _ = a + b + d + (c j k l + c i j l) := congrArg (a + b + d + ·) e
      _ = _ := by abel
  · intro i j k
    simp only [OMA.S_mo_386810.comp]
    abel
  · intro s i j k w
    simp only [OMA.S_mo_386810.comp]
    constructor
    · intro h; rw [h]; abel
    · intro h; rw [h]; abel
