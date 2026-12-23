import OMAStatements.S_mo_386810
import Mathlib
namespace OMA.P_mo_386810
/-- A Mathlib additive commutative group structure from a `Lean.Grind.AddCommGroup`. -/
def toM (A : Type) [Lean.Grind.AddCommGroup A] : AddCommGroup A where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := Sub.sub
  add_assoc := Lean.Grind.AddCommMonoid.add_assoc
  zero_add := Lean.Grind.AddCommMonoid.zero_add
  add_zero := Lean.Grind.AddCommMonoid.add_zero
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := Lean.Grind.AddCommGroup.neg_add_cancel
  add_comm := Lean.Grind.AddCommMonoid.add_comm
  sub_eq_add_neg := Lean.Grind.AddCommGroup.sub_eq_add_neg
end OMA.P_mo_386810
/-- Unit laws from normalization, inverse via the (i,j,i,j) cocycle identity, associativity is the cocycle identity; the rest is abelian group algebra. -/
theorem OMA.solution : type_of% @OMA.S_mo_386810.main := by
  intro X I A _ U c hN
  letI := OMA.P_mo_386810.toM A
  obtain ⟨h1, h2⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i j hi hj a
    obtain ⟨e1, e2⟩ := h1 x i j hi hj
    have hc := h2 x i j i j hi hj hi hj
    have hc' : c j i j = c i j i := by
      calc c j i j = c j i j + c i j j := by rw [e2]; abel
        _ = c i j i + c i i j := hc.symm
        _ = c i j i := by rw [e1]; abel
    refine ⟨?_, ?_, -a - c i j i, ?_, ?_⟩
    · simp only [OMA.S_mo_386810.comp]; rw [e1]; abel
    · simp only [OMA.S_mo_386810.comp]; rw [e2]; abel
    · simp only [OMA.S_mo_386810.comp]; abel
    · simp only [OMA.S_mo_386810.comp]; rw [hc']; abel
  · intro x i j k l hi hj hk hl a b d
    have hc := h2 x i j k l hi hj hk hl
    simp only [OMA.S_mo_386810.comp]
    calc a + b + c i j k + d + c i k l = a + b + d + (c i j k + c i k l) := by abel
      _ = a + b + d + (c j k l + c i j l) := congrArg (a + b + d + ·) hc
      _ = a + (b + d + c j k l) + c i j l := by abel
  · intro i j k; simp only [OMA.S_mo_386810.comp]; abel
  · intro s i j k w
    simp only [OMA.S_mo_386810.comp]
    constructor
    · intro h; exact eq_sub_of_add_eq h.symm
    · intro h; rw [h]; abel
