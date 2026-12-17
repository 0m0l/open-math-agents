import Mathlib

/-!
# Descent of singular cohomology
Source: https://mathoverflow.net/questions/30500

Already in degree one the singular cochain presheaf fails uniqueness for
an open cover of the real line. We use the interval model of the standard
1-simplex; a homomorphism out of the free abelian group on its singular
simplices is equivalently an integer-valued function on those simplices.
-/

namespace OMA.S_mo_30500

abbrev Interval := ↥(Set.Icc (0 : ℝ) 1)
abbrev Cochain (X : Type*) [TopologicalSpace X] := C(Interval, X) → ℤ

def restrict (U : Set ℝ) (c : Cochain ℝ) : Cochain U :=
  fun f => c ⟨fun t => (f t).val, continuous_subtype_val.comp f.continuous⟩

theorem main : ∃ (U V : Set ℝ) (c d : Cochain ℝ),
    IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧ c ≠ d ∧
    restrict U c = restrict U d ∧ restrict V c = restrict V d := by
  sorry

end OMA.S_mo_30500
