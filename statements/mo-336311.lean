import Mathlib
/-! # Specialization of an irreducible polynomial and monogeneous ring of integers
Source: https://mathoverflow.net/questions/336311

A constant integral-coefficient family gives a counterexample to both questions.
Nonzero scalars are understood, as in the asserted equality of fields in the source.
-/
namespace OMA.S_mo_336311
open Polynomial
 theorem main :
 ∃ P : (ℚ[X])[X], P.Monic ∧ P.natDegree = 2 ∧ Irreducible P ∧
 (∃ Q : (ℤ[X])[X], Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) = P) ∧
 (∀ x : ℚ, let p := P.map (Polynomial.evalRingHom x)
   Irreducible p ∧ ∀ α : ℂ, (p.map (algebraMap ℚ ℂ)).IsRoot α →
   ∀ a : ℤ, a ≠ 0 → ∃ β : ℂ,
     β ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) ∧
     IsIntegral ℤ β ∧ β ∉ Algebra.adjoin ℤ ({(a : ℂ) * α} : Set ℂ)) := by sorry
end OMA.S_mo_336311
