import Mathlib

/-
Source: https://mathoverflow.net/questions/168359
Credit: @Kay0k1
B3, degree two: the right unreduced Burau Fox boundary for aba=bab has zero kernel over any domain with t distinct from one, including rational Laurent polynomials. Blocks are I-B+AB and A-I-BA, acting on rows. The identification with group homology via the aspherical presentation is external.
-/

namespace OMA.S_mo_168359

theorem main :
  ∀ (R : Type) [CommRing R] [IsDomain R] (t x y z : R), t ≠ 1 → (
    ((x*(1-t)+y, x*t*(1-t)+y*t, x*t^2-y*t+z) = (0,0,0) ∧
     (-x+y*t-z, -y, -y*t) = (0,0,0)) ↔ x = 0 ∧ y = 0 ∧ z = 0) := by
  sorry

end OMA.S_mo_168359
