import Mathlib

/-!
Source: https://mathoverflow.net/questions/146145
Credit: @Kay0k1

Flat cotangent coordinates in dimension three. The standard complex rotation squares to minus identity, preserves the canonical symplectic form and induces a positive metric. Only linear compatibility is formalized, not global Ricci flatness or obstructions.
-/

namespace OMA.S_mo_146145

theorem main :
  let V := Fin 3 → ℝ
  let J : V × V → V × V := fun x => (-x.2,x.1)
  let w : V × V → V × V → ℝ := fun x y => ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i)
  ∀ x y, J (J x) = -x ∧ w (J x) (J y) = w x y ∧ (x ≠ 0 → 0 < w x (J x)) := by
  sorry

end OMA.S_mo_146145
