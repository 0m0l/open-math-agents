import Mathlib
/-! # Existence of a canonical embedding from a quotient of the atom word monoid to another
https://mathoverflow.net/questions/261628 -/
namespace OMA.S_mo_261628
abbrev H := Multiplicative (ℕ × ℤ)
abbrev A := {a : H // Irreducible a}
abbrev W := FreeMonoid A
def deg : W →* Multiplicative ℕ := FreeMonoid.lift (fun _ => Multiplicative.ofAdd 1)
def ev : W →* H := FreeMonoid.lift Subtype.val
def red := Con.ker deg
def fine := red ⊓ Con.ker ev
def shear (a : H) : H := Multiplicative.ofAdd (a.toAdd.1, a.toAdd.2 + a.toAdd.1)
/-- No embedding natural even under the shear automorphism. For this monoid the atoms
are precisely the elements of degree one, all associate, so the reduced invariant is length. -/
theorem main : (∀ a : H, Irreducible a ↔ a.toAdd.1 = 1) ∧
 (∀ a b : A, Associated a.val b.val) ∧
 (∃ s : H ≃* H, ∀ x, s x = shear x) ∧
 ¬ ∃ f : red.Quotient →* fine.Quotient, Function.Injective f ∧
 ∀ (w v v' : W), f (red.mk' w) = fine.mk' v → ev v' = shear (ev v) → deg v' = deg v → f (red.mk' w) = fine.mk' v' := by sorry
end OMA.S_mo_261628
