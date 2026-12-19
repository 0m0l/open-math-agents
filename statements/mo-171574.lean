import Mathlib

/-! # A factorization system on Ch(R)
https://mathoverflow.net/questions/171574
-/
namespace OMA.S_mo_171574
open CategoryTheory CategoryTheory.Limits
abbrev Ch (R : Type) [Ring R] := ChainComplex (ModuleCat.{0} R) ℤ
variable {R : Type} [Ring R] {X Y : Ch R}
def square (f : X ⟶ Y) := IsPushout (HomologicalComplex.cyclesMap f 0) (X.iCycles 0) (Y.iCycles 0) (f.f 0)
def E (f : X ⟶ Y) := square f ∧ ∀ n : ℤ, n < 0 → IsIso (f.f n)
/-- The identity lower edge in the second diagram, up to identification. -/
def M (f : X ⟶ Y) := square f ∧ IsIso (f.f 0) ∧ ∀ n : ℤ, 0 < n → IsIso (f.f n)
def orth {A B : Ch R} (e : X ⟶ Y) (m : A ⟶ B) := ∀ (u : X ⟶ A) (v : Y ⟶ B), u ≫ m = e ≫ v → ∃! d : Y ⟶ A, e ≫ d = u ∧ d ≫ m = v
theorem main : ∀ (R : Type) [Ring R],
    (∀ {X Y : Ch R} (f : X ⟶ Y), ∃ (Z : Ch R) (e : X ⟶ Z) (m : Z ⟶ Y), E e ∧ M m ∧ e ≫ m = f) ∧
    (∀ {X Y : Ch R} (e : X ⟶ Y), E e ↔ ∀ {A B : Ch R} (m : A ⟶ B), M m → orth e m) ∧
    (∀ {A B : Ch R} (m : A ⟶ B), M m ↔ ∀ {X Y : Ch R} (e : X ⟶ Y), E e → orth e m) := by sorry
end OMA.S_mo_171574
