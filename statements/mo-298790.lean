import Mathlib
/-! # Strict A-infinity centre and quasi-isomorphisms
https://mathoverflow.net/questions/298790 -/
namespace OMA.S_mo_298790
abbrev K := ZMod 2
abbrev V := Fin 4 → K
abbrev W := Fin 2 → K
-- Total space of a two-term cochain algebra: two vertices, a degree-zero
-- arrow and a degree-one arrow. The differential identifies the arrows.
def mul (x y : V) : V := ![x 0*y 0,x 1*y 1,x 0*y 2+x 2*y 1,x 0*y 3+x 3*y 1]
def d (x : V) : V := ![0,0,0,x 2]
def homogeneous (i : ℤ) (x : V) : Prop := (i = 0 ∧ x 3 = 0) ∨ (i = 1 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨ x = 0
def proj (x : V) : W := ![x 0,x 1]
def oneV : V := ![1,1,0,0]
-- In characteristic two the binary insertion sum vanishes precisely for
-- commuting elements. All higher products of these DG algebras are zero.
def strictV (x : V) : Prop := d x = 0 ∧ ∀ y, mul x y = mul y x
def strictW (w : W) : Prop := ∀ z : W, w*z = z*w
-- W has pointwise multiplication, degree zero and zero differential.
-- The two cycle/boundary clauses express bijectivity on cohomology.
theorem main : (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
 (∀ x, mul oneV x = x ∧ mul x oneV = x) ∧
 (∀ x y z, mul (x+y) z = mul x z + mul y z ∧ mul x (y+z) = mul x y + mul x z) ∧
 (∀ x y, d (x+y) = d x + d y ∧ d (mul x y) = mul (d x) y + mul x (d y)) ∧
 (∀ x, d (d x) = 0) ∧
 (∀ i j x y, homogeneous i x → homogeneous j y → homogeneous (i+j) (mul x y)) ∧
 (∀ i x, homogeneous i x → homogeneous (i+1) (d x)) ∧
 (∀ x y, proj (x+y) = proj x + proj y ∧ proj (mul x y) = proj x * proj y) ∧
 (∀ x, proj (d x) = 0) ∧ (∀ w, ∃ x, d x = 0 ∧ proj x = w) ∧
 (∀ x, d x = 0 → proj x = 0 → ∃ y, d y = x) ∧
 (∃ w, strictW w ∧ ¬ ∃ x, strictV x ∧ proj x = w) := by sorry
end OMA.S_mo_298790
