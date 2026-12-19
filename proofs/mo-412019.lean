import OMAStatements.S_mo_412019
import Mathlib

open OMA.S_mo_412019
open scoped Quaternion BigOperators

private def coords {F : Type} [CommRing F] (x : Octonion F) : Fin 8 → F :=
  ![x.1.re,x.1.imI,x.1.imJ,x.1.imK,x.2.re,x.2.imI,x.2.imJ,x.2.imK]

private def mk8 {F : Type} [CommRing F] (z : Fin 8 → F) : Octonion F :=
  (⟨z 0,z 1,z 2,z 3⟩,⟨z 4,z 5,z 6,z 7⟩)

private def latMap : ((Fin 8 → ℤ) × ℤ) →+ Octonion ℚ where
  toFun z := mk8 (fun i => (z.1 i : ℚ) + (z.2 : ℚ)/2)
  map_zero' := by
    apply Prod.ext <;> apply Quaternion.ext <;> change (0 : ℚ) + 0/2 = 0 <;> norm_num
  map_add' x y := by
    apply Prod.ext <;> apply Quaternion.ext
    · change ((x.1 0+y.1 0 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 0 : ℚ)+(x.2 : ℚ)/2) + ((y.1 0 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 1+y.1 1 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 1 : ℚ)+(x.2 : ℚ)/2) + ((y.1 1 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 2+y.1 2 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 2 : ℚ)+(x.2 : ℚ)/2) + ((y.1 2 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 3+y.1 3 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 3 : ℚ)+(x.2 : ℚ)/2) + ((y.1 3 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 4+y.1 4 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 4 : ℚ)+(x.2 : ℚ)/2) + ((y.1 4 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 5+y.1 5 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 5 : ℚ)+(x.2 : ℚ)/2) + ((y.1 5 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 6+y.1 6 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 6 : ℚ)+(x.2 : ℚ)/2) + ((y.1 6 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring
    · change ((x.1 7+y.1 7 : ℤ) : ℚ) + ((x.2+y.2 : ℤ) : ℚ)/2 = ((x.1 7 : ℚ)+(x.2 : ℚ)/2) + ((y.1 7 : ℚ)+(y.2 : ℚ)/2)
      push_cast
      ring

private def lat := latMap.range

private theorem lat_mul {x y : Octonion ℚ} (hx : x ∈ lat) (hy : y ∈ lat) :
    octMul x y ∈ lat := by
  rcases hx with ⟨⟨z,t⟩,rfl⟩
  rcases hy with ⟨⟨w,u⟩,rfl⟩
  refine ⟨(![-2*t*u - t*(w 1) - t*(w 2) - t*(w 3) - t*(w 4) - t*(w 5) - t*(w 6) - t*(w 7) - u*(z 1) - u*(z 2) - u*(z 3) - u*(z 4) - u*(z 5) - u*(z 6) - u*(z 7) + (w 0)*(z 0) - (w 1)*(z 1) - (w 2)*(z 2) - (w 3)*(z 3) - (w 4)*(z 4) - (w 5)*(z 5) - (w 6)*(z 6) - (w 7)*(z 7),
    -t*(w 2) - t*(w 4) - t*(w 7) - u*(z 3) - u*(z 5) - u*(z 6) + (w 0)*(z 1) + (w 1)*(z 0) - (w 2)*(z 3) + (w 3)*(z 2) - (w 4)*(z 5) + (w 5)*(z 4) + (w 6)*(z 7) - (w 7)*(z 6),
    -t*(w 3) - t*(w 4) - t*(w 5) - u*(z 1) - u*(z 6) - u*(z 7) + (w 0)*(z 2) + (w 1)*(z 3) + (w 2)*(z 0) - (w 3)*(z 1) - (w 4)*(z 6) - (w 5)*(z 7) + (w 6)*(z 4) + (w 7)*(z 5),
    -t*(w 1) - t*(w 4) - t*(w 6) - u*(z 2) - u*(z 5) - u*(z 7) + (w 0)*(z 3) - (w 1)*(z 2) + (w 2)*(z 1) + (w 3)*(z 0) - (w 4)*(z 7) + (w 5)*(z 6) - (w 6)*(z 5) + (w 7)*(z 4),
    -t*(w 5) - t*(w 6) - t*(w 7) - u*(z 1) - u*(z 2) - u*(z 3) + (w 0)*(z 4) + (w 1)*(z 5) + (w 2)*(z 6) + (w 3)*(z 7) + (w 4)*(z 0) - (w 5)*(z 1) - (w 6)*(z 2) - (w 7)*(z 3),
    -t*(w 1) - t*(w 3) - t*(w 7) - u*(z 2) - u*(z 4) - u*(z 6) + (w 0)*(z 5) - (w 1)*(z 4) + (w 2)*(z 7) - (w 3)*(z 6) + (w 4)*(z 1) + (w 5)*(z 0) + (w 6)*(z 3) - (w 7)*(z 2),
    -t*(w 1) - t*(w 2) - t*(w 5) - u*(z 3) - u*(z 4) - u*(z 7) + (w 0)*(z 6) - (w 1)*(z 7) - (w 2)*(z 4) + (w 3)*(z 5) + (w 4)*(z 2) - (w 5)*(z 3) + (w 6)*(z 0) + (w 7)*(z 1),
    -t*(w 2) - t*(w 3) - t*(w 6) - u*(z 1) - u*(z 4) - u*(z 5) + (w 0)*(z 7) + (w 1)*(z 6) - (w 2)*(z 5) - (w 3)*(z 4) + (w 4)*(z 3) + (w 5)*(z 2) - (w 6)*(z 1) + (w 7)*(z 0)], (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u), ?_⟩
  apply Prod.ext <;> apply Quaternion.ext
  · change ((-2*t*u - t*(w 1) - t*(w 2) - t*(w 3) - t*(w 4) - t*(w 5) - t*(w 6) - t*(w 7) - u*(z 1) - u*(z 2) - u*(z 3) - u*(z 4) - u*(z 5) - u*(z 6) - u*(z 7) + (w 0)*(z 0) - (w 1)*(z 1) - (w 2)*(z 2) - (w 3)*(z 3) - (w 4)*(z 4) - (w 5)*(z 5) - (w 6)*(z 6) - (w 7)*(z 7) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((z 0 : ℚ) + (t : ℚ)/2)*((w 0 : ℚ) + (u : ℚ)/2) + (-1)*((z 1 : ℚ) + (t : ℚ)/2)*((w 1 : ℚ) + (u : ℚ)/2) + (-1)*((z 2 : ℚ) + (t : ℚ)/2)*((w 2 : ℚ) + (u : ℚ)/2) + 0*(-1)*((z 2 : ℚ) + (t : ℚ)/2)*((w 3 : ℚ) + (u : ℚ)/2) - (-1)*(-1)*((z 3 : ℚ) + (t : ℚ)/2)*((w 3 : ℚ) + (u : ℚ)/2))-((((w 4 : ℚ) + (u : ℚ)/2)+0*((w 5 : ℚ) + (u : ℚ)/2))*((z 4 : ℚ) + (t : ℚ)/2) + (-1)*(-((w 5 : ℚ) + (u : ℚ)/2))*((z 5 : ℚ) + (t : ℚ)/2) + (-1)*(-((w 6 : ℚ) + (u : ℚ)/2))*((z 6 : ℚ) + (t : ℚ)/2) + 0*(-1)*(-((w 6 : ℚ) + (u : ℚ)/2))*((z 7 : ℚ) + (t : ℚ)/2) - (-1)*(-1)*(-((w 7 : ℚ) + (u : ℚ)/2))*((z 7 : ℚ) + (t : ℚ)/2)))
    push_cast
    ring
  · change ((-t*(w 2) - t*(w 4) - t*(w 7) - u*(z 3) - u*(z 5) - u*(z 6) + (w 0)*(z 1) + (w 1)*(z 0) - (w 2)*(z 3) + (w 3)*(z 2) - (w 4)*(z 5) + (w 5)*(z 4) + (w 6)*(z 7) - (w 7)*(z 6) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((z 0 : ℚ) + (t : ℚ)/2)*((w 1 : ℚ) + (u : ℚ)/2) + ((z 1 : ℚ) + (t : ℚ)/2)*((w 0 : ℚ) + (u : ℚ)/2) + 0*((z 1 : ℚ) + (t : ℚ)/2)*((w 1 : ℚ) + (u : ℚ)/2) - (-1)*((z 2 : ℚ) + (t : ℚ)/2)*((w 3 : ℚ) + (u : ℚ)/2) + (-1)*((z 3 : ℚ) + (t : ℚ)/2)*((w 2 : ℚ) + (u : ℚ)/2))-((((w 4 : ℚ) + (u : ℚ)/2)+0*((w 5 : ℚ) + (u : ℚ)/2))*((z 5 : ℚ) + (t : ℚ)/2) + (-((w 5 : ℚ) + (u : ℚ)/2))*((z 4 : ℚ) + (t : ℚ)/2) + 0*(-((w 5 : ℚ) + (u : ℚ)/2))*((z 5 : ℚ) + (t : ℚ)/2) - (-1)*(-((w 6 : ℚ) + (u : ℚ)/2))*((z 7 : ℚ) + (t : ℚ)/2) + (-1)*(-((w 7 : ℚ) + (u : ℚ)/2))*((z 6 : ℚ) + (t : ℚ)/2)))
    push_cast
    ring
  · change ((-t*(w 3) - t*(w 4) - t*(w 5) - u*(z 1) - u*(z 6) - u*(z 7) + (w 0)*(z 2) + (w 1)*(z 3) + (w 2)*(z 0) - (w 3)*(z 1) - (w 4)*(z 6) - (w 5)*(z 7) + (w 6)*(z 4) + (w 7)*(z 5) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((z 0 : ℚ) + (t : ℚ)/2)*((w 2 : ℚ) + (u : ℚ)/2) + (-1)*((z 1 : ℚ) + (t : ℚ)/2)*((w 3 : ℚ) + (u : ℚ)/2) + ((z 2 : ℚ) + (t : ℚ)/2)*((w 0 : ℚ) + (u : ℚ)/2) + 0*((z 2 : ℚ) + (t : ℚ)/2)*((w 1 : ℚ) + (u : ℚ)/2) - (-1)*((z 3 : ℚ) + (t : ℚ)/2)*((w 1 : ℚ) + (u : ℚ)/2))-((((w 4 : ℚ) + (u : ℚ)/2)+0*((w 5 : ℚ) + (u : ℚ)/2))*((z 6 : ℚ) + (t : ℚ)/2) + (-1)*(-((w 5 : ℚ) + (u : ℚ)/2))*((z 7 : ℚ) + (t : ℚ)/2) + (-((w 6 : ℚ) + (u : ℚ)/2))*((z 4 : ℚ) + (t : ℚ)/2) + 0*(-((w 6 : ℚ) + (u : ℚ)/2))*((z 5 : ℚ) + (t : ℚ)/2) - (-1)*(-((w 7 : ℚ) + (u : ℚ)/2))*((z 5 : ℚ) + (t : ℚ)/2)))
    push_cast
    ring
  · change ((-t*(w 1) - t*(w 4) - t*(w 6) - u*(z 2) - u*(z 5) - u*(z 7) + (w 0)*(z 3) - (w 1)*(z 2) + (w 2)*(z 1) + (w 3)*(z 0) - (w 4)*(z 7) + (w 5)*(z 6) - (w 6)*(z 5) + (w 7)*(z 4) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((z 0 : ℚ) + (t : ℚ)/2)*((w 3 : ℚ) + (u : ℚ)/2) + ((z 1 : ℚ) + (t : ℚ)/2)*((w 2 : ℚ) + (u : ℚ)/2) + 0*((z 1 : ℚ) + (t : ℚ)/2)*((w 3 : ℚ) + (u : ℚ)/2) - ((z 2 : ℚ) + (t : ℚ)/2)*((w 1 : ℚ) + (u : ℚ)/2) + ((z 3 : ℚ) + (t : ℚ)/2)*((w 0 : ℚ) + (u : ℚ)/2))-((((w 4 : ℚ) + (u : ℚ)/2)+0*((w 5 : ℚ) + (u : ℚ)/2))*((z 7 : ℚ) + (t : ℚ)/2) + (-((w 5 : ℚ) + (u : ℚ)/2))*((z 6 : ℚ) + (t : ℚ)/2) + 0*(-((w 5 : ℚ) + (u : ℚ)/2))*((z 7 : ℚ) + (t : ℚ)/2) - (-((w 6 : ℚ) + (u : ℚ)/2))*((z 5 : ℚ) + (t : ℚ)/2) + (-((w 7 : ℚ) + (u : ℚ)/2))*((z 4 : ℚ) + (t : ℚ)/2)))
    push_cast
    ring
  · change ((-t*(w 5) - t*(w 6) - t*(w 7) - u*(z 1) - u*(z 2) - u*(z 3) + (w 0)*(z 4) + (w 1)*(z 5) + (w 2)*(z 6) + (w 3)*(z 7) + (w 4)*(z 0) - (w 5)*(z 1) - (w 6)*(z 2) - (w 7)*(z 3) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((w 4 : ℚ) + (u : ℚ)/2)*((z 0 : ℚ) + (t : ℚ)/2) + (-1)*((w 5 : ℚ) + (u : ℚ)/2)*((z 1 : ℚ) + (t : ℚ)/2) + (-1)*((w 6 : ℚ) + (u : ℚ)/2)*((z 2 : ℚ) + (t : ℚ)/2) + 0*(-1)*((w 6 : ℚ) + (u : ℚ)/2)*((z 3 : ℚ) + (t : ℚ)/2) - (-1)*(-1)*((w 7 : ℚ) + (u : ℚ)/2)*((z 3 : ℚ) + (t : ℚ)/2))+(((z 4 : ℚ) + (t : ℚ)/2)*(((w 0 : ℚ) + (u : ℚ)/2)+0*((w 1 : ℚ) + (u : ℚ)/2)) + (-1)*((z 5 : ℚ) + (t : ℚ)/2)*(-((w 1 : ℚ) + (u : ℚ)/2)) + (-1)*((z 6 : ℚ) + (t : ℚ)/2)*(-((w 2 : ℚ) + (u : ℚ)/2)) + 0*(-1)*((z 6 : ℚ) + (t : ℚ)/2)*(-((w 3 : ℚ) + (u : ℚ)/2)) - (-1)*(-1)*((z 7 : ℚ) + (t : ℚ)/2)*(-((w 3 : ℚ) + (u : ℚ)/2))))
    push_cast
    ring
  · change ((-t*(w 1) - t*(w 3) - t*(w 7) - u*(z 2) - u*(z 4) - u*(z 6) + (w 0)*(z 5) - (w 1)*(z 4) + (w 2)*(z 7) - (w 3)*(z 6) + (w 4)*(z 1) + (w 5)*(z 0) + (w 6)*(z 3) - (w 7)*(z 2) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((w 4 : ℚ) + (u : ℚ)/2)*((z 1 : ℚ) + (t : ℚ)/2) + ((w 5 : ℚ) + (u : ℚ)/2)*((z 0 : ℚ) + (t : ℚ)/2) + 0*((w 5 : ℚ) + (u : ℚ)/2)*((z 1 : ℚ) + (t : ℚ)/2) - (-1)*((w 6 : ℚ) + (u : ℚ)/2)*((z 3 : ℚ) + (t : ℚ)/2) + (-1)*((w 7 : ℚ) + (u : ℚ)/2)*((z 2 : ℚ) + (t : ℚ)/2))+(((z 4 : ℚ) + (t : ℚ)/2)*(-((w 1 : ℚ) + (u : ℚ)/2)) + ((z 5 : ℚ) + (t : ℚ)/2)*(((w 0 : ℚ) + (u : ℚ)/2)+0*((w 1 : ℚ) + (u : ℚ)/2)) + 0*((z 5 : ℚ) + (t : ℚ)/2)*(-((w 1 : ℚ) + (u : ℚ)/2)) - (-1)*((z 6 : ℚ) + (t : ℚ)/2)*(-((w 3 : ℚ) + (u : ℚ)/2)) + (-1)*((z 7 : ℚ) + (t : ℚ)/2)*(-((w 2 : ℚ) + (u : ℚ)/2))))
    push_cast
    ring
  · change ((-t*(w 1) - t*(w 2) - t*(w 5) - u*(z 3) - u*(z 4) - u*(z 7) + (w 0)*(z 6) - (w 1)*(z 7) - (w 2)*(z 4) + (w 3)*(z 5) + (w 4)*(z 2) - (w 5)*(z 3) + (w 6)*(z 0) + (w 7)*(z 1) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((w 4 : ℚ) + (u : ℚ)/2)*((z 2 : ℚ) + (t : ℚ)/2) + (-1)*((w 5 : ℚ) + (u : ℚ)/2)*((z 3 : ℚ) + (t : ℚ)/2) + ((w 6 : ℚ) + (u : ℚ)/2)*((z 0 : ℚ) + (t : ℚ)/2) + 0*((w 6 : ℚ) + (u : ℚ)/2)*((z 1 : ℚ) + (t : ℚ)/2) - (-1)*((w 7 : ℚ) + (u : ℚ)/2)*((z 1 : ℚ) + (t : ℚ)/2))+(((z 4 : ℚ) + (t : ℚ)/2)*(-((w 2 : ℚ) + (u : ℚ)/2)) + (-1)*((z 5 : ℚ) + (t : ℚ)/2)*(-((w 3 : ℚ) + (u : ℚ)/2)) + ((z 6 : ℚ) + (t : ℚ)/2)*(((w 0 : ℚ) + (u : ℚ)/2)+0*((w 1 : ℚ) + (u : ℚ)/2)) + 0*((z 6 : ℚ) + (t : ℚ)/2)*(-((w 1 : ℚ) + (u : ℚ)/2)) - (-1)*((z 7 : ℚ) + (t : ℚ)/2)*(-((w 1 : ℚ) + (u : ℚ)/2))))
    push_cast
    ring
  · change ((-t*(w 2) - t*(w 3) - t*(w 6) - u*(z 1) - u*(z 4) - u*(z 5) + (w 0)*(z 7) + (w 1)*(z 6) - (w 2)*(z 5) - (w 3)*(z 4) + (w 4)*(z 3) + (w 5)*(z 2) - (w 6)*(z 1) + (w 7)*(z 0) : ℤ) : ℚ) + (((z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7)*u + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)*t + t*u : ℤ) : ℚ)/2 = ((((w 4 : ℚ) + (u : ℚ)/2)*((z 3 : ℚ) + (t : ℚ)/2) + ((w 5 : ℚ) + (u : ℚ)/2)*((z 2 : ℚ) + (t : ℚ)/2) + 0*((w 5 : ℚ) + (u : ℚ)/2)*((z 3 : ℚ) + (t : ℚ)/2) - ((w 6 : ℚ) + (u : ℚ)/2)*((z 1 : ℚ) + (t : ℚ)/2) + ((w 7 : ℚ) + (u : ℚ)/2)*((z 0 : ℚ) + (t : ℚ)/2))+(((z 4 : ℚ) + (t : ℚ)/2)*(-((w 3 : ℚ) + (u : ℚ)/2)) + ((z 5 : ℚ) + (t : ℚ)/2)*(-((w 2 : ℚ) + (u : ℚ)/2)) + 0*((z 5 : ℚ) + (t : ℚ)/2)*(-((w 3 : ℚ) + (u : ℚ)/2)) - ((z 6 : ℚ) + (t : ℚ)/2)*(-((w 1 : ℚ) + (u : ℚ)/2)) + ((z 7 : ℚ) + (t : ℚ)/2)*(((w 0 : ℚ) + (u : ℚ)/2)+0*((w 1 : ℚ) + (u : ℚ)/2))))
    push_cast
    ring

private theorem lat_order : IsOrder lat := by
  refine ⟨Module.Finite.of_surjective latMap.rangeRestrict.toIntLinearMap
    latMap.rangeRestrict_surjective, ?_, ?_, fun x hx y hy => lat_mul hx hy⟩
  · apply top_unique
    intro x _
    have hb (i : Fin 8) : mk8 (fun j => if j = i then (1 : ℚ) else 0) ∈
        Submodule.span ℚ (lat : Set (Octonion ℚ)) := by
      apply Submodule.subset_span
      refine ⟨(fun j => if j = i then 1 else 0, 0), ?_⟩
      fin_cases i <;> ext <;> norm_num [latMap, mk8] <;> rfl
    have h := Submodule.sum_mem (Submodule.span ℚ (lat : Set (Octonion ℚ)))
      (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (coords x i) (hb i))
    convert h using 1
    apply Prod.ext <;> apply Quaternion.ext <;> simp [Fin.sum_univ_succ, coords, mk8]
    · change x.1.re = x.1.re * 1 + (x.1.imI * 0 + (x.1.imJ * 0 + (x.1.imK * 0 + (x.2.re * 0 + (x.2.imI * 0 + (x.2.imJ * 0 + (x.2.imK * 0)))))))
      ring
    · change x.1.imI = x.1.re * 0 + (x.1.imI * 1 + (x.1.imJ * 0 + (x.1.imK * 0 + (x.2.re * 0 + (x.2.imI * 0 + (x.2.imJ * 0 + (x.2.imK * 0)))))))
      ring
    · change x.1.imJ = x.1.re * 0 + (x.1.imI * 0 + (x.1.imJ * 1 + (x.1.imK * 0 + (x.2.re * 0 + (x.2.imI * 0 + (x.2.imJ * 0 + (x.2.imK * 0)))))))
      ring
    · change x.1.imK = x.1.re * 0 + (x.1.imI * 0 + (x.1.imJ * 0 + (x.1.imK * 1 + (x.2.re * 0 + (x.2.imI * 0 + (x.2.imJ * 0 + (x.2.imK * 0)))))))
      ring
    · change x.2.re = x.1.re * 0 + (x.1.imI * 0 + (x.1.imJ * 0 + (x.1.imK * 0 + (x.2.re * 1 + (x.2.imI * 0 + (x.2.imJ * 0 + (x.2.imK * 0)))))))
      ring
    · change x.2.imI = x.1.re * 0 + (x.1.imI * 0 + (x.1.imJ * 0 + (x.1.imK * 0 + (x.2.re * 0 + (x.2.imI * 1 + (x.2.imJ * 0 + (x.2.imK * 0)))))))
      ring
    · change x.2.imJ = x.1.re * 0 + (x.1.imI * 0 + (x.1.imJ * 0 + (x.1.imK * 0 + (x.2.re * 0 + (x.2.imI * 0 + (x.2.imJ * 1 + (x.2.imK * 0)))))))
      ring
    · change x.2.imK = x.1.re * 0 + (x.1.imI * 0 + (x.1.imJ * 0 + (x.1.imK * 0 + (x.2.re * 0 + (x.2.imI * 0 + (x.2.imJ * 0 + (x.2.imK * 1)))))))
      ring
  · exact ⟨(![1,0,0,0,0,0,0,0],0), by ext <;> norm_num [latMap,mk8] <;> rfl⟩

private theorem round_pair (x : ℝ) : ∃ z w : ℤ,
    (x-z)^2 + (x-(w+1/2))^2 ≤ 1/4 := by
  have h := Int.floor_le x
  have h' := Int.lt_floor_add_one x
  by_cases H : x - ⌊x⌋ ≤ 1/2
  · refine ⟨⌊x⌋, ⌊x⌋, ?_⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (show x - ⌊x⌋ - 1/2 ≤ 0 by linarith)]
  · refine ⟨⌊x⌋+1, ⌊x⌋, ?_⟩
    push_cast
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - ⌊x⌋ - 1/2 by linarith)
      (show x - ⌊x⌋ - 1 ≤ 0 by linarith)]

private theorem norm_coord (x : Octonion ℝ) :
    normSq x = ∑ i : Fin 8, (coords x i)^2 := by
  simp [normSq, Quaternion.normSq_def', coords, Fin.sum_univ_succ]
  ring

private theorem dist_coord (x : Octonion ℝ) (z : (Fin 8 → ℤ) × ℤ) :
    normSq (x - realify (latMap z)) =
      ∑ i : Fin 8, (coords x i - ((z.1 i : ℝ) + (z.2 : ℝ)/2))^2 := by
  rw [norm_coord]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> simp [coords, realify, latMap, mk8] <;> rfl

private theorem lat_cover (x : Octonion ℝ) : ∃ y ∈ lat, normSq (x-realify y) ≤ 1 := by
  choose z w h using fun i : Fin 8 => round_pair (coords x i)
  have H := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 8))) => h i)
  rw [Finset.sum_add_distrib] at H
  norm_num at H
  by_cases hz : (∑ i : Fin 8, (coords x i - (z i : ℝ))^2) ≤ 1
  · refine ⟨latMap (z,0), ⟨_,rfl⟩, ?_⟩
    simpa [dist_coord] using hz
  · refine ⟨latMap (w,1), ⟨_,rfl⟩, ?_⟩
    rw [dist_coord]
    simp only [Int.cast_one]
    linarith

private theorem half_sq {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (a : ℤ) :
    (1/2 : F)^2 ≤ ((a : F)+1/2)^2 := by
  by_cases h : 0 ≤ a
  · have H : (0 : F) ≤ (a : F) := by exact_mod_cast h
    nlinarith [sq_nonneg (a : F)]
  · have H : (a : F) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    nlinarith [sq_nonneg ((a : F)+1)]

private theorem lat_hole : ∃ x : Octonion ℝ, ∀ y ∈ lat, 1 ≤ normSq (x-realify y) := by
  refine ⟨mk8 ![0,0,0,0,1/2,1/2,1/2,1/2], ?_⟩
  intro y hy
  rcases hy with ⟨⟨z,t⟩,rfl⟩
  rw [dist_coord]
  have ht : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  rcases ht with ht|ht
  · have htR : (t : ℝ) = 2*((t/2 : ℤ) : ℝ) := by exact_mod_cast ht
    rw [htR]
    simp [Fin.sum_univ_succ, coords, mk8]
    have h4 := half_sq (F := ℝ) (-z 4-t/2)
    have h5 := half_sq (F := ℝ) (-z 5-t/2)
    have h6 := half_sq (F := ℝ) (-z 6-t/2)
    have h7 := half_sq (F := ℝ) (-z 7-t/2)
    push_cast at h4 h5 h6 h7
    nlinarith [sq_nonneg ((z 0 : ℝ) + ((t/2 : ℤ) : ℝ)), sq_nonneg ((z 1 : ℝ) + ((t/2 : ℤ) : ℝ)), sq_nonneg ((z 2 : ℝ) + ((t/2 : ℤ) : ℝ)), sq_nonneg ((z 3 : ℝ) + ((t/2 : ℤ) : ℝ))]
  · have htR : (t : ℝ) = 2*((t/2 : ℤ) : ℝ) + 1 := by exact_mod_cast ht
    rw [htR]
    simp [Fin.sum_univ_succ, coords, mk8]
    have h0 := half_sq (F := ℝ) (z 0+t/2)
    have h1 := half_sq (F := ℝ) (z 1+t/2)
    have h2 := half_sq (F := ℝ) (z 2+t/2)
    have h3 := half_sq (F := ℝ) (z 3+t/2)
    push_cast at h0 h1 h2 h3
    nlinarith [sq_nonneg ((z 4 : ℝ) + ((t/2 : ℤ) : ℝ)), sq_nonneg ((z 5 : ℝ) + ((t/2 : ℤ) : ℝ)), sq_nonneg ((z 6 : ℝ) + ((t/2 : ℤ) : ℝ)), sq_nonneg ((z 7 : ℝ) + ((t/2 : ℤ) : ℝ))]

private def unitO : Octonion ℚ := (1,0)

private theorem unit_left (x : Octonion ℚ) : octMul unitO x = x := by
  simp [unitO, octMul]

private theorem no_root (x : Octonion ℚ) (hx : x ∈ lat) :
    octMul x x - x + unitO ≠ 0 := by
  rcases hx with ⟨⟨z,t⟩,rfl⟩
  intro h
  let a : Fin 8 → ℚ := fun i => (z i : ℚ) + (t : ℚ)/2
  change octMul (mk8 a) (mk8 a) - mk8 a + unitO = 0 at h
  have hr := congrArg (fun x : Octonion ℚ => x.1.re) h
  change (((a 0)*(a 0) + (-1)*(a 1)*(a 1) + (-1)*(a 2)*(a 2) + 0*(-1)*(a 2)*(a 3) - (-1)*(-1)*(a 3)*(a 3))-(((a 4)+0*(a 5))*(a 4) + (-1)*(-(a 5))*(a 5) + (-1)*(-(a 6))*(a 6) + 0*(-1)*(-(a 6))*(a 7) - (-1)*(-1)*(-(a 7))*(a 7))) - a 0 + 1 = 0 at hr
  ring_nf at hr
  have hi (i : Fin 8) (H : i ≠ 0) : (2*a 0 - 1)*a i = 0 := by
    have hh := congrArg (fun x : Octonion ℚ => coords x i) h
    fin_cases i
    · exact (H rfl).elim
    · change (((a 0)*(a 1) + (a 1)*(a 0) + 0*(a 1)*(a 1) - (-1)*(a 2)*(a 3) + (-1)*(a 3)*(a 2))-(((a 4)+0*(a 5))*(a 5) + (-(a 5))*(a 4) + 0*(-(a 5))*(a 5) - (-1)*(-(a 6))*(a 7) + (-1)*(-(a 7))*(a 6))) - a 1 + 0 = 0 at hh
      change (2*a 0-1)*a 1 = 0
      linear_combination hh
    · change (((a 0)*(a 2) + (-1)*(a 1)*(a 3) + (a 2)*(a 0) + 0*(a 2)*(a 1) - (-1)*(a 3)*(a 1))-(((a 4)+0*(a 5))*(a 6) + (-1)*(-(a 5))*(a 7) + (-(a 6))*(a 4) + 0*(-(a 6))*(a 5) - (-1)*(-(a 7))*(a 5))) - a 2 + 0 = 0 at hh
      change (2*a 0-1)*a 2 = 0
      linear_combination hh
    · change (((a 0)*(a 3) + (a 1)*(a 2) + 0*(a 1)*(a 3) - (a 2)*(a 1) + (a 3)*(a 0))-(((a 4)+0*(a 5))*(a 7) + (-(a 5))*(a 6) + 0*(-(a 5))*(a 7) - (-(a 6))*(a 5) + (-(a 7))*(a 4))) - a 3 + 0 = 0 at hh
      change (2*a 0-1)*a 3 = 0
      linear_combination hh
    · change (((a 4)*(a 0) + (-1)*(a 5)*(a 1) + (-1)*(a 6)*(a 2) + 0*(-1)*(a 6)*(a 3) - (-1)*(-1)*(a 7)*(a 3))+((a 4)*((a 0)+0*(a 1)) + (-1)*(a 5)*(-(a 1)) + (-1)*(a 6)*(-(a 2)) + 0*(-1)*(a 6)*(-(a 3)) - (-1)*(-1)*(a 7)*(-(a 3)))) - a 4 + 0 = 0 at hh
      change (2*a 0-1)*a 4 = 0
      linear_combination hh
    · change (((a 4)*(a 1) + (a 5)*(a 0) + 0*(a 5)*(a 1) - (-1)*(a 6)*(a 3) + (-1)*(a 7)*(a 2))+((a 4)*(-(a 1)) + (a 5)*((a 0)+0*(a 1)) + 0*(a 5)*(-(a 1)) - (-1)*(a 6)*(-(a 3)) + (-1)*(a 7)*(-(a 2)))) - a 5 + 0 = 0 at hh
      change (2*a 0-1)*a 5 = 0
      linear_combination hh
    · change (((a 4)*(a 2) + (-1)*(a 5)*(a 3) + (a 6)*(a 0) + 0*(a 6)*(a 1) - (-1)*(a 7)*(a 1))+((a 4)*(-(a 2)) + (-1)*(a 5)*(-(a 3)) + (a 6)*((a 0)+0*(a 1)) + 0*(a 6)*(-(a 1)) - (-1)*(a 7)*(-(a 1)))) - a 6 + 0 = 0 at hh
      change (2*a 0-1)*a 6 = 0
      linear_combination hh
    · change (((a 4)*(a 3) + (a 5)*(a 2) + 0*(a 5)*(a 3) - (a 6)*(a 1) + (a 7)*(a 0))+((a 4)*(-(a 3)) + (a 5)*(-(a 2)) + 0*(a 5)*(-(a 3)) - (a 6)*(-(a 1)) + (a 7)*((a 0)+0*(a 1)))) - a 7 + 0 = 0 at hh
      change (2*a 0-1)*a 7 = 0
      linear_combination hh
  have ha : a 0 = 1/2 := by
    by_contra hn
    have hzero (i : Fin 8) (H : i ≠ 0) : a i = 0 :=
      (mul_eq_zero.mp (hi i H)).resolve_left (by intro hh; apply hn; linarith)
    have h1 := hzero 1 (by decide)
    have h2 := hzero 2 (by decide)
    have h3 := hzero 3 (by decide)
    have h4 := hzero 4 (by decide)
    have h5 := hzero 5 (by decide)
    have h6 := hzero 6 (by decide)
    have h7 := hzero 7 (by decide)
    nlinarith [sq_nonneg (a 0 - 1/2)]
  have hb (i : Fin 8) : (1/2 : ℚ)^2 ≤ (a i)^2 := by
    have H : a i = ((z i - z 0 : ℤ) : ℚ) + 1/2 := by
      dsimp [a] at ha ⊢
      push_cast
      linarith
    rw [H]
    exact half_sq _
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  have h5 := hb 5
  have h6 := hb 6
  have h7 := hb 7
  rw [ha] at hr
  norm_num at hr
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412019.main) := by
  intro H
  obtain ⟨e,hm,he⟩ := H lat lat_order lat_cover lat_hole
  have hu : e unitO = unitO := by
    obtain ⟨x,hx⟩ := e.surjective unitO
    have h := hm unitO x
    rw [unit_left, hx] at h
    simpa [unitO, octMul] using h.symm
  let v : Octonion ℚ := (⟨1/2,1/2,1/2,1/2⟩,0)
  have hv : IsHurwitz v.1 ∧ IsHurwitz v.2 := by
    constructor
    · exact ⟨0,0,0,0,1/2,Or.inr rfl, by apply Quaternion.ext <;> norm_num [v]⟩
    · exact ⟨0,0,0,0,0,Or.inl rfl, by ext <;> norm_num [v]⟩
  obtain ⟨x,hx⟩ := e.surjective v
  have hx' : x ∈ lat := (he x).mpr (by rw [hx]; exact hv)
  apply no_root x hx'
  apply e.injective
  rw [map_add, map_sub, hm, hx, hu, map_zero]
  apply Prod.ext <;> apply Quaternion.ext
  · change (((1/2 : ℚ)*(1/2 : ℚ) + (-1)*(1/2 : ℚ)*(1/2 : ℚ) + (-1)*(1/2 : ℚ)*(1/2 : ℚ) + 0*(-1)*(1/2 : ℚ)*(1/2 : ℚ) - (-1)*(-1)*(1/2 : ℚ)*(1/2 : ℚ))-(((0 : ℚ)+0*(0 : ℚ))*(0 : ℚ) + (-1)*(-(0 : ℚ))*(0 : ℚ) + (-1)*(-(0 : ℚ))*(0 : ℚ) + 0*(-1)*(-(0 : ℚ))*(0 : ℚ) - (-1)*(-1)*(-(0 : ℚ))*(0 : ℚ))) - (1/2 : ℚ) + 1 = 0
    norm_num
  · change (((1/2 : ℚ)*(1/2 : ℚ) + (1/2 : ℚ)*(1/2 : ℚ) + 0*(1/2 : ℚ)*(1/2 : ℚ) - (-1)*(1/2 : ℚ)*(1/2 : ℚ) + (-1)*(1/2 : ℚ)*(1/2 : ℚ))-(((0 : ℚ)+0*(0 : ℚ))*(0 : ℚ) + (-(0 : ℚ))*(0 : ℚ) + 0*(-(0 : ℚ))*(0 : ℚ) - (-1)*(-(0 : ℚ))*(0 : ℚ) + (-1)*(-(0 : ℚ))*(0 : ℚ))) - (1/2 : ℚ) + 0 = 0
    norm_num
  · change (((1/2 : ℚ)*(1/2 : ℚ) + (-1)*(1/2 : ℚ)*(1/2 : ℚ) + (1/2 : ℚ)*(1/2 : ℚ) + 0*(1/2 : ℚ)*(1/2 : ℚ) - (-1)*(1/2 : ℚ)*(1/2 : ℚ))-(((0 : ℚ)+0*(0 : ℚ))*(0 : ℚ) + (-1)*(-(0 : ℚ))*(0 : ℚ) + (-(0 : ℚ))*(0 : ℚ) + 0*(-(0 : ℚ))*(0 : ℚ) - (-1)*(-(0 : ℚ))*(0 : ℚ))) - (1/2 : ℚ) + 0 = 0
    norm_num
  · change (((1/2 : ℚ)*(1/2 : ℚ) + (1/2 : ℚ)*(1/2 : ℚ) + 0*(1/2 : ℚ)*(1/2 : ℚ) - (1/2 : ℚ)*(1/2 : ℚ) + (1/2 : ℚ)*(1/2 : ℚ))-(((0 : ℚ)+0*(0 : ℚ))*(0 : ℚ) + (-(0 : ℚ))*(0 : ℚ) + 0*(-(0 : ℚ))*(0 : ℚ) - (-(0 : ℚ))*(0 : ℚ) + (-(0 : ℚ))*(0 : ℚ))) - (1/2 : ℚ) + 0 = 0
    norm_num
  · change (((0 : ℚ)*(1/2 : ℚ) + (-1)*(0 : ℚ)*(1/2 : ℚ) + (-1)*(0 : ℚ)*(1/2 : ℚ) + 0*(-1)*(0 : ℚ)*(1/2 : ℚ) - (-1)*(-1)*(0 : ℚ)*(1/2 : ℚ))+((0 : ℚ)*((1/2 : ℚ)+0*(1/2 : ℚ)) + (-1)*(0 : ℚ)*(-(1/2 : ℚ)) + (-1)*(0 : ℚ)*(-(1/2 : ℚ)) + 0*(-1)*(0 : ℚ)*(-(1/2 : ℚ)) - (-1)*(-1)*(0 : ℚ)*(-(1/2 : ℚ)))) - (0 : ℚ) + 0 = 0
    norm_num
  · change (((0 : ℚ)*(1/2 : ℚ) + (0 : ℚ)*(1/2 : ℚ) + 0*(0 : ℚ)*(1/2 : ℚ) - (-1)*(0 : ℚ)*(1/2 : ℚ) + (-1)*(0 : ℚ)*(1/2 : ℚ))+((0 : ℚ)*(-(1/2 : ℚ)) + (0 : ℚ)*((1/2 : ℚ)+0*(1/2 : ℚ)) + 0*(0 : ℚ)*(-(1/2 : ℚ)) - (-1)*(0 : ℚ)*(-(1/2 : ℚ)) + (-1)*(0 : ℚ)*(-(1/2 : ℚ)))) - (0 : ℚ) + 0 = 0
    norm_num
  · change (((0 : ℚ)*(1/2 : ℚ) + (-1)*(0 : ℚ)*(1/2 : ℚ) + (0 : ℚ)*(1/2 : ℚ) + 0*(0 : ℚ)*(1/2 : ℚ) - (-1)*(0 : ℚ)*(1/2 : ℚ))+((0 : ℚ)*(-(1/2 : ℚ)) + (-1)*(0 : ℚ)*(-(1/2 : ℚ)) + (0 : ℚ)*((1/2 : ℚ)+0*(1/2 : ℚ)) + 0*(0 : ℚ)*(-(1/2 : ℚ)) - (-1)*(0 : ℚ)*(-(1/2 : ℚ)))) - (0 : ℚ) + 0 = 0
    norm_num
  · change (((0 : ℚ)*(1/2 : ℚ) + (0 : ℚ)*(1/2 : ℚ) + 0*(0 : ℚ)*(1/2 : ℚ) - (0 : ℚ)*(1/2 : ℚ) + (0 : ℚ)*(1/2 : ℚ))+((0 : ℚ)*(-(1/2 : ℚ)) + (0 : ℚ)*(-(1/2 : ℚ)) + 0*(0 : ℚ)*(-(1/2 : ℚ)) - (0 : ℚ)*(-(1/2 : ℚ)) + (0 : ℚ)*((1/2 : ℚ)+0*(1/2 : ℚ)))) - (0 : ℚ) + 0 = 0
    norm_num
