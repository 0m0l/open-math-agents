import Mathlib

/-! # Normalizing a family of plane curves containing a cusp
https://mathoverflow.net/questions/249573

Use the Weierstrass slice y²=x³+a x+b. Its equigeneric base is the reduced
discriminant cusp 4a³+27b²=0, so a=e, b=0 is a dual-number point through the origin.
A simultaneous normalization pulled back to this point, on the affine chart,
would give a flat dual-number algebra B reducing to the normalization C[u],
with x,y reducing to u²,u³. The flatness consequence used is ann(e)=eB.
-/
namespace OMA.S_mo_249573
open Polynomial

theorem main : ∀ (B : Type) [CommRing B] (e x y : B) (q : B →+* Polynomial ℂ),
  Function.Surjective q → e^2 = 0 → (∀ z, q z = 0 ↔ ∃ w, z = e*w) →
  (∀ z, e*z = 0 → q z = 0) → q x = X^2 → q y = X^3 →
  y^2 ≠ x^3 + e*x := by sorry
end OMA.S_mo_249573
