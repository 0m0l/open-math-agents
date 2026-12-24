import Mathlib

/-!
# The real quaternions as a symmetric involutive Frobenius algebra

Saima Samchuck-Schnarch, *Affine Frobenius Brauer Categories*, Section 2 (Preliminaries),
Examples ex:basicFrobenius (in the subsection on Frobenius superalgebras).
https://arxiv.org/abs/2403.09103

Credit: @pankajarm

The example states that the purely even real quaternion algebra H, with trace map
tr(a + ib + jc + kd) = a and involution (a + ib + jc + kd)* = a - ib - jc - kd, is a
symmetric involutive Frobenius superalgebra. Since H is purely even all signs (-1)^(x y)
are 1, and the definitions (def:frobeniusSuperalgebra and the definition of an involution
compatible with the trace) unwind to the following conditions, all stated below for the
real part map re and quaternion conjugation star on Mathlib's Quaternion algebra over the reals:
1. nondegeneracy of (x, y) -> tr(x y): if tr(x y) = 0 for all y then x = 0;
2. symmetry: tr(x y) = tr(y x);
3. the involution is real linear and self-inverse;
4. it reverses products: (x y)* = y* x*;
5. compatibility with the trace: tr(x*) = tr(x).
The trace map re is real linear by construction (Quaternion.reₗ), so this is not restated.
-/

namespace OMA.S_arxiv_2403_09103

open Quaternion

theorem main :
    (∀ x : ℍ[ℝ], (∀ y : ℍ[ℝ], (x * y).re = 0) → x = 0) ∧
    (∀ x y : ℍ[ℝ], (x * y).re = (y * x).re) ∧
    (∀ (r : ℝ) (x y : ℍ[ℝ]), star (r • x + y) = r • star x + star y) ∧
    (∀ x : ℍ[ℝ], star (star x) = x) ∧
    (∀ x y : ℍ[ℝ], star (x * y) = star y * star x) ∧
    (∀ x : ℍ[ℝ], (star x).re = x.re) := by
  sorry

end OMA.S_arxiv_2403_09103
