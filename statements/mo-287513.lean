import Mathlib

/-!
# Explicit algebraic cycles on double sextic K3 surfaces and degree-d surfaces

Source: https://mathoverflow.net/questions/287513
- Question body: For a double sextic K3 surface `X_{f_6} : w^2 = f_6(x, y, z)` (generic Picard
  rank `1`, `H^2 = 2`), geometric conditions on `f_6` such as a tritangent line (`f_6|_L = g_3^2`)
  or a tangent conic (`f_6 = q_2 h_4 + g_3^2`) produce splitting curves `C_+, C_-` and jump the
  Picard rank to at least `2`.
- Comment [1]: A smooth surface `S ⊂ P^3` of degree `d ≥ 4` acquires an extra algebraic cycle
  class (outside `ℤ H`) whenever it contains a curve `C` of degree `m` with `d ∤ m`, in
  particular when it contains a line (`m = 1`).

Formalized as exact algebraic, lattice-intersection, and smoothness theorems:
1. Double sextic K3 splitting ideals & Picard-lattice rank-2 jump:
   - If `f_6 = z h_5 + g_3^2`, then `w^2 - f_6 ∈ Ideal.span {z, w - g_3}` and
     `Ideal.span {z, w + g_3}`, and the resulting lattice `[[2, 1], [1, -2]]` has `det = -5 ≠ 0`
     (so `C_+ ∉ ℤ H`, `(C_+ + C_-)^2 = 2 = H^2`, `C_+ · C_- = 3`).
   - If `f_6 = q_2 h_4 + g_3^2`, then `w^2 - f_6 ∈ Ideal.span {q_2, w - g_3}` and
     `Ideal.span {q_2, w + g_3}`, and the resulting lattice `[[2, 4], [4, -2]]` has `det = -20 ≠ 0`
     (so `D_+ ∉ ℤ H`, `(D_+ + D_-)^2 = 8 = (2H)^2`, `D_+ · D_- = 6`).
   - Explicit degree-6 homogeneous witnesses over any commutative ring `R`:
     `(x^3 + y^3)^2 + z(x^5 + y^5 + z^5)` (tritangent line `z = 0`) and
     `(x^3 + z^3)^2 + (x z - y^2)(x^4 + y^4 + z^4)` (tangent conic `x z - y^2 = 0`).
2. Surface in `P^3` of degree `d ≥ 2`:
   - In any abelian group `Pic` with a bilinear intersection pairing `B` satisfying `B H H = d`
     and `B H C = m`, `¬ (d ∣ m)` implies `C ∉ ℤ H` and `H, C` are `ℤ`-linearly independent
     whenever `B` has nonzero Gram determinant (in particular for a line on a degree-`d` surface,
     `B C C = 2 - d` gives `det = -(d - 1)^2 ≠ 0` for all `d ≥ 2`).
   - Explicit smooth quartic K3 surface `F(x,y,z,w) = x^4 + x z^3 + y^4 + y w^3` over `ℂ`:
     all four partial derivatives vanish simultaneously only at `(0, 0, 0, 0)`, and `F` vanishes
     identically on the line `{x = 0, y = 0}`.

Not formalized: the Lefschetz (1,1) theorem, transcendental lattices, or scheme-theoretic Picard
rank computation of a generic double sextic.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_287513

/-- Exact quartic K3 surface polynomial `x^4 + x z^3 + y^4 + y w^3` containing `{x = 0, y = 0}`. -/
def smoothQuarticLine (x y z w : ℂ) : ℂ :=
  x ^ 4 + x * z ^ 3 + y ^ 4 + y * w ^ 3

/-- The 2x2 Gram matrix of a symmetric bilinear intersection pairing on two divisor classes. -/
def gram2 (hh hc cc : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![hh, hc], ![hc, cc]]

theorem main : (∀ (R : Type u) [CommRing R] (z h g w : R), w ^ 2 - (z * h + g ^ 2) ∈ Ideal.span ({z, w - g} : Set R) ∧ w ^ 2 - (z * h + g ^ 2) ∈ Ideal.span ({z, w + g} : Set R)) ∧ (∀ (R : Type u) [CommRing R] (x y z w : R), w ^ 2 - ((x ^ 3 + y ^ 3) ^ 2 + z * (x ^ 5 + y ^ 5 + z ^ 5)) ∈ Ideal.span ({z, w - (x ^ 3 + y ^ 3)} : Set R) ∧ w ^ 2 - ((x ^ 3 + y ^ 3) ^ 2 + z * (x ^ 5 + y ^ 5 + z ^ 5)) ∈ Ideal.span ({z, w + (x ^ 3 + y ^ 3)} : Set R) ∧ w ^ 2 - ((x ^ 3 + z ^ 3) ^ 2 + (x * z - y ^ 2) * (x ^ 4 + y ^ 4 + z ^ 4)) ∈ Ideal.span ({x * z - y ^ 2, w - (x ^ 3 + z ^ 3)} : Set R) ∧ w ^ 2 - ((x ^ 3 + z ^ 3) ^ 2 + (x * z - y ^ 2) * (x ^ 4 + y ^ 4 + z ^ 4)) ∈ Ideal.span ({x * z - y ^ 2, w + (x ^ 3 + z ^ 3)} : Set R)) ∧ ((gram2 2 1 (-2)).det = -5 ∧ -2 + 2 * 3 + (-2) = 2 ∧ (gram2 2 4 (-2)).det = -20 ∧ -2 + 2 * 6 + (-2) = 8 ∧ ∀ d : ℤ, (gram2 d 1 (2 - d)).det = -(d - 1) ^ 2 ∧ (2 ≤ d → (gram2 d 1 (2 - d)).det ≠ 0)) ∧ (∀ (P : Type u) [AddCommGroup P] (B : P →+ P →+ ℤ) (H C : P) (d m : ℤ), B H H = d → B H C = m → ¬ (d ∣ m) → ∀ k : ℤ, C ≠ k • H) ∧ (∀ (x y z w : ℂ), (4 * x ^ 3 + z ^ 3 = 0 ∧ 4 * y ^ 3 + w ^ 3 = 0 ∧ 3 * x * z ^ 2 = 0 ∧ 3 * y * w ^ 2 = 0) → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧ (∀ z w : ℂ, smoothQuarticLine 0 0 z w = 0) := by sorry

end OMA.S_mo_287513
