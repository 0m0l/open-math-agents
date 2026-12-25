import Mathlib

/-!
# Hurwitz curves, the 84(g-1) bound, Klein quartic, and real structures

Source: https://mathoverflow.net/questions/485468
- Question body: A Hurwitz curve of genus `g ≥ 2` achieves `|Aut(C)| = 84(g - 1)`; examples
  include `g = 3` (Klein quartic, `Aut ≅ PSL(2, 7)` of order `168`), `g = 7` (Fricke-Macbeath
  curve, `Aut ≅ PSL(2, 8)` of order `504`), and `g = 14` (First Hurwitz triplet,
  `Aut ≅ PSL(2, 13)` of order `1092`). Macbeath-Hurwitz curves are defined over the totally
  real field `ℚ(ζ_7 + ζ_7^{-1})`.
- Comment [1]: Every Hurwitz curve admits an antiholomorphic involution (with 1-dimensional
  fixed point set), arising from the reflection extension `Δ*(2, 3, 7)` normalizing the
  orientation-preserving triangle group `Δ(2, 3, 7)`.

Formalized as exact self-contained theorems:
1. Hurwitz's `84(g - 1)` bound from Riemann-Hurwitz: for all `g₀ : ℕ` and sorted branch orders
   `m : List ℕ` (all `m_i ≥ 2`), whenever `μ = 2 g₀ - 2 + ∑ (1 - 1/m_i) > 0`, we have
   `μ ≥ 1/42`, with equality iff `g₀ = 0` and `m = [2, 3, 7]`. Hence for any `G : ℕ` with
   `2 g - 2 = G * μ` (`g ≥ 2`), `G ≤ 84 * (g - 1)`.
2. Explicit group-order identities `|PSL(2, q)| = q(q^2 - 1) / gcd(2, q - 1)` matching
   `84(g - 1)` for `g = 3, 7, 14` (`q = 7, 8, 13`: `168, 504, 1092`).
3. The Klein quartic `F(x, y, z) = x^3 y + y^3 z + z^3 x` over `ℂ`: globally smooth
   (`∇F = 0 ⇒ x = y = z = 0`), equivariant under complex conjugation (real structure), and
   admitting a nontrivial real point `[1 : 0 : 0]`.
4. Extended `(2, 3, 7)` triangle group normalization: in any group `G` with elements
   `s_1, s_2, s_3` satisfying `s_1^2 = s_2^2 = s_3^2 = (s_1 s_2)^2 = (s_2 s_3)^3 = (s_3 s_1)^7 = 1`,
   `a = s_1 s_2` and `b = s_2 s_3` satisfy `a^2 = b^3 = (a b)^7 = 1`, and the reflection `s_2`
   conjugates `a ↦ a⁻¹`, `b ↦ b⁻¹`, `a b ↦ a⁻¹ b⁻¹`.
5. The minimal polynomial `p(x) = x^3 + x^2 - 2x - 1` of `2 cos(2π/7)` (generator of
   `ℚ(ζ_7 + ζ_7^{-1})`) is irreducible over `ℚ` and has three distinct real roots in `(-2, 2)`.

Not formalized: Riemann surface uniformization, Hurwitz's theorem relating `Aut(C)` to quotients
of `Δ(2, 3, 7)`, or the 1-dimensionality of fixed-point loci on compact Riemann surfaces.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_485468

/-- Riemann-Hurwitz orbifold Euler factor `2 g_0 - 2 + ∑ (1 - 1/m_i)`. -/
noncomputable def rhFactor (g0 : ℕ) (m : List ℕ) : ℚ :=
  2 * (g0 : ℚ) - 2 + (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum

/-- The Klein quartic homogeneous polynomial `x^3 y + y^3 z + z^3 x`. -/
def kleinQuartic (x y z : ℂ) : ℂ :=
  x ^ 3 * y + y ^ 3 * z + z ^ 3 * x

/-- Minimal polynomial `x^3 + x^2 - 2x - 1` of `ζ_7 + ζ_7^{-1} = 2 cos(2π/7)`. -/
noncomputable def cos7Poly : Polynomial ℚ :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1

theorem main : (∀ (g0 : ℕ) (m : List ℕ), m.Pairwise (· ≤ ·) → (∀ k ∈ m, 2 ≤ k) → 0 < rhFactor g0 m → (1 : ℚ) / 42 ≤ rhFactor g0 m ∧ (rhFactor g0 m = 1 / 42 ↔ g0 = 0 ∧ m = [2, 3, 7])) ∧ (∀ (g G g0 : ℕ) (m : List ℕ), 2 ≤ g → m.Pairwise (· ≤ ·) → (∀ k ∈ m, 2 ≤ k) → (2 * (g : ℚ) - 2) = (G : ℚ) * rhFactor g0 m → G ≤ 84 * (g - 1)) ∧ (7 * (7 ^ 2 - 1) / 2 = 84 * (3 - 1) ∧ 8 * (8 ^ 2 - 1) = 84 * (7 - 1) ∧ 13 * (13 ^ 2 - 1) / 2 = 84 * (14 - 1)) ∧ ((∀ x y z : ℂ, (3 * x ^ 2 * y + z ^ 3 = 0 ∧ x ^ 3 + 3 * y ^ 2 * z = 0 ∧ y ^ 3 + 3 * z ^ 2 * x = 0) → x = 0 ∧ y = 0 ∧ z = 0) ∧ (∀ x y z : ℂ, star (kleinQuartic x y z) = kleinQuartic (star x) (star y) (star z)) ∧ kleinQuartic 1 0 0 = 0) ∧ (∀ (G : Type u) [Group G] (s1 s2 s3 : G), s1 ^ 2 = 1 → s2 ^ 2 = 1 → s3 ^ 2 = 1 → (s1 * s2) ^ 2 = 1 → (s2 * s3) ^ 3 = 1 → (s3 * s1) ^ 7 = 1 → let a := s1 * s2; let b := s2 * s3; a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 7 = 1 ∧ s2 * a * s2⁻¹ = a⁻¹ ∧ s2 * b * s2⁻¹ = b⁻¹ ∧ s2 * (a * b) * s2⁻¹ = a⁻¹ * b⁻¹) ∧ (Irreducible cos7Poly ∧ ∃ r1 r2 r3 : ℝ, r1 < r2 ∧ r2 < r3 ∧ -2 < r1 ∧ r3 < 2 ∧ r1 ^ 3 + r1 ^ 2 - 2 * r1 - 1 = 0 ∧ r2 ^ 3 + r2 ^ 2 - 2 * r2 - 1 = 0 ∧ r3 ^ 3 + r3 ^ 2 - 2 * r3 - 1 = 0) := by sorry

end OMA.S_mo_485468
