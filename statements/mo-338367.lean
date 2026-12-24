import Mathlib

/-!
# Horospheres and quadric-absolute intersections in the Beltrami-Klein model of `H^3`

Source: https://mathoverflow.net/questions/338367
Where the claims appear:
- Question body: Beltrami-Klein model `H^3 = {(x, y, z) : x^2 + y^2 + z^2 <= 1}` with absolute
  `∂H^3 = {x^2 + y^2 + z^2 = 1}`, quadrics `Q` in `ℝ^3`, horospheres as special examples of such
  quadrics, and the associated curve `E_Q = Q_1 ∩ Q_2 ⊂ ℙ^3_ℂ` (intersection of the complexified
  projective absolute `Q_1` and quadric `Q_2`).

This formalization establishes:
1. Exact Beltrami-Klein image of Poincaré horospheres: under the ball isomorphism
   `kleinOfPoincare p = (2 / (1 + ‖p‖^2)) • p` (proved to be a bijection from the open unit ball
   `{p : ‖p‖^2 < 1}` onto itself with explicit inverse), a Poincaré horosphere
   `{p : ‖p - c • u‖^2 = (1 - c)^2}` (`‖u‖^2 = 1`, `0 < c < 1`) maps exactly onto the real quadric
   `horoQuad λ u x = ‖x‖^2 - 1 + λ * (1 - ⟨x, u⟩)^2 = 0` with `λ = (c / (1 - c))^2 > 0`.
2. Geometry of the horosphere quadric in `H^3`: every real point `x` with `horoQuad λ u x <= 0`
   (`λ > 0`, `‖u‖^2 = 1`) lies inside the closed Klein ball `‖x‖^2 <= 1`, meets the ideal boundary
   `∂H^3` exclusively at the ideal point `x = u`, and satisfies the exact oblate-ellipsoid form
   for `u = (0, 0, 1)` (center `(0, 0, λ / (1 + λ))`, equatorial radius `1 / √(1 + λ)`, polar
   radius `1 / (1 + λ)`).
3. Degeneracy of horosphere intersections over `ℂ`: for `u = (0, 0, 1)` and any `λ ≠ 0`, the
   homogenized quadric `Q_λ` meets the complexified absolute `Q_1 : z_0^2 + z_1^2 + z_2^2 - z_3^2 = 0`
   singularly at `u_hom = (0, 0, 1, 1)` (its `2 × 4` Jacobian matrix has rank `< 2`, i.e., all
   gradients are proportional), and the pencil determinant `det(t M_1 - M_λ) = -(t - 1)^4` has a
   quadruple root at `t = 1`.
4. Smoothness and four-root pencil discriminant for generic diagonal quadrics: for any
   `b_0, b_1, b_2, b_3 : ℂ` that are pairwise distinct, the complexified projective intersection
   `{z_0^2 + z_1^2 + z_2^2 - z_3^2 = 0, b_0 z_0^2 + b_1 z_1^2 + b_2 z_2^2 - b_3 z_3^2 = 0}` is
   smooth everywhere on `ℂ^4 \ {0}` (the `2 × 4` Jacobian has full rank `2` at every nonzero
   intersection point), and its pencil determinant equals `-(t - b_0)(t - b_1)(t - b_2)(t - b_3)`
   with four distinct roots.

Not formalized here: the hyperbolic volume period integral on `H^3(ℙ^3 \ Q_1, Q_2 \ (Q_1 ∩ Q_2))`
or its relation to a Riemann cross-ratio on the elliptic curve `E_Q`.

Credit: @yhay81
-/

namespace OMA.S_mo_338367

/-- Squared Euclidean norm on `ℝ^3`. -/
def normSq3 (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- Euclidean inner product on `ℝ^3`. -/
def dot3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Beltrami-Klein map from the open Poincaré ball to the open Klein ball. -/
noncomputable def kleinOfPoincare (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 / (1 + normSq3 p)) • p

/-- Inverse map from the open Klein ball to the open Poincaré ball. -/
noncomputable def poincareOfKlein (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / (1 + Real.sqrt (1 - normSq3 x))) • x

/-- Quadric polynomial defining a horosphere in the Beltrami-Klein model. -/
def horoQuad (lam : ℝ) (u x : Fin 3 → ℝ) : ℝ :=
  normSq3 x - 1 + lam * (1 - dot3 x u) ^ 2

/-- Homogenized Minkowski matrix `M_1 = diag(1, 1, 1, -1)` for `∂H^3`. -/
def minkMatC : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 1, 1, -1]

/-- Homogenized symmetric matrix `M_λ` of the horosphere at `u = (0, 0, 1)`. -/
def horoMatC (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1 + lam, -lam], ![0, 0, -lam, lam - 1]]

/-- Homogenized diagonal quadric matrix `diag(b_0, b_1, b_2, -b_3)`. -/
def diagQuadC (b : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![b 0, b 1, b 2, -b 3]

/-- Homogenized quadratic form `zᵀ M z` on `ℂ^4`. -/
def quadFormC (M : Matrix (Fin 4) (Fin 4) ℂ) (z : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, z i * M i j * z j

theorem main :
    (∀ p : Fin 3 → ℝ, normSq3 p < 1 →
      normSq3 (kleinOfPoincare p) < 1 ∧ poincareOfKlein (kleinOfPoincare p) = p) ∧
    (∀ x : Fin 3 → ℝ, normSq3 x < 1 →
      normSq3 (poincareOfKlein x) < 1 ∧ kleinOfPoincare (poincareOfKlein x) = x) ∧
    (∀ (u p : Fin 3 → ℝ) (c : ℝ), normSq3 u = 1 → 0 < c → c < 1 → normSq3 p < 1 →
      (normSq3 (p - c • u) = (1 - c) ^ 2 ↔
        horoQuad ((c / (1 - c)) ^ 2) u (kleinOfPoincare p) = 0)) ∧
    (∀ (lam : ℝ) (u x : Fin 3 → ℝ), 0 < lam → normSq3 u = 1 →
      (horoQuad lam u x ≤ 0 → normSq3 x ≤ 1) ∧
      ((horoQuad lam u x = 0 ∧ normSq3 x = 1) ↔ x = u)) ∧
    (∀ (lam : ℝ) (x : Fin 3 → ℝ), 0 < lam →
      (1 + lam) * horoQuad lam ![0, 0, 1] x =
        (1 + lam) * (x 0 ^ 2 + x 1 ^ 2) + (1 + lam) ^ 2 * (x 2 - lam / (1 + lam)) ^ 2 - 1) ∧
    (∀ lam : ℂ,
      let uHom : Fin 4 → ℂ := ![0, 0, 1, 1];
      quadFormC minkMatC uHom = 0 ∧
      quadFormC (horoMatC lam) uHom = 0 ∧
      (horoMatC lam).mulVec uHom = minkMatC.mulVec uHom ∧
      ∀ t : ℂ, (t • minkMatC - horoMatC lam).det = -(t - 1) ^ 4) ∧
    (∀ b : Fin 4 → ℂ, Function.Injective b →
      (∀ z : Fin 4 → ℂ, z ≠ 0 → quadFormC minkMatC z = 0 → quadFormC (diagQuadC b) z = 0 →
        LinearIndependent ℂ ![minkMatC.mulVec z, (diagQuadC b).mulVec z]) ∧
      ∀ t : ℂ, (t • minkMatC - diagQuadC b).det =
        -((t - b 0) * (t - b 1) * (t - b 2) * (t - b 3))) := by
  sorry

end OMA.S_mo_338367
