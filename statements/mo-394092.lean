import Mathlib

/-!
# Double Exponential Map, Gavrilov's Curvature Formula, and Torsion Gap

Source: https://mathoverflow.net/q/394092 (question body and comment).

The question quotes A. Gavrilov's Taylor expansion for the double exponential map
`h_p(v, u) = Exp_p⁻¹(Exp_{Exp_p(v)}(P_v u))`,
`h_p(v, u) = v + u + (1/6) R(u, v) v + (1/3) R(u, v) u + (1/12) ∇_v R(u, v) v + (1/24) ∇_u R(u, v) v + (5/24) ∇_v R(u, v) u + (1/12) ∇_u R(u, v) u + ...`,
and the comment remarks that `h(v, u) - h(u, v) = (1/2) R(u, v)(u + v) + ...` measures the
gap of an attempted geodesic parallelogram when torsion vanishes, and asks for the
analogous formula with torsion.

This statement formalizes the exact algebraic, Lie-algebra (`𝔰𝔬(3)`), and truncated
matrix-exponential (`SO(3)`) identities (modeling `𝔰𝔬(3)` as `ℝ³` with the cross product
and bi-invariant curvature tensor `R(u, v) w = -(1/4) ((u × v) × w)`):
1. Skew-symmetry, compatibility with `Exp_p`, and parallelogram-gap formula for Gavrilov's
   3rd- and 4th-order jets: for ANY curvature-like map `R : V → V → V → V` that is
   skew-symmetric in `(u, v)` and additive in its third argument, and any `dR` skew-symmetric
   in `(u, v)`:
   - `h₃(v, u) - h₃(u, v) = (1/2) R(u, v)(u + v)`;
   - `h₃(v, -v) = 0`, `h₃(v, 0) = v`, and `h₃(0, v) = v` (when `R u u v = 0` and `R u v 0 = 0`);
   - `h₄(v, u) - h₄(u, v) = (1/2) R(u, v)(u + v) + (1/6) ∇_v R(u, v) v + (1/4) ∇_u R(u, v) v + (1/4) ∇_v R(u, v) u + (1/6) ∇_u R(u, v) u`.
2. Exact curvature properties in `𝔰𝔬(3)` (`R(u, v) w = -(1/4) ((u × v) × w)`):
   skew-symmetry, first Bianchi identity `R(u, v) w + R(v, w) u + R(w, u) v = 0`, and
   metric skew-symmetry `⟨R(u, v) w, z⟩ = -⟨w, R(u, v) z⟩`.
3. Exact 3rd-order BCH derivation of Gavrilov's formula in `𝔰𝔬(3)`: with parallel transport
   jet `pt(v, u) = u - (1/2)(v × u) + (1/8)(v × (v × u))`, the degree-`≤ 3` part of
   `bch3(v, pt(v, u))` equals `gavrilov3 curvSO3 v u` identically (with zero quadratic term,
   matching vanishing torsion).
4. Lie-algebra isomorphism `skew3 : ℝ³ ≃ 𝔰𝔬(3)` (`skew3 (x × y) = [skew3 x, skew3 y]` and
   `(skew3 x)ᵀ = -skew3 x`) and exact `O(t⁴)` (hence `o(t³)`) agreement of the truncated
   matrix double exponential
   `exp3 (t • skew3 v) * exp3 (skew3 (t • u - (t²/2) • (v × u) + (t³/8) • (v × (v × u))))`
   with `exp3 (skew3 (gavrilov3 curvSO3 (t • v) (t • u)))` in every matrix entry!
5. Exact torsion analogue: for the un-transported product `bch3(v, u)` (corresponding to
   the flat left-invariant connection with torsion `T(v, u) = -(v × u)`),
   `bch3(v, u) - bch3(u, v) = (v × u) + (1/6)(v × (v × u) + u × (v × u))`
   `= (v × u) - (2/3)(R(u, v) v + R(u, v) u)`, exhibiting the nonzero quadratic torsion gap
   `v × u`.

Higher-order (degree `≥ 5`) Taylor expansions on general curved Riemannian manifolds are
not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_394092

def cross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1,
    x 2 * y 0 - x 0 * y 2,
    x 0 * y 1 - x 1 * y 0]

def inner3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

noncomputable def curvSO3 (u v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(1 / 4 : ℝ) • cross (cross u v) w

noncomputable def bch3 (X Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  X + Y + (1 / 2 : ℝ) • cross X Y +
    (1 / 12 : ℝ) • cross X (cross X Y) -
    (1 / 12 : ℝ) • cross Y (cross X Y)

noncomputable def pt3 (v u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  u - (1 / 2 : ℝ) • cross v u + (1 / 8 : ℝ) • cross v (cross v u)

noncomputable def gavrilov3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V → V → V → V) (v u : V) : V :=
  v + u + (1 / 6 : ℝ) • R u v v + (1 / 3 : ℝ) • R u v u

noncomputable def gavrilov4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V → V → V → V) (dR : V → V → V → V → V) (v u : V) : V :=
  gavrilov3 R v u +
    (1 / 12 : ℝ) • dR v u v v + (1 / 24 : ℝ) • dR u u v v +
    (5 / 24 : ℝ) • dR v u v u + (1 / 12 : ℝ) • dR u u v u

def skew3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -x 2, x 1;
     x 2, 0, -x 0;
     -x 1, x 0, 0]

noncomputable def exp3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + A + (1 / 2 : ℝ) • (A * A) + (1 / 6 : ℝ) • (A * A * A)

theorem main :
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
      (R : V → V → V → V) (dR : V → V → V → V → V),
      (∀ u v w, R v u w = -R u v w) →
      (∀ u v w, R (-u) v w = -R u v w) →
      (∀ u v w₁ w₂, R u v (w₁ + w₂) = R u v w₁ + R u v w₂) →
      (∀ u v, R u u v = 0) →
      (∀ u v, R u v 0 = 0) →
      (∀ v w, R 0 v w = 0) →
      (∀ w u v z, dR w v u z = -dR w u v z) →
      (∀ v u, gavrilov3 R v u - gavrilov3 R u v = (1 / 2 : ℝ) • R u v (u + v)) ∧
      (∀ v, gavrilov3 R v (-v) = 0 ∧ gavrilov3 R v 0 = v ∧ gavrilov3 R 0 v = v) ∧
      (∀ v u,
        gavrilov4 R dR v u - gavrilov4 R dR u v =
          (1 / 2 : ℝ) • R u v (u + v) +
          (1 / 6 : ℝ) • dR v u v v + (1 / 4 : ℝ) • dR u u v v +
          (1 / 4 : ℝ) • dR v u v u + (1 / 6 : ℝ) • dR u u v u)) ∧
    (∀ u v w z : Fin 3 → ℝ,
      curvSO3 v u w = -curvSO3 u v w ∧
      curvSO3 u v w + curvSO3 v w u + curvSO3 w u v = 0 ∧
      inner3 (curvSO3 u v w) z = -inner3 w (curvSO3 u v z)) ∧
    (∀ v u : Fin 3 → ℝ,
      v + pt3 v u + (1 / 2 : ℝ) • cross v (u - (1 / 2 : ℝ) • cross v u) +
        (1 / 12 : ℝ) • cross v (cross v u) - (1 / 12 : ℝ) • cross u (cross v u) =
      gavrilov3 curvSO3 v u) ∧
    (∀ x y : Fin 3 → ℝ,
      skew3 (cross x y) = skew3 x * skew3 y - skew3 y * skew3 x ∧
      (skew3 x).transpose = -skew3 x) ∧
    (∀ (v u : Fin 3 → ℝ) (i j : Fin 3),
      let LHS (t : ℝ) :=
        exp3 (t • skew3 v) *
          exp3 (skew3 (t • u - (t ^ 2 / 2) • cross v u + (t ^ 3 / 8) • cross v (cross v u)))
      let RHS (t : ℝ) := exp3 (skew3 (gavrilov3 curvSO3 (t • v) (t • u)))
      Filter.Tendsto (fun t : ℝ => (LHS t i j - RHS t i j) / t ^ 3)
        (nhdsWithin 0 {0}ᶜ) (nhds 0)) ∧
    (∀ v u : Fin 3 → ℝ,
      bch3 v u - bch3 u v = cross v u ∧
      (bch3 v u - bch3 u v) - (gavrilov3 curvSO3 v u - gavrilov3 curvSO3 u v) =
        cross v u - (1 / 2 : ℝ) • curvSO3 u v (u + v)) := by
  sorry

end OMA.S_mo_394092
