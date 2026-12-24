import Mathlib

/-!
# Lawson/Simons Minimal Cones `C_{p,q}` and the Cylinder `C_{3,3} × ℝ`

Source: https://mathoverflow.net/questions/433468 (question body and comments comparing the
Simons cones `C_{m,m} ⊂ ℝ^{2m+2}` with Lawson cones `C_{p,q} ⊂ ℝ^{p+q+2}` and the cylindrical
cone `C_{3,3} × ℝ ⊂ ℝ⁹`).

This statement formalizes the core differential-geometric properties of the generalized
Simons–Lawson cones `C_{p,q} = {(x, y) ∈ ℝ^{p+1} × ℝ^{q+1} : q ‖x‖² = p ‖y‖², (x, y) ≠ 0}`
(`p, q ≥ 1`) and the product `C_{3,3} × ℝ ⊂ ℝ⁹`:
1. **Minimality (`H = 0`)**: Defining `ν_{p,q}(x, y) = (q x, -p y) / √(q² ‖x‖² + p² ‖y‖²)`,
   the field `ν_{p,q}` is a smooth unit normal to `C_{p,q}` whose divergence (mean curvature)
   vanishes identically at every point of `C_{p,q}`.
2. **Exact second fundamental form (`‖A‖² = (p + q) / r²`)**: At every `(x, y) ∈ C_{p,q}` with
   `r² = ‖x‖² + ‖y‖²`, the derivative `Dν_{p,q}` maps `T_{(x,y)} C_{p,q}` into itself, kills the
   radial vector `(x, y)`, acts as `(√(q/p)/r) · id` on `{u ⊥ x} × {0}` (dimension `p`), acts as
   `(-√(p/q)/r) · id` on `{0} × {w ⊥ y}` (dimension `q`), and therefore has trace `0` and
   squared Frobenius norm `∑_{k} ‖Dν_{p,q}(e_k)‖² = (p + q) / r²` for every orthonormal basis
   `e_k` of `T_{(x,y)} C_{p,q}` (in particular, `‖A‖² = 6 / r²` for `C_{3,3}`).
3. **Exact Simons stability threshold (`p + q ≥ 6`)**: The radial Jacobi indicial polynomial
   `α² + (p + q - 1) α + (p + q)` has nonnegative discriminant if and only if `p + q ≥ 6`
   (first achieved in `ℝ⁸`, where `p + q = 6`: `C_{3,3}`, `C_{2,4}`, `C_{1,5}`). Moreover, for
   every `p + q ≥ 6` and every compactly supported `C¹` function `φ : ℝ → ℝ` supported in `(a, b)`
   with `0 < a < b`, the radial stability integral is nonnegative:
   `∫ r in a..b, ((deriv φ r)² - (p + q) / r² * (φ r)²) * r ^ (p + q) ≥ 0`.
4. **The product `C_{3,3} × ℝ ⊂ ℝ⁹`**:
   - Its unit normal `ν̃(x, y, z) = (ν_{3,3}(x, y), 0)` satisfies `H = div ν̃ = 0` everywhere on
     `C_{3,3} × ℝ` and `‖A‖² = 6 / r²`.
   - Its singular locus `{0} × ℝ` (where the gradient of `‖x‖² - ‖y‖²` vanishes) is infinite.
   - The functions `r⁻²`, `r⁻³`, `z · r⁻²`, and `z · r⁻³` satisfy the radial-axial Jacobi equation
     `u_{rr} + (6/r) u_r + u_{zz} + (6/r²) u = 0` for all `r > 0`, `z ∈ ℝ`.
   - The linearization of the `SO(4) × SO(4)`-invariant minimal surface Euler–Lagrange operator
     for the area Lagrangian `L(r, v, v_r, v_z) = (r² - v²)³ √(1 + v_r² + v_z²)` equals
     `r⁶ (u_{rr} + (6/r) u_r + u_{zz} + (6/r²) u)`.

Not stated:
- Global area-minimization (Bombieri–De Giorgi–Giusti / calibration) is not formalized here.
- Existence of a nonintegrable Jacobi field on `C_{3,3} × ℝ` (mentioned in comment [3]) is not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_433468

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i ^ 2

/-- Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

/-- Membership in the generalized Simons–Lawson cone `C_{p,q} ⊂ ℝ^{p+1} × ℝ^{q+1}`. -/
def inLawson {p q : ℕ} (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) : Prop :=
  (q : ℝ) * normSq x = (p : ℝ) * normSq y ∧ normSq x + normSq y > 0

/-- Normalizing denominator `g(x, y) = √(q² ‖x‖² + p² ‖y‖²)` of the cone gradient. -/
noncomputable def lawsonDen {p q : ℕ} (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) : ℝ :=
  Real.sqrt ((q : ℝ) ^ 2 * normSq x + (p : ℝ) ^ 2 * normSq y)

/-- Unit normal vector field `ν_{p,q} = (q x, -p y) / g(x, y)` on `ℝ^{p+1} × ℝ^{q+1} \ {0}`. -/
noncomputable def lawsonNormal {p q : ℕ} (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) :
    (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) :=
  (fun i => (q : ℝ) * x i / lawsonDen x y, fun j => -(p : ℝ) * y j / lawsonDen x y)

/-- Directional derivative of `ν_{p,q}` at `(x, y)` in direction `(u, w)`. -/
noncomputable def lawsonDNormal {p q : ℕ}
    (x u : Fin (p + 1) → ℝ) (y w : Fin (q + 1) → ℝ) :
    (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) :=
  let g := lawsonDen x y
  let dg := ((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) / g ^ 3
  (fun i => (q : ℝ) * u i / g - (q : ℝ) * x i * dg,
   fun j => -(p : ℝ) * w j / g + (p : ℝ) * y j * dg)

/-- Tangency condition to `C_{p,q}` at `(x, y)`. -/
def isTangentLawson {p q : ℕ}
    (x u : Fin (p + 1) → ℝ) (y w : Fin (q + 1) → ℝ) : Prop :=
  (q : ℝ) * dot x u = (p : ℝ) * dot y w

/-- Orthonormality of a family of `p + q + 1` tangent vectors to `C_{p,q}`. -/
def isOrthonormalTangent {p q : ℕ}
    (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ)
    (e : Fin (p + q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) : Prop :=
  (∀ k, isTangentLawson x (e k).1 y (e k).2) ∧
  (∀ k l, dot (e k).1 (e l).1 + dot (e k).2 (e l).2 = if k = l then 1 else 0)

/-- The `SO(4) × SO(4)`-invariant minimal surface Euler–Lagrange operator for
    `L(r, v, v_r, v_z) = (r² - v²)³ √(1 + v_r² + v_z²)`,
    namely `∂_r(∂L/∂v_r) + ∂_z(∂L/∂v_z) - ∂L/∂v`. -/
noncomputable def cylEL (r v vr vz vrr vrz vzz : ℝ) : ℝ :=
  let w := Real.sqrt (1 + vr ^ 2 + vz ^ 2)
  let s := r ^ 2 - v ^ 2
  6 * s ^ 2 * (r * vr - v * (vr ^ 2 + vz ^ 2)) / w +
    s ^ 3 * ((vrr + vzz) * w ^ 2 - (vr ^ 2 * vrr + 2 * vr * vz * vrz + vz ^ 2 * vzz)) / w ^ 3 +
    6 * s ^ 2 * v * w

/-- Differential-geometric, stability, and cylindrical properties of Lawson/Simons cones
    `C_{p,q}` and `C_{3,3} × ℝ`. -/
theorem main :
    -- (1) Minimality and unit normal property of every Lawson/Simons cone C_{p,q} (p, q ≥ 1)
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      ∀ (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ), inLawson x y →
        let ν := lawsonNormal x y
        let r := Real.sqrt (normSq x + normSq y)
        let g := lawsonDen x y
        normSq ν.1 + normSq ν.2 = 1 ∧
        g = Real.sqrt ((p : ℝ) * (q : ℝ)) * r ∧
        -- Zero divergence (mean curvature H = 0) of ν_{p,q}
        ((∑ i : Fin (p + 1), (lawsonDNormal x (Pi.single i 1) y 0).1 i) +
         (∑ j : Fin (q + 1), (lawsonDNormal x 0 y (Pi.single j 1)).2 j) = 0) ∧
        -- Exact action of Dν_{p,q} on the tangent decomposition ℝ·(x,y) ⊕ x⊥ ⊕ y⊥
        lawsonDNormal x x y y = (0, 0) ∧
        (∀ u : Fin (p + 1) → ℝ, dot x u = 0 →
          lawsonDNormal x u y 0 = (fun i => Real.sqrt ((q : ℝ) / (p : ℝ)) / r * u i, 0)) ∧
        (∀ w : Fin (q + 1) → ℝ, dot y w = 0 →
          lawsonDNormal x 0 y w = (0, fun j => -Real.sqrt ((p : ℝ) / (q : ℝ)) / r * w j)) ∧
        -- Shape operator preserves T C_{p,q} and has exact squared norm ‖A‖² = (p + q) / r²
        (∀ u w, isTangentLawson x u y w →
          dot ν.1 (lawsonDNormal x u y w).1 + dot ν.2 (lawsonDNormal x u y w).2 = 0) ∧
        (∀ e : Fin (p + q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
          isOrthonormalTangent x y e →
            ∑ k : Fin (p + q + 1),
              (normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
               normSq (lawsonDNormal x (e k).1 y (e k).2).2) = ((p : ℝ) + (q : ℝ)) / r ^ 2)) ∧
    -- (2) Exact Simons stability threshold: p + q ≥ 6 (first in ℝ⁸)
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      (((p : ℝ) + (q : ℝ) - 1) ^ 2 - 4 * ((p : ℝ) + (q : ℝ)) ≥ 0 ↔ 6 ≤ p + q)) ∧
    (∀ (m : ℕ), 6 ≤ m →
      ∀ (a b : ℝ) (φ : ℝ → ℝ), 0 < a → a < b →
        ContDiff ℝ 1 φ → φ a = 0 → φ b = 0 →
          0 ≤ ∫ r in a..b, ((deriv φ r) ^ 2 - (m : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ m) ∧
    -- (3) Simons cone × ℝ (C_{3,3} × ℝ ⊂ ℝ⁹): minimality, ‖A‖² = 6/r², infinite singular set,
    --     explicit radial-axial Jacobi fields, and exact linearized area Euler–Lagrange operator
    ((∀ (x y : Fin 4 → ℝ), inLawson x y →
        let r := Real.sqrt (normSq x + normSq y)
        let ν := lawsonNormal x y
        normSq ν.1 + normSq ν.2 + (0 : ℝ) ^ 2 = 1 ∧
        ((∑ i : Fin 4, (lawsonDNormal x (Pi.single i 1) y 0).1 i) +
         (∑ j : Fin 4, (lawsonDNormal x 0 y (Pi.single j 1)).2 j) + 0 = 0) ∧
        (∀ e : Fin 7 → (Fin 4 → ℝ) × (Fin 4 → ℝ),
          isOrthonormalTangent x y e →
            ∑ k : Fin 7,
              (normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
               normSq (lawsonDNormal x (e k).1 y (e k).2).2) = 6 / r ^ 2)) ∧
     Set.Infinite { p : (Fin 4 → ℝ) × (Fin 4 → ℝ) × ℝ |
       normSq p.1 = normSq p.2.1 ∧
       (∀ i : Fin 4, 2 * p.1 i = 0) ∧
       (∀ j : Fin 4, -2 * p.2.1 j = 0) } ∧
     (∀ (r z : ℝ), 0 < r →
       let L := fun u : ℝ × ℝ → ℝ =>
         deriv (fun s => deriv (fun t => u (t, z)) s) r +
         6 / r * deriv (fun t => u (t, z)) r +
         deriv (fun s => deriv (fun t => u (r, t)) s) z +
         6 / r ^ 2 * u (r, z)
       L (fun p => p.1 ^ (-2 : ℤ)) = 0 ∧
       L (fun p => p.1 ^ (-3 : ℤ)) = 0 ∧
       L (fun p => p.2 * p.1 ^ (-2 : ℤ)) = 0 ∧
       L (fun p => p.2 * p.1 ^ (-3 : ℤ)) = 0) ∧
     (∀ (r u ur uz urr urz uzz : ℝ), 0 < r →
       HasDerivAt
         (fun ε : ℝ => cylEL r (ε * u) (ε * ur) (ε * uz) (ε * urr) (ε * urz) (ε * uzz))
         (r ^ 6 * (urr + 6 / r * ur + uzz + 6 / r ^ 2 * u)) 0)) := by
  sorry

end OMA.S_mo_433468
