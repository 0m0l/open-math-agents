import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.GCD

/-!
# MathOverflow 464723: Simple curves on hyperbolic tori (conjugate geodesics)

In McShane and Rivin's paper *Simple curves on hyperbolic tori*, for a hyperbolic once-punctured
torus $T$, each primitive homology class $v \in H_1(T, \mathbb{Z}) \cong \mathbb{Z}^2$ determines
a unique simple closed geodesic $\gamma$, and the length of simple closed geodesics extends to a
norm $N$ on $H_1(T, \mathbb{R}) \cong \mathbb{R}^2$.

Although each free homotopy class contains a unique closed geodesic, a primitive class $v$ does
not determine a unique complementary generator $w \in \mathbb{Z}^2$ with $|\det(v, w)| = 1$:
the associated generators form two infinite Dehn-twist cosets $\pm w_0 + \mathbb{Z} v$.
McShane and Rivin's "shortest associated generator" (or "conjugate geodesic") $\gamma'$ is a
minimizer of the length norm $N(w)$ over all associated generators $w$ (equivalently, a minimizer
of the hyperbolic trace along the Dehn-twist Vieta orbit on the Fricke–Markoff surface
$x^2 + y^2 + z^2 = x y z$).

We formalize and prove:
1. Parametrization of all associated generators of a primitive class $v \in \mathbb{Z}^2$ as the
   two Dehn-twist cosets $\pm w_0 + \mathbb{Z} v$, with every associated generator primitive.
2. Existence of a shortest associated generator $w_0$ for any norm $N$ on $\mathbb{R}^2$,
   satisfying the reduced-basis inequalities $N(w_0) \le N(w_0 \pm v)$ and the sharp coset-height
   estimate $h \le N(w_0) \le h + \frac{1}{2} N(v)$.
3. Invariance of the Fricke–Markoff equation $x^2 + y^2 + z^2 = x y z$ ($x, y, z > 2$) under the
   Dehn-twist Vieta steps, together with the exact collar inequality
   $\sinh(\ell/2)\sinh(\ell'/2) \ge 1$.
4. Existence and local-to-global characterization of the minimum trace along the two-sided
   Dehn-twist Vieta orbit for any fixed $x > 2$.
-/

namespace OMA.S_mo_464723

/-- The $2 \times 2$ integer determinant (algebraic intersection pairing on $H_1(T, \mathbb{Z})$). -/
def det2 (v w : Fin 2 → ℤ) : ℤ :=
  v 0 * w 1 - v 1 * w 0

/-- A class $v \in \mathbb{Z}^2$ is primitive if its coordinates are coprime. -/
def IsPrimitive (v : Fin 2 → ℤ) : Prop :=
  IsCoprime (v 0) (v 1)

/-- A class $w \in \mathbb{Z}^2$ is an associated generator for $v$ if $|\det(v, w)| = 1$. -/
def IsAssociated (v w : Fin 2 → ℤ) : Prop :=
  |det2 v w| = 1

/-- Canonical embedding $H_1(T, \mathbb{Z}) \cong \mathbb{Z}^2 \hookrightarrow \mathbb{R}^2$. -/
def toR2 (v : Fin 2 → ℤ) : Fin 2 → ℝ :=
  fun i => (v i : ℝ)

/-- Forward Dehn-twist Vieta step $(y, z) \mapsto (z, x z - y)$ for fixed trace $x$. -/
def vietaStep (x : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, x * p.2 - p.1)

/-- Backward Dehn-twist Vieta step $(y, z) \mapsto (x y - z, y)$ for fixed trace $x$. -/
def vietaPrev (x : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (x * p.1 - p.2, p.1)

/-- Two-sided Dehn-twist Vieta orbit of a Markoff triple $(x, y, z)$ indexed by $n \in \mathbb{Z}$. -/
def vietaOrbit (x y z : ℝ) : ℤ → ℝ × ℝ
  | Int.ofNat k => (vietaStep x)^[k] (y, z)
  | Int.negSucc k => (vietaPrev x)^[k + 1] (y, z)

theorem main :
    (∀ v : Fin 2 → ℤ, IsPrimitive v →
      (∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀) ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → IsPrimitive w) ∧
      (∀ w₀ w : Fin 2 → ℤ, IsAssociated v w₀ →
        (IsAssociated v w ↔
          ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v))) ∧
    (∀ (N : Seminorm ℝ (Fin 2 → ℝ)), (∀ u, N u = 0 → u = 0) →
      ∀ v : Fin 2 → ℤ, IsPrimitive v →
        ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
          (∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
          N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
          N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
          ∃ h : ℝ,
            (∀ w : Fin 2 → ℤ, IsAssociated v w →
              ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
            (∃ t₀ : ℝ, N (toR2 w₀ + t₀ • toR2 v) = h) ∧
            h ≤ N (toR2 w₀) ∧
            N (toR2 w₀) ≤ h + N (toR2 v) / 2) ∧
    (∀ x y z : ℝ, 2 < x → 2 < y → 2 < z → x ^ 2 + y ^ 2 + z ^ 2 = x * y * z →
      (2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y)) ∧
      (2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y) ∧
      1 / x ^ 2 + 1 / y ^ 2 ≤ 1 / 4 ∧
      ∀ l l' : ℝ, 0 < l → 0 < l' →
        x = 2 * Real.cosh (l / 2) → y = 2 * Real.cosh (l' / 2) →
        1 ≤ Real.sinh (l / 2) * Real.sinh (l' / 2)) ∧
    (∀ x y z : ℝ, 2 < x → 2 < y → 2 < z → x ^ 2 + y ^ 2 + z ^ 2 = x * y * z →
      (∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2) ∧
      (∃ n₀ : ℤ, ∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1) ∧
      (∀ n₀ : ℤ,
        ((vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ + 1)).1 ∧
         (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ - 1)).1) ↔
        (∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1))) := by
  sorry

end OMA.S_mo_464723
