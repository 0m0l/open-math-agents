/-
Moving in the Hurwitz Space? Preservation of f^* O(2) = K_Sigma

Source: https://mathoverflow.net/questions/259634
The question asks whether, for a branched covering f : Sigma -> P^1 of Riemann
surfaces satisfying f^* O(2) = K_Sigma, moving continuously in the connected
component of the Hurwitz space preserves f^* O(2) = K_Sigma (noting it holds
for genus-3 double covers and asking whether it holds in general).

We formalize the following exact algebraic-geometric results over fields:
1. Riemann-Hurwitz topological invariance of degree equality:
   for a degree-d branched cover with ramification excess R = sum (e_i - 1)
   and 2g - 2 = -2d + R, we have deg(K_Sigma) = deg(f^* O(2)) iff R = 4d iff
   g = d + 1 (in particular d = 2 forces g = 3 and R = 8, while d = 3 forces
   g = 4 and R = 12).
2. Affirmative double-cover case (d = 2, g = 3): for every field K with
   char K != 2 and every separable degree-8 polynomial P in K[x], the
   hyperelliptic curve y^2 = P(x) has the nowhere-vanishing chart identity
   (y != 0) or (P'(x) != 0) justifying regularity of dx/y = 2 dy / P'(x),
   the infinity transformation u = 1/x, v = y/x^4 satisfies v^2 = Q(u) with
   Q(0) = leadingCoeff P != 0 and x^k * (-u^2) = -u^(2-k) regular for
   k in {0, 1, 2}, and more generally for deg P = 2g + 2, x^k * (-u^(g-1))
   is regular for 0 <= k <= g - 1 with degree equality 2g - 2 = 4 iff g = 3.
3. Negative answer for d = 3, g = 4 (non-preservation across the Hurwitz space):
   Consider the algebraic 1-parameter family of quadrics in P^3
   Q_lam : x_0 x_2 = (x_1 - lam x_3)(x_1 + lam x_3) with trigonal projection
   f_lam([x_0:x_1:x_2:x_3]) = [x_0 : x_1 - lam x_3] = [x_1 + lam x_3 : x_2].
   - At lam = 0 (quadric cone Q_0 : x_0 x_2 = x_1^2), the parametrization
     (u, v, w) |-> (u^2, uv, v^2, w) pulls back O_{Q_0}(1) coordinates to
     u^2, uv, v^2 (a basis of degree-2 homogeneous forms on P^1, giving
     f_0^* O(2) = O_{Q_0}(1) = K_Sigma for a smooth cubic section missing
     the vertex, such as x_0^3 + x_2^3 + x_3^3 = 0, verified smooth when
     char K != 2, 3).
   - At lam = 1 (smooth quadric Q_1 ~= P^1 x P^1 via Segre coordinates
     y_0 = x_0, y_1 = x_1 - x_3, y_2 = x_1 + x_3, y_3 = x_2), a smooth
     (3,3)-curve has K_Sigma = O(1,1)|_Sigma and f_1^* O(2) = O(2,0)|_Sigma.
     Their bidegrees (1,1) and (2,0) differ in Z^2, and the Kunneth cohomology
     dimensions of the exact sequence
     0 -> O(-2,-4) -> O(1,-1) -> K_Sigma tensor f_1^* O(-2) -> 0
     satisfy h^0(O(1,-1)) = 0 and h^1(O(-2,-4)) = 0, forcing
     h^0(Sigma, K_Sigma tensor f_1^* O(-2)) = 0 and hence K_Sigma != f_1^* O(2).
     An explicit smooth (3,3)-curve s_0^3(t_0^3+t_1^3) + s_1^3(t_1^3-t_0^3) = 0
     is verified smooth over any field of characteristic not 2 or 3.

Not formalized: complex-analytic topology/connectedness of the full Hurwitz
scheme H_{4,3} or sheaf-cohomology identification of H^0(Sigma, K_Sigma tensor
f_1^* O(-2)) with the kernel/cokernel of the arithmetic Kunneth model above.

Conventions: fields live in Type; polynomials use Polynomial K and
MvPolynomial (Fin n) K; P^1 cohomology dimensions use exact Euler/Serre formulas.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_259634

open Polynomial

/-- Cohomology dimension h^0(P^1, O(a)). -/
def p1H0 (a : ℤ) : ℕ :=
  if 0 ≤ a then (a + 1).toNat else 0

/-- Cohomology dimension h^1(P^1, O(a)). -/
def p1H1 (a : ℤ) : ℕ :=
  if a ≤ -2 then (-a - 1).toNat else 0

/-- Kunneth h^0(P^1 x P^1, O(a, b)). -/
def q1H0 (a b : ℤ) : ℕ := p1H0 a * p1H0 b

/-- Kunneth h^1(P^1 x P^1, O(a, b)). -/
def q1H1 (a b : ℤ) : ℕ := p1H0 a * p1H1 b + p1H1 a * p1H0 b

/-- Kunneth h^2(P^1 x P^1, O(a, b)). -/
def q1H2 (a b : ℤ) : ℕ := p1H1 a * p1H1 b

/-- Quadric family equation x_0 x_2 - (x_1 - lam x_3)(x_1 + lam x_3). -/
def quadFam {K : Type} [CommRing K] (lam : K) (x : Fin 4 → K) : K :=
  x 0 * x 2 - (x 1 - lam * x 3) * (x 1 + lam * x 3)

/-- Explicit smooth (3,3) bihomogeneous polynomial on P^1 x P^1. -/
def smooth33 {K : Type} [CommRing K] (s0 s1 t0 t1 : K) : K :=
  s0 ^ 3 * (t0 ^ 3 + t1 ^ 3) + s1 ^ 3 * (t1 ^ 3 - t0 ^ 3)

theorem main : (∀ d g R : ℕ, 1 ≤ d → 2 * (g : ℤ) - 2 = -2 * d + R → ((2 * (g : ℤ) - 2 = 2 * d) ↔ (R = 4 * d ∧ g = d + 1))) ∧ (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (P : K[X]), P.natDegree = 8 → P.Separable → (∀ x y : K, y ^ 2 = P.eval x → (y ≠ 0 ∨ P.derivative.eval x ≠ 0)) ∧ (∀ u : K, u ≠ 0 → u ^ 8 * P.eval u⁻¹ = (P.reverse).eval u) ∧ P.reverse.eval 0 = P.leadingCoeff ∧ P.leadingCoeff ≠ 0 ∧ (∀ k : ℕ, k ≤ 2 → ∃ e : ℕ, (k : ℤ) + (-2 : ℤ) = -(e : ℤ))) ∧ (∀ g : ℕ, 2 ≤ g → ((2 * (g : ℤ) - 2 = 4) ↔ g = 3) ∧ (∀ k : ℕ, k ≤ g - 1 → ∃ e : ℕ, (k : ℤ) + (1 - (g : ℤ)) = -(e : ℤ))) ∧ (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 → (∀ u v w : K, quadFam (0 : K) ![u ^ 2, u * v, v ^ 2, w] = 0) ∧ (∀ a b c : K, (∀ u v : K, a * u ^ 2 + b * (u * v) + c * v ^ 2 = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧ (∀ u v w : K, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) → (6 * u ^ 5 = 0 ∧ 6 * v ^ 5 = 0 ∧ 3 * w ^ 2 = 0) → False) ∧ ((0 : K) ^ 3 + (0 : K) ^ 3 + (1 : K) ^ 3 ≠ 0)) ∧ (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 → (∀ lam : K, ∀ x : Fin 4 → K, quadFam lam x = 0 → x 0 * x 2 = (x 1 - lam * x 3) * (x 1 + lam * x 3)) ∧ (∀ s0 s1 t0 t1 : K, quadFam (1 : K) ![s0 * t0, (s0 * t1 + s1 * t0) / 2, s1 * t1, (s1 * t0 - s0 * t1) / 2] = 0) ∧ (∀ s0 s1 t0 t1 : K, (s0 ≠ 0 ∨ s1 ≠ 0) → (t0 ≠ 0 ∨ t1 ≠ 0) → ¬ (3 * s0 ^ 2 * (t0 ^ 3 + t1 ^ 3) = 0 ∧ 3 * s1 ^ 2 * (t1 ^ 3 - t0 ^ 3) = 0 ∧ 3 * t0 ^ 2 * (s0 ^ 3 - s1 ^ 3) = 0 ∧ 3 * t1 ^ 2 * (s0 ^ 3 + s1 ^ 3) = 0 ∧ smooth33 s0 s1 t0 t1 = 0))) ∧ (((2 : ℤ), (0 : ℤ)) ≠ ((1 : ℤ), (1 : ℤ)) ∧ q1H0 1 (-1) = 0 ∧ q1H1 (-2) (-4) = 0 ∧ (∀ h0 : ℕ, h0 ≤ q1H0 1 (-1) + q1H1 (-2) (-4) → h0 = 0) ∧ q1H0 2 0 = 3 ∧ q1H0 1 1 = 4 ∧ q1H0 (-2) (-4) = 0 ∧ q1H2 (-2) (-4) = 3) := by sorry

end OMA.S_mo_259634
