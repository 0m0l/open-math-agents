/-
Proper morphism restricted to closure of a generic-fiber point:
comparing c_1(pi_* L) and c_1(pi_*(L|_Z))

Source: https://mathoverflow.net/questions/396760
Let pi : X^e -> Y^d (e >= d) be a proper dominant morphism of projective
varieties with Y smooth, x a point on the generic fiber X_eta, Z = closure{x}
(finite over Y of degree m = [kappa(x) : k(Y)]), L a line bundle on X, and
alpha in A_1(Y). The question asks for the relationship between c_1(pi_* L).alpha
and (c_1(L).pi^* alpha)|_Z, remarking that for d = e they only differ by
multiplying by m, and asking how to compare pi_*(L tensor O_Z) with pi_* L
when e > d.

We formalize the exact algebraic-geometric comparison:
1. Determinant-norm formula for finite flat pushforward (d = e):
   For any commutative ring R, any finite free R-algebra S of rank m, and any
   scalar r in R, the determinant of left multiplication by algebraMap R S r
   on S equals r^m (corresponding to c_1(pi_* pi^* M) = m c_1(M) + rk(M) c_1(pi_* O_X)),
   and Algebra.norm R is multiplicative on S (corresponding to det(pi_* L) =
   Nm_pi(L) tensor det(pi_* O_X)).
2. Exact curve formula & correction to the d = e remark (Riemann-Hurwitz + RR):
   For a degree-m finite cover of smooth curves with ramification excess R_pi
   (2 g_X - 2 = m(2 g_Y - 2) + R_pi) and chi(pi_* L) = chi(L), we have
   2 deg(pi_* L) = 2 deg(L) - R_pi = 2 deg(L) + 2 deg(pi_* O_X), so
   deg(pi_* L) = deg(L) iff R_pi = 0 (etale). For a ramified double cover
   (m = 2) of P^1 (g_Y = 0) of genus g_X >= 1, deg(pi_* O_X) = -(g_X + 1) < 0,
   and for L = pi^* O(k) (deg L = 2k), deg(pi_* L) = 2k - (g_X + 1) != 2k.
3. Exact e > d pushforward restriction sequence:
   For any finite-dimensional exact sequence 0 -> K -> E -> F -> C -> 0 over a
   field K_f (modeling 0 -> pi_*(I_Z tensor L) -> pi_* L -> pi_*(L|_Z) ->
   R^1 pi_*(I_Z tensor L) -> 0), we have finrank E + finrank C = finrank K +
   finrank F, and when C = 0 we have finrank E = finrank K + finrank F.
4. Explicit e = d + 1 example (X = P^1 x Y -> Y, section Z = {0} x Y of
   degree m = 1, line bundle L = O_{P^1}(k) boxtimes M with c_1(M) = c):
   - For k >= 0, evaluation at 0 : degreeLT K_f (k + 1) -> K_f is surjective
     with kernel of dimension k, giving c_1(pi_* L) = (k + 1) c =
     c_1(pi_*(I_Z tensor L)) + c_1(pi_*(L|_Z)) (so for k >= 1 and c != 0,
     c_1(pi_* L) != 1 * c_1(L|_Z)).
   - For k = -1, h^0(P^1, O(-1)) = 0 and h^1(P^1, O(-2)) = 1, so pi_* L = 0
     has c_1 = 0 while c_1(L|_Z) = c can be nonzero (c = 1 gives 0 != 1),
     showing the necessity of R^1 pi_*(I_Z tensor L).

Not formalized: scheme-theoretic Chow-group cycle calculus and Grothendieck-
Riemann-Roch for arbitrary higher-dimensional proper morphisms.

Conventions: rings and fields live in Type; P^1 cohomology dimensions use
exact Euler/Serre formulas.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_396760

/-- Cohomology dimension h^0(P^1, O(a)). -/
def p1H0 (a : ℤ) : ℕ :=
  if 0 ≤ a then (a + 1).toNat else 0

/-- Cohomology dimension h^1(P^1, O(a)). -/
def p1H1 (a : ℤ) : ℕ :=
  if a ≤ -2 then (-a - 1).toNat else 0

/-- Evaluation of degree-<= k polynomials at 0. -/
noncomputable def evalZero (K : Type) [Field K] (k : ℕ) :
    Polynomial.degreeLT K (k + 1) →ₗ[K] K where
  toFun f := f.1.eval 0
  map_add' f g := by simp
  map_smul' c f := by simp

theorem main : (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S] (r : R) (u v : S), LinearMap.det (Algebra.lmul R S (algebraMap R S r)) = r ^ Module.finrank R S ∧ Algebra.norm R (u * v) = Algebra.norm R u * Algebra.norm R v) ∧ (∀ (m gX gY Rpi degL degPiL degPiO : ℤ), 1 ≤ m → 2 * gX - 2 = m * (2 * gY - 2) + Rpi → degPiL + m * (1 - gY) = degL + (1 - gX) → degPiO + m * (1 - gY) = 1 - gX → (2 * degPiL = 2 * degL - Rpi ∧ degPiL = degL + degPiO ∧ (degPiL = degL ↔ Rpi = 0))) ∧ (∀ (gX k : ℤ), 1 ≤ gX → (let degO := -(gX + 1); degO < 0 ∧ (2 * k + degO) ≠ 2 * k)) ∧ (∀ (K : Type) [Field K] (E0 E1 E2 E3 : Type) [AddCommGroup E0] [Module K E0] [FiniteDimensional K E0] [AddCommGroup E1] [Module K E1] [FiniteDimensional K E1] [AddCommGroup E2] [Module K E2] [FiniteDimensional K E2] [AddCommGroup E3] [Module K E3] [FiniteDimensional K E3] (f0 : E0 →ₗ[K] E1) (f1 : E1 →ₗ[K] E2) (f2 : E2 →ₗ[K] E3), Function.Injective f0 → Function.Surjective f2 → LinearMap.range f0 = LinearMap.ker f1 → LinearMap.range f1 = LinearMap.ker f2 → Module.finrank K E1 + Module.finrank K E3 = Module.finrank K E0 + Module.finrank K E2 ∧ (Module.finrank K E3 = 0 → Module.finrank K E1 = Module.finrank K E0 + Module.finrank K E2)) ∧ (∀ (K : Type) [Field K] (k : ℕ) (c : ℤ), Function.Surjective (evalZero K k) ∧ Module.finrank K (LinearMap.ker (evalZero K k)) = k ∧ (p1H0 k : ℤ) * c = (k : ℤ) * c + c ∧ (1 ≤ k → c ≠ 0 → (p1H0 k : ℤ) * c ≠ c)) ∧ (p1H0 (-1) = 0 ∧ p1H1 (-2) = 1 ∧ (∀ c : ℤ, c ≠ 0 → (p1H0 (-1) : ℤ) * c ≠ c)) := by sorry

end OMA.S_mo_396760
