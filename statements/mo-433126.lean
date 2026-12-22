import Mathlib.Logic.Basic

namespace OMA.S_mo_433126

/-- Standard binomial coefficient C(n, k). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Integer formal power series Z[[t]], represented by its coefficient sequence. -/
abbrev FPS := Nat → Int

/-- Coefficientwise equality of formal power series. -/
def FPSEq (f g : FPS) : Prop := ∀ n : Nat, f n = g n

/-- Finite sum of integer values over 0, ..., n - 1. -/
def sumNat (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

/-- Constant formal power series c. -/
def fpsConst (c : Int) : FPS :=
  fun n => match n with | 0 => c | _ + 1 => 0

/-- The indeterminate t in Z[[t]]. -/
def fpsX : FPS :=
  fun n => match n with | 1 => 1 | _ => 0

/-- Addition of formal power series. -/
def fpsAdd (f g : FPS) : FPS := fun n => f n + g n

/-- Subtraction of formal power series. -/
def fpsSub (f g : FPS) : FPS := fun n => f n - g n

/-- Scalar multiplication of a formal power series by an integer. -/
def fpsScale (c : Int) (f : FPS) : FPS := fun n => c * f n

/-- Cauchy convolution multiplication of formal power series. -/
def fpsMul (f g : FPS) : FPS :=
  fun n => sumNat (n + 1) (fun k => f k * g (n - k))

/-- Non-negative integer power of a formal power series. -/
def fpsPow (f : FPS) : Nat → FPS
  | 0 => fpsConst 1
  | k + 1 => fpsMul (fpsPow f k) f

/-- Shift by t: (t * f)(t). -/
def fpsShift (f : FPS) : FPS :=
  fun n => match n with | 0 => 0 | k + 1 => f k

/-- Formal power series composition (f ∘ g)(t) for g(0) = 0. -/
def fpsComp (f g : FPS) : FPS :=
  fun n => sumNat (n + 1) (fun k => f k * fpsPow g k n)

/-- Bivariate formal power series M(t, u) = sum_{n, k >= 0} m(n, k) t^n u^k. -/
abbrev FPS2 := Nat → Nat → Int

/-- Tutte's catalytic functional equation for rooted planar maps M(t, u) with n edges
    and root-face degree k (with finite support k <= 2n):
      M(t, u) = 1 + t u^2 M(t, u)^2 + t u (u M(t, u) - M(t, 1)) / (u - 1),
    stated in exact polynomial/series coefficient form. -/
def IsTutteCatalytic (m : FPS2) : Prop :=
  (∀ n k : Nat, 2 * n < k → m n k = 0) ∧
  m 0 0 = 1 ∧
  (∀ n : Nat, m (n + 1) 0 = 0) ∧
  (∀ n k : Nat,
    m (n + 1) (k + 1) =
      (match k with
       | 0 => 0
       | k' + 1 =>
         sumNat (n + 1) (fun n1 =>
           sumNat (k' + 1) (fun k1 => m n1 k1 * m (n - n1) (k' - k1)))) +
      sumNat (2 * n + 1 - k) (fun j => m n (k + j)))

/-- Boundary evaluation M(t, 1) = sum_{k = 0}^{2n} m(n, k) of a catalytic map series. -/
def catalyticTotal (m : FPS2) : FPS :=
  fun n => sumNat (2 * n + 1) (fun k => m n k)

/-- Main theorem for mo-433126 (An atlas for the enumeration of planar maps):
    (1) General Fuss-Catalan / Raney Lagrange inversion: for every r >= 1, there is a
        unique formal power series F in Z[[t]] satisfying F = 1 + t F^r, and its powers
        satisfy the exact closed identity (p + r*n) * [t^n](F^p) = p * C(p + r*n, n).
    (2) Rooted planar maps & quadrangulations (Tutte 1963): there exists a unique T in Z[[t]]
        with T = 1 + 3 t T^2 and a series M with 3 M = 4 T - T^2 such that for all n,
        (n + 1)(n + 2) M_n = 2 * 3^n * C(2n, n); moreover Tutte's catalytic functional
        equation has a unique bivariate solution m(n, k) whose boundary series M(t, 1)
        matches M_n on n <= 5 (1, 2, 9, 54, 378, 2916).
    (3) 2-connected (non-separable) rooted planar maps (Tutte 1963): there exists a unique
        u in t Z[[t]] satisfying u(1 - u)^2 = t; setting B = 2u - 3u^2 gives the exact
        closed formula n(2n - 1) B_n = 2 * C(3n - 3, n - 1) for all n >= 1, together with
        Tutte's composition identity M(t) = 1 + B(t M(t)^2).
    (4) 3-connected (simple) rooted planar triangulations (Tutte 1962): there exists a
        unique s in t Z[[t]] satisfying s(1 - s)^3 = t; setting tau = s - 2s^2 gives the
        exact closed formula (n + 1)(3n + 2) tau_{n+1} = 2 * C(4n + 1, n) for all n >= 0. -/
theorem main :
    (∀ r : Nat, r ≥ 1 →
      ∃ F : FPS,
        FPSEq F (fpsAdd (fpsConst 1) (fpsShift (fpsPow F r))) ∧
        (∀ G : FPS, FPSEq G (fpsAdd (fpsConst 1) (fpsShift (fpsPow G r))) → FPSEq G F) ∧
        (∀ p n : Nat,
          ((p + r * n : Nat) : Int) * fpsPow F p n = (p : Int) * (binom (p + r * n) n : Int))) ∧
    (∃ T M : FPS,
      FPSEq T (fpsAdd (fpsConst 1) (fpsShift (fpsScale 3 (fpsPow T 2)))) ∧
      FPSEq (fpsScale 3 M) (fpsSub (fpsScale 4 T) (fpsPow T 2)) ∧
      (∀ n : Nat,
        (((n + 1) * (n + 2) : Nat) : Int) * M n = (2 * 3 ^ n * binom (2 * n) n : Int)) ∧
      (∃ m : FPS2,
        IsTutteCatalytic m ∧
        (∀ m' : FPS2, IsTutteCatalytic m' → ∀ n k, m' n k = m n k) ∧
        (∀ n : Nat, n ≤ 5 → catalyticTotal m n = M n)) ∧
      (∃ u B : FPS,
        u 0 = 0 ∧
        FPSEq (fpsMul u (fpsPow (fpsSub (fpsConst 1) u) 2)) fpsX ∧
        (∀ u' : FPS, u' 0 = 0 →
          FPSEq (fpsMul u' (fpsPow (fpsSub (fpsConst 1) u') 2)) fpsX → FPSEq u' u) ∧
        FPSEq B (fpsSub (fpsScale 2 u) (fpsScale 3 (fpsPow u 2))) ∧
        (∀ n : Nat, n ≥ 1 →
          ((n * (2 * n - 1) : Nat) : Int) * B n = (2 * binom (3 * n - 3) (n - 1) : Int)) ∧
        FPSEq M (fpsAdd (fpsConst 1) (fpsComp B (fpsShift (fpsPow M 2)))))) ∧
    (∃ s tau : FPS,
      s 0 = 0 ∧
      FPSEq (fpsMul s (fpsPow (fpsSub (fpsConst 1) s) 3)) fpsX ∧
      (∀ s' : FPS, s' 0 = 0 →
        FPSEq (fpsMul s' (fpsPow (fpsSub (fpsConst 1) s') 3)) fpsX → FPSEq s' s) ∧
      FPSEq tau (fpsSub s (fpsScale 2 (fpsPow s 2))) ∧
      (∀ n : Nat,
        (((n + 1) * (3 * n + 2) : Nat) : Int) * tau (n + 1) = (2 * binom (4 * n + 1) n : Int))) := by
  sorry

end OMA.S_mo_433126
