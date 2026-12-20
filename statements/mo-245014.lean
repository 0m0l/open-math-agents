import Mathlib.Tactic.Ring

namespace OMA.S_mo_245014

/-- Formal power series / polynomials over Z represented by their coefficient sequence. -/
abbrev Series := Nat → Int

def zeroSeries : Series := fun _ => 0

def unitSeries : Series := fun k => if k == 0 then 1 else 0

def pAdd (f g : Series) : Series := fun k => f k + g k

def pSub (f g : Series) : Series := fun k => f k - g k

def pScale (c : Int) (f : Series) : Series := fun k => c * f k

/-- Multiplication by x on Z[[x]]. -/
def xMul (f : Series) : Series
  | 0 => 0
  | k + 1 => f k

/-- Multiplication by x^n on Z[[x]]. -/
def xPowMul (n : Nat) (f : Series) : Series :=
  fun k => if k < n then 0 else f (k - n)

/-- Formal derivative d/dx on Z[[x]]. -/
def dOp (f : Series) : Series :=
  fun k => ((k + 1 : Nat) : Int) * f (k + 1)

/-- Commutator [P, Q](f) = P(Q(f)) - Q(P(f)) of two linear operators on Z[[x]]. -/
def commOp (P Q : Series → Series) (f : Series) : Series :=
  pSub (P (Q f)) (Q (P f))

/-- Beilinson-Bernstein twisted differential operators e, h, f in Gamma(P^1, D_lam)
    acting on sections of O_{P^1}(lam) in the affine chart U_0 = Spec C[x]. -/
def eOp (f : Series) : Series := dOp f

def hOp (lam : Int) (f : Series) : Series :=
  pSub (pScale lam f) (pScale 2 (xMul (dOp f)))

def fOp (lam : Int) (f : Series) : Series :=
  pSub (pScale lam (xMul f)) (xMul (xMul (dOp f)))

/-- Scaled Casimir operator h^2 + 2h + 4 f o e in Gamma(P^1, D_lam). -/
def casimirOp (lam : Int) (f : Series) : Series :=
  pAdd (pAdd (hOp lam (hOp lam f)) (pScale 2 (hOp lam f)))
    (pScale 4 (fOp lam (eOp f)))

/-- Fermat Picard-Fuchs differential operator L_{n, a} = (1 - x^n) d/dx + a x^{n-1}
    on the affine Fermat curve x^n + y^n = 1. -/
def fermatOp (n : Nat) (a : Int) (f : Series) : Series :=
  pAdd (pSub (dOp f) (xPowMul n (dOp f))) (pScale a (xPowMul (n - 1) f))

/-- Powers (1 - x^n)^k in Z[x]. -/
def oneMinusXPow (n : Nat) : Nat → Series
  | 0 => unitSeries
  | k + 1 => pSub (oneMinusXPow n k) (xPowMul n (oneMinusXPow n k))

/-- Integer exponentiation x^n. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * intPow x n

/-- Constructing D-modules over smooth projective varieties and Fermat curves:
    (1) Weyl algebra commutation [d/dx, x] = 1 and Leibniz rule
        d/dx(x^n f) = n x^{n-1} f + x^n d/dx(f) for all n >= 1 and f in Z[[x]];
    (2) Beilinson-Bernstein twisted differential operators on P^1: for every twist lam in Z,
        (eOp, hOp lam, fOp lam) satisfy the sl_2 commutation relations
        [h, e] = 2e, [h, f] = -2f, [e, f] = h, the Casimir operator acts as the exact
        scalar lam * (lam + 2), and for every lam in N all three operators preserve the
        finite-dimensional space of global sections Gamma(P^1, O(lam)) (deg <= lam);
    (3) Fermat curve X_n = V(x^n + y^n - z^n) subset P^2: smoothness for all n >= 1
        (vanishing of the Jacobian (n x^{n-1}, n y^{n-1}, -n z^{n-1}) forces x = y = z = 0),
        Euler homogeneity and Koszul logarithmic tangent derivations annihilating F_n,
        and exact flat-section annihilation L_{n, k*n}((1 - x^n)^k) = 0 for all n >= 1, k in N. -/
theorem main :
    ((∀ f : Series, commOp dOp xMul f = f) ∧
      (∀ (n : Nat) (f : Series), 1 ≤ n →
        dOp (xPowMul n f) = pAdd (pScale (n : Int) (xPowMul (n - 1) f)) (xPowMul n (dOp f)))) ∧
    ((∀ (lam : Int) (f : Series), commOp (hOp lam) eOp f = pScale 2 (eOp f)) ∧
      (∀ (lam : Int) (f : Series), commOp (hOp lam) (fOp lam) f = pScale (-2) (fOp lam f)) ∧
      (∀ (lam : Int) (f : Series), commOp eOp (fOp lam) f = hOp lam f) ∧
      (∀ (lam : Int) (f : Series), casimirOp lam f = pScale (lam * (lam + 2)) f) ∧
      (∀ (lam : Nat) (f : Series), (∀ k, lam < k → f k = 0) →
        (∀ k, lam < k → eOp f k = 0) ∧
        (∀ k, lam < k → hOp (lam : Int) f k = 0) ∧
        (∀ k, lam < k → fOp (lam : Int) f k = 0))) ∧
    ((∀ (n : Nat) (x y z : Int), 1 ≤ n →
        (n : Int) * intPow x (n - 1) = 0 →
        (n : Int) * intPow y (n - 1) = 0 →
        -((n : Int) * intPow z (n - 1)) = 0 →
        x = 0 ∧ y = 0 ∧ z = 0) ∧
      (∀ (n : Nat) (x y z : Int), 1 ≤ n →
        x * ((n : Int) * intPow x (n - 1)) +
        y * ((n : Int) * intPow y (n - 1)) +
        z * (-((n : Int) * intPow z (n - 1))) =
        (n : Int) * (intPow x n + intPow y n - intPow z n)) ∧
      (∀ (n : Nat) (x y z : Int),
        intPow y (n - 1) * ((n : Int) * intPow x (n - 1)) -
        intPow x (n - 1) * ((n : Int) * intPow y (n - 1)) = 0 ∧
        intPow z (n - 1) * ((n : Int) * intPow x (n - 1)) +
        intPow x (n - 1) * (-((n : Int) * intPow z (n - 1))) = 0 ∧
        intPow z (n - 1) * ((n : Int) * intPow y (n - 1)) +
        intPow y (n - 1) * (-((n : Int) * intPow z (n - 1))) = 0) ∧
      (∀ (n k : Nat), 1 ≤ n →
        fermatOp n ((k * n : Nat) : Int) (oneMinusXPow n k) = zeroSeries)) := by
  sorry

end OMA.S_mo_245014
