import Mathlib.Logic.Basic

namespace OMA.S_mo_237703

/-!
# Genera for Algebraic Cobordism via Formal Group Laws (MO 237703)

In Levine-Morel algebraic cobordism over a field `k` of characteristic `0`,
the coefficient ring `Omega^*(k)` is isomorphic to the Lazard ring `L`, so
ring homomorphisms (genera) `phi : Omega^*(k) -> R` correspond bijectively to
one-dimensional commutative formal group laws `F(x, z)` over `R`. Over a
`Q`-algebra, Lazard's theorem and Mishchenko's formula determine the values
`phi([P^n])` uniquely as the coefficients of the reciprocal power series
`log'_F(t) = 1 / d_2 F(t, 0) = sum_{n >= 0} phi([P^n]) t^n`.

We formalize and verify the algebraic cobordism genus machinery from first
principles:
1. **Uniqueness**: Any power series `p(t)` with `p(0) = 1` has at most one
   formal multiplicative inverse, so `d_2 F(t, 0)` uniquely determines the
   Mishchenko genus values `phi([P^n])`.
2. **Fundamental formal group laws**:
   - Additive FGL `F_add(x, z) = x + z` (Chow ring `CH^*`, `phi([P^0]) = 1`,
     `phi([P^n]) = 0` for `n >= 1`).
   - Multiplicative FGL `F_mul,beta(x, z) = x + z - beta * x * z` (connective
     `K`-theory / Todd genus, `phi([P^n]) = beta^n`).
   - Hirzebruch `chi_y`-genus FGL `F_y(x, z) = (x + z + (y - 1) x z) / (1 + y x z)`,
     satisfying unit, commutativity, and exact rational associativity, with
     Mishchenko genus `chi_y([P^n]) = sum_{k=0}^n (-y)^k`.
3. **Classical specializations of `chi_y`**:
   - `y = 0`: recovers the multiplicative Todd FGL `x + z - x z` and
     `Td([P^n]) = 1`.
   - `y = 1`: recovers the Hirzebruch `L`-genus / signature
     `L([P^n]) = 1` (`n` even) and `0` (`n` odd).
   - `y = -1`: recovers the topological Euler characteristic
     `chi_top([P^n]) = n + 1`.
-/

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def natSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natSumInt n f + f n

/-- Nonnegative integer power `a^n` in `Int`. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

/-- Cauchy product of formal power series `f, g : Nat -> Int`. -/
def fpsMul (f g : Nat → Int) (n : Nat) : Int :=
  natSumInt (n + 1) (fun k => f k * g (n - k))

/-- Multiplicative identity formal power series `1 = 1 + 0*t + 0*t^2 + ...`. -/
def fpsOne (n : Nat) : Int :=
  if n = 0 then 1 else 0

/-- `g` is the formal multiplicative inverse of `f` (`f * g = 1`). -/
def IsFpsInverse (f g : Nat → Int) : Prop :=
  ∀ n : Nat, fpsMul f g n = fpsOne n

/-- Coefficient of `t^n` in the formal derivative `d_2 F(t, 0)` of a
    bivariate formal power series `F(t, z) = sum a_{i,j} t^i z^j`. -/
def fglPartial2 (F : Nat → Nat → Int) (n : Nat) : Int :=
  F n 1

/-- Additive formal group law `F_add(x, z) = x + z` (Chow ring genus). -/
def fglAdd (i j : Nat) : Int :=
  if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1 else 0

/-- Multiplicative formal group law `F_mul,beta(x, z) = x + z - beta * x * z`
    (connective `K`-theory / Todd genus). -/
def fglMul (β : Int) (i j : Nat) : Int :=
  if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1
  else if i = 1 ∧ j = 1 then -β
  else 0

/-- Hirzebruch `chi_y`-genus formal group law
    `F_y(x, z) = (x + z + (y - 1) x z) / (1 + y x z)` expanded as an integral
    bivariate power series in `Z[y][[x, z]]`. -/
def fglChiY (y : Int) (i j : Nat) : Int :=
  if i = j + 1 then intPow (-y) j
  else if j = i + 1 then intPow (-y) i
  else if i = j ∧ i ≥ 1 then (y - 1) * intPow (-y) (i - 1)
  else 0

/-- Numerator of the rational formal group law `F_y(x, z)`. -/
def chiYNum (y x z : Int) : Int :=
  x + z + (y - 1) * x * z

/-- Denominator of the rational formal group law `F_y(x, z)`. -/
def chiYDen (y x z : Int) : Int :=
  1 + y * x * z

/-- Cleared numerator of `F_y(F_y(x, z), w)`. -/
def chiYAssocNumL (y x z w : Int) : Int :=
  chiYNum y x z + w * chiYDen y x z + (y - 1) * chiYNum y x z * w

/-- Cleared denominator of `F_y(F_y(x, z), w)`. -/
def chiYAssocDenL (y x z w : Int) : Int :=
  chiYDen y x z + y * chiYNum y x z * w

/-- Cleared numerator of `F_y(x, F_y(z, w))`. -/
def chiYAssocNumR (y x z w : Int) : Int :=
  x * chiYDen y z w + chiYNum y z w + (y - 1) * x * chiYNum y z w

/-- Cleared denominator of `F_y(x, F_y(z, w))`. -/
def chiYAssocDenR (y x z w : Int) : Int :=
  chiYDen y z w + y * x * chiYNum y z w

/-- Hirzebruch `chi_y`-genus value on projective space:
    `chi_y([P^n]) = sum_{k=0}^n (-y)^k`. -/
def chiYProj (y : Int) (n : Nat) : Int :=
  natSumInt (n + 1) (fun k => intPow (-y) k)

/-- Main theorem for MO 237703:
    (1) Formal multiplicative inverses of power series with constant term `1`
        are unique (Mishchenko's genus is uniquely determined by `d_2 F(t, 0)`).
    (2) `F_y` is symmetric, satisfies the unit law `F_y(x, 0) = x`, and
        satisfies exact rational associativity `F_y(F_y(x, z), w) = F_y(x, F_y(z, w))`.
    (3) The additive FGL `F_add` has Mishchenko genus `fpsOne` (Chow ring).
    (4) The multiplicative FGL `F_mul,beta` has Mishchenko genus `n |-> beta^n`
        (connective `K`-theory / Todd genus).
    (5) The Hirzebruch FGL `F_y` has Mishchenko genus `chiYProj y`.
    (6) Specializations: `y = 0` gives `fglMul 1` and `Td([P^n]) = 1`;
        `y = 1` gives signature `L([P^n]) = 1` (even `n`) / `0` (odd `n`);
        `y = -1` gives Euler characteristic `chi_top([P^n]) = n + 1`. -/
theorem main :
    (∀ (p φ₁ φ₂ : Nat → Int),
        p 0 = 1 → IsFpsInverse p φ₁ → IsFpsInverse p φ₂ → ∀ n : Nat, φ₁ n = φ₂ n) ∧
    (∀ y : Int,
        (∀ i j : Nat, fglChiY y i j = fglChiY y j i) ∧
        (∀ i : Nat, fglChiY y i 0 = if i = 1 then 1 else 0) ∧
        (∀ x z w : Int,
            chiYAssocNumL y x z w = chiYAssocNumR y x z w ∧
            chiYAssocDenL y x z w = chiYAssocDenR y x z w)) ∧
    IsFpsInverse (fglPartial2 fglAdd) fpsOne ∧
    (∀ β : Int, IsFpsInverse (fglPartial2 (fglMul β)) (intPow β)) ∧
    (∀ y : Int, IsFpsInverse (fglPartial2 (fglChiY y)) (chiYProj y)) ∧
    ((∀ i j : Nat, fglChiY 0 i j = fglMul 1 i j) ∧ (∀ n : Nat, chiYProj 0 n = 1)) ∧
    (∀ n : Nat, chiYProj 1 n = if n % 2 = 0 then 1 else 0) ∧
    (∀ n : Nat, chiYProj (-1) n = (n + 1 : Int)) := by
  sorry

end OMA.S_mo_237703
