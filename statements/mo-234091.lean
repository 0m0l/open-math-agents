import Mathlib

/-!
# Finite-dimensional representations of DAHA of rank 1

Source: https://mathoverflow.net/questions/234091

The post asks whether one can write t = q^k with k = -n/2 + log_q(-1)
when t = -q^(-n/2), and whether this specialization gives
T(e_{-n}) = t^(1/2) e_{-n} and s(e_{-n}) = e_{-n}.

For the first question, L is a fixed nonzero logarithm of q. The
square root q^(1/2) is then exp(L/2). For the second question, r
and a denote the chosen square roots of q and t. We work in the
complex Laurent polynomial representation of type A1. Its action is
T f = a s f + (a - a⁻¹)(s f - f)/(X² - 1), Y = π T, with s
substituting X⁻¹ and π substituting r X⁻¹. See section 5.3 of
https://arxiv.org/abs/math/0404307.

A Laurent polynomial is its finitely supported coefficient function.
The order 0, 1, -1, 2, -2, ... means a monic e_{-n} can have all
exponents from -n to n. Its Y-eigenvalue is r^n a. The action formula
for T is expressed after clearing X² - 1, which is nonzero in the
Laurent polynomial ring. The claim concerns the monic polynomial
in the question before passing to a finite-dimensional quotient.
-/

namespace OMA.S_mo_234091

/-- The coefficient equation for g = T f after multiplication by X² - 1. -/
def HeckeAction (a : ℂ) (f : ℤ →₀ ℂ) (g : ℤ → ℂ) : Prop :=
  ∀ j : ℤ, g (j - 2) - g j =
    a * (f (2 - j) - f (-j)) + (a - a⁻¹) * (f (-j) - f j)

/-- The monic nonsymmetric polynomial with index -n. As π is an involution,
the eigenvalue equation for Y = π T gives T f = (r^n a) π f. -/
def IsNegativeE (n : ℕ) (r a : ℂ) (f : ℤ →₀ ℂ) : Prop :=
  f (-(n : ℤ)) = 1 ∧
    (∀ j : ℤ, (n : ℤ) < |j| → f j = 0) ∧
    HeckeAction a f (fun j => (r ^ n * a) * r ^ (-j) * f (-j))

theorem main :
    (∀ (L : ℂ) (n : ℕ), L ≠ 0 → 0 < n →
      Complex.exp ((-(n : ℂ) / 2 + Complex.log (-1) / L) * L) =
        -((Complex.exp (L / 2) ^ n)⁻¹)) ∧
    (∀ (n : ℕ) (r a : ℂ), 0 < n → r ≠ 0 →
      (∀ m : ℕ, 0 < m → r ^ m ≠ 1) → a ^ 2 = -((r ^ n)⁻¹) →
      ∀ f : ℤ →₀ ℂ, IsNegativeE n r a f →
        HeckeAction a f (fun j => a * f j) ∧ (∀ j : ℤ, f (-j) = f j)) := by
  sorry

end OMA.S_mo_234091
