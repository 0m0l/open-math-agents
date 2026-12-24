import Mathlib

/-!
# Antidiagonal blocks of the Atkin operator on Drinfeld cusp forms of level t

Source: https://arxiv.org/abs/1812.02032 (Andrea Bandini, Maria Valentino, On the structure and
slopes of Drinfeld cusp forms, Theorem 5.5, with the entries of the matrix M(j,n,q) given by
the displayed formula for m_{a,b} in Section 3.1, Matrices associated to C_j)

> Let n ∈ ℕ and 0 ≤ j ≤ q-2. Then, for all n ≤ j+1, the matrix M = M(j,n,q) is antidiagonal.

where, for the block C_j of dimension n (weight k = 2j+2+(n-1)(q-1)), the coefficient matrix
M of the action of the Atkin operator U_t has the entries (1 ≤ a, b ≤ n)

> m_{a,b} = -[ binom(j+(n-a)(q-1), j+(n-b)(q-1)) + (-1)^{j+1} binom(j+(n-a)(q-1), j+(b-1)(q-1)) ]
> if a ≠ b, and m_{a,a} = (-1)^j binom(j+(n-a)(q-1), j+(a-1)(q-1)).

What is stated: the matrix M(j,n,q), with entries in characteristic p, is antidiagonal for
n ≤ j+1, together with the value (-1)^j of its antidiagonal entries, which the proof in the
paper also establishes (and which is used in the proof of its Theorem 5.8: M is (-1)^j times
the antidiagonal permutation matrix). So the statement is that M equals the matrix whose
entry (a,b) is (-1)^j if a+b = n+1 and 0 otherwise. This is exactly the theorem of the paper
(slightly strengthened by the explicit antidiagonal values); nothing is specialised.

Conventions: q = p^r with p prime and r ≥ 1. The binomial coefficients are natural numbers
(`Nat.choose`) and the entries of M are their images in the prime field `ZMod p`, which is
the subfield of the characteristic-p field C_∞ in which these coefficients live. Rows and
columns are indexed by `Fin n`; the Lean index `a : Fin n` is the paper's row a+1, so the
paper's n-a becomes `n - (a + 1)` and the paper's a-1 becomes `a`. The antidiagonal condition
a+b = n+1 of the paper reads `a + b + 1 = n` for the Lean indices.
-/

namespace OMA.S_arxiv_1812_02032

/-- The coefficient matrix M(j,n,q) of the paper for q = p ^ r, with entries in `ZMod p`;
the Lean row `a` is the paper's row `a + 1`. -/
def M (p r j n : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun a b =>
    if a = b then
      (-1) ^ j * ((j + (n - (a + 1)) * (p ^ r - 1)).choose (j + a * (p ^ r - 1)) : ZMod p)
    else
      -(((j + (n - (a + 1)) * (p ^ r - 1)).choose (j + (n - (b + 1)) * (p ^ r - 1)) : ZMod p) +
        (-1) ^ (j + 1) * ((j + (n - (a + 1)) * (p ^ r - 1)).choose (j + b * (p ^ r - 1)) : ZMod p))

theorem main : ∀ p r j n : ℕ, p.Prime → 1 ≤ r → j ≤ p ^ r - 2 → n ≤ j + 1 →
    M p r j n = Matrix.of fun (a b : Fin n) => if (a : ℕ) + b + 1 = n then (-1) ^ j else 0 := by
  sorry

end OMA.S_arxiv_1812_02032
