import Mathlib

/-!
# mo-333959: Polynomial equations parametrized by binary forms

Source: https://mathoverflow.net/questions/333959
Author: Stanley Yao Xiao (2019-06-13)

For the spherical Diophantine equation
  x^r + y^2 = C * z^2   (C ∈ ℤ \ {0}, r ≥ 3)
parametrized by coprime binary forms f, g, h ∈ ℤ[u, v] of minimal Beukers degrees
deg(f) = 2, deg(g) = deg(h) = r, we state the exact relations satisfied by the
homogeneous binary form discriminants Disc(f), Disc(g), and Disc(h):
  1. Disc(f) = q^2 * C for some nonzero rational q (hence Disc(f) ≠ 0 and Disc(f)/C ∈ (ℚ^×)^2);
  2. Disc(g) = (-1)^(r*(r-1)/2 + r - 1) * (r^r / 4^(r-1)) * Disc(f)^(r*(r-1)/2);
  3. Disc(h) = (-1)^(r*(r-1)/2) * (r^r / (4*C)^(r-1)) * Disc(f)^(r*(r-1)/2).
-/

namespace OMA.S_mo_333959

/-- Evaluate a homogeneous binary form of degree `d` given by coefficients `c : Fin (d + 1) → ℂ`,
representing `∑ k, c k * u^(d - k) * v^k`. -/
def evalForm {d : ℕ} (c : Fin (d + 1) → ℂ) (u v : ℂ) : ℂ :=
  ∑ k : Fin (d + 1), c k * u ^ (d - k.1) * v ^ k.1

/-- The dehomogenized univariate polynomial `F(X, 1) = ∑ k, c k * X^(d - k)` over `ℂ`. -/
noncomputable def dehomog {d : ℕ} (c : Fin (d + 1) → ℂ) : Polynomial ℂ :=
  ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ (d - k.1)

/-- The homogeneous binary form discriminant `Disc_d(F)` of a degree-`d` binary form
`F(u, v) = ∑ k, c k * u^(d - k) * v^k` over `ℂ`.
For `F = ∏_{i=1}^d (α_i u + β_i v)`, this equals `∏_{i < j} (α_i β_j - α_j β_i)^2`.
In terms of `P(X) = F(X, 1)` with root multiset `s = P.roots`:
- If `P ≠ 0` and `P.natDegree = d` or `P.natDegree = d - 1`, it equals
  `P.leadingCoeff^(2*d - 2) * (-1)^(P.natDegree*(P.natDegree - 1)/2) * ∏_{r ∈ s} ∏_{r' ∈ s.erase r} (r - r')`;
- Otherwise (double root at infinity, or `F = 0`), it is `0`. -/
noncomputable def binaryDisc (d : ℕ) (c : Fin (d + 1) → ℂ) : ℂ :=
  let P := dehomog c
  if P ≠ 0 ∧ (P.natDegree = d ∨ P.natDegree = d - 1) then
    let s := P.roots
    P.leadingCoeff ^ (2 * d - 2) *
      (-1 : ℂ) ^ (P.natDegree * (P.natDegree - 1) / 2) *
      (s.map (fun r => ((s.erase r).map (fun r' => r - r')).prod)).prod
  else
    0

/-- Cast an integer binary form `Fin (d + 1) → ℤ` to `Fin (d + 1) → ℂ`. -/
def toComplex {d : ℕ} (c : Fin (d + 1) → ℤ) : Fin (d + 1) → ℂ :=
  fun k => (c k : ℂ)

/-- Exact discriminant relations for any coprime binary-form parametrization
`f(u,v)^r + g(u,v)^2 = C * h(u,v)^2` of `x^r + y^2 = C * z^2` (`C ≠ 0`, `r ≥ 3`,
`deg f = 2`, `deg g = deg h = r`). -/
theorem main :
    ∀ (r : ℕ) (C : ℤ) (f : Fin 3 → ℤ) (g h : Fin (r + 1) → ℤ),
      3 ≤ r →
      C ≠ 0 →
      (∀ u v : ℂ, evalForm (toComplex f) u v ^ r + evalForm (toComplex g) u v ^ 2 =
        (C : ℂ) * evalForm (toComplex h) u v ^ 2) →
      (∀ u v : ℂ, evalForm (toComplex g) u v = 0 → evalForm (toComplex h) u v = 0 →
        u = 0 ∧ v = 0) →
      let Df := binaryDisc 2 (toComplex f)
      let Dg := binaryDisc r (toComplex g)
      let Dh := binaryDisc r (toComplex h)
      (∃ q : ℚ, q ≠ 0 ∧ Df = (q : ℂ) ^ 2 * (C : ℂ)) ∧
      Dg = (-1 : ℂ) ^ (r * (r - 1) / 2 + r - 1) *
        ((r : ℂ) ^ r / (4 : ℂ) ^ (r - 1)) * Df ^ (r * (r - 1) / 2) ∧
      Dh = (-1 : ℂ) ^ (r * (r - 1) / 2) *
        ((r : ℂ) ^ r / (4 * (C : ℂ)) ^ (r - 1)) * Df ^ (r * (r - 1) / 2) := by
  sorry

end OMA.S_mo_333959
