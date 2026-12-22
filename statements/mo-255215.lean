import Mathlib

/-!
# A $q-$binomial identity related to $q-$Narayana polynomials of type B

Source: https://mathoverflow.net/questions/255215
Credit: @V-Moscarda

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## Translation notes (for the reviewer)

Two deviations from the literal source text, both forced for the stated identity to be true:

1. The source writes $R_n(x,t,q)=\sum_{k=0}^n (-1)^k q^{\binom k 2}\binom nk_q c(n,k,t)\,x^{n-2k}$.
   With exponent $n-2k$ the claimed identity already fails at $n=1$ (numerically, e.g. $x=2,t=3,q=5$
   gives $x - (1+qt)/x + (1+qt)c(0,0,t) \ne x$ for any constant $c(0,0,t)$), and $R_n$ would not be a
   polynomial in $x$, contradicting the source's own corollary about the moment functional $L$.
   With exponent $n-k$ the identity holds in exhaustive numerical tests (random rationals, $n \le 9$),
   and the source's moment claim $L(x^n)=\sum_j q^{j^2}\binom nj_q^2 t^j$ then follows from the
   identity by applying $L$ (since that sum is exactly $D_{n,0}(t,q)$). We therefore state the
   identity with exponent $n-k$.
2. The source defines $c(n,n,t)=1+q^n t^n$, which at $n=k=0$ gives $c(0,0,t)=2$ and breaks the
   identity at $n=0$ (and via the $k=0$ term at every $n$). The moment corollary likewise needs
   $R_0 = c(0,0,t) = 1$. We set $c(0,0,t)=1$ and keep $c(n,n,t)=1+q^n t^n$ for $n>0$.
-/

namespace OMA.S_mo_255215

open Finset BigOperators

/-- The $q$-binomial coefficient ${n \brack k}$, in the Mahonian form: the generating polynomial
of the inversion number over the $k$-element subsets of $\{0, \dots, n-1\}$. -/
noncomputable def qbinom (n k : ℕ) : Polynomial ℤ :=
  ∑ S ∈ (Finset.powersetCard k (Finset.range n)),
    Polynomial.monomial (S.sum id - k * (k - 1) / 2) 1

/-- Evaluation of ${n \brack k}$ at $q$. -/
noncomputable def qbinomAt (n k : ℕ) (q : ℝ) : ℝ := (qbinom n k).eval₂ (algebraMap ℤ ℝ) q

/-- $c(n,k,t)$ from the source: the quoted sum for $k<n$, and $c(n,n,t)=1+q^n t^n$ for $n>0$
(with $c(0,0,t)=1$, see translation note 2). -/
noncomputable def c (n k : ℕ) (t q : ℝ) : ℝ :=
  if _h : k < n then
      ∑ j ∈ Finset.range (k + 1),
        qbinomAt k j q * q ^ ((n + 1 - k) * j) *
          (qbinomAt (n + j - k - 1) j q / qbinomAt (n - 1) j q) * t ^ j
    else if _h0 : n = 0 then
      1
    else
      1 + q ^ n * t ^ n

/-- $D_{n,k}(t,q)=\sum_{j=0}^{n-k} q^{j^2+kj}{n\brack j}{n\brack k+j}t^j$. -/
noncomputable def D (n k : ℕ) (t q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n - k + 1),
    q ^ (j ^ 2 + k * j) * qbinomAt n j q * qbinomAt n (k + j) q * t ^ j

/-- $R_n(x,t,q)=\sum_{k=0}^n (-1)^k q^{\binom k 2}{n\brack k}c(n,k,t)x^{n-k}$
(exponent $n-k$, see translation note 1). -/
noncomputable def R (n : ℕ) (x t q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * qbinomAt n k q * c n k t q * x ^ (n - k)

/-- The identity suggested by computations in the source:
$\sum_{k=0}^n D_{n,k}(t,q)\,R_k(x,t,q)=x^n$. -/
theorem main : ∀ (n : ℕ) (x t q : ℝ), 0 < q →
    ∑ k ∈ Finset.range (n + 1), D n k t q * R k x t q = x ^ n := by
  sorry

end OMA.S_mo_255215
