import Mathlib

/-!
# A Borel-type formula for the second moment of Minkowski's question mark function

Source: https://arxiv.org/abs/0912.1039 (Conjecture 1, Section 1; G. Alkauskas, Semi-regular
continued fractions and an exact formula for the moments of the Minkowski question mark function,
Ramanujan J. 25 (2011) 359-367)

The Minkowski question mark function is defined by
  ?([0, a₁, a₂, a₃, ...]) = 2^(1-a₁) - 2^(1-(a₁+a₂)) + 2^(1-(a₁+a₂+a₃)) - ...,  x ∈ [0,1],
where x = [0, a₁, a₂, ...] is the regular continued fraction of x (a rational x has two
expansions; both give the same value). For an integer L ≥ 0 the moments are
m_L = ∫₀¹ x^L d?(x).

Conjecture 1. Define the rational functions Q_n(z), n ≥ 0 (with rational coefficients, which
are p-adic integers for p ≠ 2), by Q₀(z) = -1/(2z) and recurrently by
  Q_n(z) = (1/2) ∑_{j=0}^{n-1} (1/j!) · Q_{n-j-1}^{(j)}(-1) · (z^j - 1/z^(j+2)),
where Q_m^{(j)}(-1) is the j-th derivative of Q_m at z = -1. Then
Λ(t) = ∑_{n=0}^∞ Q_n'(-1) t^n / n! is an entire function and m₂ = ∫₀^∞ Λ(t) e^(-t) dt.

(The paper adds that the sequence Q_n'(-1), n ≥ 0, begins
1/2, -1/2, 1, -5/2, 25/4, -16, 43, -971/8, 1417/4, ...; the definitions below reproduce these
values.)

Conventions:
- The conjecture is stated in its positive form, as the paper asserts it: Λ is entire and the
  integral equals m₂.
- `questionMark x` is ⌊x⌋ + ∑_{k ≥ 0} (-1)^k 2^(1-(a₁+...+a_{k+1})), where the digits a₁, a₂, ...
  after the integer part come from Mathlib's regular continued fraction `GenContFract.of x`:
  `(GenContFract.of x).partDens.get? i = some a_{i+1}` (`cfDigit x i`). The term k is 0 once the
  expansion has fewer than k + 1 digits, so for rational x the sum is the finite one of Mathlib's
  terminating expansion; for irrational x it converges absolutely (aᵢ ≥ 1) and is written as a
  `tsum`. On [0,1) the integer part is 0 and this is exactly the source formula; at x = 1
  Mathlib's expansion is [1;] and the value is 1 = ?([0, 1]). Values outside [0,1] are not used.
- m₂ = ∫₀¹ x² d?(x) is encoded by integration by parts as 2 ∫₀¹ x (1 - ?(x)) dx (an interval
  integral for Lebesgue measure). This holds because ? is continuous and increasing with
  ?(0) = 0 and ?(1) = 1, and it is the identity L! ∫₀¹ x^(L-1) [1 - ?(x)] dx = (L-1)! m_L that
  the paper uses in the proof of its Theorem, at L = 2. (Mathlib's Stieltjes measure
  `StieltjesFunction.measure` would need a proof that ? is monotone inside the definition.)
- `Q n` is the rational function Q_n as a function of a real variable z (at z = 0 Lean gives a
  junk value, as division by zero is 0; this is irrelevant, since only derivatives at z = -1 are
  used and they depend only on values near -1). The j-th derivative Q_m^{(j)}(-1) is
  `iteratedDeriv j (Q m) (-1)` and Q_n'(-1) is `deriv (Q n) (-1)`; real derivatives of a rational
  function with real coefficients agree with complex ones. The recursion is written for index
  n + 1 with j ranging over `Fin (n + 1)`, so Q_{(n+1)-j-1} is `Q (n - j)` (here j ≤ n).
- n and k range over ℕ, which includes 0, as n ≥ 0 in the source.
- Λ is entire is stated as: the defining power series ∑ Q_n'(-1)/n! t^n converges at every
  complex t (`Summable` over ℂ), i.e. its radius of convergence is infinite, so its sum is an
  entire function. For real t, `lam t` is the real sum of the same series.
- ∫₀^∞ Λ(t) e^(-t) dt = m₂ is stated as an improper integral: ∫₀^R Λ(t) e^(-t) dt tends to m₂
  as R → ∞. When Λ(t) e^(-t) is integrable on [0, ∞) this is the same as the Lebesgue integral;
  the improper form also covers a conditionally convergent integral.

Not stated here: the side remarks that the coefficients of Q_n are p-adic integers for p ≠ 2 and
that Q_n'(-1) begins with the values listed above (these are not part of the conjectured claim),
and the analogous question for the higher moments m_L mentioned in arXiv:1609.09842.

Credit: @cenyejinxi
-/

namespace OMA.S_minkowski_question_mark_second_moment_borel_formula

open Filter Topology

/-- The continued fraction digit a_{i+1} of x, from Mathlib's regular continued fraction
`GenContFract.of x = [⌊x⌋; a₁, a₂, ...]`, or 0 if the expansion has fewer than i + 1 digits
after its integer part. -/
noncomputable def cfDigit (x : ℝ) (i : ℕ) : ℝ :=
  ((GenContFract.of x).partDens.get? i).getD 0

/-- The term of index k of the series for ?(x): (-1)^k 2^(1-(a₁+...+a_{k+1})) if the continued
fraction of x has a digit a_{k+1}, and 0 otherwise. -/
noncomputable def qmTerm (x : ℝ) (k : ℕ) : ℝ :=
  match (GenContFract.of x).partDens.get? k with
  | none => 0
  | some _ => (-1 : ℝ) ^ k * (2 : ℝ) ^ (1 - ∑ i ∈ Finset.range (k + 1), cfDigit x i)

/-- Minkowski's question mark function ?(x) (used on [0,1]). -/
noncomputable def questionMark (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + tsum (fun k : ℕ => qmTerm x k)

/-- The second moment m₂ = ∫₀¹ x² d?(x), written after integration by parts as
2 ∫₀¹ x (1 - ?(x)) dx. -/
noncomputable def m2 : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, x * (1 - questionMark x)

/-- The rational functions Q_n of the conjecture, as functions of a real variable z:
Q₀(z) = -1/(2z) and Q_{n+1}(z) = (1/2) ∑_{j=0}^{n} (1/j!) Q_{n-j}^{(j)}(-1) (z^j - 1/z^(j+2)). -/
noncomputable def Q : ℕ → ℝ → ℝ
  | 0 => fun z => -1 / (2 * z)
  | n + 1 => fun z => (1 / 2) * ∑ j : Fin (n + 1),
      (1 / ((j : ℕ).factorial : ℝ)) * iteratedDeriv (j : ℕ) (Q (n - (j : ℕ))) (-1) *
        (z ^ (j : ℕ) - 1 / z ^ ((j : ℕ) + 2))

/-- The n-th coefficient Q_n'(-1)/n! of the power series Λ. -/
noncomputable def lamCoeff (n : ℕ) : ℝ :=
  deriv (Q n) (-1) / (n.factorial : ℝ)

/-- Λ(t) = ∑_{n ≥ 0} Q_n'(-1) t^n / n! for real t. -/
noncomputable def lam (t : ℝ) : ℝ :=
  tsum (fun n : ℕ => lamCoeff n * t ^ n)

theorem main :
    (∀ t : ℂ, Summable (fun n : ℕ => (lamCoeff n : ℂ) * t ^ n)) ∧
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, lam t * Real.exp (-t)) atTop (𝓝 m2) := by
  sorry

end OMA.S_minkowski_question_mark_second_moment_borel_formula
