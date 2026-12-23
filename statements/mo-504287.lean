import Mathlib

namespace OMA.S_mo_504287

open MeasureTheory

/--
https://mathoverflow.net/questions/504287

The question asks whether the mean-square bound for a nonprincipal character
in Montgomery and Vaughan, Theorem 18.13, which bounds the integral of the
squared twisted prime sum over a short interval centred at zero by a constant
times delta x (up to logarithms), stays true for intervals of the same length
with an arbitrary centre. The estimate is written with the fourth power of
the logarithm of q x, so that only the shift is in question.

The question quotes the theorem without its range of delta, and that range
was not checked against the book here. The statement asks for the shifted
bound only for 1/x at most delta at most 1/2, so the negative answer does not
rest on intervals shorter than 1/x: the disproof uses delta equal to 1/x,
where the asserted bound is only a constant times the fourth power of the
logarithm while the integral near centre 1/4 grows almost linearly in x. Mathlib supplies the
Dirichlet characters and the von Mangoldt function. The strict sum cutoff is
represented by the natural ceiling, including the zero term with weight zero.
The interval can be closed because its endpoints have Lebesgue measure zero. A
positive constant encodes the implied constant. The question is set under
GRH, which is left out of the statement: the failure shown for the disproof is
an explicit, unconditional inequality for the character modulo 4 and centre
1/4, so the shifted bound fails whether or not GRH holds. The same argument
shows that no fixed power of the logarithm would rescue the shifted bound, since
for delta near 1/x the integral near centre 1/4 is of size at least x divided by log x.

Not answered on MathOverflow: the page has no answer, and its comments only
add the nonprincipal hypothesis and point to a related lemma.
Credit: @mjkang-estrella
-/
noncomputable def twistedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x β : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌈x⌉₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
      Complex.exp ((2 * Real.pi * (n : ℝ) * β : ℝ) * Complex.I)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ x : ℝ, 2 ≤ x → ∀ b δ : ℝ, 1 / x ≤ δ → δ ≤ 1 / 2 →
        (∫ β in Set.Icc (b - δ) (b + δ), ‖twistedSum χ x β‖ ^ 2) ≤
          C * δ * x * (Real.log (q * x)) ^ 4 := by
  sorry

end OMA.S_mo_504287
