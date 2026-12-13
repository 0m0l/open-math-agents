import Mathlib

/-!
# Bezout theorem and real solutions
Source: https://mathoverflow.net/questions/416273

QUESTION (in your own words): Consider the real system
  w^4 v^4 + F_1(w, v) = 0,  w^4 v^4 + F_2(w, v) = 0,
where F_1, F_2 are real polynomials of degree 6 (the degree is given in the asker's comment). Both
equations have degree 8, so the Bezout bound for a finite solution set is N = 8 * 8 = 64. If the
system is known to have N + 1 = 65 real solutions, does it follow that there is a real interval of
solutions (a real one-dimensional piece of the solution set), or could the excess only come from a
complex curve of solutions without real points?

ANSWER: Yes. As soon as the system has more than 64 distinct real solutions, its real solution set
contains an arc: an injective continuous image of an open interval of the real line.

HOW THE LEAN STATEMENT ENCODES IT: `F₁ F₂ : MvPolynomial (Fin 2) ℝ` are the two real polynomials of
total degree 6 in the variables `X 0 = w` and `X 1 = v`; `equation F` is `w^4 v^4 + F`;
`Solutions F₁ F₂ ⊆ ℝ × ℝ` is the set of real common zeros `(w, v)`. The hypothesis is a finite set
`S` of real solutions with more than 64 elements. The conclusion is an open interval `(a, b)` with
`a < b` and a map `γ` that is continuous and injective on `(a, b)` and sends `(a, b)` into the
real solution set, i.e. a real interval of solutions.

Remark: the bound used is the general fact that two nonzero real polynomials in two variables of
total degrees `m` and `n` whose common real zero set contains no such arc have at most `m * n`
common real zeros. The ingredient for coprime polynomials is the classical intersection bound for
plane curves without common component (A. Chambert-Loir, commutative algebra notes, Theorem 2.6.4).
-/

namespace OMA.S_mo_416273

/-- The left-hand side `w ^ 4 * v ^ 4 + F (w, v)` of one equation of the system,
with `w = X 0` and `v = X 1`. -/
noncomputable def equation (F : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 + F

/-- The real solutions `(w, v)` of the system `equation F₁ = 0`, `equation F₂ = 0`. -/
def Solutions (F₁ F₂ : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {z | MvPolynomial.eval ![z.1, z.2] (equation F₁) = 0 ∧
    MvPolynomial.eval ![z.1, z.2] (equation F₂) = 0}

/-- If `F₁, F₂` have total degree 6 and the system has more than `8 * 8 = 64` distinct real
solutions, then the real solution set contains an injective continuous image of an open interval. -/
theorem main :
    ∀ (F₁ F₂ : MvPolynomial (Fin 2) ℝ), F₁.totalDegree = 6 → F₂.totalDegree = 6 →
    ∀ S : Finset (ℝ × ℝ), (∀ z ∈ S, z ∈ Solutions F₁ F₂) → 64 < S.card →
      ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
        Set.MapsTo γ (Set.Ioo a b) (Solutions F₁ F₂) := by
  sorry

end OMA.S_mo_416273
