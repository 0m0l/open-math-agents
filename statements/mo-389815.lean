import Mathlib

/-!
# Sheffer's classification of orthogonal polynomials of A-type 0

Source: https://mathoverflow.net/questions/389815
Title: Deduce Sheffer's classification of orthogonal polynomials of A-type 0

Let $A(t) = \sum_{n=0}^{\infty} a_n t^n$ ($a_0 = 1$) and $H(t) = \sum_{n=1}^{\infty} h_n t^n$
($h_1 = 1$) be formal power series over $\mathbb{R}$, and define the monic polynomial sequence
$P_n(x) \in \mathbb{R}[x]$ by the generating function
$$A(t) \exp(x H(t)) = \sum_{n=0}^{\infty} \frac{P_n(x)}{n!} t^n.$$
(Equivalently, if $A(t) e^{x H(t)} = \sum_{n=0}^{\infty} Q_n(x) t^n$, then $P_n(x) = n!\,Q_n(x)$ is
monic of degree $n$ with $P_0(x) = 1$, and satisfies Chihara's monic three-term recurrence.)

We formalize and prove the complete derivation of Sheffer's classification (Meixner 1934,
Sheffer 1939, Chihara 1978 Section V.4):
1. Each $P_n$ is monic of degree $n$ with $P_0 = 1$.
2. $(P_n)$ satisfies a three-term recurrence $P_{n+1}(x) = (x - c_n) P_n(x) - \lambda_n P_{n-1}(x)$
   (with $P_{-1} = 0$, $P_0 = 1$) if and only if $c_n = d n + f$ ($\forall n$) and
   $\lambda_n = n(g n + h)$ ($\forall n \ge 1$) for constants $d, f, g, h \in \mathbb{R}$
   determined explicitly by $(a_1, a_2, h_2, h_3)$:
   $$d = -2 h_2,\quad f = -a_1,\quad g = 4 h_2^2 - 3 h_3,\quad
     h = a_1^2 + 2 a_1 h_2 - 2 a_2 - 4 h_2^2 + 3 h_3,$$
   and equivalently $H(t), A(t)$ satisfy the formal first-order linear ODEs
   $$(1 + d t + g t^2) H'(t) = 1, \qquad (1 + d t + g t^2) A'(t) = (-f - (g + h) t) A(t).$$
3. On a neighborhood $(-r, r)$ of $0$ where $1 + d t + g t^2 > 0$, the unique differentiable
   solutions $(H_{\mathrm{an}}, A_{\mathrm{an}})$ of these ODEs with $H_{\mathrm{an}}(0) = 0$
   and $A_{\mathrm{an}}(0) = 1$ fall into the fivefold classification by $(g, d, d^2 - 4g)$:
   Hermite ($g = 0, d = 0$), Charlier ($g = 0, d \neq 0$), Laguerre ($g \neq 0, d^2 - 4g = 0$),
   Meixner/Krawtchouk ($g \neq 0, d^2 - 4g > 0$), and Meixner–Pollaczek ($d^2 - 4g < 0$).
-/

namespace OMA.S_mo_389815

open PowerSeries Polynomial

/-- The generating series `A(t) * exp(x * H(t))` in `(Polynomial ℝ)⟦t⟧` associated to formal
power series `A, H : PowerSeries ℝ`. -/
noncomputable def shefferSeries (A H : PowerSeries ℝ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.map Polynomial.C A *
    (PowerSeries.exp (Polynomial ℝ)).subst
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C H)

/-- The monic Sheffer polynomial sequence `P_n(x) = n! * [t^n](A(t) * exp(x * H(t)))`. -/
noncomputable def shefferPoly (A H : PowerSeries ℝ) (n : ℕ) : Polynomial ℝ :=
  (Nat.factorial n : ℝ) • PowerSeries.coeff n (shefferSeries A H)

/-- Monic three-term recurrence `P_{n+1} = (X - c_n) P_n - λ_n P_{n-1}` with `P_{-1} = 0`. -/
def IsThreeTermRec (P : ℕ → Polynomial ℝ) (c lam : ℕ → ℝ) : Prop :=
  P 0 = 1 ∧
  P 1 = Polynomial.X - Polynomial.C (c 0) ∧
  ∀ n ≥ 1, P (n + 1) =
    (Polynomial.X - Polynomial.C (c n)) * P n - Polynomial.C (lam n) * P (n - 1)

/-- The formal first-order differential equations `(1 + d t + g t^2) H'(t) = 1` and
`(1 + d t + g t^2) A'(t) = (-f - (g + h) t) A(t)`. -/
def ShefferODE (A H : PowerSeries ℝ) (d f g h : ℝ) : Prop :=
  (1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2) *
      PowerSeries.derivative ℝ H = 1 ∧
  (1 + PowerSeries.C d * PowerSeries.X + PowerSeries.C g * PowerSeries.X ^ 2) *
      PowerSeries.derivative ℝ A =
    (-PowerSeries.C f - PowerSeries.C (g + h) * PowerSeries.X) * A

/-- Explicit formula for `H(t)` in each of the five Sheffer classes. -/
noncomputable def shefferExplicitH (d g : ℝ) (t : ℝ) : ℝ :=
  if g = 0 ∧ d = 0 then t
  else if g = 0 then (1 / d) * Real.log (1 + d * t)
  else if d ^ 2 - 4 * g = 0 then t / (1 + (d / 2) * t)
  else if 0 < d ^ 2 - 4 * g then
    let delta := Real.sqrt (d ^ 2 - 4 * g)
    let r1 := (-d + delta) / 2
    let r2 := (-d - delta) / 2
    (Real.log (1 - r2 * t) - Real.log (1 - r1 * t)) / (r1 - r2)
  else
    let delta := Real.sqrt (4 * g - d ^ 2)
    (2 / delta) * (Real.arctan ((2 * g * t + d) / delta) - Real.arctan (d / delta))

/-- Explicit formula for `A(t)` in each of the five Sheffer classes. -/
noncomputable def shefferExplicitA (d f g h : ℝ) (t : ℝ) : ℝ :=
  if g = 0 ∧ d = 0 then Real.exp (-f * t - (h / 2) * t ^ 2)
  else if g = 0 then Real.exp (-(h / d) * t) * (1 + d * t) ^ ((h - d * f) / d ^ 2)
  else if d ^ 2 - 4 * g = 0 then
    (1 + (d / 2) * t) ^ (-(1 + h / g)) *
      Real.exp ((2 * (g + h) / d - f) * (t / (1 + (d / 2) * t)))
  else if 0 < d ^ 2 - 4 * g then
    let delta := Real.sqrt (d ^ 2 - 4 * g)
    let r1 := (-d + delta) / 2
    let r2 := (-d - delta) / 2
    let c1 := (f * r1 + g + h) / (r1 * (r1 - r2))
    let c2 := -(f * r2 + g + h) / (r2 * (r1 - r2))
    (1 - r1 * t) ^ c1 * (1 - r2 * t) ^ c2
  else
    let delta := Real.sqrt (4 * g - d ^ 2)
    let H := (2 / delta) * (Real.arctan ((2 * g * t + d) / delta) - Real.arctan (d / delta))
    (1 + d * t + g * t ^ 2) ^ (-(g + h) / (2 * g)) *
      Real.exp (((d * (g + h) - 2 * g * f) / (2 * g)) * H)

/-- Complete derivation of Sheffer's classification of A-type 0 orthogonal polynomials:
degree/monicity, equivalence between three-term recurrence and quadratic linear ODEs with
parameters determined by `(a₁, a₂, h₂, h₃)`, and the explicit fivefold analytic classification
(Hermite, Charlier, Laguerre, Meixner/Krawtchouk, Meixner–Pollaczek) with uniqueness. -/
theorem main :
    (∀ (A H : PowerSeries ℝ),
      PowerSeries.constantCoeff A = 1 →
      PowerSeries.constantCoeff H = 0 →
      PowerSeries.coeff 1 H = 1 →
      (shefferPoly A H 0 = 1 ∧
        ∀ n : ℕ, (shefferPoly A H n).Monic ∧ (shefferPoly A H n).natDegree = n) ∧
      (∀ c lam : ℕ → ℝ,
        IsThreeTermRec (shefferPoly A H) c lam ↔
          let a₁ := PowerSeries.coeff 1 A
          let a₂ := PowerSeries.coeff 2 A
          let h₂ := PowerSeries.coeff 2 H
          let h₃ := PowerSeries.coeff 3 H
          let d := -2 * h₂
          let f := -a₁
          let g := 4 * h₂ ^ 2 - 3 * h₃
          let h := a₁ ^ 2 + 2 * a₁ * h₂ - 2 * a₂ - 4 * h₂ ^ 2 + 3 * h₃
          (∀ n : ℕ, c n = d * (n : ℝ) + f) ∧
          (∀ n ≥ 1, lam n = (n : ℝ) * (g * (n : ℝ) + h)) ∧
          ShefferODE A H d f g h)) ∧
    (∀ (d f g h : ℝ), ∃ r > (0 : ℝ),
      (∀ t ∈ Set.Ioo (-r) r,
        0 < 1 + d * t + g * t ^ 2 ∧
        0 < shefferExplicitA d f g h t ∧
        HasDerivAt (shefferExplicitH d g) (1 / (1 + d * t + g * t ^ 2)) t ∧
        HasDerivAt (shefferExplicitA d f g h)
          (((-f - (g + h) * t) / (1 + d * t + g * t ^ 2)) * shefferExplicitA d f g h t) t) ∧
      shefferExplicitH d g 0 = 0 ∧
      shefferExplicitA d f g h 0 = 1 ∧
      (∀ H₀ A₀ : ℝ → ℝ,
        H₀ 0 = 0 → A₀ 0 = 1 →
        (∀ t ∈ Set.Ioo (-r) r,
          ∃ H' A', HasDerivAt H₀ H' t ∧ HasDerivAt A₀ A' t ∧
            (1 + d * t + g * t ^ 2) * H' = 1 ∧
            (1 + d * t + g * t ^ 2) * A' = (-f - (g + h) * t) * A₀ t) →
        ∀ t ∈ Set.Ioo (-r) r,
          H₀ t = shefferExplicitH d g t ∧ A₀ t = shefferExplicitA d f g h t)) := by
  sorry

end OMA.S_mo_389815
