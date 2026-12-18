import Mathlib

/-!
# variational calculus problem

Source: https://mathoverflow.net/questions/251904
Credit: @bufoproover

For a given positive real C, minimize the trace over two real-valued,
square-integrable functions f₁ and f₂ on [0, 1]. The functions are represented
by maps on ℝ whose values outside [0, 1] do not matter. All integrals are
Lebesgue integrals, and log is the natural logarithm. The real parameter ρ
ranges over |ρ| ≤ 1, including the endpoints, so that the matrix with
diagonal entries 1 and off-diagonal entries ρ can be written as LᴴL.

If A is the integral of f₁² + f₂² and B is the integral of f₁f₂, both over
[0, 1], the trace of L times the matrix with diagonal entries A and
off-diagonal entries B times Lᴴ is 2(A + ρB). The constraint is that the
integral over [0, 1] of R is C, where R(x) is the logarithm of 1 plus f₁(x)²
divided by 1 plus the integrals of f₁² and f₂² from x to 1.

A solution gives the global minimum and an admissible pair attaining it.
The quadrature form sets u = exp(C) − 1 and chooses b > 1 − ρ²/4 so that
the integral of s from 0 to Z is u, where Z = log(b / (1 − ρ²/4)) and
s(z) = (1 + b / sqrt(b² + (ρ exp(z))²)) / 2. The minimum is twice the
integral of exp(z)(1 − |ρ| sqrt(s(z)(1 − s(z)))) from 0 to Z. For each
x in [0, 1], the attaining pair uses z in [0, Z] for which the integral
of s from 0 to z is u(1 − x). Its squares are u exp(z) and
u exp(z)(1 − s(z)) / s(z), and its signs satisfy ρ f₁(x) f₂(x) ≤ 0.
-/

namespace OMA.S_mo_251904

open MeasureTheory intervalIntegral

noncomputable def rate (f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (1 + f₁ x ^ 2 /
    (1 + (∫ t in x..1, f₁ t ^ 2) + (∫ t in x..1, f₂ t ^ 2)))

def Feasible (C : ℝ) (f₁ f₂ : ℝ → ℝ) : Prop :=
  MemLp f₁ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
  MemLp f₂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
  (∫ x in (0 : ℝ)..1, rate f₁ f₂ x) = C

noncomputable def objective (ρ : ℝ) (f₁ f₂ : ℝ → ℝ) : ℝ :=
  2 * ((∫ x in (0 : ℝ)..1, f₁ x ^ 2 + f₂ x ^ 2) +
    ρ * (∫ x in (0 : ℝ)..1, f₁ x * f₂ x))

noncomputable def share (ρ b z : ℝ) : ℝ :=
  (1 + b / Real.sqrt (b ^ 2 + (ρ * Real.exp z) ^ 2)) / 2

theorem main :
    ∀ (ρ C : ℝ), |ρ| ≤ 1 → 0 < C →
      let u := Real.exp C - 1
      ∃ b : ℝ,
        let Z := Real.log (b / (1 - ρ ^ 2 / 4))
        let s := share ρ b
        1 - ρ ^ 2 / 4 < b ∧
        (∫ z in 0..Z, s z) = u ∧
        ∃ f₁ f₂ : ℝ → ℝ,
          Feasible C f₁ f₂ ∧
          IsMinOn (fun p : (ℝ → ℝ) × (ℝ → ℝ) => objective ρ p.1 p.2)
            {p | Feasible C p.1 p.2} (f₁, f₂) ∧
          objective ρ f₁ f₂ =
            2 * (∫ z in 0..Z, Real.exp z * (1 - |ρ| * Real.sqrt (s z * (1 - s z)))) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1,
            ∃ z ∈ Set.Icc 0 Z,
              (∫ t in 0..z, s t) = u * (1 - x) ∧
              f₁ x ^ 2 = u * Real.exp z ∧
              f₂ x ^ 2 = u * Real.exp z * (1 - s z) / s z ∧
              ρ * f₁ x * f₂ x ≤ 0) := by
  sorry

end OMA.S_mo_251904
