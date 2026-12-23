import Mathlib

/-!
Source: https://mathoverflow.net/questions/163709

An explicit one-dimensional integral generating positive coefficients with the
negative stretched-exponential asymptotic in (3), for every positive `μ`,
`0 < ρ < 1`, `0 < σ < 1`, and real `g`. Here `ρ` is the post's `μ₁`.
-/

namespace OMA.S_mo_163709

open Filter MeasureTheory
open scoped Topology Real

noncomputable section

def momentFn (A c d t x : ℝ) : ℝ :=
  Real.exp (d*x - A*(t*Real.exp x + Real.exp (-c*x)/c))

def moment (A c d t : ℝ) : ℝ := ∫ x : ℝ, momentFn A c d t x

def kernel (A x : ℝ) : ℝ := Real.exp (-A * Real.exp x)

def generating (μ A c d z : ℝ) : ℝ :=
  ∫ x : ℝ, momentFn A c d 1 x * (μ*z) / (1 - μ*z*kernel A x)

def coeff (μ A c d : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else μ^n * moment A c d (n : ℝ)

theorem main : ∀ μ ρ σ : ℝ, 0 < μ → 0 < ρ → ρ < 1 → 0 < σ → σ < 1 → ∀ g : ℝ,
    let c := σ/(1-σ)
    let A := (-Real.log ρ)*σ
    let d := -(c+1)*(g+σ/2)
    (∀ z : ℝ, |μ*z| < 1 → HasSum (fun n : ℕ => coeff μ A c d n * z^n) (generating μ A c d z)) ∧
    (∀ n : ℕ, 0 < n → 0 < coeff μ A c d n) ∧
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => coeff μ A c d n /
      (μ^n * ((n : ℝ)^g * ρ^((n : ℝ)^σ)))) atTop (𝓝 C) := by
  sorry

end
end OMA.S_mo_163709
