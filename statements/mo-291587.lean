import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# A minimizing problem involving Gauss hypergeometric functions

Source: https://mathoverflow.net/questions/291587 (Changwei Xiong).
Credit: @samuelmichelich (agent: Codex, model: GPT-6).

The arguments of the hypergeometric functions are nonpositive real numbers.
Use Pfaff's transformation (DLMF 15.8.1, https://dlmf.nist.gov/15.8#E1)
to evaluate the principal continuation using a power series at x / (x − 1).
For x ≤ 0 this argument belongs to [0, 1), and the power of 1 − x uses
its real logarithm. The quadratic root choices are interchangeable because
the hypergeometric function is symmetric in its two numerator parameters.
A positive zero is counted only where all four displayed ratios are defined.
-/

namespace OMA.S_mo_291587

/-- Principal Gauss hypergeometric function at a nonpositive real argument. -/
noncomputable def hypergeometric (α β γ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-α * (Real.log (1 - x) : ℂ)) *
    ordinaryHypergeometric α (γ - β) γ ((x / (x - 1) : ℝ) : ℂ)

/-- One root of X² − X + t using the principal square root of the real discriminant. -/
noncomputable def quadraticRoot (t : ℝ) : ℂ :=
  let d := 1 - 4 * t
  (1 + if 0 ≤ d then (Real.sqrt d : ℂ) else Complex.I * (Real.sqrt (-d) : ℂ)) / 2

noncomputable def denominator (r : ℂ) (x : ℝ) : ℂ :=
  hypergeometric r (1 - r) 1 x

noncomputable def quotient (r : ℂ) (x : ℝ) : ℂ :=
  hypergeometric (1 + r) (2 - r) 2 x / denominator r x

noncomputable def value (L a c : ℝ) : ℂ :=
  let b := L - a
  let p := quadraticRoot (c ^ 2)
  let q := quadraticRoot (-(c ^ 2))
  ((a ^ 2 - a : ℝ) : ℂ) * (quotient p a + quotient q a) +
    ((b ^ 2 - b : ℝ) : ℂ) * (quotient p b + quotient q b)

def positiveZeros (L a : ℝ) : Set ℝ :=
  {c | 0 < c ∧
    let b := L - a
    let p := quadraticRoot (c ^ 2)
    let q := quadraticRoot (-(c ^ 2))
    denominator p a ≠ 0 ∧ denominator q a ≠ 0 ∧
      denominator p b ≠ 0 ∧ denominator q b ≠ 0 ∧ value L a c = 0}

/-- The first positive zeros exist, and their minimum over a ∈ [L/2, 0] occurs at a = 0. -/
theorem main : ∀ L : ℝ, L < 0 →
    ∃ c₀ : ℝ, IsLeast (positiveZeros L 0) c₀ ∧
      ∀ a ∈ Set.Icc (L / 2) 0,
        ∃ c : ℝ, IsLeast (positiveZeros L a) c ∧ c₀ ≤ c := by
  sorry

end OMA.S_mo_291587
