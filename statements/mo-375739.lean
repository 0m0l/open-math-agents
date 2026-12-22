import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni


/-!
# Divisor summatory error plots

Source: https://mathoverflow.net/questions/375739/why-frac112-arises-in-this-summatory-function
Plotting code: https://pastebin.com/NL237jHc

The plotting loop accumulates the error at the running index m. Accordingly the sum
through n uses D(m) - f(m) for 1 ≤ m ≤ n. The approximants use the displayed truncated
harmonic expression exactly.

The first two limits give the linear drift of the unshifted plots. The next two
clauses give simultaneous strict signs of each kind at arbitrarily large sampled
indices. The last clause gives the bounded-error oscillatory expansion underlying
the proposed sinusoidal fit, with its cubic periodic term and logarithmic coefficient.
-/

open Filter
open scoped BigOperators Topology

namespace MO375739

noncomputable section

def harmonicApprox (x : ℝ) : ℝ :=
  Real.log x + Real.eulerMascheroniConstant + 1 / (2 * x) - 1 / (12 * x ^ 2) +
    1 / (120 * x ^ 4)

def approximant (m : ℕ) (x : ℝ) : ℝ :=
  (2 * (m : ℝ) + 1) * harmonicApprox x - x ^ 2 - x

def smoothArgument (m : ℕ) : ℝ :=
  let r := Real.sqrt (m : ℝ)
  r - (r - 1) / (2 * r)

def floorArgument (m : ℕ) : ℝ := ⌊Real.sqrt (m : ℝ)⌋₊
def f₁ (m : ℕ) : ℝ := approximant m (smoothArgument m)
def f₂ (m : ℕ) : ℝ := approximant m (floorArgument m)

def divisorSum (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, n / (j + 1)

def runningError (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ((divisorSum (j + 1) : ℝ) - f (j + 1))

def F₁ : ℕ → ℝ := runningError f₁
def F₂ : ℕ → ℝ := runningError f₂
def F₁star : ℕ → ℝ := runningError fun m => f₁ m - 1 / 12
def F₂star : ℕ → ℝ := runningError fun m => f₂ m + 1 / 12

def gapTerm (m : ℕ) : ℝ := f₂ m - f₁ m + 1 / 6
def G (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, gapTerm (j + 1)
def B₃ (t : ℝ) : ℝ := t ^ 3 - 3 / 2 * t ^ 2 + t / 2

def cubicApprox (n : ℕ) : ℝ :=
  -(4 / 3) * floorArgument n * B₃ (Real.sqrt (n : ℝ) - floorArgument n) +
    (107 / 480) * Real.log (n : ℝ)

def CompleteClaim : Prop :=
  Tendsto (fun n : ℕ => F₁ n / (n : ℝ)) atTop (𝓝 (-1 / 12)) ∧
  Tendsto (fun n : ℕ => F₂ n / (n : ℝ)) atTop (𝓝 (1 / 12)) ∧
  (∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ 0 < F₁star j ∧ 0 < F₂star j) ∧
  (∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧ F₁star j < 0 ∧ F₂star j < 0) ∧
  (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |F₁star n - F₂star n - cubicApprox n| ≤ C)

end

end MO375739

namespace OMA.S_mo_375739

theorem main : MO375739.CompleteClaim := by
  sorry

end OMA.S_mo_375739
