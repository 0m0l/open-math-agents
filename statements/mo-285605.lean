import Mathlib

/-!
# A characterization by a divisor, a growth bound and a local period

Source: https://mathoverflow.net/questions/285605
Credit: @Cameron-Lyons

The question allows local data in place of a specified rank-two sheaf.
We give an affirmative characterization for the ordinary unilateral basic
hypergeometric functions at zero, with complex base 0 < |q| < 1 and
nonsingular lower parameters. The criterion is `kernel` and `periodTest`.
It uses a single prescribed geometric divisor, growth at infinity and
equality of two holomorphic germs obtained by integration around xy = z.
Neither the criterion nor the construction of its data uses expansions
or difference equations. The series in the *conclusion* identifies what
the criterion singles out, in the convention of DLMF 17.4.1.
-/

namespace OMA.S_mo_285605

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators Real

noncomputable section

/-- Growth on the circle through the nth prescribed zero. The product
is simply |q| to the power −n(n+1)/2. -/
def growth (q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ‖q‖⁻¹ ^ (j+1)

def kernel (q : ℂ) (E : ℂ → ℂ) : Prop :=
  Differentiable ℂ E ∧ E 0 = 1 ∧ (∀ n : ℕ, E ((q^n)⁻¹) = 0) ∧
  ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ = ‖q‖⁻¹ ^ n → ‖E z‖ ≤ M * growth q n

def sectionAt (E : ℂ → ℂ) (a z : ℂ) : ℂ := E (a*z) / E z

def rot (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

/-- Local multiplicative convolution. Both circle radii shrink to zero. -/
def period (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  let r : ℂ := Real.sqrt ‖z‖
  ((2*π : ℝ) : ℂ)⁻¹ * ∫ t in Icc (0:ℝ) (2*π), f (r * rot t) * g (z/r * rot (-t))

def foldPeriod : List (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ)
  | [], F => F
  | h :: hs, F => period h (foldPeriod hs F)

/-- Only a finite number of operations on germs, for any two lists of parameters.
For two upper and one lower parameter this amounts to
H_c ⊙ F = H_a ⊙ H_b with H_a(z) = E(az)/E(z). -/
def periodTest (E : ℂ → ℂ) (A B : List ℂ) (F : ℂ → ℂ) : Prop :=
  foldPeriod (B.map (sectionAt E) ++ List.replicate (A.length - (B.length+1)) E) F
    =ᶠ[𝓝 0]
  foldPeriod (A.map (sectionAt E) ++ List.replicate (B.length+1 - A.length) E)
    (fun z => (1-z)⁻¹)

/- Conventional names for the functions being characterized. -/

def fac (q a : ℂ) (n : ℕ) := ∏ j ∈ Finset.range n, (1-a*q^j)

def params (q : ℂ) (A : List ℂ) (n : ℕ) := (A.map (fun a => fac q a n)).prod

def weight (q : ℂ) (n : ℕ) := ∏ j ∈ Finset.range n, (-q^j)

def coeff (q : ℂ) (A B : List ℂ) (n : ℕ) : ℂ :=
  params q A n / (params q B n * fac q q n) *
    weight q n ^ (B.length+1 - A.length) / weight q n ^ (A.length - (B.length+1))

/-- The equivalence characterizes every holomorphic germ. The existence
assertion also gives convergence on the unit disk, including terminating
cases with more upper parameters than in the balanced case. -/
theorem main : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
    (∃! E : ℂ → ℂ, kernel q E) ∧
    ∀ E, kernel q E → ∀ A B : List ℂ, (∀ b ∈ B, ∀ j : ℕ, 1 - b*q^j ≠ 0) →
    (∀ F : ℂ → ℂ, AnalyticAt ℂ F 0 →
      (periodTest E A B F ↔
        ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => coeff q A B n * z^n) (F z))) ∧
    ((A.length ≤ B.length + 1 ∨ ∃ a ∈ A, ∃ j : ℕ, 1 - a*q^j = 0) →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ periodTest E A B F ∧
        ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => coeff q A B n * z^n) (F z)) := by
  sorry

end

end OMA.S_mo_285605
