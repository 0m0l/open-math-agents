import Mathlib

/-!
# Faster mean estimation for heavy-tailed stable observations

Source: https://mathoverflow.net/questions/395942/l1-error-of-estimators

A real alpha-stable law of finite mean m satisfies X+X' =d= c X+(2-c)m
for independent copies, with c = 2^(1/alpha). This defining stability
identity is the only distributional property needed below. For 1 < alpha < 2,
we construct an estimator of m using alpha and the observations. Its formula
does not use m, the scale, or the skewness.

Make three independent pairs of observations. Take the median of the three
pair sums and subtract c times the median of their first entries. Division
by 2-c gives an unbiased block estimate with finite second moment. Average
k independent blocks, discarding at most five observations for a general
sample size. The squared L1 risk is at most the one-block variance divided
by k, so its exponent 1/2 beats the sample mean exponent 1-1/alpha.

Classical joint stable-parameter estimators include J. H. McCulloch,
Simple consistent estimators of stable distribution parameters (1986).
Here the finite-sample L1 bound follows from an explicit unbiased statistic.
-/

namespace OMA.S_mo_395942
open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Triple (E : Type) := E × E × E
abbrev Block := Triple (ℝ × ℝ)
noncomputable section

def tripleLaw {E : Type} [MeasurableSpace E] (P : Measure E) : Measure (Triple E) :=
  P.prod (P.prod P)

def blockLaw (P : Measure ℝ) : Measure Block := tripleLaw (P.prod P)

def median (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

def medOf {E : Type} (f : E → ℝ) (x : Triple E) : ℝ :=
  median (f x.1) (f x.2.1) (f x.2.2)

def block (c : ℝ) (x : Block) : ℝ :=
  (medOf (fun p : ℝ × ℝ => p.1+p.2) x - c * medOf Prod.fst x) / (2-c)

def meanBlocks {k : ℕ} (c : ℝ) (x : Fin k → Block) : ℝ :=
  (∑ i, block c (x i)) / k

theorem main : ∀ (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : ℝ => x) P) (α : ℝ) (hα : 1 < α) (h₂ : α < 2)
    (m : ℝ) (hm : m = ∫ x, x ∂P)
    (stable : (P.prod P).map (fun p => p.1+p.2) =
      P.map (fun x => (2:ℝ)^(1/α)*x + (2-(2:ℝ)^(1/α))*m)),
    let c := (2:ℝ)^(1/α)
    let Q := blockLaw P
    (1 - 1/α < 1/2) ∧ MemLp (block c) 2 Q ∧ (∫ x, block c x ∂Q) = m ∧
    ∀ k : ℕ, 0 < k →
      let R := Measure.pi (fun _ : Fin k => Q)
      (∫ x, meanBlocks c x ∂ R) = m ∧
      (k:ℝ) * (∫ x, |meanBlocks c x-m| ∂ R)^2 ≤ variance (block c) Q := by
  sorry

end
end OMA.S_mo_395942
