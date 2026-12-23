import Mathlib

/-!
https://mathoverflow.net/questions/180459 asks, for families outside the
regular (Cramer-Rao) setting: (1) is the MLE always an order-optimal
estimator, i.e. does it estimate the parameter to O(1/n^alpha) with alpha
the best possible over all estimators; (2) is it optimal in a Cramer-Rao
like sense, i.e. can any other estimator outperform it only on a set of
Lebesgue measure zero; (3) are there any general results on the limit law
of n^alpha times the error, when O(1/n^alpha) is the MLE's rate.

This statement answers (1) and (2) with a counterexample: the answer to
both is no. It does not address (3), which is a request for known general
results under the assumption that the MLE has a rate; the example below
has no rate at all, so it says nothing about (3).

The example: one observation is a sequence of bits. The real parameter set
is the disjoint union of the interval [2/5,3/5] and the integers j+2. At an
interval parameter p the zeroth coin has bias p. At parameter j+2 the
(j+1)-st coin has bias 3/4. Every other coin is fair and all flips are
independent; the laws are given by densities with respect to the all-fair
reference law, and the statement checks that each is a probability measure
with the stated column marginal. We arrange n independent observations by
columns. On the whole interval (a set of positive Lebesgue measure) the
empirical mean of the zeroth column has exact squared-error risk p(1-p)/n,
so the rate 1/2 is attainable there. Yet almost surely a fair column contains
all heads, a likelihood maximizer exists, and every likelihood maximizer is
at distance at least one from the true interval parameter. So the MLE is
not consistent on the interval, its squared error is at least 1, and it is
beaten by the empirical mean at every point of a positive-measure set: no
to (1) and no to (2).

Already answered on MathOverflow: yes. Bananach's answer gives the same
answer (no to (1) and (2)) with a Gaussian mixture model whose MLE is
inconsistent, and points to Le Cam's limits of experiments for (3). The
example here is a different, fully formalized one.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_180459

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev Mid := Icc (2/5 : ℝ) (3/5)
abbrev Param := Mid ⊕ ℕ
abbrev Col (n : ℕ) := Fin n → Bool
abbrev Sample (n : ℕ) := ℕ → Col n

def number : Param → ℝ
  | .inl p => p.val
  | .inr j => (j:ℝ)+2

def coord : Param → ℕ
  | .inl _ => 0
  | .inr j => j+1

noncomputable def bias : Param → unitInterval
  | .inl p => ⟨p.val, by obtain ⟨h,k⟩ := p.property; constructor <;> linarith⟩
  | .inr _ => ⟨3/4, by constructor <;> norm_num⟩

noncomputable def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
noncomputable def coin (p : unitInterval) := bernoulliMeasure true false p
noncomputable def columnLaw (n : ℕ) (p : unitInterval) : Measure (Col n) :=
  Measure.pi (fun _ => coin p)

noncomputable def reference (n : ℕ) : Measure (Sample n) :=
  haveI : IsProbabilityMeasure (coin half) := by unfold coin; infer_instance
  haveI : IsProbabilityMeasure (columnLaw n half) := by unfold columnLaw; infer_instance
  Measure.infinitePi (fun _ => columnLaw n half)

noncomputable def factor {n : ℕ} (p : unitInterval) (a : Col n) : ℝ :=
  ∏ i, if a i then 2*(p:ℝ) else 2*(1-(p:ℝ))

noncomputable def likelihood {n : ℕ} (θ : Param) (x : Sample n) : ℝ :=
  factor (bias θ) (x (coord θ))

noncomputable def law (n : ℕ) (θ : Param) : Measure (Sample n) :=
  (reference n).withDensity (fun x => ENNReal.ofReal (likelihood θ x))

noncomputable def estimate {n : ℕ} (x : Sample n) : ℝ :=
  (∑ i, if x 0 i then (1:ℝ) else 0)/n

theorem main : (∀ n θ, IsProbabilityMeasure (law n θ) ∧
    (law n θ).map (fun x => x (coord θ)) = columnLaw n (bias θ)) ∧
    ∀ (n : ℕ), 0<n → ∀ p : Mid,
    (∫ x, (estimate x-p.val)^2 ∂law n (.inl p)) = p.val*(1-p.val)/n ∧
    ∀ᵐ x ∂law n (.inl p),
      (∃ θ : Param, ∀ η, likelihood η x ≤ likelihood θ x) ∧
      ∀ θ : Param, (∀ η, likelihood η x ≤ likelihood θ x) → 1 ≤ |number θ-p.val| := by
  sorry

end OMA.S_mo_180459
