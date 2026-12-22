import Mathlib

/-!
# Continuity of entropy with respect to Gibbs measures

Source: https://mathoverflow.net/questions/313766
Credit: @jaredwilder

READING CHOICES:
- The binary full one-sided shift is the type of sequences of Booleans indexed from zero.
- As in the question's explicit Bernoulli restriction and final clarification, p is the probability of symbol one, and 1-p of symbol zero.
- The Bernoulli cylinder probability is the product of the probabilities of the first n symbols.
- The Gibbs inequalities are exactly the stated inequalities, with pressure P and all sequences and lengths.
- The metric entropy of the Bernoulli shift is its binary Shannon entropy in natural logarithms, as used in the thread.
- Convergence in the Holder norm implies uniform convergence. We prove continuity even in the weaker supremum norm on bounded continuous potentials, hence in the requested stronger topology.
- The sequential formulation expresses continuity on the metric space of potentials admitting Bernoulli Gibbs measures; no Gibbs measure is assumed to exist for every potential.
-/

open Filter Topology
open scoped BigOperators BoundedContinuousFunction

namespace OMA.S_mo_313766

abbrev Shift := ℕ → Bool
abbrev Potential := Shift →ᵇ ℝ

def shiftBy (j : ℕ) (x : Shift) : Shift := fun i => x (j+i)

noncomputable def Gibbs (f : Potential) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ ∃ C P : ℝ, 0 < C ∧
    ∀ (x : Shift) (n : ℕ),
      let r := (∏ i ∈ Finset.range n, if x i then p else 1-p) /
        Real.exp (-(n:ℝ)*P + ∑ i ∈ Finset.range n, f (shiftBy i x))
      C⁻¹ ≤ r ∧ r ≤ C

noncomputable def entropy (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1-p)

/-- Entropy is continuous with respect to the potentials for Bernoulli Gibbs measures, even under uniform convergence. -/
theorem main :
    ∀ (f : ℕ → Potential) (g : Potential) (p : ℕ → ℝ) (q : ℝ),
    (∀ n, Gibbs (f n) (p n)) → Gibbs g q → Tendsto f atTop (𝓝 g) →
    Tendsto (fun n => entropy (p n)) atTop (𝓝 (entropy q)) := by
  sorry

end OMA.S_mo_313766
