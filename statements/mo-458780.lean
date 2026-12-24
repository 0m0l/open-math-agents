import Mathlib

/-! # Embedding theorems for Dini continuous functions
Source: https://mathoverflow.net/questions/458780

An outgoing embedding of the space of bounded Dini continuous functions into
uniform little-logarithmic continuity: ω_f(r) = o(1/log(1/r)). The source asks
for embedding theorems for the Dini space, even on an interval; this theorem
applies to every metric domain, hence in particular to real intervals and
Euclidean domains. The Morrey analogy is an embedding FROM the given space
INTO a space with a quantified continuity modulus. No converse, or assertion
that this is a positive Hölder exponent, is intended.
-/

namespace OMA.S_mo_458780

open Set MeasureTheory

/-- The uniform modulus of a bounded real-valued function. -/
noncomputable def modulus {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ)
    (r : ℝ) : ℝ :=
  sSup (insert 0 {a | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ a = |f x - f y|})

/-- Dini-to-little-logarithmic embedding, with a quantitative estimate.
The integrability assumption is precisely the Dini condition on the actual
uniform modulus, not an assumed logarithmic estimate. The last conclusion
also states the bound directly on all increments of the function. -/
theorem main :
    ∀ {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ),
    (∃ M : ℝ, ∀ x ∈ s, |f x| ≤ M) →
    IntegrableOn (fun t => modulus s f t / t) (Ioc (0 : ℝ) 1) →
    (∀ r : ℝ, 0 < r → r < 1 →
      modulus s f r * Real.log (1 / r) ≤
        2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), modulus s f t / t) ∧
    Filter.Tendsto (fun r => modulus s f r * Real.log (1 / r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    (∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r →
      |f x - f y| * Real.log (1 / r) ≤
        2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), modulus s f t / t) := by sorry

end OMA.S_mo_458780
