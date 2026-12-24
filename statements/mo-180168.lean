import Mathlib

/-!
# A restriction on formulas for roots of arbitrary polynomials

Source: https://mathoverflow.net/questions/180168
user57888, MathOverflow, CC BY-SA 3.0.

We address the question about a unique term in the precise setting
suggested at the end of the post, a fixed single-valued expression
using power series. Even selecting one root is impossible in every
degree d ≥ 2. It suffices to require the formula on monic complex
polynomials with distinct roots.

A term is built from coefficients and complex constants by arithmetic
and univariate power series. We allow arbitrary complex series
coefficients (in particular, computable rational ones). Convergence
means convergence of the usual partial sums at every required argument,
even conditionally at a boundary point. We also allow arbitrary
finite-arity functions holomorphic at the tuples where they are used.
Every subexpression must be defined throughout the input class.

This gives a restriction on such formulas. It does not rule out case
splits, discontinuous branch choices, or multivalued continuation.
-/

namespace OMA.S_mo_180168

open Polynomial Filter Topology

def Input (d : ℕ) (p : Polynomial ℂ) : Prop :=
  p.Monic ∧ p.natDegree = d ∧ p.Separable

inductive Term (d : ℕ) : (Polynomial ℂ → ℂ) → Prop
  | coeff (i : ℕ) : Term d (fun p => p.coeff i)
  | const (z : ℂ) : Term d (fun _ => z)
  | add {f g} : Term d f → Term d g → Term d (fun p => f p + g p)
  | mul {f g} : Term d f → Term d g → Term d (fun p => f p * g p)
  | inv {f} : Term d f → (∀ p, Input d p → f p ≠ 0) → Term d (fun p => (f p)⁻¹)
  | series {f g} (c : ℕ → ℂ) : Term d g →
      (∀ p, Input d p →
        Tendsto (fun n => ∑ i ∈ Finset.range n, c i * g p ^ i) atTop (𝓝 (f p))) →
      Term d f
  | hol {k : ℕ} (h : (Fin k → ℂ) → ℂ) (g : Fin k → Polynomial ℂ → ℂ) :
      (∀ i, Term d (g i)) →
      (∀ p, Input d p → DifferentiableAt ℂ h (fun i => g i p)) →
      Term d (fun p => h (fun i => g i p))

/-- No one such term can select a root on all the inputs, even for one fixed degree. -/
theorem main : ∀ d : ℕ, 2 ≤ d →
    ¬ ∃ f : Polynomial ℂ → ℂ, Term d f ∧ ∀ p, Input d p → p.IsRoot (f p) := by
  sorry

end OMA.S_mo_180168
