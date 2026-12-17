import Mathlib

/-!
Source: https://mathoverflow.net/questions/429235

Fix an integer order m ≥ 1. Suppose a tempered distribution f on R^d has the following
property. For each finite system of offsets x_j and real weights c_j that annihilates
every polynomial of total degree less than m, the distribution Σ_j c_j τ_(x_j) f has a
continuous representative. Then f itself has a continuous representative.

This is the implication asked in the question. Its premise is the translation property
obtained there from the Fourier multiplier assumptions. A representative is tested against
all smooth compactly supported test functions, as in equality of ordinary distributions.
The convention is (τ_a g)(x) = g(x + a).
-/

namespace OMA.S_mo_429235

open MeasureTheory
open scoped SchwartzMap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Test (d : ℕ) := 𝓢(Space d, ℂ)
abbrev Dist (d : ℕ) := Test d →L[ℂ] ℂ

noncomputable def translate {d : ℕ} (a : Space d) (f : Dist d) : Dist d :=
  f.comp (SchwartzMap.compSubConstCLM ℂ a)

def represents {d : ℕ} (f : Dist d) (g : Space d → ℂ) : Prop :=
  ∀ φ : Test d, HasCompactSupport φ → f φ = ∫ x, g x * φ x

def regular {d : ℕ} (f : Dist d) : Prop :=
  ∃ g : Space d → ℂ, Continuous g ∧ represents f g

theorem main :
    ∀ (d m : ℕ), 1 ≤ m → ∀ f : Dist d,
      (∀ (n : ℕ) (x : Fin n → Space d) (c : Fin n → ℝ),
        (∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree < m →
          ∑ j, c j * MvPolynomial.eval (fun i => x j i) p = 0) →
        regular (∑ j, (c j : ℂ) • translate (x j) f)) →
      regular f := by
  sorry

end OMA.S_mo_429235
