import OMAStatements.S_mo_406703

-- Reduction mo-406703.R1 of Hilbert's fourth problem and a non-linear integral transform
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-406703 (a non-linear integral transform and the functions independent of `p`)

The target is an equivalence between two properties of a continuous, positive, periodic and
antipodally even function `f` on the cylinder. It splits into its two directions.

* H1: if `f` does not depend on `p` then its transform is constant. The integrand of the
  transform then no longer depends on the point of the plane, so only the value of the
  transform at one point has to be computed; this is the elementary direction.
* H2: if the transform of `f` is constant then `f` does not depend on `p`. This is the rigidity
  direction, a non-linear uniqueness problem for a Crofton-type transform.
-/

namespace OMA.R_mo_406703_R1

open OMA.S_mo_406703

/-- Elementary direction: a function independent of `p` has a constant transform. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ → ℝ,
    Continuous (fun q : ℝ × ℝ => f q.1 q.2) →
    (∀ p θ, f p (θ + 2 * Real.pi) = f p θ) →
    (∀ p θ, 0 < f p θ) →
    (∀ p θ, f (-p) (θ + Real.pi) = f p θ) →
    (∀ p q θ : ℝ, f p θ = f q θ) → ∃ c : ℝ, ∀ x y : ℝ, transform f x y = c

/-- Rigidity direction: a function whose transform is constant does not depend on `p`. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ → ℝ,
    Continuous (fun q : ℝ × ℝ => f q.1 q.2) →
    (∀ p θ, f p (θ + 2 * Real.pi) = f p θ) →
    (∀ p θ, 0 < f p θ) →
    (∀ p θ, f (-p) (θ + Real.pi) = f p θ) →
    (∃ c : ℝ, ∀ x y : ℝ, transform f x y = c) → ∀ p q θ : ℝ, f p θ = f q θ

theorem main : H1 → H2 → type_of% @OMA.S_mo_406703.main := by
  intro h1 h2 f hcont hper hpos heven
  exact Iff.intro (fun hconst => h2 f hcont hper hpos heven hconst)
    (fun hindep => h1 f hcont hper hpos heven hindep)

end OMA.R_mo_406703_R1
