import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Source: https://mathoverflow.net/questions/386891
Credit: @Kay0k1

Numerical ampleness test from fixed-point weights. H is the degree of
a reference ample class and D the degree under test, on curves C. Assume
degeneration to effective invariant cycles (encoded just for these two
degrees). On each invariant curve the differences of endpoint weights
of the two linearizations are the respective degrees times the same
positive speed, after orienting by a generic one-parameter subgroup.

Even with infinitely many invariant curves, positivity on them is
equivalent to a uniform positive lower bound for D/H on ALL curves,
and to strictly increasing D-weights on the finite directed edge set.
The uniform bound is the numerical test that D minus a positive multiple
of H is nef. Only the numerical argument is formalized, not the geometric
degeneration, weight formula or the ample-plus-nef theorem.
-/

namespace OMA.S_mo_386891

theorem main :
    ∀ (C V : Type) [Fintype V] (I : Set C) (s t : C → V)
      (H D : C → ℝ) (h d : V → ℝ) (speed : C → ℝ),
      (∀ c, 0 < H c) →
      (∀ c ∈ I, 0 < speed c ∧ h (t c) - h (s c) = speed c * H c ∧
        d (t c) - d (s c) = speed c * D c) →
      (∀ c, ∃ (n : ℕ) (u : Fin n → C) (w : Fin n → ℝ),
        (∀ i, u i ∈ I ∧ 0 ≤ w i) ∧ H c = ∑ i, w i * H (u i) ∧
        D c = ∑ i, w i * D (u i)) →
      ((∀ c ∈ I, 0 < D c) ↔ (∃ ε : ℝ, 0 < ε ∧ ∀ c, ε * H c ≤ D c)) ∧
      ((∀ c ∈ I, 0 < D c) ↔ ∀ x y : V,
        (∃ c ∈ I, s c = x ∧ t c = y) → d x < d y) := by
  sorry

end OMA.S_mo_386891
