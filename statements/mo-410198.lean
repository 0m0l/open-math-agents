import Mathlib
/-!
# Can a multivariable mapping that is linear in each variable separately have a local extrema?
Source: https://mathoverflow.net/questions/410198
Credit: @Aryan-Poonacha
Can this mapping have a local boundary point? No asks are omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here
are this submission's own.
The degree condition means affine interpolation in each coordinate separately.
The global boundary is the frontier of the range, and balls use Euclidean distance.
-/
namespace OMA.S_mo_410198

theorem main :
    ∃ m n : ℕ, m < n ∧
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        (∀ (j : Fin n) (u v : EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin n, i ≠ j → u i = v i) →
          ∀ t : ℝ, f ((1 - t) • u + t • v) = (1 - t) • f u + t • f v) ∧
        ∃ x : EuclideanSpace ℝ (Fin n),
          f x ∉ frontier (Set.range f) ∧
          ∃ δ : ℝ, 0 < δ ∧
            ¬ ∃ ε : ℝ, 0 < ε ∧
              Metric.ball (f x) ε ⊆ Set.image f (Metric.ball x δ) := by
  sorry

end OMA.S_mo_410198