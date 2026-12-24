import Mathlib

/-!
# The wedge of two circles is locally contractible but not locally Euclidean

Source: https://mathoverflow.net/questions/391957
Claim source: comment [1] on the question body: the wedge of two circles is locally
contractible (as a CW complex), yet is not locally Euclidean.

Conventions mapped to Mathlib:
- The wedge of two circles (figure-eight) is realized as the subspace
  `W := { p : ℝ × ℝ // (p.1 - 1)^2 + p.2^2 = 1 ∨ (p.1 + 1)^2 + p.2^2 = 1 }`
  with the induced subspace topology from `ℝ × ℝ`.
- `W` is compact and connected (`CompactSpace W ∧ ConnectedSpace W`).
- `W` is locally contractible in the strong neighborhood-basis sense: for every point
  `w : W` and every open neighborhood `U` of `w`, there exists a contractible open
  neighborhood `V` of `w` with `V ⊆ U`.
- `W` is not locally Euclidean of any dimension `n : ℕ` (not even at the wedge point
  `(0, 0)`): there is no `n : ℕ` such that every point of `W` has an open neighborhood
  homeomorphic to `EuclideanSpace ℝ (Fin n)`.

Credit: @yhay81

Note: The broader open-ended question in MO 391957 asking for a desirable conceptual
definition of smoothness in scheme theory is not formalized here; only the concrete
topological remark distinguishing local contractibility from being locally Euclidean is
stated.
-/

namespace OMA.S_mo_391957

theorem main :
    let W := { p : ℝ × ℝ // (p.1 - 1) ^ 2 + p.2 ^ 2 = 1 ∨ (p.1 + 1) ^ 2 + p.2 ^ 2 = 1 }
    CompactSpace W ∧
    ConnectedSpace W ∧
    (∀ (w : W) (U : Set W), IsOpen U → w ∈ U →
      ∃ V : Set W, IsOpen V ∧ w ∈ V ∧ V ⊆ U ∧ ContractibleSpace V) ∧
    (¬ ∃ n : ℕ, ∀ w : W, ∃ U : Set W, IsOpen U ∧ w ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))) := by
  sorry

end OMA.S_mo_391957
