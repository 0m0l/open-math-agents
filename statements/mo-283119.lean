import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
MathOverflow 283119: Elliptic operator becomes Fredholm.
https://mathoverflow.net/questions/283119

Formalizes the parametrix-patching proof (Kronheimer-Mrowka 14.2.1, Answer 2):
given bounded linear operators `L : E_X →L[ℝ] F_X` on a manifold with cylindrical end,
`L_Z : E_Z →L[ℝ] F_Z` on the closed interior model, and `L_t : E_t →L[ℝ] F_t` on the
cylindrical end, together with partition-of-unity cutoff operators `(β_Z, β_t, η_Z, η_t)`
whose commutators with `L` are compact (`IsCompactOperator`), if `L_Z` and `L_t` each
admit a two-sided parametrix (modulo compact operators), then:
1. The patched operator `P := η_Z ∘ P_Z ∘ β_Z + η_t ∘ P_t ∘ β_t` is a two-sided
   parametrix for `L` (`L ∘ P - id` and `P ∘ L - id` are compact operators, so `L` is
   Fredholm by Atkinson's theorem), and
2. `ker L` is finite-dimensional (`FiniteDimensional ℝ (LinearMap.ker L.toLinearMap)`).
-/

namespace OMA.S_mo_283119

/-- Partition-of-unity / cutoff patching data linking an operator `L : E_X →L[ℝ] F_X`
to two local model operators `L_Z : E_Z →L[ℝ] F_Z` and `L_t : E_t →L[ℝ] F_t`. -/
structure PatchingData
    {E_X F_X E_Z F_Z E_t F_t : Type*}
    [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
    [NormedAddCommGroup F_X] [NormedSpace ℝ F_X]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [NormedAddCommGroup F_Z] [NormedSpace ℝ F_Z]
    [NormedAddCommGroup E_t] [NormedSpace ℝ E_t]
    [NormedAddCommGroup F_t] [NormedSpace ℝ F_t]
    (L : E_X →L[ℝ] F_X) (L_Z : E_Z →L[ℝ] F_Z) (L_t : E_t →L[ℝ] F_t) where
  β_Z : F_X →L[ℝ] F_Z
  β_t : F_X →L[ℝ] F_t
  β_Z' : E_X →L[ℝ] E_Z
  β_t' : E_X →L[ℝ] E_t
  η_Z : E_Z →L[ℝ] E_X
  η_t : E_t →L[ℝ] E_X
  η_Z' : F_Z →L[ℝ] F_X
  η_t' : F_t →L[ℝ] F_X
  partition_F : η_Z'.comp β_Z + η_t'.comp β_t = ContinuousLinearMap.id ℝ F_X
  partition_E : η_Z.comp β_Z' + η_t.comp β_t' = ContinuousLinearMap.id ℝ E_X
  comm_right_Z : IsCompactOperator (L.comp η_Z - η_Z'.comp L_Z : E_Z → F_X)
  comm_right_t : IsCompactOperator (L.comp η_t - η_t'.comp L_t : E_t → F_X)
  comm_left_Z : IsCompactOperator (β_Z.comp L - L_Z.comp β_Z' : E_X → F_Z)
  comm_left_t : IsCompactOperator (β_t.comp L - L_t.comp β_t' : E_X → F_t)

/-- If `L_Z` and `L_t` admit two-sided parametrices modulo compact operators and are linked
to `L` by `PatchingData`, then `L` admits a two-sided parametrix `P` modulo compact operators
and has finite-dimensional kernel. -/
theorem main :
    ∀ {E_X F_X E_Z F_Z E_t F_t : Type}
      [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
      [NormedAddCommGroup F_X] [NormedSpace ℝ F_X]
      [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
      [NormedAddCommGroup F_Z] [NormedSpace ℝ F_Z]
      [NormedAddCommGroup E_t] [NormedSpace ℝ E_t]
      [NormedAddCommGroup F_t] [NormedSpace ℝ F_t]
      (L : E_X →L[ℝ] F_X) (L_Z : E_Z →L[ℝ] F_Z) (L_t : E_t →L[ℝ] F_t)
      (_ : PatchingData L L_Z L_t),
      (∃ P_Z : F_Z →L[ℝ] E_Z,
        IsCompactOperator (L_Z.comp P_Z - ContinuousLinearMap.id ℝ F_Z : F_Z → F_Z) ∧
        IsCompactOperator (P_Z.comp L_Z - ContinuousLinearMap.id ℝ E_Z : E_Z → E_Z)) →
      (∃ P_t : F_t →L[ℝ] E_t,
        IsCompactOperator (L_t.comp P_t - ContinuousLinearMap.id ℝ F_t : F_t → F_t) ∧
        IsCompactOperator (P_t.comp L_t - ContinuousLinearMap.id ℝ E_t : E_t → E_t)) →
      (∃ P : F_X →L[ℝ] E_X,
        IsCompactOperator (L.comp P - ContinuousLinearMap.id ℝ F_X : F_X → F_X) ∧
        IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E_X : E_X → E_X)) ∧
      FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
  sorry

end OMA.S_mo_283119
