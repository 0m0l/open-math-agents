import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Generalization of Borel Functional Calculus via Iterated Double Duals

Source: https://mathoverflow.net/questions/458050/generalization-of-borel-functional-calculus

This formalizes both parts of MathOverflow question #458050:
1. For any normal bounded linear operator `A` on a nontrivial complex Hilbert space `V`,
   the continuous functional calculus `cfcHom : C(spectrum ℂ A, ℂ) → (V →L[ℂ] V)` extends
   to a norm-1 bounded linear map from the `2k`-th strong dual of `C(spectrum ℂ A, ℂ)` to
   `V →L[ℂ] V`, for every `k : ℕ`.
2. Refutation of Lax's assertion (Functional Analysis, p. 82) that `(C(Q))''` coincides
   with the space of bounded Borel-measurable functions on a compact metric space `Q`:
   for `Q = Set.Icc (0 : ℝ) 1`, there exists an element `Λ` of the strong double dual
   `StrongDual ℂ (StrongDual ℂ C(Q, ℂ))` that is not represented by any Borel-measurable
   function `g : Q → ℂ` on point evaluations.

Conventions:
- Iterated even strong duals are bundled via `ComplexSeminormedSpace` and `iterDoubleDual`,
  with canonical isometric inclusion `evenDualInclusion`.
- `pointEval x` is the continuous evaluation functional `f ↦ f x` in `StrongDual ℂ C(Q, ℂ)`.
-/

namespace OMA.S_mo_458050

/-- A bundled complex seminormed space, used to iterate the strong double dual cleanly. -/
structure ComplexSeminormedSpace : Type 1 where
  carrier : Type
  instGroup : SeminormedAddCommGroup carrier
  instSpace : NormedSpace ℂ carrier

/-- Iterated strong double dual of a complex seminormed space (`2k`-th strong dual). -/
noncomputable def iterDoubleDual (E : ComplexSeminormedSpace) : ℕ → ComplexSeminormedSpace
  | 0 => E
  | k + 1 =>
    let prev := iterDoubleDual E k
    letI : SeminormedAddCommGroup prev.carrier := prev.instGroup
    letI : NormedSpace ℂ prev.carrier := prev.instSpace
    ⟨StrongDual ℂ (StrongDual ℂ prev.carrier), inferInstance, inferInstance⟩

/-- Canonical bounded linear inclusion of `E` into its `2k`-th strong dual. -/
noncomputable def evenDualInclusion (E : ComplexSeminormedSpace) :
    ∀ k : ℕ,
      letI := E.instGroup
      letI := E.instSpace
      letI := (iterDoubleDual E k).instGroup
      letI := (iterDoubleDual E k).instSpace
      E.carrier →L[ℂ] (iterDoubleDual E k).carrier
  | 0 =>
    letI := E.instGroup
    letI := E.instSpace
    ContinuousLinearMap.id ℂ E.carrier
  | k + 1 =>
    let prev := iterDoubleDual E k
    letI := E.instGroup
    letI := E.instSpace
    letI := prev.instGroup
    letI := prev.instSpace
    (NormedSpace.inclusionInDoubleDual ℂ prev.carrier).comp (evenDualInclusion E k)

/-- Continuous point-evaluation functional `f ↦ f x` on `C(Q, ℂ)`. -/
noncomputable def pointEval {Q : Type} [TopologicalSpace Q] [CompactSpace Q] (x : Q) :
    StrongDual ℂ C(Q, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by simpa [one_mul] using ContinuousMap.norm_coe_le_norm f x)

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
       (A : V →L[ℂ] V) (hA : IsStarNormal A) (k : ℕ),
      let E : ComplexSeminormedSpace := ⟨C(spectrum ℂ A, ℂ), inferInstance, inferInstance⟩
      letI := (iterDoubleDual E k).instGroup
      letI := (iterDoubleDual E k).instSpace
      ∃ Φ : (iterDoubleDual E k).carrier →L[ℂ] (V →L[ℂ] V),
        (∀ f : C(spectrum ℂ A, ℂ), Φ (evenDualInclusion E k f) = cfcHom (R := ℂ) hA f) ∧
        ‖Φ‖ = 1) ∧
    (∃ Λ : StrongDual ℂ (StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)),
      ¬ ∃ g : Set.Icc (0 : ℝ) 1 → ℂ, Measurable g ∧ ∀ x : Set.Icc (0 : ℝ) 1, Λ (pointEval x) = g x) := by
  sorry

end OMA.S_mo_458050
