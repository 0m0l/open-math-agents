import OMAStatements.S_mo_360554
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_360554.Aux
open MeasureTheory

theorem emb (k : ℕ) : MeasurableEmbedding (fun x : Fin k → ℝ => (⟨k, x⟩ : OMA.S_mo_360554.Config)) where
  injective := fun x y h => by simpa using h
  measurable := by
    intro S hS
    exact (MeasurableSpace.measurableSet_iInf.1 hS) k
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 (fun a => ?_)
    change MeasurableSet ((fun y : Fin a → ℝ => (⟨a, y⟩ : OMA.S_mo_360554.Config)) ⁻¹' _)
    by_cases h : a = k
    · subst h
      rwa [Set.preimage_image_eq _ (fun x y h => by simpa using h)]
    · convert MeasurableSet.empty
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨z, -, hz⟩
      exact h (congrArg Sigma.fst hz).symm

theorem key (r : NNReal) (T τ : ℝ) (n : ℕ) :
    OMA.S_mo_360554.scanMeasure r T (OMA.S_mo_360554.scanEvent T τ n) =
      ∑' k : ℕ, OMA.S_mo_360554.weight r T k *
        OMA.S_mo_360554.sampleLaw T k {x | OMA.S_mo_360554.window T τ n k x} := by
  unfold OMA.S_mo_360554.scanMeasure
  rw [Measure.sum_apply_of_countable]
  congr 1
  funext k
  rw [Measure.smul_apply, (emb k).map_apply, smul_eq_mul]
  rfl

end OMA.S_mo_360554.Aux

theorem OMA.solution : type_of% @OMA.S_mo_360554.main :=
  fun r T τ n _ _ => OMA.S_mo_360554.Aux.key r T τ n
