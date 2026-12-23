import OMAStatements.S_mo_284464
import Mathlib
open OMA.S_mo_284464 TensorProduct LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_284464.main := by
  classical
  intro R M I _ _ _
  refine ⟨fun h N _ _ => ?_, fun h P _ _ => h _⟩
  let inc : (∀ i, N i) →ₗ[R] I → ∀ i, N i := pi fun i => (single R N i).comp (proj i)
  have hi : Function.Injective (map (LinearMap.id (M := M)) inc) := Function.LeftInverse.injective (g := map LinearMap.id (pi fun i => (proj i).comp (proj i))) fun t => by
    rw [← comp_apply, ← map_comp, id_comp, show (pi fun i => (proj i).comp (proj i)) ∘ₗ inc = LinearMap.id by ext; simp [inc], map_id, id_apply]
  have e : (pi fun i => map LinearMap.id (single R N i) ∘ₗ proj i) ∘ₗ comparison (R := R) (M := M) N = comparison (fun _ => ∀ i, N i) ∘ₗ map LinearMap.id inc := TensorProduct.ext' fun m p => funext fun i => by simp [comparison, inc]
  exact Function.Injective.of_comp (f := pi fun i => map (LinearMap.id (M := M)) (single R N i) ∘ₗ proj i) (by rw [← coe_comp, e, coe_comp]; exact (h _).comp hi)
