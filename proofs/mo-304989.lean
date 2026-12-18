import OMAStatements.S_mo_304989
import Mathlib

open OMA.S_mo_304989 in
theorem OMA.solution : type_of% @OMA.S_mo_304989.main := by
  intro k A M _ _ _ _ _ _ ρ
  let τ : Module.End k M →ₗ[k] Module.Dual k A :=
    LinearMap.mk₂ k (fun t a => LinearMap.trace k M (ρ a * t))
      (by intros; simp [mul_add, map_add])
      (by intros; simp [map_smul])
      (by intros; simp [add_mul, map_add])
      (by intros; simp [map_smul])
  refine ⟨τ, fun t a => rfl, ?_, fun a => by simp [τ]⟩
  intro n f x
  ext a
  simp only [dDual, dEnd, delta, τ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.smul_apply,
    LinearMap.compMultilinearMap_apply, LinearMap.mk₂_apply, map_add, map_sum, map_smul, map_mul,
    LinearMap.sum_apply]
  rw [mul_assoc (ρ (x (Fin.last n))), LinearMap.trace_mul_comm k (ρ (x (Fin.last n)))]
  congr 3
