import OMAStatements.S_mo_120873
import Mathlib

namespace OMA.W240

open scoped TensorProduct

noncomputable def coordFun (c : Fin 3 → Fin 3) : (⨂[ℂ] _ : Fin 3, (Fin 3 → ℂ)) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap (fun i => LinearMap.proj (c i)))

lemma coordFun_tprod (c : Fin 3 → Fin 3) (x : Fin 3 → (Fin 3 → ℂ)) :
    coordFun c (PiTensorProduct.tprod ℂ x) = x 0 (c 0) * x 1 (c 1) * x 2 (c 2) := by
  simp [coordFun, Fin.prod_univ_three]

end OMA.W240

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_120873.main := by
  rintro ⟨f, hf⟩
  let e0 : Fin 3 → ℂ := Pi.single 0 1
  let e1 : Fin 3 → ℂ := Pi.single 2 1
  let v : Fin 3 → (Fin 3 → ℂ) := ![e0, e0, e1]
  have h0 : f (fun i => v i ⊗ₜ[ℂ] v i) = 0 :=
    f.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp [v]) (by decide)
  rw [hf] at h0
  have h1 := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (OMA.W240.coordFun ![0, 0, 2]) (OMA.W240.coordFun ![2, 0, 0])) h0
  simp [OMA.S_mo_120873.component, OMA.S_mo_120873.young, OMA.W240.coordFun_tprod, v, e0, e1,
    Equiv.swap_apply_def] at h1
