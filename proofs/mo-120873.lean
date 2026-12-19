import OMAStatements.S_mo_120873

open scoped TensorProduct
open OMA.S_mo_120873

private def basisVector (i : Fin 3) : V :=
  fun j => if i = j then 1 else 0

private def diagonalCoefficient : Cube →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift <|
    (MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap
      (fun i => LinearMap.proj i)

private def coefficient : Cube ⊗[ℂ] Cube →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map diagonalCoefficient diagonalCoefficient

private theorem diagonalCoefficient_tprod (v : Fin 3 → V) :
    diagonalCoefficient (PiTensorProduct.tprod ℂ v) = ∏ i, v i i := by
  simp [diagonalCoefficient]

private theorem component_not_alternating :
    coefficient (component (basisVector ∘ Equiv.swap (1 : Fin 3) 2)
        (basisVector ∘ Equiv.swap (1 : Fin 3) 2)) ≠
      -coefficient (component basisVector basisVector) := by
  intro he
  simp only [component, coefficient, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    smul_eq_mul, young, map_add, map_sub, diagonalCoefficient_tprod] at he
  simp (disch := decide) only [Fin.prod_univ_three, basisVector,
    Function.comp_apply, if_pos, if_neg] at he
  norm_num at he

theorem OMA.solution : type_of% @OMA.S_mo_120873.main := by
  rintro ⟨f, hf⟩
  have h := (coefficient.compAlternatingMap f).map_swap
    (fun i => basisVector i ⊗ₜ[ℂ] basisVector i)
    (show (1 : Fin 3) ≠ 2 by decide)
  change coefficient (f (fun i => (basisVector ∘ Equiv.swap (1 : Fin 3) 2) i ⊗ₜ[ℂ]
    (basisVector ∘ Equiv.swap (1 : Fin 3) 2) i)) =
    -coefficient (f (fun i => basisVector i ⊗ₜ[ℂ] basisVector i)) at h
  rw [hf, hf] at h
  exact component_not_alternating h
