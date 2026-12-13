import OMAStatements.S_mo_463165

open OMA.S_mo_463165
open scoped TensorProduct
open Matrix

namespace OMA.P_mo_463165

theorem comm_eq : commutator (GL (Fin 2) ℝ) =
    (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℝ →* ℝˣ).ker := by
  apply le_antisymm (Abelianization.commutator_subset_ker _)
  intro x hx
  have hd : Matrix.GeneralLinearGroup.det x = 1 := hx
  let y : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨x.val, by exact congrArg Units.val hd⟩
  let f : Matrix.SpecialLinearGroup (Fin 2) ℝ →* GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.toGL
  have hy : y ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) (by norm_num) (by norm_num)]
    exact Subgroup.mem_top _
  have hfy : f y = x := Units.ext rfl
  have hm := Subgroup.mem_map_of_mem f hy
  rw [hfy, map_commutator_eq] at hm
  exact (Subgroup.commutator_mono (show f.range ≤ ⊤ from le_top)
    (show f.range ≤ ⊤ from le_top)) hm

noncomputable def flog : Additive ℝˣ →+ ℝ where
  toFun u := Real.log (u.toMul : ℝ)
  map_zero' := Real.log_one
  map_add' u v := Real.log_mul u.toMul.ne_zero v.toMul.ne_zero

noncomputable def gexp : ℝ →+ Additive ℝˣ where
  toFun r := Additive.ofMul (Units.mk0 (Real.exp r) (Real.exp_ne_zero r))
  map_zero' := by
    change Units.mk0 (Real.exp 0) (Real.exp_ne_zero 0) = 1
    apply Units.ext
    exact Real.exp_zero
  map_add' r s := by
    change Units.mk0 (Real.exp (r + s)) (Real.exp_ne_zero (r + s)) =
      Units.mk0 (Real.exp r) (Real.exp_ne_zero r) * Units.mk0 (Real.exp s) (Real.exp_ne_zero s)
    apply Units.ext
    exact Real.exp_add r s

theorem log_exp_eq (r : ℝ) : flog (gexp r) = r := Real.log_exp r

theorem exp_log_double (u : Additive ℝˣ) :
    gexp (flog u) + gexp (flog u) = u + u := by
  change (gexp (flog u)).toMul * (gexp (flog u)).toMul = u.toMul * u.toMul
  apply Units.ext
  change Real.exp (Real.log (u.toMul : ℝ)) * Real.exp (Real.log (u.toMul : ℝ)) =
    (u.toMul : ℝ) * (u.toMul : ℝ)
  rw [Real.exp_log_eq_abs u.toMul.ne_zero, ← abs_mul, abs_of_nonneg (mul_self_nonneg _)]

noncomputable def tensorEquiv :
    TensorProduct ℤ (Additive ℝˣ) ℝ ≃+ TensorProduct ℤ ℝ ℝ := by
  let f := TensorProduct.map flog.toIntLinearMap (LinearMap.id : ℝ →ₗ[ℤ] ℝ)
  let g := TensorProduct.map gexp.toIntLinearMap (LinearMap.id : ℝ →ₗ[ℤ] ℝ)
  refine { toFun := f, invFun := g, map_add' := map_add f, left_inv := ?_, right_inv := ?_ }
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u r =>
      simp only [f, g, TensorProduct.map_tmul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.id_coe, id_eq]
      calc
        gexp (flog u) ⊗ₜ[ℤ] r =
            gexp (flog u) ⊗ₜ[ℤ] (r/2 + r/2) := by ring_nf
        _ = (gexp (flog u) + gexp (flog u)) ⊗ₜ[ℤ] (r/2) := by
          rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
        _ = (u + u) ⊗ₜ[ℤ] (r/2) := by rw [exp_log_double]
        _ = u ⊗ₜ[ℤ] (r/2 + r/2) := by
          rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
        _ = u ⊗ₜ[ℤ] r := by ring_nf
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r s =>
      simp [f, g, TensorProduct.map_tmul, log_exp_eq]
    | add x y hx hy => simp only [map_add, hx, hy]

end OMA.P_mo_463165

open OMA.P_mo_463165

theorem OMA.solution : type_of% @OMA.S_mo_463165.main := by
  refine ⟨comm_eq, ?_⟩
  let d : GL (Fin 2) ℝ →* ℝˣ := Matrix.GeneralLinearGroup.det
  let e : Abelianization (GL (Fin 2) ℝ) ≃* ℝˣ :=
    (QuotientGroup.quotientMulEquivOfEq comm_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective d Matrix.GeneralLinearGroup.det_surjective)
  let et := TensorProduct.congr e.toAdditive.toIntLinearEquiv (LinearEquiv.refl ℤ ℝ)
  exact ⟨(groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℝ (GL (Fin 2) ℝ) ℝ)).trans
    (et.toAddEquiv.trans tensorEquiv)⟩
