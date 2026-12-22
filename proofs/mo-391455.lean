import OMAStatements.S_mo_391455

open scoped TensorProduct
open OMA.S_mo_391455
open Coalgebra HopfAlgebra Bialgebra LinearMap WithConv

namespace OMA.RibbonAux

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

private abbrev s : H →ₗ[k] H := antipode k
private abbrev d : H →ₗ[k] H ⊗[k] H := comul
private abbrev e : H →ₗ[k] k := counit
private abbrev flip : H ⊗[k] H ≃ₐ[k] H ⊗[k] H := Algebra.TensorProduct.comm k H H

private noncomputable def contract : H ⊗[k] H →ₗ[k] H :=
  (LinearMap.mul' k H).comp ((s (k := k)).rTensor H)

private theorem contract_tmul (a b : H) :
    contract (a ⊗ₜ[k] b) = s (k := k) a * b := rfl

private theorem drinfeld_eq (X : H ⊗[k] H) :
    drinfeldU X = contract (flip X) := rfl

private noncomputable def leftE : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (counitAlgHom k H) (AlgHom.id k H))

private noncomputable def rightE : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (counitAlgHom k H))

private theorem leftE_tmul (a b : H) : leftE (a ⊗ₜ[k] b) = e (k := k) a • b := rfl

private theorem rightE_tmul (a b : H) : rightE (a ⊗ₜ[k] b) = e (k := k) b • a := rfl

private noncomputable def middleE : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
  Algebra.TensorProduct.map rightE (AlgHom.id k H)

private theorem middleE_tmul (z : H ⊗[k] H) (c : H) :
    middleE (z ⊗ₜ[k] c) = rightE z ⊗ₜ[k] c := rfl

private theorem leftE_d (a : H) : leftE (d (k := k) a) = a := by
  change TensorProduct.lid k H ((e (k := k)).rTensor H (d (k := k) a)) = a
  rw [rTensor_counit_comul]
  simp

private theorem rightE_d (a : H) : rightE (d (k := k) a) = a := by
  change TensorProduct.rid k H ((e (k := k)).lTensor H (d (k := k) a)) = a
  rw [lTensor_counit_comul]
  simp

private theorem r₁₂_tmul (a b : H) : R₁₂ k H (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ⊗ₜ[k] 1 := rfl
private theorem r₂₃_tmul (a b : H) : R₂₃ k H (a ⊗ₜ[k] b) = (1 ⊗ₜ[k] a) ⊗ₜ[k] b := by
  simp [R₂₃, Algebra.TensorProduct.includeRight_apply]
private theorem r₁₃_tmul (a b : H) : R₁₃ k H (a ⊗ₜ[k] b) = (a ⊗ₜ[k] 1) ⊗ₜ[k] b := rfl

private theorem middle_first (X : H ⊗[k] H) :
    middleE ((d (k := k) (H := H)).rTensor H X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | tmul a b => simp only [rTensor_tmul, middleE_tmul, rightE_d]

private theorem middle_assoc (a : H) (Z : H ⊗[k] H) :
    middleE ((Algebra.TensorProduct.assoc k k k H H H).symm (a ⊗ₜ[k] Z)) =
      a ⊗ₜ[k] leftE Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [TensorProduct.tmul_add, hX, hY]
  | tmul b c =>
    simp [middleE_tmul, rightE_tmul, leftE_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

private theorem middle_second (X : H ⊗[k] H) :
    middleE ((Algebra.TensorProduct.assoc k k k H H H).symm ((d (k := k) (H := H)).lTensor H X)) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | tmul a b => simp only [lTensor_tmul, middle_assoc, leftE_d]

private theorem middle₁₃ (X : H ⊗[k] H) : middleE (R₁₃ k H X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp [R₁₃]
  | add X Y hX hY => simpa [R₁₃] using congrArg₂ (· + ·) hX hY
  | tmul a b => simp [r₁₃_tmul, middleE_tmul, rightE_tmul]

private theorem middle₂₃ (X : H ⊗[k] H) : middleE (R₂₃ k H X) = 1 ⊗ₜ[k] leftE X := by
  induction X using TensorProduct.induction_on with
  | zero => simp [R₂₃]
  | add X Y hX hY => simpa [R₂₃, TensorProduct.tmul_add] using congrArg₂ (· + ·) hX hY
  | tmul a b =>
    simp [r₂₃_tmul, middleE_tmul, rightE_tmul, leftE_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

private theorem middle₁₂ (X : H ⊗[k] H) : middleE (R₁₂ k H X) = rightE X ⊗ₜ[k] 1 := by
  induction X using TensorProduct.induction_on with
  | zero => simp [R₁₂]
  | add X Y hX hY => simpa [R₁₂, TensorProduct.add_tmul] using congrArg₂ (· + ·) hX hY
  | tmul a b => simp only [r₁₂_tmul, middleE_tmul]

private theorem normalized {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    leftE R = 1 ∧ rightE R = 1 := by
  have h := congrArg (middleE (k := k) (H := H)) qt.comul_tensor_id
  rw [middle_first, map_mul, middle₁₃, middle₂₃] at h
  have hl : (1 : H) ⊗ₜ[k] leftE R = 1 :=
    qt.isUnit_R.mul_left_cancel (h.symm.trans (mul_one R).symm)
  have h := congrArg (middleE (k := k) (H := H)) qt.id_tensor_comul
  rw [middle_second, map_mul, middle₁₃, middle₁₂] at h
  have hr : rightE R ⊗ₜ[k] (1 : H) = 1 :=
    qt.isUnit_R.mul_left_cancel (h.symm.trans (mul_one R).symm)
  exact ⟨by simpa [leftE_tmul] using congrArg (leftE (k := k)) hl,
    by simpa [rightE_tmul] using congrArg (rightE (k := k)) hr⟩

private theorem contract_d (a : H) :
    contract (d (k := k) a) = algebraMap k H (e (k := k) a) :=
  mul_antipode_rTensor_comul_apply (R := k) a

private abbrev sLeft : H ⊗[k] H →ₗ[k] H ⊗[k] H := (s (k := k)).rTensor H
private abbrev sBoth : H ⊗[k] H →ₗ[k] H ⊗[k] H := TensorProduct.map s s

private noncomputable def lastContract : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (TensorProduct.map s contract).comp
    (TensorProduct.assoc k H H H).toLinearMap

private theorem lastContract_tmul (a b c : H) :
    lastContract ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = s (k := k) a ⊗ₜ[k] (s (k := k) b * c) := rfl

private theorem firstContract_d (X : H ⊗[k] H) :
    contract.rTensor H ((d (k := k) (H := H)).rTensor H X) = 1 ⊗ₜ[k] leftE X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [TensorProduct.tmul_add, hX, hY]
  | tmul a b =>
    simp [contract_d, leftE_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

private theorem lastContract_assoc (a : H) (X : H ⊗[k] H) :
    lastContract ((Algebra.TensorProduct.assoc k k k H H H).symm (a ⊗ₜ[k] X)) =
      s (k := k) a ⊗ₜ[k] contract X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [TensorProduct.tmul_add, hX, hY]
  | tmul b c =>
    simp [lastContract_tmul, contract_tmul]

private theorem lastContract_d (X : H ⊗[k] H) :
    lastContract ((Algebra.TensorProduct.assoc k k k H H H).symm ((d (k := k) (H := H)).lTensor H X)) =
      s (k := k) (rightE X) ⊗ₜ[k] 1 := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [TensorProduct.add_tmul, hX, hY]
  | tmul a b =>
    simp [lastContract_assoc, contract_d, rightE_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul]

private theorem firstContract_mul (X Y : H ⊗[k] H) :
    contract.rTensor H (R₁₃ k H X * R₂₃ k H Y) = sLeft X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp [R₁₃]
  | add X Z hX hZ =>
    simp only [R₁₃, map_add, add_mul] at *
    rw [hX, hZ]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [R₂₃]
    | add Y Z hY hZ =>
      simp only [R₂₃, map_add, mul_add] at *
      rw [hY, hZ]
    | tmul c f =>
      simp [r₁₃_tmul, r₂₃_tmul, Algebra.TensorProduct.tmul_mul_tmul, contract_tmul, sLeft]

private theorem lastContract_mul (X Y : H ⊗[k] H) :
    lastContract (R₁₃ k H X * R₁₂ k H Y) = sBoth Y * sLeft X := by
  induction X using TensorProduct.induction_on with
  | zero => simp [R₁₃]
  | add X Z hX hZ =>
    simp only [R₁₃, map_add, add_mul, mul_add] at *
    rw [hX, hZ]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [R₁₂]
    | add Y Z hY hZ =>
      simp only [R₁₂, map_add, add_mul, mul_add] at *
      rw [hY, hZ]
    | tmul c f =>
      simp [r₁₃_tmul, r₁₂_tmul, Algebra.TensorProduct.tmul_mul_tmul, lastContract_tmul,
        sBoth, sLeft, antipode_mul_antidistrib]

private theorem inverse_relations {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    sLeft R * R = 1 ∧ R * sLeft R = 1 ∧ sBoth R = R := by
  have ⟨hl, hr⟩ := normalized qt
  have h₁ := congrArg (contract.rTensor H) qt.comul_tensor_id
  rw [firstContract_d, firstContract_mul, hl, ← Algebra.TensorProduct.one_def] at h₁
  have h₂ := congrArg (lastContract (k := k) (H := H)) qt.id_tensor_comul
  rw [lastContract_d, lastContract_mul, hr, antipode_one, ← Algebra.TensorProduct.one_def] at h₂
  have h₃ : sBoth R = R := by
    calc
      sBoth R = sBoth R * (sLeft R * R) := by rw [← h₁, mul_one]
      _ = R := by rw [← mul_assoc, ← h₂, one_mul]
  exact ⟨h₁.symm, by simpa [h₃] using h₂.symm, h₃⟩

private theorem flip_flip (X : H ⊗[k] H) : flip (flip X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | tmul a b => rfl

private theorem contract_mul_tmul (X : H ⊗[k] H) (a b : H) :
    contract (X * (a ⊗ₜ[k] b)) = s (k := k) a * contract X * b := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY, add_mul, mul_add]
  | tmul x y =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, contract_tmul, antipode_mul_antidistrib, mul_assoc]

private theorem contract_comul_mul (a : H) (X : H ⊗[k] H) :
    contract (d (k := k) a * X) = algebraMap k H (e (k := k) a) * contract X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY, mul_add]
  | tmul x y =>
    rw [contract_mul_tmul, contract_d, contract_tmul, ← mul_assoc,
      ← Algebra.commutes, mul_assoc]

private theorem s_algebraMap (c : k) : s (k := k) (algebraMap k H c) = algebraMap k H c := by
  simp [Algebra.algebraMap_eq_smul_one, antipode_one]

private theorem drinfeld_intertwines {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) (x : H) :
    drinfeldU R * x = s (k := k) (s (k := k) x) * drinfeldU R := by
  let u := drinfeldU R
  let op : H →ₗ[k] Hᵐᵒᵖ := (MulOpposite.opLinearEquiv k).toLinearMap
  let f := toConv (op.comp (mulLeft k u))
  let g := toConv (op.comp s)
  let j := toConv (op.comp (s.comp s))
  let f' := toConv (op.comp ((mulRight k u).comp (s.comp s)))
  have hj : g * j = 1 := by
    ext a
    let r := ℛ k a
    rw [r.convMul_apply]
    apply (MulOpposite.opLinearEquiv k).symm.injective
    simp only [map_sum]
    change (∑ i ∈ r.index, s (k := k) (s (k := k) (r.right i)) * s (k := k) (r.left i)) =
      algebraMap k H (e (k := k) a)
    simp_rw [← antipode_mul_antidistrib, ← map_sum,
      sum_mul_antipode_eq_algebraMap_counit r, s_algebraMap]
  have hf : f * g = f' * g := by
    ext a
    let r := ℛ k a
    rw [r.convMul_apply, r.convMul_apply]
    apply (MulOpposite.opLinearEquiv k).symm.injective
    simp only [map_sum]
    change (∑ i ∈ r.index, s (k := k) (r.right i) * (u * r.left i)) =
      ∑ i ∈ r.index, s (k := k) (r.right i) * (s (k := k) (s (k := k) (r.left i)) * u)
    have h := congrArg (fun Z => contract (flip Z)) (qt.mul_comul_eq a)
    change contract (flip (R * d (k := k) a)) = contract (flip (flip (d (k := k) a) * R)) at h
    simp only [map_mul (flip (k := k) (H := H)), flip_flip, contract_comul_mul] at h
    change contract (flip R * flip (d (k := k) a)) =
      algebraMap k H (e (k := k) a) * u at h
    rw [show d (k := k) a = ∑ i ∈ r.index, r.left i ⊗ₜ[k] r.right i from r.eq.symm] at h
    simp only [map_sum, Algebra.TensorProduct.comm_tmul, Finset.mul_sum, contract_mul_tmul,
      ← drinfeld_eq, mul_assoc] at h
    rw [h]
    simp_rw [← mul_assoc, ← antipode_mul_antidistrib, ← Finset.sum_mul, ← map_sum,
      sum_antipode_mul_eq_algebraMap_counit r, s_algebraMap]
  have hh : f = f' := by
    simpa only [mul_assoc, hj, mul_one] using congrArg (· * j) hf
  exact congrArg (fun z : WithConv (H →ₗ[k] Hᵐᵒᵖ) => MulOpposite.unop (z.ofConv x)) hh

private theorem drinfeld_mul_tmul (X : H ⊗[k] H) (a b : H) :
    drinfeldU (X * (a ⊗ₜ[k] b)) = s (k := k) b * drinfeldU X * a := by
  rw [drinfeld_eq, map_mul, Algebra.TensorProduct.comm_tmul, contract_mul_tmul, drinfeld_eq]

private theorem drinfeld_unit {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    IsUnit (drinfeldU R) := by
  let u := drinfeldU R
  let t : H ⊗[k] H →ₗ[k] H := (LinearMap.mul' k H).comp
    ((TensorProduct.map LinearMap.id (s.comp s)).comp (flip (k := k) (H := H)).toLinearMap)
  have ht (X : H ⊗[k] H) : drinfeldU (R * sLeft (sBoth X)) = u * t X := by
    induction X using TensorProduct.induction_on with
    | zero => simp [drinfeld_eq]
    | add X Y hX hY =>
      simp only [drinfeld_eq, map_add, mul_add] at *
      rw [hX, hY]
    | tmul a b =>
      change drinfeldU (R * (s (k := k) (s (k := k) a) ⊗ₜ[k] s (k := k) b)) =
        u * (b * s (k := k) (s (k := k) a))
      rw [drinfeld_mul_tmul, ← drinfeld_intertwines qt, mul_assoc]
  have h := ht R
  have ⟨_, hp, hs⟩ := inverse_relations qt
  have h1 : u * t R = 1 := by
    rw [hs, hp] at h
    simpa [drinfeld_eq, Algebra.TensorProduct.one_def, contract_tmul, antipode_one] using h.symm
  have h2 : s (k := k) (s (k := k) (t R)) * u = 1 :=
    (drinfeld_intertwines qt (t R)).symm.trans h1
  have h3 : t R = s (k := k) (s (k := k) (t R)) := by
    rw [← mul_one (s (k := k) (s (k := k) (t R))), ← h1, ← mul_assoc, h2, one_mul]
  exact ⟨⟨u, t R, h1, h3 ▸ h2⟩, rfl⟩

private theorem drinfeld_counit {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    e (k := k) (drinfeldU R) = 1 := by
  have h (X : H ⊗[k] H) : e (k := k) (drinfeldU X) = e (k := k) (leftE X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp [drinfeld_eq]
    | add X Y hX hY => simp [drinfeld_eq] at *; rw [hX, hY]
    | tmul a b =>
      simp [drinfeld_eq, contract_tmul, leftE_tmul, smul_eq_mul, mul_comm]
  rw [h, (normalized qt).1, counit_one]

private theorem contract_monodromy {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    contract (flip R * R) = drinfeldU R * s (k := k) (drinfeldU R) := by
  have h (X : H ⊗[k] H) :
      contract (flip R * X) = s (k := k) (drinfeldU X) * drinfeldU R := by
    induction X using TensorProduct.induction_on with
    | zero => simp [drinfeld_eq]
    | add X Y hX hY =>
      simp only [drinfeld_eq, map_add, mul_add, add_mul] at *
      rw [hX, hY]
    | tmul a b =>
      rw [contract_mul_tmul, ← drinfeld_eq]
      change s (k := k) a * drinfeldU R * b =
        s (k := k) (s (k := k) b * a) * drinfeldU R
      rw [mul_assoc, drinfeld_intertwines qt b, antipode_mul_antidistrib, mul_assoc]
  have fixU : s (k := k) (s (k := k) (drinfeldU R)) = drinfeldU R :=
    (drinfeld_unit qt).mul_right_cancel (drinfeld_intertwines qt (drinfeldU R)).symm
  rw [h, drinfeld_intertwines qt (s (k := k) (drinfeldU R)), fixU]

private theorem ax2_identity {R : H ⊗[k] H} (qt : IsQuasitriangular k H R)
    {v : H} (hv : Ax2 qt v) :
    s (k := k) v * v =
      algebraMap k H (e (k := k) v) * (drinfeldU R * s (k := k) (drinfeldU R)) := by
  let Q : (H ⊗[k] H)ˣ :=
    ((qt.isUnit_R.map (flip (k := k) (H := H)).toRingHom).mul qt.isUnit_R).unit
  change d (k := k) v = (↑(Q⁻¹) : H ⊗[k] H) * (v ⊗ₜ[k] v) at hv
  have hv' : (flip R * R) * d (k := k) v = v ⊗ₜ[k] v := by
    change (↑Q : H ⊗[k] H) * d (k := k) v = _
    rw [hv, ← mul_assoc, Units.mul_inv, one_mul]
  have h₁ : R * d (k := k) v = flip (d (k := k) v) * R := qt.mul_comul_eq v
  have h₂ : flip R * flip (d (k := k) v) = d (k := k) v * flip R := by
    simpa only [map_mul, flip_flip] using congrArg (flip (k := k) (H := H)) h₁
  rw [mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc] at hv'
  rw [← contract_tmul, ← hv', contract_comul_mul, contract_monodromy qt]

end OMA.RibbonAux

open OMA.RibbonAux in
theorem OMA.solution : type_of% @OMA.S_mo_391455.main := by
  intro k H _ _ _ R qt v _
  have hu := drinfeld_counit qt
  have hS : IsUnit (s (k := k) (drinfeldU R)) :=
    ((drinfeld_unit qt).map (antipodeAlgHomOp k H)).unop
  constructor
  · rintro ⟨h₁, h₂⟩
    change v ^ 2 = drinfeldU R * s (k := k) (drinfeldU R) at h₁
    have hv : IsUnit v := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
      (h₁.symm ▸ (drinfeld_unit qt).mul hS)
    have h := ax2_identity qt h₂
    have he₂ : e (k := k) v * e (k := k) v = 1 := by
      simpa [pow_two, hu] using congrArg (e (k := k) (H := H)) h₁
    have he : e (k := k) v = 1 := by
      have he' : e (k := k) v * e (k := k) v = e (k := k) v := by
        simpa [hu] using congrArg (e (k := k) (H := H)) h
      exact he'.symm.trans he₂
    change s (k := k) v = v
    apply hv.mul_right_cancel
    simpa [he, ← h₁, pow_two] using h
  · rintro ⟨h₂, h₃, h₄⟩
    change e (k := k) v = 1 at h₃
    change s (k := k) v = v at h₄
    simpa [Ax1, pow_two, h₃, h₄] using ax2_identity qt h₂
