import OMAStatements.S_mo_284204

open OMA.S_mo_284204

namespace OMA.P_mo_284204

open scoped TensorProduct Coalgebra
open Coalgebra Bialgebra HopfAlgebra

private lemma sum_smul_counit {k H : Type} [Field k] [Ring H] [HopfAlgebra k H]
    {a : H} (r : Coalgebra.Repr k a (H × H)) :
    ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = a := by
  have h := congr_arg (TensorProduct.rid k H) (sum_tmul_counit_eq (R := k) r)
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h

section HopfLemmas

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H]

private noncomputable def S : H →ₗ[k] H := antipode k

private noncomputable def S2 : H →ₗ[k] H := (S k H).comp (S k H)

private lemma S2_apply (x : H) : S2 k H x = antipode k (antipode k x) := rfl

private lemma S2_one : S2 k H 1 = 1 := by
  simp [S2_apply]

private lemma S2_mul (x y : H) : S2 k H (x * y) = S2 k H x * S2 k H y := by
  simp [S2_apply, antipode_mul_antidistrib]

private noncomputable def S2AlgHom : H →ₐ[k] H :=
  AlgHom.ofLinearMap (S2 k H) (S2_one k H) (S2_mul k H)

private lemma toLinearMap_S2AlgHom : (S2AlgHom k H).toLinearMap = S2 k H := rfl

private lemma antipode_comul_aux :
    let G : H →ₗ[k] H ⊗[k] H :=
      (TensorProduct.map (S k H) (S k H)).comp
        ((TensorProduct.comm k H H).toLinearMap.comp (comul (R := k) (A := H)))
    WithConv.toConv G * WithConv.toConv (comul (R := k) (A := H)) = 1 := by
  intro G
  apply WithConv.ext
  ext a
  simp only [LinearMap.convMul_apply, LinearMap.convOne_apply, WithConv.ofConv_toConv]
  let mulH2 : (H ⊗[k] H) →ₗ[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H := LinearMap.mul k (H ⊗[k] H)
  let F2 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    TensorProduct.lift
      { toFun := fun y =>
          TensorProduct.lift
            { toFun := fun z1 =>
                { toFun := fun z2 => (antipode k y * z1) ⊗ₜ[k] z2
                  map_add' := fun u v => by simp [TensorProduct.tmul_add]
                  map_smul' := fun r u => by simp [TensorProduct.tmul_smul] }
              map_add' := fun u v => by ext z2; simp [mul_add, TensorProduct.add_tmul]
              map_smul' := fun r u => by ext z2; simp [TensorProduct.smul_tmul] }
        map_add' := fun u v => by
          ext z1 z2; simp [add_mul, TensorProduct.add_tmul]
        map_smul' := fun r u => by
          ext z1 z2; simp [TensorProduct.smul_tmul] }
  have hF2_assoc : ∀ t : (H ⊗[k] H) ⊗[k] H,
      F2 (TensorProduct.assoc k H H H t) =
        ((LinearMap.mul' k H).comp ((antipode k).rTensor H)).rTensor H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul xy z =>
      induction xy using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
      | tmul x y => simp [F2]
  have hF2_comul : ∀ w : H, F2 ((comul (R := k)).lTensor H (comul (R := k) w)) = 1 ⊗ₜ[k] w := by
    intro w
    rw [← coassoc_apply (R := k) w, hF2_assoc]
    have h1 : ∀ t : H ⊗[k] H,
        (((LinearMap.mul' k H).comp ((antipode k).rTensor H)).rTensor H)
          ((comul (R := k)).rTensor H t) =
        ((LinearMap.mul' k H).comp (((antipode k).rTensor H).comp (comul (R := k)))).rTensor H t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul x y => simp
    rw [h1 (comul (R := k) w), HopfAlgebra.mul_antipode_rTensor_comul]
    have h2 : ((Algebra.linearMap k H).comp (counit (R := k))).rTensor H (comul (R := k) w) =
        (Algebra.linearMap k H).rTensor H ((counit (R := k)).rTensor H (comul (R := k) w)) := by
      rw [LinearMap.rTensor_comp]
      rfl
    rw [h2, rTensor_counit_comul]
    simp
  let F1 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    TensorProduct.lift
      { toFun := fun x =>
          TensorProduct.lift
            { toFun := fun y =>
                (LinearMap.mulLeft k (1 ⊗ₜ[k] antipode k x)).comp
                  ((LinearMap.mulLeft k (antipode k y ⊗ₜ[k] (1 : H))).comp (comul (R := k)))
              map_add' := fun u v => by
                ext z; simp [TensorProduct.add_tmul, add_mul, mul_add]
              map_smul' := fun r u => by
                ext z; simp [TensorProduct.smul_tmul] }
        map_add' := fun u v => by
          ext y z; simp [TensorProduct.tmul_add, add_mul]
        map_smul' := fun r u => by
          ext y z; simp [TensorProduct.tmul_smul] }
  have hF1_eq_lhs : ∀ t : H ⊗[k] H,
      F1 (TensorProduct.assoc k H H H ((comul (R := k)).rTensor H t)) =
        LinearMap.mul' k (H ⊗[k] H) (TensorProduct.map G (comul (R := k)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x z =>
      have hx := (ℛ k x).eq
      have hz := (ℛ k z).eq
      rw [LinearMap.rTensor_tmul, ← hx, TensorProduct.sum_tmul, map_sum, map_sum]
      simp only [TensorProduct.assoc_tmul, F1, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        TensorProduct.map_tmul, G, S, LinearEquiv.coe_coe, ← hx, map_sum,
        TensorProduct.comm_tmul, LinearMap.mul'_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hF1_lTensor : ∀ x w : H,
      F1 (x ⊗ₜ[k] comul (R := k) w) = 1 ⊗ₜ[k] (antipode k x * w) := by
    intro x w
    have hF1_F2 : ∀ t : H ⊗[k] H,
        F1 (x ⊗ₜ[k] t) = (1 ⊗ₜ[k] antipode k x) * F2 ((comul (R := k)).lTensor H t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [TensorProduct.tmul_add, mul_add, hu, hv]
      | tmul y z =>
        have hz := (ℛ k z).eq
        simp only [F1, F2, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.lTensor_tmul, ← hz,
          TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hF1_F2, hF2_comul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [← hF1_eq_lhs (comul (R := k) a), coassoc_apply (R := k) a]
  have ha := (ℛ k a).eq
  rw [← ha, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, hF1_lTensor, ← TensorProduct.tmul_sum,
    sum_antipode_mul_eq_algebraMap_counit (ℛ k a)]
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]

private lemma antipode_comul (a : H) :
    comul (R := k) (antipode k a) =
      TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k H H (comul (R := k) a)) := by
  let G : H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.map (S k H) (S k H)).comp
      ((TensorProduct.comm k H H).toLinearMap.comp (comul (R := k) (A := H)))
  let F : H →ₗ[k] H ⊗[k] H := (comul (R := k) (A := H)).comp (antipode k)
  have hFG : WithConv.toConv F = WithConv.toConv G :=
    (left_inv_eq_right_inv (antipode_comul_aux k H) (LinearMap.comul_right_inv (R := k) (C := H))).symm
  have hFG' : F = G := WithConv.toConv_injective hFG
  exact LinearMap.congr_fun hFG' a

private lemma S2_comul (a : H) :
    comul (R := k) (S2 k H a) = TensorProduct.map (S2 k H) (S2 k H) (comul (R := k) a) := by
  rw [S2_apply, antipode_comul, antipode_comul]
  have h1 : ∀ t : H ⊗[k] H,
      TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k H H (TensorProduct.map (antipode k) (antipode k)
          (TensorProduct.comm k H H t))) =
      TensorProduct.map (S2 k H) (S2 k H) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp [S2_apply]
  exact h1 (comul (R := k) a)

end HopfLemmas

section QuasitriangularLemmas

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] (q : Quasitriangular k H)

private noncomputable def R21 : H ⊗[k] H :=
  Algebra.TensorProduct.comm k H H q.R

private noncomputable def R21Inv : H ⊗[k] H :=
  Algebra.TensorProduct.comm k H H q.RInv

private lemma R21_mul_R21Inv : R21 k H q * R21Inv k H q = 1 := by
  simp only [R21, R21Inv, ← map_mul, q.R_mul_RInv, map_one]

private lemma R21Inv_mul_R21 : R21Inv k H q * R21 k H q = 1 := by
  simp only [R21, R21Inv, ← map_mul, q.RInv_mul_R, map_one]

private noncomputable def epsL : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (counitAlgHom k H) (AlgHom.id k H))

private noncomputable def epsR : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (counitAlgHom k H))

private lemma epsL_tmul (x y : H) : epsL k H (x ⊗ₜ[k] y) = counit (R := k) x • y := by
  simp [epsL]

private lemma epsR_tmul (x y : H) : epsR k H (x ⊗ₜ[k] y) = counit (R := k) y • x := by
  simp [epsR]

private lemma epsL_R : epsL k H q.R = 1 := by
  let f : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] H :=
    (Algebra.TensorProduct.lid k (H ⊗[k] H)).toAlgHom.comp
      (Algebra.TensorProduct.map (counitAlgHom k H) (AlgHom.id k (H ⊗[k] H)))
  have hf_lhs : ∀ t : H ⊗[k] H,
      f ((Algebra.TensorProduct.assoc k k k H H H)
        ((Algebra.TensorProduct.map (comulAlgHom k H) (AlgHom.id k H)) t)) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y =>
      have hx := (ℛ k x).eq
      simp only [Algebra.TensorProduct.map_tmul, comulAlgHom_apply, AlgHom.id_apply, ← hx,
        TensorProduct.sum_tmul, map_sum, Algebra.TensorProduct.assoc_tmul]
      have hsum : ∑ i ∈ (ℛ k x).index,
          f ((ℛ k x).left i ⊗ₜ[k] ((ℛ k x).right i ⊗ₜ[k] y)) =
          ∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).left i) • ((ℛ k x).right i ⊗ₜ[k] y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [f]
      rw [hsum]
      simp_rw [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, sum_counit_smul]
  have hf_13 : ∀ t : H ⊗[k] H, f (ι₁₃ k H t) = 1 ⊗ₜ[k] epsL k H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
    | tmul x y => simp [f, ι₁₃, epsL, TensorProduct.tmul_smul]
  have hf_23 : ∀ t : H ⊗[k] H, f (ι₂₃ k H t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp [f, ι₂₃]
  have h := congr_arg f q.comul_left_R
  rw [AlgEquiv.coe_algHom, hf_lhs, map_mul, hf_13, hf_23] at h
  have h2 := congr_arg (fun z => z * q.RInv) h
  simp only [mul_assoc, q.R_mul_RInv, mul_one] at h2
  have h3 := congr_arg (epsL k H) h2
  simp only [map_one, epsL_tmul, counit_one, one_smul] at h3
  exact h3.symm

private lemma epsR_R : epsR k H q.R = 1 := by
  let f : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] H :=
    (Algebra.TensorProduct.map (AlgHom.id k H) (epsR k H))
  have hf_lhs : ∀ t : H ⊗[k] H,
      f ((Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y =>
      have hy := (ℛ k y).eq
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulAlgHom_apply, ← hy,
        f, map_sum, epsR_tmul, sum_smul_counit]
  have hf_13 : ∀ t : H ⊗[k] H, f (ι₁₃ k H t) = epsR k H t ⊗ₜ[k] 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
    | tmul x y => simp [f, ι₁₃, epsR, TensorProduct.smul_tmul']
  have hf_12 : ∀ t : H ⊗[k] H, f (ι₁₂ k H t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp [f, ι₁₂, epsR]
  have h := congr_arg f q.comul_right_R
  rw [hf_lhs, map_mul, hf_13, hf_12] at h
  have h2 := congr_arg (fun z => z * q.RInv) h
  simp only [mul_assoc, q.R_mul_RInv, mul_one] at h2
  have h3 := congr_arg (epsR k H) h2
  simp only [map_one, epsR_tmul, counit_one, one_smul] at h3
  exact h3.symm

private lemma epsR_RInv : epsR k H q.RInv = 1 := by
  have h := congr_arg (epsR k H) q.R_mul_RInv
  rw [map_mul, map_one, epsR_R, one_mul] at h
  exact h

private lemma S_rTensor_R : (antipode k).rTensor H q.R = q.RInv := by
  let g : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (((LinearMap.mul' k H).comp ((antipode k).rTensor H)).rTensor H).comp
      (TensorProduct.assoc k H H H).symm.toLinearMap
  have hg_lhs : ∀ t : H ⊗[k] H,
      g ((Algebra.TensorProduct.assoc k k k H H H)
        ((Algebra.TensorProduct.map (comulAlgHom k H) (AlgHom.id k H)) t)) =
      1 ⊗ₜ[k] epsL k H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
    | tmul x y =>
      have hx := (ℛ k x).eq
      simp only [Algebra.TensorProduct.map_tmul, comulAlgHom_apply, AlgHom.id_apply,
        g, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hx, TensorProduct.sum_tmul, map_sum,
        Algebra.TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply]
      rw [← TensorProduct.sum_tmul, sum_antipode_mul_eq_smul (ℛ k x),
        TensorProduct.smul_tmul, epsL_tmul]
  have hg_rhs : ∀ u v : H ⊗[k] H,
      g (ι₁₃ k H u * ι₂₃ k H v) = (antipode k).rTensor H u * v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, hx, hy]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, hx, hy]
      | tmul c d =>
        simp [g, ι₁₃, ι₂₃, Algebra.TensorProduct.tmul_mul_tmul]
  have h := congr_arg g q.comul_left_R
  rw [AlgEquiv.coe_algHom, hg_lhs, epsL_R, hg_rhs] at h
  have h2 := congr_arg (fun z => z * q.RInv) h
  simp only [mul_assoc, q.R_mul_RInv, mul_one, ← Algebra.TensorProduct.one_def, one_mul] at h2
  exact h2.symm

private lemma comul_right_RInv :
    (Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) q.RInv =
      ι₁₂ k H q.RInv * ι₁₃ k H q.RInv := by
  let F := Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)
  have hprod : F q.R * (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv) = 1 := by
    change (Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) q.R *
      (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv) = 1
    rw [q.comul_right_R]
    calc ι₁₃ k H q.R * ι₁₂ k H q.R * (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv)
        = ι₁₃ k H q.R * (ι₁₂ k H q.R * ι₁₂ k H q.RInv) * ι₁₃ k H q.RInv := by
          simp only [mul_assoc]
      _ = ι₁₃ k H q.R * ι₁₃ k H q.RInv := by
          rw [← map_mul, q.R_mul_RInv, map_one, mul_one]
      _ = 1 := by rw [← map_mul, q.R_mul_RInv, map_one]
  calc F q.RInv
      = F q.RInv * (F q.R * (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv)) := by rw [hprod, mul_one]
    _ = (F q.RInv * F q.R) * (ι₁₂ k H q.RInv * ι₁₃ k H q.RInv) := by rw [mul_assoc]
    _ = ι₁₂ k H q.RInv * ι₁₃ k H q.RInv := by rw [← map_mul, q.RInv_mul_R, map_one, one_mul]

private lemma S_lTensor_RInv : (antipode k).lTensor H q.RInv = q.R := by
  let g : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    ((LinearMap.mul' k H).comp ((antipode k).lTensor H)).lTensor H
  have hg_lhs : ∀ t : H ⊗[k] H,
      g ((Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) t) =
      epsR k H t ⊗ₜ[k] 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
    | tmul x y =>
      have hy := (ℛ k y).eq
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulAlgHom_apply,
        g, LinearMap.lTensor_tmul, LinearMap.comp_apply, ← hy, map_sum, LinearMap.mul'_apply]
      rw [sum_mul_antipode_eq_smul (ℛ k y), TensorProduct.tmul_smul, epsR_tmul,
        TensorProduct.smul_tmul']
  have hg_rhs : ∀ u v : H ⊗[k] H,
      g (ι₁₂ k H u * ι₁₃ k H v) = u * (antipode k).lTensor H v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, hx, hy]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, hx, hy]
      | tmul c d =>
        simp [g, ι₁₂, ι₁₃, Algebra.TensorProduct.tmul_mul_tmul]
  have h := congr_arg g (comul_right_RInv k H q)
  rw [hg_lhs, epsR_RInv, hg_rhs] at h
  have h2 := congr_arg (fun z => q.R * z) h
  simp only [← mul_assoc, q.R_mul_RInv, one_mul, ← Algebra.TensorProduct.one_def, mul_one] at h2
  exact h2.symm

private lemma S_map_S_R : TensorProduct.map (antipode k) (antipode k) q.R = q.R := by
  have h : TensorProduct.map (antipode k) (antipode k) =
      ((antipode k).lTensor H).comp ((antipode k).rTensor H) := by
    ext x y; simp
  rw [h, LinearMap.comp_apply, S_rTensor_R, S_lTensor_RInv]

private lemma S2_map_S2_R : TensorProduct.map (S2 k H) (S2 k H) q.R = q.R := by
  have h : TensorProduct.map (S2 k H) (S2 k H) =
      (TensorProduct.map (antipode k) (antipode k)).comp
        (TensorProduct.map (antipode k) (antipode k)) := by
    ext x y; simp [S2_apply]
  rw [h, LinearMap.comp_apply, S_map_S_R, S_map_S_R]

private lemma S2_map_S2_R21 : TensorProduct.map (S2 k H) (S2 k H) (R21 k H q) = R21 k H q := by
  have hcomm : ∀ t : H ⊗[k] H,
      TensorProduct.map (S2 k H) (S2 k H) (Algebra.TensorProduct.comm k H H t) =
        Algebra.TensorProduct.comm k H H (TensorProduct.map (S2 k H) (S2 k H) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y => simp
  rw [R21, hcomm, S2_map_S2_R]

private noncomputable def drinfeldU : H :=
  LinearMap.mul' k H ((antipode k).rTensor H (R21 k H q))

private noncomputable def drinfeldW : H :=
  LinearMap.mul' k H ((S2 k H).lTensor H (R21 k H q))

private lemma counit_drinfeldU : counit (R := k) (drinfeldU k H q) = 1 := by
  have h : ∀ t : H ⊗[k] H,
      counit (R := k) (LinearMap.mul' k H ((antipode k).rTensor H (Algebra.TensorProduct.comm k H H t))) =
        counit (R := k) (epsR k H t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y =>
      simp [epsR_tmul, counit_mul, mul_comm]
  rw [drinfeldU, R21, h, epsR_R, counit_one]

private lemma S2_mul_drinfeldU (h : H) : S2 k H h * drinfeldU k H q = drinfeldU k H q * h := by
  let core : H ⊗[k] H →ₗ[k] H :=
    (LinearMap.mul' k H).comp
      (((antipode k).rTensor H).comp
        ((Algebra.TensorProduct.comm k H H).toLinearMap.comp (LinearMap.mulLeft k q.R)))
  let Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
    TensorProduct.lift
      { toFun := fun x =>
          TensorProduct.lift
            { toFun := fun y =>
                { toFun := fun z => S2 k H z * core (x ⊗ₜ[k] y)
                  map_add' := fun u v => by simp [add_mul]
                  map_smul' := fun r u => by simp [smul_mul_assoc] }
              map_add' := fun u v => by ext z; simp [TensorProduct.tmul_add, mul_add]
              map_smul' := fun r u => by ext z; simp [TensorProduct.tmul_smul, mul_smul_comm] }
        map_add' := fun u v => by ext y z; simp [TensorProduct.add_tmul, mul_add]
        map_smul' := fun r u => by ext y z; simp [TensorProduct.smul_tmul, mul_smul_comm] }
  have hcore_xy : ∀ x y : H, core (x ⊗ₜ[k] y) = antipode k y * drinfeldU k H q * x := by
    intro x y
    have haux : ∀ t : H ⊗[k] H,
        LinearMap.mul' k H ((antipode k).rTensor H
          (Algebra.TensorProduct.comm k H H (t * (x ⊗ₜ[k] y)))) =
        antipode k y * LinearMap.mul' k H ((antipode k).rTensor H
          (Algebra.TensorProduct.comm k H H t)) * x := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        rw [add_mul, map_add, map_add, map_add, hu, hv, map_add, map_add, map_add, mul_add, add_mul]
      | tmul a b =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    exact haux q.R
  have hway1 : Φ ((comul (R := k)).lTensor H (comul (R := k) h)) = drinfeldU k H q * h := by
    have h1 : ∀ x w : H, Φ (x ⊗ₜ[k] comul (R := k) w) = counit (R := k) w • (drinfeldU k H q * x) := by
      intro x w
      have hw := (ℛ k w).eq
      rw [← hw, TensorProduct.tmul_sum, map_sum]
      simp only [Φ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, hcore_xy]
      have h2 : ∑ i ∈ (ℛ k w).index,
          S2 k H ((ℛ k w).right i) * (antipode k ((ℛ k w).left i) * drinfeldU k H q * x) =
          (∑ i ∈ (ℛ k w).index, antipode k ((ℛ k w).left i * antipode k ((ℛ k w).right i))) *
            (drinfeldU k H q * x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [antipode_mul_antidistrib, S2_apply]
        simp only [mul_assoc]
      rw [h2, ← map_sum, sum_mul_antipode_eq_smul (ℛ k w), map_smul, antipode_one,
        smul_mul_assoc, one_mul]
    have hh := (ℛ k h).eq
    rw [← hh, map_sum, map_sum]
    simp only [LinearMap.lTensor_tmul, h1, ← mul_smul_comm, ← Finset.mul_sum, sum_smul_counit]
  have hcore_comul : ∀ v : H, core (comul (R := k) v) = counit (R := k) v • drinfeldU k H q := by
    intro v
    simp only [core, LinearMap.comp_apply, LinearMap.mulLeft_apply, q.intertwine v,
      AlgEquiv.toLinearMap_apply, map_mul]
    have hcomm_inv : Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H (comul (R := k) v)) =
        comul (R := k) v := by
      have htmp : ∀ t : H ⊗[k] H,
          Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H t) = t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [hx, hy]
        | tmul x y => simp
      exact htmp (comul (R := k) v)
    rw [hcomm_inv]
    have haux : ∀ t : H ⊗[k] H,
        LinearMap.mul' k H ((antipode k).rTensor H (comul (R := k) v * t)) =
          counit (R := k) v • LinearMap.mul' k H ((antipode k).rTensor H t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, smul_add, hx, hy]
      | tmul b a =>
        have hv := (ℛ k v).eq
        rw [← hv, Finset.sum_mul, map_sum, map_sum]
        have hsum : ∑ i ∈ (ℛ k v).index,
            LinearMap.mul' k H ((antipode k).rTensor H (((ℛ k v).left i ⊗ₜ[k] (ℛ k v).right i) * (b ⊗ₜ[k] a))) =
            antipode k b * (∑ i ∈ (ℛ k v).index, antipode k ((ℛ k v).left i) * (ℛ k v).right i) * a := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
        rw [hsum, sum_antipode_mul_eq_smul (ℛ k v)]
        simp [mul_smul_comm, smul_mul_assoc]
    exact haux (R21 k H q)
  have hway2 : Φ (TensorProduct.assoc k H H H ((comul (R := k)).rTensor H (comul (R := k) h))) =
      S2 k H h * drinfeldU k H q := by
    have h1 : ∀ t : H ⊗[k] H, ∀ z : H,
        Φ (TensorProduct.assoc k H H H (t ⊗ₜ[k] z)) = S2 k H z * core t := by
      intro t z
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.add_tmul, mul_add, hx, hy]
      | tmul x y => simp [Φ]
    have hh := (ℛ k h).eq
    rw [← hh, map_sum, map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, h1, hcore_comul, mul_smul_comm, ← smul_mul_assoc,
      ← Finset.sum_mul, ← map_smul, ← map_sum, sum_counit_smul]
  rw [← hway2, coassoc_apply (R := k) h, hway1]

private lemma drinfeldW_mul_drinfeldU : drinfeldW k H q * drinfeldU k H q = 1 := by
  have hW : drinfeldW k H q =
      LinearMap.mul' k H ((TensorProduct.map (antipode k) (S2 k H)) (R21Inv k H q)) := by
    have haux : ∀ t : H ⊗[k] H,
        LinearMap.mul' k H ((S2 k H).lTensor H (Algebra.TensorProduct.comm k H H ((antipode k).lTensor H t))) =
          LinearMap.mul' k H (TensorProduct.map (antipode k) (S2 k H) (Algebra.TensorProduct.comm k H H t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul x y => simp
    rw [drinfeldW, R21, R21Inv, ← S_lTensor_RInv k H q, haux]
  rw [hW]
  have h1 : ∀ t : H ⊗[k] H,
      LinearMap.mul' k H (TensorProduct.map (antipode k) (S2 k H) (Algebra.TensorProduct.comm k H H t)) *
        drinfeldU k H q =
      LinearMap.mul' k H ((antipode k).rTensor H (Algebra.TensorProduct.comm k H H (q.R * t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, mul_add, hx, hy]
    | tmul a b =>
      simp only [Algebra.TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        mul_assoc, S2_mul_drinfeldU]
      have h2 : ∀ s : H ⊗[k] H,
          antipode k b * (LinearMap.mul' k H ((antipode k).rTensor H (Algebra.TensorProduct.comm k H H s)) * a) =
            LinearMap.mul' k H ((antipode k).rTensor H (Algebra.TensorProduct.comm k H H (s * (a ⊗ₜ[k] b)))) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [add_mul, mul_add, hx, hy]
        | tmul c d =>
          simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
      exact h2 q.R
  rw [R21Inv, h1 q.RInv, q.R_mul_RInv, map_one, Algebra.TensorProduct.one_def]
  simp

private lemma drinfeldU_mul_drinfeldW [Module.Finite k H] :
    drinfeldU k H q * drinfeldW k H q = 1 := by
  let Lu : H →ₗ[k] H := LinearMap.mulLeft k (drinfeldU k H q)
  let Lw : H →ₗ[k] H := LinearMap.mulLeft k (drinfeldW k H q)
  have hcomp : Lw.comp Lu = LinearMap.id := by
    ext x
    simp [Lu, Lw, ← mul_assoc, drinfeldW_mul_drinfeldU]
  have hinj : Function.Injective Lu :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)
  have hsurj : Function.Surjective Lu := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj 1
  have h1 : Lw 1 = y := by
    have := LinearMap.congr_fun hcomp y
    simpa [hy] using this
  have h2 : Lu (Lw 1) = 1 := by rw [h1, hy]
  simpa [Lu, Lw] using h2

private lemma drinfeldW_mul_S2 [Module.Finite k H] (h : H) :
    drinfeldW k H q * S2 k H h = h * drinfeldW k H q := by
  calc drinfeldW k H q * S2 k H h
      = drinfeldW k H q * (S2 k H h * drinfeldU k H q) * drinfeldW k H q := by
        simp only [mul_assoc, drinfeldU_mul_drinfeldW, mul_one]
    _ = drinfeldW k H q * (drinfeldU k H q * h) * drinfeldW k H q := by
        rw [S2_mul_drinfeldU]
    _ = (drinfeldW k H q * drinfeldU k H q) * h * drinfeldW k H q := by
        simp only [mul_assoc]
    _ = h * drinfeldW k H q := by
        rw [drinfeldW_mul_drinfeldU, one_mul]

private lemma drinfeldW_tmul_comm [Module.Finite k H] (x : H ⊗[k] H)
    (hx : TensorProduct.map (S2 k H) (S2 k H) x = x) :
    (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * x = x * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) := by
  have haux : ∀ t : H ⊗[k] H,
      (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * TensorProduct.map (S2 k H) (S2 k H) t =
        t * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [mul_add, add_mul, ha, hb]
    | tmul a b =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, drinfeldW_mul_S2]
  simpa [hx] using haux x

private lemma comul_drinfeldW_helper [Module.Finite k H] :
    let T2 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      TensorProduct.lift
        { toFun := fun c =>
            TensorProduct.lift
              { toFun := fun d1 =>
                  { toFun := fun d2 => d1 ⊗ₜ[k] (d2 * S2 k H c)
                    map_add' := fun u v => by simp [add_mul, TensorProduct.tmul_add]
                    map_smul' := fun r u => by simp [smul_mul_assoc, TensorProduct.tmul_smul] }
                map_add' := fun u v => by ext d2; simp [TensorProduct.add_tmul]
                map_smul' := fun r u => by ext d2; simp [TensorProduct.smul_tmul] }
          map_add' := fun u v => by ext d1 d2; simp [mul_add, TensorProduct.tmul_add]
          map_smul' := fun r u => by ext d1 d2; simp [mul_smul_comm, TensorProduct.tmul_smul] }
    T2 ((Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) q.R) =
      R21 k H q * (1 ⊗ₜ[k] drinfeldW k H q) := by
  intro T2
  rw [q.comul_right_R]
  have hsum : ∀ v : H ⊗[k] H,
      T2 (ι₁₃ k H q.R * ι₁₂ k H v) =
        Algebra.TensorProduct.comm k H H v * (1 ⊗ₜ[k] drinfeldW k H q) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add, add_mul, hx, hy]
    | tmul g k' =>
      have hu : ∀ u : H ⊗[k] H,
          T2 (ι₁₃ k H u * ι₁₂ k H (g ⊗ₜ[k] k')) =
            k' ⊗ₜ[k] (LinearMap.mul' k H ((S2 k H).lTensor H (Algebra.TensorProduct.comm k H H u)) * S2 k H g) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [add_mul, TensorProduct.tmul_add, hx, hy]
        | tmul c d =>
          simp [T2, ι₁₃, ι₁₂, Algebra.TensorProduct.tmul_mul_tmul, S2_mul, mul_assoc]
      rw [hu q.R]
      change k' ⊗ₜ[k] (drinfeldW k H q * S2 k H g) =
        (k' ⊗ₜ[k] g) * (1 ⊗ₜ[k] drinfeldW k H q)
      rw [drinfeldW_mul_S2, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact hsum q.R

private lemma comul_drinfeldW [Module.Finite k H] :
    comul (R := k) (drinfeldW k H q) =
      R21 k H q * q.R * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) := by
  let T1 : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    TensorProduct.lift
      { toFun := fun a12 =>
          { toFun := fun b => comul (R := k) b * TensorProduct.map (S2 k H) (S2 k H) a12
            map_add' := fun u v => by simp [add_mul]
            map_smul' := fun r u => by simp }
        map_add' := fun u v => by ext b; simp [mul_add]
        map_smul' := fun r u => by ext b; simp }
  have hT1_lhs : ∀ t : H ⊗[k] H,
      comul (R := k) (LinearMap.mul' k H ((S2 k H).lTensor H (Algebra.TensorProduct.comm k H H t))) =
        T1 ((Algebra.TensorProduct.map (comulAlgHom k H) (AlgHom.id k H)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a b =>
      simp [T1, comul_mul, S2_comul]
  have h1 : comul (R := k) (drinfeldW k H q) =
      T1 ((Algebra.TensorProduct.assoc k k k H H H).symm (ι₁₃ k H q.R * ι₂₃ k H q.R)) := by
    rw [drinfeldW, R21, hT1_lhs]
    have hc := congr_arg (Algebra.TensorProduct.assoc k k k H H H).symm q.comul_left_R
    simp only [AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply] at hc
    rw [hc]
  rw [h1]
  let T2 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    TensorProduct.lift
      { toFun := fun c =>
          TensorProduct.lift
            { toFun := fun d1 =>
                { toFun := fun d2 => d1 ⊗ₜ[k] (d2 * S2 k H c)
                  map_add' := fun u v => by simp [add_mul, TensorProduct.tmul_add]
                  map_smul' := fun r u => by simp [TensorProduct.tmul_smul] }
              map_add' := fun u v => by ext d2; simp [TensorProduct.add_tmul]
              map_smul' := fun r u => by ext d2; simp [TensorProduct.smul_tmul] }
        map_add' := fun u v => by ext d1 d2; simp [mul_add, TensorProduct.tmul_add]
        map_smul' := fun r u => by ext d1 d2; simp [TensorProduct.tmul_smul] }
  let L (z : H ⊗[k] H) : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    TensorProduct.lift
      ({ toFun := fun a =>
          { toFun := fun b =>
              comul (R := k) b * z * (S2 k H a ⊗ₜ[k] (1 : H))
            map_add' := fun x y => by simp [add_mul]
            map_smul' := fun r x => by simp }
         map_add' := fun x y => by ext b; simp [TensorProduct.add_tmul, mul_add]
         map_smul' := fun r x => by ext b; simp [TensorProduct.smul_tmul] } :
        H →ₗ[k] H →ₗ[k] H ⊗[k] H)
  have h2 : ∀ u v : H ⊗[k] H,
      T1 ((Algebra.TensorProduct.assoc k k k H H H).symm (ι₁₃ k H u * ι₂₃ k H v)) =
        L (T2 ((Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) v)) u := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, add_mul, map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp [L]
      | add x y hx hy =>
        rw [map_add, mul_add, map_add, map_add, hx, hy, map_add, map_add]
        simp [L, mul_add, add_mul]
      | tmul c d =>
        have hd := (ℛ k d).eq
        simp only [ι₁₃, ι₂₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, Algebra.TensorProduct.assoc_symm_tmul, T1, L, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk, comul_mul, comulAlgHom_apply, ← hd,
          TensorProduct.tmul_sum, map_sum, Finset.mul_sum, Finset.sum_mul, T2]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
  rw [h2 q.R q.R, comul_drinfeldW_helper k H q]
  have hintertwine_R21 : ∀ b : H,
      comul (R := k) b * R21 k H q =
        R21 k H q * Algebra.TensorProduct.comm k H H (comul (R := k) b) := by
    intro b
    have h := congr_arg (Algebra.TensorProduct.comm k H H) (q.intertwine b)
    simp only [map_mul] at h
    have hinv : Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H (comul (R := k) b)) =
        comul (R := k) b := by
      have htmp : ∀ t : H ⊗[k] H,
          Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H t) = t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [hx, hy]
        | tmul x y => simp
      exact htmp (comul (R := k) b)
    rw [hinv] at h
    exact h.symm
  have h3 : ∀ u : H ⊗[k] H,
      L (R21 k H q * (1 ⊗ₜ[k] drinfeldW k H q)) u =
      R21 k H q *
        Algebra.TensorProduct.comm k H H
          (T2 ((Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) u)) *
        (1 ⊗ₜ[k] drinfeldW k H q) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add, add_mul, hx, hy]
    | tmul a b =>
      simp only [L, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have hcomm1 : (1 ⊗ₜ[k] drinfeldW k H q) * (S2 k H a ⊗ₜ[k] (1 : H)) =
          (S2 k H a ⊗ₜ[k] (1 : H)) * (1 ⊗ₜ[k] drinfeldW k H q) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      calc comul (R := k) b * (R21 k H q * (1 ⊗ₜ[k] drinfeldW k H q)) * (S2 k H a ⊗ₜ[k] (1 : H))
          = (comul (R := k) b * R21 k H q) *
              ((1 ⊗ₜ[k] drinfeldW k H q) * (S2 k H a ⊗ₜ[k] (1 : H))) := by simp only [mul_assoc]
        _ = (R21 k H q * Algebra.TensorProduct.comm k H H (comul (R := k) b)) *
              ((S2 k H a ⊗ₜ[k] (1 : H)) * (1 ⊗ₜ[k] drinfeldW k H q)) := by
            rw [hintertwine_R21, hcomm1]
        _ = R21 k H q *
              (Algebra.TensorProduct.comm k H H (comul (R := k) b) * (S2 k H a ⊗ₜ[k] (1 : H))) *
              (1 ⊗ₜ[k] drinfeldW k H q) := by simp only [mul_assoc]
        _ = R21 k H q *
              Algebra.TensorProduct.comm k H H
                (T2 ((Algebra.TensorProduct.map (AlgHom.id k H) (comulAlgHom k H)) (a ⊗ₜ[k] b))) *
              (1 ⊗ₜ[k] drinfeldW k H q) := by
            congr 2
            have hb := (ℛ k b).eq
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulAlgHom_apply, ← hb,
              TensorProduct.tmul_sum, map_sum, Finset.sum_mul, T2, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk, Algebra.TensorProduct.comm_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h3 q.R, comul_drinfeldW_helper k H q, map_mul]
  have hcomm_R21 : Algebra.TensorProduct.comm k H H (R21 k H q) = q.R := by
    have htmp : ∀ t : H ⊗[k] H,
        Algebra.TensorProduct.comm k H H (Algebra.TensorProduct.comm k H H t) = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul x y => simp
    exact htmp q.R
  rw [hcomm_R21, Algebra.TensorProduct.comm_tmul]
  simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma R_mul_comul_drinfeldU [Module.Finite k H] :
    q.R * comul (R := k) (drinfeldU k H q) =
      (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) * R21Inv k H q := by
  have hcommR : (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * q.R =
      q.R * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) :=
    drinfeldW_tmul_comm k H q q.R (S2_map_S2_R k H q)
  have hcommR21 : (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * R21 k H q =
      R21 k H q * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) :=
    drinfeldW_tmul_comm k H q (R21 k H q) (S2_map_S2_R21 k H q)
  have h1 : (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) *
      (R21 k H q * q.R * comul (R := k) (drinfeldU k H q)) = 1 := by
    calc (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) *
          (R21 k H q * q.R * comul (R := k) (drinfeldU k H q))
        = ((drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * R21 k H q) * q.R *
            comul (R := k) (drinfeldU k H q) := by simp only [mul_assoc]
      _ = R21 k H q * ((drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * q.R) *
            comul (R := k) (drinfeldU k H q) := by rw [hcommR21]; simp only [mul_assoc]
      _ = (R21 k H q * q.R * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q)) *
            comul (R := k) (drinfeldU k H q) := by rw [hcommR]; simp only [mul_assoc]
      _ = comul (R := k) (drinfeldW k H q) * comul (R := k) (drinfeldU k H q) := by
            rw [comul_drinfeldW]
      _ = comul (R := k) (drinfeldW k H q * drinfeldU k H q) := by rw [comul_mul]
      _ = 1 := by rw [drinfeldW_mul_drinfeldU, comul_one]
  have h2 : R21 k H q * q.R * comul (R := k) (drinfeldU k H q) =
      drinfeldU k H q ⊗ₜ[k] drinfeldU k H q := by
    have h := congr_arg (fun z => (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) * z) h1
    simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, drinfeldU_mul_drinfeldW,
      ← Algebra.TensorProduct.one_def, one_mul, mul_one] at h
    exact h
  have h3 : q.R * comul (R := k) (drinfeldU k H q) =
      R21Inv k H q * (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) := by
    have h := congr_arg (fun z => R21Inv k H q * z) h2
    simp only [← mul_assoc, R21Inv_mul_R21, one_mul] at h
    exact h
  have hcommU : R21Inv k H q * (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) =
      (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) * R21Inv k H q := by
    calc R21Inv k H q * (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q)
        = (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) *
            ((drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * R21Inv k H q) *
            (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) := by
          simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, drinfeldU_mul_drinfeldW,
            ← Algebra.TensorProduct.one_def, one_mul]
      _ = (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) * R21Inv k H q *
            ((R21 k H q * (drinfeldW k H q ⊗ₜ[k] drinfeldW k H q)) * R21Inv k H q) *
            (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) := by
          simp only [mul_assoc]
          congr 1
          simp only [← mul_assoc, R21Inv_mul_R21, one_mul]
      _ = (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) * R21Inv k H q *
            ((drinfeldW k H q ⊗ₜ[k] drinfeldW k H q) * (R21 k H q * R21Inv k H q)) *
            (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) := by
          rw [← hcommR21]; simp only [mul_assoc]
      _ = (drinfeldU k H q ⊗ₜ[k] drinfeldU k H q) * R21Inv k H q := by
          rw [R21_mul_R21Inv, mul_one]
          simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, drinfeldW_mul_drinfeldU,
            ← Algebra.TensorProduct.one_def, mul_one]
  rw [h3, hcommU]

end QuasitriangularLemmas

section TwistedMulAux

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H]

private lemma twistedMulAux_zero (p q : Module.Dual k H ⊗[k] Module.Dual k H) :
    twistedMulAux k H 0 p q = 0 := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p1 p2 hp1 hp2 => simp [hp1, hp2]
  | tmul α1 α2 =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q1 q2 hq1 hq2 => simp [hq1, hq2]
    | tmul β1 β2 =>
      ext h
      simp [twistedMulAux]

private lemma twistedMulAux_add (Q1 Q2 : H ⊗[k] H)
    (p q : Module.Dual k H ⊗[k] Module.Dual k H) :
    twistedMulAux k H (Q1 + Q2) p q =
      twistedMulAux k H Q1 p q + twistedMulAux k H Q2 p q := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p1 p2 hp1 hp2 =>
    simp only [map_add, LinearMap.add_apply, hp1, hp2]
    abel
  | tmul α1 α2 =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q1 q2 hq1 hq2 =>
      simp only [map_add, hq1, hq2]
      abel
    | tmul β1 β2 =>
      ext h
      simp [twistedMulAux, add_mul]

private lemma twistedMulAux_tmul (x y : H) (p q : Module.Dual k H ⊗[k] Module.Dual k H) (h : H) :
    twistedMulAux k H (x ⊗ₜ[k] y) p q h =
      ∑ i ∈ (ℛ k h).index,
        TensorProduct.dualDistrib k H H p (x ⊗ₜ[k] (ℛ k h).left i) *
          TensorProduct.dualDistrib k H H q (y ⊗ₜ[k] (ℛ k h).right i) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p1 p2 hp1 hp2 => simp [hp1, hp2, add_mul, Finset.sum_add_distrib]
  | tmul α1 α2 =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q1 q2 hq1 hq2 => simp [hq1, hq2, mul_add, Finset.sum_add_distrib]
    | tmul β1 β2 =>
      have hh := (ℛ k h).eq
      simp only [twistedMulAux, LinearMap.compr₂_apply, TensorProduct.mk_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.applyₗ_apply_apply, TensorProduct.dualDistrib_apply,
        TensorProduct.lid_tmul, convMulUncurried, LinearMap.dualMap_apply, ← hh, map_sum,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

end TwistedMulAux

section TwistedMul

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

private lemma dualDistrib_dualComul (α : Module.Dual k H) (x y : H) :
    TensorProduct.dualDistrib k H H (dualComul k H α) (x ⊗ₜ[k] y) = α (x * y) := by
  have h1 : TensorProduct.dualDistrib k H H (dualComul k H α) =
      LinearMap.dualMap (LinearMap.mul' k H) α := by
    change (TensorProduct.dualDistribEquiv k H H)
      ((TensorProduct.dualDistribEquiv k H H).symm (LinearMap.dualMap (LinearMap.mul' k H) α)) = _
    exact (TensorProduct.dualDistribEquiv k H H).apply_symm_apply _
  rw [h1]
  simp [LinearMap.dualMap_apply]

private lemma twistedMul_apply (Q : H ⊗[k] H) (α β : Module.Dual k H) (h : H) :
    twistedMul k H Q α β h =
      TensorProduct.dualDistrib k H H (α ⊗ₜ[k] β) (Q * comul (R := k) h) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp [twistedMul, twistedMulAux_zero]
  | add Q1 Q2 h1 h2 =>
    simp [twistedMul, twistedMulAux_add, add_mul, map_add, ← h1, ← h2]
  | tmul x y =>
    rw [twistedMul, twistedMulAux_tmul]
    have hh := (ℛ k h).eq
    rw [← hh, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dualDistrib_dualComul, dualDistrib_dualComul, Algebra.TensorProduct.tmul_mul_tmul]
    simp [TensorProduct.dualDistrib_apply]

end TwistedMul

end OMA.P_mo_284204

theorem OMA.solution : type_of% @OMA.S_mo_284204.main := by
  intro k H _ _ _ _ q
  open scoped TensorProduct in
  open OMA.P_mo_284204 in
  let u := drinfeldU k H q
  let w := drinfeldW k H q
  have hwu : w * u = 1 := drinfeldW_mul_drinfeldU k H q
  have huw : u * w = 1 := drinfeldU_mul_drinfeldW k H q
  let f : H ≃ₗ[k] H :=
    { toFun := fun h => u * h
      map_add' := fun x y => mul_add u x y
      map_smul' := fun r x => by simp
      invFun := fun h => w * h
      left_inv := fun h => by simp [← mul_assoc, hwu]
      right_inv := fun h => by simp [← mul_assoc, huw] }
  let e : Module.Dual k H ≃ₗ[k] Module.Dual k H :=
    { toFun := fun α => α.comp f.toLinearMap
      map_add' := fun α β => by ext h; simp
      map_smul' := fun r α => by ext h; simp
      invFun := fun α => α.comp f.symm.toLinearMap
      left_inv := fun α => by ext h; simp [f, ← mul_assoc, huw]
      right_inv := fun α => by ext h; simp [f, ← mul_assoc, hwu] }
  refine ⟨e, ?_, ?_⟩
  · ext h
    simp [e, f, Bialgebra.counit_mul, u, counit_drinfeldU k H q]
  · intro α β
    ext h
    change twistedMul k H q.R α β (u * h) =
      twistedMul k H (Algebra.TensorProduct.comm k H H q.RInv) (e α) (e β) h
    rw [twistedMul_apply, twistedMul_apply, Bialgebra.comul_mul, ← mul_assoc,
      R_mul_comul_drinfeldU k H q, mul_assoc]
    have hmap : ∀ t : H ⊗[k] H,
        TensorProduct.dualDistrib k H H (α ⊗ₜ[k] β) ((u ⊗ₜ[k] u) * t) =
          TensorProduct.dualDistrib k H H (e α ⊗ₜ[k] e β) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, hx, hy]
      | tmul x y =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.dualDistrib_apply, e, f]
    exact hmap (Algebra.TensorProduct.comm k H H q.RInv * Coalgebra.comul (R := k) h)
