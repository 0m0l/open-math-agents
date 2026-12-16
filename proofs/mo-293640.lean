import OMAStatements.S_mo_293640
import Mathlib

-- Problem: mo-293640
-- Upstream: https://mathoverflow.net/questions/293640
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct

namespace OMA.Aux_mo_293640
open TensorProduct OMA.S_mo_293640
noncomputable section

abbrev G := Equiv.Perm (Fin 3)
abbrev H := G → ℚ
abbrev E := Algebra.TensorProduct.piScalarRight ℚ ℚ H G
abbrev T := Algebra.TensorProduct.piScalarRight ℚ ℚ (H ⊗[ℚ] H) G

def D : H →ₐ[ℚ] H ⊗[ℚ] H :=
  E.symm.toAlgHom.comp (AlgHom.pi fun y : G => AlgHom.pi fun x : G =>
    Pi.evalAlgHom ℚ (fun _ : G => ℚ) (x * y))

lemma coord (a : H) (x y : G) : E (D a) y x = a (x * y) := by
  unfold D
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

def ev (x : G) : Module.Dual ℚ H := LinearMap.proj x
def S : H →ₗ[ℚ] H := LinearMap.pi fun x => ev x⁻¹

lemma left (u : H ⊗[ℚ] H) (x y z : G) :
    E (T (D.toLinearMap.rTensor H u) z) y x = E u z (x * y) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [coord]

lemma right (u : H ⊗[ℚ] H) (x y z : G) :
    E (T ((TensorProduct.assoc ℚ H H H).symm (D.toLinearMap.lTensor H u)) z) y x =
      E u (y * z) x := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    have aux (v : H ⊗[ℚ] H) :
        E (T ((TensorProduct.assoc ℚ H H H).symm (a ⊗ₜ[ℚ] v)) z) y x = E v z y * a x := by
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp [tmul_add, hc, hd, add_mul]
      | tmul c d => simp [mul_assoc]
    rw [aux, coord]
    rfl

lemma slice (u : H ⊗[ℚ] H) (x y : G) :
    TensorProduct.lid ℚ H ((ev x).rTensor H u) y = E u y x := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [ev, mul_comm]

lemma sliceR (u : H ⊗[ℚ] H) (x y : G) :
    TensorProduct.rid ℚ H ((ev y).lTensor H u) x = E u y x := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [ev]

lemma conv (u : H ⊗[ℚ] H) (x y : G) :
    LinearMap.mul' ℚ ℚ (TensorProduct.map (ev x) (ev y) u) = E u y x := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [ev, mul_comm]

lemma antiL (u : H ⊗[ℚ] H) (x : G) :
    LinearMap.mul' ℚ H (S.rTensor H u) x = E u x x⁻¹ := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [S, ev, mul_comm]

lemma antiR (u : H ⊗[ℚ] H) (x : G) :
    LinearMap.mul' ℚ H (S.lTensor H u) x = E u x⁻¹ x := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [S, ev, mul_comm]

lemma co (a : H) :
    D.toLinearMap.rTensor H (D a) =
      (TensorProduct.assoc ℚ H H H).symm (D.toLinearMap.lTensor H (D a)) := by
  apply T.injective
  funext z
  apply E.injective
  funext y x
  rw [left, right, coord, coord, mul_assoc]

local instance coal : Coalgebra ℚ H where
  comul := D.toLinearMap
  counit := ev 1
  coassoc := by
    apply LinearMap.ext
    intro a
    exact (TensorProduct.assoc ℚ H H H).eq_symm_apply.mp (co a)
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro a
    change (ev 1).rTensor H (D a) = (1 : ℚ) ⊗ₜ[ℚ] a
    apply (TensorProduct.lid ℚ H).injective
    funext y
    rw [slice, coord, one_mul, TensorProduct.lid_tmul, one_smul]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro a
    change (ev 1).lTensor H (D a) = a ⊗ₜ[ℚ] (1 : ℚ)
    apply (TensorProduct.rid ℚ H).injective
    funext x
    rw [sliceR, coord, mul_one, TensorProduct.rid_tmul, one_smul]

local instance bialg : Bialgebra ℚ H :=
  Bialgebra.mk' ℚ H rfl (by intros; rfl) (map_one D) (by intros; exact map_mul D _ _)

local instance hopf : HopfAlgebra ℚ H where
  antipode := S
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    intro a
    funext x
    change LinearMap.mul' ℚ H (S.rTensor H (D a)) x = a 1
    rw [antiL, coord, inv_mul_cancel]
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    intro a
    funext x
    change LinearMap.mul' ℚ H (S.lTensor H (D a)) x = a 1
    rw [antiR, coord, mul_inv_cancel]

lemma comodule : IsLeftComoduleAlgebra D := by
  constructor
  · exact LinearMap.ext co
  · apply LinearMap.ext
    intro a
    funext y
    change TensorProduct.lid ℚ H ((ev 1).rTensor H (D a)) y = a y
    rw [slice, coord, one_mul]

lemma act (x : G) (a : H) (y : G) : dualAct D (ev x) a y = a (x * y) :=
  (slice (D a) x y).trans (coord a x y)

lemma product (x y : G) : dualMul (ev x) (ev y) = ev (x * y) := by
  apply LinearMap.ext
  intro a
  exact (conv (D a) x y).trans (coord a x y)

lemma failure : ¬ (∀ f g : Module.Dual ℚ H, ∀ a : H,
    dualAct D (dualMul f g) a = dualAct D f (dualAct D g a)) := by
  intro h
  let x : G := Equiv.swap 0 1
  let y : G := Equiv.swap 1 2
  let a : H := fun p => if p 0 = 1 then 1 else 0
  have e := congrFun (h (ev x) (ev y) a) 1
  rw [product, act, act, act, mul_one, mul_one] at e
  have hx : (x * y) 0 = 1 := by decide
  have hy : (y * x) 0 ≠ 1 := by decide
  simp only [a, if_pos hx, if_neg hy] at e
  exact one_ne_zero e

end
end OMA.Aux_mo_293640

open OMA.Aux_mo_293640 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293640.main) := by
  intro h
  let _ := hopf
  exact failure (h ℚ H H D comodule).2
