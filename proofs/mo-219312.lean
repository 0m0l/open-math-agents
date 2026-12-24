import OMAStatements.S_mo_219312
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.Invertible

open OMA.S_mo_219312

theorem OMA.solution : type_of% @OMA.S_mo_219312.main := by
  intro k V ι _ _ _ _ _ b B G hG _ A
  let F : V →ₗ[k] V :=
    ∑ i : ι, ∑ j : ι, A i j • (B (b j)).smulRight (b i)
  have htmul (v x y : V) :
      contractRight B v (TensorProduct.tmul k x y) = B y v • x := by
    unfold contractRight
    rw [TensorProduct.lift.tmul]
    rfl
  have hF (v : V) : contractRight B v (diagTensor b A) = F v := by
    simp only [diagTensor, map_sum, LinearMap.map_smul, htmul, F,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
  have hb (l : ι) : F (b l) = b.equivFun.symm (fun i => (A * G) i l) := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      smul_smul, Module.Basis.equivFun_symm_apply, Matrix.mul_apply, ← hG, Finset.sum_smul]
  constructor
  · intro h
    apply (invOf_eq_left_inv (a := G) (b := A) ?_).symm
    ext i l
    have hv := (hF (b l)).symm.trans (h (b l))
    rw [hb] at hv
    have hc := congrArg (fun v => b.equivFun v i) hv
    simpa only [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_self, Matrix.one_apply,
      eq_comm (a := l) (b := i)] using hc
  · intro h
    have hAG : A * G = 1 := h.symm ▸ invOf_mul_self G
    have hid : F = LinearMap.id := by
      apply b.ext
      intro l
      rw [hb, hAG]
      change b.equivFun.symm (fun i => (1 : Matrix ι ι k) i l) = b l
      apply b.equivFun.injective
      funext i
      simp only [LinearEquiv.apply_symm_apply, Matrix.one_apply, Module.Basis.equivFun_self,
        eq_comm (a := i) (b := l)]
    intro v
    rw [hF, hid]
    rfl
