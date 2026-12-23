import OMAStatements.S_mo_38035

open OMA.S_mo_38035
open TensorProduct Coalgebra WithConv

namespace OMA.P_mo_38035

theorem integral_exists (K H : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing (WithConv (Module.Dual K H))] :
    ∃ l : Module.Dual K H, l 1 = 1 ∧
      ∀ h : H, let r := Coalgebra.Repr.arbitrary K h
                ∑ i ∈ r.index, l (r.right i) • r.left i = l h • (1 : H) := by
  classical
  let ev : (WithConv (Module.Dual K H)) →+* K :=
    { toFun := fun f => f.ofConv 1
      map_one' := by simp [LinearMap.convOne_apply]
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := by
        intro f g
        change (f * g) (1 : H) = f 1 * g 1
        simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def] }
  letI : Module (WithConv (Module.Dual K H)) K := Module.compHom K ev
  let E : (WithConv (Module.Dual K H)) →ₗ[(WithConv (Module.Dual K H))] K :=
    { toFun := ev
      map_add' := ev.map_add
      map_smul' := fun f g => ev.map_mul f g }
  have hE : Function.Surjective E := by
    intro k
    refine ⟨algebraMap K (WithConv (Module.Dual K H)) k, ?_⟩
    change (algebraMap K (WithConv (Module.Dual K H)) k) (1 : H) = k
    simp [LinearMap.convAlgebraMap_apply]
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property E hE (LinearMap.id : K →ₗ[(WithConv (Module.Dual K H))] K)
  have h1 : ev (s 1) = 1 := by
    exact LinearMap.congr_fun hs 1
  refine ⟨(s 1).ofConv, h1, ?_⟩
  intro h
  dsimp only
  let r := Coalgebra.Repr.arbitrary K h
  have hg (g : Module.Dual K H) :
      toConv g * s 1 = g 1 • s 1 := by
    calc
      toConv g * s 1 = s ((toConv g : (WithConv (Module.Dual K H))) • (1 : K)) := (s.map_smul _ _).symm
      _ = s (g 1) := by change s (g 1 * 1) = _; rw [mul_one]
      _ = s ((algebraMap K (WithConv (Module.Dual K H)) (g 1)) • (1 : K)) := by
        congr 1
        change g 1 = (algebraMap K (WithConv (Module.Dual K H)) (g 1)) (1 : H) * 1
        simp [LinearMap.convAlgebraMap_apply]
      _ = g 1 • s 1 := by rw [map_smul]; simp [Algebra.smul_def]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro g
  have e := congrArg (fun f : (WithConv (Module.Dual K H)) => f h) (hg g)
  rw [r.convMul_apply] at e
  change (∑ i ∈ r.index, g (r.left i) * (s 1).ofConv (r.right i)) =
    g 1 * (s 1).ofConv h at e
  change g ((∑ i ∈ r.index, (s 1).ofConv (r.right i) • r.left i) -
    (s 1).ofConv h • (1 : H)) = 0
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  rw [sub_eq_zero]
  simpa only [mul_comm] using e

end OMA.P_mo_38035

theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  classical
  intro K H A _ _ _ _ _ _ _ _ _ _ ρ hρ
  obtain ⟨l, hl, hInt⟩ := OMA.P_mo_38035.integral_exists K H
  let D := Module.Dual K H
  let q : A ⊗[K] H →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ l.lTensor A
  let p : DoubleSmash K H A →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ
      ((Module.Dual.eval K H 1).lTensor A) ∘ₗ q.rTensor D
  let i : A →ₗ[K] DoubleSmash K H A :=
    ((TensorProduct.mk K (A ⊗[K] H) D).flip (counit (R := K))) ∘ₗ
      ((TensorProduct.mk K A H).flip (1 : H))
  have hi (a : A) : i a = (a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (counit (R := K)) := rfl
  have hp (a : A) (h : H) (f : D) :
      p ((a ⊗ₜ[K] h) ⊗ₜ[K] f) = f 1 • (l h • a) := by
    simp [p, q, D]
  have hact (a : A) (h : H) : actAt ρ a h = ρ h a := rfl
  refine ⟨i, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hi, hp, hl, Bialgebra.counit_one]
    simp
  · intro a b
    simp [hi, leftAction]
  · intro a b
    simp [hi, rightAction, rightOnFirstTwo, Algebra.TensorProduct.one_def, hact]
  · intro a x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, mul_add]
    | tmul y f =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [add_tmul, hx, hy, mul_add]
      | tmul b h =>
        simp [leftAction, hp, mul_smul_comm]
  · intro a x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_mul]
    | tmul y f =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [add_tmul, hx, hy, add_mul]
      | tmul b h =>
        let r := Coalgebra.Repr.arbitrary K h
        have hh := hInt h
        change ∑ j ∈ r.index, l (r.right j) • r.left j = l h • (1 : H) at hh
        have hh' := congrArg (fun z : H => (LinearMap.mulLeft K b ∘ₗ actAt ρ a) z) hh
        simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply, hact,
          map_one, Module.End.one_apply] at hh'
        simp only [rightAction, rightOnFirstTwo, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          LinearMap.lTensor_tmul, ← r.eq, map_sum, tmul_sum, add_tmul,
          TensorProduct.assoc_symm_tmul, LinearEquiv.coe_coe, LinearMap.mul'_apply, hp, hact]
        simp only [sum_tmul, map_sum, hp]
        rw [← Finset.smul_sum, hh']
        simp [smul_mul_assoc, mul_smul_comm]
