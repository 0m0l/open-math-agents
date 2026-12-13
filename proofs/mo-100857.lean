import OMAStatements.S_mo_100857
import Mathlib

namespace OMA.Aux100857
open OMA.S_mo_100857
open scoped TensorProduct

section bialg
variable {H : Type} [Semiring H] [Bialgebra ℂ H]

def Scalar (A : Rep H) (c : H →ₗ[ℂ] ℂ) : Prop := ∀ h v, A.ρ h v = c h • v

noncomputable def conv (a b : H →ₗ[ℂ] ℂ) : H →ₗ[ℂ] ℂ :=
  (WithConv.toConv a * WithConv.toConv b).ofConv

lemma one_eq : (1 : WithConv (H →ₗ[ℂ] ℂ)) = WithConv.toConv (Coalgebra.counit : H →ₗ[ℂ] ℂ) := by
  rw [LinearMap.convOne_def]
  congr 1

lemma conv_counit_left (a : H →ₗ[ℂ] ℂ) : conv Coalgebra.counit a = a := by
  unfold conv
  rw [← one_eq, one_mul]

lemma tensor_key (A B : Rep H) (a b : H →ₗ[ℂ] ℂ) (hA : Scalar A a) (hB : Scalar B b)
    (t : H ⊗[ℂ] H) (v : A.V ⊗[ℂ] B.V) :
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map A.ρ B.ρ t) v
      = (LinearMap.mul' ℂ ℂ (TensorProduct.map a b t)) • v := by
  induction t using TensorProduct.induction_on generalizing v with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.AlgebraTensorModule.map_tmul, hA, hB, TensorProduct.smul_tmul_smul]
    | add v w hv hw => rw [map_add, hv, hw, smul_add]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht, add_smul]

lemma scalar_tensor (A B : Rep H) (a b : H →ₗ[ℂ] ℂ) (hA : Scalar A a) (hB : Scalar B b) :
    Scalar (A.tensor B) (conv a b) := by
  intro h v
  exact tensor_key A B a b hA hB (Coalgebra.comul h) v

lemma scalar_unit : Scalar (Rep.unit : Rep H) (Coalgebra.counit : H →ₗ[ℂ] ℂ) := by
  intro h v
  rfl

lemma iso_of_scalar (A B : Rep H) (c : H →ₗ[ℂ] ℂ) (hA : Scalar A c) (hB : Scalar B c)
    (hfr : Module.finrank ℂ A.V = Module.finrank ℂ B.V) : A.Iso B := by
  refine ⟨LinearEquiv.ofFinrankEq A.V B.V hfr, fun h v => ?_⟩
  rw [hA, hB, map_smul]

lemma char_of_iso_unit (A : Rep H) (a : H →ₗ[ℂ] ℂ) (hA : Scalar A a)
    (hiso : A.Iso (Rep.unit : Rep H)) : a = Coalgebra.counit := by
  obtain ⟨e, he⟩ := hiso
  ext h
  obtain ⟨w, hw⟩ := e.surjective (show (Rep.unit : Rep H).V from (1 : ℂ))
  have h1 := he h w
  rw [hA, map_smul, hw] at h1
  have h2 : a h • (1 : ℂ) = (Coalgebra.counit h : ℂ) • (1 : ℂ) := h1
  simpa using h2

lemma end_scalar {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hfr : Module.finrank ℂ V = 1) (f : Module.End ℂ V) (v : V) :
    f v = (LinearMap.trace ℂ V f) • v := by
  obtain ⟨v0, hv0, hspan⟩ := finrank_eq_one_iff'.mp hfr
  obtain ⟨c, hc⟩ := hspan (f v0)
  have hf : f = c • (1 : Module.End ℂ V) := by
    apply LinearMap.ext
    intro w
    obtain ⟨d, rfl⟩ := hspan w
    rw [map_smul, ← hc, LinearMap.smul_apply, Module.End.one_apply, smul_comm]
  have ht : LinearMap.trace ℂ V f = c := by
    rw [hf, map_smul, LinearMap.trace_one, hfr]
    simp
  rw [ht, hf]
  simp

lemma exists_char (A : Rep H) (hfr : Module.finrank ℂ A.V = 1) :
    ∃ χ : H →ₐ[ℂ] ℂ, Scalar A χ.toLinearMap := by
  obtain ⟨v0, hv0, -⟩ := finrank_eq_one_iff'.mp hfr
  have hsc : ∀ h v, A.ρ h v = (LinearMap.trace ℂ A.V (A.ρ h)) • v :=
    fun h v => end_scalar hfr (A.ρ h) v
  refine ⟨AlgHom.ofLinearMap ((LinearMap.trace ℂ A.V).comp A.ρ.toLinearMap) ?_ ?_, ?_⟩
  · show LinearMap.trace ℂ A.V (A.ρ 1) = 1
    rw [map_one, LinearMap.trace_one, hfr]
    simp
  · intro x y
    show LinearMap.trace ℂ A.V (A.ρ (x * y))
      = LinearMap.trace ℂ A.V (A.ρ x) * LinearMap.trace ℂ A.V (A.ρ y)
    have e1 : A.ρ (x * y) v0
        = (LinearMap.trace ℂ A.V (A.ρ x) * LinearMap.trace ℂ A.V (A.ρ y)) • v0 := by
      rw [map_mul, Module.End.mul_apply, hsc y v0, map_smul, hsc x v0, smul_smul, mul_comm]
    have e2 := hsc (x * y) v0
    exact smul_left_injective ℂ hv0 (e2.symm.trans e1)
  · intro h v
    exact hsc h v

lemma finrank_tensor (A B : Rep H) :
    Module.finrank ℂ (A.tensor B).V = Module.finrank ℂ A.V * Module.finrank ℂ B.V := by
  show Module.finrank ℂ (A.V ⊗[ℂ] B.V) = _
  exact Module.finrank_tensorProduct

lemma finrank_unit : Module.finrank ℂ (Rep.unit : Rep H).V = 1 := by
  show Module.finrank ℂ ℂ = 1
  exact Module.finrank_self ℂ

end bialg

section hopf
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

lemma conv_inv (χ : H →ₐ[ℂ] ℂ) (ψ : H →ₗ[ℂ] ℂ)
    (h : conv ψ χ.toLinearMap = Coalgebra.counit) :
    conv χ.toLinearMap ψ = Coalgebra.counit := by
  have h1 : WithConv.toConv ψ * WithConv.toConv χ.toLinearMap = 1 := by
    rw [one_eq]
    apply WithConv.ofConv_injective
    exact h
  have h2 : WithConv.toConv χ.toLinearMap
      * WithConv.toConv (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ (A := H))) = 1 := by
    have h3 := LinearMap.algHom_comp_convMul_distrib χ
      (WithConv.toConv (LinearMap.id : H →ₗ[ℂ] H))
      (WithConv.toConv (HopfAlgebra.antipode ℂ (A := H)))
    rw [LinearMap.id_mul_antipode] at h3
    have h4 : χ.toLinearMap.comp (1 : WithConv (H →ₗ[ℂ] H)).ofConv = Coalgebra.counit := by
      ext x
      simp [LinearMap.convOne_def]
    rw [h4] at h3
    simp only [LinearMap.comp_id] at h3
    rw [one_eq]
    apply WithConv.ofConv_injective
    exact h3.symm
  have h5 := left_inv_eq_right_inv h1 h2
  have h6 : WithConv.toConv χ.toLinearMap * WithConv.toConv ψ = 1 := by
    rw [h5]
    exact h2
  have h7 := congrArg WithConv.ofConv h6
  rw [one_eq] at h7
  exact h7

end hopf

end OMA.Aux100857

theorem OMA.solution : type_of% @OMA.S_mo_100857.main := by
  rintro ⟨H, _, _, X, Xs, hX, hXs, -, hiso, hinj⟩
  obtain ⟨χ, hχ⟩ := OMA.Aux100857.exists_char X hX
  obtain ⟨ψ, hψ⟩ := OMA.Aux100857.exists_char Xs hXs
  have h1 : OMA.Aux100857.conv ψ.toLinearMap χ.toLinearMap = Coalgebra.counit :=
    OMA.Aux100857.char_of_iso_unit _ _ (OMA.Aux100857.scalar_tensor Xs X _ _ hψ hχ) hiso
  have h2 := OMA.Aux100857.conv_inv χ ψ.toLinearMap h1
  have s1 : OMA.Aux100857.Scalar (X.tpow 1) χ.toLinearMap := by
    have h := OMA.Aux100857.scalar_tensor OMA.S_mo_100857.Rep.unit X _ _
      OMA.Aux100857.scalar_unit hχ
    rw [OMA.Aux100857.conv_counit_left] at h
    exact h
  have s2 : OMA.Aux100857.Scalar (Xs.tpow 1) ψ.toLinearMap := by
    have h := OMA.Aux100857.scalar_tensor OMA.S_mo_100857.Rep.unit Xs _ _
      OMA.Aux100857.scalar_unit hψ
    rw [OMA.Aux100857.conv_counit_left] at h
    exact h
  have s3 : OMA.Aux100857.Scalar ((X.tpow 1).tensor (Xs.tpow 1)) Coalgebra.counit := by
    have h := OMA.Aux100857.scalar_tensor _ _ _ _ s1 s2
    rw [h2] at h
    exact h
  have s4 : OMA.Aux100857.Scalar ((X.tpow 0).tensor (Xs.tpow 0)) Coalgebra.counit := by
    have h := OMA.Aux100857.scalar_tensor (OMA.S_mo_100857.Rep.unit : OMA.S_mo_100857.Rep H)
      OMA.S_mo_100857.Rep.unit _ _ OMA.Aux100857.scalar_unit OMA.Aux100857.scalar_unit
    rw [OMA.Aux100857.conv_counit_left] at h
    exact h
  have f1 : Module.finrank ℂ ((X.tpow 1).tensor (Xs.tpow 1)).V = 1 := by
    rw [OMA.Aux100857.finrank_tensor]
    have a1 : Module.finrank ℂ (X.tpow 1).V = 1 := by
      show Module.finrank ℂ ((OMA.S_mo_100857.Rep.unit : OMA.S_mo_100857.Rep H).tensor X).V = 1
      rw [OMA.Aux100857.finrank_tensor, OMA.Aux100857.finrank_unit, hX]
    have a2 : Module.finrank ℂ (Xs.tpow 1).V = 1 := by
      show Module.finrank ℂ ((OMA.S_mo_100857.Rep.unit : OMA.S_mo_100857.Rep H).tensor Xs).V = 1
      rw [OMA.Aux100857.finrank_tensor, OMA.Aux100857.finrank_unit, hXs]
    rw [a1, a2]
  have f0 : Module.finrank ℂ ((X.tpow 0).tensor (Xs.tpow 0)).V = 1 := by
    rw [OMA.Aux100857.finrank_tensor]
    show Module.finrank ℂ (OMA.S_mo_100857.Rep.unit : OMA.S_mo_100857.Rep H).V
      * Module.finrank ℂ (OMA.S_mo_100857.Rep.unit : OMA.S_mo_100857.Rep H).V = 1
    rw [OMA.Aux100857.finrank_unit]
  have hcontra := hinj 1 1 0 0
    (OMA.Aux100857.iso_of_scalar _ _ _ s3 s4 (by rw [f1, f0]))
  omega
