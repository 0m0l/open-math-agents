import OMAStatements.S_arxiv_2212_12198
import Mathlib

open scoped TensorProduct

namespace OMA_Helpers

open OMA.S_arxiv_2212_12198

variable {k C : Type} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

theorem hom_ext {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {hV : RightComodule k C V} {hW : RightComodule k C W} {f g : ComoduleHom hV hW}
    (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g := by
  cases f; cases g
  congr
  exact LinearMap.ext h

noncomputable def E (k C ι : Type) [Field k] [AddCommGroup C] [Module k C] :
    (ι →₀ k) ⊗[k] C ≃ₗ[k] (ι →₀ C) := by
  classical exact TensorProduct.finsuppScalarLeft k C ι

theorem E_single {ι : Type} (i : ι) (a : k) (c : C) :
    E k C ι (Finsupp.single i a ⊗ₜ c) = Finsupp.single i (a • c) := by
  classical
  ext j
  rw [E, TensorProduct.finsuppScalarLeft_apply_tmul_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Finsupp.single_apply, h]

theorem coact_single {ι : Type} (i : ι) (c : C) :
    (directSumComodule k C ι).coact (Finsupp.single i c) =
      (Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor C (Coalgebra.comul (R := k) c) := by
  simp [directSumComodule]

theorem coact_E {ι : Type} (t : (ι →₀ k) ⊗[k] C) :
    (directSumComodule k C ι).coact (E k C ι t) =
      (E k C ι).toLinearMap.rTensor C ((TensorProduct.assoc k (ι →₀ k) C C).symm
        ((Coalgebra.comul (R := k) (A := C)).lTensor (ι →₀ k) t)) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f c =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | single i a =>
      rw [E_single, coact_single, LinearMap.lTensor_tmul, map_smul]
      generalize Coalgebra.comul (R := k) c = t
      induction t with
      | zero => simp
      | add a b ha hb => simp only [smul_add, TensorProduct.tmul_add, map_add, ha, hb]
      | tmul u v =>
        simp [E_single, TensorProduct.smul_tmul']

theorem assoc_symm_nat {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (φ : A →ₗ[k] B) (t : A ⊗[k] (C ⊗[k] C)) :
    (φ.rTensor C).rTensor C ((TensorProduct.assoc k A C C).symm t) =
      (TensorProduct.assoc k B C C).symm (φ.rTensor (C ⊗[k] C) t) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a t =>
    induction t with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul u v => simp

noncomputable def lft {W ι : Type} [AddCommGroup W] [Module k W] (hW : RightComodule k C W)
    (φ : W →ₗ[k] (ι →₀ k)) : ComoduleHom hW (directSumComodule k C ι) where
  toLinearMap := (E k C ι).toLinearMap ∘ₗ φ.rTensor C ∘ₗ hW.coact
  comm x := by
    have h := hW.coassoc x
    rw [← LinearEquiv.eq_symm_apply] at h
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, coact_E, assoc_symm_nat]
    congr 2
    exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ _ _).trans
      (LinearMap.lTensor_comp_rTensor _ _ _).symm) _

theorem lft_counit {ι : Type} (x : ι →₀ C) :
    E k C ι ((Finsupp.mapRange.linearMap (α := ι) (Coalgebra.counit (R := k) (A := C))).rTensor C
      ((directSumComodule k C ι).coact x)) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i c =>
    rw [coact_single]
    have h : ∀ t : C ⊗[k] C, E k C ι ((Finsupp.mapRange.linearMap (α := ι)
        (Coalgebra.counit (R := k) (A := C))).rTensor C
          ((Finsupp.lsingle i : C →ₗ[k] ι →₀ C).rTensor C t)) =
        Finsupp.single i (TensorProduct.lid k C
          ((Coalgebra.counit (R := k) (A := C)).rTensor C t)) := by
      intro t
      induction t with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, Finsupp.single_add]
      | tmul u v => simp [E_single]
    rw [h, Coalgebra.rTensor_counit_comul]
    simp

end OMA_Helpers

open OMA.S_arxiv_2212_12198 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12198.main := by
  intro k C V _ _ _ _ _ _ hV
  constructor
  · intro hinj
    let b := Module.Basis.ofVectorSpace k V
    let s := lft hV b.repr.toLinearMap
    have hs : Function.Injective s.toLinearMap := by
      have h1 : Function.Injective hV.coact := by
        intro x y hxy
        rw [← hV.counit x, ← hV.counit y, hxy]
      have h2 : Function.Injective (b.repr.toLinearMap.rTensor C) :=
        (LinearEquiv.rTensor C b.repr).injective
      exact (E k C _).injective.comp (h2.comp h1)
    obtain ⟨r, hr⟩ := hinj _ _ hV (directSumComodule k C _) s (ComoduleHom.id hV) hs
    exact ⟨_, s, r, hr⟩
  · rintro ⟨ι, s, r, hrs⟩ U W _ _ _ _ hU hW i g hi
    obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
    let φ := (Finsupp.mapRange.linearMap (α := ι) (Coalgebra.counit (R := k) (A := C)))
    let f := s.comp g
    refine ⟨r.comp (lft hW ((φ ∘ₗ f.toLinearMap) ∘ₗ p)), hom_ext fun x => ?_⟩
    have key : (lft hW ((φ ∘ₗ f.toLinearMap) ∘ₗ p)).toLinearMap (i.toLinearMap x)
        = f.toLinearMap x := by
      change E k C ι (((φ ∘ₗ f.toLinearMap) ∘ₗ p).rTensor C (hW.coact (i.toLinearMap x))) = _
      rw [← i.comm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.comp_assoc, hp,
        LinearMap.comp_id, LinearMap.rTensor_comp, LinearMap.comp_apply, f.comm]
      exact lft_counit _
    change r.toLinearMap ((lft hW ((φ ∘ₗ f.toLinearMap) ∘ₗ p)).toLinearMap (i.toLinearMap x)) = _
    rw [key]
    exact congrArg (fun h => h.toLinearMap (g.toLinearMap x)) hrs
