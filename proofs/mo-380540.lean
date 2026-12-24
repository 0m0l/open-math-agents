import OMAStatements.S_mo_380540
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_380540.main := by
  intro C _ M N P F _ _ _ _ _ _ _ _ _ f g hgf
  have h0 : (g.rTensor F).comp (f.rTensor F) = 0 := by
    rw [← LinearMap.rTensor_comp, hgf, LinearMap.rTensor_zero]
  refine ⟨h0, ?_, ?_⟩
  · intro h
    exact LinearMap.exact_iff.mp
      (Module.Flat.rTensor_exact F (LinearMap.exact_iff.mpr h))
  · let f' : M →ₗ[C] LinearMap.ker g :=
      f.codRestrict (LinearMap.ker g) (fun x => LinearMap.congr_fun hgf x)
    let K := (LinearMap.range f).comap (LinearMap.ker g).subtype
    have hK : LinearMap.ker K.mkQ = LinearMap.range f' := by
      rw [Submodule.ker_mkQ]
      ext x
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, Subtype.ext hm⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, congrArg Subtype.val hm⟩
    let ψ := K.mkQ.rTensor F
    have hψs : Function.Surjective ψ :=
      LinearMap.rTensor_surjective F K.mkQ_surjective
    have hψ : LinearMap.ker ψ = LinearMap.range (f'.rTensor F) :=
      LinearMap.exact_iff.mp
        (rTensor_exact F (LinearMap.exact_iff.mpr hK) K.mkQ_surjective)
    let ι := (LinearMap.ker g).subtype.rTensor F
    have hιi : Function.Injective ι :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (LinearMap.ker g).injective_subtype
    have hι : LinearMap.ker (g.rTensor F) = LinearMap.range ι :=
      LinearMap.exact_iff.mp
        (Module.Flat.rTensor_exact F (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm))
    have hf : f.rTensor F = ι.comp (f'.rTensor F) := by
      rw [← LinearMap.rTensor_comp]
      rfl
    let h : (LinearMap.ker g) ⊗[C] F →ₗ[C] LinearMap.ker (g.rTensor F) :=
      ι.codRestrict _ (fun x => by rw [hι]; exact ⟨x, rfl⟩)
    have hs : Function.Surjective h := by
      rintro ⟨y, hy⟩
      have hy' := hy
      rw [hι] at hy'
      obtain ⟨x, hx⟩ := hy'
      exact ⟨x, Subtype.ext hx⟩
    let L := (LinearMap.range (f.rTensor F)).comap (LinearMap.ker (g.rTensor F)).subtype
    let q := L.mkQ.comp h
    have hqs : Function.Surjective q := L.mkQ_surjective.comp hs
    have hq : LinearMap.ker q = LinearMap.ker ψ := by
      rw [hψ, LinearMap.ker_comp, Submodule.ker_mkQ]
      ext x
      constructor
      · rintro ⟨m, hm⟩
        rw [hf] at hm
        exact ⟨m, hιi hm⟩
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [hf, LinearMap.comp_apply, hm]
        rfl
    exact ⟨(q.quotKerEquivOfSurjective hqs).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hq ≪≫ₗ ψ.quotKerEquivOfSurjective hψs⟩
