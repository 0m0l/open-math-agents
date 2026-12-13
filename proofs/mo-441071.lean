import OMAStatements.S_mo_441071
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

namespace OMA.S_mo_441071

universe u v w

section Algebra

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A]
variable {M : Type v} [AddCommGroup M] [Module A M]

private theorem simpleOverQuotient (I : Ideal A) [I.IsTwoSided]
    (h : Module.IsTorsionBySet A M I) [IsSimpleModule A M] :
    let := h.module
    IsSimpleModule (A ⧸ I) M := by
  let moduleQuotient := h.module
  exact (h.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance

variable [Module K M] [IsScalarTower K A M] [Module.Finite K M] [IsSimpleModule A M]

/-- The annihilator quotient embeds in a finite power of its faithful simple module. -/
private theorem annihilatorQuotient :
    IsSimpleRing (A ⧸ Module.annihilator A M) ∧ Module.Finite K (A ⧸ Module.annihilator A M) := by
  let I := Module.annihilator A M
  let h := Module.isTorsionBySet_annihilator A M
  let : Module (A ⧸ I) M := h.module
  let : IsScalarTower K (A ⧸ I) M := h.isScalarTower
  let : IsSimpleModule (A ⧸ I) M := simpleOverQuotient I h
  let : Nontrivial M := IsSimpleModule.nontrivial A M
  let : Nontrivial (A ⧸ I) := Module.nontrivial (A ⧸ I) M
  let action : (A ⧸ I) →ₐ[K] Module.End K M := Algebra.lsmul K K M
  have action_injective : Function.Injective action := by
    refine (injective_iff_map_eq_zero action).mpr ?_
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    intro ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Module.mem_annihilator.mpr fun m => LinearMap.congr_fun ha m
  let : Module.Finite K (A ⧸ I) := Module.Finite.of_injective action.toLinearMap action_injective
  let b := Module.finBasis K M
  let evaluate : (A ⧸ I) →ₗ[A ⧸ I] (Fin (Module.finrank K M) → M) :=
    LinearMap.pi fun j => LinearMap.toSpanSingleton (A ⧸ I) M (b j)
  have evaluate_injective : Function.Injective evaluate := by
    intro a b' hab
    exact action_injective (b.ext fun j => congrFun hab j)
  let : IsSemisimpleRing (A ⧸ I) :=
    IsSemisimpleModule.of_injective evaluate evaluate_injective
  have same_type : IsIsotypicOfType (A ⧸ I) (A ⧸ I) M := by
    intro J hJ
    have : Nontrivial J := IsSimpleModule.nontrivial (A ⧸ I) J
    obtain ⟨x, hx⟩ := exists_ne (0 : J)
    have hxe : evaluate x ≠ 0 := by
      intro he
      apply hx
      apply Subtype.ext
      exact evaluate_injective (he.trans evaluate.map_zero.symm)
    obtain ⟨j, hj⟩ : ∃ j, evaluate x j ≠ 0 := by
      by_contra! hall
      exact hxe (funext hall)
    let f : J →ₗ[A ⧸ I] M := (LinearMap.proj j).comp (evaluate.comp J.subtype)
    have hf : f ≠ 0 := fun hzero => hj (LinearMap.congr_fun hzero x)
    exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)⟩
  exact ⟨(isSimpleRing_isArtinianRing_iff.mpr
    ⟨inferInstance, same_type.isIsotypic, inferInstance⟩).1, inferInstance⟩

end Algebra

section FreeAlgebra

variable {K : Type u} [Field K]
variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
variable [Module K M] [Module K N] [Module (TwoGeneratorAlgebra K) M] [Module (TwoGeneratorAlgebra K) N]
variable [IsScalarTower K (TwoGeneratorAlgebra K) M] [IsScalarTower K (TwoGeneratorAlgebra K) N]
variable [Module.Finite K M] [IsSimpleModule (TwoGeneratorAlgebra K) M]
variable [IsSimpleModule (TwoGeneratorAlgebra K) N]

private theorem realizesParameter (I : Ideal (TwoGeneratorAlgebra K)) (hI : IsParameter I) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module (TwoGeneratorAlgebra K) L)
      (_ : IsScalarTower K (TwoGeneratorAlgebra K) L),
      Module.Finite K L ∧ IsSimpleModule (TwoGeneratorAlgebra K) L ∧
        Module.annihilator (TwoGeneratorAlgebra K) L = I := by
  obtain ⟨hTwoSided, hSimple, hFinite⟩ := hI
  let Q := TwoGeneratorAlgebra K ⧸ I
  let : IsSimpleRing Q := hSimple
  let : Module.Finite K Q := hFinite
  let : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  obtain ⟨J, hJ⟩ := IsSemisimpleModule.exists_simple_submodule Q Q
  let moduleA : Module (TwoGeneratorAlgebra K) J := Module.compHom J (Ideal.Quotient.mk I)
  let moduleK : Module K J := inferInstanceAs (Module K (J.restrictScalars K))
  have tower : IsScalarTower K (TwoGeneratorAlgebra K) J :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let restriction : J →ₛₗ[Ideal.Quotient.mk I] J :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hJ' : IsSimpleModule (TwoGeneratorAlgebra K) J :=
    (restriction.isSimpleModule_iff_of_bijective Function.bijective_id).mpr hJ
  have hFiniteJ : Module.Finite K J :=
    inferInstanceAs (Module.Finite K (J.restrictScalars K))
  refine ⟨J, inferInstance, moduleK, moduleA, tower, hFiniteJ, hJ', ?_⟩
  have : Nontrivial J := IsSimpleModule.nontrivial Q J
  have hAnn : Module.annihilator Q J = ⊥ :=
    ((isSimpleRing_iff_isTwoSided_imp.mp hSimple).2
      (Module.annihilator Q J) inferInstance).resolve_right fun htop =>
      (not_subsingleton J) (Module.annihilator_eq_top_iff.mp htop)
  ext a
  rw [Module.mem_annihilator, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← hAnn,
    Module.mem_annihilator]
  rfl

omit [Module K N] [IsScalarTower K (TwoGeneratorAlgebra K) N] in
private theorem isoOfAnnihilatorEq
    (e : Module.annihilator (TwoGeneratorAlgebra K) M =
      Module.annihilator (TwoGeneratorAlgebra K) N) :
    Nonempty (M ≃ₗ[TwoGeneratorAlgebra K] N) := by
  let I := Module.annihilator (TwoGeneratorAlgebra K) M
  let Q := TwoGeneratorAlgebra K ⧸ I
  let hM := Module.isTorsionBySet_annihilator (TwoGeneratorAlgebra K) M
  have hN : Module.IsTorsionBySet (TwoGeneratorAlgebra K) N I := by
    simpa only [I, e] using Module.isTorsionBySet_annihilator (TwoGeneratorAlgebra K) N
  let : Module Q M := hM.module
  let : Module Q N := hN.module
  let : IsSimpleModule Q M := simpleOverQuotient I hM
  let : IsSimpleModule Q N := simpleOverQuotient I hN
  have hq := annihilatorQuotient (K := K) (A := TwoGeneratorAlgebra K) (M := M)
  let : IsSimpleRing Q := hq.1
  let : Module.Finite K Q := hq.2
  let : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  obtain ⟨J, ⟨f⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule Q M
  obtain ⟨L, ⟨g⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule Q N
  let : IsSimpleModule Q J := f.isSimpleModule_iff.mp inferInstance
  let : IsSimpleModule Q L := g.isSimpleModule_iff.mp inferInstance
  obtain ⟨h⟩ := IsSimpleRing.isIsotypic Q Q J L
  let equiv := (f.trans h.symm).trans g.symm
  exact ⟨{ equiv.toAddEquiv with
    map_smul' := fun a m => equiv.map_smul (Ideal.Quotient.mk I a) m }⟩

private theorem isoIffGeneratorEquations :
    Nonempty (M ≃ₗ[TwoGeneratorAlgebra K] N) ↔
      ∃ f : M →ₗ[K] N, f ≠ 0 ∧
        ∀ (i : Bool) (j : Fin (Module.finrank K M)),
          f (FreeAlgebra.ι K i • Module.finBasis K M j) =
            FreeAlgebra.ι K i • f (Module.finBasis K M j) := by
  constructor
  · rintro ⟨e⟩
    let : Nontrivial M := IsSimpleModule.nontrivial (TwoGeneratorAlgebra K) M
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    refine ⟨e.toLinearMap.restrictScalars K, ?_, fun i j => e.map_smul _ _⟩
    intro h
    exact hm (e.injective ((LinearMap.congr_fun h m).trans e.map_zero.symm))
  · rintro ⟨f, hf, hgen⟩
    let mAction : TwoGeneratorAlgebra K →ₐ[K] Module.End K M := Algebra.lsmul K K M
    let nAction : TwoGeneratorAlgebra K →ₐ[K] Module.End K N := Algebra.lsmul K K N
    have generator (i : Bool) (m : M) : f (FreeAlgebra.ι K i • m) = FreeAlgebra.ι K i • f m := by
      have h : f.comp (mAction (FreeAlgebra.ι K i)) = (nAction (FreeAlgebra.ι K i)).comp f :=
        (Module.finBasis K M).ext (hgen i)
      exact LinearMap.congr_fun h m
    have commutes (a : TwoGeneratorAlgebra K) : ∀ m, f (a • m) = a • f m := by
      induction a using FreeAlgebra.induction with
      | grade0 k => intro m; simp
      | grade1 i => exact generator i
      | mul a b ha hb => intro m; rw [mul_smul, ha, hb, ← mul_smul]
      | add a b ha hb => intro m; simp only [add_smul, map_add, ha, hb]
    let g : M →ₗ[TwoGeneratorAlgebra K] N := { f.toAddHom with map_smul' := commutes }
    have hg : g ≠ 0 := fun h => hf (LinearMap.ext fun m => LinearMap.congr_fun h m)
    exact ⟨LinearEquiv.ofBijective g (LinearMap.bijective_of_ne_zero hg)⟩

end FreeAlgebra

end OMA.S_mo_441071

open OMA.S_mo_441071 in
theorem OMA.solution : type_of% @OMA.S_mo_441071.main := by
  intro K fieldK
  refine ⟨?_, realizesParameter, ?_⟩
  · intro M _ _ _ _ _ _
    exact ⟨inferInstance, annihilatorQuotient⟩
  · intro M N _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨⟨fun ⟨e⟩ => e.annihilator_eq, isoOfAnnihilatorEq⟩, isoIffGeneratorEquations⟩
