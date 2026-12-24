import OMAStatements.S_mo_323128
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.DerivedCategory HomologicalComplex CategoryTheory.Category

universe u v t

namespace DerivedCategory

private theorem killSingle {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory C] {X Y : C} {i : ℤ} (hi : i ≠ 0)
    (a : (singleFunctor C 0).obj X ⟶ (singleFunctor C i).obj Y) :
    ∃ (Z : C) (f : Y ⟶ Z), Mono f ∧ a ≫ (singleFunctor C i).map f = 0 := by
  obtain ⟨L, g, s, hs, ha⟩ := left_fac
    (X := (single C (ComplexShape.up ℤ) 0).obj X)
    (Y := (single C (ComplexShape.up ℤ) i).obj Y) a
  have := (isIso_Q_map_iff_quasiIso C s).mp hs
  have : QuasiIsoAt s i := inferInstance
  have : IsIso (homologyMap s i) := inferInstance
  let f := (singleObjHomologySelfIso (ComplexShape.up ℤ) i Y).inv ≫
    homologyMap s i ≫ L.homologyι i
  refine ⟨_, f, by dsimp [f]; infer_instance, ?_⟩
  let p := mkHomToSingle (L.pOpcycles i) (by simp)
  have he : (single C (ComplexShape.up ℤ) i).map f = s ≫ p := by
    apply to_single_hom_ext
    dsimp only [p, f]
    rw [single_map_f_self, comp_f, mkHomToSingle_f, homologyι_naturality,
      ← pOpcycles_singleObjOpcyclesSelfIso_inv, assoc, ← assoc
        (singleObjHomologySelfIso _ _ _).inv, singleObjHomologySelfIso_inv_homologyι,
      assoc, Iso.inv_hom_id_assoc, p_opcyclesMap_assoc]
  have hz : g ≫ p = 0 := by
    apply to_single_hom_ext
    exact (isZero_single_obj_X _ _ X i hi).eq_of_src _ _
  change a ≫ Q.map ((single C (ComplexShape.up ℤ) i).map f) = 0
  erw [ha, he, Q.map_comp, assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp, hz, Q.map_zero]
  rfl

private theorem killExt {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{t} C] {X Y : C} {n : ℕ} (x : Ext X Y (n+1)) :
    ∃ (Z : C) (f : Y ⟶ Z), Mono f ∧ x.comp (Ext.mk₀ f) rfl = 0 := by
  let := HasDerivedCategory.standard C
  let e := (singleFunctors C).shiftIso (((n+1 : ℕ) : ℤ)) (-(((n+1 : ℕ) : ℤ))) 0 (by simp)
  obtain ⟨Z, f, hf, h⟩ := killSingle (X := X) (Y := Y) (i := -(((n+1 : ℕ) : ℤ)))
    (by omega) (x.hom ≫ e.hom.app Y)
  refine ⟨Z, f, hf, ?_⟩
  apply Ext.ext
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Ext.zero_hom]
  apply (cancel_mono (e.hom.app Z)).mp
  rw [zero_comp, assoc]
  exact (congrArg (fun k => x.hom ≫ k) (e.hom.naturality f)).trans
    ((assoc _ _ _).symm.trans h)

end DerivedCategory

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_323128.main := by
  intro C D _ _ J K _ _ _ _ f _ L adj _ _ _ γ hγ
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let A := (constantSheaf K AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let a := γ A (Ext.mk₀ (𝟙 A))
  let φ := fun (n : ℕ) (F : Sheaf K AddCommGrpCat) =>
    (a.precomp (L.obj F) (zero_add n)).comp (L.mapExtAddHom A F n)
  have hφ (n : ℕ) (F : Sheaf K AddCommGrpCat) (x : F.H n) :
      φ n F x = a.comp (x.mapExactFunctor L) (zero_add n) := rfl
  have h0 : φ 0 = γ := by
    funext F
    apply AddMonoidHom.ext
    intro x
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    rw [Ext.addEquiv₀_symm_apply, hφ, Ext.mapExactFunctor_mk₀]
    exact (hγ g (Ext.mk₀ (𝟙 A))).symm.trans
      (congrArg (γ F) (Ext.mk₀_id_comp (Ext.mk₀ g)))
  have hd (n : ℕ) (S : ShortComplex (Sheaf K AddCommGrpCat))
      (h : S.ShortExact) (x : S.X₃.H n) :
      φ (n+1) S.X₁ (x.comp h.extClass rfl) =
        (φ n S.X₃ x).comp (h.map_of_exact L).extClass rfl := by
    rw [hφ, hφ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm
  refine ⟨φ, ⟨h0, ?_, hd⟩, ?_⟩
  · intro n F G g x
    rw [hφ, hφ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact (Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)).symm
  · rintro ψ ⟨hψ, _, hδ⟩
    funext n
    induction n with
    | zero => exact hψ.trans h0.symm
    | succ n ih =>
      funext F
      apply AddMonoidHom.ext
      intro x
      obtain ⟨Z, i, hi, hx⟩ := DerivedCategory.killExt x
      let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
      have hs : S.ShortExact :=
        { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel i)
          mono_f := hi
          epi_g := by dsimp [S]; infer_instance }
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ A hs x hx (rfl : n + 1 = _)
      rw [← hy]
      exact (hδ n S hs y).trans (by rw [ih]; exact (hd n S hs y).symm)
