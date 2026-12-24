import OMAStatements.S_mo_198226
import Mathlib

namespace OMA_H_C

open CategoryTheory CategoryTheory.Limits OMA.S_mo_198226 OMA.S_mo_198226.MO198226

variable {C : Type 1} [Category.{0} C] [Abelian C]

theorem vanish {X : C} (S : Splitting X) (Y : Red C) (f : X ⟶ Y.obj) :
    S.p ≫ S.s ≫ f = f := by
  have h := congrArg (fun k => k ≫ f) S.ab
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc,
    (Y.property _ S.inj (S.b ≫ f)), comp_zero] at h
  exact (sub_eq_zero.mp h).symm

noncomputable def equiv (S : ∀ X : C, Splitting X) (X : C) (Y : Red C) :
    ((S X).R ⟶ Y) ≃ (X ⟶ Y.obj) where
  toFun f := (S X).p ≫ f.hom
  invFun f := ObjectProperty.homMk ((S X).s ≫ f)
  left_inv f := by
    apply (reduced C).ι.map_injective
    change (S X).s ≫ (S X).p ≫ f.hom = f.hom
    rw [← Category.assoc, (S X).sp, Category.id_comp]
  right_inv f := vanish (S X) Y f

theorem general : GeneralCase := by
  intro C _ _ _ _ _ H
  classical
  let S := fun X => (H X).some
  have zC : IsZero (⊤_ C) := (IsZero.iff_id_eq_zero _).mpr (terminalIsTerminal.hom_ext _ _)
  let G := (reduced C).ι
  let E : ∀ X Y, ((S X).R ⟶ Y) ≃ (X ⟶ G.obj Y) := equiv S
  have hn : ∀ X Y Y' g h, E X Y' (h ≫ g) = E X Y h ≫ G.map g := by
    intros
    exact (Category.assoc _ _ _).symm
  let Q := Adjunction.leftAdjointOfEquiv E hn
  let adj : Q ⊣ G := Adjunction.adjunctionOfEquivLeft E hn
  have hm {X Y : C} (f : X ⟶ Y) : (Q.map f).hom = (S X).s ≫ f ≫ (S Y).p := by
    change (S X).s ≫ f ≫ (S Y).p ≫ 𝟙 _ = _
    simp
  haveI : Reflective G := { L := Q, adj := adj }
  haveI : Q.IsLeftAdjoint := adj.isLeftAdjoint
  haveI : HasColimits (Red C) := hasColimits_of_reflective G
  haveI : HasLimits (Red C) := by
    constructor
    intro K _
    constructor
    intro F
    have h : reduced C (limit (F ⋙ G)) := by
      intro J hJ u
      apply limit.hom_ext
      intro j
      simpa using (F.obj j).property J hJ (u ≫ limit.π (F ⋙ G) j)
    haveI := createsLimitFullSubcategoryInclusion F h
    exact hasLimit_of_created F G
  haveI : HasZeroObject (Red C) := by
    let Z : Red C := ⟨⊤_ C, fun _ _ _ => zC.eq_of_tgt _ _⟩
    exact ⟨⟨Z, IsZero.of_full_of_faithful_of_isZero G Z zC⟩⟩
  haveI : Q.Additive := ⟨by
    intros
    apply G.map_injective
    change (Q.map (_ + _)).hom = (Q.map _).hom + (Q.map _).hom
    simp only [hm, Preadditive.add_comp, Preadditive.comp_add]⟩
  have hz (I : C) (hi : Injective I) : IsZero (Q.obj I) := by
    apply IsZero.of_full_of_faithful_of_isZero G
    apply (IsZero.iff_id_eq_zero _).mpr
    change 𝟙 (S I).R.obj = 0
    rw [← (S I).sp, (S I).R.property I hi (S I).p, comp_zero]
  refine ⟨⟨inferInstance, inferInstance, inferInstance, fun A B _ _ u F =>
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩⟩, Q, ?_, ?_, ?_⟩
  · refine ⟨⟨?_⟩, ⟨?_⟩, inferInstance, ?_⟩
    · intro X Y f
      refine ⟨(S X).p ≫ f.hom ≫ (S Y).s, G.map_injective ?_⟩
      change (Q.map _).hom = f.hom
      simp only [hm, Category.assoc]
      rw [← Category.assoc (S X).s, (S X).sp, Category.id_comp, (S Y).sp]
      exact Category.comp_id (obj := C) f.hom
    · intro Y
      exact ⟨Y.obj, ⟨asIso (adj.counit.app Y)⟩⟩
    · intro X Y f g
      rw [← sub_eq_zero, ← Q.map_sub]
      constructor
      · intro h
        have h' : (S X).s ≫ (f - g) ≫ (S Y).p = 0 := by
          have hh := congrArg (fun k => G.map k) h
          change (Q.map (f - g)).hom = 0 at hh
          simpa only [hm] using hh
        have he : (f - g) ≫ (S Y).p = 0 := by
          rw [← vanish (S X) (S Y).R ((f - g) ≫ (S Y).p), h', comp_zero]
        refine ⟨(S Y).J, (S Y).inj, (f - g) ≫ (S Y).a, (S Y).b, ?_⟩
        rw [Category.assoc, ← (S Y).ab, Preadditive.comp_sub, Category.comp_id,
          ← Category.assoc, he, zero_comp, sub_zero]
      · rintro ⟨J, hJ, a, b, h⟩
        apply G.map_injective
        change (Q.map (f - g)).hom = 0
        rw [hm, h, Category.assoc, (S Y).R.property J hJ (b ≫ (S Y).p),
          comp_zero, comp_zero]
  · intro W X Y Z f g h i p
    exact p.map Q
  · intro X I f hX hI hf
    have z := hz I hI
    refine ⟨?_, z, ?_⟩
    · intro e
      have zx := (asIso (Q.map f)).isZero_iff.mpr z
      have hp : (S X).p = 0 := by
        have zz := zx.eq_of_src (𝟙 (Q.obj X)) 0
        have hh : 𝟙 (S X).R.obj = 0 := congrArg (fun k => G.map k) zz
        calc
          (S X).p = (S X).p ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = 0 := by rw [hh, comp_zero]
      have hh := (S X).ab
      rw [hp, zero_comp, sub_zero] at hh
      letI := (S X).inj
      apply hX.1
      constructor
      intro U V g m _
      obtain ⟨k, hk⟩ := (S X).inj.factors (g ≫ (S X).a) m
      exact ⟨k ≫ (S X).b, by rw [← Category.assoc, hk, Category.assoc, ← hh, Category.comp_id]⟩
    · apply IsPushout.mk' (z.eq_of_tgt _ _)
      · intros; apply z.eq_of_src
      · intro T a b _
        exact ⟨a, Category.id_comp _, z.eq_of_src _ _⟩

theorem roots (J : AddCommGrpCat.{0}) (hJ : Injective J) (x : J) (n : ℤ) (hn : n ≠ 0) :
    ∃ y : J, n • y = x := by
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ := AddCommGrpCat.ofHom
    { toFun := fun k => k * n, map_zero' := zero_mul _, map_add' := fun _ _ => add_mul _ _ _ }
  let g : AddCommGrpCat.of ℤ ⟶ J := AddCommGrpCat.ofHom
    { toFun := fun k => k • x, map_zero' := zero_zsmul _, map_add' := fun _ _ => add_zsmul _ _ _ }
  letI : Mono f := (AddCommGrpCat.mono_iff_injective _).mpr (fun a b h =>
    mul_right_cancel₀ hn h)
  obtain ⟨k, hk⟩ := hJ.factors g f
  refine ⟨k 1, ?_⟩
  have e := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hk) (1 : ℤ)
  change k (1 * n) = (1 : ℤ) • x at e
  rw [one_mul, one_zsmul] at e
  change n • k.hom (1 : ℤ) = x
  rw [← map_zsmul, zsmul_one]
  exact e

noncomputable def divisible (A : Type) [AddCommGroup A]
    (h : ∀ (a : A) (n : ℤ), n ≠ 0 → ∃ b : A, n • b = a) : DivisibleBy A ℤ := by
  classical
  exact ⟨fun a n => if e : n = 0 then 0 else (h a n e).choose, by simp,
    fun {n} a hn => by simpa [hn] using (h a n hn).choose_spec⟩

theorem splitAb (X : AddCommGrpCat.{0}) : Nonempty (Splitting X) := by
  classical
  let T : Set X := {x | ∃ (J : AddCommGrpCat.{0}), Injective J ∧ ∃ (u : J ⟶ X) (j : J), u j = x}
  let D := AddSubgroup.closure T
  have hd (x : D) (n : ℤ) (hn : n ≠ 0) : ∃ y : D, n • y = x := by
    obtain ⟨x, hx⟩ := x
    suffices ∃ y ∈ D, n • y = x by
      obtain ⟨y, hy, e⟩ := this
      exact ⟨⟨y, hy⟩, Subtype.ext e⟩
    refine AddSubgroup.closure_induction (p := fun x _ => ∃ y ∈ D, n • y = x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨J, hJ, u, j, rfl⟩
      obtain ⟨y, hy⟩ := roots J hJ j n hn
      exact ⟨u y, AddSubgroup.subset_closure ⟨J, hJ, u, y, rfl⟩, by rw [← map_zsmul, hy]⟩
    · exact ⟨0, D.zero_mem, smul_zero _⟩
    · rintro x y _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, D.add_mem ha hb, smul_add _ _ _⟩
    · rintro x _ ⟨a, ha, rfl⟩
      exact ⟨-a, D.neg_mem ha, smul_neg _ _⟩
  letI := divisible D hd
  let J := AddCommGrpCat.of D
  let b : J ⟶ X := AddCommGrpCat.ofHom D.subtype
  letI : Mono b := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  let a := Injective.factorThru (𝟙 J) b
  have ba : b ≫ a = 𝟙 J := Injective.comp_factorThru _ _
  let R : Red AddCommGrpCat := ⟨kernel a, by
    intro I hI u
    apply (cancel_mono (kernel.ι a)).mp
    rw [zero_comp]
    ext x
    let v := u ≫ kernel.ι a
    let y : D := ⟨v x, AddSubgroup.subset_closure ⟨I, hI, v, x, rfl⟩⟩
    have hy : a (v x) = 0 := by
      have e : v ≫ a = 0 := by simp [v, Category.assoc]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x
    have he := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ba) y
    change a (v x) = y at he
    exact congrArg Subtype.val (he.symm.trans hy)⟩
  let s : R.obj ⟶ X := kernel.ι a
  let p : X ⟶ R.obj := kernel.lift a (𝟙 X - a ≫ b) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ba, Category.comp_id, sub_self])
  have ps : p ≫ s = 𝟙 X - a ≫ b := kernel.lift_ι _ _ _
  exact ⟨⟨R, J, inferInstance, p, s, a, b, (cancel_mono s).mp (by
    rw [Category.assoc, ps, Preadditive.comp_sub, Category.comp_id, ← Category.assoc]
    simp [s]), by rw [ps, sub_sub_cancel]⟩⟩

end OMA_H_C

open CategoryTheory CategoryTheory.Limits OMA.S_mo_198226 OMA.S_mo_198226.MO198226 in
theorem OMA.solution : type_of% @OMA.S_mo_198226.main := by
  have hQ : Injective (AddCommGrpCat.of ℚ) := inferInstance
  have hm : Mono integersInRationals := (AddCommGrpCat.mono_iff_injective _).mpr Int.cast_injective
  have hd : DimensionOne (AddCommGrpCat.of ℤ) := by
    refine ⟨?_, AddCommGrpCat.of ℚ, hQ, integersInRationals, hm, ?_⟩
    · intro h
      obtain ⟨y, hy⟩ := OMA_H_C.roots _ h 1 2 (by decide)
      change (2 : ℤ) • y = 1 at hy
      rw [zsmul_eq_mul] at hy
      have he : (2 : ℤ) * (show ℤ from y) = 1 := hy
      omega
    · letI := OMA_H_C.divisible (ℚ ⧸ integersInRationals.hom.range) (by
        intro a n hn
        induction a using QuotientAddGroup.induction_on with
        | _ x =>
          obtain ⟨y, hy⟩ := DivisibleBy.surjective_smul ℚ ℤ hn x
          change n • y = x at hy
          exact ⟨QuotientAddGroup.mk' _ y, by rw [← map_zsmul, hy]; rfl⟩)
      exact Injective.of_iso (AddCommGrpCat.cokernelIsoQuotient integersInRationals).symm inferInstance
  obtain ⟨hr, F, hs, hp, he⟩ := OMA_H_C.general AddCommGrpCat OMA_H_C.splitAb
  exact ⟨OMA_H_C.general, OMA_H_C.splitAb, hd, hQ, hm, hr, F, hs, hp,
    he integersInRationals hd hQ hm⟩
