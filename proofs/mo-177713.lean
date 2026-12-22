import OMAStatements.S_mo_177713

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_177713

noncomputable section

private abbrev FiniteAb := AddCommGrpCat.isFinite.FullSubcategory

local instance : AddCommGrpCat.isFinite.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape <| by
    intro J hJ
    constructor
    intro X hX
    rcases hX with ⟨P⟩
    let (j : Discrete J) : Finite (P.diag.obj j) := P.prop_diag_obj j
    let c := (forget AddCommGrpCat).mapCone P.cone
    have hc : IsLimit c := isLimitOfPreserves (forget AddCommGrpCat) P.isLimit
    have h := (Types.isLimit_iff_bijective_sectionOfCone c).mp ⟨hc⟩
    exact Finite.of_injective (Types.sectionOfCone c) h.injective

private def finiteFin (n : ℕ) (G : AddCommGroup (Fin n)) : FiniteAb :=
  ⟨@AddCommGrpCat.of (Fin n) G, inferInstanceAs (Finite (Fin n))⟩

private abbrev SmallAb := InducedCategory FiniteAb (fun x : Σ n, AddCommGroup (Fin n) =>
  finiteFin x.1 x.2)

private def F : SmallAb ⥤ FiniteAb :=
  inducedFunctor (fun x : Σ n, AddCommGroup (Fin n) => finiteFin x.1 x.2)

local instance : F.IsEquivalence where
  full := inferInstanceAs (inducedFunctor _).Full
  faithful := inferInstanceAs (inducedFunctor _).Faithful
  essSurj := ⟨fun X => by
    let : Finite X.obj := X.property
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.obj
    let G := e.symm.addCommGroup
    let a : (F.obj ⟨n, G⟩).obj ≃+ X.obj :=
      { toEquiv := e.symm
        map_add' := fun x y => by
          change e.symm (e (e.symm x + e.symm y)) = _
          exact e.symm_apply_apply _ }
    exact ⟨⟨n, G⟩, ⟨AddCommGrpCat.isFinite.isoMk a.toAddCommGrpIso⟩⟩⟩

local instance : Preadditive SmallAb :=
  Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful F)

local instance : HasFiniteProducts SmallAb :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F⟩

local instance : Abelian SmallAb := abelianOfEquivalence F

private abbrev A := Ind SmallAb

private def J : FiniteAb ⥤ A := F.inv ⋙ Ind.yoneda

local instance : J.Full := inferInstanceAs (F.inv ⋙ Ind.yoneda).Full
local instance : J.Faithful := inferInstanceAs (F.inv ⋙ Ind.yoneda).Faithful
local instance : PreservesFiniteColimits J :=
  inferInstanceAs (PreservesFiniteColimits (F.inv ⋙ Ind.yoneda))

local instance : J.PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels J

private def cyclic (n : ℕ) [NeZero n] : FiniteAb :=
  ⟨AddCommGrpCat.of (ZMod n), inferInstanceAs (Finite (ZMod n))⟩

private def red (n : ℕ) : cyclic ((n + 1) * 2) ⟶ cyclic 2 :=
  AddCommGrpCat.isFinite.homMk
    (AddCommGrpCat.ofHom (ZMod.castHom (dvd_mul_left 2 (n + 1)) (ZMod 2)).toAddMonoidHom)

private lemma red_epi (n : ℕ) : Epi (red n) := by
  have h : Epi (AddCommGrpCat.isFinite.ι.map (red n)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (ZMod.castHom_surjective (dvd_mul_left 2 (n + 1)))
  exact Functor.epi_of_epi_map AddCommGrpCat.isFinite.ι h

private lemma group_map_zero (U : FiniteAb)
    (g : U ⟶ cyclic ((Nat.card U.obj - 1 + 1) * 2)) :
    g ≫ red (Nat.card U.obj - 1) = 0 := by
  let : Finite U.obj := U.property
  let m := Nat.card U.obj
  have hm : 0 < m := Nat.card_pos
  have heq : m - 1 + 1 = m := by omega
  apply AddCommGrpCat.isFinite.ι.map_injective
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  let y : ZMod ((m - 1 + 1) * 2) := g.hom x
  have hy : m • y = 0 := by
    change m • g.hom x = 0
    rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
  let : NeZero ((m - 1 + 1) * 2) := ⟨by omega⟩
  have hd : (m - 1 + 1) * 2 ∣ m * y.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hy
  have heven : 2 ∣ y.val := Nat.dvd_of_mul_dvd_mul_left hm (by simpa only [heq] using hd)
  change ZMod.castHom (dvd_mul_left 2 (m - 1 + 1)) (ZMod 2) y = 0
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
  exact heven

private lemma reduction_obstruction {T : A} (p : T ⟶ J.obj (cyclic 2))
    (q : ∀ n, T ⟶ J.obj (cyclic ((n + 1) * 2)))
    (hq : ∀ n, q n ≫ J.map (red n) = p) : p = 0 := by
  apply Ind.isSeparating_range_yoneda p 0
  rintro _ ⟨c⟩ h
  let e : Ind.yoneda.obj c ≅ J.obj (F.obj c) :=
    Ind.yoneda.mapIso (F.asEquivalence.unitIso.app c)
  let n := Nat.card (F.obj c).obj - 1
  let g : F.obj c ⟶ cyclic ((n + 1) * 2) := J.preimage (e.inv ≫ h ≫ q n)
  have hg : e.inv ≫ h ≫ q n = J.map g := (J.map_preimage _).symm
  rw [comp_zero, ← cancel_epi e.inv, comp_zero]
  calc
    e.inv ≫ h ≫ p = (e.inv ≫ h ≫ q n) ≫ J.map (red n) := by
      simp only [Category.assoc, hq]
    _ = J.map (g ≫ red n) := by rw [hg, J.map_comp]
    _ = 0 := by rw [group_map_zero, J.map_zero]

private lemma prod_not_epi :
    ¬ Epi (CategoryTheory.Limits.Pi.map (fun n => J.map (red n))) := by
  intro he
  let f : (∏ᶜ fun n => J.obj (cyclic ((n + 1) * 2))) ⟶
      (∏ᶜ fun _ : ℕ => J.obj (cyclic 2)) :=
    CategoryTheory.Limits.Pi.map (fun n => J.map (red n))
  let d : J.obj (cyclic 2) ⟶ (∏ᶜ fun _ : ℕ => J.obj (cyclic 2)) :=
    CategoryTheory.Limits.Pi.lift (fun _ => 𝟙 _)
  let : Epi f := he
  let p := pullback.snd f d
  have hp : p = 0 := by
    apply reduction_obstruction p (fun n => pullback.fst f d ≫
      CategoryTheory.Limits.Pi.π _ n)
    intro n
    have h := congrArg (fun k => k ≫ CategoryTheory.Limits.Pi.π _ n)
      (pullback.condition (f := f) (g := d))
    simpa [f, d, p, Category.assoc] using h
  have hid : 𝟙 (J.obj (cyclic 2)) = 0 := by
    apply (cancel_epi p).mp
    rw [hp, zero_comp, zero_comp]
  have hsmall : 𝟙 (cyclic 2) = 0 := J.map_injective (by simpa using hid)
  have hgroup : (1 : ZMod 2) = 0 := by
    exact congrArg (fun k : cyclic 2 ⟶ cyclic 2 => k.hom (1 : ZMod 2)) hsmall
  exact one_ne_zero hgroup

theorem counterexample : ¬ (type_of% @OMA.S_mo_177713.main) := by
  intro H
  exact prod_not_epi (H A (fun n => J.map (red n)) (fun n => by
    let := red_epi n
    infer_instance))

end

end OMA.P_mo_177713

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177713.main) :=
  OMA.P_mo_177713.counterexample
