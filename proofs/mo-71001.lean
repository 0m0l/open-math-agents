import OMAStatements.S_mo_71001

/-!
# Disproof of MathOverflow 71001

We disprove `OMA.S_mo_71001.main` by taking `A = B = ModuleCat.{0} (ZMod 2)`,
`C = ModuleCat.{0} ℤ`, and `F = G = ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))`.

Because `Int.castRingHom (ZMod 2) : ℤ →+* ZMod 2` is surjective, `F` is full and faithful,
exact, and admits both left and right adjoints (`extendScalars` and `coextendScalars`).
Hence the concrete pullback category `PullbackCat F F` is equivalent to `ModuleCat.{0} (ZMod 2)`
via `projA`, so it is abelian with enough injectives and exact additive projections `projA`
and `projB`. For `M = ModuleCat.of (ZMod 2) (ZMod 2)` and `X = ⟨M, M, Iso.refl (F.obj M)⟩`,
both `M` and `X` are projective, so `Ext^1_A(M, M)`, `Ext^1_B(M, M)`, and `Ext^2_D(X, X)` all
vanish. Exactness of the alleged sequence at `Ext^1_C(F M, F M)` would therefore force
`Ext^1_C(F M, F M) = 0`, contradicting the non-split short exact sequence
`0 → ZMod 2 → ZMod 4 → ZMod 2 → 0` in `ModuleCat.{0} ℤ`.
-/

namespace OMA.P_mo_71001

open CategoryTheory CategoryTheory.Limits OMA.S_mo_71001

/-- Restriction of scalars along `ℤ →+* ZMod 2`. -/
private noncomputable abbrev F₂ : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))

private lemma hom_ext {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {F : A ⥤ C} {G : B ⥤ C} {X Y : PullbackCat F G} {f g : X ⟶ Y}
    (hA : f.homA = g.homA) (hB : f.homB = g.homB) : f = g := by
  change PullbackCat.Hom X Y at f g
  cases f
  cases g
  cases hA
  cases hB
  rfl

/-- Every `ℤ`-linear map between `ZMod 2`-modules is `ZMod 2`-linear. -/
private noncomputable def liftHom {M N : ModuleCat.{0} (ZMod 2)}
    (g : F₂.obj M ⟶ F₂.obj N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := fun m => g m
      map_add' := fun x y => g.hom.map_add x y
      map_smul' := fun r m => by
        fin_cases r
        · change g ((0 : ZMod 2) • m) = (0 : ZMod 2) • g m
          rw [zero_smul, zero_smul]
          exact g.hom.map_zero
        · change g ((1 : ZMod 2) • m) = (1 : ZMod 2) • g m
          simp }

private lemma map_liftHom {M N : ModuleCat.{0} (ZMod 2)} (g : F₂.obj M ⟶ F₂.obj N) :
    F₂.map (liftHom g) = g := by
  ext m
  rfl

private noncomputable def liftIso {M N : ModuleCat.{0} (ZMod 2)}
    (e : F₂.obj M ≅ F₂.obj N) : M ≅ N where
  hom := liftHom e.hom
  inv := liftHom e.inv
  hom_inv_id := F₂.map_injective (by simp [map_liftHom])
  inv_hom_id := F₂.map_injective (by simp [map_liftHom])

/-- Diagonal functor `ModuleCat.{0} (ZMod 2) ⥤ PullbackCat F₂ F₂`. -/
private noncomputable def diagF : ModuleCat.{0} (ZMod 2) ⥤ PullbackCat F₂ F₂ where
  obj M := ⟨M, M, Iso.refl (F₂.obj M)⟩
  map u := ⟨u, u, by simp⟩
  map_id _ := hom_ext rfl rfl
  map_comp _ _ := hom_ext rfl rfl

/-- Equivalence `PullbackCat F₂ F₂ ≌ ModuleCat.{0} (ZMod 2)` with functor `projA F₂ F₂`. -/
private noncomputable def equivA : PullbackCat F₂ F₂ ≌ ModuleCat.{0} (ZMod 2) where
  functor := projA F₂ F₂
  inverse := diagF
  unitIso :=
    NatIso.ofComponents
      (fun X =>
        { hom := ⟨𝟙 X.objA, (liftIso X.iso).inv, by
            change F₂.map (𝟙 X.objA) ≫ (Iso.refl (F₂.obj X.objA)).hom =
              X.iso.hom ≫ F₂.map (liftHom X.iso.inv)
            simp [map_liftHom]⟩
          inv := ⟨𝟙 X.objA, (liftIso X.iso).hom, by
            change F₂.map (𝟙 X.objA) ≫ X.iso.hom =
              (Iso.refl (F₂.obj X.objA)).hom ≫ F₂.map (liftHom X.iso.hom)
            simp [map_liftHom]⟩
          hom_inv_id := hom_ext
            (by change 𝟙 X.objA ≫ 𝟙 X.objA = 𝟙 X.objA; simp)
            (by
              change (liftIso X.iso).inv ≫ (liftIso X.iso).hom = 𝟙 X.objB
              exact (liftIso X.iso).inv_hom_id)
          inv_hom_id := hom_ext
            (by change 𝟙 X.objA ≫ 𝟙 X.objA = 𝟙 X.objA; simp)
            (by
              change (liftIso X.iso).hom ≫ (liftIso X.iso).inv = 𝟙 X.objA
              exact (liftIso X.iso).hom_inv_id) })
      (fun {X Y} f => hom_ext
        (by change f.homA ≫ 𝟙 Y.objA = 𝟙 X.objA ≫ f.homA; simp)
        (by
          apply F₂.map_injective
          change F₂.map (f.homB ≫ (liftIso Y.iso).inv) = F₂.map ((liftIso X.iso).inv ≫ f.homA)
          simp only [Functor.map_comp, liftIso, map_liftHom]
          calc
            F₂.map f.homB ≫ Y.iso.inv
                = X.iso.inv ≫ (X.iso.hom ≫ F₂.map f.homB) ≫ Y.iso.inv := by simp
            _ = X.iso.inv ≫ (F₂.map f.homA ≫ Y.iso.hom) ≫ Y.iso.inv := by rw [f.comm]
            _ = X.iso.inv ≫ F₂.map f.homA := by simp))
  counitIso := Iso.refl (diagF ⋙ projA F₂ F₂)
  functor_unitIso_comp X := by
    change 𝟙 X.objA ≫ 𝟙 X.objA = 𝟙 X.objA
    simp

/-- Natural isomorphism `projA F₂ F₂ ≅ projB F₂ F₂`. -/
private noncomputable def projAIsoProjB : projA F₂ F₂ ≅ projB F₂ F₂ :=
  NatIso.ofComponents (fun X => liftIso X.iso) (fun {X Y} f => by
    apply F₂.map_injective
    change F₂.map (f.homA ≫ liftHom Y.iso.hom) = F₂.map (liftHom X.iso.hom ≫ f.homB)
    simp only [Functor.map_comp, map_liftHom]
    exact f.comm)

private abbrev M₂ : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

private def fAdd : ZMod 2 →+ ZMod 4 where
  toFun x := (2 * x.val : ZMod 4)
  map_zero' := by decide
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

private def gAdd : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private noncomputable def sesF : F₂.obj M₂ ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom (X := F₂.obj M₂) (Y := ModuleCat.of ℤ (ZMod 4))
    { toFun := fAdd
      map_add' := fAdd.map_add
      map_smul' := fun r (x : ZMod 2) => by
        change fAdd ((r : ZMod 2) * x) = r • fAdd x
        rw [← zsmul_eq_mul]
        exact fAdd.map_zsmul r x }

private noncomputable def sesG : ModuleCat.of ℤ (ZMod 4) ⟶ F₂.obj M₂ :=
  ModuleCat.ofHom (X := ModuleCat.of ℤ (ZMod 4)) (Y := F₂.obj M₂)
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun r (x : ZMod 4) => by
        change gAdd (r • x) = (r : ZMod 2) * gAdd x
        rw [← zsmul_eq_mul]
        exact gAdd.map_zsmul r x }

private lemma gAdd_fAdd (x : ZMod 2) : gAdd (fAdd x) = 0 := by
  fin_cases x
  · exact (by decide : gAdd (fAdd 0) = 0)
  · exact (by decide : gAdd (fAdd 1) = 0)

private noncomputable def ses : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk sesF sesG (by
    ext (x : ZMod 2)
    exact gAdd_fAdd x)

private lemma fAdd_injective : Function.Injective fAdd := by
  intro x y h
  fin_cases x <;> fin_cases y
  · rfl
  · dsimp at h; exact False.elim ((by decide : fAdd 0 ≠ fAdd 1) h)
  · dsimp at h; exact False.elim ((by decide : fAdd 1 ≠ fAdd 0) h)
  · rfl

private lemma ses_shortExact : ses.ShortExact := by
  have hmono : Mono ses.f := (ModuleCat.mono_iff_injective ses.f).mpr fAdd_injective
  have hepi : Epi ses.g := by
    rw [ModuleCat.epi_iff_surjective]
    intro (y : ZMod 2)
    change ∃ x : ZMod 4, gAdd x = y
    fin_cases y
    · exact ⟨0, (by decide : gAdd 0 = (0 : ZMod 2))⟩
    · exact ⟨1, (by decide : gAdd 1 = (1 : ZMod 2))⟩
  have hexact : ses.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (y : ZMod 4) hy
    change gAdd y = 0 at hy
    change ∃ x : ZMod 2, fAdd x = y
    fin_cases y
    · exact ⟨0, (by decide : fAdd 0 = (0 : ZMod 4))⟩
    · dsimp at hy; exact False.elim ((by decide : gAdd 1 ≠ 0) hy)
    · exact ⟨1, (by decide : fAdd 1 = (2 : ZMod 4))⟩
    · dsimp at hy; exact False.elim ((by decide : gAdd 3 ≠ 0) hy)
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

private lemma no_split_zmod4 (y : ZMod 4) (h1 : gAdd y = 1) (h2 : y + y = 0) : False := by
  fin_cases y <;> revert h1 h2 <;> decide

private lemma ses_extClass_ne_zero : ses_shortExact.extClass ≠ 0 := by
  intro h0
  have hex := Abelian.Ext.covariant_sequence_exact₃ ses.X₃ ses_shortExact
    (Abelian.Ext.mk₀ (𝟙 ses.X₃)) (zero_add 1) (by rw [h0]; simp)
  rcases hex with ⟨x₂, hx₂⟩
  let s : ses.X₃ ⟶ ses.X₂ := Abelian.Ext.homEquiv₀ x₂
  have hsg : s ≫ ses.g = 𝟙 ses.X₃ := by
    apply (Abelian.Ext.mk₀_bijective ses.X₃ ses.X₃).1
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply]
    exact hx₂
  let y : ZMod 4 := s (1 : ZMod 2)
  have h1 : gAdd y = (1 : ZMod 2) := by
    have := ModuleCat.hom_ext_iff.mp hsg
    exact DFunLike.congr_fun this (1 : ZMod 2)
  have h2 : y + y = (0 : ZMod 4) := by
    let one : ↑ses.X₃ := (1 : ZMod 2)
    have hadd : s one + s one = s (one + one) := (s.hom.map_add one one).symm
    have h11 : one + one = (0 : ↑ses.X₃) := (by decide : (1 : ZMod 2) + (1 : ZMod 2) = 0)
    change s one + s one = (0 : ↑ses.X₂)
    rw [hadd, h11, s.hom.map_zero]
  exact no_split_zmod4 y h1 h2

end OMA.P_mo_71001

open CategoryTheory CategoryTheory.Limits OMA.S_mo_71001 OMA.P_mo_71001 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71001.main) := by
  intro hMain
  have : (projA F₂ F₂).IsEquivalence := equivA.isEquivalence_functor
  have : (projB F₂ F₂).IsEquivalence := Functor.isEquivalence_of_iso projAIsoProjB
  let : Preadditive (PullbackCat F₂ F₂) :=
    Preadditive.ofFullyFaithful equivA.fullyFaithfulFunctor
  have : (projA F₂ F₂).Additive := equivA.fullyFaithfulFunctor.additive_ofFullyFaithful
  have : (projB F₂ F₂).Additive := Functor.additive_of_iso projAIsoProjB
  have : HasFiniteProducts (PullbackCat F₂ F₂) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (projA F₂ F₂)⟩
  let : Abelian (PullbackCat F₂ F₂) := abelianOfEquivalence (projA F₂ F₂)
  have : EnoughInjectives (PullbackCat F₂ F₂) :=
    EnoughInjectives.of_equivalence (projA F₂ F₂)
  have : HasExt.{0} (PullbackCat F₂ F₂) :=
    hasExt_of_enoughInjectives.{0} (PullbackCat F₂ F₂)
  let X : PullbackCat F₂ F₂ := diagF.obj M₂
  have : Projective M₂ :=
    ModuleCat.projective_of_free (M := M₂) (Module.Basis.singleton Unit (ZMod 2))
  have : Projective X := (equivA.map_projective_iff X).mp inferInstance
  obtain ⟨δ, _, hExact⟩ :=
    hMain (ModuleCat.{0} (ZMod 2)) (ModuleCat.{0} (ZMod 2)) (ModuleCat.{0} ℤ) F₂ F₂ X X
  have hδ1 : δ 1 ses_shortExact.extClass = 0 := Abelian.Ext.eq_zero_of_projective _
  obtain ⟨⟨a, b⟩, hab⟩ := ((hExact 1).2.1 ses_shortExact.extClass).mp hδ1
  have ha : a = 0 := Abelian.Ext.eq_zero_of_projective a
  have hb : b = 0 := Abelian.Ext.eq_zero_of_projective b
  have he0 : ses_shortExact.extClass = 0 := by
    rw [← hab, ha, hb]
    exact (extDiffMap F₂ F₂ X X 1).map_zero
  exact ses_extClass_ne_zero he0
