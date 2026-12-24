import OMAStatements.S_mo_286086
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.Basic

/-!
# Disproof of MathOverflow 286086 (Question 3)

We construct an explicit morphism `φ : T₁ ⟶ T₂` of distinguished triangles of bounded (in fact,
single-degree) complexes of finite abelian groups in `DerivedCategory AddCommGrpCat` such that for
any choice of distinguished triangles forming the three columns over `φ.hom₁`, `φ.hom₂`, `φ.hom₃`,
the third-row objects `X''`, `Y''`, `Z''` cannot support any triangle inducing a long exact
sequence in cohomology (even without using commutativity of the lower squares):

* Let `T₂` be the distinguished triangle `ℤ/2 →(·2) ℤ/4 →(π) ℤ/2 →(δ) (ℤ/2)[1]` attached to the
  short exact sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` in degree `0`.
* Let `T₁ := T₂.invRotate`, namely `(ℤ/2)[-1] →(-δ[-1]) ℤ/2 →(·2) ℤ/4 →(π) ℤ/2`.
* Let `φ : T₁ ⟶ T₂` have components `(0, 0, π)`, which is a morphism of triangles because
  `(·2) ≫ π = 0` and `π ≫ δ = 0`.
* For any distinguished columns `X →(0) X' → X'' → X[1]`, `Y →(0) Y' → Y'' → Y[1]`, and
  `Z →(π) Z' → Z'' → Z[1]`, we have `2 · H^0(X'') = 0` (since `X''` splits over `ℤ/2` and `ℤ/2`),
  `H^0(Y') ≅ ℤ/4` embeds into `H^0(Y'')` (producing an element `y₀` with `y₀ + y₀ ≠ 0`), and
  `H^0(Z'') = 0` (since `H^0(π)` is surjective and `H^1(Z) = 0`). Hence no morphism
  `H^0(X'') ⟶ H^0(Y'')` can be surjective, so `H^0(X'') → H^0(Y'') → H^0(Z'')` is never exact.
-/

open CategoryTheory Limits Pretriangulated

universe u

private abbrev zmod2Obj : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} (ZMod 2))

private abbrev zmod4Obj : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} (ZMod 4))

private def doubleAddHom : ULift.{u} (ZMod 2) →+ ULift.{u} (ZMod 4) where
  toFun x := ULift.up ((2 * x.down.val : ℕ) : ZMod 4)
  map_zero' := by
    apply ULift.ext
    exact Nat.cast_zero
  map_add' x y := by
    apply ULift.ext
    change ((2 * (x.down + y.down).val : ℕ) : ZMod 4) =
      ((2 * x.down.val : ℕ) : ZMod 4) + ((2 * y.down.val : ℕ) : ZMod 4)
    have hmul : 2 * x.down.val + 2 * y.down.val =
        2 * ((x.down.val + y.down.val) % 2) + 4 * ((x.down.val + y.down.val) / 2) := by
      have := Nat.mod_add_div (x.down.val + y.down.val) 2
      omega
    rw [ZMod.val_add]
    have hlhs : ((2 * ((x.down.val + y.down.val) % 2) : ℕ) : ZMod 4) =
        ((2 * x.down.val + 2 * y.down.val : ℕ) : ZMod 4) := by
      rw [hmul, Nat.cast_add, Nat.cast_mul 4, ZMod.natCast_self 4, zero_mul, add_zero]
    rw [hlhs, Nat.cast_add]

private def mod2AddHom : ULift.{u} (ZMod 4) →+ ULift.{u} (ZMod 2) where
  toFun z := ULift.up ((z.down.val : ℕ) : ZMod 2)
  map_zero' := by
    apply ULift.ext
    exact Nat.cast_zero
  map_add' x y := by
    apply ULift.ext
    change (((x.down + y.down).val : ℕ) : ZMod 2) =
      ((x.down.val : ℕ) : ZMod 2) + ((y.down.val : ℕ) : ZMod 2)
    have hmul : x.down.val + y.down.val =
        (x.down.val + y.down.val) % 4 + 2 * (2 * ((x.down.val + y.down.val) / 4)) := by
      have := Nat.mod_add_div (x.down.val + y.down.val) 4
      omega
    rw [ZMod.val_add, ← Nat.cast_add]
    conv_rhs => rw [hmul]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self 2, zero_mul, add_zero]

private def iotaMor : zmod2Obj.{u} ⟶ zmod4Obj.{u} :=
  AddCommGrpCat.ofHom doubleAddHom.{u}

private def piMor : zmod4Obj.{u} ⟶ zmod2Obj.{u} :=
  AddCommGrpCat.ofHom mod2AddHom.{u}

private lemma iota_comp_pi : iotaMor.{u} ≫ piMor.{u} = 0 := by
  ext x
  change ((((2 * x.down.val : ℕ) : ZMod 4).val : ℕ) : ZMod 2) = 0
  rw [ZMod.val_natCast]
  have hmod : (2 * x.down.val) % 4 = 2 * (x.down.val % 2) := by
    have := ZMod.val_lt x.down
    omega
  rw [hmod, Nat.cast_mul, ZMod.natCast_self 2, zero_mul]

private def zmodSES : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk iotaMor.{u} piMor.{u} iota_comp_pi.{u}

private lemma doubleAddHom_injective : Function.Injective doubleAddHom.{u} := by
  intro x y hxy
  have hval : ((2 * x.down.val : ℕ) : ZMod 4).val = ((2 * y.down.val : ℕ) : ZMod 4).val :=
    congrArg (fun z : ULift.{u} (ZMod 4) => z.down.val) hxy
  simp only [ZMod.val_natCast] at hval
  have := ZMod.val_lt x.down
  have := ZMod.val_lt y.down
  apply ULift.ext
  apply ZMod.val_injective
  omega

private lemma mod2AddHom_surjective : Function.Surjective mod2AddHom.{u} := by
  intro x
  refine ⟨ULift.up ((x.down.val : ℕ) : ZMod 4), ?_⟩
  apply ULift.ext
  change ((((x.down.val : ℕ) : ZMod 4).val : ℕ) : ZMod 2) = x.down
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt x.down) (by omega)),
    ZMod.natCast_zmod_val]

private lemma zmodSES_shortExact : zmodSES.{u}.ShortExact where
  mono_f := (AddCommGrpCat.mono_iff_injective iotaMor.{u}).mpr doubleAddHom_injective.{u}
  epi_g := (AddCommGrpCat.epi_iff_surjective piMor.{u}).mpr mod2AddHom_surjective.{u}
  exact := by
    rw [ShortComplex.ab_exact_iff]
    intro z hz
    have hval : ((z.down.val : ℕ) : ZMod 2).val = 0 :=
      congrArg (fun w : ULift.{u} (ZMod 2) => w.down.val) hz
    rw [ZMod.val_natCast] at hval
    have := ZMod.val_lt z.down
    refine ⟨ULift.up ((z.down.val / 2 : ℕ) : ZMod 2), ?_⟩
    apply ULift.ext
    change ((2 * ((z.down.val / 2 : ℕ) : ZMod 2).val : ℕ) : ZMod 4) = z.down
    rw [ZMod.val_natCast]
    have heq : 2 * ((z.down.val / 2) % 2) = z.down.val := by omega
    rw [heq, ZMod.natCast_zmod_val]

private lemma two_id_zmod2Obj : 𝟙 zmod2Obj.{u} + 𝟙 zmod2Obj.{u} = 0 := by
  ext x
  change x.down + x.down = 0
  have h1 : x.down + x.down = ((2 : ℕ) : ZMod 2) * x.down := by ring
  rw [h1, ZMod.natCast_self 2, zero_mul]

private lemma one_add_one_zmod4_ne_zero :
    (ULift.up (1 : ZMod 4) : zmod4Obj.{u}) + ULift.up (1 : ZMod 4) ≠ 0 := by
  intro h
  have hv : ((2 : ℕ) : ZMod 4).val = (0 : ZMod 4).val := by
    have h2 : ((2 : ℕ) : ZMod 4) = (1 : ZMod 4) + 1 := by norm_num
    rw [h2]
    exact congrArg (fun w : ULift.{u} (ZMod 4) => w.down.val) h
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  omega

private lemma two_id_of_distTriang_zero {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {A B E : D} {p : B ⟶ E} {q : E ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (0 : A ⟶ B) p q ∈ distTriang D)
    (hA : 𝟙 A + 𝟙 A = 0) (hB : 𝟙 B + 𝟙 B = 0) :
    𝟙 E + 𝟙 E = 0 := by
  let R := (Triangle.mk (0 : A ⟶ B) p q).rotate
  have hrot : R ∈ distTriang D := rot_of_distTriang _ hT
  have hmor3 : R.mor₃ = 0 := by
    change -(shiftFunctor D (1 : ℤ)).map (0 : A ⟶ B) = 0
    rw [(shiftFunctor D (1 : ℤ)).map_zero, neg_zero]
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ R hrot (𝟙 R.obj₃) (by
    rw [hmor3, comp_zero])
  let s' : A⟦(1 : ℤ)⟧ ⟶ E := s
  have hs' : s' ≫ q = 𝟙 (A⟦(1 : ℤ)⟧) := hs.symm
  have hsub : (𝟙 E - q ≫ s') ≫ (Triangle.mk (0 : A ⟶ B) p q).mor₃ = 0 := by
    change (𝟙 E - q ≫ s') ≫ q = 0
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs', Category.comp_id, sub_self]
  obtain ⟨r, hr⟩ :=
    Triangle.coyoneda_exact₃ (Triangle.mk (0 : A ⟶ B) p q) hT (𝟙 E - q ≫ s') hsub
  let r' : E ⟶ B := r
  have hdecomp : 𝟙 E = r' ≫ p + q ≫ s' := by
    have hr' : 𝟙 E - q ≫ s' = r' ≫ p := hr
    rw [← hr', sub_add_cancel]
  have hA1 : 𝟙 (A⟦(1 : ℤ)⟧) + 𝟙 (A⟦(1 : ℤ)⟧) = 0 := by
    rw [← (shiftFunctor D (1 : ℤ)).map_id, ← (shiftFunctor D (1 : ℤ)).map_add,
      hA, (shiftFunctor D (1 : ℤ)).map_zero]
  have hr2 : r' ≫ p + r' ≫ p = 0 := by
    calc
      r' ≫ p + r' ≫ p = r' ≫ (𝟙 B + 𝟙 B) ≫ p := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp]
      _ = 0 := by rw [hB, zero_comp, comp_zero]
  have hs2 : q ≫ s' + q ≫ s' = 0 := by
    calc
      q ≫ s' + q ≫ s' = q ≫ (𝟙 (A⟦(1 : ℤ)⟧) + 𝟙 (A⟦(1 : ℤ)⟧)) ≫ s' := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp]
      _ = 0 := by rw [hA1, zero_comp, comp_zero]
  calc
    𝟙 E + 𝟙 E = (r' ≫ p + r' ≫ p) + (q ≫ s' + q ≫ s') := by
      conv_lhs => rw [hdecomp]
      abel
    _ = 0 := by rw [hr2, hs2, add_zero]

private noncomputable def singleHomologyZeroNatIso (C : Type (u + 1)) [Category.{u} C]
    [Abelian C] [HasDerivedCategory.{u + 1} C] :
    DerivedCategory.singleFunctor C 0 ⋙ DerivedCategory.homologyFunctor C 0 ≅ 𝟭 C :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ C 0)
      (DerivedCategory.homologyFunctor C 0) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
      (DerivedCategory.homologyFunctorFactors C 0) ≪≫
    HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) 0

private lemma isZero_homology_one_single (C : Type (u + 1)) [Category.{u} C]
    [Abelian C] [HasDerivedCategory.{u + 1} C] (M : C) :
    IsZero ((DerivedCategory.homologyFunctor C 1).obj
      ((DerivedCategory.singleFunctor C 0).obj M)) :=
  IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M 1 one_ne_zero)
    (((DerivedCategory.homologyFunctor C 1).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ C 0).app M)) ≪≫
      (DerivedCategory.homologyFunctorFactors C 1).app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M))

private lemma exists_noncompletable_morphism
    (inst : HasDerivedCategory.{u + 1} AddCommGrpCat.{u}) :
    ∃ (T₁ T₂ : Triangle (DerivedCategory AddCommGrpCat.{u})),
      T₁ ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) ∧
      T₂ ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) ∧
      ∃ φ : T₁ ⟶ T₂,
        ¬ OMA.S_mo_286086.HasCohomologicallyExactCompletion AddCommGrpCat.{u} φ := by
  let F₀ := DerivedCategory.singleFunctor AddCommGrpCat.{u} 0
  let H₀ := DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0
  let T₂ := zmodSES_shortExact.{u}.singleTriangle
  have hT₂ : T₂ ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) :=
    zmodSES_shortExact.{u}.singleTriangle_distinguished
  let T₁ := T₂.invRotate
  have hT₁ : T₁ ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) :=
    inv_rot_of_distTriang T₂ hT₂
  let φ : T₁ ⟶ T₂ :=
    { hom₁ := 0
      hom₂ := 0
      hom₃ := T₂.mor₂
      comm₁ := by simp
      comm₂ :=
        (comp_distTriang_mor_zero₁₂ T₂ hT₂).trans (zero_comp (f := T₂.mor₂)).symm
      comm₃ := by
        have h0 :
            T₁.mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map (0 : T₁.obj₁ ⟶ T₂.obj₁) = 0 := by
          rw [(shiftFunctor _ (1 : ℤ)).map_zero, comp_zero]
        exact h0.trans (comp_distTriang_mor_zero₂₃ T₂ hT₂).symm }
  refine ⟨T₁, T₂, hT₁, hT₂, φ, ?_⟩
  rintro ⟨T₃, f', f'', g', g'', h', h'', hCol₁, hCol₂, hCol₃,
    -, -, -, -, -, -, hLES⟩
  have h2F : 𝟙 (F₀.obj zmod2Obj.{u}) + 𝟙 (F₀.obj zmod2Obj.{u}) = 0 := by
    rw [← F₀.map_id, ← F₀.map_add, two_id_zmod2Obj, F₀.map_zero]
  have h2X1 : 𝟙 T₁.obj₁ + 𝟙 T₁.obj₁ = 0 := by
    change 𝟙 ((F₀.obj zmod2Obj.{u})⟦(-1 : ℤ)⟧) + 𝟙 ((F₀.obj zmod2Obj.{u})⟦(-1 : ℤ)⟧) = 0
    rw [← (shiftFunctor _ (-1 : ℤ)).map_id, ← (shiftFunctor _ (-1 : ℤ)).map_add,
      h2F, (shiftFunctor _ (-1 : ℤ)).map_zero]
  have h2X'' : 𝟙 T₃.obj₁ + 𝟙 T₃.obj₁ = 0 :=
    two_id_of_distTriang_zero hCol₁ h2X1 h2F
  have h2H0X'' : 𝟙 (H₀.obj T₃.obj₁) + 𝟙 (H₀.obj T₃.obj₁) = 0 := by
    rw [← H₀.map_id, ← H₀.map_add, h2X'', H₀.map_zero]
  have hMonoG' : Mono (H₀.map g') :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff
      (Triangle.mk φ.hom₂ g' g'') hCol₂ 0).mpr (H₀.map_zero _ _)
  let eNat := singleHomologyZeroNatIso AddCommGrpCat.{u}
  let e₄ : H₀.obj T₂.obj₂ ≅ zmod4Obj.{u} := eNat.app zmod4Obj.{u}
  let y₀ : H₀.obj T₃.obj₂ := H₀.map g' (e₄.inv (ULift.up (1 : ZMod 4)))
  have hy₀ : y₀ + y₀ ≠ 0 := by
    intro hy
    have hmap : H₀.map g' (e₄.inv (ULift.up (1 : ZMod 4) + ULift.up (1 : ZMod 4))) =
        H₀.map g' 0 := by
      rw [map_add, map_add, map_zero]
      exact hy
    have hinjG : Function.Injective (H₀.map g') :=
      (AddCommGrpCat.mono_iff_injective (H₀.map g')).mp hMonoG'
    have hinv : e₄.inv (ULift.up (1 : ZMod 4) + ULift.up (1 : ZMod 4)) = 0 :=
      hinjG hmap
    have h11 : (ULift.up (1 : ZMod 4) : zmod4Obj.{u}) + ULift.up (1 : ZMod 4) = 0 := by
      have := congrArg e₄.hom hinv
      simpa using this
    exact one_add_one_zmod4_ne_zero.{u} h11
  have hEpiPi : Epi (H₀.map φ.hom₃) := by
    have _ : Epi piMor.{u} := zmodSES_shortExact.{u}.epi_g
    have hnat : H₀.map (F₀.map piMor.{u}) =
        eNat.hom.app zmod4Obj.{u} ≫ piMor.{u} ≫ eNat.inv.app zmod2Obj.{u} := by
      have hn : H₀.map (F₀.map piMor.{u}) ≫ eNat.hom.app zmod2Obj.{u} =
          eNat.hom.app zmod4Obj.{u} ≫ piMor.{u} := eNat.hom.naturality piMor.{u}
      rw [← Category.assoc, ← hn, Category.assoc]
      exact (Category.comp_id (H₀.map (F₀.map piMor.{u}))).symm.trans
        (congrArg (fun k => H₀.map (F₀.map piMor.{u}) ≫ k)
          (eNat.hom_inv_id_app zmod2Obj.{u}).symm)
    change Epi (H₀.map (F₀.map piMor.{u}))
    rw [hnat]
    exact epi_comp _ _
  have hH0h'_zero : H₀.map h' = 0 :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
      (Triangle.mk φ.hom₃ h' h'') hCol₃ 0).mp hEpiPi
  have hδ_zero : DerivedCategory.HomologySequence.δ
      (Triangle.mk φ.hom₃ h' h'') 0 1 rfl = 0 :=
    (isZero_homology_one_single AddCommGrpCat.{u} zmod4Obj.{u}).eq_of_tgt _ _
  have _ : Epi (H₀.map h') :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
      (Triangle.mk φ.hom₃ h' h'') hCol₃ 0 1 rfl).mpr hδ_zero
  have hZeroZ'' : IsZero (H₀.obj T₃.obj₃) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (H₀.map h'), Category.comp_id, comp_zero]
    exact hH0h'_zero
  obtain ⟨_, hex⟩ := (hLES 0).1
  have hmor2_zero : H₀.map T₃.mor₂ = 0 := hZeroZ''.eq_of_tgt _ _
  have hEpiU'' : Epi (H₀.map T₃.mor₁) := hex.epi_f hmor2_zero
  have hSurjU'' : Function.Surjective (H₀.map T₃.mor₁) :=
    (AddCommGrpCat.epi_iff_surjective (H₀.map T₃.mor₁)).mp hEpiU''
  obtain ⟨x₀, hx₀⟩ := hSurjU'' y₀
  have hx₀2 : x₀ + x₀ = 0 := by
    have := congrArg (fun k : H₀.obj T₃.obj₁ ⟶ H₀.obj T₃.obj₁ => k x₀) h2H0X''
    simpa using this
  apply hy₀
  rw [← hx₀, ← map_add, hx₀2, map_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286086.main) := by
  intro hMain
  let inst := HasDerivedCategory.standard AddCommGrpCat
  obtain ⟨T₁, T₂, hT₁, hT₂, φ, hno⟩ := exists_noncompletable_morphism inst
  exact hno (@hMain AddCommGrpCat _ _ inst T₁ T₂ hT₁ hT₂ φ)
