import OMAStatements.S_mo_404256
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Sigma

open OMA.S_mo_404256 CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_404256

variable {C : AddCat}

instance cat (C : AddCat) : Category C.Obj where
  Hom := C.Hom
  id := C.id
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.comp_assoc

instance (C : AddCat) : Preadditive C.Obj where
  homGroup := C.homGrp
  add_comp _ _ _ := C.add_comp
  comp_add _ _ _ := C.comp_add

theorem zeroIsZero (C : AddCat) : IsZero C.zeroObj :=
  (IsZero.iff_id_eq_zero _).2 (C.zero_from _ _)

instance (C : AddCat) : HasZeroObject C.Obj := ⟨⟨C.zeroObj, zeroIsZero C⟩⟩

def cone (X Y : C.Obj) : BinaryBicone X Y :=
  ⟨C.biprodObj X Y, C.fst X Y, C.snd X Y, C.inl X Y, C.inr X Y,
    C.fst_inl X Y, C.snd_inl X Y, C.fst_inr X Y, C.snd_inr X Y⟩

noncomputable def bilimit (X Y : C.Obj) : (cone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (C.biprod_total X Y)

instance (C : AddCat) : HasBinaryBiproducts C.Obj :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨cone X Y, bilimit X Y⟩⟩

noncomputable def bp (X Y : C.Obj) : C.biprodObj X Y ≅ (X ⊞ Y) :=
  biprod.uniqueUpToIso X Y (bilimit X Y)

instance (C : AddCat) : HasFiniteBiproducts C.Obj :=
  letI : HasFiniteProducts C.Obj := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

def toIso {X Y : C.Obj} (e : CatIso C X Y) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

def fromIso {X Y : C.Obj} (e : X ≅ Y) : CatIso C X Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem collapse {S : Type*} [Semiring S] (A : SemiringCatAction S C)
    {s : S} (h : 1 + s = 0) (X : C.Obj) : IsZero X := by
  obtain ⟨e⟩ := A.add_act 1 s X
  rw [h] at e
  obtain ⟨z⟩ := A.zero_act X
  obtain ⟨o⟩ := A.one_act X
  have hz := (zeroIsZero C).of_iso ((bp _ _).symm ≪≫ (toIso e).symm ≪≫ toIso z)
  exact ((biprod_isZero_iff _ _).1 hz).1.of_iso (toIso o).symm

theorem freeNonzero (R : Type*) [Ring R] [Nontrivial R] : IsNontrivialCat (finFreeCat R) := by
  refine ⟨⟨1⟩, fun h => ?_⟩
  have h' := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
  change (if (0 : Fin 1) = 0 then (1 : R) else 0) = 0 at h'
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using h')

noncomputable abbrev copies (n : ℕ) (X : C.Obj) : C.Obj :=
  ⨁ fun _ : Fin n => X

noncomputable abbrev copyMap (n : ℕ) {X Y : C.Obj} (f : X ⟶ Y) :
    copies n X ⟶ copies n Y :=
  biproduct.map (f := fun _ : Fin n => X) (g := fun _ : Fin n => Y) (fun _ => f)

noncomputable def repeatEndo (n : ℕ) : AddEndo C where
  obj X := copies (C := C) n X
  map f := copyMap n f
  map_id X := by
    change copyMap n (𝟙 X) = 𝟙 (copies n X)
    apply biproduct.hom_ext (f := fun _ : Fin n => X)
    intro j
    simp
  map_comp {X Y Z} f g := by
    change copyMap n (f ≫ g) = copyMap n f ≫ copyMap n g
    apply biproduct.hom_ext (f := fun _ : Fin n => Z)
    intro j
    simp [Category.assoc]
  map_add {X Y} f g := by
    change copyMap n (f + g) = copyMap n f + copyMap n g
    apply biproduct.hom_ext (f := fun _ : Fin n => Y)
    intro j
    simp only [biproduct.map_π, Preadditive.add_comp]
    exact C.comp_add _ _ _

theorem repeatExact (n : ℕ) : (repeatEndo (C := C) n).IsExact := by
  intro Y E X s
  dsimp only [repeatEndo]
  let i : Y ⟶ E := s.i
  let p : E ⟶ X := s.p
  have hp : i ≫ p = 0 := s.exact
  refine ⟨⟨copyMap n i, copyMap n p, ?_, ?_, ?_⟩, rfl, rfl⟩
  · change copyMap n i ≫ copyMap n p = 0
    apply biproduct.hom_ext (f := fun _ : Fin n => X)
    intro j
    simp [Category.assoc, hp]
  · intro Z f hf
    change f ≫ copyMap n p = 0 at hf
    have h (j : Fin n) : (f ≫ biproduct.π (fun _ : Fin n => E) j) ≫ p = 0 := by
      simpa [Category.assoc] using congrArg (fun k => k ≫ biproduct.π (fun _ : Fin n => X) j) hf
    choose g hg hu using fun j => s.mono_i _ (h j)
    refine ⟨biproduct.lift (f := fun _ : Fin n => Y) g, ?_, ?_⟩
    · change biproduct.lift g ≫ copyMap n i = f
      apply biproduct.hom_ext (f := fun _ : Fin n => E)
      intro j
      have hj : g j ≫ i = f ≫ biproduct.π (fun _ : Fin n => E) j := hg j
      simpa [Category.assoc] using hj
    · intro k hk
      change k ≫ copyMap n i = f at hk
      apply biproduct.hom_ext (f := fun _ : Fin n => Y)
      intro j
      rw [biproduct.lift_π]
      apply hu j
      change (k ≫ biproduct.π (fun _ : Fin n => Y) j) ≫ i =
        f ≫ biproduct.π (fun _ : Fin n => E) j
      simpa [Category.assoc] using congrArg (fun k => k ≫ biproduct.π (fun _ : Fin n => E) j) hk
  · intro Z f hf
    change copyMap n i ≫ f = 0 at hf
    have h (j : Fin n) : i ≫ biproduct.ι (fun _ : Fin n => E) j ≫ f = 0 := by
      simpa [biproduct.ι_map_assoc] using congrArg (fun k => biproduct.ι (fun _ : Fin n => Y) j ≫ k) hf
    choose g hg hu using fun j => s.epi_p _ (h j)
    refine ⟨biproduct.desc (f := fun _ : Fin n => X) g, ?_, ?_⟩
    · change copyMap n p ≫ biproduct.desc g = f
      apply biproduct.hom_ext' (f := fun _ : Fin n => E)
      intro j
      have hj : p ≫ g j = biproduct.ι (fun _ : Fin n => E) j ≫ f := hg j
      simpa [← Category.assoc] using hj
    · intro k hk
      change copyMap n p ≫ k = f at hk
      apply biproduct.hom_ext' (f := fun _ : Fin n => X)
      intro j
      rw [biproduct.ι_desc]
      apply hu j
      change p ≫ biproduct.ι (fun _ : Fin n => X) j ≫ k =
        biproduct.ι (fun _ : Fin n => E) j ≫ f
      simpa [biproduct.ι_map_assoc] using congrArg (fun k => biproduct.ι (fun _ : Fin n => E) j ≫ k) hk

noncomputable def repeatBp (n : ℕ) (X Y : C.Obj) :
    copies n (X ⊞ Y) ≅ (copies n X ⊞ copies n Y) where
  hom := biprod.lift (biproduct.map (fun _ : Fin n => biprod.fst))
    (biproduct.map (fun _ : Fin n => biprod.snd))
  inv := biproduct.lift fun j : Fin n =>
    biprod.lift (biprod.fst ≫ biproduct.π _ j) (biprod.snd ≫ biproduct.π _ j)
  hom_inv_id := by
    apply biproduct.hom_ext
    intro j
    apply biprod.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biproduct.hom_ext <;>
      intro j <;> simp [Category.assoc]

noncomputable def sumBp (m n : ℕ) (X : C.Obj) :
    (⨁ fun _ : Fin m ⊕ Fin n => X) ≅ (copies m X ⊞ copies n X) where
  hom := biprod.lift (biproduct.lift (f := fun _ : Fin m => X) fun j =>
    biproduct.π (fun _ : Fin m ⊕ Fin n => X) (Sum.inl j))
    (biproduct.lift (f := fun _ : Fin n => X) fun j =>
      biproduct.π (fun _ : Fin m ⊕ Fin n => X) (Sum.inr j))
  inv := biproduct.lift (f := fun _ : Fin m ⊕ Fin n => X) fun j =>
    j.elim (fun k => biprod.fst ≫ biproduct.π (fun _ : Fin m => X) k)
      (fun k => biprod.snd ≫ biproduct.π (fun _ : Fin n => X) k)
  hom_inv_id := by apply biproduct.hom_ext; rintro (j | j) <;> simp [Category.assoc]
  inv_hom_id := by
    apply biprod.hom_ext
    · apply biproduct.hom_ext (f := fun _ : Fin m => X)
      intro j
      simp [Category.assoc]
    · apply biproduct.hom_ext (f := fun _ : Fin n => X)
      intro j
      simp [Category.assoc]

theorem natAction (C : AddCat) : Nonempty (SemiringCatAction ℕ C) := by
  refine ⟨⟨repeatEndo, repeatExact, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n X Y
    dsimp only [repeatEndo]
    change Nonempty (CatIso C (copies n (C.biprodObj X Y)) (C.biprodObj (copies n X) (copies n Y)))
    exact ⟨fromIso (biproduct.mapIso (fun _ : Fin n => bp X Y) ≪≫
      repeatBp n X Y ≪≫ (bp _ _).symm)⟩
  · intro m n X
    dsimp only [repeatEndo]
    change Nonempty (CatIso C (copies (m + n) X) (C.biprodObj (copies m X) (copies n X)))
    exact ⟨fromIso ((biproduct.whiskerEquiv finSumFinEquiv
      (fun _ => Iso.refl X)).symm ≪≫ sumBp m n X ≪≫ (bp _ _).symm)⟩
  · intro m n X
    dsimp only [repeatEndo]
    change Nonempty (CatIso C (copies (m * n) X) (copies m (copies n X)))
    exact ⟨fromIso ((biproduct.whiskerEquiv ((Equiv.sigmaEquivProd (Fin m) (Fin n)).trans
      finProdFinEquiv) (fun _ => Iso.refl X)).symm ≪≫
      (biproductBiproductIso (fun _ : Fin m => Fin n) (fun _ _ => X)).symm)⟩
  · intro X
    dsimp only [repeatEndo]
    change Nonempty (CatIso C (copies 1 X) X)
    exact ⟨fromIso (biproductUniqueIso (fun _ : Fin 1 => X))⟩
  · intro X
    dsimp only [repeatEndo]
    change Nonempty (CatIso C (copies 0 X) C.zeroObj)
    apply Nonempty.intro
    apply fromIso
    apply IsZero.iso _ (zeroIsZero C)
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext
    intro j
    exact Fin.elim0 j

def isoSetoid (C : AddCat) : Setoid C.Obj :=
  ⟨IsoRel C, fun X => ⟨fromIso (Iso.refl X)⟩,
    fun ⟨e⟩ => ⟨fromIso (toIso e).symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨fromIso (toIso e ≪≫ toIso f)⟩⟩

theorem qiso {X Y : C.Obj} (e : X ≅ Y) :
    Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y :=
  Quot.sound ⟨fromIso e⟩

theorem decat {S : Type*} [Semiring S] (A : SemiringCatAction S C) :
    ∃ M : SemimoduleData S (IsoClass C),
      M.zero = Quot.mk (IsoRel C) C.zeroObj ∧
      (∀ X Y : C.Obj, M.add (Quot.mk (IsoRel C) X) (Quot.mk (IsoRel C) Y) =
        Quot.mk (IsoRel C) (C.biprodObj X Y)) ∧
      (∀ (r : S) (X : C.Obj), M.smul r (Quot.mk (IsoRel C) X) =
        Quot.mk (IsoRel C) ((A.act r).obj X)) := by
  let q := Quot.mk (IsoRel C)
  let plus : IsoClass C → IsoClass C → IsoClass C :=
    Quot.lift₂ (fun X Y => q (C.biprodObj X Y))
      (fun _ _ _ ⟨e⟩ => qiso (bp _ _ ≪≫ biprod.mapIso (Iso.refl _) (toIso e) ≪≫ (bp _ _).symm))
      (fun _ _ _ ⟨e⟩ => qiso (bp _ _ ≪≫ biprod.mapIso (toIso e) (Iso.refl _) ≪≫ (bp _ _).symm))
  let sm (r : S) : IsoClass C → IsoClass C := Quot.lift (fun X => q ((A.act r).obj X))
    (fun _ _ ⟨e⟩ => Quot.sound ⟨⟨(A.act r).map e.hom, (A.act r).map e.inv,
      by rw [← (A.act r).map_comp, e.hom_inv, (A.act r).map_id],
      by rw [← (A.act r).map_comp, e.inv_hom, (A.act r).map_id]⟩⟩)
  refine ⟨⟨q C.zeroObj, plus, sm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact qiso (bp _ _ ≪≫ biprod.mapIso (bp _ _) (Iso.refl _) ≪≫ biprod.associator X Y Z ≪≫
      biprod.mapIso (Iso.refl _) (bp _ _).symm ≪≫ (bp _ _).symm)
  · rintro ⟨X⟩
    exact qiso (bp _ _ ≪≫ (isoZeroBiprod (zeroIsZero C)).symm)
  · rintro ⟨X⟩
    exact qiso (bp _ _ ≪≫ (isoBiprodZero (zeroIsZero C)).symm)
  · rintro ⟨X⟩ ⟨Y⟩
    exact qiso (bp _ _ ≪≫ biprod.braiding X Y ≪≫ (bp _ _).symm)
  · rintro r ⟨X⟩ ⟨Y⟩
    obtain ⟨e⟩ := A.act_biprod r X Y
    exact Quot.sound ⟨e⟩
  · rintro r s ⟨X⟩
    obtain ⟨e⟩ := A.add_act r s X
    exact Quot.sound ⟨e⟩
  · rintro r s ⟨X⟩
    obtain ⟨e⟩ := A.mul_act r s X
    exact Quot.sound ⟨e⟩
  · rintro ⟨X⟩
    obtain ⟨e⟩ := A.one_act X
    exact Quot.sound ⟨e⟩
  · rintro ⟨X⟩
    obtain ⟨e⟩ := A.zero_act X
    exact Quot.sound ⟨e⟩
  · rintro ⟨X⟩ ⟨Y⟩ h
    have he : (isoSetoid C).r (C.biprodObj X Y) C.zeroObj :=
      Quotient.exact (s := isoSetoid C) h
    obtain ⟨e⟩ := he
    have hz := (zeroIsZero C).of_iso ((bp X Y).symm ≪≫ toIso e)
    obtain ⟨hx, hy⟩ := (biprod_isZero_iff X Y).1 hz
    exact ⟨qiso (hx.iso (zeroIsZero C)), qiso (hy.iso (zeroIsZero C))⟩

end OMA.P_mo_404256

open OMA.P_mo_404256

theorem OMA.solution : type_of% @OMA.S_mo_404256.main := by
  refine ⟨?_, ?_, ?_, natAction, ?_, fun _ _ _ A => decat A⟩
  · intro R _ C A X
    have hz := collapse A (add_neg_cancel (1 : R)) X
    exact ⟨(IsZero.iff_id_eq_zero _).1 hz, ⟨fromIso (hz.iso (zeroIsZero C))⟩⟩
  · intro R _ T _ _ A
    obtain ⟨X, hX⟩ := freeNonzero T
    exact hX ((IsZero.iff_id_eq_zero _).1 (collapse A (add_neg_cancel (1 : R)) X))
  · rintro S _ C ⟨X, hX⟩ A s h
    exact hX ((IsZero.iff_id_eq_zero _).1 (collapse A h X))
  · intro T _ _
    exact ⟨freeNonzero T, natAction _⟩
