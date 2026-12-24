import OMAStatements.S_mo_262993

open OMA.S_mo_262993
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace OMA.P_mo_262993

universe v u

noncomputable local instance cocart (C : Type*) [Category C] [HasInitial C]
    [HasBinaryCoproducts C] : MonoidalCategory C := monoidalOfHasFiniteCoproducts C

theorem left_preserves {C : Type*} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]
    (X : C) : PreservesFilteredColimits (tensorLeft X) := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  classical
  letI : Nonempty J := IsFiltered.nonempty
  let j₀ : J := Classical.arbitrary J
  letI : IsConnected J := IsFiltered.isConnected J
  let restr (s : Cocone (K ⋙ tensorLeft X)) : Cocone K :=
    { pt := s.pt
      ι := { app := fun j => coprod.inr ≫ s.ι.app j
             naturality := by
               intro i j f
               have hw := s.w f
               change coprod.map (𝟙 X) (K.map f) ≫ s.ι.app j = s.ι.app i at hw
               simp only [Functor.const_obj_map, Category.comp_id]
               rw [← hw]
               simp } }
  have eqleft (s : Cocone (K ⋙ tensorLeft X)) (j : J) :
      (coprod.inl : X ⟶ X ⨿ K.obj j) ≫ s.ι.app j =
        coprod.inl ≫ s.ι.app j₀ := by
    apply constant_of_preserves_morphisms (fun i => (coprod.inl : X ⟶ X ⨿ K.obj i) ≫ s.ι.app i) _ j j₀
    intro i k f
    have hw := s.w f
    change coprod.map (𝟙 X) (K.map f) ≫ s.ι.app k = s.ι.app i at hw
    rw [← hw]
    simp
  refine ⟨{ desc := fun s => coprod.desc (coprod.inl ≫ s.ι.app j₀) (hc.desc (restr s))
            fac := ?_
            uniq := ?_ }⟩
  · intro s j
    change coprod.map (𝟙 X) (c.ι.app j) ≫ _ = _
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, Category.id_comp]
      exact (eqleft s j).symm
    · rw [coprod.inr_map_assoc, coprod.inr_desc]
      exact hc.fac (restr s) j
  · intro s m hm
    apply coprod.hom_ext
    · have h := congrArg (fun f => (coprod.inl : X ⟶ X ⨿ K.obj j₀) ≫ f) (hm j₀)
      change _ ≫ coprod.map (𝟙 X) (c.ι.app j₀) ≫ m = _ at h
      rw [coprod.inl_desc]
      simpa [Category.assoc] using h
    · simp only [coprod.inr_desc]
      apply hc.uniq (restr s)
      intro j
      have h := congrArg (fun f => (coprod.inr : K.obj j ⟶ X ⨿ K.obj j) ≫ f) (hm j)
      change _ ≫ (coprod.map (𝟙 X) (c.ι.app j) ≫ m) = _ at h
      simpa [restr, Category.assoc] using h

theorem right_preserves {C : Type*} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]
    (X : C) : PreservesFilteredColimits (tensorRight X) := by
  letI : SymmetricCategory C := symmetricOfHasFiniteCoproducts C
  letI := left_preserves X
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

theorem inl_mul {C : Type*} [Category C] [HasInitial C] [HasBinaryCoproducts C]
    (M : C) [MonObj M] : (coprod.inl : M ⟶ M ⨿ M) ≫ MonObj.mul = 𝟙 M := by
  have h := MonObj.mul_one M
  change coprod.map (𝟙 M) MonObj.one ≫ MonObj.mul =
    coprod.desc (𝟙 M) (initial.to M) at h
  have hh := congrArg (fun f => (coprod.inl : M ⟶ M ⨿ (⊥_ C)) ≫ f) h
  rw [coprod.inl_desc] at hh
  simpa [Category.assoc] using hh

theorem inr_mul {C : Type*} [Category C] [HasInitial C] [HasBinaryCoproducts C]
    (M : C) [MonObj M] : (coprod.inr : M ⟶ M ⨿ M) ≫ MonObj.mul = 𝟙 M := by
  have h := MonObj.one_mul M
  change coprod.map MonObj.one (𝟙 M) ≫ MonObj.mul =
    coprod.desc (initial.to M) (𝟙 M) at h
  have hh := congrArg (fun f => (coprod.inr : M ⟶ (⊥_ C) ⨿ M) ≫ f) h
  rw [coprod.inr_desc] at hh
  simpa [Category.assoc] using hh

theorem every_hom {C : Type*} [Category C] [HasInitial C] [HasBinaryCoproducts C]
    {M N : C} [MonObj M] [MonObj N] (f : M ⟶ N) : IsMonHom f where
  one_hom := initial.hom_ext _ _
  mul_hom := by
    change MonObj.mul ≫ f = coprod.map f f ≫ MonObj.mul
    apply coprod.hom_ext
    · simp only [coprod.inl_map_assoc, inl_mul, Category.comp_id]
      rw [← Category.assoc, inl_mul, Category.id_comp]
    · simp only [coprod.inr_map_assoc, inr_mul, Category.comp_id]
      rw [← Category.assoc, inr_mul, Category.id_comp]

noncomputable def label : (n : ℕ) → (stage (PUnit : Type u) n ⟶ ULift.{u} Bool)
  | 0 => initial.to _
  | n + 1 => coprod.desc (initial.to _)
      (coprod.desc (TypeCat.ofHom fun _ => ⟨false⟩) (label n ≫ (TypeCat.ofHom fun b => ⟨!b.down⟩)))

theorem label_comp (n : ℕ) :
    stageMap (PUnit : Type u) n ≫ label.{u} (n+1) = label n := by
  induction n with
  | zero => exact initial.hom_ext _ _
  | succ n ih =>
    let z : (PUnit : Type u) ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ => ⟨false⟩
    let t : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun b => ⟨!b.down⟩
    change coprod.map (𝟙 _) (coprod.map (𝟙 _) (stageMap (PUnit : Type u) n)) ≫
      coprod.desc (initial.to _) (coprod.desc z (label (n+1) ≫ t)) =
        coprod.desc (initial.to _) (coprod.desc z (label n ≫ t))
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · simp only [coprod.inr_map_assoc, coprod.inr_desc]
      apply coprod.hom_ext
      · simp only [coprod.inl_map_assoc, coprod.inl_desc, Category.id_comp]
      · simp only [coprod.inr_map_assoc, coprod.inr_desc]
        rw [← Category.assoc, ih]

theorem pick {C : Type*} [Category C] [HasBinaryCoproducts C] {A B D T : C}
    (f : A ⟶ T) (g : B ⟶ T) (h : D ⟶ T) :
    (coprod.inl ≫ coprod.inr : B ⟶ A ⨿ (B ⨿ D)) ≫ coprod.desc f (coprod.desc g h) = g := by
  rw [Category.assoc, coprod.inr_desc, coprod.inl_desc]

theorem pickRight {C : Type*} [Category C] [HasBinaryCoproducts C] {A B D T W : C}
    (i : W ⟶ D) (f : A ⟶ T) (g : B ⟶ T) (h : D ⟶ T) :
    ((i ≫ coprod.inr) ≫ coprod.inr : W ⟶ A ⨿ (B ⨿ D)) ≫ coprod.desc f (coprod.desc g h) =
      i ≫ h := by
  rw [Category.assoc, coprod.inr_desc, Category.assoc, coprod.inr_desc]

theorem notSub : ¬ Subsingleton (geomSeries (PUnit : Type u)) := by
  intro h
  let F := Functor.ofSequence (stageMap (PUnit : Type u))
  let s : Cocone F :=
    { pt := ULift.{u} Bool
      ι := NatTrans.ofSequence (label.{u}) (by
        intro n
        change F.map (homOfLE (Nat.le_add_right n 1)) ≫ label (n+1) = label n ≫ 𝟙 _
        rw [Category.comp_id]
        change (Functor.ofSequence (stageMap (PUnit : Type u))).map (homOfLE (Nat.le_add_right n 1)) ≫ label (n+1) = label n
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact label_comp.{u} n) }
  let a : (PUnit : Type u) ⟶ F.obj 2 := coprod.inl ≫ coprod.inr
  let b₁ : (PUnit : Type u) ⟶ stage (PUnit : Type u) 1 := coprod.inl ≫ coprod.inr
  let b : (PUnit : Type u) ⟶ F.obj 2 := (b₁ ≫ coprod.inr) ≫ coprod.inr
  have he : a ≫ colimit.ι F 2 = b ≫ colimit.ι F 2 := by
    ext x
    exact h.elim _ _
  have hh := congrArg (fun f => f ≫ colimit.desc F s) he
  simp only [Category.assoc, colimit.ι_desc] at hh
  change a ≫ label 2 = b ≫ label 2 at hh
  let z : (PUnit : Type u) ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ => ⟨false⟩
  let t : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun b => ⟨!b.down⟩
  have ha : a ≫ label 2 = z :=
    pick (initial.to _) z (label 1 ≫ t)
  have hb₁ : b₁ ≫ label 1 = z :=
    pick (initial.to _) z (label 0 ≫ t)
  have hb : b ≫ label 2 = TypeCat.ofHom (fun _ => ULift.up true) := calc
    b ≫ label 2 = b₁ ≫ (label 1 ≫ t) := pickRight b₁ (initial.to _) z (label 1 ≫ t)
    _ = z ≫ t := by rw [← Category.assoc, hb₁]
    _ = _ := rfl
  rw [ha, hb] at hh
  exact Bool.false_ne_true (congrArg (fun f => (f PUnit.unit).down) hh)

set_option maxHeartbeats 800000 in
theorem solve : ¬ ∀ (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] [HasLimits C]
    [HasColimits C],
    (∀ Y : C, PreservesFilteredColimits (tensorLeft Y)) →
    (∀ Y : C, PreservesFilteredColimits (tensorRight Y)) →
    ∀ X : C, ∃ (_ : MonObj (geomSeries X)) (ι : X ⟶ geomSeries X),
      ∀ (M : C) [MonObj M] (f : X ⟶ M), ∃! g : geomSeries X ⟶ M, IsMonHom g ∧ ι ≫ g = f := by
  intro h
  letI := cocart (Type u)
  obtain ⟨m, i, hi⟩ := @h (Type u) _ (cocart (Type u)) _ _
    (fun X => left_preserves X) (fun X => right_preserves X) PUnit
  let G := geomSeries (PUnit : Type u)
  letI : MonObj G := m
  obtain ⟨g, hg, hu⟩ := hi G i
  let k : G ⟶ G := TypeCat.ofHom fun _ => i PUnit.unit
  have hid : 𝟙 G = g := hu _ ⟨every_hom _, Category.comp_id i⟩
  have hk : k = g := hu _ ⟨every_hom _, by
    ext x
    cases x
    rfl⟩
  apply notSub.{u}
  constructor
  intro x y
  have e : (𝟙 G : G ⟶ G) = k := hid.trans hk.symm
  exact (congrArg (fun f : G ⟶ G => f x) e).trans (congrArg (fun f : G ⟶ G => f y) e).symm


end OMA.P_mo_262993

theorem OMA.solution : type_of% @OMA.S_mo_262993.main := OMA.P_mo_262993.solve
