import OMAStatements.S_mo_139923

open OMA.S_mo_139923
open CategoryTheory CategoryTheory.Limits

universe u v w

namespace OMA.P_mo_139923

lemma general {C : Type u} [Category.{v} C] [HasLimits C] [HasColimits C]
    [HasImages C] [WellPowered.{v} C] {ι : Type v} (J : ι → C) :
    HasSingletonRightSolutionSet J ∧ HasRightSolutionSets (UniquelyExtendsTo J) := by
  classical
  constructor
  · intro f
    let K : Type v := Option (Σ i : ι, f.left ⟶ J i)
    let F : K → C := fun x => match x with
      | none => f.right
      | some x => J x.1
    let a : f.left ⟶ ∏ᶜ F := Pi.lift (fun x => match x with
      | none => f.hom
      | some x => x.2)
    let g := Arrow.mk a
    let s : g ⟶ f := Arrow.homMk (𝟙 _) (Pi.π F none) (by simp [g, a])
    refine ⟨g, ?_, s, ?_⟩
    · intro i h
      exact ⟨Pi.π F (some ⟨i, h⟩), by simp [g, a]⟩
    · intro p hp q
      let k : ∀ i : ι, (f.left ⟶ J i) → (p.right ⟶ J i) :=
        fun i h => (hp i (q.left ≫ h)).choose
      have hk (i) (h : f.left ⟶ J i) : p.hom ≫ k i h = q.left ≫ h :=
        (hp i (q.left ≫ h)).choose_spec
      let b : p.right ⟶ ∏ᶜ F := Pi.lift (fun x => match x with
        | none => q.right
        | some x => k x.1 x.2)
      have hb : q.left ≫ a = p.hom ≫ b := by
        apply Pi.hom_ext
        intro x
        cases x with
        | none => simpa [a, b] using q.w
        | some x => simpa [a, b] using (hk x.1 x.2).symm
      refine ⟨Arrow.homMk q.left b hb, ?_⟩
      apply Arrow.hom_ext <;> simp [s, b]
  · intro f
    let K : Type v := Option (Σ i : ι, f.left ⟶ J i)
    let F : K → C := fun x => match x with
      | none => f.right
      | some x => J x.1
    let a : f.left ⟶ ∏ᶜ F := Pi.lift (fun x => match x with
      | none => f.hom
      | some x => x.2)
    let T := { x : Σ S : Subobject (∏ᶜ F), f.left ⟶ (S : C) //
      x.2 ≫ x.1.arrow = a ∧ UniquelyExtendsTo J (Arrow.mk x.2) }
    haveI : Small.{v} T := by dsimp [T]; infer_instance
    let I : Type v := Shrink T
    let e : T ≃ I := equivShrink T
    let gT (x : T) : Arrow C := Arrow.mk x.1.2
    let sT (x : T) : gT x ⟶ f :=
      Arrow.homMk (𝟙 _) (x.1.1.arrow ≫ Pi.π F none) (by
        change 𝟙 _ ≫ f.hom = x.1.2 ≫ _
        rw [Category.id_comp, ← Category.assoc, x.2.1]
        simp [a])
    let g (i : I) : Arrow C := gT (e.symm i)
    let s (i : I) : g i ⟶ f := sT (e.symm i)
    refine ⟨I, g, fun i => (e.symm i).2.2, s, ?_⟩
    intro p hp q
    let Z := pushout p.hom q.left
    let r : f.left ⟶ Z := pushout.inr p.hom q.left
    let l : p.right ⟶ Z := pushout.inl p.hom q.left
    have hl : p.hom ≫ l = q.left ≫ r := pushout.condition
    let b₀ : Z ⟶ f.right := pushout.desc q.right f.hom q.w.symm
    have hr : UniquelyExtendsTo J (Arrow.mk r) := by
      intro i
      constructor
      · intro k k' h
        change r ≫ k = r ≫ k' at h
        apply pushout.hom_ext
        · apply (hp i).1
          change p.hom ≫ (l ≫ k) = p.hom ≫ (l ≫ k')
          rw [← Category.assoc, ← Category.assoc, hl, Category.assoc, Category.assoc, h]
        · exact h
      · intro h
        obtain ⟨k, hk⟩ := (hp i).2 (q.left ≫ h)
        exact ⟨pushout.desc k h hk, pushout.inr_desc _ _ _⟩
    let k : ∀ i : ι, (f.left ⟶ J i) → (Z ⟶ J i) :=
      fun i h => ((hr i).2 h).choose
    have hk (i) (h : f.left ⟶ J i) : r ≫ k i h = h := ((hr i).2 h).choose_spec
    let b : Z ⟶ ∏ᶜ F := Pi.lift (fun x => match x with
      | none => b₀
      | some x => k x.1 x.2)
    have hb : r ≫ b = a := by
      apply Pi.hom_ext
      intro x
      cases x with
      | none =>
          simp only [Category.assoc, a, b, Pi.lift_π]
          exact pushout.inr_desc _ _ _
      | some x => simpa [a, b] using hk x.1 x.2
    let S := imageSubobject b
    let m : Z ⟶ (S : C) := factorThruImageSubobject b
    have hm : m ≫ S.arrow = b := imageSubobject_arrow_comp b
    have hfac : (r ≫ m) ≫ S.arrow = a := by rw [Category.assoc, hm, hb]
    have hQ : UniquelyExtendsTo J (Arrow.mk (r ≫ m)) := by
      intro i
      constructor
      · intro x y h
        apply (cancel_epi m).1
        apply (hr i).1
        change (r ≫ m) ≫ x = (r ≫ m) ≫ y at h
        change r ≫ m ≫ x = r ≫ m ≫ y
        simpa only [Category.assoc] using h
      · intro h
        exact ⟨S.arrow ≫ Pi.π F (some ⟨i, h⟩), by
          change (r ≫ m) ≫ _ = _
          rw [← Category.assoc, hfac]
          simp [a]⟩
    let j : T := ⟨⟨S, r ≫ m⟩, hfac, hQ⟩
    obtain ⟨i, hi⟩ := e.symm.surjective j
    refine ⟨i, ?_⟩
    have h₁ : q.left ≫ (r ≫ m) = p.hom ≫ (l ≫ m) := by simp only [← Category.assoc, hl]
    have h₂ : (l ≫ m) ≫ (S.arrow ≫ Pi.π F none) = q.right := by
      rw [Category.assoc, ← Category.assoc m, hm]
      dsimp [b]
      rw [Pi.lift_π]
      exact pushout.inl_desc _ _ _
    change ∃ t : p ⟶ gT (e.symm i), t ≫ sT (e.symm i) = q
    rw [hi]
    refine ⟨Arrow.homMk q.left (l ≫ m) h₁, ?_⟩
    apply Arrow.hom_ext
    · change q.left ≫ 𝟙 _ = q.left
      exact Category.comp_id _
    · exact h₂

lemma solve {C : Type u} [Category.{v} C] {ι : Type v}
    [IsLocallyPresentable.{v} C] (J : ι → C) :
    HasSingletonRightSolutionSet J ∧ HasRightSolutionSets (UniquelyExtendsTo J) := by
  classical
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal C
  let P := isCardinalPresentable C κ
  let A := (equivSmallModel.{v} P.FullSubcategory).inverse ⋙ P.ι
  let D := (SmallModel.{v} P.FullSubcategory)ᵒᵖ ⥤ Type v
  let R : C ⥤ D := Presheaf.restrictedULiftYoneda.{v} A
  have : A.IsDense := by dsimp [A, P]; infer_instance
  have : R.Full := by dsimp [R]; infer_instance
  have : R.Faithful := by dsimp [R]; infer_instance
  let L : D ⥤ C := uliftYoneda.{v}.leftKanExtension A
  let adj : L ⊣ R := Presheaf.uliftYonedaAdjunction L (uliftYoneda.leftKanExtensionUnit A)
  have : WellPowered.{v} D := ⟨fun X => small_of_surjective
    (Subfunctor.orderIsoSubobject X).surjective⟩
  obtain ⟨h₁, h₂⟩ := OMA.P_mo_139923.general (R.obj ∘ J)
  have extR (p : Arrow C) (hp : ExtendsTo J p) : ExtendsTo (R.obj ∘ J) (R.mapArrow.obj p) := by
    intro i h
    obtain ⟨k, rfl⟩ := R.map_surjective h
    obtain ⟨z, hz⟩ := hp i k
    exact ⟨R.map z, by
      change R.map p.hom ≫ R.map z = R.map k
      rw [← R.map_comp, hz]⟩
  have uniqR (p : Arrow C) (hp : UniquelyExtendsTo J p) :
      UniquelyExtendsTo (R.obj ∘ J) (R.mapArrow.obj p) := by
    intro i
    refine ⟨?_, extR p (fun j => (hp j).2) i⟩
    intro x y h
    obtain ⟨x, rfl⟩ := R.map_surjective x
    obtain ⟨y, rfl⟩ := R.map_surjective y
    congr 1
    apply (hp i).1
    apply R.map_injective
    change R.map p.hom ≫ R.map x = R.map p.hom ≫ R.map y at h
    simpa [Functor.map_comp] using h
  have extL (p : Arrow D) (hp : ExtendsTo (R.obj ∘ J) p) : ExtendsTo J (L.mapArrow.obj p) := by
    intro i h
    obtain ⟨k, hk⟩ := hp i (adj.homEquiv _ _ h)
    refine ⟨(adj.homEquiv _ _).symm k, ?_⟩
    apply (adj.homEquiv _ _).injective
    change adj.homEquiv _ _ (L.map p.hom ≫ (adj.homEquiv _ _).symm k) = _
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact hk
  have uniqL (p : Arrow D) (hp : UniquelyExtendsTo (R.obj ∘ J) p) :
      UniquelyExtendsTo J (L.mapArrow.obj p) := by
    intro i
    refine ⟨?_, extL p (fun j => (hp j).2) i⟩
    intro x y h
    apply (adj.homEquiv _ _).injective
    apply (hp i).1
    change L.map p.hom ≫ x = L.map p.hom ≫ y at h
    change p.hom ≫ (adj.homEquiv p.right (J i)) x =
      p.hom ≫ (adj.homEquiv p.right (J i)) y
    exact (adj.homEquiv_naturality_left p.hom x).symm.trans
      ((congrArg (adj.homEquiv p.left (J i)) h).trans
        (adj.homEquiv_naturality_left p.hom y))
  haveI : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  let iso (X : C) : L.obj (R.obj X) ≅ X :=
    @asIso _ _ _ _ (adj.counit.app X) (NatIso.isIso_app_of_isIso adj.counit X)
  let E (p : Arrow C) : L.mapArrow.obj (R.mapArrow.obj p) ≅ p :=
    Arrow.isoMk (iso p.left) (iso p.right)
      (by
        change adj.counit.app p.left ≫ p.hom = L.map (R.map p.hom) ≫ adj.counit.app p.right
        exact (adj.counit.naturality p.hom).symm)
  have natural (p f : Arrow C) (q : p ⟶ f) :
      L.mapArrow.map (R.mapArrow.map q) ≫ (E f).hom = (E p).hom ≫ q := by
    apply Arrow.hom_ext
    · change L.map (R.map q.left) ≫ adj.counit.app f.left = adj.counit.app p.left ≫ q.left
      exact adj.counit.naturality q.left
    · change L.map (R.map q.right) ≫ adj.counit.app f.right = adj.counit.app p.right ≫ q.right
      exact adj.counit.naturality q.right
  constructor
  · intro f
    obtain ⟨g, hg, s, hs⟩ := h₁ (R.mapArrow.obj f)
    refine ⟨L.mapArrow.obj g, extL g hg, L.mapArrow.map s ≫ (E f).hom, ?_⟩
    intro p hp q
    obtain ⟨t, ht⟩ := hs (R.mapArrow.obj p) (extR p hp) (R.mapArrow.map q)
    refine ⟨(E p).inv ≫ L.mapArrow.map t, ?_⟩
    simp only [Category.assoc, ← Functor.map_comp_assoc, ht, natural, Iso.inv_hom_id_assoc]
  · intro f
    obtain ⟨I, g, hg, s, hs⟩ := h₂ (R.mapArrow.obj f)
    refine ⟨I, fun i => L.mapArrow.obj (g i), fun i => uniqL _ (hg i),
      fun i => L.mapArrow.map (s i) ≫ (E f).hom, ?_⟩
    intro p hp q
    obtain ⟨i, t, ht⟩ := hs (R.mapArrow.obj p) (uniqR p hp) (R.mapArrow.map q)
    refine ⟨i, (E p).inv ≫ L.mapArrow.map t, ?_⟩
    simp only [Category.assoc, ← Functor.map_comp_assoc, ht, natural, Iso.inv_hom_id_assoc]

end OMA.P_mo_139923

theorem OMA.solution : type_of% @OMA.S_mo_139923.main := by
  exact OMA.P_mo_139923.solve
