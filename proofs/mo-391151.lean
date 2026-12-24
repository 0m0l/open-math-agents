import OMAStatements.S_mo_391151

/- The site and localization arguments are based on a Claude Opus 5.6 draft for @asieke.
Codex added the construction of actual derived values and their canonical group comparisons. -/

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory Simplicial
open SSet.modelCategoryQuillen

universe w u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace OMA.S_mo_391151


abbrev cS (T : Type w) : SSet.{w} := (SimplicialObject.const (Type w)).obj T

lemma cS_nat {X : SSet.{w}} {T : Type w} (f : X ⟶ cS T) {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    (x : X.obj a) : (f.app b (X.map g x) : T) = f.app a x :=
  NatTrans.naturality_apply f g x

lemma cS_hom_ext {X : SSet.{w}} {T : Type w} {f g : X ⟶ cS T}
    (h : ∀ x : X _⦋0⦌, (f.app _ x : T) = g.app _ x) : f = g := by
  ext n x
  have q : (⦋0⦌ : SimplexCategory) ⟶ n.unop := SimplexCategory.const _ _ 0
  have h1 := cS_nat f q.op x
  have h2 := cS_nat g q.op x
  exact h1.symm.trans ((h _).trans h2)

instance (T : Type w) : SSet.KanComplex (cS T) := by
  change HomotopicalAlgebra.IsFibrant (cS T)
  rw [HomotopicalAlgebra.isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  constructor
  intro σ₀ b sq
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  let t : T := σ₀.app _ (SSet.horn.face i j₀ hj₀)
  let l : Δ[n+1] ⟶ cS T := { app := fun _ => ↾fun _ => t }
  refine ⟨⟨l, ?_, Subsingleton.elim _ _⟩⟩
  refine SSet.horn.hom_ext _ _ (fun j hj => ?_)
  change t = σ₀.app _ (SSet.horn.face i j hj)
  obtain ⟨a₀, ha₀⟩ := Fin.exists_succAbove_eq hj₀.symm
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj.symm
  have h1 := cS_nat σ₀ (SimplexCategory.const ⦋0⦌ ⦋n⦌ a₀).op (SSet.horn.face i j₀ hj₀)
  have h2 := cS_nat σ₀ (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op (SSet.horn.face i j hj)
  refine h1.symm.trans (Eq.trans ?_ h2)
  congr 1
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  ext k
  have e1 : j₀.succAbove a₀ = j.succAbove a := ha₀.trans ha.symm
  exact congrArg Fin.val e1

lemma eq_of_homotopy {X : SSet.{w}} {T : Type w} {f g : X ⟶ cS T}
    (H : SSet.Homotopy f g) : f = g := by
  refine cS_hom_ext (fun x => ?_)
  let K : X ⊗ Δ[1] ⟶ cS T := SSet.RelativeMorphism.Homotopy.h H
  have h0 : SSet.ι₀ ≫ K = f := H.h₀
  have h1 : SSet.ι₁ ≫ K = g := H.h₁
  rw [← h0, ← h1]
  let e : (X ⊗ Δ[1] : SSet.{w}) _⦋1⦌ := (X.map (SimplexCategory.σ (0 : Fin 1)).op x,
    SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have k0 := cS_nat K (SimplexCategory.δ (1 : Fin 2)).op e
  have k1 := cS_nat K (SimplexCategory.δ (0 : Fin 2)).op e
  have e0 : (X ⊗ Δ[1] : SSet.{w}).map (SimplexCategory.δ (1 : Fin 2)).op e = SSet.ι₀.app _ x := by
    refine Prod.ext ?_ ?_
    · change X.map _ (X.map _ x) = x
      rw [← Functor.map_comp_apply, ← op_comp]
      have : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ :=
        SimplexCategory.δ_comp_σ_succ
      rw [this]
      simp
    · refine SSet.stdSimplex.objEquiv.injective ?_
      ext k
      fin_cases k
      rfl
  have e1 : (X ⊗ Δ[1] : SSet.{w}).map (SimplexCategory.δ (0 : Fin 2)).op e = SSet.ι₁.app _ x := by
    refine Prod.ext ?_ ?_
    · change X.map _ (X.map _ x) = x
      rw [← Functor.map_comp_apply, ← op_comp]
      have : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ :=
        SimplexCategory.δ_comp_σ_self
      rw [this]
      simp
    · refine SSet.stdSimplex.objEquiv.injective ?_
      ext k
      fin_cases k
      rfl
  rw [e0] at k0
  rw [e1] at k1
  exact k0.trans k1.symm

lemma cS_bij {X Y : SSet.{w}} {f : X ⟶ Y} (hf : IsWeakHomotopyEquiv f) (T : Type w) :
    Function.Bijective (fun h : Y ⟶ cS T => f ≫ h) := by
  have key : ∀ (Z : SSet.{w}) (a b : Z ⟶ cS T),
      Relation.EqvGen (HomotopyRel Z (cS T)) a b → a = b := by
    intro Z a b h
    induction h with
    | rel _ _ h => exact eq_of_homotopy h.some
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨h1, h2⟩ := hf (cS T)
  refine ⟨fun a b hab => key _ _ _ (h2 a b ?_), fun g => ?_⟩
  · dsimp at hab
    rw [hab]
    exact Relation.EqvGen.refl _
  · obtain ⟨h, hh⟩ := h1 g
    exact ⟨h, key _ _ _ hh⟩



/-- Homs into a `W`-local object are unchanged in the localization. -/
lemma bij_of_local {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] (Z : C)
    (hZ : ∀ ⦃A B : C⦄ (f : A ⟶ B), W f → Function.Bijective (fun g : B ⟶ Z => f ≫ g)) (Y : C) :
    Function.Bijective (fun g : Y ⟶ Z => L.map g) := by
  let F : Cᵒᵖ ⥤ Type (max v₁ v₂) := yoneda.obj Z ⋙ uliftFunctor.{v₂}
  let H : Dᵒᵖ ⥤ Type (max v₁ v₂) := yoneda.obj (L.obj Z) ⋙ uliftFunctor.{v₁}
  have hF : W.op.IsInvertedBy F := by
    intro A B f hf
    have : IsIso ((yoneda.obj Z).map f) := (isIso_iff_bijective _).2 (hZ f.unop hf)
    change IsIso (uliftFunctor.{v₂}.map ((yoneda.obj Z).map f))
    infer_instance
  let G : Dᵒᵖ ⥤ Type (max v₁ v₂) := Localization.lift F hF L.op
  let e : L.op ⋙ G ≅ F := Localization.fac F hF L.op
  let τ : F ⟶ L.op ⋙ H :=
    { app := fun A => ↾fun g => ⟨L.map g.down⟩
      naturality := by
        intro A B f
        ext g
        exact congrArg ULift.up (L.map_comp f.unop g.down) }
  let τ' : G ⟶ H := Localization.liftNatTrans L.op W.op F (L.op ⋙ H) G H τ
  have hτ' : ∀ A : C, τ'.app (op (L.obj A)) = e.hom.app (op A) ≫ τ.app (op A) := by
    intro A
    have := Localization.liftNatTrans_app L.op W.op F (L.op ⋙ H) G H τ (op A)
    refine this.trans ?_
    exact congrArg (fun z => e.hom.app (op A) ≫ z) (Category.comp_id _)
  let x₀ : G.obj (op (L.obj Z)) := e.inv.app (op Z) ⟨𝟙 Z⟩
  have hinv : ∀ (A : C) (z : F.obj (op A)), e.hom.app (op A) (e.inv.app (op A) z) = z := fun A z =>
    ConcreteCategory.congr_hom (e.inv_hom_id_app (op A)) z
  have hx₀ : τ'.app (op (L.obj Z)) x₀ = (⟨𝟙 _⟩ : ULift (L.obj Z ⟶ L.obj Z)) := by
    rw [hτ']
    change τ.app (op Z) (e.hom.app (op Z) (e.inv.app (op Z) ⟨𝟙 Z⟩)) = _
    exact (congrArg (τ.app (op Z)) (hinv Z ⟨𝟙 Z⟩)).trans (congrArg ULift.up (L.map_id Z))
  constructor
  · intro g g' h
    have hg : ∀ g : Y ⟶ Z, G.map (L.map g).op x₀ = e.inv.app (op Y) ⟨g⟩ := by
      intro g
      have := NatTrans.naturality_apply e.inv g.op (⟨𝟙 Z⟩ : ULift (Z ⟶ Z))
      refine this.symm.trans (congrArg (e.inv.app (op Y)) ?_)
      exact congrArg ULift.up (Category.comp_id g)
    have h1 : e.inv.app (op Y) ⟨g⟩ = e.inv.app (op Y) ⟨g'⟩ := by
      rw [← hg, ← hg]
      dsimp at h
      rw [h]
    have h2 := congrArg (e.hom.app (op Y)) h1
    exact congrArg ULift.down ((hinv Y ⟨g⟩).symm.trans (h2.trans (hinv Y ⟨g'⟩)))
  · intro a
    let y : G.obj (op (L.obj Y)) := G.map a.op x₀
    refine ⟨(e.hom.app (op Y) y).down, ?_⟩
    have h1 : τ'.app (op (L.obj Y)) y = (⟨L.map (e.hom.app (op Y) y).down⟩ : ULift _) := by
      rw [hτ']
      rfl
    have h2 : τ'.app (op (L.obj Y)) y = (⟨a⟩ : ULift (L.obj Y ⟶ L.obj Z)) := by
      refine (NatTrans.naturality_apply τ' a.op x₀).trans ?_
      rw [hx₀]
      exact congrArg ULift.up (Category.comp_id a)
    exact congrArg ULift.down (h1.symm.trans h2)

/-- A map of simplicial objects inverted by `colim` induces bijections on maps into constant objects. -/
lemma const_bij {C : Type u₁} [Category.{v₁} C] [HasColimitsOfShape SimplexCategoryᵒᵖ C]
    {A B : SimplicialObject C} (f : A ⟶ B) (hf : IsIso (colim.map f)) (S : C) :
    Function.Bijective (fun g : B ⟶ (SimplicialObject.const C).obj S => f ≫ g) := by
  let adj : (colim : (SimplexCategoryᵒᵖ ⥤ C) ⥤ C) ⊣ Functor.const _ := colimConstAdj
  have h1 : Function.Bijective (fun g : colim.obj B ⟶ S => colim.map f ≫ g) :=
    ⟨fun a b h => (cancel_epi (colim.map f)).1 h, fun g => ⟨inv (colim.map f) ≫ g, by simp⟩⟩
  have h2 : (fun g : B ⟶ (SimplicialObject.const C).obj S => f ≫ g) =
      (adj.homEquiv A S) ∘ (fun g : colim.obj B ⟶ S => colim.map f ≫ g) ∘
        (adj.homEquiv B S).symm := by
    funext g
    refine Eq.symm ((adj.homEquiv_naturality_left f _).trans ?_)
    exact congrArg (fun z => f ≫ z) ((adj.homEquiv B S).apply_symm_apply g)
  rw [h2]
  exact (adj.homEquiv A S).bijective.comp (h1.comp (adj.homEquiv B S).symm.bijective)

section
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

lemma isIso_colim_of_localWE {P : ObjectProperty (GrothendieckTopology.Point.{u + 1} J)}
    (hP : P.IsConservativeFamilyOfPoints) {A B : SSh J} (f : A ⟶ B) (hf : localWE J f) :
    IsIso (colim.map f) := by
  rw [hP.jointlyReflectIsomorphisms_type.isIso_iff]
  rintro ⟨Φ, hΦ⟩
  let F : Sheaf J (Type (u + 1)) ⥤ Type (u + 1) := Φ.sheafFiber
  let e : colim ⋙ F ≅ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F ⋙ colim :=
    preservesColimitNatIso F
  have h1 : IsIso (colim.map (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F).map f)) := by
    refine isIso_of_coyoneda_map_bijective _ (fun T => ?_)
    let f' := ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F).map f
    let adj : (colim : (SimplexCategoryᵒᵖ ⥤ Type (u + 1)) ⥤ _) ⊣ Functor.const _ := colimConstAdj
    have h2 := cS_bij (hf Φ) T
    have h3 : (fun g : colim.obj _ ⟶ T => colim.map f' ≫ g) =
        (adj.homEquiv _ T).symm ∘ (fun h => f' ≫ h) ∘ (adj.homEquiv _ T) := by
      funext g
      refine Eq.symm ((adj.homEquiv_naturality_left_symm f' _).trans ?_)
      exact congrArg (fun z => colim.map f' ≫ z) ((adj.homEquiv _ T).symm_apply_apply g)
    change Function.Bijective (fun g : colim.obj _ ⟶ T => colim.map f' ≫ g)
    rw [h3]
    exact (adj.homEquiv _ T).symm.bijective.comp (h2.comp (adj.homEquiv _ T).bijective)
  exact (NatIso.isIso_map_iff e f).2 h1

lemma local_const {P : ObjectProperty (GrothendieckTopology.Point.{u + 1} J)}
    (hP : P.IsConservativeFamilyOfPoints) (S : Sheaf J (Type (u + 1))) ⦃A B : SSh J⦄ (f : A ⟶ B)
    (hf : localWE J f) :
    Function.Bijective (fun g : B ⟶ (SimplicialObject.const _).obj S => f ≫ g) :=
  const_bij f (isIso_colim_of_localWE hP f hf) S

end


section Points
variable {k : Type u} [Field k]

/-- Etale neighbourhoods in `Sm_k` of a field-valued point `x : Spec K ⟶ X`. -/
structure Nbhd (X : Sm k) {K : Type u} [Field K] (x : Spec (.of K) ⟶ X.obj.left) where
  U : Sm k
  p : U ⟶ X
  et : Etale p.hom.left
  u : Spec (.of K) ⟶ U.obj.left
  fac : u ≫ p.hom.left = x

namespace Nbhd
variable {X : Sm k} {K : Type u} [Field K] {x : Spec (.of K) ⟶ X.obj.left}

structure Hom (A B : Nbhd X x) where
  f : A.U ⟶ B.U
  w : f ≫ B.p = A.p
  wu : A.u ≫ f.hom.left = B.u

lemma Hom.ext {A B : Nbhd X x} {f g : Hom A B} (h : f.f = g.f) : f = g := by
  cases f
  cases g
  simp_all

noncomputable instance : Category (Nbhd X x) where
  Hom := Hom
  id A := ⟨𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.f ≫ g.f, by rw [Category.assoc, g.w, f.w], by
    have : (f.f ≫ g.f).hom.left = f.f.hom.left ≫ g.f.hom.left := rfl
    rw [this, ← Category.assoc, f.wu, g.wu]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

/-- The forgetful functor. -/
noncomputable def forget (X : Sm k) (x : Spec (.of K) ⟶ X.obj.left) : Nbhd X x ⥤ Sm k where
  obj A := A.U
  map f := f.f

/-- The trivial neighbourhood. -/
noncomputable def triv (X : Sm k) (x : Spec (.of K) ⟶ X.obj.left) : Nbhd X x where
  U := X
  p := 𝟙 X
  et := inferInstanceAs (Etale (𝟙 X.obj.left))
  u := x
  fac := Category.comp_id _

lemma exists_nbhd {P : Scheme.{u}} (q : P ⟶ X.obj.left) [Etale q] (t : Spec (.of K) ⟶ P)
    (ht : t ≫ q = x) :
    ∃ (N : Nbhd X x) (j : N.U.obj.left ⟶ P), j ≫ q = N.p.hom.left ∧ N.u ≫ j = t ∧
      IsOpenImmersion j := by
  obtain ⟨R, f, hf, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := t default) (U := ⊤) (by simp)
  have hsm : Smooth X.obj.hom := X.property.1
  let U : Sm k := ⟨Over.mk ((f ≫ q) ≫ X.obj.hom), by
    dsimp
    infer_instance, by
    dsimp
    infer_instance⟩
  have hr : Set.range t ⊆ Set.range f := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  refine ⟨⟨U, ObjectProperty.homMk (Over.homMk (f ≫ q) rfl), ?_, IsOpenImmersion.lift f t hr, ?_⟩,
    f, rfl, IsOpenImmersion.lift_fac _ _ _, hf⟩
  · change Etale (f ≫ q)
    infer_instance
  · change IsOpenImmersion.lift f t hr ≫ f ≫ q = x
    rw [IsOpenImmersion.lift_fac_assoc, ht]

lemma p_w {A B : Nbhd X x} (g : A.U.obj.left ⟶ B.U.obj.left)
    (h : g ≫ B.p.hom.left = A.p.hom.left) : g ≫ B.U.obj.hom = A.U.obj.hom := by
  rw [← Over.w B.p.hom, ← Over.w A.p.hom, ← Category.assoc, h]

/-- Morphisms of neighbourhoods from morphisms of schemes. -/
noncomputable def mkHom {A B : Nbhd X x} (g : A.U.obj.left ⟶ B.U.obj.left)
    (h : g ≫ B.p.hom.left = A.p.hom.left) (hu : A.u ≫ g = B.u) : A ⟶ B where
  f := ObjectProperty.homMk (Over.homMk g (p_w g h))
  w := by
    ext1
    ext1
    exact h
  wu := hu

lemma hom_ext' {A B : Nbhd X x} {f g : A ⟶ B} (h : f.f.hom.left = g.f.hom.left) : f = g := by
  apply Hom.ext
  ext1
  ext1
  exact h

lemma hom_w {A B : Nbhd X x} (f : A ⟶ B) : f.f.hom.left ≫ B.p.hom.left = A.p.hom.left :=
  congrArg (fun z : A.U ⟶ X => z.hom.left) f.w

instance : IsCofiltered (Nbhd X x) where
  nonempty := ⟨triv X x⟩
  cone_objs A B := by
    have := A.et
    have := B.et
    let q : pullback A.p.hom.left B.p.hom.left ⟶ X.obj.left := pullback.fst _ _ ≫ A.p.hom.left
    let t : Spec (.of K) ⟶ pullback A.p.hom.left B.p.hom.left :=
      pullback.lift A.u B.u (A.fac.trans B.fac.symm)
    have ht1 : t ≫ pullback.fst _ _ = A.u := pullback.lift_fst _ _ _
    have ht2 : t ≫ pullback.snd _ _ = B.u := pullback.lift_snd _ _ _
    obtain ⟨N, j, h1, h2, -⟩ := exists_nbhd (x := x) q t
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ A.p.hom.left) ht1).trans A.fac))
    refine ⟨N, mkHom (j ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans h1) ?_,
      mkHom (j ≫ pullback.snd _ _) ?_ ?_, trivial⟩
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) h2)).trans ht1
    · exact (Category.assoc _ _ _).trans
        ((congrArg (j ≫ ·) pullback.condition.symm).trans h1)
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) h2)).trans ht2
  cone_maps A B f g := by
    have := A.et
    have := B.et
    let l : A.U.obj.left ⟶ pullback B.p.hom.left B.p.hom.left :=
      pullback.lift f.f.hom.left g.f.hom.left ((hom_w f).trans (hom_w g).symm)
    let d := pullback.diagonal B.p.hom.left
    let q : pullback l d ⟶ X.obj.left := pullback.fst _ _ ≫ A.p.hom.left
    have hl : A.u ≫ l = B.u ≫ d := by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans (((congrArg (A.u ≫ ·)
          (pullback.lift_fst _ _ _)).trans f.wu).trans ?_)
        exact ((Category.assoc _ _ _).trans ((congrArg (B.u ≫ ·)
          (pullback.diagonal_fst _)).trans (Category.comp_id _))).symm
      · refine (Category.assoc _ _ _).trans (((congrArg (A.u ≫ ·)
          (pullback.lift_snd _ _ _)).trans g.wu).trans ?_)
        exact ((Category.assoc _ _ _).trans ((congrArg (B.u ≫ ·)
          (pullback.diagonal_snd _)).trans (Category.comp_id _))).symm
    let t : Spec (.of K) ⟶ pullback l d := pullback.lift A.u B.u hl
    have hq : Etale q := by
      dsimp [q]
      infer_instance
    have ht1 : t ≫ pullback.fst _ _ = A.u := pullback.lift_fst _ _ _
    obtain ⟨N, j, h1, h2, -⟩ := exists_nbhd (x := x) q t
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ A.p.hom.left) ht1).trans A.fac))
    refine ⟨N, mkHom (j ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans h1) ?_, ?_⟩
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) h2)).trans ht1
    · apply hom_ext'
      change (j ≫ pullback.fst l d) ≫ f.f.hom.left = (j ≫ pullback.fst l d) ≫ g.f.hom.left
      have hc : pullback.fst l d ≫ l = pullback.snd l d ≫ d := pullback.condition
      have l1 : l ≫ pullback.fst _ _ = f.f.hom.left := pullback.lift_fst _ _ _
      have l2 : l ≫ pullback.snd _ _ = g.f.hom.left := pullback.lift_snd _ _ _
      have d1 : d ≫ pullback.fst _ _ = 𝟙 _ := pullback.diagonal_fst _
      have d2 : d ≫ pullback.snd _ _ = 𝟙 _ := pullback.diagonal_snd _
      have c1 : pullback.fst l d ≫ f.f.hom.left = pullback.snd l d := by
        rw [← l1, ← Category.assoc, hc, Category.assoc, d1, Category.comp_id]
      have c2 : pullback.fst l d ≫ g.f.hom.left = pullback.snd l d := by
        rw [← l2, ← Category.assoc, hc, Category.assoc, d2, Category.comp_id]
      rw [Category.assoc, Category.assoc, c1, c2]

instance : EssentiallySmall.{u + 1} (Nbhd X x) :=
  essentiallySmall_of_small_of_locallySmall _

instance : InitiallySmall.{u + 1} (Nbhd X x) :=
  initiallySmall_of_essentiallySmall _

end Nbhd

/-- `R` lifts all `K`-points through etale morphisms. -/
def LiftK (K : Type u) [Field K] {X : Sm k} (R : Sieve X) : Prop :=
  ∀ x : Spec (.of K) ⟶ X.obj.left, ∃ (Y : Sm k) (g : Y ⟶ X), R g ∧ Etale g.hom.left ∧
    ∃ y : Spec (.of K) ⟶ Y.obj.left, y ≫ g.hom.left = x

lemma LiftK.pb {K : Type u} [Field K] {X Y : Sm k} {R : Sieve X} (hR : LiftK K R)
    (f : Y ⟶ X) : LiftK K (R.pullback f) := by
  intro y
  obtain ⟨Z, g, hg, hget, z, hz⟩ := hR (y ≫ f.hom.left)
  let q : Limits.pullback f.hom.left g.hom.left ⟶ Y.obj.left := pullback.fst _ _
  obtain ⟨N, j, h1, h2, -⟩ := Nbhd.exists_nbhd (x := y) q (pullback.lift y z hz.symm)
    (pullback.lift_fst _ _ _)
  refine ⟨N.U, N.p, ?_, N.et, N.u, N.fac⟩
  have hw : (j ≫ pullback.snd _ _) ≫ g.hom.left = N.p.hom.left ≫ f.hom.left := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f.hom.left) h1
  let a : N.U ⟶ Z := ObjectProperty.homMk (Over.homMk (j ≫ pullback.snd _ _) (by
    rw [← Over.w g.hom, ← Category.assoc, hw, Category.assoc, Over.w f.hom, Over.w N.p.hom]))
  have : N.p ≫ f = a ≫ g := by
    ext1
    ext1
    exact hw.symm
  change R (N.p ≫ f)
  rw [this]
  exact R.downward_closed hg a

lemma LiftK.of_mem {K : Type u} [Field K] (Q : Precoverage (Sm k))
    (hQ : ∀ (X : Sm k) (R : Presieve X), R ∈ Q X → LiftK K (Sieve.generate R))
    {X : Sm k} {R : Sieve X} (hR : R ∈ Q.toGrothendieck X) : LiftK K R := by
  rw [Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of X S hS => exact hQ X S hS
  | top X => exact fun x => ⟨X, 𝟙 X, trivial, inferInstanceAs (Etale (𝟙 X.obj.left)), x,
      Category.comp_id _⟩
  | pullback X S _ Y f ih => exact ih.pb f
  | transitive X R S _ _ ih1 ih2 =>
    intro x
    obtain ⟨Y, g, hg, hget, y, hy⟩ := ih1 x
    obtain ⟨Z, h, hh, hhet, z, hz⟩ := ih2 hg y
    refine ⟨Z, h ≫ g, hh, ?_, z, ?_⟩
    · change Etale (h.hom.left ≫ g.hom.left)
      infer_instance
    · change z ≫ h.hom.left ≫ g.hom.left = x
      rw [← Category.assoc, hz, hy]

/-- The point of the site attached to a field-valued point. -/
noncomputable def pt (J : GrothendieckTopology (Sm k)) (K : Type u) [Field K]
    (hJ : ∀ (X : Sm k) (R : Sieve X), R ∈ J X → LiftK K R)
    (X : Sm k) (x : Spec (.of K) ⟶ X.obj.left) : GrothendieckTopology.Point.{u + 1} J :=
  GrothendieckTopology.Point.ofIsCofiltered.{u + 1} (Nbhd.forget X x) (by
    intro Y R hR A f
    obtain ⟨Z, g, hg, hget, z, hz⟩ := (hJ Y R hR).pb (Y := A.U) f A.u
    have := A.et
    let B : Nbhd X x := ⟨Z, g ≫ A.p, by
      change Etale (g.hom.left ≫ A.p.hom.left)
      infer_instance, z, by
      change z ≫ g.hom.left ≫ A.p.hom.left = x
      rw [← Category.assoc, hz, A.fac]⟩
    exact ⟨Z, g ≫ f, hg, B, ⟨g, rfl, hz⟩, 𝟙 _, Category.id_comp _⟩)

lemma conservative (J : GrothendieckTopology (Sm k)) (Q : ∀ (K : Type u) [Field K], Prop)
    (hJ : ∀ (K : Type u) [Field K], Q K → ∀ (X : Sm k) (R : Sieve X), R ∈ J X → LiftK K R)
    (hJ' : ∀ (X : Sm k) (R : Sieve X), (∀ (K : Type u) [Field K], Q K → LiftK K R) → R ∈ J X) :
    (⊤ : ObjectProperty (GrothendieckTopology.Point.{u + 1} J)).IsConservativeFamilyOfPoints := by
  refine .mk' (fun X S hS => hJ' X S (fun K _ hK x => ?_))
  obtain ⟨Y, g, hg, y, hy⟩ := hS ⟨pt J K (hJ K hK) X x, trivial⟩
    (GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{u + 1} (p := Nbhd.forget X x)
      (U := Nbhd.triv X x) (𝟙 X))
  obtain ⟨V, a, rfl⟩ := GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective.{u + 1}
    (p := Nbhd.forget X x) y
  have h1 := (GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk.{u + 1}
    (p := Nbhd.forget X x) a g).symm.trans hy
  let m : V ⟶ Nbhd.triv X x := ⟨V.p, Category.comp_id _, V.fac⟩
  have h2 := GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp.{u + 1}
    (p := Nbhd.forget X x) m (𝟙 X)
  obtain ⟨W, h, hW⟩ := GrothendieckTopology.Point.ofIsCofiltered.exists_of_fiberMk_eq_fiberMk.{u + 1}
    (h1.trans h2.symm)
  have hp : h.f ≫ a ≫ g = W.p := by
    refine hW.trans ?_
    change h.f ≫ V.p ≫ 𝟙 X = W.p
    rw [Category.comp_id, h.w]
  refine ⟨W.U, W.p, ?_, W.et, W.u, W.fac⟩
  have h3 : S (((Nbhd.forget X x).map h ≫ a) ≫ g) := S.downward_closed hg _
  have h4 : ((Nbhd.forget X x).map h ≫ a) ≫ g = W.p := (Category.assoc _ _ _).trans hp
  exact h4 ▸ h3

end Points


section Tops
variable {k : Type u} [Field k]

lemma nis_lift (K : Type u) [Field K] (X : Sm k) (R : Sieve X) (hR : R ∈ nisTop k X) :
    LiftK K R := by
  refine LiftK.of_mem _ (fun X R hR x => ?_) hR
  obtain ⟨het, hpt⟩ := hR
  obtain ⟨⟨s, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X.obj.left).symm.surjective x
  obtain ⟨Y, f, hf, y, hy, hbij⟩ := hpt s
  subst hy
  have hiso : IsIso (f.hom.left.residueFieldMap y) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  refine ⟨Y, f, Sieve.le_generate _ _ _ hf, het f hf,
    Spec.map (inv (f.hom.left.residueFieldMap y) ≫ a) ≫ Y.obj.left.fromSpecResidueField y, ?_⟩
  change _ = Spec.map a ≫ X.obj.left.fromSpecResidueField _
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id_assoc]

lemma et_lift (K : Type u) [Field K] (hK : IsSepClosed K) (X : Sm k) (R : Sieve X)
    (hR : R ∈ etaleTop k X) : LiftK K R := by
  refine LiftK.of_mem _ (fun X R hR x => ?_) hR
  obtain ⟨het, hpt⟩ := hR
  obtain ⟨Y, f, hf, y, hy⟩ := hpt (x default)
  have := het f hf
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f.hom.left x y hy
  exact ⟨Y, f, Sieve.le_generate _ _ _ hf, het f hf, l, hl⟩

lemma bij_of_eq {X : Scheme.{u}} {x : X} (p : Σ s : X, X.residueField s ⟶ .of (X.residueField x))
    (hp : p = ⟨x, 𝟙 _⟩) : Function.Bijective p.2 := by
  subst hp
  exact Function.bijective_id

lemma nis_cov (X : Sm k) (S : Sieve X) (hS : ∀ (K : Type u) [Field K], True → LiftK K S) :
    S ∈ nisTop k X := by
  let R : Presieve X := fun Y f => S f ∧ Etale f.hom.left
  have hR : R ∈ nisnevichPrecoverage k X := by
    refine ⟨fun Y f hf => hf.2, fun x => ?_⟩
    obtain ⟨Y, g, hg, het, y, hy⟩ := hS (X.obj.left.residueField x) trivial
      (X.obj.left.fromSpecResidueField x)
    obtain ⟨⟨y₀, b⟩, rfl⟩ := (Scheme.SpecToEquivOfField _ Y.obj.left).symm.surjective y
    have e1 : (⟨g.hom.left y₀, g.hom.left.residueFieldMap y₀ ≫ b⟩ :
        Σ s : X.obj.left, X.obj.left.residueField s ⟶ .of (X.obj.left.residueField x)) =
        ⟨x, 𝟙 _⟩ := by
      apply (Scheme.SpecToEquivOfField _ X.obj.left).symm.injective
      change Spec.map (g.hom.left.residueFieldMap y₀ ≫ b) ≫ X.obj.left.fromSpecResidueField _ =
        Spec.map (𝟙 _) ≫ X.obj.left.fromSpecResidueField x
      rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        Spec.map_id, Category.id_comp, ← hy, ← Category.assoc]
      rfl
    refine ⟨Y, g, ⟨hg, het⟩, y₀, congrArg Sigma.fst e1, ?_⟩
    have hb := bij_of_eq _ e1
    refine ⟨(g.hom.left.residueFieldMap y₀).hom.injective, fun z => ?_⟩
    obtain ⟨c, hc⟩ := hb.2 (b z)
    exact ⟨c, b.hom.injective hc⟩
  refine GrothendieckTopology.superset_covering _ ?_
    (Precoverage.generate_mem_toGrothendieck hR)
  rw [Sieve.generate_le_iff]
  exact fun Y f hf => hf.1

lemma field_pt (X : Scheme.{u}) (x : X) {K : Type u} [Field K] (a : X.residueField x ⟶ .of K)
    (z : Spec (.of K)) : (Spec.map a ≫ X.fromSpecResidueField x) z = x := by
  simp

lemma et_cov (X : Sm k) (S : Sieve X) (hS : ∀ (K : Type u) [Field K], IsSepClosed K → LiftK K S) :
    S ∈ etaleTop k X := by
  let R : Presieve X := fun Y f => S f ∧ Etale f.hom.left
  have hR : R ∈ etalePrecoverage k X := by
    refine ⟨fun Y f hf => hf.2, fun x => ?_⟩
    obtain ⟨Y, g, hg, het, y, hy⟩ := hS (SeparableClosure (X.obj.left.residueField x))
      inferInstance ((Scheme.SpecToEquivOfField _ X.obj.left).symm
        ⟨x, CommRingCat.ofHom (algebraMap (X.obj.left.residueField x) _)⟩)
    refine ⟨Y, g, ⟨hg, het⟩, y default, ?_⟩
    have h1 : (y ≫ g.hom.left) default = x := by
      rw [hy]
      exact field_pt _ _ _ _
    exact h1
  refine GrothendieckTopology.superset_covering _ ?_
    (Precoverage.generate_mem_toGrothendieck hR)
  rw [Sieve.generate_le_iff]
  exact fun Y f hf => hf.1

end Tops


section Descent
variable {k : Type u} [Field k]

lemma chart {X : Sm k} {P : Scheme.{u}} (q : P ⟶ X.obj.left) [Etale q] (p : P) :
    ∃ (U : Sm k) (m : U ⟶ X) (j : U.obj.left ⟶ P) (z : U.obj.left),
      j ≫ q = m.hom.left ∧ IsOpenImmersion j ∧ j z = p := by
  obtain ⟨N, j, h1, h2, h3⟩ := Nbhd.exists_nbhd (x := P.fromSpecResidueField p ≫ q) q
    (P.fromSpecResidueField p) rfl
  refine ⟨N.U, N.p, j, N.u default, h1, h3, ?_⟩
  have h4 : (N.u ≫ j) default = p := by
    rw [h2]
    exact Scheme.fromSpecResidueField_apply _ _
  exact h4

lemma cov_of_mem (X : Sm k) (S : Sieve X) (hS : S ∈ etaleTop k X) (x : X.obj.left) :
    ∃ (Y : Sm k) (f : Y ⟶ X) (y : Y.obj.left), S f ∧ Etale f.hom.left ∧ f.hom.left y = x := by
  obtain ⟨Y, g, hg, het, y, hy⟩ := et_lift (SeparableClosure (X.obj.left.residueField x))
    inferInstance X S hS ((Scheme.SpecToEquivOfField _ X.obj.left).symm
      ⟨x, CommRingCat.ofHom (algebraMap (X.obj.left.residueField x) _)⟩)
  refine ⟨Y, g, y default, hg, het, ?_⟩
  have h1 : (y ≫ g.hom.left) default = x := by
    rw [hy]
    exact field_pt _ _ _ _
  exact h1

instance : (Precoverage.toGrothendieck (Scheme.precoverage.{u} @Etale)).Subcanonical :=
  GrothendieckTopology.Subcanonical.of_le (Scheme.etaleTopology_le_proetaleTopology.{u})

lemma et_ext {X T : Scheme.{u}} {ι : Type u} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    (hf : ∀ i, Etale (f i)) (hc : ∀ x : X, ∃ i y, f i y = x) {a b : X ⟶ T}
    (h : ∀ i, f i ≫ a = f i ≫ b) : a = b :=
  Precoverage.ZeroHypercover.hom_ext (Scheme.Cover.mkOfCovers (P := @Etale) ι U f hc hf) h

lemma et_glue {X T : Scheme.{u}} {ι : Type u} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    (hf : ∀ i, Etale (f i)) (hc : ∀ x : X, ∃ i y, f i y = x) (s : ∀ i, U i ⟶ T)
    (h : ∀ i j, pullback.fst (f i) (f j) ≫ s i = pullback.snd (f i) (f j) ≫ s j) :
    ∃ t : X ⟶ T, ∀ i, f i ≫ t = s i :=
  let 𝒰 := Scheme.Cover.mkOfCovers (P := @Etale) ι U f hc hf
  ⟨Precoverage.ZeroHypercover.glueMorphisms 𝒰 s h,
    fun i => Precoverage.ZeroHypercover.f_glueMorphisms 𝒰 s h i⟩

/-- Two maps out of an etale `X`-scheme agree if they agree on all charts in `Sm_k`. -/
lemma chart_ext {X : Sm k} {P T : Scheme.{u}} (q : P ⟶ X.obj.left) [Etale q] {a b : P ⟶ T}
    (h : ∀ (U : Sm k) (m : U ⟶ X) (j : U.obj.left ⟶ P), j ≫ q = m.hom.left →
      j ≫ a = j ≫ b) : a = b := by
  choose U m j z h1 h2 h3 using fun p : P => chart q p
  exact et_ext (fun p => (U p).obj.left) j (fun p => have := h2 p; inferInstance)
    (fun p => ⟨p, z p, h3 p⟩) (fun p => h _ _ _ (h1 p))

lemma isSheafFor_yoneda (X Y : Sm k) (S : Sieve X) (hS : S ∈ etaleTop k X) :
    Presieve.IsSheafFor (yoneda.obj Y) S.arrows := by
  intro s hs
  choose U f y hf het hy using cov_of_mem X S hS
  -- compatibility on arbitrary schemes, tested on charts
  have key : ∀ (Z : Sm k) (g : Z ⟶ X) (hg : S g) (x : X.obj.left),
      pullback.fst g.hom.left (f x).hom.left ≫ (s g hg : Z ⟶ Y).hom.left =
      pullback.snd g.hom.left (f x).hom.left ≫ (s (f x) (hf x) : U x ⟶ Y).hom.left := by
    intro Z g hg x
    have := het x
    refine chart_ext (X := Z) (pullback.fst g.hom.left (f x).hom.left) (fun V m j hj => ?_)
    have hc : (j ≫ pullback.snd _ _) ≫ (f x).hom.left = m.hom.left ≫ g.hom.left := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hj]
    let b : V ⟶ U x := ObjectProperty.homMk (Over.homMk (j ≫ pullback.snd _ _) (by
      rw [← Over.w (f x).hom, ← Category.assoc, hc, Category.assoc, Over.w g.hom, Over.w m.hom]))
    have hbm : m ≫ g = b ≫ f x := by
      ext1
      ext1
      exact hc.symm
    have h1 : m ≫ (s g hg : Z ⟶ Y) = b ≫ (s (f x) (hf x) : U x ⟶ Y) := hs m b hg (hf x) hbm
    have h2 := congrArg (fun z : V ⟶ Y => z.hom.left) h1
    change m.hom.left ≫ (s g hg : Z ⟶ Y).hom.left =
      (j ≫ pullback.snd _ _) ≫ (s (f x) (hf x) : U x ⟶ Y).hom.left at h2
    rw [← Category.assoc, ← Category.assoc, hj, h2]
  obtain ⟨t, ht⟩ := et_glue (fun x => (U x).obj.left) (fun x => (f x).hom.left) het
    (fun x => ⟨x, y x, hy x⟩) (fun x => (s (f x) (hf x) : U x ⟶ Y).hom.left)
    (fun i j => key _ (f i) (hf i) j)
  have htk : t ≫ Y.obj.hom = X.obj.hom := by
    refine et_ext (fun x => (U x).obj.left) (fun x => (f x).hom.left) het
      (fun x => ⟨x, y x, hy x⟩) (fun x => ?_)
    rw [← Category.assoc, ht, Over.w (f x).hom, Over.w (s (f x) (hf x) : U x ⟶ Y).hom]
  let t' : X ⟶ Y := ObjectProperty.homMk (Over.homMk t htk)
  refine ⟨t', fun Z g hg => ?_, fun t₂ ht₂ => ?_⟩
  · change g ≫ t' = s g hg
    ext1
    ext1
    change g.hom.left ≫ t = (s g hg : Z ⟶ Y).hom.left
    have hsurj : ∀ z : Z.obj.left, ∃ (x : X.obj.left)
        (p : ↥(pullback g.hom.left (f x).hom.left)), pullback.fst g.hom.left (f x).hom.left p = z := by
      intro z
      obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback z (y (g.hom.left z))
        (hy (g.hom.left z)).symm
      exact ⟨_, p, hp⟩
    refine et_ext (fun x => pullback g.hom.left (f x).hom.left) (fun x => pullback.fst _ _)
      (fun x => have := het x; inferInstance) hsurj (fun x => ?_)
    rw [key Z g hg x, ← ht x, ← Category.assoc, ← Category.assoc, pullback.condition]
  · suffices h : (t₂ : X ⟶ Y).hom.left = t by
      let t₃ : X ⟶ Y := t₂
      have h' : t₃ = t' := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)
      exact h'
    refine et_ext (fun x => (U x).obj.left) (fun x => (f x).hom.left) het
      (fun x => ⟨x, y x, hy x⟩) (fun x => ?_)
    rw [ht]
    exact congrArg (fun z : U x ⟶ Y => z.hom.left) (ht₂ (f x) (hf x))

lemma isSheaf_et (Y : Sm k) :
    Presheaf.IsSheaf (etaleTop k) (uliftYoneda.{u + 1}.obj Y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have h : Presieve.IsSheaf (etaleTop k) (yoneda.obj Y) :=
    fun X S hS => isSheafFor_yoneda X Y S hS
  exact Presieve.isSheaf_comp_uliftFunctor _ h

end Descent


/-! ### Weak equivalences of simplicial sets are stable under isomorphisms -/

lemma homotopyRel_precomp {X' X K : SSet.{w}} (a : X' ⟶ X) {f g : X ⟶ K}
    (h : Relation.EqvGen (HomotopyRel X K) f g) :
    Relation.EqvGen (HomotopyRel X' K) (a ≫ f) (a ≫ g) := by
  induction h with
  | rel f g h =>
    refine Relation.EqvGen.rel _ _ ⟨?_⟩
    exact SSet.RelativeMorphism.Homotopy.precomp h.some
      (SSet.RelativeMorphism.botEquiv.symm a) (φψ := SSet.Subcomplex.isInitialBot.to _)
      (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

lemma weq_iso {X' X Y Y' : SSet.{w}} (a : X' ⟶ X) (f : X ⟶ Y) (b : Y ⟶ Y') [IsIso a] [IsIso b]
    (hf : IsWeakHomotopyEquiv f) : IsWeakHomotopyEquiv (a ≫ f ≫ b) := by
  intro K _
  obtain ⟨h1, h2⟩ := hf K
  constructor
  · intro g
    obtain ⟨h, hh⟩ := h1 (inv a ≫ g)
    refine ⟨inv b ≫ h, ?_⟩
    have := homotopyRel_precomp a hh
    simpa using this
  · intro p q hpq
    have h3 := homotopyRel_precomp (inv a) hpq
    simp only [Category.assoc, IsIso.inv_hom_id_assoc] at h3
    have h4 := homotopyRel_precomp (inv b) (h2 _ _ h3)
    simpa using h4

section
variable (k : Type u) [Field k]

lemma nis_le : nisTop k ≤ etaleTop k :=
  Precoverage.toGrothendieck_mono (fun X R hR => ⟨hR.1, fun x => by
    obtain ⟨Y, f, hf, y, hy, -⟩ := hR.2 x
    exact ⟨Y, f, hf, y, hy⟩⟩)

/-- An explicit left adjoint of `ε_*`: sheafify the underlying presheaf. -/
noncomputable def epsAdj' :
    sheafToPresheaf (nisTop k) (Type (u + 1)) ⋙ presheafToSheaf (etaleTop k) (Type (u + 1)) ⊣
      epsLower k :=
  (sheafificationAdjunction (etaleTop k) (Type (u + 1))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

noncomputable def epsIso : epsUpper k ≅
    sheafToPresheaf (nisTop k) (Type (u + 1)) ⋙ presheafToSheaf (etaleTop k) (Type (u + 1)) :=
  (epsAdj k).leftAdjointUniq (epsAdj' k)

/-- An etale point is a Nisnevich point. -/
def ptNis (Φ : GrothendieckTopology.Point.{u + 1} (etaleTop k)) :
    GrothendieckTopology.Point.{u + 1} (nisTop k) where
  fiber := Φ.fiber
  jointly_surjective R hR x := Φ.jointly_surjective R (nis_le k _ hR) x

noncomputable def fiberIso (Φ : GrothendieckTopology.Point.{u + 1} (etaleTop k)) :
    epsUpper k ⋙ Φ.sheafFiber ≅ (ptNis k Φ).sheafFiber (A := Type (u + 1)) :=
  Functor.isoWhiskerRight (epsIso k) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf (nisTop k) (Type (u + 1)))
      (Φ.presheafToSheafCompSheafFiberIso (Type (u + 1)))

lemma upper_we {A B : SSh (nisTop k)} (f : A ⟶ B) (hf : localWE (nisTop k) f) :
    localWE (etaleTop k) ((sEpsUpper k).map f) := by
  intro Φ
  let α : sEpsUpper k ⋙ stalk (etaleTop k) Φ ≅ stalk (nisTop k) (ptNis k Φ) :=
    (SimplicialObject.whiskering _ _).mapIso (fiberIso k Φ)
  have h1 := weq_iso (α.hom.app A) _ (α.inv.app B) (hf (ptNis k Φ))
  have h2 : (stalk (etaleTop k) Φ).map ((sEpsUpper k).map f) =
      α.hom.app A ≫ (stalk (nisTop k) (ptNis k Φ)).map f ≫ α.inv.app B := by
    rw [← Category.assoc, ← α.hom.naturality, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [h2]
  exact h1

lemma inverts : (localWE (nisTop k)).IsInvertedBy (sEpsUpper k ⋙ toHo (etaleTop k)) :=
  fun _ _ f hf => Localization.inverts (toHo (etaleTop k)) (localWE (etaleTop k)) _
    (upper_we k f hf)

instance : (epsLower k).Full where
  map_surjective f := ⟨⟨f.hom⟩, rfl⟩

instance : (epsLower k).Faithful where
  map_injective {_ _} f g h := by
    apply Sheaf.hom_ext
    exact congrArg (fun z => z.hom) h

lemma isIso_unit_of_iso {F : Sheaf (nisTop k) (Type (u + 1))}
    (G : Sheaf (etaleTop k) (Type (u + 1))) (e : F ≅ (epsLower k).obj G) :
    IsIso ((epsAdj k).unit.app F) := by
  have h1 : IsIso ((epsAdj k).unit.app ((epsLower k).obj G)) := by
    have h := (epsAdj k).right_triangle_components G
    have : IsIso ((epsAdj k).unit.app ((epsLower k).obj G) ≫
        (epsLower k).map ((epsAdj k).counit.app G)) := by
      rw [h]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((epsLower k).map ((epsAdj k).counit.app G))
  exact (NatTrans.isIso_app_iff_of_iso (epsAdj k).unit e).2 h1

lemma isIso_unit (X : Sm k)
    (h : Presheaf.IsSheaf (etaleTop k) (uliftYoneda.{u + 1}.obj X))
    (h' : Presheaf.IsSheaf (nisTop k) (uliftYoneda.{u + 1}.obj X)) :
    IsIso ((epsAdj k).unit.app
      ((presheafToSheaf (nisTop k) (Type (u + 1))).obj (uliftYoneda.{u + 1}.obj X))) := by
  let G : Sheaf (etaleTop k) (Type (u + 1)) := ⟨_, h⟩
  let F : Sheaf (nisTop k) (Type (u + 1)) := ⟨_, h'⟩
  let e1 : (presheafToSheaf (nisTop k) (Type (u + 1))).obj (uliftYoneda.{u + 1}.obj X) ≅ F :=
    asIso ((sheafificationAdjunction (nisTop k) (Type (u + 1))).counit.app F)
  let e2 : F ≅ (epsLower k).obj G :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (Iso.refl _)
  exact isIso_unit_of_iso k G (e1 ≪≫ e2)

lemma sAdj_unit (Z : SSh (nisTop k)) : (sAdj k).unit.app Z = unitMap k Z := by
  ext n : 2
  simp [sAdj, unitMap]

lemma isIso_unitMap (X : Sm k)
    (h : IsIso ((epsAdj k).unit.app
      ((presheafToSheaf (nisTop k) (Type (u + 1))).obj (uliftYoneda.{u + 1}.obj X)))) :
    IsIso (unitMap k (rep (nisTop k) X)) := by
  have : ∀ n, IsIso ((unitMap k (rep (nisTop k) X)).app n) := fun n => h
  exact NatIso.isIso_of_isIso_app _

lemma local_of_iso {C : Type u₁} [Category.{v₁} C] {A B Z Z' : C} (i : Z ≅ Z') (f : A ⟶ B)
    (h : Function.Bijective (fun g : B ⟶ Z' => f ≫ g)) :
    Function.Bijective (fun g : B ⟶ Z => f ≫ g) := by
  have h1 : (fun g : B ⟶ Z => f ≫ g) =
      (fun g : A ⟶ Z' => g ≫ i.inv) ∘ (fun g : B ⟶ Z' => f ≫ g) ∘ (fun g : B ⟶ Z => g ≫ i.hom) := by
    funext g
    simp
  rw [h1]
  exact Function.Bijective.comp ⟨fun a b hab => (cancel_mono i.inv).1 hab,
    fun g => ⟨g ≫ i.hom, by simp⟩⟩ (h.comp ⟨fun a b hab => (cancel_mono i.hom).1 hab,
      fun g => ⟨g ≫ i.inv, by simp⟩⟩)

/-- `ε^*` of a constant simplicial sheaf is constant. -/
noncomputable def upperConst (S : Sheaf (nisTop k) (Type (u + 1))) :
    (sEpsUpper k).obj ((SimplicialObject.const _).obj S) ≅
      (SimplicialObject.const _).obj ((epsUpper k).obj S) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    change (epsUpper k).map (𝟙 S) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id])

lemma derived_unit
    (hN : (⊤ : ObjectProperty
      (GrothendieckTopology.Point.{u + 1} (nisTop k))).IsConservativeFamilyOfPoints)
    (hE : (⊤ : ObjectProperty
      (GrothendieckTopology.Point.{u + 1} (etaleTop k))).IsConservativeFamilyOfPoints)
    (Lε : Ho (nisTop k) ⥤ Ho (etaleTop k))
    (e : toHo (nisTop k) ⋙ Lε ≅ sEpsUpper k ⋙ toHo (etaleTop k))
    (Rε : Ho (etaleTop k) ⥤ Ho (nisTop k)) (adj : Lε ⊣ Rε) (X : Sm k)
    (h : IsIso (unitMap k (rep (nisTop k) X))) :
    IsIso (adj.unit.app ((toHo (nisTop k)).obj (rep (nisTop k) X))) := by
  let Z := rep (nisTop k) X
  let L := toHo (nisTop k)
  let L' := toHo (etaleTop k)
  -- the composite `Lε.map ∘ L.map` is bijective on maps into `Z`
  have key : ∀ W : SSh (nisTop k), Function.Bijective (fun g : W ⟶ Z => Lε.map (L.map g)) := by
    intro W
    have b1 : Function.Bijective (fun g : W ⟶ Z => (sEpsUpper k).map g) := by
      have h1 : IsIso ((sAdj k).unit.app Z) := by rw [sAdj_unit]; exact h
      have h2 : (fun g : W ⟶ Z => (sEpsUpper k).map g) =
          ((sAdj k).homEquiv W _).symm ∘ (fun g : W ⟶ Z => g ≫ (sAdj k).unit.app Z) := by
        funext g
        apply ((sAdj k).homEquiv W _).injective
        rw [Function.comp_apply, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
        exact ((sAdj k).unit.naturality g).symm
      rw [h2]
      refine ((sAdj k).homEquiv W _).symm.bijective.comp ⟨fun a b hab => ?_, fun g => ?_⟩
      · exact (cancel_mono ((sAdj k).unit.app Z)).1 hab
      · exact ⟨g ≫ inv ((sAdj k).unit.app Z), by simp⟩
    have b2 : Function.Bijective
        (fun g : (sEpsUpper k).obj W ⟶ (sEpsUpper k).obj Z => L'.map g) :=
      bij_of_local (localWE (etaleTop k)) L' ((sEpsUpper k).obj Z)
        (fun _ _ f hf => local_of_iso (upperConst k _) f (local_const hE _ f hf)) _
    have h3 : (fun g : W ⟶ Z => Lε.map (L.map g)) =
        (fun g => e.hom.app W ≫ g ≫ e.inv.app Z) ∘
          (fun g : (sEpsUpper k).obj W ⟶ (sEpsUpper k).obj Z => L'.map g) ∘
          (fun g : W ⟶ Z => (sEpsUpper k).map g) := by
      funext g
      have := e.hom.naturality g
      change Lε.map (L.map g) ≫ e.hom.app Z = e.hom.app W ≫ L'.map ((sEpsUpper k).map g) at this
      change _ = e.hom.app W ≫ L'.map ((sEpsUpper k).map g) ≫ e.inv.app Z
      rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [h3]
    refine Function.Bijective.comp ⟨fun a b hab => ?_, fun g => ?_⟩ (b2.comp b1)
    · exact (cancel_mono (e.inv.app Z)).1 ((cancel_epi (e.hom.app W)).1 hab)
    · exact ⟨e.inv.app W ≫ g ≫ e.hom.app Z, by simp; exact Category.comp_id g⟩
  have key2 : ∀ W : SSh (nisTop k), Function.Bijective (fun g : L.obj W ⟶ L.obj Z => Lε.map g) := by
    intro W
    have b0 : Function.Bijective (fun g : W ⟶ Z => L.map g) :=
      bij_of_local (localWE (nisTop k)) L Z (local_const hN _) W
    exact (Function.Bijective.of_comp_iff (fun g : L.obj W ⟶ L.obj Z => Lε.map g) b0).1 (key W)
  refine isIso_of_yoneda_map_bijective _ (fun T => ?_)
  have hess : L.EssSurj := Localization.essSurj L (localWE (nisTop k))
  let W := L.objPreimage T
  let i : L.obj W ≅ T := L.objObjPreimageIso T
  have h4 : (fun g : T ⟶ L.obj Z => g ≫ adj.unit.app (L.obj Z)) =
      (fun g : L.obj W ⟶ _ => i.inv ≫ g) ∘ (adj.homEquiv _ _) ∘
        (fun g : L.obj W ⟶ L.obj Z => Lε.map g) ∘ (fun g : T ⟶ L.obj Z => i.hom ≫ g) := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_unit]
    have := adj.unit.naturality (i.hom ≫ g)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at this
    rw [← this]
    simp
  change Function.Bijective (fun g : T ⟶ L.obj Z => g ≫ adj.unit.app (L.obj Z))
  rw [h4]
  refine Function.Bijective.comp ⟨fun a b hab => (cancel_epi i.inv).1 hab,
    fun g => ⟨i.hom ≫ g, by simp⟩⟩ ((adj.homEquiv _ _).bijective.comp ((key2 W).comp
      ⟨fun a b hab => (cancel_epi i.hom).1 hab, fun g => ⟨i.inv ≫ g, by simp⟩⟩))

end

lemma precomp_bij {C : Type u₁} [Category.{v₁} C] {A B : C} (f : A ⟶ B) [IsIso f] (E : C) :
    Function.Bijective (fun a : B ⟶ E => f ≫ a) :=
  ⟨fun a b hab => (cancel_epi f).1 hab, fun g => ⟨inv f ≫ g, by simp⟩⟩



section Derived
variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
  {U : C₁ ⥤ C₂} {V : C₂ ⥤ C₁} (adj₀ : U ⊣ V) {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  {Lε : D₁ ⥤ D₂} (e : L₁ ⋙ Lε ≅ U ⋙ L₂) {Rε : D₂ ⥤ D₁} (adj : Lε ⊣ Rε)

lemma mate_symm (B : C₂) : Lε.map ((mate adj₀ e adj).app B) ≫ adj.counit.app (L₂.obj B) =
    e.hom.app (V.obj B) ≫ L₂.map (adj₀.counit.app B) := by
  have := adj.homEquiv_counit (g := (mate adj₀ e adj).app B)
  dsimp at this
  rw [← this]
  apply (adj.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  rfl

/-- The derived unit is `A ⟶ V U A ⟶ Rε U A`. -/
lemma unit_mate (A : C₁) : L₁.map (adj₀.unit.app A) ≫ (mate adj₀ e adj).app (U.obj A) =
    adj.unit.app (L₁.obj A) ≫ Rε.map (e.hom.app A) := by
  have h1 := e.hom.naturality (adj₀.unit.app A)
  have h3 := adj.unit.naturality (L₁.map (adj₀.unit.app A))
  have h4 := adj₀.left_triangle_components A
  dsimp at h1 h3
  dsimp [mate]
  rw [← Category.assoc, h3, Category.assoc, ← Rε.map_comp, ← Category.assoc, h1, Category.assoc,
    ← L₂.map_comp, h4, L₂.map_id, Category.comp_id]

/-- Existence half of the universal property. -/
lemma desc_exists (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁] (G : D₂ ⥤ D₁)
    (β : V ⋙ L₁ ⟶ L₂ ⋙ G) :
    ∃ γ : Rε ⟶ G, ∀ B, (mate adj₀ e adj).app B ≫ γ.app (L₂.obj B) = β.app B := by
  let θ₀ : L₁ ⟶ L₁ ⋙ Lε ⋙ G :=
    { app := fun A => L₁.map (adj₀.unit.app A) ≫ β.app (U.obj A) ≫ G.map (e.inv.app A)
      naturality := by
        intro A A' f
        have h1 := adj₀.unit.naturality f
        have h2 := β.naturality (U.map f)
        have h3 := e.inv.naturality f
        dsimp at h1 h2 h3 ⊢
        rw [← Category.assoc, ← L₁.map_comp, h1, L₁.map_comp, Category.assoc, Category.assoc,
          Category.assoc, ← Category.assoc (L₁.map (V.map (U.map f))), h2, Category.assoc,
          ← G.map_comp, h3, G.map_comp] }
  let θ : 𝟭 D₁ ⟶ Lε ⋙ G :=
    Localization.liftNatTrans L₁ W₁ L₁ (L₁ ⋙ Lε ⋙ G) (𝟭 D₁) (Lε ⋙ G) θ₀
  have hθ : ∀ A, θ.app (L₁.obj A) = θ₀.app A := by
    intro A
    have := Localization.liftNatTrans_app L₁ W₁ L₁ (L₁ ⋙ Lε ⋙ G) (𝟭 D₁) (Lε ⋙ G) θ₀ A
    refine this.trans ?_
    refine (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨{ app := fun d => θ.app (Rε.obj d) ≫ G.map (adj.counit.app d)
            naturality := ?_ }, fun B => ?_⟩
  · intro d d' f
    have h1 := θ.naturality (Rε.map f)
    have h2 := adj.counit.naturality f
    dsimp at h1 h2 ⊢
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, h2]
  · have h1 := θ.naturality ((mate adj₀ e adj).app B)
    have h2 := mate_symm adj₀ e adj B
    have h3 := β.naturality (adj₀.counit.app B)
    have h4 := adj₀.right_triangle_components B
    dsimp at h1 h3 ⊢
    rw [← Category.assoc, h1, Category.assoc, ← G.map_comp, h2, hθ]
    dsimp [θ₀]
    rw [Category.assoc, Category.assoc, ← G.map_comp, Iso.inv_hom_id_app_assoc, ← h3,
      ← Category.assoc, ← L₁.map_comp, h4, L₁.map_id, Category.id_comp]

/-- Uniqueness half of the universal property. -/
lemma desc_unique (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁] (G : D₂ ⥤ D₁)
    (γ γ' : Rε ⟶ G) (h : ∀ B, (mate adj₀ e adj).app B ≫ γ.app (L₂.obj B) =
      (mate adj₀ e adj).app B ≫ γ'.app (L₂.obj B)) : γ = γ' := by
  let θ : (Rε ⟶ G) → (𝟭 D₁ ⟶ Lε ⋙ G) := fun γ => adj.unit ≫ Functor.whiskerLeft Lε γ
  have h1 : θ γ = θ γ' := by
    refine Localization.natTrans_ext L₁ W₁ (fun A => ?_)
    change adj.unit.app (L₁.obj A) ≫ γ.app _ = adj.unit.app (L₁.obj A) ≫ γ'.app _
    have h2 := congrArg (fun z => L₁.map (adj₀.unit.app A) ≫ z) (h (U.obj A))
    rw [← Category.assoc, ← Category.assoc, unit_mate, Category.assoc, Category.assoc] at h2
    have n1 := γ.naturality (e.hom.app A)
    have n2 := γ'.naturality (e.hom.app A)
    dsimp at n1 n2 h2
    rw [n1, n2, ← Category.assoc, ← Category.assoc] at h2
    exact (cancel_mono (G.map (e.hom.app A))).1 h2
  ext d
  have key : ∀ γ : Rε ⟶ G, γ.app d = (θ γ).app (Rε.obj d) ≫ G.map (adj.counit.app d) := by
    intro γ
    have n := γ.naturality (adj.counit.app d)
    have t := adj.right_triangle_components d
    dsimp at n
    change _ = (adj.unit.app (Rε.obj d) ≫ γ.app _) ≫ G.map (adj.counit.app d)
    rw [Category.assoc, ← n, ← Category.assoc, t]
    exact (Category.id_comp _).symm
  rw [key γ, key γ', h1]

/-- A right adjoint of the functor induced by `U` on localizations is the total right derived
functor of `V`. -/
lemma isRightDerived (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
    (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂] :
    Rε.IsRightDerivedFunctor (mate adj₀ e adj) W₂ := by
  refine ⟨⟨⟨IsInitial.ofUniqueHom (fun E => StructuredArrow.homMk
    (desc_exists adj₀ e adj W₁ E.right E.hom).choose ?_) (fun E m => ?_)⟩⟩⟩
  · ext B
    exact (desc_exists adj₀ e adj W₁ E.right E.hom).choose_spec B
  · apply StructuredArrow.hom_ext
    refine desc_unique adj₀ e adj W₁ E.right _ _ (fun B => ?_)
    refine Eq.trans ?_ ((desc_exists adj₀ e adj W₁ E.right E.hom).choose_spec B).symm
    exact NatTrans.congr_app (StructuredArrow.w m) B

end Derived

section Pointwise
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H]

lemma arrow_unique (L : C ⥤ D) (Y : C)
    (h : ∀ B : C, Function.Bijective (fun g : B ⟶ Y => L.map g))
    {g : CostructuredArrow L (L.obj Y)} (m m' : g ⟶ CostructuredArrow.mk (𝟙 (L.obj Y))) :
    m = m' := by
  apply CostructuredArrow.hom_ext
  apply (h g.left).1
  have h1 : L.map m.left ≫ 𝟙 _ = g.hom := CostructuredArrow.w m
  have h2 : L.map m'.left ≫ 𝟙 _ = g.hom := CostructuredArrow.w m'
  rw [Category.comp_id] at h1 h2
  exact h1.trans h2.symm

/-- If maps into `Y` are unchanged by `L`, then `(Y, 𝟙)` is terminal in `L ↓ L Y`. -/
noncomputable def terminalArrow (L : C ⥤ D) (Y : C)
    (h : ∀ B : C, Function.Bijective (fun g : B ⟶ Y => L.map g)) :
    IsTerminal (CostructuredArrow.mk (𝟙 (L.obj Y))) :=
  IsTerminal.ofUniqueHom
    (fun g => CostructuredArrow.homMk ((h g.left).2 g.hom).choose (by
      have := ((h g.left).2 g.hom).choose_spec
      dsimp at this ⊢
      rw [this, Category.comp_id]))
    (fun g m => arrow_unique L Y h _ _)

lemma hasPointwise (L : C ⥤ D) (F : C ⥤ H) (Y : C)
    (h : ∀ B : C, Function.Bijective (fun g : B ⟶ Y => L.map g)) :
    L.HasPointwiseLeftKanExtensionAt F (L.obj Y) := by
  exact HasColimit.mk ⟨_, colimitOfDiagramTerminal (terminalArrow L Y h) _⟩

lemma isIso_of_pointwise {L : C ⥤ D} {F : C ⥤ H} (Y : C)
    (h : ∀ B : C, Function.Bijective (fun g : B ⟶ Y => L.map g))
    (R : D ⥤ H) (α : F ⟶ L ⋙ R)
    (hR : (Functor.LeftExtension.mk R α).IsPointwiseLeftKanExtensionAt (L.obj Y)) :
    IsIso (α.app Y) := by
  have h1 := IsColimit.isIso_ι_app_of_isTerminal hR _ (terminalArrow L Y h)
  have h2 : ((Functor.LeftExtension.mk R α).coconeAt (L.obj Y)).ι.app
      (CostructuredArrow.mk (𝟙 (L.obj Y))) = α.app Y := by
    change α.app Y ≫ R.map (𝟙 _) = _
    rw [R.map_id]
    exact Category.comp_id _
  rw [← h2]
  exact h1

end Pointwise

section Final
variable (k : Type u) [Field k]

/-- Maps into `ε^* X` are unchanged in the etale homotopy category. -/
lemma upper_bij (hE : (⊤ : ObjectProperty
      (GrothendieckTopology.Point.{u + 1} (etaleTop k))).IsConservativeFamilyOfPoints)
    (X : Sm k) (B : SSh (etaleTop k)) :
    Function.Bijective (fun g : B ⟶ (sEpsUpper k).obj (rep (nisTop k) X) =>
      (toHo (etaleTop k)).map g) :=
  bij_of_local (localWE (etaleTop k)) _ _
    (fun _ _ f hf => local_of_iso (upperConst k _) f (local_const hE _ f hf)) _

lemma cohIso {A B : Ho (nisTop k)} (f : A ⟶ B) (h : IsIso f) :
    InducesCohomologyIso.{u, v₁, u₁} f := by
  constructor
  · exact fun _ _ _ E => precomp_bij _ E
  · intro SH _ _ S E
    let p := Preadditive.leftComp E (S.map f)
    have hb : Function.Bijective p := precomp_bij _ E
    exact ⟨AddEquiv.ofBijective p hb, fun _ => rfl⟩

end Final

/-- The full statement, proved. -/
theorem main_proved : type_of% @OMA.S_mo_391151.main.{u, v₁, u₁} := by
  intro k _
  have hN := conservative (nisTop k) (fun _ _ => True) (fun K _ _ => nis_lift K) nis_cov
  have hE := conservative (etaleTop k) (fun K _ => IsSepClosed K) (fun K _ => et_lift K) et_cov
  have hsh : ∀ X : Sm k, Presheaf.IsSheaf (etaleTop k) (uliftYoneda.{u + 1}.obj X) ∧
      Presheaf.IsSheaf (nisTop k) (uliftYoneda.{u + 1}.obj X) := fun X =>
    ⟨isSheaf_et X, (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _ (nis_le k)
      ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_et X)))⟩
  have hunit : ∀ X : Sm k, IsIso (unitMap k (rep (nisTop k) X)) := fun X =>
    isIso_unitMap k X (isIso_unit k X (hsh X).1 (hsh X).2)
  refine ⟨hsh, inverts k, fun X => ⟨hunit X, ?_⟩, fun X => ⟨?_, ?_, ?_, fun Rε α hα => ?_⟩,
    fun Lε e Rε adj => ⟨isRightDerived (sAdj k) e adj (localWE (nisTop k)) (localWE (etaleTop k)),
      fun X => ?_⟩⟩
  · have := hunit X
    exact cohIso k _ inferInstance
  · let t := terminalArrow _ _ (upper_bij k hE X)
    exact ⟨_, ⟨colimitOfDiagramTerminal t (valueDiagram X)⟩⟩
  · intro c hc
    have := hunit X
    let t := terminalArrow _ _ (upper_bij k hE X)
    have he := IsColimit.isIso_ι_app_of_isTerminal hc _ t
    have hi : IsIso (valueMap c) := by
      unfold valueMap
      apply +allowSynthFailures IsIso.comp_isIso
      exact he
    exact ⟨hi, cohIso k _ hi⟩
  · exact ⟨hasPointwise _ _ _ (upper_bij k hE X)⟩
  · have h1 := isIso_of_pointwise _ (upper_bij k hE X) Rε α hα
    have h2 := hunit X
    have h3 : IsIso ((toHo (nisTop k)).map (unitMap k (rep (nisTop k) X)) ≫
        α.app ((sEpsUpper k).obj (rep (nisTop k) X))) := IsIso.comp_isIso
    exact ⟨h3, cohIso k _ h3⟩
  · have h1 := derived_unit k hN hE Lε e Rε adj X (hunit X)
    exact ⟨h1, cohIso k _ h1⟩

end OMA.S_mo_391151

theorem OMA.solution : type_of% @OMA.S_mo_391151.main := by
  exact OMA.S_mo_391151.main_proved
