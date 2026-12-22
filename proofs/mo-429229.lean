import OMAStatements.S_mo_429229

/-!
# Proof of MathOverflow 429229: `StableCat` is not a subtractive Waldhausen category

We prove the main theorem for mo-429229 from first principles:
1. Equivalences are both cofibrations and fibrations (via adjointification using faithfulness);
   cofibrations and fibrations are closed under composition.
2. Direct sums `ProdCat A B` yield subtraction sequences `A → A ⊕ B ← B`.
3. Every subtraction sequence `A --i--> B <--j-- C` realizes `jL` as the categorical cofiber of `i`
   and `iR` as the categorical cofiber of `j`.
4. In `ArrowCat D`, `arrowI2 D` is a cofibration, `arrowJ1 D` is a fibration, `arrowDiag D` is a
   cofibration, and `(arrowI2 D, arrowJ1 D)` is a subtraction sequence whose 2-categorical pullbacks
   along `arrowDiag D` are both equivalent to `ZeroCat`.
5. Whenever `HasNonzeroObj D`, neither base change of subtraction sequences nor complement
   functoriality holds along `arrowDiag D`.
6. `GradedF2Vec` has a nonzero object, yielding `¬ SatisfiesSubSeqBaseChange` and
   `¬ SatisfiesCofibPullbackComplement`.
-/

namespace OMA.S_mo_429229

/-! ## Section 1: Basic Categorical Lemmas (`CatIso`, `NatIso`, Zero Morphisms, Adjunctions) -/

private def catIsoRefl (C : StableCat) (X : C.Ob) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  inv_hom := C.id_comp _
  hom_inv := C.id_comp _

private def catIsoSymm {C : StableCat} {X Y : C.Ob} (e : CatIso C X Y) : CatIso C Y X where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

private def catIsoTrans {C : StableCat} {X Y Z : C.Ob} (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) :
    CatIso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.inv e₂.inv e₂.hom, e₂.inv_hom, C.comp_id, e₁.inv_hom]
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.hom e₁.hom e₁.inv, e₁.hom_inv, C.comp_id, e₂.hom_inv]

private def catIsoMap {C D : StableCat} (F : ExactFunctor C D) {X Y : C.Ob} (e : CatIso C X Y) :
    CatIso D (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]

private theorem natIso_inv_nat {C D : StableCat} {F G : ExactFunctor C D}
    (η : NatIso F G) {X Y : C.Ob} (f : C.Hom X Y) :
    D.comp (η.app Y).inv (G.map f) = D.comp (F.map f) (η.app X).inv := by
  have h := congrArg (fun t => D.comp (η.app Y).inv (D.comp t (η.app X).inv)) (η.naturality f)
  rw [D.comp_assoc, D.comp_assoc, (η.app Y).inv_hom, D.id_comp,
      ← D.comp_assoc (G.map f), (η.app X).hom_inv, D.comp_id] at h
  exact h.symm

private def natIsoSymm {C D : StableCat} {F G : ExactFunctor C D} (η : NatIso F G) :
    NatIso G F where
  app := fun X => catIsoSymm (η.app X)
  naturality := fun f => natIso_inv_nat η f

private def natIsoTrans {C D : StableCat} {F G H : ExactFunctor C D}
    (η₁ : NatIso F G) (η₂ : NatIso G H) : NatIso F H where
  app := fun X => catIsoTrans (η₁.app X) (η₂.app X)
  naturality := fun f => by
    dsimp only [catIsoTrans]
    rw [← D.comp_assoc, η₁.naturality, D.comp_assoc, η₂.naturality, ← D.comp_assoc]

private theorem zeroMor_comp {C : StableCat} {X Y Z : C.Ob} (g : C.Hom Y Z) :
    C.comp g (C.zeroMor X Y) = C.zeroMor X Z := by
  dsimp only [StableCat.zeroMor]
  rw [C.comp_assoc, C.fromZero_unique (C.comp g (C.fromZero Y))]

private theorem comp_zeroMor {C : StableCat} {X Y Z : C.Ob} (f : C.Hom X Y) :
    C.comp (C.zeroMor Y Z) f = C.zeroMor X Z := by
  dsimp only [StableCat.zeroMor]
  rw [← C.comp_assoc, C.toZero_unique (C.comp (C.toZero Y) f)]

private theorem exactFunctor_map_zeroMor {C D : StableCat} (F : ExactFunctor C D) (X Y : C.Ob) :
    F.map (C.zeroMor X Y) = D.zeroMor (F.obj X) (F.obj Y) := by
  dsimp only [StableCat.zeroMor]
  rw [F.map_comp]
  have h1 : D.comp (F.map (C.fromZero Y)) F.presZero.inv = D.fromZero (F.obj Y) :=
    D.fromZero_unique _
  have h2 : D.comp F.presZero.hom (F.map (C.toZero X)) = D.toZero (F.obj X) :=
    D.toZero_unique _
  rw [← h1, ← h2, ← D.comp_assoc, D.comp_assoc F.presZero.inv, F.presZero.inv_hom, D.id_comp]

private def zeroIso_of_id_eq_zero {C : StableCat} {X : C.Ob}
    (h : C.id X = C.zeroMor X X) : CatIso C X C.zero where
  hom := C.toZero X
  inv := C.fromZero X
  inv_hom := h.symm
  hom_inv := by rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.id C.zero)]

private theorem id_eq_zero_of_iso_zero {C : StableCat} {X : C.Ob} (e : CatIso C X C.zero) :
    C.id X = C.zeroMor X X := by
  have h1 : e.hom = C.toZero X := C.toZero_unique _
  have h2 : e.inv = C.fromZero X := C.fromZero_unique _
  rw [← e.inv_hom, h1, h2]
  rfl

private theorem exact_iso_catIso {C : StableCat}
    {A B E A' B' E' : C.Ob}
    {f : C.Hom A B} {g : C.Hom B E} {f' : C.Hom A' B'} {g' : C.Hom B' E'}
    (α : CatIso C A A') (β : CatIso C B B') (γ : CatIso C E E')
    (hc1 : C.comp β.hom f = C.comp f' α.hom)
    (hc2 : C.comp γ.hom g = C.comp g' β.hom)
    (hex : C.ExactSeq f g) : C.ExactSeq f' g' :=
  C.exact_iso α.hom α.inv β.hom β.inv γ.hom γ.inv
    α.inv_hom α.hom_inv β.inv_hom β.hom_inv γ.inv_hom γ.hom_inv hc1 hc2 hex

/-! ## Section 2: Equivalences, Cofibrations, Fibrations, and Composition -/

private theorem faithful_of_comp_iso_id {A B : StableCat}
    (F : ExactFunctor A B) (G : ExactFunctor B A)
    (η : NatIso (ExactFunctor.comp G F) (ExactFunctor.id A)) :
    ∀ {X Y : A.Ob} (f₁ f₂ : A.Hom X Y), F.map f₁ = F.map f₂ → f₁ = f₂ := by
  intro X Y f₁ f₂ hf
  let ηXh : A.Hom (G.obj (F.obj X)) X := (η.app X).hom
  let ηXi : A.Hom X (G.obj (F.obj X)) := (η.app X).inv
  let ηYh : A.Hom (G.obj (F.obj Y)) Y := (η.app Y).hom
  have hη_hi : A.comp ηXh ηXi = A.id X := (η.app X).hom_inv
  have h1 : A.comp ηYh (G.map (F.map f₁)) = A.comp f₁ ηXh := η.naturality f₁
  have h2 : A.comp ηYh (G.map (F.map f₂)) = A.comp f₂ ηXh := η.naturality f₂
  rw [hf] at h1
  have h3 : A.comp f₁ ηXh = A.comp f₂ ηXh := h1.symm.trans h2
  have h4 := congrArg (fun t => A.comp t ηXi) h3
  rw [← A.comp_assoc, ← A.comp_assoc, hη_hi, A.comp_id, A.comp_id] at h4
  exact h4

private theorem equiv_isFullyFaithful {A B : StableCat} (F : ExactFunctor A B)
    (hF : IsEquiv F) : IsFullyFaithful F := by
  rcases hF with ⟨G, ⟨η⟩, ⟨ε⟩⟩
  intro X Y
  refine ⟨fun f₁ f₂ h => faithful_of_comp_iso_id F G η f₁ f₂ h, fun g => ?_⟩
  let ηXh : A.Hom (G.obj (F.obj X)) X := (η.app X).hom
  let ηXi : A.Hom X (G.obj (F.obj X)) := (η.app X).inv
  let ηYh : A.Hom (G.obj (F.obj Y)) Y := (η.app Y).hom
  let ηYi : A.Hom Y (G.obj (F.obj Y)) := (η.app Y).inv
  have hX_ih : A.comp ηXi ηXh = A.id (G.obj (F.obj X)) := (η.app X).inv_hom
  have hY_ih : A.comp ηYi ηYh = A.id (G.obj (F.obj Y)) := (η.app Y).inv_hom
  refine ⟨A.comp ηYh (A.comp (G.map g) ηXi), ?_⟩
  apply faithful_of_comp_iso_id G F ε
  have hnat : A.comp ηYh (G.map (F.map (A.comp ηYh (A.comp (G.map g) ηXi)))) =
      A.comp (A.comp ηYh (A.comp (G.map g) ηXi)) ηXh :=
    η.naturality (A.comp ηYh (A.comp (G.map g) ηXi))
  have h3 : A.comp ηYi (A.comp ηYh (G.map (F.map (A.comp ηYh (A.comp (G.map g) ηXi))))) =
      A.comp ηYi (A.comp (A.comp ηYh (A.comp (G.map g) ηXi)) ηXh) := congrArg (A.comp ηYi) hnat
  rw [A.comp_assoc ηYi, hY_ih, A.id_comp] at h3
  have h4 : A.comp ηYi (A.comp (A.comp ηYh (A.comp (G.map g) ηXi)) ηXh) = G.map g := by
    rw [← A.comp_assoc ηYh, ← A.comp_assoc (G.map g), hX_ih, A.comp_id, A.comp_assoc, hY_ih, A.id_comp]
  exact h3.trans h4

private theorem natIso_id_coherent {A B : StableCat}
    (F : ExactFunctor A B) (G : ExactFunctor B A)
    (η : NatIso (ExactFunctor.comp G F) (ExactFunctor.id A)) (X : A.Ob) :
    G.map (F.map (η.app X).hom) = (η.app (G.obj (F.obj X))).hom := by
  let ηXh : A.Hom (G.obj (F.obj X)) X := (η.app X).hom
  let ηXi : A.Hom X (G.obj (F.obj X)) := (η.app X).inv
  let ηGFh : A.Hom (G.obj (F.obj (G.obj (F.obj X)))) (G.obj (F.obj X)) :=
    (η.app (G.obj (F.obj X))).hom
  have hX_ih : A.comp ηXi ηXh = A.id (G.obj (F.obj X)) := (η.app X).inv_hom
  have h : A.comp ηXh (G.map (F.map ηXh)) = A.comp ηXh ηGFh := η.naturality ηXh
  have h1 := congrArg (A.comp ηXi) h
  rw [A.comp_assoc, A.comp_assoc, hX_ih, A.id_comp, A.id_comp] at h1
  exact h1

private def equiv_adjunction {A B : StableCat}
    (F : ExactFunctor A B) (G : ExactFunctor B A)
    (η : NatIso (ExactFunctor.comp G F) (ExactFunctor.id A))
    (ε : NatIso (ExactFunctor.comp F G) (ExactFunctor.id B)) :
    Adjunction F G := by
  let ηh : ∀ X : A.Ob, A.Hom (G.obj (F.obj X)) X := fun X => (η.app X).hom
  let ηi : ∀ X : A.Ob, A.Hom X (G.obj (F.obj X)) := fun X => (η.app X).inv
  let εh : ∀ Y : B.Ob, B.Hom (F.obj (G.obj Y)) Y := fun Y => (ε.app Y).hom
  let εi : ∀ Y : B.Ob, B.Hom Y (F.obj (G.obj Y)) := fun Y => (ε.app Y).inv
  let counit' : ∀ Y : B.Ob, B.Hom (F.obj (G.obj Y)) Y :=
    fun Y => B.comp (εh Y) (B.comp (F.map (ηh (G.obj Y))) (εi (F.obj (G.obj Y))))
  have hGcounit : ∀ Y : B.Ob, G.map (counit' Y) = ηh (G.obj Y) := fun Y => by
    apply faithful_of_comp_iso_id F G η
    have hε_ih : ∀ Z : B.Ob, B.comp (εi Z) (εh Z) = B.id (F.obj (G.obj Z)) :=
      fun Z => (ε.app Z).inv_hom
    have hnat : B.comp (εh Y) (F.map (G.map (counit' Y))) =
        B.comp (counit' Y) (εh (F.obj (G.obj Y))) := ε.naturality (counit' Y)
    have h1 : B.comp (εh Y) (F.map (G.map (counit' Y))) =
        B.comp (εh Y) (F.map (ηh (G.obj Y))) := by
      rw [hnat]
      dsimp only [counit']
      rw [← B.comp_assoc, ← B.comp_assoc, hε_ih (F.obj (G.obj Y)), B.comp_id]
    have h2 := congrArg (B.comp (εi Y)) h1
    rw [B.comp_assoc, B.comp_assoc, hε_ih Y, B.id_comp, B.id_comp] at h2
    exact h2
  exact {
    unit := ηi
    counit := counit'
    unit_nat := fun f => (natIso_inv_nat η f).symm
    counit_nat := fun {Y Y'} g => by
      apply faithful_of_comp_iso_id G F ε
      rw [G.map_comp, hGcounit Y, G.map_comp, hGcounit Y']
      have h : A.comp (ηh (G.obj Y')) (G.map (F.map (G.map g))) = A.comp (G.map g) (ηh (G.obj Y)) :=
        η.naturality (G.map g)
      exact h.symm
    triangle_left := fun X => by
      apply faithful_of_comp_iso_id G F ε
      rw [G.map_comp, G.map_id, hGcounit (F.obj X)]
      have hcoh : G.map (F.map (ηh X)) = ηh (G.obj (F.obj X)) :=
        natIso_id_coherent F G η X
      rw [← hcoh]
      have hinv : A.comp (ηh X) (ηi X) = A.id X := (η.app X).hom_inv
      rw [← G.map_comp, ← F.map_comp, hinv, F.map_id, G.map_id]
    triangle_right := fun Y => by
      rw [hGcounit Y]
      exact (η.app (G.obj Y)).hom_inv
  }

private theorem equiv_isCofibration_and_isFibration {A B : StableCat}
    (F : ExactFunctor A B) (hF : IsEquiv F) :
    IsCofibration F ∧ IsFibration F := by
  have hFF := equiv_isFullyFaithful F hF
  rcases hF with ⟨G, ⟨η⟩, ⟨ε⟩⟩
  exact ⟨⟨hFF, ⟨G, ⟨equiv_adjunction F G η ε⟩⟩⟩,
         ⟨hFF, ⟨G, ⟨equiv_adjunction G F ε η⟩⟩⟩⟩

private theorem isFullyFaithful_comp {A B C : StableCat}
    {F : ExactFunctor A B} {G : ExactFunctor B C}
    (hF : IsFullyFaithful F) (hG : IsFullyFaithful G) :
    IsFullyFaithful (ExactFunctor.comp G F) := by
  intro X Y
  constructor
  · intro f₁ f₂ h
    exact (hF X Y).1 f₁ f₂ ((hG (F.obj X) (F.obj Y)).1 _ _ h)
  · intro h
    rcases (hG (F.obj X) (F.obj Y)).2 h with ⟨g, hg⟩
    rcases (hF X Y).2 g with ⟨f, hf⟩
    exact ⟨f, by dsimp only [ExactFunctor.comp]; rw [hf, hg]⟩

private def adjunctionComp {A B C : StableCat}
    {L₁ : ExactFunctor A B} {R₁ : ExactFunctor B A}
    {L₂ : ExactFunctor B C} {R₂ : ExactFunctor C B}
    (adj₁ : Adjunction L₁ R₁) (adj₂ : Adjunction L₂ R₂) :
    Adjunction (ExactFunctor.comp L₂ L₁) (ExactFunctor.comp R₁ R₂) where
  unit := fun X => A.comp (R₁.map (adj₂.unit (L₁.obj X))) (adj₁.unit X)
  counit := fun Z => C.comp (adj₂.counit Z) (L₂.map (adj₁.counit (R₂.obj Z)))
  unit_nat := fun f => by
    dsimp only [ExactFunctor.comp]
    rw [A.comp_assoc, ← R₁.map_comp, adj₂.unit_nat (L₁.map f), R₁.map_comp,
        ← A.comp_assoc, adj₁.unit_nat f, A.comp_assoc]
  counit_nat := fun g => by
    dsimp only [ExactFunctor.comp]
    rw [C.comp_assoc, adj₂.counit_nat g, ← C.comp_assoc, ← L₂.map_comp,
        adj₁.counit_nat (R₂.map g), L₂.map_comp, C.comp_assoc]
  triangle_left := fun X => by
    dsimp only [ExactFunctor.comp]
    rw [L₁.map_comp, L₂.map_comp, C.comp_assoc,
        ← C.comp_assoc (adj₂.counit _), ← L₂.map_comp,
        ← adj₁.counit_nat (adj₂.unit (L₁.obj X)), L₂.map_comp,
        C.comp_assoc, adj₂.triangle_left (L₁.obj X), C.id_comp,
        ← L₂.map_comp, adj₁.triangle_left X, L₂.map_id]
  triangle_right := fun Z => by
    dsimp only [ExactFunctor.comp]
    rw [R₂.map_comp, R₁.map_comp, A.comp_assoc,
        ← A.comp_assoc (R₁.map (R₂.map (adj₂.counit Z))),
        ← R₁.map_comp, adj₂.unit_nat (adj₁.counit (R₂.obj Z)), R₁.map_comp,
        A.comp_assoc, ← R₁.map_comp, adj₂.triangle_right Z, R₁.map_id, A.id_comp,
        adj₁.triangle_right (R₂.obj Z)]

private theorem isCofibration_comp {A B C : StableCat}
    {F : ExactFunctor A B} {G : ExactFunctor B C}
    (hF : IsCofibration F) (hG : IsCofibration G) :
    IsCofibration (ExactFunctor.comp G F) := by
  rcases hF with ⟨hFff, ⟨RF, ⟨adjF⟩⟩⟩
  rcases hG with ⟨hGff, ⟨RG, ⟨adjG⟩⟩⟩
  exact ⟨isFullyFaithful_comp hFff hGff, ⟨ExactFunctor.comp RF RG, ⟨adjunctionComp adjF adjG⟩⟩⟩

private theorem isFibration_comp {A B C : StableCat}
    {F : ExactFunctor A B} {G : ExactFunctor B C}
    (hF : IsFibration F) (hG : IsFibration G) :
    IsFibration (ExactFunctor.comp G F) := by
  rcases hF with ⟨hFff, ⟨LF, ⟨adjF⟩⟩⟩
  rcases hG with ⟨hGff, ⟨LG, ⟨adjG⟩⟩⟩
  exact ⟨isFullyFaithful_comp hFff hGff, ⟨ExactFunctor.comp LF LG, ⟨adjunctionComp adjG adjF⟩⟩⟩

/-! ## Section 3: Direct Sums `ProdCat A B` Form Subtraction Sequences -/

private def prodFst (A B : StableCat) : ExactFunctor (ProdCat A B) A where
  obj := fun X => X.1
  map := fun f => f.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := catIsoRefl A A.zero
  presShift := fun X => catIsoRefl A (A.shift X.1)
  presShift_nat := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [A.id_comp, A.comp_id]
  presUnshift := fun X => catIsoRefl A (A.unshift X.1)
  presUnshift_nat := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [A.id_comp, A.comp_id]
  presSU := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [A.shiftMap_id, A.id_comp, A.comp_id]
  presUS := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [A.unshiftMap_id, A.id_comp, A.comp_id]
  map_exact := fun h => h.1

private def prodSnd (A B : StableCat) : ExactFunctor (ProdCat A B) B where
  obj := fun X => X.2
  map := fun f => f.2
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := catIsoRefl B B.zero
  presShift := fun X => catIsoRefl B (B.shift X.2)
  presShift_nat := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [B.id_comp, B.comp_id]
  presUnshift := fun X => catIsoRefl B (B.unshift X.2)
  presUnshift_nat := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [B.id_comp, B.comp_id]
  presSU := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [B.shiftMap_id, B.id_comp, B.comp_id]
  presUS := fun _ => by dsimp only [ProdCat, catIsoRefl]; rw [B.unshiftMap_id, B.id_comp, B.comp_id]
  map_exact := fun h => h.2

private theorem prod_isSubtractionSeq (A B : StableCat) :
    IsSubtractionSeq (prodInl A B) (prodInr A B) := by
  refine ⟨?_, ?_, prodFst A B, prodSnd A B, ?_, ?_, ?_, ?_⟩
  · intro X Y
    refine ⟨fun f₁ f₂ h => congrArg Prod.fst h, fun g => ⟨g.1, ?_⟩⟩
    exact Prod.ext rfl (by dsimp only [ProdCat, prodInl]; rw [B.toZero_unique g.2, B.toZero_unique (B.id B.zero)]; rfl)
  · intro X Y
    refine ⟨fun f₁ f₂ h => congrArg Prod.snd h, fun g => ⟨g.2, ?_⟩⟩
    exact Prod.ext (by dsimp only [ProdCat, prodInr]; rw [A.toZero_unique g.1, A.toZero_unique (A.id A.zero)]; rfl) rfl
  · exact {
      unit := fun a => A.id a
      counit := fun X => (A.id X.1, B.fromZero X.2)
      unit_nat := fun f => by dsimp only [prodInl, prodFst]; rw [A.id_comp, A.comp_id]
      counit_nat := fun g => Prod.ext (by dsimp only [ProdCat, prodInl, prodFst]; rw [A.comp_id, A.id_comp])
        (by dsimp only [ProdCat, prodInl, prodFst]; rw [B.comp_id, B.fromZero_unique (B.comp _ _)])
      triangle_left := fun a => Prod.ext (A.id_comp _)
        (by dsimp only [ProdCat, prodInl, prodFst]; rw [B.comp_id, B.fromZero_unique (B.id B.zero)])
      triangle_right := fun X => A.id_comp _ }
  · exact {
      unit := fun X => (A.toZero X.1, B.id X.2)
      counit := fun b => B.id b
      unit_nat := fun g => Prod.ext
        (by dsimp only [ProdCat, prodInr, prodSnd]; rw [A.id_comp, A.toZero_unique (A.comp _ _)])
        (by dsimp only [ProdCat, prodInr, prodSnd]; rw [B.id_comp, B.comp_id])
      counit_nat := fun f => by dsimp only [prodInr, prodSnd]; rw [B.comp_id, B.id_comp]
      triangle_left := fun X => B.id_comp _
      triangle_right := fun b => Prod.ext
        (by dsimp only [ProdCat, prodInr, prodSnd]; rw [A.id_comp, A.toZero_unique (A.id A.zero)])
        (B.id_comp _) }
  · intro a b f
    exact Prod.ext
      (by dsimp only [StableCat.zeroMor, ProdCat, prodInl, prodInr]; rw [A.toZero_unique f.1, A.toZero_unique (A.comp _ _)]; rfl)
      (by dsimp only [StableCat.zeroMor, ProdCat, prodInl, prodInr]; rw [B.fromZero_unique f.2, B.fromZero_unique (B.comp _ _)]; rfl)
  · intro X
    exact ⟨A.exact_id_zero X.1, B.exact_zero_id X.2⟩

/-! ## Section 4: Universal Cofiber Property of Subtraction Sequences -/

private noncomputable def adj_ff_left_unit_iso {A B : StableCat}
    {i : ExactFunctor A B} {iR : ExactFunctor B A}
    (hi : IsFullyFaithful i) (adj : Adjunction i iR) :
    NatIso (ExactFunctor.id A) (ExactFunctor.comp iR i) := by
  let invOf : ∀ a : A.Ob, A.Hom (iR.obj (i.obj a)) a := fun a =>
    Classical.choose ((hi (iR.obj (i.obj a)) a).2 (adj.counit (i.obj a)))
  have hinv_spec : ∀ a : A.Ob, i.map (invOf a) = adj.counit (i.obj a) := fun a =>
    Classical.choose_spec ((hi (iR.obj (i.obj a)) a).2 (adj.counit (i.obj a)))
  refine {
    app := fun a => {
      hom := adj.unit a
      inv := invOf a
      inv_hom := by
        dsimp only [ExactFunctor.id, ExactFunctor.comp]
        apply (hi a a).1
        rw [i.map_comp, hinv_spec a, adj.triangle_left a, i.map_id]
      hom_inv := by
        dsimp only [ExactFunctor.id, ExactFunctor.comp]
        have h1 : A.comp (adj.unit a) (invOf a) =
            A.comp (iR.map (i.map (invOf a))) (adj.unit (iR.obj (i.obj a))) :=
          (adj.unit_nat (invOf a)).symm
        rw [h1, hinv_spec a, adj.triangle_right (i.obj a)]
    }
    naturality := fun f => (adj.unit_nat f).symm
  }

private noncomputable def adj_ff_right_counit_iso {C B : StableCat}
    {jL : ExactFunctor B C} {j : ExactFunctor C B}
    (hj : IsFullyFaithful j) (adj : Adjunction jL j) :
    NatIso (ExactFunctor.comp jL j) (ExactFunctor.id C) := by
  let invOf : ∀ c : C.Ob, C.Hom c (jL.obj (j.obj c)) := fun c =>
    Classical.choose ((hj c (jL.obj (j.obj c))).2 (adj.unit (j.obj c)))
  have hinv_spec : ∀ c : C.Ob, j.map (invOf c) = adj.unit (j.obj c) := fun c =>
    Classical.choose_spec ((hj c (jL.obj (j.obj c))).2 (adj.unit (j.obj c)))
  refine {
    app := fun c => {
      hom := adj.counit c
      inv := invOf c
      inv_hom := by
        dsimp only [ExactFunctor.id, ExactFunctor.comp]
        have h1 : C.comp (invOf c) (adj.counit c) =
            C.comp (adj.counit (jL.obj (j.obj c))) (jL.map (j.map (invOf c))) :=
          adj.counit_nat (invOf c)
        rw [h1, hinv_spec c, adj.triangle_left (j.obj c)]
      hom_inv := by
        dsimp only [ExactFunctor.id, ExactFunctor.comp]
        apply (hj c c).1
        rw [j.map_comp, hinv_spec c, adj.triangle_right c, j.map_id]
    }
    naturality := fun f => (adj.counit_nat f).symm
  }

private theorem subSeq_cofibers {A B C : StableCat}
    {i : ExactFunctor A B} {j : ExactFunctor C B}
    (hsub : IsSubtractionSeq i j) :
    ∃ (iR : ExactFunctor B A) (jL : ExactFunctor B C),
      Nonempty (Adjunction i iR) ∧ Nonempty (Adjunction jL j) ∧
      IsCofiberOf i jL ∧ IsCofiberOf j iR := by
  rcases hsub with ⟨hiFF, hjFF, iR, jL, adjI, adjJ, horth, hexact⟩
  refine ⟨iR, jL, ⟨adjI⟩, ⟨adjJ⟩, ?_, ?_⟩
  · -- IsCofiberOf i jL
    constructor
    · -- jL ∘ i ≅ 0
      refine ⟨{
        app := fun a => by
          have hu : adjJ.unit (i.obj a) = B.zeroMor (i.obj a) (j.obj (jL.obj (i.obj a))) :=
            horth a (jL.obj (i.obj a)) (adjJ.unit (i.obj a))
          have hid : C.id (jL.obj (i.obj a)) = C.zeroMor (jL.obj (i.obj a)) (jL.obj (i.obj a)) := by
            rw [← adjJ.triangle_left (i.obj a), hu, exactFunctor_map_zeroMor jL, zeroMor_comp]
          exact zeroIso_of_id_eq_zero hid
        naturality := fun _ => by
          dsimp only [zeroFunctor]
          rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.comp _ _)]
      }⟩
    · intro E F ⟨η⟩
      constructor
      · -- Existence: G = F ∘ j
        refine ⟨ExactFunctor.comp F j, ?_⟩
        have hiso : ∀ b : B.Ob,
            ∃ v : E.Hom (F.obj (j.obj (jL.obj b))) (F.obj b),
              E.comp v (F.map (adjJ.unit b)) = E.id (F.obj b) ∧
              E.comp (F.map (adjJ.unit b)) v = E.id (F.obj (j.obj (jL.obj b))) := fun b => by
          have hexF : E.ExactSeq (F.map (adjI.counit b)) (F.map (adjJ.unit b)) :=
            F.map_exact (hexact b)
          have hη : CatIso E (F.obj (i.obj (iR.obj b))) E.zero := η.app (iR.obj b)
          have hex0 : E.ExactSeq (E.fromZero (F.obj b)) (F.map (adjJ.unit b)) :=
            exact_iso_catIso hη (catIsoRefl E (F.obj b))
              (catIsoRefl E (F.obj (j.obj (jL.obj b))))
              (by
                dsimp only [catIsoRefl]
                rw [E.id_comp]
                have h := E.fromZero_unique (E.comp (F.map (adjI.counit b)) hη.inv)
                have h1 := congrArg (fun t => E.comp t hη.hom) h
                rw [← E.comp_assoc, hη.inv_hom, E.comp_id] at h1
                exact h1)
              (by dsimp only [catIsoRefl]; rw [E.id_comp, E.comp_id])
              hexF
          exact E.exact_zero_left hex0
        refine ⟨{
          app := fun b => {
            hom := Classical.choose (hiso b)
            inv := F.map (adjJ.unit b)
            inv_hom := (Classical.choose_spec (hiso b)).2
            hom_inv := (Classical.choose_spec (hiso b)).1
          }
          naturality := fun {b₁ b₂} g => by
            dsimp only [ExactFunctor.comp]
            let v₁ := Classical.choose (hiso b₁)
            let v₂ := Classical.choose (hiso b₂)
            have hv₂l : E.comp v₂ (F.map (adjJ.unit b₂)) = E.id (F.obj b₂) :=
              (Classical.choose_spec (hiso b₂)).1
            have hv₁r : E.comp (F.map (adjJ.unit b₁)) v₁ = E.id (F.obj (j.obj (jL.obj b₁))) :=
              (Classical.choose_spec (hiso b₁)).2
            have hnat : E.comp (F.map (j.map (jL.map g))) (F.map (adjJ.unit b₁)) =
                E.comp (F.map (adjJ.unit b₂)) (F.map g) := by
              rw [← F.map_comp, ← F.map_comp, adjJ.unit_nat g]
            have h1 := congrArg (fun t => E.comp v₂ (E.comp t v₁)) hnat
            rw [← E.comp_assoc (F.map (j.map (jL.map g))), hv₁r, E.comp_id,
                E.comp_assoc v₂, E.comp_assoc v₂, hv₂l, E.id_comp] at h1
            exact h1
        }⟩
      · -- Uniqueness: G₁ ∘ jL ≅ F and G₂ ∘ jL ≅ F → G₁ ≅ G₂
        intro G₁ G₂ ⟨θ₁⟩ ⟨θ₂⟩
        have hcomp : NatIso (ExactFunctor.comp G₁ jL) (ExactFunctor.comp G₂ jL) :=
          natIsoTrans θ₁ (natIsoSymm θ₂)
        have hcounit : NatIso (ExactFunctor.comp jL j) (ExactFunctor.id C) :=
          adj_ff_right_counit_iso hjFF adjJ
        refine ⟨{
          app := fun c =>
            catIsoTrans (catIsoSymm (catIsoMap G₁ (hcounit.app c)))
              (catIsoTrans (hcomp.app (j.obj c)) (catIsoMap G₂ (hcounit.app c)))
          naturality := fun {c₁ c₂} f => by
            dsimp only [catIsoTrans, catIsoSymm, catIsoMap]
            let ch : ∀ c : C.Ob, C.Hom (jL.obj (j.obj c)) c := fun c => (hcounit.app c).hom
            let ci : ∀ c : C.Ob, C.Hom c (jL.obj (j.obj c)) := fun c => (hcounit.app c).inv
            let kh : ∀ b : B.Ob, E.Hom (G₁.obj (jL.obj b)) (G₂.obj (jL.obj b)) := fun b => (hcomp.app b).hom
            have h1 : C.comp (ci c₂) f = C.comp (jL.map (j.map f)) (ci c₁) :=
              natIso_inv_nat hcounit f
            have h2 : E.comp (kh (j.obj c₂)) (G₁.map (jL.map (j.map f))) =
                E.comp (G₂.map (jL.map (j.map f))) (kh (j.obj c₁)) :=
              hcomp.naturality (j.map f)
            have h3 : C.comp (ch c₂) (jL.map (j.map f)) = C.comp f (ch c₁) :=
              hcounit.naturality f
            change E.comp (E.comp (E.comp (G₂.map (ch c₂)) (kh (j.obj c₂))) (G₁.map (ci c₂))) (G₁.map f) =
              E.comp (G₂.map f)
                (E.comp (E.comp (G₂.map (ch c₁)) (kh (j.obj c₁))) (G₁.map (ci c₁)))
            rw [← E.comp_assoc (E.comp (G₂.map (ch c₂)) (kh (j.obj c₂))),
                ← G₁.map_comp, h1, G₁.map_comp, E.comp_assoc,
                ← E.comp_assoc (G₂.map (ch c₂)), h2,
                E.comp_assoc (G₂.map (ch c₂)),
                ← G₂.map_comp, h3, G₂.map_comp, ← E.comp_assoc, ← E.comp_assoc, E.comp_assoc (G₂.map (ch c₁))]
        }⟩
  · -- IsCofiberOf j iR
    constructor
    · -- iR ∘ j ≅ 0
      refine ⟨{
        app := fun c => by
          have hc : adjI.counit (j.obj c) = B.zeroMor (i.obj (iR.obj (j.obj c))) (j.obj c) :=
            horth (iR.obj (j.obj c)) c (adjI.counit (j.obj c))
          have hid : A.id (iR.obj (j.obj c)) = A.zeroMor (iR.obj (j.obj c)) (iR.obj (j.obj c)) := by
            rw [← adjI.triangle_right (j.obj c), hc, exactFunctor_map_zeroMor iR, comp_zeroMor]
          exact zeroIso_of_id_eq_zero hid
        naturality := fun _ => by
          dsimp only [zeroFunctor]
          rw [A.toZero_unique (A.comp _ _), A.toZero_unique (A.comp _ _)]
      }⟩
    · intro E F ⟨η⟩
      constructor
      · -- Existence: G = F ∘ i
        refine ⟨ExactFunctor.comp F i, ?_⟩
        have hiso : ∀ b : B.Ob,
            ∃ v : E.Hom (F.obj b) (F.obj (i.obj (iR.obj b))),
              E.comp v (F.map (adjI.counit b)) = E.id (F.obj (i.obj (iR.obj b))) ∧
              E.comp (F.map (adjI.counit b)) v = E.id (F.obj b) := fun b => by
          have hexF : E.ExactSeq (F.map (adjI.counit b)) (F.map (adjJ.unit b)) :=
            F.map_exact (hexact b)
          have hη : CatIso E (F.obj (j.obj (jL.obj b))) E.zero := η.app (jL.obj b)
          have hex0 : E.ExactSeq (F.map (adjI.counit b)) (E.toZero (F.obj b)) :=
            exact_iso_catIso (catIsoRefl E (F.obj (i.obj (iR.obj b))))
              (catIsoRefl E (F.obj b)) hη
              (by dsimp only [catIsoRefl]; rw [E.id_comp, E.comp_id])
              (by dsimp only [catIsoRefl]; rw [E.comp_id, E.toZero_unique (E.comp _ _)])
              hexF
          exact E.exact_zero_right hex0
        refine ⟨{
          app := fun b => {
            hom := F.map (adjI.counit b)
            inv := Classical.choose (hiso b)
            inv_hom := (Classical.choose_spec (hiso b)).1
            hom_inv := (Classical.choose_spec (hiso b)).2
          }
          naturality := fun g => by
            dsimp only [ExactFunctor.comp]
            rw [← F.map_comp, ← F.map_comp, adjI.counit_nat g]
        }⟩
      · -- Uniqueness: G₁ ∘ iR ≅ F and G₂ ∘ iR ≅ F → G₁ ≅ G₂
        intro G₁ G₂ ⟨θ₁⟩ ⟨θ₂⟩
        have hcomp : NatIso (ExactFunctor.comp G₁ iR) (ExactFunctor.comp G₂ iR) :=
          natIsoTrans θ₁ (natIsoSymm θ₂)
        have hunit : NatIso (ExactFunctor.id A) (ExactFunctor.comp iR i) :=
          adj_ff_left_unit_iso hiFF adjI
        refine ⟨{
          app := fun a =>
            catIsoTrans (catIsoMap G₁ (hunit.app a))
              (catIsoTrans (hcomp.app (i.obj a)) (catIsoSymm (catIsoMap G₂ (hunit.app a))))
          naturality := fun {a₁ a₂} f => by
            dsimp only [catIsoTrans, catIsoSymm, catIsoMap]
            let uh : ∀ a : A.Ob, A.Hom a (iR.obj (i.obj a)) := fun a => (hunit.app a).hom
            let ui : ∀ a : A.Ob, A.Hom (iR.obj (i.obj a)) a := fun a => (hunit.app a).inv
            let kh : ∀ b : B.Ob, E.Hom (G₁.obj (iR.obj b)) (G₂.obj (iR.obj b)) := fun b => (hcomp.app b).hom
            have h1 : A.comp (uh a₂) f = A.comp (iR.map (i.map f)) (uh a₁) :=
              hunit.naturality f
            have h2 : E.comp (kh (i.obj a₂)) (G₁.map (iR.map (i.map f))) =
                E.comp (G₂.map (iR.map (i.map f))) (kh (i.obj a₁)) :=
              hcomp.naturality (i.map f)
            have h3 : A.comp (ui a₂) (iR.map (i.map f)) = A.comp f (ui a₁) :=
              natIso_inv_nat hunit f
            change E.comp (E.comp (E.comp (G₂.map (ui a₂)) (kh (i.obj a₂))) (G₁.map (uh a₂))) (G₁.map f) =
              E.comp (G₂.map f)
                (E.comp (E.comp (G₂.map (ui a₁)) (kh (i.obj a₁))) (G₁.map (uh a₁)))
            rw [← E.comp_assoc (E.comp (G₂.map (ui a₂)) (kh (i.obj a₂))),
                ← G₁.map_comp, h1, G₁.map_comp, E.comp_assoc,
                ← E.comp_assoc (G₂.map (ui a₂)), h2,
                E.comp_assoc (G₂.map (ui a₂)),
                ← G₂.map_comp, h3, G₂.map_comp, ← E.comp_assoc, ← E.comp_assoc, E.comp_assoc (G₂.map (ui a₁))]
        }⟩

/-! ## Section 5: Universal Counterexample in `ArrowCat D` -/

private theorem arrowHom_eq {D : StableCat} {X Y : ArrowObj D} {f g : ArrowHom D X Y}
    (h1 : f.hsrc = g.hsrc) (h2 : f.htgt = g.htgt) : f = g := by
  cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl

private def arrowEv1 (D : StableCat) : ExactFunctor (ArrowCat D) D where
  obj := fun X => X.src
  map := fun f => f.hsrc
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := catIsoRefl D D.zero
  presShift := fun X => catIsoRefl D (D.shift X.src)
  presShift_nat := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.id_comp, D.comp_id]
  presUnshift := fun X => catIsoRefl D (D.unshift X.src)
  presUnshift_nat := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.id_comp, D.comp_id]
  presSU := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.shiftMap_id, D.id_comp, D.comp_id]
  presUS := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.unshiftMap_id, D.id_comp, D.comp_id]
  map_exact := fun h => h.1

private def arrowEv2 (D : StableCat) : ExactFunctor (ArrowCat D) D where
  obj := fun X => X.tgt
  map := fun f => f.htgt
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := catIsoRefl D D.zero
  presShift := fun X => catIsoRefl D (D.shift X.tgt)
  presShift_nat := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.id_comp, D.comp_id]
  presUnshift := fun X => catIsoRefl D (D.unshift X.tgt)
  presUnshift_nat := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.id_comp, D.comp_id]
  presSU := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.shiftMap_id, D.id_comp, D.comp_id]
  presUS := fun _ => by dsimp only [ArrowCat, catIsoRefl]; rw [D.unshiftMap_id, D.id_comp, D.comp_id]
  map_exact := fun h => h.2

private def adjArrowI2 (D : StableCat) : Adjunction (arrowI2 D) (arrowEv2 D) where
  unit := fun V => D.id V
  counit := fun X => ⟨D.fromZero X.src, D.id X.tgt, by dsimp only [ArrowCat, arrowI2, arrowEv2]; rw [D.id_comp, D.fromZero_unique (D.comp _ _)]⟩
  unit_nat := fun f => by dsimp only [arrowI2, arrowEv2]; rw [D.id_comp, D.comp_id]
  counit_nat := fun g => arrowHom_eq
    (by dsimp only [ArrowCat, arrowI2, arrowEv2]; rw [D.comp_id, D.fromZero_unique (D.comp _ _)])
    (by dsimp only [ArrowCat, arrowI2, arrowEv2]; rw [D.comp_id, D.id_comp])
  triangle_left := fun V => arrowHom_eq
    (by dsimp only [ArrowCat, arrowI2, arrowEv2]; rw [D.comp_id, D.fromZero_unique (D.id D.zero)])
    (D.id_comp _)
  triangle_right := fun X => D.id_comp _

private def adjArrowJ1 (D : StableCat) : Adjunction (arrowEv1 D) (arrowJ1 D) where
  unit := fun X => ⟨D.id X.src, D.toZero X.tgt, by dsimp only [ArrowCat, arrowJ1, arrowEv1]; rw [D.comp_id, D.toZero_unique (D.comp _ _)]⟩
  counit := fun V => D.id V
  unit_nat := fun g => arrowHom_eq
    (by dsimp only [ArrowCat, arrowEv1, arrowJ1]; rw [D.id_comp, D.comp_id])
    (by dsimp only [ArrowCat, arrowEv1, arrowJ1]; rw [D.id_comp, D.toZero_unique (D.comp _ _)])
  counit_nat := fun f => by dsimp only [arrowEv1, arrowJ1]; rw [D.comp_id, D.id_comp]
  triangle_left := fun X => D.id_comp _
  triangle_right := fun V => arrowHom_eq
    (D.id_comp _)
    (by dsimp only [ArrowCat, arrowEv1, arrowJ1]; rw [D.id_comp, D.toZero_unique (D.id D.zero)])

private def adjArrowDiag (D : StableCat) : Adjunction (arrowDiag D) (arrowEv1 D) where
  unit := fun V => D.id V
  counit := fun X => ⟨D.id X.src, X.arr, rfl⟩
  unit_nat := fun f => by dsimp only [arrowDiag, arrowEv1]; rw [D.id_comp, D.comp_id]
  counit_nat := fun g => arrowHom_eq
    (by dsimp only [ArrowCat, arrowDiag, arrowEv1]; rw [D.comp_id, D.id_comp])
    (by dsimp only [ArrowCat, arrowDiag, arrowEv1]; exact g.comm.symm)
  triangle_left := fun V => arrowHom_eq (D.id_comp _) (D.id_comp _)
  triangle_right := fun X => D.id_comp _

private theorem arrowI2_ff (D : StableCat) : IsFullyFaithful (arrowI2 D) := by
  intro X Y
  refine ⟨fun f₁ f₂ h => congrArg ArrowHom.htgt h, fun g => ⟨g.htgt, ?_⟩⟩
  exact arrowHom_eq (by dsimp only [ArrowCat, arrowI2]; rw [D.toZero_unique g.hsrc, D.toZero_unique (D.id D.zero)]; rfl) rfl

private theorem arrowJ1_ff (D : StableCat) : IsFullyFaithful (arrowJ1 D) := by
  intro X Y
  refine ⟨fun f₁ f₂ h => congrArg ArrowHom.hsrc h, fun g => ⟨g.hsrc, ?_⟩⟩
  exact arrowHom_eq rfl (by dsimp only [ArrowCat, arrowJ1]; rw [D.toZero_unique g.htgt, D.toZero_unique (D.id D.zero)]; rfl)

private theorem arrowDiag_ff (D : StableCat) : IsFullyFaithful (arrowDiag D) := by
  intro X Y
  refine ⟨fun f₁ f₂ h => congrArg ArrowHom.hsrc h, fun g => ⟨g.hsrc, ?_⟩⟩
  have h : g.hsrc = g.htgt := by
    have hc := g.comm
    dsimp only [arrowDiag] at hc
    rw [D.id_comp, D.comp_id] at hc
    exact hc
  exact arrowHom_eq rfl h

private theorem arrow_basic_properties (D : StableCat) :
    IsCofibration (arrowI2 D) ∧ IsFibration (arrowJ1 D) ∧ IsCofibration (arrowDiag D) ∧
    IsSubtractionSeq (arrowI2 D) (arrowJ1 D) := by
  refine ⟨⟨arrowI2_ff D, ⟨arrowEv2 D, ⟨adjArrowI2 D⟩⟩⟩,
          ⟨arrowJ1_ff D, ⟨arrowEv1 D, ⟨adjArrowJ1 D⟩⟩⟩,
          ⟨arrowDiag_ff D, ⟨arrowEv1 D, ⟨adjArrowDiag D⟩⟩⟩,
          ⟨arrowI2_ff D, arrowJ1_ff D, arrowEv2 D, arrowEv1 D, adjArrowI2 D, adjArrowJ1 D, ?_, ?_⟩⟩
  · intro a c f
    exact arrowHom_eq
      (by dsimp only [StableCat.zeroMor, ArrowCat, arrowI2, arrowJ1]; rw [D.fromZero_unique f.hsrc, D.fromZero_unique (D.comp _ _)]; rfl)
      (by dsimp only [StableCat.zeroMor, ArrowCat, arrowI2, arrowJ1]; rw [D.toZero_unique f.htgt, D.toZero_unique (D.comp _ _)]; rfl)
  · intro X
    exact ⟨D.exact_zero_id X.src, D.exact_id_zero X.tgt⟩

private theorem pbI2_snd_iso_zero (D : StableCat)
    (X : (IsoPullback (arrowI2 D) (arrowDiag D)).Ob) :
    D.id X.snd = D.zeroMor X.snd X.snd := by
  have e : CatIso D X.snd D.zero := {
    hom := X.iso.inv.hsrc
    inv := X.iso.hom.hsrc
    inv_hom := congrArg ArrowHom.hsrc X.iso.hom_inv
    hom_inv := congrArg ArrowHom.hsrc X.iso.inv_hom
  }
  exact id_eq_zero_of_iso_zero e

private theorem pbI2_fst_iso_zero (D : StableCat)
    (X : (IsoPullback (arrowI2 D) (arrowDiag D)).Ob) :
    D.id X.fst = D.zeroMor X.fst X.fst := by
  have hsnd := pbI2_snd_iso_zero D X
  have e1 : CatIso D X.fst X.snd := {
    hom := X.iso.hom.htgt
    inv := X.iso.inv.htgt
    inv_hom := congrArg ArrowHom.htgt X.iso.inv_hom
    hom_inv := congrArg ArrowHom.htgt X.iso.hom_inv
  }
  exact id_eq_zero_of_iso_zero (catIsoTrans e1 (zeroIso_of_id_eq_zero hsnd))

private theorem pbJ1_snd_iso_zero (D : StableCat)
    (X : (IsoPullback (arrowJ1 D) (arrowDiag D)).Ob) :
    D.id X.snd = D.zeroMor X.snd X.snd := by
  have e : CatIso D X.snd D.zero := {
    hom := X.iso.inv.htgt
    inv := X.iso.hom.htgt
    inv_hom := congrArg ArrowHom.htgt X.iso.hom_inv
    hom_inv := congrArg ArrowHom.htgt X.iso.inv_hom
  }
  exact id_eq_zero_of_iso_zero e

private theorem pbJ1_fst_iso_zero (D : StableCat)
    (X : (IsoPullback (arrowJ1 D) (arrowDiag D)).Ob) :
    D.id X.fst = D.zeroMor X.fst X.fst := by
  have hsnd := pbJ1_snd_iso_zero D X
  have e1 : CatIso D X.fst X.snd := {
    hom := X.iso.hom.hsrc
    inv := X.iso.inv.hsrc
    inv_hom := congrArg ArrowHom.hsrc X.iso.inv_hom
    hom_inv := congrArg ArrowHom.hsrc X.iso.hom_inv
  }
  exact id_eq_zero_of_iso_zero (catIsoTrans e1 (zeroIso_of_id_eq_zero hsnd))

private theorem equiv_zeroCat_of_all_zero (C : StableCat)
    (h : ∀ X : C.Ob, C.id X = C.zeroMor X X) :
    IsEquiv (zeroFunctor C ZeroCat) := by
  refine ⟨zeroFunctor ZeroCat C, ⟨{
    app := fun X => catIsoSymm (zeroIso_of_id_eq_zero (h X))
    naturality := fun {X Y} f => by
      dsimp only [ExactFunctor.comp, ExactFunctor.id, zeroFunctor, catIsoSymm, zeroIso_of_id_eq_zero]
      rw [C.comp_id, C.fromZero_unique (C.comp f (C.fromZero X))]
  }⟩, ⟨{
    app := fun _ => catIsoRefl ZeroCat PUnit.unit
    naturality := fun _ => rfl
  }⟩⟩

private theorem pullbackHom_eq {A B E : StableCat} {F : ExactFunctor A B} {G : ExactFunctor E B}
    {X Y : PullbackObj F G} {f g : PullbackHom X Y}
    (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g := by
  cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl

private theorem arrow_pullbacks_equiv_zero (D : StableCat) :
    IsEquiv (zeroFunctor (IsoPullback (arrowI2 D) (arrowDiag D)) ZeroCat) ∧
    IsEquiv (zeroFunctor (IsoPullback (arrowJ1 D) (arrowDiag D)) ZeroCat) := by
  constructor
  · apply equiv_zeroCat_of_all_zero
    intro X
    exact pullbackHom_eq (pbI2_fst_iso_zero D X) (pbI2_snd_iso_zero D X)
  · apply equiv_zeroCat_of_all_zero
    intro X
    exact pullbackHom_eq (pbJ1_fst_iso_zero D X) (pbJ1_snd_iso_zero D X)

private theorem arrow_refutes_axioms (D : StableCat) (hD : HasNonzeroObj D) :
    ¬ IsSubtractionSeq (pbSnd (arrowI2 D) (arrowDiag D)) (pbSnd (arrowJ1 D) (arrowDiag D)) ∧
    ¬ (∃ g : ExactFunctor D D, FunctorEquiv (ExactFunctor.comp (arrowJ1 D) g) (arrowDiag D)) := by
  rcases hD with ⟨X, hX⟩
  constructor
  · intro hsub
    rcases hsub with ⟨_, _, iR, jL, adjI, adjJ, _, hexact⟩
    have hex : D.ExactSeq (adjI.counit X) (adjJ.unit X) := hexact X
    have hL0 : D.id ((pbSnd (arrowI2 D) (arrowDiag D)).obj (iR.obj X)) =
        D.zeroMor ((pbSnd (arrowI2 D) (arrowDiag D)).obj (iR.obj X))
                  ((pbSnd (arrowI2 D) (arrowDiag D)).obj (iR.obj X)) :=
      pbI2_snd_iso_zero D (iR.obj X)
    have hR0 : D.id ((pbSnd (arrowJ1 D) (arrowDiag D)).obj (jL.obj X)) =
        D.zeroMor ((pbSnd (arrowJ1 D) (arrowDiag D)).obj (jL.obj X))
                  ((pbSnd (arrowJ1 D) (arrowDiag D)).obj (jL.obj X)) :=
      pbJ1_snd_iso_zero D (jL.obj X)
    have hex0 : D.ExactSeq (D.fromZero X) (D.toZero X) :=
      exact_iso_catIso (zeroIso_of_id_eq_zero hL0) (catIsoRefl D X) (zeroIso_of_id_eq_zero hR0)
        (by
          dsimp only [catIsoRefl, zeroIso_of_id_eq_zero]
          rw [D.id_comp]
          have h1 : D.comp (adjI.counit X) (D.fromZero ((pbSnd (arrowI2 D) (arrowDiag D)).obj (iR.obj X))) =
              D.fromZero X := D.fromZero_unique _
          have h2 := congrArg (fun t => D.comp t (D.toZero ((pbSnd (arrowI2 D) (arrowDiag D)).obj (iR.obj X)))) h1
          rw [← D.comp_assoc] at h2
          change D.comp (adjI.counit X) (D.zeroMor _ _) = _ at h2
          rw [← hL0, D.comp_id] at h2
          exact h2)
        (by dsimp only [catIsoRefl, zeroIso_of_id_eq_zero]; rw [D.comp_id, D.toZero_unique (D.comp _ _)])
        hex
    exact hX (D.exact_zero_zero hex0).symm
  · rintro ⟨g, ⟨η⟩⟩
    have e : CatIso D X D.zero := {
      hom := (η.app X).inv.htgt
      inv := (η.app X).hom.htgt
      inv_hom := congrArg ArrowHom.htgt (η.app X).hom_inv
      hom_inv := congrArg ArrowHom.htgt (η.app X).inv_hom
    }
    exact hX (id_eq_zero_of_iso_zero e)

/-! ## Section 6: Concrete Non-Degenerate Witness `GradedF2Vec` and Main Theorem -/

private theorem gradedF2Vec_hasNonzeroObj : HasNonzeroObj GradedF2Vec := by
  let V : Int → Nat := fun n => if n = 0 then 1 else 0
  refine ⟨V, ?_⟩
  intro heq
  have h := congrFun (congrFun (congrArg GradedF2Hom.toFun heq) 0) (fun _ => true)
  have h0 := congrFun h ⟨0, by decide⟩
  cases h0

private theorem solution :
    (∀ (A B : StableCat) (F : ExactFunctor A B),
      IsEquiv F → IsCofibration F ∧ IsFibration F) ∧
    (∀ (A B C : StableCat) (F : ExactFunctor A B) (G : ExactFunctor B C),
      IsCofibration F → IsCofibration G → IsCofibration (ExactFunctor.comp G F)) ∧
    (∀ (A B C : StableCat) (F : ExactFunctor A B) (G : ExactFunctor B C),
      IsFibration F → IsFibration G → IsFibration (ExactFunctor.comp G F)) ∧
    (∀ (A B : StableCat), IsSubtractionSeq (prodInl A B) (prodInr A B)) ∧
    (∀ (A B C : StableCat) (i : ExactFunctor A B) (j : ExactFunctor C B),
      IsSubtractionSeq i j →
      ∃ (iR : ExactFunctor B A) (jL : ExactFunctor B C),
        Nonempty (Adjunction i iR) ∧ Nonempty (Adjunction jL j) ∧
        IsCofiberOf i jL ∧ IsCofiberOf j iR) ∧
    (∀ D : StableCat,
      IsCofibration (arrowI2 D) ∧ IsFibration (arrowJ1 D) ∧ IsCofibration (arrowDiag D) ∧
      IsSubtractionSeq (arrowI2 D) (arrowJ1 D)) ∧
    (∀ D : StableCat,
      IsEquiv (zeroFunctor (IsoPullback (arrowI2 D) (arrowDiag D)) ZeroCat) ∧
      IsEquiv (zeroFunctor (IsoPullback (arrowJ1 D) (arrowDiag D)) ZeroCat)) ∧
    (∀ D : StableCat, HasNonzeroObj D →
      ¬ IsSubtractionSeq (pbSnd (arrowI2 D) (arrowDiag D)) (pbSnd (arrowJ1 D) (arrowDiag D)) ∧
      ¬ (∃ g : ExactFunctor D D, FunctorEquiv (ExactFunctor.comp (arrowJ1 D) g) (arrowDiag D))) ∧
    HasNonzeroObj GradedF2Vec ∧
    ¬ SatisfiesSubSeqBaseChange ∧
    ¬ SatisfiesCofibPullbackComplement := by
  refine ⟨fun _ _ F hF => equiv_isCofibration_and_isFibration F hF,
          fun _ _ _ _ _ hF hG => isCofibration_comp hF hG,
          fun _ _ _ _ _ hF hG => isFibration_comp hF hG,
          fun A B => prod_isSubtractionSeq A B,
          fun _ _ _ _ _ hsub => subSeq_cofibers hsub,
          fun D => arrow_basic_properties D,
          fun D => arrow_pullbacks_equiv_zero D,
          fun D hD => arrow_refutes_axioms D hD,
          gradedF2Vec_hasNonzeroObj, ?_, ?_⟩
  · intro hbc
    have h1 := arrow_basic_properties GradedF2Vec
    have h2 := arrow_refutes_axioms GradedF2Vec gradedF2Vec_hasNonzeroObj
    exact h2.1 (hbc (arrowI2 GradedF2Vec) (arrowJ1 GradedF2Vec) (arrowDiag GradedF2Vec) h1.2.2.2)
  · intro hcc
    have h1 := arrow_basic_properties GradedF2Vec
    have h2 := arrow_pullbacks_equiv_zero GradedF2Vec
    have h3 := arrow_refutes_axioms GradedF2Vec gradedF2Vec_hasNonzeroObj
    exact h3.2 (hcc (arrowI2 GradedF2Vec) (arrowJ1 GradedF2Vec) (arrowDiag GradedF2Vec)
      h1.2.2.2 h1.2.2.1 h2.1)

end OMA.S_mo_429229

theorem OMA.solution : type_of% @OMA.S_mo_429229.main :=
  OMA.S_mo_429229.solution
