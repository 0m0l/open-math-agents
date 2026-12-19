import OMAStatements.S_mo_379176

open OMA.S_mo_379176

namespace OMA.P_mo_379176

/-! ### Part 0: Transport Helpers for `castHom` and `castHom2` -/

private theorem castHom_trans (C : StrictMonoidalCat)
    {A₁ A₂ A₃ B₁ B₂ B₃ : C.Obj}
    (hA₁ : A₁ = A₂) (hA₂ : A₂ = A₃) (hB₁ : B₁ = B₂) (hB₂ : B₂ = B₃)
    (f : C.Hom A₁ B₁) :
    castHom C hA₂ hB₂ (castHom C hA₁ hB₁ f) =
      castHom C (hA₁.trans hA₂) (hB₁.trans hB₂) f := by
  cases hA₁; cases hA₂; cases hB₁; cases hB₂; rfl

private theorem comp_castHom (C : StrictMonoidalCat)
    {A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
    (g : C.Hom B₁ C₁) (f : C.Hom A₁ B₁) :
    C.comp (castHom C hB hC g) (castHom C hA hB f) =
      castHom C hA hC (C.comp g f) := by
  cases hA; cases hB; cases hC; rfl

private theorem castHom_id (C : StrictMonoidalCat) {A B : C.Obj} (h : A = B) :
    castHom C h h (C.id A) = C.id B := by
  cases h; rfl

private theorem eq_of_castHom_eq (C : StrictMonoidalCat)
    {A₁ A₂ B₁ B₂ : C.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f g : C.Hom A₁ B₁} (h : castHom C hA hB f = castHom C hA hB g) : f = g := by
  cases hA; cases hB; exact h

private theorem tensorHom_castHom_left (C : StrictMonoidalCat)
    {A₁ A₂ B₁ B₂ X Y : C.Obj}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : C.Hom A₁ B₁) (g : C.Hom X Y) :
    C.tensorHom (castHom C hA hB f) g =
      castHom C (congrArg (fun W => C.tensorObj W X) hA) (congrArg (fun W => C.tensorObj W Y) hB)
        (C.tensorHom f g) := by
  cases hA; cases hB; rfl

private theorem tensorHom_castHom_right (C : StrictMonoidalCat)
    {X Y C₁ C₂ D₁ D₂ : C.Obj}
    (hC : C₁ = C₂) (hD : D₁ = D₂)
    (f : C.Hom X Y) (g : C.Hom C₁ D₁) :
    C.tensorHom f (castHom C hC hD g) =
      castHom C (congrArg (C.tensorObj X) hC) (congrArg (C.tensorObj Y) hD)
        (C.tensorHom f g) := by
  cases hC; cases hD; rfl

private theorem castHom_tensorHom_assoc (C : StrictMonoidalCat)
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    castHom C (C.tensorObj_assoc X₁ X₂ X₃) (C.tensorObj_assoc Y₁ Y₂ Y₃)
      (C.tensorHom (C.tensorHom f g) h) =
    C.tensorHom f (C.tensorHom g h) :=
  C.tensorHom_assoc f g h

private theorem castHom2_trans (G : GrayMonoid) {A B : G.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : G.Hom A B}
    (hf₁ : f₁ = f₂) (hf₂ : f₂ = f₃) (hg₁ : g₁ = g₂) (hg₂ : g₂ = g₃)
    (α : G.Hom2 f₁ g₁) :
    castHom2 G hf₂ hg₂ (castHom2 G hf₁ hg₁ α) =
      castHom2 G (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  cases hf₁; cases hf₂; cases hg₁; cases hg₂; rfl

private theorem vcomp_castHom2 (G : GrayMonoid) {A B : G.Obj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : G.Hom A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (β : G.Hom2 g₁ h₁) (α : G.Hom2 f₁ g₁) :
    G.vcomp (castHom2 G hg hh β) (castHom2 G hf hg α) =
      castHom2 G hf hh (G.vcomp β α) := by
  cases hf; cases hg; cases hh; rfl

private theorem eq_of_castHom2_eq (G : GrayMonoid) {A B : G.Obj}
    {f₁ f₂ g₁ g₂ : G.Hom A B} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α β : G.Hom2 f₁ g₁} (h : castHom2 G hf hg α = castHom2 G hf hg β) : α = β := by
  cases hf; cases hg; exact h

/-! ### Part 1: Periodic-Table Delooping (`BraidedStrictMonoidalCat → OneObjectGrayMonoid`) -/

private def deloopGray (C : BraidedStrictMonoidalCat) : OneObjectGrayMonoid where
  Obj := PUnit
  Hom _ _ := C.base.Obj
  Hom2 f g := C.base.Hom f g
  id1 _ := C.base.unitObj
  comp1 g f := C.base.tensorObj g f
  comp1_id_left := C.base.tensorObj_unit_left
  comp1_id_right := C.base.tensorObj_unit_right
  comp1_assoc := C.base.tensorObj_assoc
  id2 := C.base.id
  vcomp := C.base.comp
  vcomp_id_left := C.base.comp_id_left
  vcomp_id_right := C.base.comp_id_right
  vcomp_assoc := C.base.comp_assoc
  whiskerL1 g := fun {_ _} α => C.base.tensorHom (C.base.id g) α
  whiskerR1 β f := C.base.tensorHom β (C.base.id f)
  whiskerL1_id2 := C.base.tensorHom_id
  whiskerR1_id2 := C.base.tensorHom_id
  whiskerL1_vcomp g := fun {_ _ _} β α => by
    rw [← C.base.tensorHom_comp, C.base.comp_id_left]
  whiskerR1_vcomp β α f := by
    rw [← C.base.tensorHom_comp, C.base.comp_id_left]
  interchange2 β α := by
    rw [← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
        C.base.comp_id_right, C.base.comp_id_left,
        C.base.comp_id_left, C.base.comp_id_right]
  tensorObj _ _ := ()
  unitObj := ()
  tensorL1 _ := fun {_ _} f => f
  tensorR1 := fun {_ _} f _ => f
  tensorL1_id _ _ := rfl
  tensorR1_id _ _ := rfl
  tensorL1_comp _ := fun {_ _ _} _ _ => rfl
  tensorR1_comp := fun {_ _ _} _ _ _ => rfl
  tensorL2 _ := fun {_ _} {_ _} α => α
  tensorR2 := fun {_ _} {_ _} α _ => α
  tensorL2_id2 _ := fun {_ _} _ => rfl
  tensorR2_id2 := fun {_ _} _ _ => rfl
  tensorL2_vcomp _ := fun {_ _} {_ _ _} _ _ => rfl
  tensorR2_vcomp := fun {_ _} {_ _ _} _ _ _ => rfl
  interchanger f g := C.braiding.braid f g
  interchangerInv f g := C.braiding.braidInv f g
  interchanger_inv_left := C.braiding.braid_inv_left
  interchanger_inv_right := C.braiding.braid_inv_right
  interchanger_nat_left α g := (C.braiding.naturality α (C.base.id g)).symm
  interchanger_nat_right f := fun {_ _} β => (C.braiding.naturality (C.base.id f) β).symm
  interchanger_comp_right f g₂ g₁ := by
    have hhex := C.braiding.hexagon_left f g₂ g₁
    have h2 :
        C.base.comp (C.base.tensorHom (C.base.id g₂) (C.braiding.braid f g₁))
          (castHom C.base (C.base.tensorObj_assoc f g₂ g₁) (C.base.tensorObj_assoc g₂ f g₁)
            (C.base.tensorHom (C.braiding.braid f g₂) (C.base.id g₁))) =
        castHom C.base (C.base.tensorObj_assoc f g₂ g₁) rfl
          (C.base.comp
            (castHom C.base (C.base.tensorObj_assoc g₂ f g₁).symm rfl
              (C.base.tensorHom (C.base.id g₂) (C.braiding.braid f g₁)))
            (C.base.tensorHom (C.braiding.braid f g₂) (C.base.id g₁))) := by
      have hr :
          C.base.tensorHom (C.base.id g₂) (C.braiding.braid f g₁) =
          castHom C.base (C.base.tensorObj_assoc g₂ f g₁) rfl
            (castHom C.base (C.base.tensorObj_assoc g₂ f g₁).symm rfl
              (C.base.tensorHom (C.base.id g₂) (C.braiding.braid f g₁))) := by
        rw [castHom_trans]; rfl
      have hcomp := comp_castHom C.base
        (C.base.tensorObj_assoc f g₂ g₁) (C.base.tensorObj_assoc g₂ f g₁) rfl
        (castHom C.base (C.base.tensorObj_assoc g₂ f g₁).symm rfl
          (C.base.tensorHom (C.base.id g₂) (C.braiding.braid f g₁)))
        (C.base.tensorHom (C.braiding.braid f g₂) (C.base.id g₁))
      rw [← hr] at hcomp
      exact hcomp
    rw [h2] at hhex
    have h3 := congrArg (castHom C.base rfl (C.base.tensorObj_assoc g₂ g₁ f).symm) hhex
    rw [castHom_trans, castHom_trans] at h3
    exact h3.symm
  interchanger_comp_left f₂ f₁ g := by
    have hhex := C.braiding.hexagon_right f₂ f₁ g
    have h2 :
        C.base.comp (C.base.tensorHom (C.braiding.braid f₂ g) (C.base.id f₁))
          (castHom C.base (C.base.tensorObj_assoc f₂ f₁ g).symm (C.base.tensorObj_assoc f₂ g f₁).symm
            (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g))) =
        castHom C.base (C.base.tensorObj_assoc f₂ f₁ g).symm rfl
          (C.base.comp
            (C.base.tensorHom (C.braiding.braid f₂ g) (C.base.id f₁))
            (castHom C.base rfl (C.base.tensorObj_assoc f₂ g f₁).symm
              (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g)))) := by
      have hr :
          castHom C.base (C.base.tensorObj_assoc f₂ f₁ g).symm (C.base.tensorObj_assoc f₂ g f₁).symm
            (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g)) =
          castHom C.base (C.base.tensorObj_assoc f₂ f₁ g).symm rfl
            (castHom C.base rfl (C.base.tensorObj_assoc f₂ g f₁).symm
              (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g))) := by
        rw [castHom_trans]
      have hcomp := comp_castHom C.base
        (C.base.tensorObj_assoc f₂ f₁ g).symm rfl rfl
        (C.base.tensorHom (C.braiding.braid f₂ g) (C.base.id f₁))
        (castHom C.base rfl (C.base.tensorObj_assoc f₂ g f₁).symm
          (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g)))
      rw [hr]
      exact hcomp
    rw [h2] at hhex
    have h3 := congrArg (castHom C.base rfl (C.base.tensorObj_assoc g f₂ f₁)) hhex
    rw [castHom_trans, castHom_trans] at h3
    -- Note `interchanger_comp_left` uses `tensorObj_assoc` on `castHom` in the same direction:
    -- `h3.symm` has `castHom (tensorObj_assoc f₂ f₁ g).symm (tensorObj_assoc g f₂ f₁) (...)`
    have hmatch :
        castHom C.base (C.base.tensorObj_assoc f₂ f₁ g).symm (C.base.tensorObj_assoc g f₂ f₁)
          (C.base.comp (C.base.tensorHom (C.braiding.braid f₂ g) (C.base.id f₁))
            (castHom C.base rfl (C.base.tensorObj_assoc f₂ g f₁).symm
              (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g)))) =
        castHom C.base (C.base.tensorObj_assoc f₂ f₁ g).symm (C.base.tensorObj_assoc g f₂ f₁)
          (C.base.comp (C.base.tensorHom (C.braiding.braid f₂ g) (C.base.id f₁))
            (castHom C.base rfl (C.base.tensorObj_assoc f₂ g f₁).symm
              (C.base.tensorHom (C.base.id f₂) (C.braiding.braid f₁ g)))) := rfl
    exact h3.symm
  obj_eq_unit := rfl
  tensorL1_eq _ := fun {_ _} _ => HEq.rfl
  tensorR1_eq := fun {_ _} _ _ => HEq.rfl

private theorem clause1 (C : BraidedStrictMonoidalCat) :
    ∃ G : OneObjectGrayMonoid,
      ∃ eObj : G.Obj ≃ PUnit,
      ∃ eHom : G.Hom (eObj.symm ()) (eObj.symm ()) ≃ C.base.Obj,
      (∀ X Y : C.base.Obj,
        eHom (G.comp1 (eHom.symm X) (eHom.symm Y)) = C.base.tensorObj X Y) ∧
      (eHom (G.id1 (eObj.symm ())) = C.base.unitObj) ∧
      (∀ X Y : C.base.Obj,
        Nonempty (G.Hom2 (eHom.symm (C.base.tensorObj X Y)) (eHom.symm (C.base.tensorObj Y X)) ≃
          C.base.Hom (C.base.tensorObj X Y) (C.base.tensorObj Y X))) :=
  ⟨deloopGray C, Equiv.refl PUnit, Equiv.refl C.base.Obj,
    fun _ _ => rfl, rfl, fun _ _ => ⟨Equiv.refl _⟩⟩

/-! ### Part 2: Gray-Monoid 3-Sheet / 3-Morphism Yang–Baxter Coherence -/

private theorem clause2 (G : GrayMonoid) {A₁ A₂ B₁ B₂ C₁ C₂ : G.Obj}
    (f : G.Hom A₁ A₂) (g : G.Hom B₁ B₂) (h : G.Hom C₁ C₂) :
    let p1_step1 :=
      G.whiskerR1 (G.interchanger f (G.tensorR1 g C₂)) (G.tensorL1 A₁ (G.tensorL1 B₁ h))
    let p1_step2 :=
      castHom2 G (G.comp1_assoc _ _ _).symm rfl
        (G.whiskerL1 (G.tensorL1 A₂ (G.tensorR1 g C₂)) (G.interchanger f (G.tensorL1 B₁ h)))
    let p1_step3 :=
      castHom2 G (by rw [G.tensorL1_comp, ← G.comp1_assoc]) (by rw [G.tensorL1_comp, ← G.comp1_assoc])
        (G.whiskerR1 (G.tensorL2 A₂ (G.interchanger g h)) (G.tensorR1 f (G.tensorObj B₁ C₁)))
    let p2_step1 :=
      castHom2 G (by rw [G.tensorL1_comp, G.comp1_assoc]) (by rw [G.tensorL1_comp, G.comp1_assoc])
        (G.whiskerL1 (G.tensorR1 f (G.tensorObj B₂ C₂)) (G.tensorL2 A₁ (G.interchanger g h)))
    let p2_step2 :=
      G.whiskerR1 (G.interchanger f (G.tensorL1 B₂ h)) (G.tensorL1 A₁ (G.tensorR1 g C₁))
    let p2_step3 :=
      castHom2 G (G.comp1_assoc _ _ _).symm rfl
        (G.whiskerL1 (G.tensorL1 A₂ (G.tensorL1 B₂ h)) (G.interchanger f (G.tensorR1 g C₁)))
    G.vcomp p1_step3 (G.vcomp p1_step2 p1_step1) =
      G.vcomp p2_step3 (G.vcomp p2_step2 p2_step1) := by
  intro p1_step1 p1_step2 p1_step3 p2_step1 p2_step2 p2_step3
  have hnat := G.interchanger_nat_right f (G.interchanger g h)
  have hcomp1 := G.interchanger_comp_right f (G.tensorR1 g C₂) (G.tensorL1 B₁ h)
  have hcomp2 := G.interchanger_comp_right f (G.tensorL1 B₂ h) (G.tensorR1 g C₁)
  have ed1 : G.comp1 (G.comp1 (G.tensorR1 f (G.tensorObj B₂ C₂)) (G.tensorL1 A₁ (G.tensorR1 g C₂)))
      (G.tensorL1 A₁ (G.tensorL1 B₁ h)) =
      G.comp1 (G.tensorR1 f (G.tensorObj B₂ C₂))
        (G.tensorL1 A₁ (G.comp1 (G.tensorR1 g C₂) (G.tensorL1 B₁ h))) := by
    rw [G.tensorL1_comp, G.comp1_assoc]
  have ec1 : G.comp1 (G.tensorL1 A₂ (G.tensorR1 g C₂))
      (G.comp1 (G.tensorL1 A₂ (G.tensorL1 B₁ h)) (G.tensorR1 f (G.tensorObj B₁ C₁))) =
      G.comp1 (G.tensorL1 A₂ (G.comp1 (G.tensorR1 g C₂) (G.tensorL1 B₁ h)))
        (G.tensorR1 f (G.tensorObj B₁ C₁)) := by
    rw [G.tensorL1_comp, ← G.comp1_assoc]
  have ed2 : G.comp1 (G.comp1 (G.tensorR1 f (G.tensorObj B₂ C₂)) (G.tensorL1 A₁ (G.tensorL1 B₂ h)))
      (G.tensorL1 A₁ (G.tensorR1 g C₁)) =
      G.comp1 (G.tensorR1 f (G.tensorObj B₂ C₂))
        (G.tensorL1 A₁ (G.comp1 (G.tensorL1 B₂ h) (G.tensorR1 g C₁))) := by
    rw [G.tensorL1_comp, G.comp1_assoc]
  have ec2 : G.comp1 (G.tensorL1 A₂ (G.tensorL1 B₂ h))
      (G.comp1 (G.tensorL1 A₂ (G.tensorR1 g C₁)) (G.tensorR1 f (G.tensorObj B₁ C₁))) =
      G.comp1 (G.tensorL1 A₂ (G.comp1 (G.tensorL1 B₂ h) (G.tensorR1 g C₁)))
        (G.tensorR1 f (G.tensorObj B₁ C₁)) := by
    rw [G.tensorL1_comp, ← G.comp1_assoc]
  have hc1 : G.interchanger f (G.comp1 (G.tensorR1 g C₂) (G.tensorL1 B₁ h)) =
      castHom2 G ed1 ec1 (G.vcomp p1_step2 p1_step1) := hcomp1
  have hc2 : G.interchanger f (G.comp1 (G.tensorL1 B₂ h) (G.tensorR1 g C₁)) =
      castHom2 G ed2 ec2 (G.vcomp p2_step3 p2_step2) := hcomp2
  rw [hc1, hc2] at hnat
  have hstep3 :
      G.whiskerR1 (G.tensorL2 A₂ (G.interchanger g h)) (G.tensorR1 f (G.tensorObj B₁ C₁)) =
      castHom2 G ec1 ec2 p1_step3 := by
    dsimp only [p1_step3]
    rw [castHom2_trans]; rfl
  have hstep1 :
      G.whiskerL1 (G.tensorR1 f (G.tensorObj B₂ C₂)) (G.tensorL2 A₁ (G.interchanger g h)) =
      castHom2 G ed1 ed2 p2_step1 := by
    dsimp only [p2_step1]
    rw [castHom2_trans]; rfl
  rw [hstep3, hstep1, vcomp_castHom2, vcomp_castHom2] at hnat
  have heq := eq_of_castHom2_eq G ed1 ec2 hnat
  rw [G.vcomp_assoc] at heq
  exact heq

/-! ### Part 3: Heterogeneous Braided Yang–Baxter (Reidemeister III) -/

private theorem braided_yang_baxter (C : BraidedStrictMonoidalCat) (X Y Z : C.base.Obj) :
    let step1 := C.base.tensorHom (C.base.id X) (C.braiding.braid Y Z)
    let step2 :=
      castHom C.base (C.base.tensorObj_assoc X Z Y) (C.base.tensorObj_assoc Z X Y)
        (C.base.tensorHom (C.braiding.braid X Z) (C.base.id Y))
    let step3 := C.base.tensorHom (C.base.id Z) (C.braiding.braid X Y)
    let alt1 :=
      castHom C.base (C.base.tensorObj_assoc X Y Z) (C.base.tensorObj_assoc Y X Z)
        (C.base.tensorHom (C.braiding.braid X Y) (C.base.id Z))
    let alt2 := C.base.tensorHom (C.base.id Y) (C.braiding.braid X Z)
    let alt3 :=
      castHom C.base (C.base.tensorObj_assoc Y Z X) (C.base.tensorObj_assoc Z Y X)
        (C.base.tensorHom (C.braiding.braid Y Z) (C.base.id X))
    C.base.comp step3 (C.base.comp step2 step1) =
      C.base.comp alt3 (C.base.comp alt2 alt1) := by
  intro step1 step2 step3 alt1 alt2 alt3
  -- Direct proof via naturality of `braid X -` on `braid Y Z` + `hexagon_left`!
  have hnat := C.braiding.naturality (C.base.id X) (C.braiding.braid Y Z)
  have hhex1 := C.braiding.hexagon_left X Y Z
  have hhex2 := C.braiding.hexagon_left X Z Y
  -- Transport `hnat` along `tensorObj_assoc Z Y X` on the codomain:
  have hnat' := congrArg (castHom C.base rfl (C.base.tensorObj_assoc Z Y X)) hnat
  -- LHS of `hnat'`: `castHom rfl assoc (braid X (Z ⊗ Y) ∘ (id X ⊗ braid Y Z))`
  --   = `(castHom rfl assoc (braid X (Z ⊗ Y))) ∘ (id X ⊗ braid Y Z)`
  --   = `(step3 ∘ step2) ∘ step1`
  have hL :
      castHom C.base rfl (C.base.tensorObj_assoc Z Y X)
        (C.base.comp (C.braiding.braid X (C.base.tensorObj Z Y)) step1) =
      C.base.comp step3 (C.base.comp step2 step1) := by
    rw [← comp_castHom C.base rfl rfl (C.base.tensorObj_assoc Z Y X),
        ← hhex2, C.base.comp_assoc]
    rfl
  -- RHS of `hnat'`: `castHom rfl assoc ((braid Y Z ⊗ id X) ∘ braid X (Y ⊗ Z))`
  --   = `alt3 ∘ (castHom rfl assoc (braid X (Y ⊗ Z)))`
  --   = `alt3 ∘ (alt2 ∘ alt1)`
  have hR :
      castHom C.base rfl (C.base.tensorObj_assoc Z Y X)
        (C.base.comp (C.base.tensorHom (C.braiding.braid Y Z) (C.base.id X))
          (C.braiding.braid X (C.base.tensorObj Y Z))) =
      C.base.comp alt3 (C.base.comp alt2 alt1) := by
    rw [← comp_castHom C.base rfl (C.base.tensorObj_assoc Y Z X) (C.base.tensorObj_assoc Z Y X),
        ← hhex1]
  rw [hL, hR] at hnat'
  exact hnat'

/-! ### Part 4: Joyal–Street Artin Braid Coherence -/

private theorem evalBraidWord_append (C : BraidedStrictMonoidalCat) (X : C.base.Obj) (n : Nat)
    (u v : BraidWord n) :
    evalBraidWord C X n (u ++ v) =
      C.base.comp (evalBraidWord C X n v) (evalBraidWord C X n u) := by
  induction u with
  | nil =>
      simp only [List.nil_append, evalBraidWord, C.base.comp_id_right]
  | cons g gs ih =>
      simp only [List.cons_append, evalBraidWord, ih, C.base.comp_assoc]

private theorem evalBraidGen_inv_right (C : BraidedStrictMonoidalCat) (X : C.base.Obj) :
    ∀ (n i : Nat) (hi : i + 1 < n),
      C.base.comp (evalBraidGen C X n (BraidGen.neg i hi))
        (evalBraidGen C X n (BraidGen.pos i hi)) =
      C.base.id (tensorPow C.base X n)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, _, hi => absurd hi (by omega)
  | k + 2, 0, _ => by
      simp only [evalBraidGen, tensorPow]
      rw [comp_castHom, ← C.base.tensorHom_comp, C.braiding.braid_inv_left,
          C.base.comp_id_left, C.base.tensorHom_id, castHom_id]
  | k + 2, i + 1, hi => by
      change C.base.comp
        (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.neg i (by omega))))
        (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos i (by omega)))) =
        C.base.id (C.base.tensorObj X (tensorPow C.base X (k + 1)))
      rw [← C.base.tensorHom_comp, C.base.comp_id_left,
          evalBraidGen_inv_right C X (k + 1) i (by omega), C.base.tensorHom_id]

private theorem evalBraidGen_inv_left (C : BraidedStrictMonoidalCat) (X : C.base.Obj) :
    ∀ (n i : Nat) (hi : i + 1 < n),
      C.base.comp (evalBraidGen C X n (BraidGen.pos i hi))
        (evalBraidGen C X n (BraidGen.neg i hi)) =
      C.base.id (tensorPow C.base X n)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, _, hi => absurd hi (by omega)
  | k + 2, 0, _ => by
      simp only [evalBraidGen, tensorPow]
      rw [comp_castHom, ← C.base.tensorHom_comp, C.braiding.braid_inv_right,
          C.base.comp_id_left, C.base.tensorHom_id, castHom_id]
  | k + 2, i + 1, hi => by
      change C.base.comp
        (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos i (by omega))))
        (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.neg i (by omega)))) =
        C.base.id (C.base.tensorObj X (tensorPow C.base X (k + 1)))
      rw [← C.base.tensorHom_comp, C.base.comp_id_left,
          evalBraidGen_inv_left C X (k + 1) i (by omega), C.base.tensorHom_id]

private theorem evalBraidGen_far_comm (C : BraidedStrictMonoidalCat) (X : C.base.Obj) :
    ∀ (n i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n), i + 2 ≤ j →
      C.base.comp (evalBraidGen C X n (BraidGen.pos j hj))
        (evalBraidGen C X n (BraidGen.pos i hi)) =
      C.base.comp (evalBraidGen C X n (BraidGen.pos i hi))
        (evalBraidGen C X n (BraidGen.pos j hj))
  | 0, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | 1, _, _, hi, _, _ => absurd hi (by omega)
  | k + 2, 0, j, hi, hj, hfar => by
      cases j with
      | zero => omega
      | succ j₁ =>
        cases j₁ with
        | zero => omega
        | succ j₂ =>
          cases k with
          | zero => omega
          | succ m =>
            let g := evalBraidGen C X (m + 1) (BraidGen.pos j₂ (by omega))
            have hreassoc :
                C.base.tensorHom (C.base.id X) (C.base.tensorHom (C.base.id X) g) =
                castHom C.base
                  (C.base.tensorObj_assoc X X (tensorPow C.base X (m + 1)))
                  (C.base.tensorObj_assoc X X (tensorPow C.base X (m + 1)))
                  (C.base.tensorHom (C.base.id (C.base.tensorObj X X)) g) := by
              rw [← C.base.tensorHom_id X X, castHom_tensorHom_assoc]
            change
              C.base.comp
                (C.base.tensorHom (C.base.id X) (C.base.tensorHom (C.base.id X) g))
                (castHom C.base
                  (C.base.tensorObj_assoc X X (tensorPow C.base X (m + 1)))
                  (C.base.tensorObj_assoc X X (tensorPow C.base X (m + 1)))
                  (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X (m + 1))))) =
              C.base.comp
                (castHom C.base
                  (C.base.tensorObj_assoc X X (tensorPow C.base X (m + 1)))
                  (C.base.tensorObj_assoc X X (tensorPow C.base X (m + 1)))
                  (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X (m + 1)))))
                (C.base.tensorHom (C.base.id X) (C.base.tensorHom (C.base.id X) g))
            rw [hreassoc, comp_castHom, comp_castHom,
                ← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
                C.base.comp_id_left, C.base.comp_id_right,
                C.base.comp_id_right, C.base.comp_id_left]
  | k + 2, i + 1, j, hi, hj, hfar => by
      cases j with
      | zero => omega
      | succ j' =>
        change
          C.base.comp
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos j' (by omega))))
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos i (by omega)))) =
          C.base.comp
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos i (by omega))))
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos j' (by omega))))
        rw [← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
            C.base.comp_id_left,
            evalBraidGen_far_comm C X (k + 1) i j' (by omega) (by omega) (by omega)]

private theorem evalBraidGen_yang_baxter (C : BraidedStrictMonoidalCat) (X : C.base.Obj) :
    ∀ (n i : Nat) (h1 : i + 1 < n) (h2 : i + 2 < n),
      C.base.comp (evalBraidGen C X n (BraidGen.pos i h1))
        (C.base.comp (evalBraidGen C X n (BraidGen.pos (i + 1) h2))
          (evalBraidGen C X n (BraidGen.pos i h1))) =
      C.base.comp (evalBraidGen C X n (BraidGen.pos (i + 1) h2))
        (C.base.comp (evalBraidGen C X n (BraidGen.pos i h1))
          (evalBraidGen C X n (BraidGen.pos (i + 1) h2)))
  | 0, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | 1, _, h1, _ => absurd h1 (by omega)
  | 2, _, _, h2 => absurd h2 (by omega)
  | k + 3, 0, h1, h2 => by
      have hyb := braided_yang_baxter C X X X
      dsimp only at hyb
      let K := tensorPow C.base X k
      let idK := C.base.id K
      let e0 : C.base.tensorObj (C.base.tensorObj X (C.base.tensorObj X X)) K =
          C.base.tensorObj X (C.base.tensorObj X (C.base.tensorObj X K)) :=
        (C.base.tensorObj_assoc X (C.base.tensorObj X X) K).trans
          (congrArg (C.base.tensorObj X) (C.base.tensorObj_assoc X X K))
      have hpos0 :
          evalBraidGen C X (k + 3) (BraidGen.pos 0 h1) =
          castHom C.base e0 e0
            (C.base.tensorHom
              (castHom C.base (C.base.tensorObj_assoc X X X) (C.base.tensorObj_assoc X X X)
                (C.base.tensorHom (C.braiding.braid X X) (C.base.id X)))
              idK) := by
        change castHom C.base
          (C.base.tensorObj_assoc X X (C.base.tensorObj X K))
          (C.base.tensorObj_assoc X X (C.base.tensorObj X K))
          (C.base.tensorHom (C.braiding.braid X X) (C.base.id (C.base.tensorObj X K))) = _
        have h1' :
            C.base.tensorHom (C.braiding.braid X X) (C.base.id (C.base.tensorObj X K)) =
            C.base.tensorHom (C.braiding.braid X X) (C.base.tensorHom (C.base.id X) idK) := by
          rw [C.base.tensorHom_id]
        rw [h1', ← castHom_tensorHom_assoc, tensorHom_castHom_left, castHom_trans, castHom_trans]
      have hpos1 :
          evalBraidGen C X (k + 3) (BraidGen.pos 1 h2) =
          castHom C.base e0 e0
            (C.base.tensorHom
              (C.base.tensorHom (C.base.id X) (C.braiding.braid X X))
              idK) := by
        change C.base.tensorHom (C.base.id X)
          (castHom C.base (C.base.tensorObj_assoc X X K) (C.base.tensorObj_assoc X X K)
            (C.base.tensorHom (C.braiding.braid X X) idK)) = _
        rw [tensorHom_castHom_right,
            ← castHom_tensorHom_assoc C.base (C.base.id X) (C.braiding.braid X X) idK,
            castHom_trans]
      rw [hpos0, hpos1]
      have hEq :
          C.base.comp
            (castHom C.base e0 e0
              (C.base.tensorHom
                (castHom C.base (C.base.tensorObj_assoc X X X) (C.base.tensorObj_assoc X X X)
                  (C.base.tensorHom (C.braiding.braid X X) (C.base.id X)))
                idK))
            (C.base.comp
              (castHom C.base e0 e0
                (C.base.tensorHom (C.base.tensorHom (C.base.id X) (C.braiding.braid X X)) idK))
              (castHom C.base e0 e0
                (C.base.tensorHom
                  (castHom C.base (C.base.tensorObj_assoc X X X) (C.base.tensorObj_assoc X X X)
                    (C.base.tensorHom (C.braiding.braid X X) (C.base.id X)))
                  idK))) =
          C.base.comp
            (castHom C.base e0 e0
              (C.base.tensorHom (C.base.tensorHom (C.base.id X) (C.braiding.braid X X)) idK))
            (C.base.comp
              (castHom C.base e0 e0
                (C.base.tensorHom
                  (castHom C.base (C.base.tensorObj_assoc X X X) (C.base.tensorObj_assoc X X X)
                    (C.base.tensorHom (C.braiding.braid X X) (C.base.id X)))
                  idK))
              (castHom C.base e0 e0
                (C.base.tensorHom (C.base.tensorHom (C.base.id X) (C.braiding.braid X X)) idK))) := by
        rw [comp_castHom, comp_castHom, comp_castHom, comp_castHom,
            ← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
            ← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
            C.base.comp_id_left, C.base.comp_id_left]
        exact congrArg (fun u => castHom C.base e0 e0 (C.base.tensorHom u idK)) hyb.symm
      exact hEq
  | k + 3, i + 1, h1, h2 => by
      change
        C.base.comp
          (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 2) (BraidGen.pos i (by omega))))
          (C.base.comp
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 2) (BraidGen.pos (i + 1) (by omega))))
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 2) (BraidGen.pos i (by omega))))) =
        C.base.comp
          (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 2) (BraidGen.pos (i + 1) (by omega))))
          (C.base.comp
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 2) (BraidGen.pos i (by omega))))
            (C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 2) (BraidGen.pos (i + 1) (by omega)))))
      rw [← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
          ← C.base.tensorHom_comp, ← C.base.tensorHom_comp,
          C.base.comp_id_left, C.base.comp_id_left,
          evalBraidGen_yang_baxter C X (k + 2) i (by omega) (by omega)]

private theorem clause4 (C : BraidedStrictMonoidalCat) (X : C.base.Obj) (n : Nat)
    (w₁ w₂ : BraidWord n) (h : BraidEquiv n w₁ w₂) :
    evalBraidWord C X n w₁ = evalBraidWord C X n w₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ =>
      rw [evalBraidWord_append, evalBraidWord_append, ih₁, ih₂]
  | inv_right i hi =>
      simp only [evalBraidWord, C.base.comp_id_left]
      exact evalBraidGen_inv_right C X n i hi
  | inv_left i hi =>
      simp only [evalBraidWord, C.base.comp_id_left]
      exact evalBraidGen_inv_left C X n i hi
  | far_comm i j hi hj hfar =>
      simp only [evalBraidWord, C.base.comp_id_left]
      exact evalBraidGen_far_comm C X n i j hi hj hfar
  | yang_baxter i h1 h2 =>
      simp only [evalBraidWord, C.base.comp_id_left, C.base.comp_assoc]
      exact evalBraidGen_yang_baxter C X n i h1 h2

/-! ### Part 5: Non-Degenerate Positive Witness (`intPhaseBraiding`) -/

private theorem intPhase_comp_val {a b c : intPhaseBase.Obj}
    (g : intPhaseBase.Hom b c) (f : intPhaseBase.Hom a b) :
    (intPhaseBase.comp g f).1 = g.1 + f.1 := rfl

private theorem intPhase_tensorHom_val {a₁ b₁ a₂ b₂ : intPhaseBase.Obj}
    (f : intPhaseBase.Hom a₁ b₁) (g : intPhaseBase.Hom a₂ b₂) :
    (intPhaseBase.tensorHom f g).1 = f.1 + g.1 := rfl

private theorem intPhase_id_val (a : intPhaseBase.Obj) :
    (intPhaseBase.id a).1 = 0 := rfl

private theorem castHom_val_intPhase {a₁ a₂ b₁ b₂ : intPhaseBase.Obj}
    (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (f : intPhaseBase.Hom a₁ b₁) :
    (castHom intPhaseBase h₁ h₂ f).1 = f.1 := by
  cases h₁; cases h₂; rfl

private def intPhaseBraiding : Braiding intPhaseBase where
  braid (m n : Nat) := ⟨((m * n : Nat) : Int), Nat.add_comm m n⟩
  braidInv (m n : Nat) := ⟨-((m * n : Nat) : Int), Nat.add_comm n m⟩
  braid_inv_left (m n : Nat) := by
    apply Subtype.ext; dsimp [intPhaseBase]; omega
  braid_inv_right (m n : Nat) := by
    apply Subtype.ext; dsimp [intPhaseBase]; omega
  naturality f g := by
    cases f with | mk vf hf =>
    cases g with | mk vg hg =>
    subst hf; subst hg
    apply Subtype.ext; dsimp [intPhaseBase]; omega
  hexagon_left (m n p : Nat) := by
    apply Subtype.ext
    refine Eq.trans ?_ (castHom_val_intPhase _ _ _).symm
    refine Eq.trans (intPhase_comp_val _ _) ?_
    rw [castHom_val_intPhase]
    change (0 + ((m * p : Nat) : Int)) + (((m * n : Nat) : Int) + 0) = ((m * (n + p) : Nat) : Int)
    have hmul : m * (n + p) = m * n + m * p := Nat.mul_add m n p
    omega
  hexagon_right (m n p : Nat) := by
    apply Subtype.ext
    refine Eq.trans ?_ (castHom_val_intPhase _ _ _).symm
    refine Eq.trans (intPhase_comp_val _ _) ?_
    rw [castHom_val_intPhase]
    change (((m * p : Nat) : Int) + 0) + (0 + ((n * p : Nat) : Int)) = (((m + n) * p : Nat) : Int)
    have hmul : (m + n) * p = m * p + n * p := Nat.add_mul m n p
    omega

private theorem clause5 :
    ∃ b : Braiding intPhaseBase,
      let u : intPhaseBase.Obj := (1 : Nat)
      intPhaseBase.comp (b.braid u u) (b.braid u u) ≠ intPhaseBase.id (intPhaseBase.tensorObj u u) ∧
      evalBraidWord ⟨intPhaseBase, b⟩ u 2 [BraidGen.pos 0 (by decide), BraidGen.pos 0 (by decide)] ≠
        evalBraidWord ⟨intPhaseBase, b⟩ u 2 [] := by
  refine ⟨intPhaseBraiding, ?_, ?_⟩
  · intro heq
    have hv := congrArg Subtype.val heq
    dsimp [intPhaseBase, intPhaseBraiding] at hv
    omega
  · intro heq
    have hv := congrArg Subtype.val heq
    simp only [evalBraidWord, evalBraidGen, castHom, intPhaseBase, intPhaseBraiding] at hv
    omega

/-! ### Part 6: Non-Degenerate Negative Witness (`constBadBraid`) -/

private theorem clause6 :
    ∃ (c : (m n : intPhaseBase.Obj) →
          intPhaseBase.Hom (intPhaseBase.tensorObj m n) (intPhaseBase.tensorObj n m))
       (cInv : (m n : intPhaseBase.Obj) →
          intPhaseBase.Hom (intPhaseBase.tensorObj n m) (intPhaseBase.tensorObj m n)),
      let u : intPhaseBase.Obj := (1 : Nat)
      (∀ m n, intPhaseBase.comp (cInv m n) (c m n) = intPhaseBase.id (intPhaseBase.tensorObj m n)) ∧
      (∀ m n, intPhaseBase.comp (c m n) (cInv m n) = intPhaseBase.id (intPhaseBase.tensorObj n m)) ∧
      (∀ {m₁ n₁ m₂ n₂} (f : intPhaseBase.Hom m₁ n₁) (g : intPhaseBase.Hom m₂ n₂),
        intPhaseBase.comp (c n₁ n₂) (intPhaseBase.tensorHom f g) =
          intPhaseBase.comp (intPhaseBase.tensorHom g f) (c m₁ m₂)) ∧
      intPhaseBase.comp (intPhaseBase.tensorHom (intPhaseBase.id u) (c u u))
        (castHom intPhaseBase (intPhaseBase.tensorObj_assoc u u u)
          (intPhaseBase.tensorObj_assoc u u u)
          (intPhaseBase.tensorHom (c u u) (intPhaseBase.id u))) ≠
        castHom intPhaseBase rfl (intPhaseBase.tensorObj_assoc u u u)
          (c u (intPhaseBase.tensorObj u u)) := by
  refine ⟨fun m n => ⟨1, Nat.add_comm m n⟩, fun m n => ⟨-1, Nat.add_comm n m⟩,
    ?_, ?_, ?_, ?_⟩
  · intro m n; apply Subtype.ext; rfl
  · intro m n; apply Subtype.ext; rfl
  · intro m₁ n₁ m₂ n₂ f g; apply Subtype.ext; dsimp [intPhaseBase]; omega
  · intro heq
    have hv := congrArg Subtype.val heq
    dsimp [intPhaseBase, castHom] at hv
    omega

end OMA.P_mo_379176

/-- Complete constructive solution to `OMA.S_mo_379176.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_379176.main :=
  ⟨OMA.P_mo_379176.clause1,
   OMA.P_mo_379176.clause2,
   OMA.P_mo_379176.braided_yang_baxter,
   OMA.P_mo_379176.clause4,
   OMA.P_mo_379176.clause5,
   OMA.P_mo_379176.clause6⟩
