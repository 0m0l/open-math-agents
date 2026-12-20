import OMAStatements.S_mo_211876

namespace OMA_mo_211876_Proof

open OMA.S_mo_211876

/-! ### Helper lemmas for `cast2` -/

theorem cast2_rfl {C : Strict2Cat} {A B : C.Obj} {f g : C.Hom1 A B} (α : C.Hom2 f g) :
    cast2 rfl rfl α = α := rfl

theorem cast2_trans {C : Strict2Cat} {A B : C.Obj} {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom1 A B}
    (hf1 : f₁ = f₂) (hf2 : f₂ = f₃) (hg1 : g₁ = g₂) (hg2 : g₂ = g₃) (α : C.Hom2 f₁ g₁) :
    cast2 hf2 hg2 (cast2 hf1 hg1 α) = cast2 (hf1.trans hf2) (hg1.trans hg2) α := by
  cases hf1; cases hf2; cases hg1; cases hg2; rfl

theorem cast2_vcomp {C : Strict2Cat} {A B : C.Obj} {f₁ f₂ g h₁ h₂ : C.Hom1 A B}
    (hf : f₁ = f₂) (hh : h₁ = h₂) (β : C.Hom2 g h₁) (α : C.Hom2 f₁ g) :
    cast2 hf hh (C.vcomp β α) = C.vcomp (cast2 rfl hh β) (cast2 hf rfl α) := by
  cases hf; cases hh; rfl

theorem cast2_map2_oplax {C A : Strict2Cat} (G : NormalOplaxFunctor C A)
    {X Y : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom1 X Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom2 f₁ g₁) :
    G.map2 (cast2 hf hg α) = cast2 (congrArg G.map1 hf) (congrArg G.map1 hg) (G.map2 α) := by
  cases hf; cases hg; rfl

theorem cast2_eq_iff {C : Strict2Cat} {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom2 f₁ g₁) (β : C.Hom2 f₂ g₂) :
    cast2 hf hg α = β ↔ α = cast2 hf.symm hg.symm β := by
  cases hf; cases hg; exact Iff.rfl

/-! ### Part 1: Canonical Bilax Composite of Normal Lax `F` and Normal Oplax `G` -/

def bilaxComposite {A C : Strict2Cat} (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A) :
    NormalBilaxFunctor A A (fun X => G.obj (F.obj X)) where
  map1 f := G.map1 (F.map1 f)
  map2 α := G.map2 (F.map2 α)
  map2_id f := by rw [F.map2_id, G.map2_id]
  map2_vcomp β α := by rw [F.map2_vcomp, G.map2_vcomp]
  map1_id X := by rw [F.map1_id, G.map1_id]
  bin g f := G.map1 (C.comp1 (F.map1 g) (F.map1 f))
  tern h g f := G.map1 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
  toOplax g f := G.oplaxComp (F.map1 g) (F.map1 f)
  toLax g f := G.map2 (F.laxComp g f)
  ternToLeftBin h g f := G.map2 (C.hcomp (F.laxComp h g) (C.id2 (F.map1 f)))
  ternToRightBin h g f :=
    cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))).symm rfl
      (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f)))
  ternToLeftComp h g f := G.oplaxComp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)
  ternToRightComp h g f :=
    cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))).symm rfl
      (G.oplaxComp (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))
  lax_square h g f := by
    have h1 := congrArg G.map2 (F.laxComp_assoc h g f)
    rw [cast2_map2_oplax, G.map2_vcomp, G.map2_vcomp] at h1
    have h2 := (cast2_eq_iff (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)))
      (congrArg G.map1 (congrArg F.map1 (A.assoc1 h g f))) _ _).mp h1
    have h3 : cast2 rfl (congrArg (fun k => G.map1 (F.map1 k)) (A.assoc1 h g f))
        (A.vcomp (G.map2 (F.laxComp (A.comp1 h g) f))
          (G.map2 (C.hcomp (F.laxComp h g) (C.id2 (F.map1 f))))) =
        cast2 (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))).symm rfl
          (A.vcomp (G.map2 (F.laxComp h (A.comp1 g f)))
            (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f)))) := by
      have h4 := congrArg (cast2 rfl (congrArg (fun k => G.map1 (F.map1 k)) (A.assoc1 h g f))) h2
      rw [cast2_trans] at h4
      exact h4
    rw [h3, cast2_vcomp]
    rfl
  oplax_square h g f := by
    have h1 := G.oplaxComp_assoc (F.map1 h) (F.map1 g) (F.map1 f)
    have h2 := (cast2_eq_iff (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)))
      (A.assoc1 (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f))) _ _).mp h1
    have h3 := congrArg (cast2 rfl (A.assoc1 (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f)))) h2
    rw [cast2_trans] at h3
    rw [h3, cast2_vcomp]
    rfl

theorem part1 (A C : Strict2Cat) (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A) :
    ∃ H : NormalBilaxFunctor A A (fun X => G.obj (F.obj X)),
      (∀ (X Y : A.Obj) (f : A.Hom1 X Y), H.map1 f = G.map1 (F.map1 f)) ∧
      (∀ (X Y Z : A.Obj) (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
        H.bin g f = G.map1 (C.comp1 (F.map1 g) (F.map1 f))) ∧
      (∀ (W X Y Z : A.Obj) (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
        H.tern h g f = G.map1 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
  ⟨bilaxComposite F G, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-! ### Part 2: Exact Embeddings of Normal Lax and Normal Oplax Functors -/

def laxToBilax {A C : Strict2Cat} (F : NormalLaxFunctor A C) :
    NormalBilaxFunctor A C F.obj where
  map1 f := F.map1 f
  map2 α := F.map2 α
  map2_id := F.map2_id
  map2_vcomp := F.map2_vcomp
  map1_id := F.map1_id
  bin g f := C.comp1 (F.map1 g) (F.map1 f)
  tern h g f := C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)
  toOplax g f := C.id2 (C.comp1 (F.map1 g) (F.map1 f))
  toLax g f := F.laxComp g f
  ternToLeftBin h g f := C.hcomp (F.laxComp h g) (C.id2 (F.map1 f))
  ternToRightBin h g f :=
    cast2 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm rfl
      (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f))
  ternToLeftComp h g f := C.id2 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
  ternToRightComp h g f :=
    cast2 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f)).symm rfl
      (C.id2 (C.comp1 (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f))))
  lax_square h g f := by
    have h1 := F.laxComp_assoc h g f
    have h2 := (cast2_eq_iff (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))
      (congrArg F.map1 (A.assoc1 h g f)) _ _).mp h1
    have h3 := congrArg (cast2 rfl (congrArg F.map1 (A.assoc1 h g f))) h2
    rw [cast2_trans] at h3
    rw [h3, cast2_vcomp]
    rfl
  oplax_square h g f := by
    rw [C.hcomp_id2, C.hcomp_id2, C.vcomp_id2, C.id2_vcomp]
    have haux : ∀ {X Y : C.Obj} {u v : C.Hom1 X Y} (heq : u = v),
        cast2 rfl heq (C.id2 u) = cast2 heq.symm rfl (C.id2 v) := by
      intro _ _ _ _ heq; cases heq; rfl
    exact haux (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))

def oplaxToBilax {A C : Strict2Cat} (G : NormalOplaxFunctor A C) :
    NormalBilaxFunctor A C G.obj where
  map1 f := G.map1 f
  map2 α := G.map2 α
  map2_id := G.map2_id
  map2_vcomp := G.map2_vcomp
  map1_id := G.map1_id
  bin g f := G.map1 (A.comp1 g f)
  tern h g f := G.map1 (A.comp1 (A.comp1 h g) f)
  toOplax g f := G.oplaxComp g f
  toLax g f := C.id2 (G.map1 (A.comp1 g f))
  ternToLeftBin h g f := C.id2 (G.map1 (A.comp1 (A.comp1 h g) f))
  ternToRightBin h g f :=
    cast2 (congrArg G.map1 (A.assoc1 h g f)).symm rfl
      (C.id2 (G.map1 (A.comp1 h (A.comp1 g f))))
  ternToLeftComp h g f := G.oplaxComp (A.comp1 h g) f
  ternToRightComp h g f :=
    cast2 (congrArg G.map1 (A.assoc1 h g f)).symm rfl
      (G.oplaxComp h (A.comp1 g f))
  lax_square h g f := by
    rw [C.vcomp_id2, C.id2_vcomp]
    have haux : ∀ {X Y : C.Obj} {u v : C.Hom1 X Y} (heq : u = v),
        cast2 rfl heq (C.id2 u) = cast2 heq.symm rfl (C.id2 v) := by
      intro _ _ _ _ heq; cases heq; rfl
    exact haux (congrArg G.map1 (A.assoc1 h g f))
  oplax_square h g f := by
    have h1 := G.oplaxComp_assoc h g f
    have h2 := (cast2_eq_iff (congrArg G.map1 (A.assoc1 h g f))
      (C.assoc1 (G.map1 h) (G.map1 g) (G.map1 f)) _ _).mp h1
    have h3 := congrArg (cast2 rfl (C.assoc1 (G.map1 h) (G.map1 g) (G.map1 f))) h2
    rw [cast2_trans] at h3
    rw [h3, cast2_vcomp]
    rfl

theorem part2_lax (A C : Strict2Cat) (F : NormalLaxFunctor A C) :
    ∃ H : NormalBilaxFunctor A C F.obj,
      (∀ (X Y : A.Obj) (f : A.Hom1 X Y), H.map1 f = F.map1 f) ∧
      IsLaxFaceTrivial H :=
  ⟨laxToBilax F, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem part2_oplax (A C : Strict2Cat) (G : NormalOplaxFunctor A C) :
    ∃ H : NormalBilaxFunctor A C G.obj,
      (∀ (X Y : A.Obj) (f : A.Hom1 X Y), H.map1 f = G.map1 f) ∧
      IsOplaxFaceTrivial H :=
  ⟨oplaxToBilax G, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ### Part 3: Gray's 2-Comma / Opclivage Bijection -/

def phiMap {A C : Strict2Cat} (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A)
    (S : OpClivageAssignment F G) : BilaxUnitTrans F G where
  comp X := S.onObj (C.id1 (F.obj X))
  cell f := cast2 (S.pres_opclivage (F.map1 f)) rfl (S.onBase f)
  cell_id X := by
    rw [cast2_trans]
    exact S.onBase_id X
  cell_bilax g f := S.onBase_comp g f

theorem psi_id_eq {A C : Strict2Cat} (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A)
    (η : BilaxUnitTrans F G) (X : A.Obj) :
    A.comp1 (G.map1 (C.id1 (F.obj X))) (η.comp X) = η.comp X :=
  (congrArg (fun k => A.comp1 k (η.comp X)) (G.map1_id (F.obj X))).trans (A.id1_comp1 (η.comp X))

def psiMap {A C : Strict2Cat} (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A)
    (η : BilaxUnitTrans F G) : OpClivageAssignment F G where
  onObj {X _} h := A.comp1 (G.map1 h) (η.comp X)
  pres_opclivage {X _} h :=
    congrArg (A.comp1 (G.map1 h)) (psi_id_eq F G η X).symm
  onBase {X Y} f :=
    cast2 rfl (congrArg (fun k => A.comp1 k f) (psi_id_eq F G η Y).symm) (η.cell f)
  onBase_id X := by
    have haux : ∀ {P Q : A.Obj} {u₁ u₂ v₁ v₂ w : A.Hom1 P Q}
        (hu1 : u₁ = u₂) (hu2 : u₂ = w) (hv1 : v₁ = v₂) (hv2 : v₂ = w) (α : A.Hom2 u₁ v₁),
        cast2 hu2 hv2 (cast2 hu1 hv1 α) = cast2 (hu1.trans hu2) (hv1.trans hv2) α :=
      fun hu1 hu2 hv1 hv2 α => cast2_trans hu1 hu2 hv1 hv2 α
    have hstep : ∀ {P Q : A.Obj} {u v w : A.Hom1 P Q}
        (h1 : u = w) (h2 : v = w) (α : A.Hom2 u v),
        cast2 h1 h2 α = A.id2 w →
        ∀ {w' : A.Hom1 P Q} (hw : w' = w),
          cast2 (h1.trans hw.symm) (h2.trans hw.symm) α = A.id2 w' := by
      intro _ _ _ _ _ h1 h2 α hα w' hw
      cases hw; exact hα
    rw [cast2_trans]
    have h1 := η.cell_id X
    have h2 := hstep _ _ (η.cell (A.id1 X)) h1 (psi_id_eq F G η X)
    exact h2
  onBase_comp {X Y Z} g f := by
    have haux : ∀ (cX : A.Hom1 X (G.obj (F.obj X))) (cY : A.Hom1 Y (G.obj (F.obj Y)))
        (cZ : A.Hom1 Z (G.obj (F.obj Z)))
        (hX : cX = η.comp X) (hY : cY = η.comp Y) (hZ : cZ = η.comp Z),
        A.vcomp
          (cast2 (A.assoc1 (G.map1 (F.map1 g)) cY f)
            (A.assoc1 cZ g f)
            (A.hcomp
              (cast2 (congrArg (A.comp1 (G.map1 (F.map1 g))) hY.symm) rfl
                (cast2 rfl (congrArg (fun k => A.comp1 k g) hZ.symm) (η.cell g)))
              (A.id2 f)))
          (A.vcomp
            (cast2 (A.assoc1 (G.map1 (F.map1 g)) (G.map1 (F.map1 f)) cX).symm rfl
              (A.hcomp (A.id2 (G.map1 (F.map1 g)))
                (cast2 (congrArg (A.comp1 (G.map1 (F.map1 f))) hX.symm) rfl
                  (cast2 rfl (congrArg (fun k => A.comp1 k f) hY.symm) (η.cell f)))))
            (A.hcomp (G.oplaxComp (F.map1 g) (F.map1 f)) (A.id2 cX))) =
        A.vcomp
          (cast2 (congrArg (A.comp1 (G.map1 (F.map1 (A.comp1 g f)))) hX.symm) rfl
            (cast2 rfl (congrArg (fun k => A.comp1 k (A.comp1 g f)) hZ.symm) (η.cell (A.comp1 g f))))
          (A.hcomp (G.map2 (F.laxComp g f)) (A.id2 cX)) := by
      intro cX cY cZ hX hY hZ
      cases hX; cases hY; cases hZ
      exact η.cell_bilax g f
    exact haux _ _ _ (psi_id_eq F G η X) (psi_id_eq F G η Y) (psi_id_eq F G η Z)

theorem opClivage_ext {A C : Strict2Cat} {F : NormalLaxFunctor A C} {G : NormalOplaxFunctor C A}
    {S₁ S₂ : OpClivageAssignment F G}
    (hObj : ∀ {X : A.Obj} {W : C.Obj} (h : C.Hom1 (F.obj X) W), S₁.onObj h = S₂.onObj h)
    (hBase : ∀ {X Y : A.Obj} (f : A.Hom1 X Y),
      cast2 (hObj (F.map1 f)) (congrArg (fun k => A.comp1 k f) (hObj (C.id1 (F.obj Y)))) (S₁.onBase f) =
      S₂.onBase f) : S₁ = S₂ := by
  cases S₁ with
  | mk onObj1 pres1 onBase1 id1 comp1 =>
    cases S₂ with
    | mk onObj2 pres2 onBase2 id2 comp2 =>
      have h1 : @onObj1 = @onObj2 := by
        funext X W h; exact hObj h
      subst h1
      have h2 : @onBase1 = @onBase2 := by
        funext X Y f; exact hBase f
      subst h2
      rfl

theorem bilaxUnit_ext {A C : Strict2Cat} {F : NormalLaxFunctor A C} {G : NormalOplaxFunctor C A}
    {η₁ η₂ : BilaxUnitTrans F G}
    (hComp : ∀ X : A.Obj, η₁.comp X = η₂.comp X)
    (hCell : ∀ {X Y : A.Obj} (f : A.Hom1 X Y),
      cast2 (congrArg (A.comp1 (G.map1 (F.map1 f))) (hComp X))
            (congrArg (fun k => A.comp1 k f) (hComp Y)) (η₁.cell f) = η₂.cell f) : η₁ = η₂ := by
  cases η₁ with
  | mk comp1 cell1 id1 bilax1 =>
    cases η₂ with
    | mk comp2 cell2 id2 bilax2 =>
      have h1 : comp1 = comp2 := funext hComp
      subst h1
      have h2 : @cell1 = @cell2 := by
        funext X Y f; exact hCell f
      subst h2
      rfl

theorem cast2_triple {C : Strict2Cat} {A B : C.Obj} {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom1 A B}
    (hf1 : f₁ = f₂) (hf2 : f₂ = f₃) (hf3 : f₃ = f₁)
    (hg1 : g₁ = g₂) (hg2 : g₂ = g₃) (hg3 : g₃ = g₁) (α : C.Hom2 f₁ g₁) :
    cast2 hf3 hg3 (cast2 hf2 hg2 (cast2 hf1 hg1 α)) = α := by
  cases hf1; cases hf2; cases hg1; cases hg2; rfl

theorem part3 (A C : Strict2Cat) (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A) :
    ∃ Φ : OpClivageAssignment F G → BilaxUnitTrans F G, IsBijective Φ := by
  refine ⟨phiMap F G, psiMap F G, fun S => ?_, fun η => ?_⟩
  · apply opClivage_ext (fun h => (S.pres_opclivage h).symm)
    intro X Y f
    dsimp only [psiMap, phiMap]
    exact cast2_triple _ _ _ _ _ _ (S.onBase f)
  · apply bilaxUnit_ext (fun X => psi_id_eq F G η X)
    intro X Y f
    dsimp only [phiMap, psiMap]
    exact cast2_triple _ _ _ _ _ _ (η.cell f)

/-! ### Part 4: Concrete Benchmark on `mon2Cat` -/

theorem part4 :
    ∃ H : NormalBilaxFunctor mon2Cat mon2Cat (fun _ => ()),
      (∀ (f : mon2Cat.Hom1 () ()), H.map1 f = benchOplax.map1 (benchLax.map1 f)) ∧
      (∀ (g f : mon2Cat.Hom1 () ()),
        H.bin g f = benchOplax.map1 (mon2Cat.comp1 (benchLax.map1 g) (benchLax.map1 f))) ∧
      ¬ IsLaxFaceTrivial H ∧
      ¬ IsOplaxFaceTrivial H ∧
      H.bin (X := ()) (Y := ()) (Z := ()) (1 : Nat) (1 : Nat) = (3 : Nat) ∧
      mon2Cat.comp1 (H.map1 (X := ()) (Y := ()) (1 : Nat))
        (H.map1 (X := ()) (Y := ()) (1 : Nat)) = (4 : Nat) ∧
      H.map1 (X := ()) (Y := ()) (mon2Cat.comp1 (A := ()) (B := ()) (C := ()) (1 : Nat) (1 : Nat)) =
        (5 : Nat) := by
  let H := bilaxComposite benchLax benchOplax
  refine ⟨H, fun _ => rfl, fun _ _ => rfl, ?_, ?_, rfl, rfl, rfl⟩
  · intro hTriv
    rcases hTriv (X := ()) (Y := ()) (Z := ()) (1 : Nat) (1 : Nat) with ⟨heq, _⟩
    have : (3 : Nat) = 4 := heq
    cases this
  · intro hTriv
    rcases hTriv (X := ()) (Y := ()) (Z := ()) (1 : Nat) (1 : Nat) with ⟨heq, _⟩
    have : (3 : Nat) = 5 := heq
    cases this

end OMA_mo_211876_Proof

theorem OMA.solution : type_of% @OMA.S_mo_211876.main :=
  ⟨OMA_mo_211876_Proof.part1,
   OMA_mo_211876_Proof.part2_lax,
   OMA_mo_211876_Proof.part2_oplax,
   OMA_mo_211876_Proof.part3,
   OMA_mo_211876_Proof.part4⟩
