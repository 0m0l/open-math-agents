import Mathlib

/-!
# Classifying topos of the theory of commutative rings

Source: https://mathoverflow.net/q/357586 (comment by Simon Henry on the question, stating that
the theory of all commutative rings is classified by the category of functors from finitely
presented commutative rings to sets).

We formalize:
- The small category `FPPres` of explicit finite presentations of commutative rings
  `ℤ[X₀, …, X_{n-1}] / (f₀, …, f_{m-1})` with ring homomorphisms as morphisms.
- The universal commutative ring functor `univRingFunctor : FPPres ⥤ Type 0`, sending each
  presentation to its underlying ring, equipped with its canonical ring-operation natural
  transformations `zeroNat`, `oneNat`, `negNat`, `addNat`, `mulNat`.
- The category `GeomMorph C J` of geometric morphisms from a Grothendieck topos
  `Sheaf J (Type 0)` on a small site `(C, J)` to the presheaf topos `FPPres ⥤ Type 0`
  (adjunctions `pullback ⊣ pushforward` with `pullback` preserving finite limits, and natural
  transformations `f.pullback ⟶ g.pullback` as morphisms).
- The canonical evaluation functor `evalU C J : GeomMorph C J ⥤ Sheaf J CommRingCat.{0}`,
  sending a geometric morphism `f` to the sheaf of commutative rings whose sections over `c`
  are `f.pullback.obj univRingFunctor` at `c` with operations transported along `f.pullback`
  preserving finite limits, and sending `α : f.pullback ⟶ g.pullback` to `α.app univRingFunctor`.

We state:
1. `FPPres.toCommRing : FPPres ⥤ CommRingCat.{0}` is fully faithful and its essential image is
   precisely `{R : CommRingCat.{0} | Algebra.FinitePresentation ℤ R}`.
2. For every small site `(C, J)`, `evalU C J : GeomMorph C J ⥤ Sheaf J CommRingCat.{0}` is an
   equivalence of categories.

We do not formalize classifying toposes of other theories or the geometric interpretation of
Grothendieck topologies not containing the Zariski topology asked for in the main question body.

Credit: @yhay81
-/

namespace OMA.S_mo_357586

open CategoryTheory CategoryTheory.Limits Opposite

/-- An explicit finite presentation `ℤ[X₀, …, X_{n-1}] / (f₀, …, f_{m-1})` of a commutative ring. -/
structure FPPres : Type 0 where
  n : ℕ
  m : ℕ
  rels : Fin m → MvPolynomial (Fin n) ℤ

/-- The commutative ring presented by `p : FPPres`. -/
noncomputable def FPPres.ring (p : FPPres) : CommRingCat.{0} :=
  CommRingCat.of (MvPolynomial (Fin p.n) ℤ ⧸ Ideal.span (Set.range p.rels))

/-- Category structure on `FPPres`, with morphisms being ring homomorphisms between presented rings. -/
noncomputable instance : Category.{0} FPPres where
  Hom p q := p.ring ⟶ q.ring
  id p := 𝟙 p.ring
  comp f g := f ≫ g

/-- The inclusion functor from `FPPres` into `CommRingCat.{0}`. -/
noncomputable def FPPres.toCommRing : FPPres ⥤ CommRingCat.{0} where
  obj p := p.ring
  map f := f

/-- The underlying functor of the universal commutative ring in `FPPres ⥤ Type 0`. -/
noncomputable def univRingFunctor : FPPres ⥤ Type 0 :=
  FPPres.toCommRing ⋙ forget CommRingCat.{0}

/-- First projection from `univRingFunctor ⨯ univRingFunctor`. -/
noncomputable def uFst : univRingFunctor ⨯ univRingFunctor ⟶ univRingFunctor := prod.fst

/-- Second projection from `univRingFunctor ⨯ univRingFunctor`. -/
noncomputable def uSnd : univRingFunctor ⨯ univRingFunctor ⟶ univRingFunctor := prod.snd

/-- The zero operation `⊤_ ⟶ univRingFunctor`. -/
noncomputable def zeroNat : (⊤_ (FPPres ⥤ Type 0)) ⟶ univRingFunctor where
  app p := TypeCat.ofHom fun _ => (0 : p.ring)
  naturality _ _ f := by ext _; exact (map_zero f.hom).symm

/-- The one operation `⊤_ ⟶ univRingFunctor`. -/
noncomputable def oneNat : (⊤_ (FPPres ⥤ Type 0)) ⟶ univRingFunctor where
  app p := TypeCat.ofHom fun _ => (1 : p.ring)
  naturality _ _ f := by ext _; exact (map_one f.hom).symm

/-- The negation operation `univRingFunctor ⟶ univRingFunctor`. -/
noncomputable def negNat : univRingFunctor ⟶ univRingFunctor where
  app p := TypeCat.ofHom fun x => @Neg.neg p.ring _ x
  naturality p q f := by
    apply ConcreteCategory.hom_ext; intro x
    have hL : (univRingFunctor.map f ≫ TypeCat.ofHom fun y => @Neg.neg q.ring _ y) x =
        @Neg.neg q.ring _ (f.hom x) := rfl
    have hR : ((TypeCat.ofHom fun y => @Neg.neg p.ring _ y) ≫ univRingFunctor.map f) x =
        f.hom (@Neg.neg p.ring _ x) := rfl
    have hmn : f.hom (@Neg.neg p.ring _ (show p.ring from x)) = @Neg.neg q.ring _ (f.hom (show p.ring from x)) :=
      map_neg f.hom (show p.ring from x)
    exact hL.trans (hmn.symm.trans hR.symm)

/-- The addition operation `univRingFunctor ⨯ univRingFunctor ⟶ univRingFunctor`. -/
noncomputable def addNat : univRingFunctor ⨯ univRingFunctor ⟶ univRingFunctor where
  app p := TypeCat.ofHom fun x => @Add.add p.ring _ (uFst.app p x) (uSnd.app p x)
  naturality p q f := by
    apply ConcreteCategory.hom_ext; intro x
    have h1 : uFst.app q ((univRingFunctor ⨯ univRingFunctor).map f x) =
        f.hom (uFst.app p x) :=
      congrArg (fun m => m x) (uFst.naturality f)
    have h2 : uSnd.app q ((univRingFunctor ⨯ univRingFunctor).map f x) =
        f.hom (uSnd.app p x) :=
      congrArg (fun m => m x) (uSnd.naturality f)
    have hL : ((univRingFunctor ⨯ univRingFunctor).map f ≫
        TypeCat.ofHom fun y => @Add.add q.ring _ (uFst.app q y) (uSnd.app q y)) x =
        @Add.add q.ring _ (uFst.app q ((univRingFunctor ⨯ univRingFunctor).map f x))
          (uSnd.app q ((univRingFunctor ⨯ univRingFunctor).map f x)) := rfl
    have hR : ((TypeCat.ofHom fun y => @Add.add p.ring _ (uFst.app p y) (uSnd.app p y)) ≫
        univRingFunctor.map f) x =
        f.hom (@Add.add p.ring _ (uFst.app p x) (uSnd.app p x)) := rfl
    have hM : @Add.add q.ring _ (uFst.app q ((univRingFunctor ⨯ univRingFunctor).map f x)) (uSnd.app q ((univRingFunctor ⨯ univRingFunctor).map f x)) = f.hom (@Add.add p.ring _ (uFst.app p x) (uSnd.app p x)) := by
      rw [h1, h2]; exact (map_add f.hom (show p.ring from uFst.app p x) (show p.ring from uSnd.app p x)).symm
    exact hL.trans (hM.trans hR.symm)

/-- The multiplication operation `univRingFunctor ⨯ univRingFunctor ⟶ univRingFunctor`. -/
noncomputable def mulNat : univRingFunctor ⨯ univRingFunctor ⟶ univRingFunctor where
  app p := TypeCat.ofHom fun x => @Mul.mul p.ring _ (uFst.app p x) (uSnd.app p x)
  naturality p q f := by
    apply ConcreteCategory.hom_ext; intro x
    have h1 : uFst.app q ((univRingFunctor ⨯ univRingFunctor).map f x) =
        f.hom (uFst.app p x) :=
      congrArg (fun m => m x) (uFst.naturality f)
    have h2 : uSnd.app q ((univRingFunctor ⨯ univRingFunctor).map f x) =
        f.hom (uSnd.app p x) :=
      congrArg (fun m => m x) (uSnd.naturality f)
    have hL : ((univRingFunctor ⨯ univRingFunctor).map f ≫
        TypeCat.ofHom fun y => @Mul.mul q.ring _ (uFst.app q y) (uSnd.app q y)) x =
        @Mul.mul q.ring _ (uFst.app q ((univRingFunctor ⨯ univRingFunctor).map f x))
          (uSnd.app q ((univRingFunctor ⨯ univRingFunctor).map f x)) := rfl
    have hR : ((TypeCat.ofHom fun y => @Mul.mul p.ring _ (uFst.app p y) (uSnd.app p y)) ≫
        univRingFunctor.map f) x =
        f.hom (@Mul.mul p.ring _ (uFst.app p x) (uSnd.app p x)) := rfl
    have hM : @Mul.mul q.ring _ (uFst.app q ((univRingFunctor ⨯ univRingFunctor).map f x)) (uSnd.app q ((univRingFunctor ⨯ univRingFunctor).map f x)) = f.hom (@Mul.mul p.ring _ (uFst.app p x) (uSnd.app p x)) := by
      rw [h1, h2]; exact (map_mul f.hom (show p.ring from uFst.app p x) (show p.ring from uSnd.app p x)).symm
    exact hL.trans (hM.trans hR.symm)

/-- A geometric morphism from `Sheaf J (Type 0)` to `FPPres ⥤ Type 0`. -/
structure GeomMorph (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) : Type 1 where
  pullback : (FPPres ⥤ Type 0) ⥤ Sheaf J (Type 0)
  pushforward : Sheaf J (Type 0) ⥤ (FPPres ⥤ Type 0)
  adj : pullback ⊣ pushforward
  preservesFiniteLimits : PreservesFiniteLimits pullback

noncomputable instance (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    Category.{1} (GeomMorph C J) where
  Hom f g := f.pullback ⟶ g.pullback
  id f := 𝟙 f.pullback
  comp α β := α ≫ β

/-- Helper: unique element of `F.obj ⊤_` when `F` preserves finite limits. -/
noncomputable def termElem (F : (FPPres ⥤ Type 0) ⥤ Type 0) (hF : PreservesFiniteLimits F) :
    F.obj (⊤_ (FPPres ⥤ Type 0)) :=
  letI : PreservesFiniteLimits F := hF
  let hc := isLimitOfPreserves F terminalIsTerminal
  let ht : IsTerminal (F.obj (⊤_ (FPPres ⥤ Type 0))) :=
    IsTerminal.ofUniqueHom
      (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
      (fun Y m => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
  (Types.isTerminalEquivUnique _ ht).default

/-- Helper: binary cone over `pair univRingFunctor univRingFunctor ⋙ F`. -/
noncomputable def pairCone (F : (FPPres ⥤ Type 0) ⥤ Type 0)
    (a b : F.obj univRingFunctor) : Cone (pair univRingFunctor univRingFunctor ⋙ F) where
  pt := PUnit.{1}
  π :=
    { app := fun j =>
        match j with
        | ⟨WalkingPair.left⟩ => TypeCat.ofHom fun _ => a
        | ⟨WalkingPair.right⟩ => TypeCat.ofHom fun _ => b
      naturality := fun j₁ j₂ h => by
        rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩
        have hh : j₁ = j₂ := Discrete.eq_of_hom h
        subst hh
        have h1 : h = 𝟙 _ := Subsingleton.elim _ _
        subst h1
        cases j₁ <;> ext _ <;> simp }

/-- Helper: pairing map `F.obj U × F.obj U → F.obj (U ⨯ U)` when `F` preserves finite limits. -/
noncomputable def pairElem (F : (FPPres ⥤ Type 0) ⥤ Type 0) (hF : PreservesFiniteLimits F)
    (a b : F.obj univRingFunctor) : F.obj (univRingFunctor ⨯ univRingFunctor) :=
  letI : PreservesFiniteLimits F := hF
  let hc := isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)
  hc.lift (pairCone F a b) PUnit.unit

/-- Helper: binary cone over `pair (univRingFunctor ⨯ univRingFunctor) univRingFunctor ⋙ F`. -/
noncomputable def tripleCone (F : (FPPres ⥤ Type 0) ⥤ Type 0)
    (u : F.obj (univRingFunctor ⨯ univRingFunctor)) (c : F.obj univRingFunctor) :
    Cone (pair (univRingFunctor ⨯ univRingFunctor) univRingFunctor ⋙ F) where
  pt := PUnit.{1}
  π :=
    { app := fun j =>
        match j with
        | ⟨WalkingPair.left⟩ => TypeCat.ofHom fun _ => u
        | ⟨WalkingPair.right⟩ => TypeCat.ofHom fun _ => c
      naturality := fun j₁ j₂ h => by
        rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩
        have hh : j₁ = j₂ := Discrete.eq_of_hom h
        subst hh
        have h1 : h = 𝟙 _ := Subsingleton.elim _ _
        subst h1
        cases j₁ <;> ext _ <;> simp }

/-- Helper: triple map into `F.obj ((U ⨯ U) ⨯ U)` when `F` preserves finite limits. -/
noncomputable def tripleElem (F : (FPPres ⥤ Type 0) ⥤ Type 0) (hF : PreservesFiniteLimits F)
    (a b c : F.obj univRingFunctor) :
    F.obj ((univRingFunctor ⨯ univRingFunctor) ⨯ univRingFunctor) :=
  letI : PreservesFiniteLimits F := hF
  let hc := isLimitOfPreserves F (prodIsProd (univRingFunctor ⨯ univRingFunctor) univRingFunctor)
  hc.lift (tripleCone F (pairElem F hF a b) c) PUnit.unit

/-- Helper: commutative ring structure on `F.obj univRingFunctor` when `F` preserves finite limits. -/
noncomputable def mapUnivRingInst (F : (FPPres ⥤ Type 0) ⥤ Type 0) (hF : PreservesFiniteLimits F) :
    CommRing (F.obj univRingFunctor) :=
  letI : PreservesFiniteLimits F := hF
  let ht := isLimitOfPreserves F terminalIsTerminal
  let hP := isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)
  let hP3 := isLimitOfPreserves F (prodIsProd (univRingFunctor ⨯ univRingFunctor) univRingFunctor)
  have hterm : ∀ {X : FPPres ⥤ Type 0} (x : F.obj X),
      F.map (terminal.from X) x = termElem F hF := fun {X} x => by
    have hsec : IsTerminal (F.obj (⊤_ (FPPres ⥤ Type 0))) :=
      IsTerminal.ofUniqueHom
        (fun Y => ht.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
        (fun Y m => ht.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
    exact ((Types.isTerminalEquivUnique _ hsec).uniq _).trans
      ((Types.isTerminalEquivUnique _ hsec).uniq _).symm
  have hpair_eq : ∀ {x y : F.obj (univRingFunctor ⨯ univRingFunctor)},
      F.map uFst x = F.map uFst y →
      F.map uSnd x = F.map uSnd y → x = y := fun {x y} h1 h2 => by
    have hm : (TypeCat.ofHom fun (_ : PUnit.{1}) => x) = (TypeCat.ofHom fun _ => y) :=
      hP.hom_ext fun j => by
        rcases j with ⟨j⟩
        cases j
        · ext _; exact h1
        · ext _; exact h2
    exact congrArg (fun m => m PUnit.unit) hm
  have hfst : ∀ a b, F.map uFst (pairElem F hF a b) = a := fun a b => by
    have hf := hP.fac (pairCone F a b) ⟨WalkingPair.left⟩
    exact congrArg (fun m => m PUnit.unit) hf
  have hsnd : ∀ a b, F.map uSnd (pairElem F hF a b) = b := fun a b => by
    have hf := hP.fac (pairCone F a b) ⟨WalkingPair.right⟩
    exact congrArg (fun m => m PUnit.unit) hf
  have hlift : ∀ {X : FPPres ⥤ Type 0} (u v : X ⟶ univRingFunctor) (x : F.obj X),
      F.map (prod.lift u v) x = pairElem F hF (F.map u x) (F.map v x) := fun {X} u v x => by
    apply hpair_eq
    · rw [hfst, ← types_comp_apply (F.map _), ← F.map_comp]
      exact congrArg (fun m => F.map m x) (prod.lift_fst u v)
    · rw [hsnd, ← types_comp_apply (F.map _), ← F.map_comp]
      exact congrArg (fun m => F.map m x) (prod.lift_snd u v)
  let p3Fst : (univRingFunctor ⨯ univRingFunctor) ⨯ univRingFunctor ⟶
      univRingFunctor ⨯ univRingFunctor := prod.fst
  let p3Snd : (univRingFunctor ⨯ univRingFunctor) ⨯ univRingFunctor ⟶ univRingFunctor := prod.snd
  have hf3_fst : ∀ a b c, F.map p3Fst (tripleElem F hF a b c) = pairElem F hF a b := fun a b c => by
    have hf := hP3.fac (tripleCone F (pairElem F hF a b) c) ⟨WalkingPair.left⟩
    exact congrArg (fun m => m PUnit.unit) hf
  have hf3_snd : ∀ a b c, F.map p3Snd (tripleElem F hF a b c) = c := fun a b c => by
    have hf := hP3.fac (tripleCone F (pairElem F hF a b) c) ⟨WalkingPair.right⟩
    exact congrArg (fun m => m PUnit.unit) hf
  have hmap_nat : ∀ {X : FPPres ⥤ Type 0} (u v : X ⟶ univRingFunctor) (x : F.obj X),
      u = v → F.map u x = F.map v x := fun _ _ _ h => congrArg (fun m => F.map m _) h
  have hlf : ∀ {X : FPPres ⥤ Type 0} (u v : X ⟶ univRingFunctor) (p : FPPres) (y : X.obj p),
      uFst.app p ((prod.lift u v).app p y) = u.app p y := fun u v p y =>
    congrArg (fun m => m.app p y) (prod.lift_fst u v)
  have hls : ∀ {X : FPPres ⥤ Type 0} (u v : X ⟶ univRingFunctor) (p : FPPres) (y : X.obj p),
      uSnd.app p ((prod.lift u v).app p y) = v.app p y := fun u v p y =>
    congrArg (fun m => m.app p y) (prod.lift_snd u v)
  have ha_lift : ∀ {X : FPPres ⥤ Type 0} (u v : X ⟶ univRingFunctor) (p : FPPres) (y : X.obj p),
      (prod.lift u v ≫ addNat).app p y = @Add.add p.ring _ (u.app p y) (v.app p y) := fun u v p y => by
    change @Add.add p.ring _ (uFst.app p ((prod.lift u v).app p y)) (uSnd.app p ((prod.lift u v).app p y)) = _
    rw [hlf, hls]
  have hm_lift : ∀ {X : FPPres ⥤ Type 0} (u v : X ⟶ univRingFunctor) (p : FPPres) (y : X.obj p),
      (prod.lift u v ≫ mulNat).app p y = @Mul.mul p.ring _ (u.app p y) (v.app p y) := fun u v p y => by
    change @Mul.mul p.ring _ (uFst.app p ((prod.lift u v).app p y)) (uSnd.app p ((prod.lift u v).app p y)) = _
    rw [hlf, hls]
  let z : F.obj univRingFunctor := F.map zeroNat (termElem F hF)
  let o : F.obj univRingFunctor := F.map oneNat (termElem F hF)
  let ng : F.obj univRingFunctor → F.obj univRingFunctor := fun a => F.map negNat a
  let ad : F.obj univRingFunctor → F.obj univRingFunctor → F.obj univRingFunctor :=
    fun a b => F.map addNat (pairElem F hF a b)
  let ml : F.obj univRingFunctor → F.obj univRingFunctor → F.obj univRingFunctor :=
    fun a b => F.map mulNat (pairElem F hF a b)
  { zero := z
    one := o
    neg := ng
    add := ad
    mul := ml
    sub := fun a b => ad a (ng b)
    sub_eq_add_neg := fun _ _ => rfl
    add_assoc := fun a b c => by
      let x := tripleElem F hF a b c
      have hL : F.map (prod.lift (p3Fst ≫ addNat) p3Snd ≫ addNat) x = ad (ad a b) c := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hf3_snd]
      have hR : F.map (prod.lift (p3Fst ≫ uFst)
          (prod.lift (p3Fst ≫ uSnd) p3Snd ≫ addNat) ≫ addNat) x = ad a (ad b c) := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hfst,
          F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hsnd, hf3_snd]
      refine hL.symm.trans ((hmap_nat _ _ x ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [ha_lift, ha_lift, NatTrans.comp_app, types_comp_apply, ha_lift]
      exact @add_assoc p.ring _ _ _ _
    zero_add := fun a => by
      have hL : F.map (prod.lift (terminal.from _ ≫ zeroNat) (𝟙 _) ≫ addNat) a = ad z a := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hterm, F.map_id]; rfl
      refine hL.symm.trans ((hmap_nat _ (𝟙 _) a ?_).trans (by rw [F.map_id]; rfl))
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [ha_lift]; exact @zero_add p.ring _ y
    add_zero := fun a => by
      have hL : F.map (prod.lift (𝟙 _) (terminal.from _ ≫ zeroNat) ≫ addNat) a = ad a z := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hterm, F.map_id]; rfl
      refine hL.symm.trans ((hmap_nat _ (𝟙 _) a ?_).trans (by rw [F.map_id]; rfl))
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [ha_lift]; exact @add_zero p.ring _ y
    add_comm := fun a b => by
      let x := pairElem F hF a b
      have hR : F.map (prod.lift uSnd uFst ≫ addNat) x = ad b a := by
        rw [F.map_comp, types_comp_apply, hlift, hsnd, hfst]
      refine (hmap_nat addNat _ x ?_).trans hR
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [ha_lift]; exact @add_comm p.ring _ (uFst.app p y) (uSnd.app p y)
    neg_add_cancel := fun a => by
      have hL : F.map (prod.lift negNat (𝟙 _) ≫ addNat) a = ad (ng a) a := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_id]; rfl
      have hR : F.map (terminal.from _ ≫ zeroNat) a = z := by
        rw [F.map_comp, types_comp_apply, hterm]
      refine hL.symm.trans ((hmap_nat _ _ a ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [ha_lift]; exact @neg_add_cancel p.ring _ y
    mul_assoc := fun a b c => by
      let x := tripleElem F hF a b c
      have hL : F.map (prod.lift (p3Fst ≫ mulNat) p3Snd ≫ mulNat) x = ml (ml a b) c := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hf3_snd]
      have hR : F.map (prod.lift (p3Fst ≫ uFst)
          (prod.lift (p3Fst ≫ uSnd) p3Snd ≫ mulNat) ≫ mulNat) x = ml a (ml b c) := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hfst,
          F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hsnd, hf3_snd]
      refine hL.symm.trans ((hmap_nat _ _ x ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift, hm_lift, NatTrans.comp_app, types_comp_apply, hm_lift]
      exact @mul_assoc p.ring _ _ _ _
    one_mul := fun a => by
      have hL : F.map (prod.lift (terminal.from _ ≫ oneNat) (𝟙 _) ≫ mulNat) a = ml o a := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hterm, F.map_id]; rfl
      refine hL.symm.trans ((hmap_nat _ (𝟙 _) a ?_).trans (by rw [F.map_id]; rfl))
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift]; exact @one_mul p.ring _ y
    mul_one := fun a => by
      have hL : F.map (prod.lift (𝟙 _) (terminal.from _ ≫ oneNat) ≫ mulNat) a = ml a o := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hterm, F.map_id]; rfl
      refine hL.symm.trans ((hmap_nat _ (𝟙 _) a ?_).trans (by rw [F.map_id]; rfl))
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift]; exact @mul_one p.ring _ y
    mul_comm := fun a b => by
      let x := pairElem F hF a b
      have hR : F.map (prod.lift uSnd uFst ≫ mulNat) x = ml b a := by
        rw [F.map_comp, types_comp_apply, hlift, hsnd, hfst]
      refine (hmap_nat mulNat _ x ?_).trans hR
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift]; exact @mul_comm p.ring _ (uFst.app p y) (uSnd.app p y)
    left_distrib := fun a b c => by
      let x := tripleElem F hF a b c
      have hL : F.map (prod.lift (p3Fst ≫ uFst)
          (prod.lift (p3Fst ≫ uSnd) p3Snd ≫ addNat) ≫ mulNat) x = ml a (ad b c) := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hfst,
          F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hsnd, hf3_snd]
      have hR : F.map (prod.lift (p3Fst ≫ mulNat)
          (prod.lift (p3Fst ≫ uFst) p3Snd ≫ mulNat) ≫ addNat) x = ad (ml a b) (ml a c) := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst,
          F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hfst, hf3_snd]
      refine hL.symm.trans ((hmap_nat _ _ x ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift, ha_lift, ha_lift, hm_lift]
      exact left_distrib (R := p.ring) (uFst.app p (p3Fst.app p y)) (uSnd.app p (p3Fst.app p y)) (p3Snd.app p y)
    right_distrib := fun a b c => by
      let x := tripleElem F hF a b c
      have hL : F.map (prod.lift (p3Fst ≫ addNat) p3Snd ≫ mulNat) x = ml (ad a b) c := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hf3_snd]
      have hR : F.map (prod.lift (prod.lift (p3Fst ≫ uFst) p3Snd ≫ mulNat)
          (prod.lift (p3Fst ≫ uSnd) p3Snd ≫ mulNat) ≫ addNat) x = ad (ml a c) (ml b c) := by
        rw [F.map_comp, types_comp_apply, hlift,
          F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hfst, hf3_snd,
          F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hf3_fst, hsnd, hf3_snd]
      refine hL.symm.trans ((hmap_nat _ _ x ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift, ha_lift, hm_lift, hm_lift]
      exact right_distrib (R := p.ring) (uFst.app p (p3Fst.app p y)) (uSnd.app p (p3Fst.app p y)) (p3Snd.app p y)
    zero_mul := fun a => by
      have hL : F.map (prod.lift (terminal.from _ ≫ zeroNat) (𝟙 _) ≫ mulNat) a = ml z a := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hterm, F.map_id]; rfl
      have hR : F.map (terminal.from _ ≫ zeroNat) a = z := by
        rw [F.map_comp, types_comp_apply, hterm]
      refine hL.symm.trans ((hmap_nat _ _ a ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift]; exact @zero_mul p.ring _ y
    mul_zero := fun a => by
      have hL : F.map (prod.lift (𝟙 _) (terminal.from _ ≫ zeroNat) ≫ mulNat) a = ml a z := by
        rw [F.map_comp, types_comp_apply, hlift, F.map_comp, types_comp_apply, hterm, F.map_id]; rfl
      have hR : F.map (terminal.from _ ≫ zeroNat) a = z := by
        rw [F.map_comp, types_comp_apply, hterm]
      refine hL.symm.trans ((hmap_nat _ _ a ?_).trans hR)
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro y
      rw [hm_lift]; exact @mul_zero p.ring _ y
    nsmul := @nsmulRec (F.obj univRingFunctor) ⟨z⟩ ⟨ad⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := @zsmulRec (F.obj univRingFunctor) ⟨z⟩ ⟨ad⟩ ⟨ng⟩ (@nsmulRec (F.obj univRingFunctor) ⟨z⟩ ⟨ad⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

/-- Helper: a morphism into `Type 0` preserving finite limits sends `univRingFunctor` to a
commutative ring object in `CommRingCat.{0}`. -/
noncomputable def mapUnivRing (F : (FPPres ⥤ Type 0) ⥤ Type 0) (hF : PreservesFiniteLimits F) :
    CommRingCat.{0} :=
  @CommRingCat.of (F.obj univRingFunctor) (mapUnivRingInst F hF)

/-- Helper: a natural transformation `η : F ⟶ G` between finite-limit-preserving functors
induces a ring homomorphism `mapUnivRing F hF ⟶ mapUnivRing G hG`. -/
noncomputable def mapUnivRingHom {F G : (FPPres ⥤ Type 0) ⥤ Type 0}
    (hF : PreservesFiniteLimits F) (hG : PreservesFiniteLimits G) (η : F ⟶ G) :
    mapUnivRing F hF ⟶ mapUnivRing G hG :=
  letI : PreservesFiniteLimits F := hF
  letI : PreservesFiniteLimits G := hG
  have hterm : η.app (⊤_ (FPPres ⥤ Type 0)) (termElem F hF) = termElem G hG := by
    let hc := isLimitOfPreserves G terminalIsTerminal
    have hsec : IsTerminal (G.obj (⊤_ (FPPres ⥤ Type 0))) :=
      IsTerminal.ofUniqueHom
        (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
        (fun Y m => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
    exact ((Types.isTerminalEquivUnique _ hsec).uniq _).trans
      ((Types.isTerminalEquivUnique _ hsec).uniq _).symm
  have hpair : ∀ a b, η.app (univRingFunctor ⨯ univRingFunctor) (pairElem F hF a b) =
      pairElem G hG (η.app univRingFunctor a) (η.app univRingFunctor b) := fun a b => by
    let hPF := isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)
    let hPG := isLimitOfPreserves G (prodIsProd univRingFunctor univRingFunctor)
    have hEq : ∀ {x y : G.obj (univRingFunctor ⨯ univRingFunctor)},
        G.map uFst x = G.map uFst y →
        G.map uSnd x = G.map uSnd y → x = y := fun {x y} h1 h2 => by
      have hm : (TypeCat.ofHom fun (_ : PUnit.{1}) => x) = (TypeCat.ofHom fun _ => y) :=
        hPG.hom_ext fun j => by
          rcases j with ⟨j⟩; cases j
          · ext _; exact h1
          · ext _; exact h2
      exact congrArg (fun m => m PUnit.unit) hm
    have hfstF : F.map uFst (pairElem F hF a b) = a :=
      congrArg (fun m => m PUnit.unit) (hPF.fac (pairCone F a b) ⟨WalkingPair.left⟩)
    have hsndF : F.map uSnd (pairElem F hF a b) = b :=
      congrArg (fun m => m PUnit.unit) (hPF.fac (pairCone F a b) ⟨WalkingPair.right⟩)
    have hfstG : G.map uFst (pairElem G hG (η.app univRingFunctor a) (η.app univRingFunctor b)) =
        η.app univRingFunctor a :=
      congrArg (fun m => m PUnit.unit)
        (hPG.fac (pairCone G (η.app univRingFunctor a) (η.app univRingFunctor b)) ⟨WalkingPair.left⟩)
    have hsndG : G.map uSnd (pairElem G hG (η.app univRingFunctor a) (η.app univRingFunctor b)) =
        η.app univRingFunctor b :=
      congrArg (fun m => m PUnit.unit)
        (hPG.fac (pairCone G (η.app univRingFunctor a) (η.app univRingFunctor b)) ⟨WalkingPair.right⟩)
    apply hEq
    · rw [hfstG]
      have hn := congrArg (fun m => m (pairElem F hF a b)) (η.naturality uFst)
      exact hn.symm.trans (congrArg (η.app univRingFunctor) hfstF)
    · rw [hsndG]
      have hn := congrArg (fun m => m (pairElem F hF a b)) (η.naturality uSnd)
      exact hn.symm.trans (congrArg (η.app univRingFunctor) hsndF)
  letI : CommRing (F.obj univRingFunctor) := mapUnivRingInst F hF
  letI : CommRing (G.obj univRingFunctor) := mapUnivRingInst G hG
  CommRingCat.ofHom
    { toFun := η.app univRingFunctor
      map_one' := by
        have hn := congrArg (fun m => m (termElem F hF)) (η.naturality oneNat)
        exact hn.trans (congrArg (G.map oneNat) hterm)
      map_mul' := fun a b => by
        have hn := congrArg (fun m => m (pairElem F hF a b)) (η.naturality mulNat)
        exact hn.trans (congrArg (G.map mulNat) (hpair a b))
      map_zero' := by
        have hn := congrArg (fun m => m (termElem F hF)) (η.naturality zeroNat)
        exact hn.trans (congrArg (G.map zeroNat) hterm)
      map_add' := fun a b => by
        have hn := congrArg (fun m => m (pairElem F hF a b)) (η.naturality addNat)
        exact hn.trans (congrArg (G.map addNat) (hpair a b)) }

/-- The canonical evaluation functor `GeomMorph C J ⥤ Sheaf J CommRingCat.{0}`, sending a
geometric morphism `f` to `f*(U)` (with ring structure transported along `f*` preserving finite
limits). -/
noncomputable def evalU (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    GeomMorph C J ⥤ Sheaf J CommRingCat.{0} where
  obj f :=
    let ev (c : Cᵒᵖ) : (FPPres ⥤ Type 0) ⥤ Type 0 :=
      f.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c
    have hev (c : Cᵒᵖ) : PreservesFiniteLimits (ev c) :=
      ⟨fun J' _ _ =>
        letI : PreservesLimitsOfShape J' f.pullback := f.preservesFiniteLimits.preservesFiniteLimits J'
        letI : PreservesLimitsOfShape J' (sheafToPresheaf J (Type 0)) := inferInstance
        letI : PreservesLimitsOfShape J' ((evaluation Cᵒᵖ (Type 0)).obj c) := inferInstance
        inferInstance⟩
    let P : Cᵒᵖ ⥤ CommRingCat.{0} :=
      { obj := fun c => mapUnivRing (ev c) (hev c)
        map := fun {c₁ c₂} g =>
          mapUnivRingHom (hev c₁) (hev c₂)
            (Functor.whiskerLeft (f.pullback ⋙ sheafToPresheaf J (Type 0))
              ((evaluation Cᵒᵖ (Type 0)).map g))
        map_id := fun c => by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro x
          exact congrArg (fun m => m x) ((f.pullback.obj univRingFunctor).obj.map_id c)
        map_comp := fun {c₁ c₂ c₃} g h => by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro x
          exact congrArg (fun m => m x) ((f.pullback.obj univRingFunctor).obj.map_comp g h) }
    let e : P ⋙ forget CommRingCat.{0} ≅ (f.pullback.obj univRingFunctor).obj :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
    ⟨P, (Presheaf.isSheaf_iff_isSheaf_forget J P (forget CommRingCat.{0})).mpr
      ((Presheaf.isSheaf_of_iso_iff e).mpr (f.pullback.obj univRingFunctor).property)⟩
  map {f g} α :=
    let evF (c : Cᵒᵖ) : (FPPres ⥤ Type 0) ⥤ Type 0 :=
      f.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c
    let evG (c : Cᵒᵖ) : (FPPres ⥤ Type 0) ⥤ Type 0 :=
      g.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c
    have hevF (c : Cᵒᵖ) : PreservesFiniteLimits (evF c) :=
      ⟨fun J' _ _ =>
        letI : PreservesLimitsOfShape J' f.pullback := f.preservesFiniteLimits.preservesFiniteLimits J'
        letI : PreservesLimitsOfShape J' (sheafToPresheaf J (Type 0)) := inferInstance
        letI : PreservesLimitsOfShape J' ((evaluation Cᵒᵖ (Type 0)).obj c) := inferInstance
        inferInstance⟩
    have hevG (c : Cᵒᵖ) : PreservesFiniteLimits (evG c) :=
      ⟨fun J' _ _ =>
        letI : PreservesLimitsOfShape J' g.pullback := g.preservesFiniteLimits.preservesFiniteLimits J'
        letI : PreservesLimitsOfShape J' (sheafToPresheaf J (Type 0)) := inferInstance
        letI : PreservesLimitsOfShape J' ((evaluation Cᵒᵖ (Type 0)).obj c) := inferInstance
        inferInstance⟩
    ObjectProperty.homMk
      { app := fun c =>
          mapUnivRingHom (hevF c) (hevG c)
            (Functor.whiskerRight α (sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c))
        naturality := fun {c₁ c₂} h => by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro x
          exact congrArg (fun m => m x) ((α.app univRingFunctor).hom.naturality h) }
  map_id _ := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x; rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x; rfl

/-- The presheaf topos `FPPres ⥤ Type 0` classifies the theory of commutative rings:
1. `FPPres.toCommRing` is fully faithful with essential image the finitely presented
   commutative rings (`Algebra.FinitePresentation ℤ R`).
2. For every small site `(C, J)`, evaluating a geometric morphism `Sheaf J (Type 0) → (FPPres ⥤ Type 0)`
   at the universal commutative ring `univRingFunctor` yields an equivalence of categories
   `GeomMorph C J ⥤ Sheaf J CommRingCat.{0}`. -/
theorem main : FPPres.toCommRing.Full ∧ FPPres.toCommRing.Faithful ∧ (∀ R : CommRingCat.{0}, Algebra.FinitePresentation ℤ R ↔ ∃ p : FPPres, Nonempty (p.ring ≅ R)) ∧ (∀ (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C), (evalU C J).IsEquivalence) := by sorry

end OMA.S_mo_357586
