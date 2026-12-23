import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.CompactOpen

open scoped unitInterval

namespace OMA.S_mo_229004

/-!
# Detection tools for (reduced) suspension (`mo-229004`)

This file formalizes the core algebraic-topological detection criteria for whether a pointed
topological space `X` is pointed homotopy equivalent to a reduced suspension `Σ Y`:

1. The reduced suspension–loop space adjunction `Σ ⊣ Ω` on pointed maps and pointed homotopy
   classes, together with its strict triangle identities.
2. Every reduced suspension (and every space pointed homotopy equivalent to one) carries a
   homotopy co-group structure (`HomotopyCoGroup`).
3. Yoneda / representable-functor detection: `X` admits a co-H-space (resp. homotopy co-group)
   structure if and only if `[X, -]_*` carries a natural unital magma (resp. natural group)
   structure with neutral element the constant map class.
4. Diagonal factorization and reduced cup-product obstruction: for every co-H-space (hence every
   space pointed homotopy equivalent to a reduced suspension), the diagonal factors up to pointed
   homotopy through the wedge inclusion `X ∨ X ↪ X × X`, forcing all reduced cup products to vanish.
5. Ganea's counit-section criterion: every space pointed homotopy equivalent to a reduced
   suspension admits a pointed homotopy section of the adjunction counit `ε_X : Σ Ω X → X`, and
   conversely any pointed space admitting such a section carries a co-H-space structure.
-/

/-- A pointed topological space `(X, x₀)`. -/
structure PointedSpace where
  carrier : Type
  instTop : TopologicalSpace carrier
  pt : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.instTop

/-- A continuous basepoint-preserving map between pointed spaces. -/
structure PointedMap (X Y : PointedSpace) where
  toFun : C(X.carrier, Y.carrier)
  map_pt : toFun X.pt = Y.pt

/-- The identity pointed map. -/
def PointedMap.id (X : PointedSpace) : PointedMap X X where
  toFun := ContinuousMap.id X.carrier
  map_pt := rfl

/-- Composition of pointed maps. -/
def PointedMap.comp {X Y Z : PointedSpace} (g : PointedMap Y Z) (f : PointedMap X Y) :
    PointedMap X Z where
  toFun := g.toFun.comp f.toFun
  map_pt := by
    show g.toFun (f.toFun X.pt) = Z.pt
    rw [f.map_pt, g.map_pt]

/-- The constant pointed map at the target basepoint. -/
def PointedMap.const (X Y : PointedSpace) : PointedMap X Y where
  toFun := ContinuousMap.const X.carrier Y.pt
  map_pt := rfl

/-- Pointed homotopy between two pointed maps (homotopy relative to `{X.pt}`). -/
def PointedHomotopic {X Y : PointedSpace} (f g : PointedMap X Y) : Prop :=
  ContinuousMap.HomotopicRel f.toFun g.toFun {X.pt}

/-- Setoid of pointed maps modulo pointed homotopy. -/
def pointedHomotopicSetoid (X Y : PointedSpace) : Setoid (PointedMap X Y) where
  r := PointedHomotopic
  iseqv :=
    { refl := fun f => ContinuousMap.HomotopicRel.refl f.toFun
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- Pointed homotopy classes `[X, Y]_*`. -/
def PointedHomotopyClasses (X Y : PointedSpace) : Type :=
  Quotient (pointedHomotopicSetoid X Y)

/-- The pointed homotopy class of a pointed map. -/
def pointedClass {X Y : PointedSpace} (f : PointedMap X Y) : PointedHomotopyClasses X Y :=
  Quotient.mk (pointedHomotopicSetoid X Y) f

/-- The pointed homotopy class of the constant map. -/
def constClass (X Y : PointedSpace) : PointedHomotopyClasses X Y :=
  pointedClass (PointedMap.const X Y)

/-- Post-composition on pointed homotopy classes `[X, Z]_* → [X, W]_*`. -/
def postCompClass {X Z W : PointedSpace} (h : PointedMap Z W) :
    PointedHomotopyClasses X Z → PointedHomotopyClasses X W :=
  Quotient.lift (fun f => pointedClass (h.comp f)) fun _ _ hf =>
    Quotient.sound <| hf.elim fun H =>
      ⟨{ toFun := fun p => h.toFun (H p)
         continuous_toFun := h.toFun.continuous.comp H.continuous
         map_zero_left := fun x => congrArg h.toFun (H.map_zero_left x)
         map_one_left := fun x => congrArg h.toFun (H.map_one_left x)
         prop' := fun t x hx => congrArg h.toFun (H.prop' t x hx) }⟩

/-- A pointed homotopy equivalence `X ≃_* Y`. -/
structure PointedHomotopyEquiv (X Y : PointedSpace) where
  toFun : PointedMap X Y
  invFun : PointedMap Y X
  left_inv : PointedHomotopic (invFun.comp toFun) (PointedMap.id X)
  right_inv : PointedHomotopic (toFun.comp invFun) (PointedMap.id Y)

/-- The pointed product `X × Y` with basepoint `(x₀, y₀)`. -/
def ProdPt (X Y : PointedSpace) : PointedSpace where
  carrier := X.carrier × Y.carrier
  instTop := inferInstance
  pt := (X.pt, Y.pt)

/-- The diagonal pointed map `Δ : X → X × X`. -/
def diagMap (X : PointedSpace) : PointedMap X (ProdPt X X) where
  toFun := ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩
  map_pt := rfl

/-- The equivalence relation defining the wedge sum `X ∨ Y` as a quotient of `X ⊕ Y`. -/
def wedgeRel (X Y : PointedSpace) (a b : X.carrier ⊕ Y.carrier) : Prop :=
  a = b ∨ (a = Sum.inl X.pt ∧ b = Sum.inr Y.pt) ∨ (a = Sum.inr Y.pt ∧ b = Sum.inl X.pt)

/-- Setoid for the wedge sum `X ∨ Y`. -/
def wedgeSetoid (X Y : PointedSpace) : Setoid (X.carrier ⊕ Y.carrier) where
  r := wedgeRel X Y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => by
        rcases h with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨h₂, h₁⟩)
        · exact Or.inr (Or.inl ⟨h₂, h₁⟩)
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨hb', hc⟩ | ⟨hb', hc⟩
          · exact Or.inr (Or.inl ⟨ha, hb⟩)
          · exact absurd (hb.symm.trans hb') (by simp)
          · exact Or.inl (ha.trans hc.symm)
        · rcases h₂ with rfl | ⟨hb', hc⟩ | ⟨hb', hc⟩
          · exact Or.inr (Or.inr ⟨ha, hb⟩)
          · exact Or.inl (ha.trans hc.symm)
          · exact absurd (hb.symm.trans hb') (by simp) }

/-- The wedge sum `X ∨ Y` of two pointed topological spaces. -/
def WedgeSum (X Y : PointedSpace) : PointedSpace where
  carrier := Quotient (wedgeSetoid X Y)
  instTop := inferInstance
  pt := Quotient.mk (wedgeSetoid X Y) (Sum.inl X.pt)

/-- Left inclusion `X → X ∨ Y`. -/
def wedgeInl (X Y : PointedSpace) : PointedMap X (WedgeSum X Y) where
  toFun := ⟨fun x => Quotient.mk (wedgeSetoid X Y) (Sum.inl x),
    continuous_quotient_mk'.comp continuous_inl⟩
  map_pt := rfl

/-- Right inclusion `Y → X ∨ Y`. -/
def wedgeInr (X Y : PointedSpace) : PointedMap Y (WedgeSum X Y) where
  toFun := ⟨fun y => Quotient.mk (wedgeSetoid X Y) (Sum.inr y),
    continuous_quotient_mk'.comp continuous_inr⟩
  map_pt := Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Universal copairing `f ∨ g : X ∨ Y → Z` of two pointed maps. -/
def wedgeCod {X Y Z : PointedSpace} (f : PointedMap X Z) (g : PointedMap Y Z) :
    PointedMap (WedgeSum X Y) Z where
  toFun :=
    ⟨Quotient.lift (Sum.elim f.toFun g.toFun) fun _ _ h => by
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact f.map_pt.trans g.map_pt.symm
      · exact g.map_pt.trans f.map_pt.symm,
     continuous_quot_lift _ (Continuous.sumElim f.toFun.continuous g.toFun.continuous)⟩
  map_pt := f.map_pt

/-- First pinch/projection `X ∨ Y → X` collapsing `Y` to the basepoint. -/
def wedgeProj₁ (X Y : PointedSpace) : PointedMap (WedgeSum X Y) X :=
  wedgeCod (PointedMap.id X) (PointedMap.const Y X)

/-- Second pinch/projection `X ∨ Y → Y` collapsing `X` to the basepoint. -/
def wedgeProj₂ (X Y : PointedSpace) : PointedMap (WedgeSum X Y) Y :=
  wedgeCod (PointedMap.const X Y) (PointedMap.id Y)

/-- The fold map `∇ : X ∨ X → X`. -/
def wedgeFold (X : PointedSpace) : PointedMap (WedgeSum X X) X :=
  wedgeCod (PointedMap.id X) (PointedMap.id X)

/-- Functoriality of the wedge sum `f ∨ g : X ∨ Y → X' ∨ Y'`. -/
def wedgeMap {X Y X' Y' : PointedSpace} (f : PointedMap X X') (g : PointedMap Y Y') :
    PointedMap (WedgeSum X Y) (WedgeSum X' Y') :=
  wedgeCod ((wedgeInl X' Y').comp f) ((wedgeInr X' Y').comp g)

/-- Canonical inclusion `X ∨ Y → X × Y`. -/
def wedgeIncl (X Y : PointedSpace) : PointedMap (WedgeSum X Y) (ProdPt X Y) :=
  wedgeCod
    ⟨⟨fun x => (x, Y.pt), continuous_id.prodMk continuous_const⟩, rfl⟩
    ⟨⟨fun y => (X.pt, y), continuous_const.prodMk continuous_id⟩, rfl⟩

/-- Canonical associativity map `(X ∨ Y) ∨ Z → X ∨ (Y ∨ Z)`. -/
def wedgeAssoc (X Y Z : PointedSpace) :
    PointedMap (WedgeSum (WedgeSum X Y) Z) (WedgeSum X (WedgeSum Y Z)) :=
  wedgeCod
    (wedgeCod (wedgeInl X (WedgeSum Y Z)) ((wedgeInr X (WedgeSum Y Z)).comp (wedgeInl Y Z)))
    ((wedgeInr X (WedgeSum Y Z)).comp (wedgeInr Y Z))

/-- The based loop space `Ω Z` with basepoint the constant loop. -/
def LoopSpacePt (Z : PointedSpace) : PointedSpace where
  carrier := Path Z.pt Z.pt
  instTop := inferInstance
  pt := Path.refl Z.pt

/-- Evaluation of a based loop at `t ∈ I`. -/
def loopEval {Z : PointedSpace} (γ : (LoopSpacePt Z).carrier) (t : I) : Z.carrier :=
  Path.toContinuousMap γ t

/-- Functoriality of based loop spaces `Ω f : Ω X → Ω Y`. -/
def loopMap {X Y : PointedSpace} (f : PointedMap X Y) :
    PointedMap (LoopSpacePt X) (LoopSpacePt Y) where
  toFun :=
    ⟨fun (γ : Path X.pt X.pt) =>
      ({ toContinuousMap := f.toFun.comp γ.toContinuousMap
         source' := by
           change f.toFun (γ 0) = Y.pt
           rw [γ.source, f.map_pt]
         target' := by
           change f.toFun (γ 1) = Y.pt
           rw [γ.target, f.map_pt] } : Path Y.pt Y.pt),
     by
       change Continuous (fun γ : Path X.pt X.pt =>
         ({ toContinuousMap := f.toFun.comp γ.toContinuousMap
            source' := by
              change f.toFun (γ 0) = Y.pt
              rw [γ.source, f.map_pt]
            target' := by
              change f.toFun (γ 1) = Y.pt
              rw [γ.target, f.map_pt] } : Path Y.pt Y.pt))
       rw [continuous_induced_rng]
       have hdom : Continuous (Path.toContinuousMap : Path X.pt X.pt → C(I, X.carrier)) :=
         continuous_induced_dom
       exact ContinuousMap.continuous_of_continuous_uncurry _
         (f.toFun.continuous.comp
           (continuous_eval.comp
             ((hdom.comp continuous_fst).prodMk continuous_snd)))⟩
  map_pt := Path.ext (funext fun _ => f.map_pt)

/-- The collapsed subspace `{0, 1} × Y ∪ I × {y₀}` inside `I × Y`. -/
def SuspBase (Y : PointedSpace) (p : I × Y.carrier) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = Y.pt

/-- Equivalence relation defining the reduced suspension `Σ Y`. -/
def suspRel (Y : PointedSpace) (p q : I × Y.carrier) : Prop :=
  p = q ∨ (SuspBase Y p ∧ SuspBase Y q)

/-- Setoid for the reduced suspension `Σ Y`. -/
def suspSetoid (Y : PointedSpace) : Setoid (I × Y.carrier) where
  r := suspRel Y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => by
        rcases h with rfl | ⟨hp, hq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hq, hp⟩
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨hp, hq⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hr⟩
          · exact Or.inr ⟨hp, hq⟩
          · exact Or.inr ⟨hp, hr⟩ }

/-- The reduced suspension `Σ Y = (I × Y) / ({0, 1} × Y ∪ I × {y₀})`. -/
def ReducedSusp (Y : PointedSpace) : PointedSpace where
  carrier := Quotient (suspSetoid Y)
  instTop := inferInstance
  pt := Quotient.mk (suspSetoid Y) (0, Y.pt)

/-- Quotient projection `I × Y → Σ Y`. -/
def suspMk (Y : PointedSpace) (t : I) (y : Y.carrier) : (ReducedSusp Y).carrier :=
  Quotient.mk (suspSetoid Y) (t, y)

/-- Functoriality of reduced suspension `Σ f : Σ X → Σ Y`. -/
def suspMap {X Y : PointedSpace} (f : PointedMap X Y) :
    PointedMap (ReducedSusp X) (ReducedSusp Y) where
  toFun :=
    ⟨Quotient.lift (fun p : I × X.carrier => suspMk Y p.1 (f.toFun p.2)) fun p q h => by
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · apply Quotient.sound
        refine Or.inr ⟨?_, ?_⟩
        · rcases hp with h0 | h1 | hy
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (by rw [hy, f.map_pt]))
        · rcases hq with h0 | h1 | hy
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (by rw [hy, f.map_pt])),
     continuous_quot_lift _
       (continuous_quotient_mk'.comp (continuous_fst.prodMk (f.toFun.continuous.comp continuous_snd)))⟩
  map_pt := by
    change suspMk Y 0 (f.toFun X.pt) = (ReducedSusp Y).pt
    rw [f.map_pt]
    rfl

/-- Right adjunct `PointedMap (Σ Y) Z → PointedMap Y (Ω Z)`. -/
def suspAdjTo {Y Z : PointedSpace} (f : PointedMap (ReducedSusp Y) Z) :
    PointedMap Y (LoopSpacePt Z) where
  toFun :=
    ⟨fun y =>
      ({ toContinuousMap :=
          ⟨fun t => f.toFun (suspMk Y t y),
           f.toFun.continuous.comp
             (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))⟩
         source' := by
           change f.toFun (suspMk Y 0 y) = Z.pt
           have h0 : suspMk Y 0 y = (ReducedSusp Y).pt :=
             Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
           rw [h0, f.map_pt]
         target' := by
           change f.toFun (suspMk Y 1 y) = Z.pt
           have h1 : suspMk Y 1 y = (ReducedSusp Y).pt :=
             Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
           rw [h1, f.map_pt] } : Path Z.pt Z.pt),
     by
       change Continuous (fun y : Y.carrier =>
         ({ toContinuousMap :=
             ⟨fun t => f.toFun (suspMk Y t y),
              f.toFun.continuous.comp
                (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))⟩
            source' := by
              change f.toFun (suspMk Y 0 y) = Z.pt
              have h0 : suspMk Y 0 y = (ReducedSusp Y).pt :=
                Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
              rw [h0, f.map_pt]
            target' := by
              change f.toFun (suspMk Y 1 y) = Z.pt
              have h1 : suspMk Y 1 y = (ReducedSusp Y).pt :=
                Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
              rw [h1, f.map_pt] } : Path Z.pt Z.pt))
       rw [continuous_induced_rng]
       exact ContinuousMap.continuous_of_continuous_uncurry _
         (f.toFun.continuous.comp (continuous_quotient_mk'.comp (continuous_snd.prodMk continuous_fst)))⟩
  map_pt := Path.ext (funext fun t => by
    change f.toFun (suspMk Y t Y.pt) = Z.pt
    have hy : suspMk Y t Y.pt = (ReducedSusp Y).pt :=
      Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
    rw [hy, f.map_pt])

/-- Left adjunct `PointedMap Y (Ω Z) → PointedMap (Σ Y) Z`. -/
def suspAdjFrom {Y Z : PointedSpace} (g : PointedMap Y (LoopSpacePt Z)) :
    PointedMap (ReducedSusp Y) Z where
  toFun :=
    ⟨Quotient.lift (fun p : I × Y.carrier => loopEval (g.toFun p.2) p.1) fun p q h => by
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · have hval : ∀ r : I × Y.carrier, SuspBase Y r → loopEval (g.toFun r.2) r.1 = Z.pt := by
          intro r hr
          rcases hr with h0 | h1 | hy
          · rw [h0]; exact (g.toFun r.2).source
          · rw [h1]; exact (g.toFun r.2).target
          · rw [hy, g.map_pt]; rfl
        exact (hval p hp).trans (hval q hq).symm,
     continuous_quot_lift _
       (continuous_eval.comp
         ((continuous_induced_dom.comp (g.toFun.continuous.comp continuous_snd)).prodMk
           continuous_fst))⟩
  map_pt := by
    change loopEval (g.toFun Y.pt) 0 = Z.pt
    rw [g.map_pt]
    rfl

/-- Unit `η_Y : Y → Ω Σ Y` of the `Σ ⊣ Ω` adjunction. -/
def suspUnit (Y : PointedSpace) : PointedMap Y (LoopSpacePt (ReducedSusp Y)) :=
  suspAdjTo (PointedMap.id (ReducedSusp Y))

/-- Counit `ε_X : Σ Ω X → X` of the `Σ ⊣ Ω` adjunction. -/
def suspCounit (X : PointedSpace) : PointedMap (ReducedSusp (LoopSpacePt X)) X :=
  suspAdjFrom (PointedMap.id (LoopSpacePt X))

/-- A co-H-space structure on a pointed space `X`. -/
structure CoHSpace (X : PointedSpace) where
  comul : PointedMap X (WedgeSum X X)
  counit_left : PointedHomotopic ((wedgeProj₁ X X).comp comul) (PointedMap.id X)
  counit_right : PointedHomotopic ((wedgeProj₂ X X).comp comul) (PointedMap.id X)

/-- A homotopy co-group structure on a pointed space `X`. -/
structure HomotopyCoGroup (X : PointedSpace) extends CoHSpace X where
  coassoc : PointedHomotopic
    ((wedgeAssoc X X X).comp ((wedgeMap comul (PointedMap.id X)).comp comul))
    ((wedgeMap (PointedMap.id X) comul).comp comul)
  coinv : PointedMap X X
  coinv_left : PointedHomotopic
    ((wedgeFold X).comp ((wedgeMap coinv (PointedMap.id X)).comp comul))
    (PointedMap.const X X)
  coinv_right : PointedHomotopic
    ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) coinv).comp comul))
    (PointedMap.const X X)

/-- A natural unital magma structure on the representable functor `[X, -]_*`. -/
structure NaturalUnitalMagma (X : PointedSpace) where
  mul : ∀ (Z : PointedSpace),
    PointedHomotopyClasses X Z → PointedHomotopyClasses X Z → PointedHomotopyClasses X Z
  one_mul : ∀ (Z : PointedSpace) (a : PointedHomotopyClasses X Z),
    mul Z (constClass X Z) a = a
  mul_one : ∀ (Z : PointedSpace) (a : PointedHomotopyClasses X Z),
    mul Z a (constClass X Z) = a
  natural : ∀ {Z W : PointedSpace} (h : PointedMap Z W) (a b : PointedHomotopyClasses X Z),
    postCompClass h (mul Z a b) = mul W (postCompClass h a) (postCompClass h b)

/-- A natural group structure on the representable functor `[X, -]_*`. -/
structure NaturalGroupStructure (X : PointedSpace) extends NaturalUnitalMagma X where
  mul_assoc : ∀ (Z : PointedSpace) (a b c : PointedHomotopyClasses X Z),
    mul Z (mul Z a b) c = mul Z a (mul Z b c)
  inv : ∀ (Z : PointedSpace), PointedHomotopyClasses X Z → PointedHomotopyClasses X Z
  inv_mul_cancel : ∀ (Z : PointedSpace) (a : PointedHomotopyClasses X Z),
    mul Z (inv Z a) a = constClass X Z
  mul_inv_cancel : ∀ (Z : PointedSpace) (a : PointedHomotopyClasses X Z),
    mul Z a (inv Z a) = constClass X Z

/-- Axiomatic reduced cohomology functor equipped with external and cup products. -/
structure ReducedCohomologyCupData where
  H : PointedSpace → Type
  zero : ∀ X, H X
  map : ∀ {X Y : PointedSpace}, PointedMap X Y → H Y → H X
  map_homotopic : ∀ {X Y : PointedSpace} {f g : PointedMap X Y},
    PointedHomotopic f g → ∀ a, map f a = map g a
  extProd : ∀ {X Y : PointedSpace}, H X → H Y → H (ProdPt X Y)
  cup : ∀ {X : PointedSpace}, H X → H X → H X
  cup_eq_diag : ∀ {X : PointedSpace} (a b : H X),
    cup a b = map (diagMap X) (extProd a b)
  wedge_vanish : ∀ {X Y : PointedSpace} (a : H X) (b : H Y),
    map (wedgeIncl X Y) (extProd a b) = zero (WedgeSum X Y)
  map_zero : ∀ {X Y : PointedSpace} (f : PointedMap X Y),
    map f (zero Y) = zero X
  map_comp : ∀ {X Y Z : PointedSpace} (g : PointedMap Y Z) (f : PointedMap X Y) (a : H Z),
    map (g.comp f) a = map f (map g a)

/-- Main theorem: Five fundamental detection criteria for reduced suspensions. -/
theorem main :
    -- (1) Reduced suspension–loop adjunction Σ ⊣ Ω and strict triangle identities
    (∀ (Y Z : PointedSpace),
      (∀ f : PointedMap (ReducedSusp Y) Z, suspAdjFrom (suspAdjTo f) = f) ∧
      (∀ g : PointedMap Y (LoopSpacePt Z), suspAdjTo (suspAdjFrom g) = g) ∧
      (∃ e : PointedHomotopyClasses (ReducedSusp Y) Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z),
        ∀ f : PointedMap (ReducedSusp Y) Z, e (pointedClass f) = pointedClass (suspAdjTo f))) ∧
    (∀ Y : PointedSpace,
      (suspCounit (ReducedSusp Y)).comp (suspMap (suspUnit Y)) = PointedMap.id (ReducedSusp Y)) ∧
    (∀ X : PointedSpace,
      (loopMap (suspCounit X)).comp (suspUnit (LoopSpacePt X)) = PointedMap.id (LoopSpacePt X)) ∧
    -- (2) Every space pointed homotopy equivalent to a reduced suspension is a homotopy co-group
    (∀ (X Y : PointedSpace),
      Nonempty (PointedHomotopyEquiv X (ReducedSusp Y)) → Nonempty (HomotopyCoGroup X)) ∧
    -- (3) Representable-functor (Yoneda) detection for co-H-spaces and homotopy co-groups
    (∀ X : PointedSpace,
      (Nonempty (CoHSpace X) ↔ Nonempty (NaturalUnitalMagma X)) ∧
      (Nonempty (HomotopyCoGroup X) ↔ Nonempty (NaturalGroupStructure X))) ∧
    -- (4) Diagonal factorization through the wedge and vanishing of all reduced cup products
    (∀ (X : PointedSpace) (C : CoHSpace X),
      PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) ∧
      ∀ (R : ReducedCohomologyCupData) (a b : R.H X), R.cup a b = R.zero X) ∧
    -- (5) Ganea's counit-section criterion: suspension ⇒ section of ε_X ⇒ co-H-space
    (∀ (X Y : PointedSpace),
      Nonempty (PointedHomotopyEquiv X (ReducedSusp Y)) →
      ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
        PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X)) ∧
    (∀ X : PointedSpace,
      (∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
        PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X)) →
      Nonempty (CoHSpace X)) := by
  sorry

end OMA.S_mo_229004
