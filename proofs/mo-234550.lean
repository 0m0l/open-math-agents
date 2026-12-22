import OMAStatements.S_mo_234550

/-!
# Proof of MathOverflow 234550: Quasi-Coherator on Arbitrary Schemes, Ringed Sites, and Fibred Categories

This file proves `OMA.S_mo_234550.main`:
1. **Explicit Dual SAFT (Wide-Pushout Construction of the Quasi-Coherator)**:
   Constructs the right adjoint `Q : MCat → QCat` to any colimit-preserving functor `ι : QCat → MCat`
   when `QCat` has small colimits, a small generating set, and is co-well-powered, proves uniqueness
   of right adjoints up to natural isomorphism, and proves coreflection (`Id ≅ Q ∘ ι`) when `ι` is
   fully faithful.
2. **Comparison Across Morphisms of Ringed Sites & Equivalence Descent**:
   Proves `Q₁R ∘ fPush ≅ fPushQC ∘ Q₂R` whenever `fPull ∘ ι₁ ≅ ι₂ ∘ fPullQC` and `fPullQC ⊣ fPushQC`,
   and upgrades any category equivalence `CatEquiv Q₁ Q₂` to an adjoint equivalence to deduce
   `Q₂R ≅ E.fwd ∘ Q₁R ∘ fPush`.
3. **Inherited Grothendieck Site & Pullback Ring Presheaf on a Fibred Category**:
   Proves that Cartesian covers over base covers form a Grothendieck site `Sχ` on `F.total` for
   which `F.proj` is both continuous and cocontinuous, together with the pullback ring presheaf
   `Oχ = p⁻¹ O`.
-/

open OMA.S_mo_234550

universe u

namespace OMA.P_mo_234550

/-! ### Section 1: Basic Categorical Helpers -/

private def isoSymm {C : CatObj.{u}} {X Y : C.Obj} (e : IsoObj C X Y) : IsoObj C Y X where
  toHom := e.invHom
  invHom := e.toHom
  inv_to := e.to_inv
  to_inv := e.inv_to

private def isoTrans {C : CatObj.{u}} {X Y Z : C.Obj}
    (e₁ : IsoObj C X Y) (e₂ : IsoObj C Y Z) : IsoObj C X Z where
  toHom := C.comp e₂.toHom e₁.toHom
  invHom := C.comp e₁.invHom e₂.invHom
  inv_to := by
    rw [C.assoc, ← C.assoc e₂.invHom e₂.toHom e₁.toHom, e₂.inv_to, C.id_comp, e₁.inv_to]
  to_inv := by
    rw [C.assoc, ← C.assoc e₁.toHom e₁.invHom e₂.invHom, e₁.to_inv, C.id_comp, e₂.to_inv]

private def functorMapIso {C D : CatObj.{u}} (F : FunctorObj C D) {X Y : C.Obj}
    (e : IsoObj C X Y) : IsoObj D (F.mapObj X) (F.mapObj Y) where
  toHom := F.mapHom e.toHom
  invHom := F.mapHom e.invHom
  inv_to := by rw [← F.map_comp, e.inv_to, F.map_id]
  to_inv := by rw [← F.map_comp, e.to_inv, F.map_id]

private theorem natIso_natural_inv {C D : CatObj.{u}} {F G : FunctorObj C D}
    (α : NatIso F G) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (α.app Y).invHom (G.mapHom f) = D.comp (F.mapHom f) (α.app X).invHom := by
  have h1 := α.natural f
  calc
    D.comp (α.app Y).invHom (G.mapHom f)
        = D.comp (α.app Y).invHom (D.comp (G.mapHom f) (D.comp (α.app X).toHom (α.app X).invHom)) := by
          rw [(α.app X).to_inv, D.comp_id]
    _ = D.comp (α.app Y).invHom (D.comp (D.comp (G.mapHom f) (α.app X).toHom) (α.app X).invHom) := by
          rw [D.assoc]
    _ = D.comp (α.app Y).invHom (D.comp (D.comp (α.app Y).toHom (F.mapHom f)) (α.app X).invHom) := by
          rw [← h1]
    _ = D.comp (D.comp (D.comp (α.app Y).invHom (α.app Y).toHom) (F.mapHom f)) (α.app X).invHom := by
          rw [D.assoc, D.assoc, D.assoc]
    _ = D.comp (F.mapHom f) (α.app X).invHom := by
          rw [(α.app Y).inv_to, D.id_comp]

private def natIsoSymm {C D : CatObj.{u}} {F G : FunctorObj C D} (α : NatIso F G) :
    NatIso G F where
  app X := isoSymm (α.app X)
  natural f := natIso_natural_inv α f

private def natIsoTrans {C D : CatObj.{u}} {F G H : FunctorObj C D}
    (α : NatIso F G) (β : NatIso G H) : NatIso F H where
  app X := isoTrans (α.app X) (β.app X)
  natural f := by
    change D.comp (D.comp (β.app _).toHom (α.app _).toHom) (F.mapHom f) =
      D.comp (H.mapHom f) (D.comp (β.app _).toHom (α.app _).toHom)
    rw [D.assoc, α.natural, ← D.assoc, β.natural, D.assoc]

private def natIsoWhiskerLeft {C D E : CatObj.{u}} (K : FunctorObj D E)
    {F G : FunctorObj C D} (α : NatIso F G) :
    NatIso (compFunctor K F) (compFunctor K G) where
  app X := functorMapIso K (α.app X)
  natural f := by
    change E.comp (K.mapHom (α.app _).toHom) (K.mapHom (F.mapHom f)) =
      E.comp (K.mapHom (G.mapHom f)) (K.mapHom (α.app _).toHom)
    rw [← K.map_comp, ← K.map_comp, α.natural]

private def natIsoWhiskerRight {C D E : CatObj.{u}}
    {F G : FunctorObj D E} (α : NatIso F G) (K : FunctorObj C D) :
    NatIso (compFunctor F K) (compFunctor G K) where
  app X := α.app (K.mapObj X)
  natural f := α.natural (K.mapHom f)

private def natIsoCompAssoc {B C D E : CatObj.{u}}
    (H : FunctorObj D E) (G : FunctorObj C D) (F : FunctorObj B C) :
    NatIso (compFunctor (compFunctor H G) F) (compFunctor H (compFunctor G F)) where
  app X := ⟨E.id _, E.id _, E.id_comp _, E.id_comp _⟩
  natural f := by
    change E.comp (E.id _) (H.mapHom (G.mapHom (F.mapHom f))) =
      E.comp (H.mapHom (G.mapHom (F.mapHom f))) (E.id _)
    rw [E.id_comp, E.comp_id]

private def natIsoIdLeft {C D : CatObj.{u}} (F : FunctorObj C D) :
    NatIso (compFunctor (idFunctor D) F) F where
  app X := ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  natural f := by
    change D.comp (D.id _) (F.mapHom f) = D.comp (F.mapHom f) (D.id _)
    rw [D.id_comp, D.comp_id]

private theorem epi_comp {C : CatObj.{u}} {X Y Z : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} (hg : IsEpi C g) (hf : IsEpi C f) :
    IsEpi C (C.comp g f) := by
  intro W u v h
  apply hg
  apply hf
  rw [C.assoc, C.assoc]
  exact h

private theorem epi_pushout_inl {C : CatObj.{u}} {X Y Z : C.Obj}
    {f : C.Hom X Y} {g : C.Hom X Z} (po : PushoutCocone C f g) (hg : IsEpi C g) :
    IsEpi C po.inl := by
  intro W u v h
  have hr : C.comp u po.inr = C.comp v po.inr := by
    apply hg
    rw [C.assoc, C.assoc, ← po.comm, ← C.assoc, ← C.assoc, h]
  have hu := po.uniq (C.comp u po.inl) (C.comp u po.inr) (by rw [C.assoc, C.assoc, po.comm]) u rfl rfl
  have hv := po.uniq (C.comp u po.inl) (C.comp u po.inr) (by rw [C.assoc, C.assoc, po.comm]) v h.symm hr.symm
  rw [hu, hv]

private theorem epi_coeq_pi {C : CatObj.{u}} {X Y : C.Obj}
    {f g : C.Hom X Y} (cq : CoeqCocone C f g) : IsEpi C cq.pi := by
  intro W u v h
  have hc : C.comp (C.comp u cq.pi) f = C.comp (C.comp u cq.pi) g := by
    rw [C.assoc, C.assoc, cq.comm]
  have hu := cq.uniq (C.comp u cq.pi) hc u rfl
  have hv := cq.uniq (C.comp u cq.pi) hc v h.symm
  rw [hu, hv]

private theorem epi_widePushout_base {C : CatObj.{u}} {P : C.Obj} {I : Type u}
    {B : I → C.Obj} {f : ∀ i, C.Hom P (B i)} (wp : WidePushoutCocone C B f)
    (hf : ∀ i, IsEpi C (f i)) : IsEpi C wp.base := by
  intro W u v h
  have hinl : ∀ i, C.comp u (wp.inl i) = C.comp v (wp.inl i) := by
    intro i
    apply hf i
    rw [C.assoc, C.assoc, wp.comm i]
    exact h
  have hc : ∀ i, C.comp (C.comp u (wp.inl i)) (f i) = C.comp u wp.base := by
    intro i
    rw [C.assoc, wp.comm i]
  have hu := wp.uniq (C.comp u wp.base) (fun i => C.comp u (wp.inl i)) hc u rfl (fun _ => rfl)
  have hv := wp.uniq (C.comp u wp.base) (fun i => C.comp u (wp.inl i)) hc v h.symm (fun i => (hinl i).symm)
  rw [hu, hv]

/-! ### Section 2: Part 1 — Dual SAFT Wide-Pushout Construction of the Quasi-Coherator -/

section DualSAFT

variable {QCat MCat : CatObj.{u}}
variable (HQ : HasSmallColimits QCat) (G : GeneratingSetData QCat HQ)
variable (CW : CoWellPoweredData QCat) (ι : FunctorObj QCat MCat)
variable (Hι : PreservesColimits ι HQ)

private abbrev coverIdx (F : MCat.Obj) : Type u :=
  Σ i : G.Idx, MCat.Hom (ι.mapObj (G.gen i)) F

private def coverCocone (F : MCat.Obj) :
    CoprodCocone QCat (fun p : coverIdx HQ G ι F => G.gen p.1) :=
  HQ.coprod (fun p : coverIdx HQ G ι F => G.gen p.1)

private abbrev coverObj (F : MCat.Obj) : QCat.Obj :=
  (coverCocone HQ G ι F).obj

private def evalMor (F : MCat.Obj) : MCat.Hom (ι.mapObj (coverObj HQ G ι F)) F :=
  (Hι.presCoprod (fun p : coverIdx HQ G ι F => G.gen p.1) (fun p => p.2)).1

private theorem evalMor_fac (F : MCat.Obj) (p : coverIdx HQ G ι F) :
    MCat.comp (evalMor HQ G ι Hι F) (ι.mapHom ((coverCocone HQ G ι F).inl p)) = p.2 :=
  (Hι.presCoprod (fun p : coverIdx HQ G ι F => G.gen p.1) (fun p => p.2)).2.1 p

private abbrev ValidQuot (F : MCat.Obj) : Type u :=
  Σ α : CW.QuotIdx (coverObj HQ G ι F),
    { e : MCat.Hom (ι.mapObj (CW.quotObj (coverObj HQ G ι F) α)) F //
      MCat.comp e (ι.mapHom (CW.quotMor (coverObj HQ G ι F) α)) = evalMor HQ G ι Hι F }

private def qCocone (F : MCat.Obj) :
    WidePushoutCocone QCat
      (fun a : ValidQuot HQ G CW ι Hι F => CW.quotObj (coverObj HQ G ι F) a.1)
      (fun a : ValidQuot HQ G CW ι Hι F => CW.quotMor (coverObj HQ G ι F) a.1) :=
  HQ.widePushout
    (fun a : ValidQuot HQ G CW ι Hι F => CW.quotObj (coverObj HQ G ι F) a.1)
    (fun a : ValidQuot HQ G CW ι Hι F => CW.quotMor (coverObj HQ G ι F) a.1)

private abbrev qObj (F : MCat.Obj) : QCat.Obj :=
  (qCocone HQ G CW ι Hι F).obj

private abbrev qBase (F : MCat.Obj) : QCat.Hom (coverObj HQ G ι F) (qObj HQ G CW ι Hι F) :=
  (qCocone HQ G CW ι Hι F).base

private theorem qBase_epi (F : MCat.Obj) : IsEpi QCat (qBase HQ G CW ι Hι F) :=
  epi_widePushout_base (qCocone HQ G CW ι Hι F) (fun a => CW.quotMor_epi _ a.1)

private def counitMor (F : MCat.Obj) : MCat.Hom (ι.mapObj (qObj HQ G CW ι Hι F)) F :=
  (Hι.presWidePushout
    (fun a : ValidQuot HQ G CW ι Hι F => CW.quotObj (coverObj HQ G ι F) a.1)
    (fun a : ValidQuot HQ G CW ι Hι F => CW.quotMor (coverObj HQ G ι F) a.1)
    (evalMor HQ G ι Hι F)
    (fun a => a.2.1)
    (fun a => a.2.2)).1

private theorem counitMor_base (F : MCat.Obj) :
    MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom (qBase HQ G CW ι Hι F)) =
      evalMor HQ G ι Hι F :=
  (Hι.presWidePushout _ _ _ _ _).2.1

private theorem counitMor_inl (F : MCat.Obj) (a : ValidQuot HQ G CW ι Hι F) :
    MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom ((qCocone HQ G CW ι Hι F).inl a)) = a.2.1 :=
  (Hι.presWidePushout _ _ _ _ _).2.2.1 a

private def liftMor {A : QCat.Obj} {F : MCat.Obj} (u : MCat.Hom (ι.mapObj A) F) :
    { v : QCat.Hom A (qObj HQ G CW ι Hι F) //
      MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom v) = u } := by
  let CA := HQ.coprod (fun (p : Σ i : G.Idx, QCat.Hom (G.gen i) A) => G.gen p.1)
  let piA : QCat.Hom CA.obj A := CA.desc (fun p => p.2)
  have hpiA : IsEpi QCat piA := G.canon_epi A
  let k : QCat.Hom CA.obj (coverObj HQ G ι F) :=
    CA.desc (fun p => (coverCocone HQ G ι F).inl ⟨p.1, MCat.comp u (ι.mapHom p.2)⟩)
  have hk_comm : MCat.comp (evalMor HQ G ι Hι F) (ι.mapHom k) = MCat.comp u (ι.mapHom piA) := by
    let hfam : ∀ (p : Σ i : G.Idx, QCat.Hom (G.gen i) A), MCat.Hom (ι.mapObj (G.gen p.1)) F :=
      fun p => MCat.comp u (ι.mapHom p.2)
    have hpres := Hι.presCoprod (fun (p : Σ i : G.Idx, QCat.Hom (G.gen i) A) => G.gen p.1) hfam
    have h1 : MCat.comp (evalMor HQ G ι Hι F) (ι.mapHom k) = hpres.1 := by
      apply hpres.2.2
      intro p
      rw [MCat.assoc, ← ι.map_comp]
      change MCat.comp (evalMor HQ G ι Hι F) (ι.mapHom (QCat.comp (CA.desc _) (CA.inl p))) = _
      rw [CA.fac]
      exact evalMor_fac HQ G ι Hι F ⟨p.1, MCat.comp u (ι.mapHom p.2)⟩
    have h2 : MCat.comp u (ι.mapHom piA) = hpres.1 := by
      apply hpres.2.2
      intro p
      rw [MCat.assoc, ← ι.map_comp]
      change MCat.comp u (ι.mapHom (QCat.comp (CA.desc _) (CA.inl p))) = _
      rw [CA.fac]
    rw [h1, h2]
  let po := HQ.pushout k piA
  have hpo_epi : IsEpi QCat po.inl := epi_pushout_inl po hpiA
  let eB := Hι.presPushout k piA (evalMor HQ G ι Hι F) u hk_comm
  let picked := CW.pickQuot po.inl hpo_epi
  let α : CW.QuotIdx (coverObj HQ G ι F) := picked.1.1
  let iso : IsoObj QCat po.obj (CW.quotObj (coverObj HQ G ι F) α) := picked.1.2
  have hiso : QCat.comp iso.toHom po.inl = CW.quotMor (coverObj HQ G ι F) α := picked.2
  let eα : MCat.Hom (ι.mapObj (CW.quotObj (coverObj HQ G ι F) α)) F :=
    MCat.comp eB.1 (ι.mapHom iso.invHom)
  have heα : MCat.comp eα (ι.mapHom (CW.quotMor (coverObj HQ G ι F) α)) = evalMor HQ G ι Hι F := by
    calc
      MCat.comp (MCat.comp eB.1 (ι.mapHom iso.invHom)) (ι.mapHom (CW.quotMor (coverObj HQ G ι F) α))
          = MCat.comp eB.1 (ι.mapHom (QCat.comp iso.invHom (QCat.comp iso.toHom po.inl))) := by
            rw [MCat.assoc, ← ι.map_comp, ← hiso]
      _ = MCat.comp eB.1 (ι.mapHom po.inl) := by
            rw [← QCat.assoc, iso.inv_to, QCat.id_comp]
      _ = evalMor HQ G ι Hι F := eB.2.1
  let a : ValidQuot HQ G CW ι Hι F := ⟨α, ⟨eα, heα⟩⟩
  refine ⟨QCat.comp ((qCocone HQ G CW ι Hι F).inl a) (QCat.comp iso.toHom po.inr), ?_⟩
  calc
    MCat.comp (counitMor HQ G CW ι Hι F)
        (ι.mapHom (QCat.comp ((qCocone HQ G CW ι Hι F).inl a) (QCat.comp iso.toHom po.inr)))
        = MCat.comp (MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom ((qCocone HQ G CW ι Hι F).inl a)))
            (ι.mapHom (QCat.comp iso.toHom po.inr)) := by
          rw [ι.map_comp ((qCocone HQ G CW ι Hι F).inl a), ← MCat.assoc]
    _ = MCat.comp eα (ι.mapHom (QCat.comp iso.toHom po.inr)) := by
          rw [counitMor_inl]
    _ = MCat.comp eB.1 (ι.mapHom (QCat.comp (QCat.comp iso.invHom iso.toHom) po.inr)) := by
          rw [MCat.assoc, ← ι.map_comp, QCat.assoc]
    _ = MCat.comp eB.1 (ι.mapHom po.inr) := by
          rw [iso.inv_to, QCat.id_comp]
    _ = u := eB.2.2.1

private theorem liftMor_uniq {A : QCat.Obj} {F : MCat.Obj}
    (v₁ v₂ : QCat.Hom A (qObj HQ G CW ι Hι F))
    (h : MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom v₁) =
         MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom v₂)) :
    v₁ = v₂ := by
  let cq := HQ.coeq v₁ v₂
  have hpi_epi : IsEpi QCat cq.pi := epi_coeq_pi cq
  have hcomp_epi : IsEpi QCat (QCat.comp cq.pi (qBase HQ G CW ι Hι F)) :=
    epi_comp hpi_epi (qBase_epi HQ G CW ι Hι F)
  let w := Hι.presCoeq v₁ v₂ (counitMor HQ G CW ι Hι F) h
  let picked := CW.pickQuot (QCat.comp cq.pi (qBase HQ G CW ι Hι F)) hcomp_epi
  let α : CW.QuotIdx (coverObj HQ G ι F) := picked.1.1
  let iso : IsoObj QCat cq.obj (CW.quotObj (coverObj HQ G ι F) α) := picked.1.2
  have hiso : QCat.comp iso.toHom (QCat.comp cq.pi (qBase HQ G CW ι Hι F)) =
      CW.quotMor (coverObj HQ G ι F) α := picked.2
  let eα : MCat.Hom (ι.mapObj (CW.quotObj (coverObj HQ G ι F) α)) F :=
    MCat.comp w.1 (ι.mapHom iso.invHom)
  have heα : MCat.comp eα (ι.mapHom (CW.quotMor (coverObj HQ G ι F) α)) = evalMor HQ G ι Hι F := by
    calc
      MCat.comp (MCat.comp w.1 (ι.mapHom iso.invHom)) (ι.mapHom (CW.quotMor (coverObj HQ G ι F) α))
          = MCat.comp w.1 (ι.mapHom (QCat.comp iso.invHom
              (QCat.comp iso.toHom (QCat.comp cq.pi (qBase HQ G CW ι Hι F))))) := by
            rw [MCat.assoc, ← ι.map_comp, ← hiso]
      _ = MCat.comp w.1 (ι.mapHom (QCat.comp cq.pi (qBase HQ G CW ι Hι F))) := by
            rw [← QCat.assoc iso.invHom iso.toHom, iso.inv_to, QCat.id_comp]
      _ = MCat.comp (MCat.comp w.1 (ι.mapHom cq.pi)) (ι.mapHom (qBase HQ G CW ι Hι F)) := by
            rw [ι.map_comp, ← MCat.assoc]
      _ = MCat.comp (counitMor HQ G CW ι Hι F) (ι.mapHom (qBase HQ G CW ι Hι F)) := by
            rw [w.2.1]
      _ = evalMor HQ G ι Hι F := counitMor_base HQ G CW ι Hι F
  let a : ValidQuot HQ G CW ι Hι F := ⟨α, ⟨eα, heα⟩⟩
  let r : QCat.Hom cq.obj (qObj HQ G CW ι Hι F) :=
    QCat.comp ((qCocone HQ G CW ι Hι F).inl a) iso.toHom
  have hr : QCat.comp r cq.pi = QCat.id (qObj HQ G CW ι Hι F) := by
    apply qBase_epi HQ G CW ι Hι F
    calc
      QCat.comp (QCat.comp r cq.pi) (qBase HQ G CW ι Hι F)
          = QCat.comp ((qCocone HQ G CW ι Hι F).inl a)
              (QCat.comp iso.toHom (QCat.comp cq.pi (qBase HQ G CW ι Hι F))) := by
            exact (QCat.assoc r cq.pi (qBase HQ G CW ι Hι F)).trans
              (QCat.assoc ((qCocone HQ G CW ι Hι F).inl a) iso.toHom (QCat.comp cq.pi (qBase HQ G CW ι Hι F)))
      _ = QCat.comp ((qCocone HQ G CW ι Hι F).inl a) (CW.quotMor (coverObj HQ G ι F) a.1) :=
            congrArg (QCat.comp ((qCocone HQ G CW ι Hι F).inl a)) hiso
      _ = qBase HQ G CW ι Hι F := (qCocone HQ G CW ι Hι F).comm a
      _ = QCat.comp (QCat.id (qObj HQ G CW ι Hι F)) (qBase HQ G CW ι Hι F) := by
            rw [QCat.id_comp]
  calc
    v₁ = QCat.comp (QCat.id (qObj HQ G CW ι Hι F)) v₁ := (QCat.id_comp v₁).symm
    _ = QCat.comp (QCat.comp r cq.pi) v₁ := by rw [hr]
    _ = QCat.comp r (QCat.comp cq.pi v₁) := QCat.assoc r cq.pi v₁
    _ = QCat.comp r (QCat.comp cq.pi v₂) := by rw [cq.comm]
    _ = QCat.comp (QCat.comp r cq.pi) v₂ := (QCat.assoc r cq.pi v₂).symm
    _ = QCat.comp (QCat.id (qObj HQ G CW ι Hι F)) v₂ := by rw [hr]
    _ = v₂ := QCat.id_comp v₂

private def qFunctor : FunctorObj MCat QCat where
  mapObj F := qObj HQ G CW ι Hι F
  mapHom {X Y} f := (liftMor HQ G CW ι Hι (MCat.comp f (counitMor HQ G CW ι Hι X))).1
  map_id X := by
    apply liftMor_uniq HQ G CW ι Hι
    rw [(liftMor HQ G CW ι Hι _).2, MCat.id_comp, ι.map_id, MCat.comp_id]
  map_comp {X Y Z} g f := by
    apply liftMor_uniq HQ G CW ι Hι
    calc
      MCat.comp (counitMor HQ G CW ι Hι Z)
          (ι.mapHom (liftMor HQ G CW ι Hι (MCat.comp (MCat.comp g f) (counitMor HQ G CW ι Hι X))).1)
          = MCat.comp (MCat.comp g f) (counitMor HQ G CW ι Hι X) := (liftMor HQ G CW ι Hι _).2
      _ = MCat.comp g (MCat.comp f (counitMor HQ G CW ι Hι X)) := MCat.assoc _ _ _
      _ = MCat.comp g (MCat.comp (counitMor HQ G CW ι Hι Y)
            (ι.mapHom (liftMor HQ G CW ι Hι (MCat.comp f (counitMor HQ G CW ι Hι X))).1)) := by
          rw [(liftMor HQ G CW ι Hι (MCat.comp f (counitMor HQ G CW ι Hι X))).2]
      _ = MCat.comp (MCat.comp g (counitMor HQ G CW ι Hι Y))
            (ι.mapHom (liftMor HQ G CW ι Hι (MCat.comp f (counitMor HQ G CW ι Hι X))).1) :=
          (MCat.assoc _ _ _).symm
      _ = MCat.comp (MCat.comp (counitMor HQ G CW ι Hι Z)
            (ι.mapHom (liftMor HQ G CW ι Hι (MCat.comp g (counitMor HQ G CW ι Hι Y))).1))
            (ι.mapHom (liftMor HQ G CW ι Hι (MCat.comp f (counitMor HQ G CW ι Hι X))).1) := by
          rw [(liftMor HQ G CW ι Hι (MCat.comp g (counitMor HQ G CW ι Hι Y))).2]
      _ = MCat.comp (counitMor HQ G CW ι Hι Z)
            (ι.mapHom (QCat.comp
              (liftMor HQ G CW ι Hι (MCat.comp g (counitMor HQ G CW ι Hι Y))).1
              (liftMor HQ G CW ι Hι (MCat.comp f (counitMor HQ G CW ι Hι X))).1)) := by
          rw [MCat.assoc, ← ι.map_comp]

private def qAdjunction : Adjunction ι (qFunctor HQ G CW ι Hι) where
  homEquiv u := (liftMor HQ G CW ι Hι u).1
  homEquivInv v := MCat.comp (counitMor HQ G CW ι Hι _) (ι.mapHom v)
  left_inv u := (liftMor HQ G CW ι Hι u).2
  right_inv v := by
    apply liftMor_uniq HQ G CW ι Hι
    exact (liftMor HQ G CW ι Hι _).2
  nat_left h f := by
    apply liftMor_uniq HQ G CW ι Hι
    dsimp only [qFunctor]
    rw [(liftMor HQ G CW ι Hι _).2, ι.map_comp, ← MCat.assoc, (liftMor HQ G CW ι Hι _).2]
  nat_right k f := by
    apply liftMor_uniq HQ G CW ι Hι
    dsimp only [qFunctor]
    rw [(liftMor HQ G CW ι Hι _).2, ι.map_comp, ← MCat.assoc,
      (liftMor HQ G CW ι Hι _).2, MCat.assoc, (liftMor HQ G CW ι Hι f).2]

end DualSAFT

private theorem adj_counit_nat {C D : CatObj.{u}} {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) {A : C.Obj} {X : D.Obj} (g : C.Hom A (R.mapObj X)) :
    D.comp (adj.homEquivInv (C.id (R.mapObj X))) (L.mapHom g) = adj.homEquivInv g := by
  rw [← adj.left_inv (D.comp (adj.homEquivInv (C.id (R.mapObj X))) (L.mapHom g)),
    adj.nat_left, adj.right_inv, C.id_comp]

private def rightAdjoint_unique {C D : CatObj.{u}} {L : FunctorObj C D}
    {R₁ R₂ : FunctorObj D C} (adj₁ : Adjunction L R₁) (adj₂ : Adjunction L R₂) :
    NatIso R₁ R₂ where
  app X :=
    { toHom := adj₂.homEquiv (adj₁.homEquivInv (C.id (R₁.mapObj X)))
      invHom := adj₁.homEquiv (adj₂.homEquivInv (C.id (R₂.mapObj X)))
      inv_to := by
        rw [← adj₁.nat_left, adj_counit_nat adj₂, adj₂.left_inv, adj₁.right_inv]
      to_inv := by
        rw [← adj₂.nat_left, adj_counit_nat adj₁, adj₁.left_inv, adj₂.right_inv] }
  natural {X Y} f := by
    have hL : D.comp (adj₁.homEquivInv (C.id (R₁.mapObj Y))) (L.mapHom (R₁.mapHom f)) =
        D.comp f (adj₁.homEquivInv (C.id (R₁.mapObj X))) := by
      rw [← adj₁.left_inv (D.comp (adj₁.homEquivInv (C.id (R₁.mapObj Y))) (L.mapHom (R₁.mapHom f))),
        adj₁.nat_left, adj₁.right_inv, C.id_comp]
      rw [← adj₁.left_inv (D.comp f (adj₁.homEquivInv (C.id (R₁.mapObj X)))),
        adj₁.nat_right, adj₁.right_inv, C.comp_id]
    rw [← adj₂.nat_left, hL, adj₂.nat_right]

private theorem coreflection_of_fullFaithful {C D : CatObj.{u}}
    {L : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L R) (hff : IsFullFaithful L) :
    Nonempty (NatIso (idFunctor C) (compFunctor R L)) := by
  let η : ∀ X : C.Obj, C.Hom X (R.mapObj (L.mapObj X)) :=
    fun X => adj.homEquiv (D.id (L.mapObj X))
  have hη_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      C.comp (η Y) f = C.comp (R.mapHom (L.mapHom f)) (η X) := by
    intro X Y f
    change C.comp (adj.homEquiv (D.id (L.mapObj Y))) f =
      C.comp (R.mapHom (L.mapHom f)) (adj.homEquiv (D.id (L.mapObj X)))
    rw [← adj.nat_left, ← adj.nat_right, D.id_comp, D.comp_id]
  have hε_eq : ∀ X : C.Obj,
      D.comp (adj.homEquivInv (C.id (R.mapObj (L.mapObj X)))) (L.mapHom (η X)) = D.id (L.mapObj X) := by
    intro X
    have h1 := adj.nat_left (η X) (adj.homEquivInv (C.id (R.mapObj (L.mapObj X))))
    rw [adj.right_inv, C.id_comp] at h1
    calc
      D.comp (adj.homEquivInv (C.id (R.mapObj (L.mapObj X)))) (L.mapHom (η X))
          = adj.homEquivInv (adj.homEquiv (D.comp (adj.homEquivInv (C.id (R.mapObj (L.mapObj X)))) (L.mapHom (η X)))) :=
            (adj.left_inv _).symm
      _ = adj.homEquivInv (η X) := by rw [h1]
      _ = D.id (L.mapObj X) := adj.left_inv (D.id (L.mapObj X))
  let invH : ∀ X : C.Obj, C.Hom (R.mapObj (L.mapObj X)) X :=
    fun X => Classical.choose (hff (adj.homEquivInv (C.id (R.mapObj (L.mapObj X)))))
  have hinv_spec : ∀ X : C.Obj,
      L.mapHom (invH X) = adj.homEquivInv (C.id (R.mapObj (L.mapObj X))) ∧
      ∀ f', L.mapHom f' = adj.homEquivInv (C.id (R.mapObj (L.mapObj X))) → f' = invH X :=
    fun X => Classical.choose_spec (hff (adj.homEquivInv (C.id (R.mapObj (L.mapObj X)))))
  refine ⟨{
    app := fun X =>
      { toHom := η X
        invHom := invH X
        inv_to := by
          have hL : L.mapHom (C.comp (invH X) (η X)) = L.mapHom (C.id X) := by
            rw [L.map_comp, (hinv_spec X).1, hε_eq X, L.map_id]
          have hu := hff (L.mapHom (C.id X))
          rcases hu with ⟨f₀, _, huniq⟩
          exact (huniq (C.comp (invH X) (η X)) hL).trans (huniq (C.id X) rfl).symm
        to_inv := by
          have h1 : adj.homEquivInv (C.comp (η X) (invH X)) =
              adj.homEquivInv (C.id (R.mapObj (L.mapObj X))) := by
            have h2 := adj.nat_left (invH X) (D.id (L.mapObj X))
            rw [D.id_comp] at h2
            calc
              adj.homEquivInv (C.comp (η X) (invH X))
                  = adj.homEquivInv (adj.homEquiv (L.mapHom (invH X))) := by rw [← h2]
              _ = L.mapHom (invH X) := adj.left_inv _
              _ = adj.homEquivInv (C.id (R.mapObj (L.mapObj X))) := (hinv_spec X).1
          calc
            C.comp (η X) (invH X)
                = adj.homEquiv (adj.homEquivInv (C.comp (η X) (invH X))) := (adj.right_inv _).symm
            _ = adj.homEquiv (adj.homEquivInv (C.id (R.mapObj (L.mapObj X)))) := by rw [h1]
            _ = C.id (R.mapObj (L.mapObj X)) := adj.right_inv _ }
    natural := fun f => hη_nat f
  }⟩

/-! ### Section 3: Part 2 — Ringed-Site Comparison & Equivalence Descent -/

private def adjComp {C D E : CatObj.{u}}
    {L₁ : FunctorObj C D} {R₁ : FunctorObj D C} (adj₁ : Adjunction L₁ R₁)
    {L₂ : FunctorObj D E} {R₂ : FunctorObj E D} (adj₂ : Adjunction L₂ R₂) :
    Adjunction (compFunctor L₂ L₁) (compFunctor R₁ R₂) where
  homEquiv f := adj₁.homEquiv (adj₂.homEquiv f)
  homEquivInv g := adj₂.homEquivInv (adj₁.homEquivInv g)
  left_inv f := by
    dsimp only [compFunctor] at f ⊢
    rw [adj₁.left_inv, adj₂.left_inv]
  right_inv g := by
    dsimp only [compFunctor] at g ⊢
    rw [adj₂.right_inv, adj₁.right_inv]
  nat_left h f := by
    dsimp only [compFunctor] at f ⊢
    rw [adj₂.nat_left, adj₁.nat_left]
  nat_right k f := by
    dsimp only [compFunctor] at f ⊢
    rw [adj₂.nat_right, adj₁.nat_right]

private def adjTransportLeft {C D : CatObj.{u}}
    {L₁ L₂ : FunctorObj C D} {R : FunctorObj D C}
    (adj : Adjunction L₁ R) (α : NatIso L₁ L₂) : Adjunction L₂ R where
  homEquiv {A _} f := adj.homEquiv (D.comp f (α.app A).toHom)
  homEquivInv {A _} g := D.comp (adj.homEquivInv g) (α.app A).invHom
  left_inv {A _} f := by
    rw [adj.left_inv, D.assoc, (α.app A).to_inv, D.comp_id]
  right_inv {A _} g := by
    rw [D.assoc, (α.app A).inv_to, D.comp_id, adj.right_inv]
  nat_left {A B _} h f := by
    rw [D.assoc, ← α.natural h, ← D.assoc, adj.nat_left]
  nat_right {_ _ _} k f := by
    rw [D.assoc, adj.nat_right]

private def adjOfCatEquiv {C D : CatObj.{u}} (E : CatEquiv C D) :
    Adjunction E.fwd E.bwd := by
  let F := E.fwd
  let G := E.bwd
  let η := E.unitIso
  let ε := E.counitIso
  let ηto : ∀ A : C.Obj, C.Hom A (G.mapObj (F.mapObj A)) := fun A => (η.app A).toHom
  let ηinv : ∀ A : C.Obj, C.Hom (G.mapObj (F.mapObj A)) A := fun A => (η.app A).invHom
  let εto : ∀ X : D.Obj, D.Hom (F.mapObj (G.mapObj X)) X := fun X => (ε.app X).toHom
  let εinv : ∀ X : D.Obj, D.Hom X (F.mapObj (G.mapObj X)) := fun X => (ε.app X).invHom
  have hη_to_inv : ∀ A, C.comp (ηto A) (ηinv A) = C.id (G.mapObj (F.mapObj A)) :=
    fun A => (η.app A).to_inv
  have hη_inv_to : ∀ A, C.comp (ηinv A) (ηto A) = C.id A :=
    fun A => (η.app A).inv_to
  have hε_to_inv : ∀ X, D.comp (εto X) (εinv X) = D.id X :=
    fun X => (ε.app X).to_inv
  have hε_inv_to : ∀ X, D.comp (εinv X) (εto X) = D.id (F.mapObj (G.mapObj X)) :=
    fun X => (ε.app X).inv_to
  have hη_nat : ∀ {A B : C.Obj} (f : C.Hom A B),
      C.comp (ηto B) f = C.comp (G.mapHom (F.mapHom f)) (ηto A) :=
    fun f => η.natural f
  have hη_nat_inv : ∀ {A B : C.Obj} (f : C.Hom A B),
      C.comp (ηinv B) (G.mapHom (F.mapHom f)) = C.comp f (ηinv A) :=
    fun f => natIso_natural_inv η f
  have hε_nat : ∀ {X Y : D.Obj} (k : D.Hom X Y),
      D.comp (εto Y) (F.mapHom (G.mapHom k)) = D.comp k (εto X) :=
    fun k => ε.natural k
  have hε_nat_inv : ∀ {X Y : D.Obj} (k : D.Hom X Y),
      D.comp (εinv Y) k = D.comp (F.mapHom (G.mapHom k)) (εinv X) :=
    fun k => natIso_natural_inv ε k
  have hη_coh : ∀ A : C.Obj,
      G.mapHom (F.mapHom (ηto A)) = ηto (G.mapObj (F.mapObj A)) := by
    intro A
    have hn := hη_nat (ηto A)
    calc
      G.mapHom (F.mapHom (ηto A))
          = C.comp (G.mapHom (F.mapHom (ηto A))) (C.comp (ηto A) (ηinv A)) := by
            rw [hη_to_inv A, C.comp_id]
      _ = C.comp (C.comp (G.mapHom (F.mapHom (ηto A))) (ηto A)) (ηinv A) := by
            rw [C.assoc]
      _ = C.comp (C.comp (ηto (G.mapObj (F.mapObj A))) (ηto A)) (ηinv A) := by
            rw [← hn]
      _ = ηto (G.mapObj (F.mapObj A)) := by
            rw [C.assoc, hη_to_inv A, C.comp_id]
  have hε_coh : ∀ X : D.Obj,
      F.mapHom (G.mapHom (εto X)) = εto (F.mapObj (G.mapObj X)) := by
    intro X
    have hn := hε_nat (εto X)
    calc
      F.mapHom (G.mapHom (εto X))
          = D.comp (D.comp (εinv X) (εto X)) (F.mapHom (G.mapHom (εto X))) := by
            rw [hε_inv_to X, D.id_comp]
      _ = D.comp (εinv X) (D.comp (εto X) (F.mapHom (G.mapHom (εto X)))) := by
            rw [D.assoc]
      _ = D.comp (εinv X) (D.comp (εto X) (εto (F.mapObj (G.mapObj X)))) := by
            rw [hn]
      _ = εto (F.mapObj (G.mapObj X)) := by
            rw [← D.assoc, hε_inv_to X, D.id_comp]
  have hε_coh_inv : ∀ X : D.Obj,
      F.mapHom (G.mapHom (εinv X)) = εinv (F.mapObj (G.mapObj X)) := by
    intro X
    calc
      F.mapHom (G.mapHom (εinv X))
          = D.comp (εinv (F.mapObj (G.mapObj X)))
              (D.comp (εto (F.mapObj (G.mapObj X))) (F.mapHom (G.mapHom (εinv X)))) := by
            rw [← D.assoc, hε_inv_to, D.id_comp]
      _ = D.comp (εinv (F.mapObj (G.mapObj X)))
              (D.comp (F.mapHom (G.mapHom (εto X))) (F.mapHom (G.mapHom (εinv X)))) := by
            rw [← hε_coh X]
      _ = εinv (F.mapObj (G.mapObj X)) := by
            rw [← F.map_comp, ← G.map_comp, hε_to_inv X, G.map_id, F.map_id, D.comp_id]
  let ε' : ∀ X : D.Obj, D.Hom (F.mapObj (G.mapObj X)) X :=
    fun X => D.comp (εto X) (D.comp (F.mapHom (ηinv (G.mapObj X))) (F.mapHom (G.mapHom (εinv X))))
  have hε'_nat : ∀ {X Y : D.Obj} (k : D.Hom X Y),
      D.comp (ε' Y) (F.mapHom (G.mapHom k)) = D.comp k (ε' X) := by
    intro X Y k
    have h1 : D.comp (F.mapHom (G.mapHom (εinv Y))) (F.mapHom (G.mapHom k)) =
        D.comp (F.mapHom (G.mapHom (F.mapHom (G.mapHom k)))) (F.mapHom (G.mapHom (εinv X))) := by
      rw [← F.map_comp, ← G.map_comp, ← F.map_comp, ← G.map_comp]
      exact congrArg F.mapHom (congrArg G.mapHom (hε_nat_inv k))
    have h2 : D.comp (F.mapHom (ηinv (G.mapObj Y)))
        (F.mapHom (G.mapHom (F.mapHom (G.mapHom k)))) =
        D.comp (F.mapHom (G.mapHom k)) (F.mapHom (ηinv (G.mapObj X))) := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.mapHom (hη_nat_inv (G.mapHom k))
    calc
      D.comp (ε' Y) (F.mapHom (G.mapHom k))
          = D.comp (εto Y) (D.comp (F.mapHom (ηinv (G.mapObj Y)))
              (D.comp (F.mapHom (G.mapHom (εinv Y))) (F.mapHom (G.mapHom k)))) := by
            rw [D.assoc, D.assoc]
      _ = D.comp (εto Y) (D.comp (D.comp (F.mapHom (ηinv (G.mapObj Y)))
              (F.mapHom (G.mapHom (F.mapHom (G.mapHom k))))) (F.mapHom (G.mapHom (εinv X)))) := by
            rw [h1]; exact congrArg (D.comp (εto Y)) (D.assoc _ _ _).symm
      _ = D.comp (D.comp (εto Y) (F.mapHom (G.mapHom k)))
              (D.comp (F.mapHom (ηinv (G.mapObj X))) (F.mapHom (G.mapHom (εinv X)))) := by
            rw [h2, D.assoc, ← D.assoc]
      _ = D.comp k (ε' X) := by
            rw [hε_nat k, D.assoc]
  have htri₁ : ∀ A : C.Obj, D.comp (ε' (F.mapObj A)) (F.mapHom (ηto A)) = D.id (F.mapObj A) := by
    intro A
    calc
      D.comp (ε' (F.mapObj A)) (F.mapHom (ηto A))
          = D.comp (εto (F.mapObj A)) (D.comp (F.mapHom (ηinv (G.mapObj (F.mapObj A))))
              (D.comp (F.mapHom (G.mapHom (εinv (F.mapObj A)))) (F.mapHom (ηto A)))) := by
            rw [D.assoc, D.assoc]
      _ = D.comp (εto (F.mapObj A)) (D.comp (F.mapHom (ηinv (G.mapObj (F.mapObj A))))
              (D.comp (εinv (F.mapObj (G.mapObj (F.mapObj A)))) (F.mapHom (ηto A)))) := by
            rw [hε_coh_inv (F.mapObj A)]
      _ = D.comp (εto (F.mapObj A)) (D.comp
              (D.comp (F.mapHom (ηinv (G.mapObj (F.mapObj A))))
                (F.mapHom (G.mapHom (F.mapHom (ηto A)))))
              (εinv (F.mapObj A))) := by
            rw [hε_nat_inv (F.mapHom (ηto A))]; exact congrArg (D.comp (εto (F.mapObj A))) (D.assoc _ _ _).symm
      _ = D.comp (εto (F.mapObj A)) (D.comp (D.id _) (εinv (F.mapObj A))) := by
            rw [hη_coh A, ← F.map_comp, hη_inv_to, F.map_id]
      _ = D.id (F.mapObj A) := by
            rw [D.id_comp, hε_to_inv]
  have htri₂ : ∀ X : D.Obj, C.comp (G.mapHom (ε' X)) (ηto (G.mapObj X)) = C.id (G.mapObj X) := by
    intro X
    have hηinv_cancel : C.comp (G.mapHom (F.mapHom (ηinv (G.mapObj X))))
        (ηto (G.mapObj (F.mapObj (G.mapObj X)))) = C.id (G.mapObj (F.mapObj (G.mapObj X))) := by
      rw [← hη_coh (G.mapObj X), ← G.map_comp, ← F.map_comp, hη_inv_to (G.mapObj X),
        F.map_id, G.map_id]
    calc
      C.comp (G.mapHom (ε' X)) (ηto (G.mapObj X))
          = C.comp (G.mapHom (εto X)) (C.comp (G.mapHom (F.mapHom (ηinv (G.mapObj X))))
              (C.comp (G.mapHom (F.mapHom (G.mapHom (εinv X)))) (ηto (G.mapObj X)))) := by
            rw [G.map_comp, G.map_comp, C.assoc, C.assoc]
      _ = C.comp (G.mapHom (εto X)) (C.comp
              (C.comp (G.mapHom (F.mapHom (ηinv (G.mapObj X))))
                (ηto (G.mapObj (F.mapObj (G.mapObj X)))))
              (G.mapHom (εinv X))) := by
            rw [← hη_nat (G.mapHom (εinv X))]; exact congrArg (C.comp (G.mapHom (εto X))) (C.assoc _ _ _).symm
      _ = C.comp (G.mapHom (εto X)) (G.mapHom (εinv X)) := by
            rw [hηinv_cancel, C.id_comp]
      _ = C.id (G.mapObj X) := by
            rw [← G.map_comp, hε_to_inv X, G.map_id]
  exact
    { homEquiv := fun {A _} f => C.comp (G.mapHom f) (ηto A)
      homEquivInv := fun {_ X} g => D.comp (ε' X) (F.mapHom g)
      left_inv := fun {A _} f => by
        rw [F.map_comp, ← D.assoc, hε'_nat f, D.assoc, htri₁ A, D.comp_id]
      right_inv := fun {A X} g => by
        rw [G.map_comp, C.assoc, ← hη_nat g, ← C.assoc, htri₂ X, C.id_comp]
      nat_left := fun {A B _} h f => by
        rw [G.map_comp, C.assoc, ← hη_nat h, ← C.assoc]
      nat_right := fun {_ _ _} k f => by
        rw [G.map_comp, C.assoc] }

/-! ### Section 4: Part 3 — Inherited Grothendieck Site & Pullback Ring Presheaf -/

private theorem isCartesian_id {χ C : CatObj.{u}} (p : FunctorObj χ C) (X : χ.Obj) :
    IsCartesian p (χ.id X) := by
  intro Z ψ h hcomm
  rw [p.map_id, C.id_comp] at hcomm
  refine ⟨ψ, hcomm.symm, χ.id_comp ψ, ?_⟩
  intro u' _ h2
  rw [χ.id_comp] at h2
  exact h2

private theorem isCartesian_comp {χ C : CatObj.{u}} (p : FunctorObj χ C)
    {X Y Z : χ.Obj} {φ : χ.Hom Y Z} {ψ : χ.Hom X Y}
    (hφ : IsCartesian p φ) (hψ : IsCartesian p ψ) :
    IsCartesian p (χ.comp φ ψ) := by
  intro W θ h hcomm
  rw [p.map_comp, C.assoc] at hcomm
  rcases hφ θ (C.comp (p.mapHom ψ) h) hcomm with ⟨v, hv_p, hv_c, hv_u⟩
  rcases hψ v h hv_p.symm with ⟨u, hu_p, hu_c, hu_u⟩
  refine ⟨u, hu_p, ?_, ?_⟩
  · rw [χ.assoc, hu_c, hv_c]
  · intro u' hu'_p hu'_c
    have hvu : χ.comp ψ u' = v := by
      apply hv_u
      · rw [p.map_comp, hu'_p]
      · rw [← χ.assoc, hu'_c]
    exact hu_u u' hu'_p hvu

private theorem coverFam_eq_of_proj {C : CatObj.{u}} {U : C.Obj}
    {I : Type u} {d₁ d₂ : I → C.Obj}
    {m₁ : ∀ i, C.Hom (d₁ i) U} {m₂ : ∀ i, C.Hom (d₂ i) U}
    (hd : ∀ i, d₁ i = d₂ i)
    (hm : ∀ i, C.comp (m₁ i) (cast (congrArg (C.Hom (d₂ i)) (hd i).symm) (C.id (d₂ i))) = m₂ i) :
    (⟨I, d₁, m₁⟩ : CoverFam C U) = ⟨I, d₂, m₂⟩ := by
  have hfun : d₁ = d₂ := funext hd
  cases hfun
  congr
  funext i
  have hi := hm i
  change C.comp (m₁ i) (C.id (d₁ i)) = m₂ i at hi
  rw [C.comp_id] at hi
  exact hi

private def inheritedSite {C : CatObj.{u}} (S : GrothSite C) (F : FibredCat C) :
    GrothSite F.total where
  IsCover := InheritedCover S F
  id_cover X := by
    refine ⟨fun _ => isCartesian_id F.proj X, ?_⟩
    have heq : (⟨PUnit, fun _ => F.proj.mapObj X, fun _ => F.proj.mapHom (F.total.id X)⟩ :
        CoverFam C (F.proj.mapObj X)) =
        ⟨PUnit, fun _ => F.proj.mapObj X, fun _ => C.id (F.proj.mapObj X)⟩ := by
      congr
      funext _
      exact F.proj.map_id X
    rw [heq]
    exact S.id_cover (F.proj.mapObj X)
  pb_cover {X Y} f 𝒰 h𝒰 := by
    rcases S.pb_cover (F.proj.mapHom f)
      ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩ h𝒰.2 with
      ⟨𝒱b, h𝒱b_cov, h𝒱b_fac⟩
    let lifts := fun j : 𝒱b.Idx => F.cartLift Y (𝒱b.mor j)
    let 𝒱 : CoverFam F.total Y :=
      ⟨𝒱b.Idx, fun j => (lifts j).1, fun j => (lifts j).2.1⟩
    have hproj_eq :
        (⟨𝒱.Idx, fun j => F.proj.mapObj (𝒱.dom j), fun j => F.proj.mapHom (𝒱.mor j)⟩ :
          CoverFam C (F.proj.mapObj Y)) = 𝒱b :=
      coverFam_eq_of_proj (fun j => (lifts j).2.2.1) (fun j => (lifts j).2.2.2.2)
    refine ⟨𝒱, ⟨fun j => (lifts j).2.2.2.1, ?_⟩, ?_⟩
    · rw [hproj_eq]
      exact h𝒱b_cov
    · intro j
      rcases h𝒱b_fac j with ⟨i, g, hg⟩
      have hEq : F.proj.mapObj (𝒱.dom j) = 𝒱b.dom j := (lifts j).2.2.1
      let g' : C.Hom (F.proj.mapObj (𝒱.dom j)) (F.proj.mapObj (𝒰.dom i)) :=
        C.comp g (cast (congrArg (fun W => C.Hom W (𝒱b.dom j)) hEq.symm) (C.id (𝒱b.dom j)))
      have hbase : C.comp (F.proj.mapHom (𝒰.mor i)) g' =
          F.proj.mapHom (F.total.comp f (𝒱.mor j)) := by
        have hlift_mor : C.comp (F.proj.mapHom (𝒱.mor j))
            (cast (congrArg (C.Hom (𝒱b.dom j)) hEq.symm) (C.id (𝒱b.dom j))) = 𝒱b.mor j :=
          (lifts j).2.2.2.2
        have haux : ∀ (A : C.Obj) (he : A = 𝒱b.dom j) (m : C.Hom A (F.proj.mapObj Y)),
            C.comp m (cast (congrArg (C.Hom (𝒱b.dom j)) he.symm) (C.id (𝒱b.dom j))) = 𝒱b.mor j →
            C.comp (F.proj.mapHom (𝒰.mor i))
              (C.comp g (cast (congrArg (fun W => C.Hom W (𝒱b.dom j)) he.symm) (C.id (𝒱b.dom j)))) =
            C.comp (F.proj.mapHom f) m := by
          intro A he m hm
          cases he
          change C.comp m (C.id _) = 𝒱b.mor j at hm
          rw [C.comp_id] at hm
          change C.comp (F.proj.mapHom (𝒰.mor i)) (C.comp g (C.id _)) = C.comp (F.proj.mapHom f) m
          rw [C.comp_id, ← hg, hm]
        rw [F.proj.map_comp]
        exact haux (F.proj.mapObj (𝒱.dom j)) hEq (F.proj.mapHom (𝒱.mor j)) hlift_mor
      rcases h𝒰.1 i (F.total.comp f (𝒱.mor j)) g' hbase with ⟨u, _, hu_c, _⟩
      exact ⟨i, u, hu_c.symm⟩
  trans_cover {X} 𝒰 h𝒰 𝒱 h𝒱 := by
    refine ⟨fun p => isCartesian_comp F.proj (h𝒰.1 p.1) ((h𝒱 p.1).1 p.2), ?_⟩
    have hS := S.trans_cover
      ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩ h𝒰.2
      (fun i => ⟨(𝒱 i).Idx, fun j => F.proj.mapObj ((𝒱 i).dom j),
        fun j => F.proj.mapHom ((𝒱 i).mor j)⟩)
      (fun i => (h𝒱 i).2)
    have heq :
        (⟨Σ i : 𝒰.Idx, (𝒱 i).Idx,
          fun p => F.proj.mapObj ((𝒱 p.1).dom p.2),
          fun p => F.proj.mapHom (F.total.comp (𝒰.mor p.1) ((𝒱 p.1).mor p.2))⟩ :
          CoverFam C (F.proj.mapObj X)) =
        ⟨Σ i : 𝒰.Idx, (𝒱 i).Idx,
          fun p => F.proj.mapObj ((𝒱 p.1).dom p.2),
          fun p => C.comp (F.proj.mapHom (𝒰.mor p.1)) (F.proj.mapHom ((𝒱 p.1).mor p.2))⟩ := by
      congr
      funext p
      exact F.proj.map_comp (𝒰.mor p.1) ((𝒱 p.1).mor p.2)
    rw [heq]
    exact hS

private def pullbackRingPresheaf {C : CatObj.{u}} (F : FibredCat C) (O : RingPresheaf C) :
    RingPresheaf F.total where
  ring X := O.ring (F.proj.mapObj X)
  res φ := O.res (F.proj.mapHom φ)
  res_id X x := by rw [F.proj.map_id, O.res_id]
  res_comp φ ψ x := by rw [F.proj.map_comp, O.res_comp]

end OMA.P_mo_234550

open OMA.P_mo_234550 in
theorem OMA.solution : type_of% @OMA.S_mo_234550.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro QCat MCat HQ G CW ι Hι
    refine ⟨qFunctor HQ G CW ι Hι, qAdjunction HQ G CW ι Hι, ?_, ?_⟩
    · intro Q' adj'
      exact ⟨rightAdjoint_unique (qAdjunction HQ G CW ι Hι) adj'⟩
    · intro hff
      exact coreflection_of_fullFaithful (qAdjunction HQ G CW ι Hι) hff
  · intro Q₁ M₁ Q₂ M₂ ι₁ ι₂ Q₁R Q₂R adj₁ adj₂ fPull fPush adjF fPullQC hcomm
    have adjLeft : Adjunction (compFunctor ι₂ fPullQC) (compFunctor Q₁R fPush) :=
      adjTransportLeft (adjComp adj₁ adjF) hcomm
    refine ⟨?_, ?_⟩
    · intro fPushQC adjQC
      exact ⟨rightAdjoint_unique adjLeft (adjComp adjQC adj₂)⟩
    · intro E hEfwd
      subst hEfwd
      have hIso1 : NatIso (compFunctor Q₁R fPush) (compFunctor E.bwd Q₂R) :=
        rightAdjoint_unique adjLeft (adjComp (adjOfCatEquiv E) adj₂)
      have hIso2 : NatIso (compFunctor E.fwd (compFunctor Q₁R fPush))
          (compFunctor E.fwd (compFunctor E.bwd Q₂R)) :=
        natIsoWhiskerLeft E.fwd hIso1
      have hIso3 : NatIso (compFunctor E.fwd (compFunctor E.bwd Q₂R))
          (compFunctor (compFunctor E.fwd E.bwd) Q₂R) :=
        natIsoSymm (natIsoCompAssoc E.fwd E.bwd Q₂R)
      have hIso4 : NatIso (compFunctor (compFunctor E.fwd E.bwd) Q₂R)
          (compFunctor (idFunctor Q₂) Q₂R) :=
        natIsoWhiskerRight E.counitIso Q₂R
      have hIso5 : NatIso (compFunctor (idFunctor Q₂) Q₂R) Q₂R :=
        natIsoIdLeft Q₂R
      exact ⟨natIsoSymm (natIsoTrans hIso2 (natIsoTrans hIso3 (natIsoTrans hIso4 hIso5)))⟩
  · intro C S F O
    refine ⟨inheritedSite S F, pullbackRingPresheaf F O, ?_, ?_, ?_, ?_⟩
    · intro X 𝒰
      exact Iff.rfl
    · intro X 𝒰 h𝒰
      exact h𝒰.2
    · intro X 𝒰 h𝒰
      let lifts := fun i : 𝒰.Idx => F.cartLift X (𝒰.mor i)
      let 𝒱 : CoverFam F.total X :=
        ⟨𝒰.Idx, fun i => (lifts i).1, fun i => (lifts i).2.1⟩
      have hproj_eq :
          (⟨𝒱.Idx, fun i => F.proj.mapObj (𝒱.dom i), fun i => F.proj.mapHom (𝒱.mor i)⟩ :
            CoverFam C (F.proj.mapObj X)) = 𝒰 :=
        coverFam_eq_of_proj (fun i => (lifts i).2.2.1) (fun i => (lifts i).2.2.2.2)
      refine ⟨𝒱, ⟨fun i => (lifts i).2.2.2.1, ?_⟩, ?_⟩
      · rw [hproj_eq]
        exact h𝒰
      · intro i
        have hEq : F.proj.mapObj (𝒱.dom i) = 𝒰.dom i := (lifts i).2.2.1
        have hlift_mor : C.comp (F.proj.mapHom (𝒱.mor i))
            (cast (congrArg (C.Hom (𝒰.dom i)) hEq.symm) (C.id (𝒰.dom i))) = 𝒰.mor i :=
          (lifts i).2.2.2.2
        refine ⟨i, cast (congrArg (fun W => C.Hom W (𝒰.dom i)) hEq.symm) (C.id (𝒰.dom i)), ?_⟩
        have haux : ∀ (A : C.Obj) (he : A = 𝒰.dom i) (m : C.Hom A (F.proj.mapObj X)),
            C.comp m (cast (congrArg (C.Hom (𝒰.dom i)) he.symm) (C.id (𝒰.dom i))) = 𝒰.mor i →
            m = C.comp (𝒰.mor i) (cast (congrArg (fun W => C.Hom W (𝒰.dom i)) he.symm) (C.id (𝒰.dom i))) := by
          intro A he m hm
          cases he
          change C.comp m (C.id _) = 𝒰.mor i at hm
          rw [C.comp_id] at hm
          change m = C.comp (𝒰.mor i) (C.id _)
          rw [C.comp_id]
          exact hm
        exact haux (F.proj.mapObj (𝒱.dom i)) hEq (F.proj.mapHom (𝒱.mor i)) hlift_mor
    · refine ⟨fun _ => rfl, ?_⟩
      intro X Y φ a
      rfl
