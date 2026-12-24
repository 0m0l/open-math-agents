import OMAStatements.S_mo_356444
import Mathlib.Tactic

open OMA.S_mo_356444

namespace OMA.P_mo_356444
variable {C D E : Cat}

def seq {F G H : Functor C D} (a : NatTrans F G) (b : NatTrans G H) : NatTrans F H where
  app X := D.comp (a.app X) (b.app X)
  naturality f := by rw [← D.assoc, a.naturality, D.assoc, b.naturality, ← D.assoc]

def pointIso {F G : Functor C D} (a : NatTrans F G)
    (i : ∀ X, Inv (a.app X)) : NatIso F G where
  hom := a
  inv :=
    { app := fun X => (i X).inv
      naturality := fun {X Y} f => by
        calc
          _ = D.comp (i X).inv
                (D.comp (a.app X) (D.comp (G.map f) (i Y).inv)) := by
                  rw [← D.assoc (i X).inv, (i X).inv_hom, D.id_comp]
          _ = _ := by
            rw [← D.assoc (a.app X), ← a.naturality, D.assoc (F.map f),
              (i Y).hom_inv, D.comp_id] }
  hom_inv X := (i X).hom_inv
  inv_hom X := (i X).inv_hom

def isoSeq {F G H : Functor C D} (a : NatIso F G) (b : NatIso G H) : NatIso F H where
  hom := seq a.hom b.hom
  inv := seq b.inv a.inv
  hom_inv X := by
    dsimp [seq]
    rw [D.assoc, ← D.assoc (b.hom.app X), b.hom_inv, D.id_comp, a.hom_inv]
  inv_hom X := by
    dsimp [seq]
    rw [D.assoc, ← D.assoc (a.inv.app X), a.inv_hom, D.id_comp, b.inv_hom]

def isoRev {F G : Functor C D} (a : NatIso F G) : NatIso G F :=
  ⟨a.inv, a.hom, a.inv_hom, a.hom_inv⟩

variable {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
variable {L : Localization C W} {F : Functor C D}

def liftIso {H G : Functor L.Ho D}
    (i : NatIso (compFunctor L.loc H) (compFunctor L.loc G)) : NatIso H G where
  hom := L.liftNat i.hom
  inv := L.liftNat i.inv
  hom_inv := L.liftNat_unique (seq (L.liftNat i.hom) (L.liftNat i.inv))
    { app := fun Y => D.id (H.obj Y)
      naturality := fun f => by rw [D.id_comp, D.comp_id] }
    (fun X => by
      change D.comp ((L.liftNat i.hom).app (L.loc.obj X))
        ((L.liftNat i.inv).app (L.loc.obj X)) = _
      rw [L.liftNat_app, L.liftNat_app]
      exact i.hom_inv X)
  inv_hom := L.liftNat_unique (seq (L.liftNat i.inv) (L.liftNat i.hom))
    { app := fun Y => D.id (G.obj Y)
      naturality := fun f => by rw [D.id_comp, D.comp_id] }
    (fun X => by
      change D.comp ((L.liftNat i.inv).app (L.loc.obj X))
        ((L.liftNat i.hom).app (L.loc.obj X)) = _
      rw [L.liftNat_app, L.liftNat_app]
      exact i.inv_hom X)

variable (d : RightDeformation C W F)

def mappedInv (G : Functor C D) {X Y : C.Obj} {f : C.Hom X Y} (i : Inv f) :
    Inv (G.map f) :=
  ⟨G.map i.inv, by rw [← G.map_comp, i.hom_inv, G.map_id],
    by rw [← G.map_comp, i.inv_hom, G.map_id]⟩

def unitR : NatTrans F (compFunctor d.R F) where
  app X := F.map (d.r.app X)
  naturality f := by
    dsimp
    rw [← F.map_comp, ← F.map_comp, d.r.naturality]

def move (G : Functor L.Ho D) :
    NatIso (compFunctor L.loc G) (compFunctor d.R (compFunctor L.loc G)) :=
  pointIso
    { app := fun X => (compFunctor L.loc G).map (d.r.app X)
      naturality := fun f => by
        change D.comp ((compFunctor L.loc G).map f) _
          = D.comp _ ((compFunctor L.loc G).map (d.R.map f))
        rw [← (compFunctor L.loc G).map_comp, ← (compFunctor L.loc G).map_comp, d.r.naturality] }
    (fun X => mappedInv G (L.inverts (d.r.app X) (d.r_weak X)))

def whisk {G H : Functor C D} (R : Functor E C) (a : NatTrans G H) :
    NatTrans (compFunctor R G) (compFunctor R H) :=
  ⟨fun X => a.app (R.obj X), fun f => a.naturality (R.map f)⟩

def extR {G : Functor L.Ho D} (b : NatTrans F (compFunctor L.loc G)) :
    NatTrans (compFunctor d.R F) (compFunctor L.loc G) :=
  seq (whisk d.R b) (move d G).inv

theorem extR_unit {G : Functor L.Ho D} (b : NatTrans F (compFunctor L.loc G)) (X : C.Obj) :
    D.comp ((unitR d).app X) ((extR d b).app X) = b.app X := by
  change D.comp (F.map (d.r.app X)) (D.comp (b.app (d.R.obj X)) ((move d G).inv.app X)) = _
  rw [← D.assoc, b.naturality (d.r.app X), D.assoc]
  change D.comp (b.app X) (D.comp ((move d G).hom.app X) ((move d G).inv.app X)) = _
  rw [(move d G).hom_inv, D.comp_id]

theorem derived {RF : Functor L.Ho D}
    (e : NatIso (compFunctor L.loc RF) (compFunctor d.R F)) :
    IsRightDerived L F RF (seq (unitR d) e.inv) := by
  intro G b
  refine ⟨⟨L.liftNat (seq e.hom (extR d b)), ?_⟩, ?_⟩
  · intro X
    rw [L.liftNat_app]
    dsimp only [seq]
    rw [D.assoc, ← D.assoc (e.inv.app X), e.inv_hom, D.id_comp, extR_unit]
  · intro p q hp hq
    apply L.liftNat_unique p q
    intro X
    let Y := d.R.obj X
    have i : Inv ((seq (unitR d) e.inv).app Y) :=
      ⟨D.comp (e.hom.app Y) (d.F_inverts_A (d.R_acyclic X) (d.R_acyclic Y)
        (d.r.app Y) (d.r_weak Y)).inv, by
          dsimp only [seq, unitR]
          rw [D.assoc, ← D.assoc (e.inv.app Y), e.inv_hom, D.id_comp, Inv.hom_inv],
        by
          dsimp only [seq, unitR]
          rw [D.assoc, ← D.assoc _ (F.map (d.r.app Y)), Inv.inv_hom, D.id_comp, e.hom_inv]⟩
    have he := congrArg (D.comp i.inv) ((hp Y).trans (hq Y).symm)
    simp only [← D.assoc, i.inv_hom, D.id_comp] at he
    have h := (p.naturality (L.loc.map (d.r.app X))).symm.trans
      (he ▸ q.naturality (L.loc.map (d.r.app X)))
    have j := mappedInv G (L.inverts _ (d.r_weak X))
    have hh := congrArg (fun f => D.comp f j.inv) h
    simpa only [D.assoc, j.hom_inv, D.comp_id] using hh

theorem unique {P Q : Functor L.Ho D}
    {a : NatTrans F (compFunctor L.loc P)} {b : NatTrans F (compFunctor L.loc Q)}
    (ha : IsRightDerived L F P a) (hb : IsRightDerived L F Q b) :
    ∃ i : NatIso P Q, ∀ X, D.comp (a.app X) (i.hom.app (L.loc.obj X)) = b.app X := by
  obtain ⟨p, hp⟩ := (ha Q b).1
  obtain ⟨q, hq⟩ := (hb P a).1
  refine ⟨⟨p, q, ?_, ?_⟩, hp⟩
  · exact (ha P a).2 (seq p q) ⟨fun Y => D.id (P.obj Y), fun f => by rw [D.id_comp, D.comp_id]⟩
      (fun X => by dsimp only [seq]; rw [← D.assoc, hp, hq]) (fun X => D.comp_id _)
  · exact (hb Q b).2 (seq q p) ⟨fun Y => D.id (Q.obj Y), fun f => by rw [D.id_comp, D.comp_id]⟩
      (fun X => by dsimp only [seq]; rw [← D.assoc, hq, hp]) (fun X => D.comp_id _)

def desc (L : Localization C W) (d : RightDeformation C W F) :=
  L.descend (compFunctor d.R F) fun w hw =>
    d.F_inverts_A (d.R_acyclic _) (d.R_acyclic _) _ (d.R_preserves_W w hw)

theorem compare {P G : Functor L.Ho D} (e : NatIso (compFunctor L.loc P) (compFunctor d.R F))
    (b : NatTrans F (compFunctor L.loc G)) (hb : ∀ X, d.A X → Inv (b.app X)) :
    ∃ i : NatIso P G, ∀ X, D.comp ((seq (unitR d) e.inv).app X) (i.hom.app (L.loc.obj X)) = b.app X := by
  let j := pointIso (whisk d.R b) fun X => hb _ (d.R_acyclic X)
  refine ⟨liftIso (isoSeq e (isoSeq j (isoRev (move d G)))), ?_⟩
  intro X
  change D.comp _ ((L.liftNat (seq e.hom (extR d b))).app (L.loc.obj X)) = _
  rw [L.liftNat_app]
  dsimp only [seq]
  rw [D.assoc, ← D.assoc (e.inv.app X), e.inv_hom, D.id_comp, extR_unit]

end OMA.P_mo_356444

open OMA.P_mo_356444

theorem OMA.solution : type_of% @OMA.S_mo_356444.main := by
  intro C D W L F
  refine ⟨?_, fun _ _ _ _ => unique, ?_, ?_⟩
  · intro d
    exact ⟨(desc L d).1, _, derived d (desc L d).2, ⟨(desc L d).2⟩⟩
  · intro d RF a H b ha hb
    let s := desc L d
    obtain ⟨i, hi⟩ := unique ha (derived d s.2)
    obtain ⟨j, hj⟩ := compare d s.2 b hb
    exact ⟨isoSeq i j, fun X => by dsimp [isoSeq, seq]; rw [← D.assoc, hi, hj]⟩
  · intro d₁ d₂
    let s := desc L d₁
    let t := desc L d₂
    obtain ⟨i, _⟩ := unique (derived d₁ s.2) (derived d₂ t.2)
    let j : NatIso (compFunctor L.loc s.1) (compFunctor L.loc t.1) :=
      ⟨whisk L.loc i.hom, whisk L.loc i.inv, fun X => i.hom_inv _, fun X => i.inv_hom _⟩
    exact ⟨isoSeq (isoRev s.2) (isoSeq j t.2)⟩
