import OMAStatements.S_mo_326900

open OMA.S_mo_326900

namespace OMA.P_mo_326900
universe u v w z

theorem nt_eq {C : Cat.{u,v}} {D : Cat.{w,z}} {F G : CatFunctor C D}
    {a b : NatTrans F G} (h : a.app = b.app) : a = b := by
  cases a; cases b; cases h; rfl

theorem leftpres {B C : Cat.{1,0}} {L : CatFunctor B C} (a : IsLeftAdjoint L)
    (J : Cat.{0,0}) : PreservesColimitsOfShape J L := by
  intro D c hc
  let lift (s : Cocone (functorComp D L)) : Cocone D :=
    { pt := a.R.obj s.pt
      ι := fun j => a.homEquiv _ _ (s.ι j)
      w := fun {j k} f =>
        (a.homEquiv_nat_left s.pt (D.map f) (s.ι k)).symm.trans
          (congrArg (a.homEquiv (D.obj j) s.pt) (s.w f)) }
  refine ⟨{ desc := fun s => (a.homEquiv _ _).symm (hc.desc (lift s))
            fac := ?_, uniq := ?_ }⟩
  · intro s j
    apply (a.homEquiv _ _).injective
    calc
      _ = B.comp (c.ι j) (a.homEquiv c.pt s.pt ((a.homEquiv c.pt s.pt).symm (hc.desc (lift s)))) :=
        a.homEquiv_nat_left s.pt (c.ι j) _
      _ = B.comp (c.ι j) (hc.desc (lift s)) :=
        congrArg (B.comp (c.ι j)) (Equiv.apply_symm_apply _ _)
      _ = _ := hc.fac (lift s) j
  · intro s m hm
    apply (a.homEquiv _ _).injective
    refine (hc.uniq (lift s) _ (fun j => ?_)).trans (Equiv.apply_symm_apply _ _).symm
    exact (a.homEquiv_nat_left s.pt (c.ι j) m).symm.trans
      (congrArg (a.homEquiv (D.obj j) s.pt) (hm j))

theorem yonpres (J A : Cat.{0,0}) : PreservesColimitsOfShape J (covYoneda A) := by
  intro D c hc
  let lift (s : Cocone (functorComp D (covYoneda A))) (b : A.Obj) (x : s.pt.obj b) :
      Cocone D :=
    { pt := b
      ι := fun j => (s.ι j).app b x
      w := fun f => congrFun (congrFun (congrArg NatTrans.app (s.w f)) b) x }
  refine ⟨{ desc := fun s => { app := fun b x => hc.desc (lift s b x), naturality := ?_ }
            fac := ?_, uniq := ?_ }⟩
  · intro b d f
    funext x
    change hc.desc (lift _ d (s.pt.map f x)) = A.comp (hc.desc (lift _ b x)) f
    symm
    apply hc.uniq (lift s d (s.pt.map f x))
    intro j
    change A.comp (c.ι j) (A.comp (hc.desc (lift s b x)) f) = (s.ι j).app d (s.pt.map f x)
    rw [← A.comp_assoc, hc.fac]
    exact (congrFun ((s.ι j).naturality f) x).symm
  · intro s j
    apply nt_eq
    funext b x
    exact hc.fac (lift s b x) j
  · intro s m hm
    apply nt_eq
    funext b x
    apply hc.uniq (lift s b x)
    intro j
    exact congrFun (congrFun (congrArg NatTrans.app (hm j)) b) x

abbrev B := CoPShOpCat unitCat
abbrev Y := covYoneda unitCat
abbrev star : unitCat.Obj := PUnit.unit
def constant (C : Cat.{u,v}) (D : Cat.{w,z}) (p : D.Obj) : CatFunctor C D :=
  { obj := fun _ => p, map := fun _ => D.id p, map_id := fun _ => rfl,
    map_comp := fun _ _ => (D.id_comp _).symm }

theorem umap (F : CatFunctor unitCat TypeCat) {a b : unitCat.Obj} (f : unitCat.Hom a b) :
    HEq (F.map f) (fun x : F.obj star => x) := by
  cases a; cases b; cases f; exact heq_of_eq (F.map_id star)

def unitNat (F G : CatFunctor unitCat TypeCat) (f : F.obj star → G.obj star) :
    NatTrans F G :=
  { app := fun a => by cases a; exact f
    naturality := by intro a b g; cases a; cases b; cases g
                     change TypeCat.comp (F.map (unitCat.id star)) f =
                       TypeCat.comp f (G.map (unitCat.id star))
                     rw [F.map_id, G.map_id]; rfl }

def toP (P : B.Obj) : B.Hom (Y.obj star) P := unitNat P (Y.obj star) (fun _ => PUnit.unit)
def fromP (P : B.Obj) (p : P.obj star) : B.Hom P (Y.obj star) :=
  unitNat (Y.obj star) P (fun _ => p)

theorem from_eq (P Q : B.Obj) (f : B.Hom P Q) (q : Q.obj star) :
    B.comp f (fromP Q q) = fromP P (f.app star q) := by
  apply nt_eq
  funext a h
  cases a; cases h; rfl

theorem to_eq (P Q : B.Obj) (f : B.Hom P Q) : B.comp (toP P) f = toP Q := by
  apply nt_eq; funext a x; cases a; exact @Subsingleton.elim PUnit inferInstance _ _

theorem to_self : toP (Y.obj star) = B.id (Y.obj star) := by
  apply nt_eq; funext a x; cases a; exact @Subsingleton.elim PUnit inferInstance _ _

theorem from_self (x : (Y.obj star).obj star) : fromP (Y.obj star) x = B.id (Y.obj star) := by
  apply nt_eq; funext a h; cases a; exact @Subsingleton.elim PUnit inferInstance _ _

def lan (F : CatFunctor unitCat TypeCat) := constant B TypeCat (F.obj star)
def eta (F : CatFunctor unitCat TypeCat) : NatTrans F (functorComp Y (lan F)) :=
  unitNat F _ id

theorem lan_ok (F : CatFunctor unitCat TypeCat) : IsLeftKanExtension Y F (lan F) (eta F) := by
  intro G α
  let β : NatTrans (lan F) G :=
    { app := fun P x => G.map (toP P) (α.app star x)
      naturality := fun {P Q} f => by
        funext x
        change G.map (toP _) (α.app star x) = G.map f (G.map (toP _) (α.app star x))
        have hh := congrFun (G.map_comp (toP P) f) (α.app star x)
        rw [to_eq] at hh
        exact hh }
  refine ⟨β, ?_, ?_⟩
  · apply nt_eq; funext a x; cases a
    change G.map (toP (Y.obj star)) (α.app star x) = α.app star x
    rw [to_self, G.map_id]; rfl
  · intro γ h
    have he := congrFun (congrArg NatTrans.app h) star
    apply nt_eq; funext P x
    have hh := congrFun (γ.naturality (toP P)) x
    change γ.app P x = G.map (toP P) (γ.app (Y.obj star) x) at hh
    change γ.app (Y.obj star) = α.app star at he
    rw [hh, he]

def ran (F : CatFunctor unitCat TypeCat) : CatFunctor B TypeCat :=
  { obj := fun P => P.obj star → F.obj star
    map := fun f g x => g (f.app star x)
    map_id := fun _ => rfl, map_comp := fun _ _ => rfl }

def eps (F : CatFunctor unitCat TypeCat) : NatTrans (functorComp Y (ran F)) F :=
  unitNat _ F (fun g => g PUnit.unit)

theorem ran_ok (F : CatFunctor unitCat TypeCat) : IsRightKanExtension Y F (ran F) (eps F) := by
  intro G α
  let β : NatTrans G (ran F) :=
    { app := fun P x p => α.app star (G.map (fromP P p) x)
      naturality := fun {P Q} f => by
        funext x p
        change α.app star (G.map (fromP _ p) (G.map f x)) =
          α.app star (G.map (fromP _ (f.app star p)) x)
        have hh := congrFun (G.map_comp f (fromP Q p)) x
        rw [from_eq] at hh
        exact congrArg (α.app star) hh.symm }
  refine ⟨β, ?_, ?_⟩
  · apply nt_eq; funext a x; cases a
    change α.app star (G.map (fromP (Y.obj star) PUnit.unit) x) = α.app star x
    erw [from_self, G.map_id]; rfl
  · intro γ h
    have he := congrFun (congrArg NatTrans.app h) star
    apply nt_eq; funext P x p
    have hh := congrFun (congrFun (γ.naturality (fromP P p)) x) PUnit.unit
    change γ.app (Y.obj star) (G.map (fromP P p) x) PUnit.unit = γ.app P x p at hh
    change (fun x => γ.app (Y.obj star) x PUnit.unit) = α.app star at he
    rw [← hh]; exact congrFun he _

def T : B.Obj := constant unitCat TypeCat PEmpty

theorem no_out_diff (P : B.Obj) (f g : B.Hom T P) : f = g := by
  apply nt_eq; funext a x; exact PEmpty.elim (f.app a x)

def pairC : Cocone (constant pairCat B T) :=
  { pt := T, ι := fun _ => B.id T, w := fun _ => B.id_comp _ }
def pairIs : IsColimit pairC :=
  { desc := fun s => s.ι false
    fac := fun s j => no_out_diff _ _ _
    uniq := fun s m h => no_out_diff _ _ _ }

theorem pair_empty (L : CatFunctor B TypeCat) (h : PreservesColimitsOfShape pairCat L) :
    L.obj T → False := by
  obtain ⟨hc⟩ := h _ pairC pairIs
  let s : Cocone (functorComp (constant pairCat B T) L) :=
    { pt := Bool, ι := fun j _ => j
      w := by intro j k f; cases f.down; rfl }
  intro x
  have h0 := congrFun (hc.fac s false) x
  have h1 := congrFun (hc.fac s true) x
  change hc.desc s (L.map (B.id T) x) = false at h0
  change hc.desc s (L.map (B.id T) x) = true at h1
  exact Bool.noConfusion (h0.symm.trans h1)

theorem all_empty (L : CatFunctor B TypeCat) (e : ∀ P, L.obj P → False)
    (J : Cat.{0,0}) : PreservesColimitsOfShape J L := by
  intro D c hc
  exact ⟨{ desc := fun s x => (e c.pt x).elim,
            fac := fun s j => by funext x; exact (e (D.obj j) x).elim,
            uniq := fun s m h => by funext x; exact (e c.pt x).elim }⟩

theorem lan_class (F : CatFunctor unitCat TypeCat) (L : CatFunctor B TypeCat)
    (η : NatTrans F (functorComp Y L)) (h : IsLeftKanExtension Y F L η) :
    (PreservesColimitsOfShape pairCat L ↔ (F.obj star → False)) ∧
    ((F.obj star → False) → ∀ J : Cat.{0,0}, PreservesColimitsOfShape J L) := by
  obtain ⟨b, _, _⟩ := lan_ok F L η
  obtain ⟨a, _, _⟩ := h (lan F) (eta F)
  have emp (e : F.obj star → False) := all_empty L (fun P x => e (a.app P x))
  exact ⟨⟨fun hp x => pair_empty L hp (b.app T x), fun e => emp e pairCat⟩, emp⟩

theorem ran_class (F : CatFunctor unitCat TypeCat) (R : CatFunctor B TypeCat)
    (ε : NatTrans (functorComp Y R) F) (h : IsRightKanExtension Y F R ε) :
    ¬ PreservesColimitsOfShape pairCat R := by
  obtain ⟨b, _, _⟩ := h (ran F) (eps F)
  intro hp
  exact pair_empty R hp (b.app T PEmpty.elim)

def emptyAdj : IsLeftAdjoint (lan emptyUnitCatFunctor) :=
  { R := constant TypeCat B T
    homEquiv := fun P X =>
      { toFun := fun _ => unitNat T P PEmpty.elim
        invFun := fun _ => PEmpty.elim
        left_inv := fun _ => by funext x; cases x
        right_inv := fun _ => by apply nt_eq; funext a x; cases a; cases x }
    homEquiv_nat_left := fun X f g => by apply nt_eq; funext a x; cases a; cases x }

end OMA.P_mo_326900

open OMA.P_mo_326900

theorem OMA.solution : type_of% @OMA.S_mo_326900.main := by
  refine ⟨fun J B C L ⟨a⟩ => leftpres a J, yonpres, ?_, ?_, ?_⟩
  · intro F
    exact ⟨⟨lan F, eta F, lan_ok F⟩, lan_class F, ⟨ran F, eps F, ran_ok F⟩, ran_class F⟩
  · exact ⟨lan emptyUnitCatFunctor, eta emptyUnitCatFunctor, lan_ok _, ⟨emptyAdj⟩, leftpres emptyAdj⟩
  · refine ⟨lan punitUnitCatFunctor, eta punitUnitCatFunctor, ran punitUnitCatFunctor,
      eps punitUnitCatFunctor, lan_ok _, ran_ok _, ?_, ran_class _ _ _ (ran_ok _)⟩
    intro h
    exact ((lan_class _ _ _ (lan_ok _)).1.mp h) PUnit.unit
