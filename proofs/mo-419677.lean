import OMAStatements.S_mo_419677
import Mathlib

-- Credit: @pankajarm

namespace OMA.P419677
open OMA.S_mo_419677

theorem rA {C : Cat} {W X Y Y' Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {f' : C.Hom Y' Z} {g' : C.Hom X Y'} (h : C.comp f g = C.comp f' g') (k : C.Hom W X) :
    C.comp f (C.comp g k) = C.comp f' (C.comp g' k) := by
  rw [← C.comp_assoc, h, C.comp_assoc]

section gen
variable {C D : Cat} {G : GroupData} {adj : Adjunction C D} {act : GAction C G}

theorem keyL (gd : GaloisDeckData adj act) (X : Coalg adj) (h : G.Carrier) :
    C.comp ((act.act h).map X.coact) (C.comp ((act.act h).map (adj.counit X.obj))
      (C.comp (gd.deckIso h (adj.R.obj X.obj)).hom X.coact)) =
    C.comp (gd.deckIso h (adj.R.obj X.obj)).hom X.coact := by
  rw [← C.comp_assoc ((act.act h).map X.coact), ← (act.act h).map_comp, ← adj.counit_nat X.coact,
    (act.act h).map_comp, C.comp_assoc, rA (gd.deckIso_nat h (adj.R.map X.coact)),
    X.coassoc_law, ← rA (gd.deckIso_nat h (adj.unit (adj.R.obj X.obj))), ← C.comp_assoc,
    ← (act.act h).map_comp, adj.left_triangle, (act.act h).map_id, C.id_comp]

theorem coc_one (gd : GaloisDeckData adj act) (X : Coalg adj) :
    C.comp (act.actOne X.obj).hom (coalgToCocycle gd X G.one) = C.id X.obj := by
  simp only [coalgToCocycle, compProj, C.comp_assoc]
  rw [← C.comp_assoc, act.actOne_nat, C.comp_assoc, ← C.comp_assoc (act.actOne _).hom,
    gd.deck_one, C.id_comp, X.counit_law]

theorem coc_mul (gd : GaloisDeckData adj act) (X : Coalg adj) (g h : G.Carrier) :
    C.comp (act.actMul g h X.obj).hom (coalgToCocycle gd X (G.mul g h)) =
    C.comp ((act.act h).map (coalgToCocycle gd X g)) (coalgToCocycle gd X h) := by
  simp only [coalgToCocycle, compProj, C.comp_assoc, Functor.map_comp]
  rw [rA (act.actMul_nat g h (adj.counit X.obj)), rA (gd.deck_mul g h (adj.R.obj X.obj)),
    keyL]

theorem eqHom_comp {A : C.Obj} (σ : ∀ k : G.Carrier, C.Hom A ((act.act k).obj A))
    {k₁ k₂ : G.Carrier} (e : k₁ = k₂) :
    C.comp (eqHom C (congrArg (fun k => (act.act k).obj A) e)) (σ k₁) = σ k₂ := by
  subst e
  exact C.id_comp _

theorem gen_inv1 {A : C.Obj} (σ : ∀ k : G.Carrier, C.Hom A ((act.act k).obj A))
    (h1 : C.comp (act.actOne A).hom (σ G.one) = C.id A)
    (h2 : ∀ g h, C.comp (act.actMul g h A).hom (σ (G.mul g h)) =
      C.comp ((act.act h).map (σ g)) (σ h)) (g : G.Carrier) :
    C.comp (C.comp (act.actCancelL g A).hom ((act.act g).map (σ (G.inv g)))) (σ g) =
      C.id A := by
  rw [C.comp_assoc, ← h2, ← C.comp_assoc, act.actCancelL_eq, C.comp_assoc, eqHom_comp σ (G.inv_mul g), h1]

theorem gen_inv2 {A : C.Obj} (σ : ∀ k : G.Carrier, C.Hom A ((act.act k).obj A))
    (h1 : C.comp (act.actOne A).hom (σ G.one) = C.id A)
    (h2 : ∀ g h, C.comp (act.actMul g h A).hom (σ (G.mul g h)) =
      C.comp ((act.act h).map (σ g)) (σ h)) (g : G.Carrier) :
    C.comp (σ g) (C.comp (act.actCancelL g A).hom ((act.act g).map (σ (G.inv g)))) =
      C.id ((act.act g).obj A) := by
  have e : C.comp (act.actMul g (G.inv g) A).hom (σ (G.mul g (G.inv g))) =
      (act.actCancelR g A).inv := by
    rw [← C.id_comp (C.comp (act.actMul g (G.inv g) A).hom (σ (G.mul g (G.inv g)))),
      ← (act.actCancelR g A).inv_hom, C.comp_assoc, ← C.comp_assoc (act.actCancelR g A).hom,
      act.actCancelR_eq, C.comp_assoc, eqHom_comp σ (G.mul_inv g), h1, C.comp_id]
  rw [← C.comp_assoc, ← act.actCancelL_nat g (σ g), C.comp_assoc, ← (act.act g).map_comp,
    ← h2, e, act.actCancel_triangle]

theorem projNat (gd : GaloisDeckData adj act) {A₁ A₂ : C.Obj} (f : C.Hom A₁ A₂)
    (g : G.Carrier) :
    C.comp (compProj gd A₂ g) (adj.L.map (adj.R.map f)) =
      C.comp ((act.act g).map f) (compProj gd A₁ g) := by
  simp only [compProj, C.comp_assoc]
  rw [← gd.deckIso_nat g (adj.R.map f), ← C.comp_assoc, ← (act.act g).map_comp,
    adj.counit_nat f, (act.act g).map_comp, C.comp_assoc]

theorem projOne (gd : GaloisDeckData adj act) (A : C.Obj) :
    C.comp (act.actOne A).hom (compProj gd A G.one) = adj.counit A := by
  simp only [compProj]
  rw [← C.comp_assoc, act.actOne_nat, C.comp_assoc, gd.deck_one, C.comp_id]

theorem projUnit (gd : GaloisDeckData adj act) (A : C.Obj) (g : G.Carrier) :
    C.comp (compProj gd (adj.L.obj (adj.R.obj A)) g) (adj.L.map (adj.unit (adj.R.obj A))) =
      (gd.deckIso g (adj.R.obj A)).hom := by
  simp only [compProj, C.comp_assoc]
  rw [← gd.deckIso_nat g, ← C.comp_assoc, ← (act.act g).map_comp, adj.left_triangle,
    (act.act g).map_id, C.id_comp]

theorem projMul (gd : GaloisDeckData adj act) (A : C.Obj) (g h : G.Carrier) :
    C.comp ((act.act g).map (compProj gd A h)) (gd.deckIso g (adj.R.obj A)).hom =
      C.comp (act.actMul h g A).hom (compProj gd A (G.mul h g)) := by
  simp only [compProj, C.comp_assoc, Functor.map_comp]
  rw [← gd.deck_mul h g (adj.R.obj A), ← rA (act.actMul_nat h g (adj.counit A))]

theorem jointMono (bc : GaloisBaseChangeData adj act) {Z A : C.Obj} (g : G.Carrier)
    (f₁ f₂ : C.Hom Z ((act.act g).obj (adj.L.obj (adj.R.obj A))))
    (H : ∀ h, C.comp ((act.act g).map (compProj bc.deck A h)) f₁ =
      C.comp ((act.act g).map (compProj bc.deck A h)) f₂) : f₁ = f₂ := by
  have E1 : C.comp (act.actCancelR g _).hom ((act.act (G.inv g)).map f₁) =
      C.comp (act.actCancelR g _).hom ((act.act (G.inv g)).map f₂) := by
    apply bc.tuple_uniq
    intro h
    rw [← C.comp_assoc, ← act.actCancelR_nat, C.comp_assoc, ← (act.act (G.inv g)).map_comp,
      H h, (act.act (G.inv g)).map_comp, ← C.comp_assoc, act.actCancelR_nat, C.comp_assoc]
  have E2 : (act.act (G.inv g)).map f₁ = (act.act (G.inv g)).map f₂ := by
    rw [← C.id_comp ((act.act (G.inv g)).map f₁), ← C.id_comp ((act.act (G.inv g)).map f₂),
      ← (act.actCancelR g _).inv_hom, C.comp_assoc, C.comp_assoc, E1]
  have key : ∀ f : C.Hom Z ((act.act g).obj (adj.L.obj (adj.R.obj A))),
      f = C.comp (act.actCancelL g _).hom
        (C.comp ((act.act g).map ((act.act (G.inv g)).map f)) (act.actCancelL g Z).inv) := by
    intro f
    rw [← C.comp_assoc, act.actCancelL_nat, C.comp_assoc, (act.actCancelL g Z).hom_inv,
      C.comp_id]
  rw [key f₁, key f₂, E2]

def toHFP (gd : GaloisDeckData adj act) (X : Coalg adj) : HFP act where
  obj := X.obj
  cocycle := coalgToCocycle gd X
  cocycle_iso := fun g => ⟨nikioInv gd X g,
    gen_inv1 (coalgToCocycle gd X) (coc_one gd X) (coc_mul gd X) g,
    gen_inv2 (coalgToCocycle gd X) (coc_one gd X) (coc_mul gd X) g⟩
  cocycle_one := coc_one gd X
  cocycle_mul := coc_mul gd X

theorem tupleShift (bc : GaloisBaseChangeData adj act) (Y : HFP act) (g : G.Carrier) :
    C.comp ((act.act g).map (bc.tuple Y.cocycle)) (Y.cocycle g) =
      C.comp (bc.deck.deckIso g (adj.R.obj Y.obj)).hom (bc.tuple Y.cocycle) := by
  apply jointMono bc g
  intro h
  rw [← C.comp_assoc, ← (act.act g).map_comp, bc.compProj_tuple, ← Y.cocycle_mul,
    ← C.comp_assoc, projMul, C.comp_assoc, bc.compProj_tuple]

def toCoalg (bc : GaloisBaseChangeData adj act) (Y : HFP act) : Coalg adj where
  obj := Y.obj
  coact := bc.tuple Y.cocycle
  counit_law := by
    rw [← projOne bc.deck, C.comp_assoc, bc.compProj_tuple, Y.cocycle_one]
  coassoc_law := by
    apply bc.tuple_uniq
    intro g
    rw [← C.comp_assoc, projNat, C.comp_assoc, bc.compProj_tuple, tupleShift,
      ← C.comp_assoc, projUnit]

def eObjOf (bc : GaloisBaseChangeData adj act) : Coalg adj ≃ HFP act where
  toFun := toHFP bc.deck
  invFun := toCoalg bc
  left_inv := by
    intro X
    rcases X with ⟨obj, coact, h1, h2⟩
    simp only [toCoalg, toHFP, Coalg.mk.injEq, heq_eq_eq, true_and]
    apply bc.tuple_uniq
    intro g
    rw [bc.compProj_tuple]
    rfl
  right_inv := by
    intro Y
    rcases Y with ⟨obj, coc, h1, h2, h3⟩
    simp only [toCoalg, toHFP, HFP.mk.injEq, heq_eq_eq, true_and]
    funext g
    exact bc.compProj_tuple _ g

theorem homFwd (bc : GaloisBaseChangeData adj act) (X₁ X₂ : Coalg adj)
    (k : C.Hom X₁.obj X₂.obj)
    (hk : C.comp (adj.L.map (adj.R.map k)) X₁.coact = C.comp X₂.coact k) (g : G.Carrier) :
    C.comp ((act.act g).map k) (coalgToCocycle bc.deck X₁ g) =
      C.comp (coalgToCocycle bc.deck X₂ g) k := by
  simp only [coalgToCocycle]
  rw [← C.comp_assoc, ← projNat, C.comp_assoc, hk, C.comp_assoc]

theorem homBwd (bc : GaloisBaseChangeData adj act) (X₁ X₂ : Coalg adj)
    (k : C.Hom X₁.obj X₂.obj)
    (hk : ∀ g, C.comp ((act.act g).map k) (coalgToCocycle bc.deck X₁ g) =
      C.comp (coalgToCocycle bc.deck X₂ g) k) :
    C.comp (adj.L.map (adj.R.map k)) X₁.coact = C.comp X₂.coact k := by
  apply bc.tuple_uniq
  intro g
  have := hk g
  simp only [coalgToCocycle] at this
  rw [← C.comp_assoc, projNat, C.comp_assoc, this, C.comp_assoc]

def eHomOf (bc : GaloisBaseChangeData adj act) (X₁ X₂ : Coalg adj) :
    CoalgHom X₁ X₂ ≃ HFPHom (eObjOf bc X₁) (eObjOf bc X₂) where
  toFun f := ⟨f.hom, homFwd bc X₁ X₂ f.hom f.comm⟩
  invFun φ := ⟨φ.hom, homBwd bc X₁ X₂ φ.hom φ.equivar⟩
  left_inv f := rfl
  right_inv φ := rfl

end gen

theorem bxor (x y : Bool) : z2Mul (xor x y) x = y := by cases x <;> cases y <;> rfl

def covBC : GaloisBaseChangeData covAdj covGAction where
  deck := covDeckData
  tuple := fun {_ A} u => fun x z p => cast (congrArg A (bxor x p.1)) (u (xor x p.1) x z)
  compProj_tuple := by
    intro Z A u g
    funext x z
    cases g <;> cases x <;> rfl
  tuple_uniq := by
    intro Z A f₁ f₂ H
    funext x z p
    rcases p with ⟨y, hy⟩
    have := congrFun (congrFun (H (xor x y)) x) z
    cases x <;> cases y <;> exact this

theorem cov_counit (X : Coalg covAdj) (x : Bool) (s : X.obj x) :
    X.coact x s ⟨x, rfl⟩ = s :=
  congrFun (congrFun X.counit_law x) s

theorem cov_coassoc (X : Coalg covAdj) (y x : Bool) (s : X.obj y) :
    X.coact x (X.coact y s ⟨x, rfl⟩) = X.coact y s :=
  congrFun (congrFun (congrFun X.coassoc_law y) s) ⟨x, rfl⟩

def covD (X : Coalg covAdj) : Unit → Type := fun _ => X.obj false

def covIso (X : Coalg covAdj) : CoalgIso (comparisonCoalg covAdj (covD X)) X where
  hom := ⟨fun x s => X.coact false s ⟨x, rfl⟩, by
    funext x s p
    rcases p with ⟨y, hy⟩
    exact (congrFun (cov_coassoc X false x s) ⟨y, rfl⟩).symm⟩
  inv := ⟨fun x t => X.coact x t ⟨false, rfl⟩, by
    funext x t p
    rcases p with ⟨y, hy⟩
    exact congrFun (cov_coassoc X x y t) ⟨false, rfl⟩⟩
  inv_hom := by
    funext x s
    exact (congrFun (cov_coassoc X false x s) ⟨false, rfl⟩).trans (cov_counit X false s)
  hom_inv := by
    funext x t
    exact (congrFun (cov_coassoc X x false t) ⟨x, rfl⟩).trans (cov_counit X x t)

def twCoalg : Coalg covAdj where
  obj := fun _ => Bool
  coact := fun x b p => z2Mul (xor x p.1) b
  counit_law := by
    funext x b
    cases x <;> cases b <;> rfl
  coassoc_law := by
    funext x b p q
    rcases p with ⟨y, hy⟩
    rcases q with ⟨w, hw⟩
    cases x <;> cases y <;> cases w <;> cases b <;> rfl

theorem ram_noBC : ¬ ∃ bc : GaloisBaseChangeData ramAdj ramGAction, bc.deck = ramDeckData := by
  rintro ⟨bc, hbc⟩
  let A : ThreePt → Type := fun _ => Bool
  let Z : ThreePt → Type := fun _ => Unit
  let u : ∀ g : Bool, (discSh ThreePt).Hom Z ((ramGAction.act g).obj A) := fun g _ _ => g
  have h0 := bc.compProj_tuple u false
  have h1 := bc.compProj_tuple u true
  rw [hbc] at h0 h1
  have e0 := congrFun (congrFun h0 ThreePt.p2) ()
  have e1 := congrFun (congrFun h1 ThreePt.p2) ()
  change bc.tuple u ThreePt.p2 () ⟨ThreePt.p2, rfl⟩ = false at e0
  change bc.tuple u ThreePt.p2 () ⟨ThreePt.p2, rfl⟩ = true at e1
  rw [e0] at e1
  cases e1

theorem ram_noIso (X : Coalg ramAdj) (H : HFP ramGAction) (hobj : H.obj = X.obj)
    (hcoc : ∀ g : Bool, HEq (H.cocycle g) (coalgToCocycle ramDeckData X g)) :
    ¬ Nonempty (HFPIso H ramTwistedHFP) := by
  rcases H with ⟨Hobj, Hcoc, Hiso, Hone, Hmul⟩
  change Hobj = X.obj at hobj
  subst hobj
  have hc : Hcoc true = coalgToCocycle ramDeckData X true := eq_of_heq (hcoc true)
  rintro ⟨φ⟩
  have eq := congrFun (congrFun (φ.hom.equivar true) ThreePt.p2) (φ.inv.hom ThreePt.p2 true)
  change φ.hom.hom ThreePt.p2 (Hcoc true ThreePt.p2 (φ.inv.hom ThreePt.p2 true)) =
    z2Mul true (φ.hom.hom ThreePt.p2 (φ.inv.hom ThreePt.p2 true)) at eq
  rw [hc] at eq
  have ec := congrFun (congrFun X.counit_law ThreePt.p2) (φ.inv.hom ThreePt.p2 true)
  change X.coact ThreePt.p2 (φ.inv.hom ThreePt.p2 true) ⟨ThreePt.p2, rfl⟩ =
    φ.inv.hom ThreePt.p2 true at ec
  change φ.hom.hom ThreePt.p2
    (X.coact ThreePt.p2 (φ.inv.hom ThreePt.p2 true) ⟨ThreePt.p2, rfl⟩) =
    z2Mul true (φ.hom.hom ThreePt.p2 (φ.inv.hom ThreePt.p2 true)) at eq
  rw [ec] at eq
  revert eq
  generalize φ.hom.hom ThreePt.p2 (φ.inv.hom ThreePt.p2 true) = b
  cases b <;> intro h <;> cases h

end OMA.P419677

open OMA.S_mo_419677 OMA.P419677 in
theorem OMA.solution : type_of% @OMA.S_mo_419677.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ram_noBC, ?_⟩
  · intro C D G adj act gd X
    exact ⟨coc_one gd X, coc_mul gd X, fun g =>
      ⟨gen_inv1 (coalgToCocycle gd X) (coc_one gd X) (coc_mul gd X) g,
       gen_inv2 (coalgToCocycle gd X) (coc_one gd X) (coc_mul gd X) g⟩⟩
  · intro C D G adj act bc
    exact ⟨eObjOf bc, fun X => ⟨rfl, fun g => HEq.rfl⟩, fun Y => ⟨rfl, HEq.rfl⟩,
      fun X₁ X₂ => ⟨eHomOf bc X₁ X₂, fun f => HEq.rfl⟩⟩
  · exact ⟨covBC, rfl⟩
  · refine ⟨covD, fun B => ⟨⟨fun _ b => b, fun _ b => b, rfl, rfl⟩⟩, fun X => ⟨covIso X⟩⟩
  · refine ⟨?_, twCoalg, rfl, ?_⟩
    · intro h
      have := congrFun (congrFun (eq_of_heq h) false) false
      cases this
    · intro g
      apply heq_of_eq
      funext x b
      cases g <;> cases x <;> cases b <;> rfl
  · intro X H hobj hcoc
    exact ram_noIso X H hobj hcoc
