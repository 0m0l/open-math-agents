import OMAStatements.S_mo_419677

/-!
# Proof of mo-419677: Homotopy Fixed Points vs Coalgebras

Purely constructive proof (zero `Classical.choice`) establishing:
1. Section 1: Nikio's coalgebra-to-cocycle formula `coalgToCocycle` satisfies the unit and
   cocycle laws, and `nikioInv` is its explicit two-sided inverse.
2. Section 2: Under `GaloisBaseChangeData`, `hfpToCoalg` (`a_σ := bc.tuple σ`) is the strict
   inverse of `coalgToHFP`, yielding an explicit isomorphism of categories `Coalg(f* f_*) ≅ C^{hG}`
   on objects and every hom-set.
3. Section 3: Concrete positive witness on the 2-sheeted `ℤ/2ℤ`-Galois cover `Bool → Unit`
   (Galois base change, full comonadic descent equivalence `Sh(Unit) ≃ Coalg(covAdj)`, and the
   non-trivial twisted equivariant sheaf `covTwistedHFP`).
4. Section 4: Concrete negative witness on the ramified `ℤ/2ℤ`-cover `ThreePt → Bool` (failure of
   Galois base change and non-essential-surjectivity of `coalgToHFP` witnessed by `ramTwistedHFP`).
-/

namespace OMA.P_mo_419677

open OMA.S_mo_419677

/-! ### Section 1: Nikio's Coalgebra-to-Cocycle Formula & Automatic Invertibility -/

private theorem compProj_nat {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) {A B : C.Obj} (u : C.Hom A B) (g : G.Carrier) :
    C.comp (compProj gd B g) (adj.L.map (adj.R.map u)) =
    C.comp ((act.act g).map u) (compProj gd A g) := by
  unfold compProj
  rw [C.comp_assoc, ← gd.deckIso_nat g (adj.R.map u), ← C.comp_assoc,
    ← (act.act g).map_comp, adj.counit_nat u, (act.act g).map_comp, C.comp_assoc]

private theorem compProj_one {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (A : C.Obj) :
    C.comp (act.actOne A).hom (compProj gd A G.one) = adj.counit A := by
  unfold compProj
  rw [← C.comp_assoc, act.actOne_nat (adj.counit A), C.comp_assoc,
    gd.deck_one (adj.R.obj A), C.comp_id]

private theorem compProj_comul {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (A : C.Obj) (h : G.Carrier) :
    C.comp (compProj gd (adj.L.obj (adj.R.obj A)) h) (adj.L.map (adj.unit (adj.R.obj A))) =
    (gd.deckIso h (adj.R.obj A)).hom := by
  unfold compProj
  rw [C.comp_assoc, ← gd.deckIso_nat h (adj.unit (adj.R.obj A)), ← C.comp_assoc,
    ← (act.act h).map_comp, adj.left_triangle (adj.R.obj A), (act.act h).map_id, C.id_comp]

private theorem compProj_double {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (A : C.Obj) (g h : G.Carrier) :
    C.comp ((act.act h).map (compProj gd A g)) (gd.deckIso h (adj.R.obj A)).hom =
    C.comp (act.actMul g h A).hom (compProj gd A (G.mul g h)) := by
  unfold compProj
  rw [(act.act h).map_comp, C.comp_assoc, ← gd.deck_mul g h (adj.R.obj A),
    ← C.comp_assoc, ← act.actMul_nat g h (adj.counit A), C.comp_assoc]

theorem coalgToCocycle_one {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) :
    C.comp (act.actOne X.obj).hom (coalgToCocycle gd X G.one) = C.id X.obj := by
  unfold coalgToCocycle
  rw [← C.comp_assoc, compProj_one gd X.obj, X.counit_law]

theorem coalgToCocycle_mul {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g h : G.Carrier) :
    C.comp (act.actMul g h X.obj).hom (coalgToCocycle gd X (G.mul g h)) =
    C.comp ((act.act h).map (coalgToCocycle gd X g)) (coalgToCocycle gd X h) := by
  unfold coalgToCocycle
  rw [(act.act h).map_comp, C.comp_assoc, ← C.comp_assoc ((act.act h).map X.coact),
    ← compProj_nat gd X.coact h, C.comp_assoc (compProj gd _ h), X.coassoc_law,
    ← C.comp_assoc (compProj gd _ h), compProj_comul gd X.obj h,
    ← C.comp_assoc ((act.act h).map (compProj gd X.obj g)), compProj_double gd X.obj g h, C.comp_assoc]

private theorem eqHom_comp_cocycle {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) {g₁ g₂ : G.Carrier} (h : g₁ = g₂) :
    C.comp (eqHom C (congrArg (fun k => (act.act k).obj X.obj) h)) (coalgToCocycle gd X g₁) =
    coalgToCocycle gd X g₂ := by
  cases h
  exact C.id_comp _

theorem nikioInv_comp_cocycle {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp (nikioInv gd X g) (coalgToCocycle gd X g) = C.id X.obj := by
  unfold nikioInv
  rw [C.comp_assoc, ← coalgToCocycle_mul gd X (G.inv g) g, ← C.comp_assoc,
    act.actCancelL_eq g X.obj, C.comp_assoc, eqHom_comp_cocycle gd X (G.inv_mul g),
    coalgToCocycle_one gd X]

private theorem cocycle_cancelR_eq_inv {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp ((act.act (G.inv g)).map (coalgToCocycle gd X g)) (coalgToCocycle gd X (G.inv g)) =
    (act.actCancelR g X.obj).inv := by
  have h1 :
      C.comp (act.actCancelR g X.obj).hom
        (C.comp ((act.act (G.inv g)).map (coalgToCocycle gd X g))
          (coalgToCocycle gd X (G.inv g))) =
      C.id X.obj := by
    rw [← coalgToCocycle_mul gd X g (G.inv g), ← C.comp_assoc,
      act.actCancelR_eq g X.obj, C.comp_assoc, eqHom_comp_cocycle gd X (G.mul_inv g),
      coalgToCocycle_one gd X]
  calc
    C.comp ((act.act (G.inv g)).map (coalgToCocycle gd X g)) (coalgToCocycle gd X (G.inv g))
        = C.comp (C.id _) (C.comp ((act.act (G.inv g)).map (coalgToCocycle gd X g))
            (coalgToCocycle gd X (G.inv g))) := (C.id_comp _).symm
    _ = C.comp (C.comp (act.actCancelR g X.obj).inv (act.actCancelR g X.obj).hom)
          (C.comp ((act.act (G.inv g)).map (coalgToCocycle gd X g))
            (coalgToCocycle gd X (G.inv g))) := by
          rw [(act.actCancelR g X.obj).inv_hom]
    _ = C.comp (act.actCancelR g X.obj).inv
          (C.comp (act.actCancelR g X.obj).hom
            (C.comp ((act.act (G.inv g)).map (coalgToCocycle gd X g))
              (coalgToCocycle gd X (G.inv g)))) := C.comp_assoc _ _ _
    _ = C.comp (act.actCancelR g X.obj).inv (C.id X.obj) := by rw [h1]
    _ = (act.actCancelR g X.obj).inv := C.comp_id _

theorem cocycle_comp_nikioInv {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) (g : G.Carrier) :
    C.comp (coalgToCocycle gd X g) (nikioInv gd X g) = C.id ((act.act g).obj X.obj) := by
  unfold nikioInv
  rw [← C.comp_assoc, ← act.actCancelL_nat g (coalgToCocycle gd X g), C.comp_assoc,
    ← (act.act g).map_comp, cocycle_cancelR_eq_inv gd X g, act.actCancel_triangle g X.obj]

/-! ### Section 2: Explicit Inverse Construction & Isomorphism of Categories `Coalg adj ≅ HFP act` -/

/-- Build a homotopy fixed point from an `f* f_*`-coalgebra via Nikio's formula. -/
def coalgToHFP {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (gd : GaloisDeckData adj act) (X : Coalg adj) : HFP act where
  obj := X.obj
  cocycle := coalgToCocycle gd X
  cocycle_iso := fun g =>
    ⟨nikioInv gd X g, nikioInv_comp_cocycle gd X g, cocycle_comp_nikioInv gd X g⟩
  cocycle_one := coalgToCocycle_one gd X
  cocycle_mul := coalgToCocycle_mul gd X

private theorem act_preserves_tuple_uniq {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (h : G.Carrier) {Z A : C.Obj}
    (u v : C.Hom Z ((act.act h).obj (adj.L.obj (adj.R.obj A))))
    (heq : ∀ g : G.Carrier,
      C.comp ((act.act h).map (compProj bc.deck A g)) u =
      C.comp ((act.act h).map (compProj bc.deck A g)) v) : u = v := by
  have hInv :
      C.comp (act.actCancelR h (adj.L.obj (adj.R.obj A))).hom ((act.act (G.inv h)).map u) =
      C.comp (act.actCancelR h (adj.L.obj (adj.R.obj A))).hom ((act.act (G.inv h)).map v) := by
    apply bc.tuple_uniq
    intro g
    rw [← C.comp_assoc, ← act.actCancelR_nat h (compProj bc.deck A g), C.comp_assoc,
      ← (act.act (G.inv h)).map_comp, heq g, (act.act (G.inv h)).map_comp,
      ← C.comp_assoc, act.actCancelR_nat h (compProj bc.deck A g), C.comp_assoc]
  have hMap : (act.act (G.inv h)).map u = (act.act (G.inv h)).map v := by
    calc
      (act.act (G.inv h)).map u
          = C.comp (C.id _) ((act.act (G.inv h)).map u) := (C.id_comp _).symm
      _ = C.comp (C.comp (act.actCancelR h _).inv (act.actCancelR h _).hom)
            ((act.act (G.inv h)).map u) := by rw [(act.actCancelR h _).inv_hom]
      _ = C.comp (act.actCancelR h _).inv
            (C.comp (act.actCancelR h _).hom ((act.act (G.inv h)).map u)) := C.comp_assoc _ _ _
      _ = C.comp (act.actCancelR h _).inv
            (C.comp (act.actCancelR h _).hom ((act.act (G.inv h)).map v)) := by rw [hInv]
      _ = C.comp (C.comp (act.actCancelR h _).inv (act.actCancelR h _).hom)
            ((act.act (G.inv h)).map v) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.id _) ((act.act (G.inv h)).map v) := by rw [(act.actCancelR h _).inv_hom]
      _ = (act.act (G.inv h)).map v := C.id_comp _
  have hL :
      C.comp (act.actCancelL h _).hom ((act.act h).map ((act.act (G.inv h)).map u)) =
      C.comp (act.actCancelL h _).hom ((act.act h).map ((act.act (G.inv h)).map v)) := by
    rw [hMap]
  rw [act.actCancelL_nat h u, act.actCancelL_nat h v] at hL
  calc
    u = C.comp u (C.id Z) := (C.comp_id u).symm
    _ = C.comp u (C.comp (act.actCancelL h Z).hom (act.actCancelL h Z).inv) := by
          rw [(act.actCancelL h Z).hom_inv]
    _ = C.comp (C.comp u (act.actCancelL h Z).hom) (act.actCancelL h Z).inv :=
          (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp v (act.actCancelL h Z).hom) (act.actCancelL h Z).inv := by rw [hL]
    _ = C.comp v (C.comp (act.actCancelL h Z).hom (act.actCancelL h Z).inv) :=
          C.comp_assoc _ _ _
    _ = C.comp v (C.id Z) := by rw [(act.actCancelL h Z).hom_inv]
    _ = v := C.comp_id v

/-- Build an `f* f_*`-coalgebra from a homotopy fixed point via `a_σ := bc.tuple σ`. -/
def hfpToCoalg {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (Y : HFP act) : Coalg adj where
  obj := Y.obj
  coact := bc.tuple Y.cocycle
  counit_law := by
    rw [← compProj_one bc.deck Y.obj, C.comp_assoc, bc.compProj_tuple Y.cocycle G.one,
      Y.cocycle_one]
  coassoc_law := by
    apply bc.tuple_uniq
    intro h
    apply act_preserves_tuple_uniq bc h
    intro g
    -- Simplify LHS
    have hL :
        C.comp ((act.act h).map (compProj bc.deck Y.obj g))
          (C.comp (compProj bc.deck (adj.L.obj (adj.R.obj Y.obj)) h)
            (C.comp (adj.L.map (adj.R.map (bc.tuple Y.cocycle))) (bc.tuple Y.cocycle))) =
        C.comp ((act.act h).map (Y.cocycle g)) (Y.cocycle h) := by
      rw [← C.comp_assoc (compProj bc.deck _ h), compProj_nat bc.deck (bc.tuple Y.cocycle) h,
        C.comp_assoc ((act.act h).map (bc.tuple Y.cocycle)), bc.compProj_tuple Y.cocycle h,
        ← C.comp_assoc ((act.act h).map (compProj bc.deck Y.obj g)),
        ← (act.act h).map_comp, bc.compProj_tuple Y.cocycle g]
    -- Simplify RHS
    have hR :
        C.comp ((act.act h).map (compProj bc.deck Y.obj g))
          (C.comp (compProj bc.deck (adj.L.obj (adj.R.obj Y.obj)) h)
            (C.comp (adj.L.map (adj.unit (adj.R.obj Y.obj))) (bc.tuple Y.cocycle))) =
        C.comp (act.actMul g h Y.obj).hom (Y.cocycle (G.mul g h)) := by
      rw [← C.comp_assoc (compProj bc.deck _ h), compProj_comul bc.deck Y.obj h,
        ← C.comp_assoc, compProj_double bc.deck Y.obj g h, C.comp_assoc,
        bc.compProj_tuple Y.cocycle (G.mul g h)]
    rw [hL, hR, Y.cocycle_mul g h]

/-- Explicit bijection on objects `Coalg adj ≃ HFP act`. -/
def coalgEquivHFP {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) : Coalg adj ≃ HFP act where
  toFun := coalgToHFP bc.deck
  invFun := hfpToCoalg bc
  left_inv := fun X => by
    cases X with
    | mk obj coact hcounit hcoassoc =>
      have hco : bc.tuple (coalgToCocycle bc.deck ⟨obj, coact, hcounit, hcoassoc⟩) = coact := by
        apply bc.tuple_uniq
        intro g
        exact bc.compProj_tuple _ g
      simp only [hfpToCoalg, coalgToHFP]
      congr
  right_inv := fun Y => by
    cases Y with
    | mk obj cocycle hiso hone hmul =>
      have hcoc : coalgToCocycle bc.deck (hfpToCoalg bc ⟨obj, cocycle, hiso, hone, hmul⟩) =
          cocycle := by
        funext g
        exact bc.compProj_tuple cocycle g
      simp only [coalgToHFP, hfpToCoalg]
      congr

/-- Explicit bijection on hom-sets `CoalgHom X₁ X₂ ≃ HFPHom (coalgToHFP X₁) (coalgToHFP X₂)`. -/
def coalgHomEquivHFPHom {C D : Cat} {G : GroupData}
    {adj : Adjunction C D} {act : GAction C G}
    (bc : GaloisBaseChangeData adj act) (X₁ X₂ : Coalg adj) :
    CoalgHom X₁ X₂ ≃ HFPHom (coalgToHFP bc.deck X₁) (coalgToHFP bc.deck X₂) where
  toFun := fun f => {
    hom := f.hom
    equivar := fun g => by
      change C.comp ((act.act g).map f.hom) (coalgToCocycle bc.deck X₁ g) =
        C.comp (coalgToCocycle bc.deck X₂ g) f.hom
      unfold coalgToCocycle
      rw [← C.comp_assoc, ← compProj_nat bc.deck f.hom g, C.comp_assoc, f.comm, C.comp_assoc]
  }
  invFun := fun f => {
    hom := f.hom
    comm := by
      let u : C.Hom X₁.obj X₂.obj := f.hom
      apply bc.tuple_uniq
      intro g
      change C.comp (compProj bc.deck X₂.obj g) (C.comp (adj.L.map (adj.R.map u)) X₁.coact) =
        C.comp (compProj bc.deck X₂.obj g) (C.comp X₂.coact u)
      rw [← C.comp_assoc, compProj_nat bc.deck u g, C.comp_assoc,
        ← C.comp_assoc (compProj bc.deck X₂.obj g)]
      exact f.equivar g
  }
  left_inv := fun f => by cases f; rfl
  right_inv := fun f => by cases f; rfl

/-! ### Section 3: Positive Witness (2-Sheeted `ℤ/2ℤ`-Galois Cover `Bool → Unit`) -/

/-- Galois base-change data for the 2-sheeted `ℤ/2ℤ`-Galois cover `Bool → Unit`. -/
def covBaseChange : GaloisBaseChangeData covAdj covGAction where
  deck := covDeckData
  tuple := fun {Z A} u x z p =>
    cast (congrArg A (by cases p.1 <;> cases x <;> rfl)) (u (z2Mul p.1 x) x z)
  compProj_tuple := by
    intro Z A u g
    funext x z
    change cast (congrArg A (by cases g <;> cases x <;> rfl))
      (u (z2Mul (z2Mul g x) x) x z) = u g x z
    cases g <;> cases x <;> rfl
  tuple_uniq := by
    intro Z A f₁ f₂ hf
    funext x z p
    cases p with
    | mk y hy =>
      have h := congrFun (congrFun (hf (z2Mul y x)) x) z
      change f₁ x z ⟨z2Mul (z2Mul y x) x, rfl⟩ = f₂ x z ⟨z2Mul (z2Mul y x) x, rfl⟩ at h
      cases y <;> cases x <;> exact h

/-- Descent functor `D : Coalg(covAdj) → Sh(Unit)` evaluating at the base point `false ∈ Bool`. -/
def covDescend (X : Coalg covAdj) : Unit → Type :=
  fun _ => X.obj false

/-- `D (K B) ≅ B` in `Sh(Unit)`. -/
def covDescendCompIso (B : Unit → Type) :
    Iso (discSh Unit) (covDescend (comparisonCoalg covAdj B)) B where
  hom := fun _ b => b
  inv := fun _ b => b
  inv_hom := rfl
  hom_inv := rfl

private theorem cov_cocycle_at_false (X : Coalg covAdj) (x : Bool) (a : X.obj x) :
    coalgToCocycle covDeckData X false x a = a := by
  exact congrFun (congrFun (coalgToCocycle_one covDeckData X) x) a

private theorem cov_cocycle_comp (X : Coalg covAdj) (g h x : Bool) (a : X.obj x) :
    cast (congrArg X.obj (by cases g <;> cases h <;> cases x <;> rfl))
      (coalgToCocycle covDeckData X (z2Mul g h) x a) =
    coalgToCocycle covDeckData X g (z2Mul h x) (coalgToCocycle covDeckData X h x a) := by
  exact congrFun (congrFun (coalgToCocycle_mul covDeckData X g h) x) a

/-- `K (D X) ≅ X` in `Coalg(covAdj)` via Nikio's cocycle `σ_x(false) : X.obj false → X.obj x`. -/
def covCompDescendIso (X : Coalg covAdj) :
    CoalgIso (comparisonCoalg covAdj (covDescend X)) X := by
  let homF : (discSh Bool).Hom (comparisonCoalg covAdj (covDescend X)).obj X.obj :=
    fun x a => cast (congrArg X.obj (by cases x <;> rfl))
      (coalgToCocycle covDeckData X x false a)
  let invF : (discSh Bool).Hom X.obj (comparisonCoalg covAdj (covDescend X)).obj :=
    fun x a => cast (congrArg X.obj (by cases x <;> rfl))
      (coalgToCocycle covDeckData X x x a)
  have hHomEq :
      ∀ g : Bool,
        (discSh Bool).comp ((covGAction.act g).map homF)
          (coalgToCocycle covDeckData (comparisonCoalg covAdj (covDescend X)) g) =
        (discSh Bool).comp (coalgToCocycle covDeckData X g) homF := by
    intro g
    funext x a
    change homF (z2Mul g x) a = coalgToCocycle covDeckData X g x (homF x a)
    cases g <;> cases x
    · exact (cov_cocycle_at_false X false _).symm
    · exact (cov_cocycle_at_false X true _).symm
    · exact congrArg (coalgToCocycle covDeckData X true false)
        (cov_cocycle_at_false X false a).symm
    · exact (cov_cocycle_comp X true true false a)
  have hInvEq :
      ∀ g : Bool,
        (discSh Bool).comp ((covGAction.act g).map invF)
          (coalgToCocycle covDeckData X g) =
        (discSh Bool).comp
          (coalgToCocycle covDeckData (comparisonCoalg covAdj (covDescend X)) g) invF := by
    intro g
    funext x a
    change invF (z2Mul g x) (coalgToCocycle covDeckData X g x a) = invF x a
    cases g <;> cases x
    · exact congrArg (invF false) (cov_cocycle_at_false X false a)
    · exact congrArg (invF true) (cov_cocycle_at_false X true a)
    · exact (cov_cocycle_comp X true true false a).symm
    · exact (cov_cocycle_comp X false true true a).symm
  have hInvHom : (discSh Bool).comp invF homF = (discSh Bool).id _ := by
    funext x a
    change invF x (homF x a) = a
    cases x
    · change coalgToCocycle covDeckData X false false
        (coalgToCocycle covDeckData X false false a) = a
      rw [cov_cocycle_at_false X false a, cov_cocycle_at_false X false a]
    · exact (cov_cocycle_comp X true true false a).symm.trans (cov_cocycle_at_false X false a)
  have hHomInv : (discSh Bool).comp homF invF = (discSh Bool).id X.obj := by
    funext x a
    change homF x (invF x a) = a
    cases x
    · change coalgToCocycle covDeckData X false false
        (coalgToCocycle covDeckData X false false a) = a
      rw [cov_cocycle_at_false X false a, cov_cocycle_at_false X false a]
    · exact (cov_cocycle_comp X true true true a).symm.trans (cov_cocycle_at_false X true a)
  refine {
    hom := (coalgHomEquivHFPHom covBaseChange _ _).symm ⟨homF, hHomEq⟩
    inv := (coalgHomEquivHFPHom covBaseChange _ _).symm ⟨invF, hInvEq⟩
    inv_hom := hInvHom
    hom_inv := hHomInv
  }

theorem covTwistedHFP_nontrivial :
    ¬ HEq (covTwistedHFP.cocycle true) ((discSh Bool).id covTwistedHFP.obj) := by
  intro h
  have h' : (fun (_ : Bool) (b : Bool) => !b) = (fun (_ : Bool) (b : Bool) => b) :=
    eq_of_heq h
  have hfalse : false = true := congrFun (congrFun h' false) true
  cases hfalse

/-! ### Section 4: Negative Witness (Ramified `ℤ/2ℤ`-Cover `ThreePt → Bool`) -/

theorem no_ramBaseChange :
    ¬ ∃ bc : GaloisBaseChangeData ramAdj ramGAction, bc.deck = ramDeckData := by
  rintro ⟨bc, hdeck⟩
  let Z : ThreePt → Type := fun _ => Unit
  let A : ThreePt → Type := fun _ => Bool
  let u : ∀ g : Bool, (discSh ThreePt).Hom Z ((ramGAction.act g).obj A) :=
    fun g _ _ => g
  let f := bc.tuple u
  have h0 := congrFun (congrFun (bc.compProj_tuple u false) ThreePt.p2) ()
  have h1 := congrFun (congrFun (bc.compProj_tuple u true) ThreePt.p2) ()
  rw [hdeck] at h0 h1
  change f ThreePt.p2 () ⟨ThreePt.p2, rfl⟩ = false at h0
  change f ThreePt.p2 () ⟨ThreePt.p2, rfl⟩ = true at h1
  have hcontra : false = true := h0.symm.trans h1
  cases hcontra

theorem ramTwistedHFP_not_in_image
    (X : Coalg ramAdj) (H : HFP ramGAction)
    (hobj : H.obj = X.obj)
    (hcoc : ∀ g : Bool, HEq (H.cocycle g) (coalgToCocycle ramDeckData X g)) :
    ¬ Nonempty (HFPIso H ramTwistedHFP) := by
  rintro ⟨iso⟩
  have hX_p2 : ∀ a : X.obj ThreePt.p2,
      coalgToCocycle ramDeckData X true ThreePt.p2 a = a := by
    intro a
    exact congrFun (congrFun X.counit_law ThreePt.p2) a
  have hH_p2 : ∀ a : H.obj ThreePt.p2, H.cocycle true ThreePt.p2 a = a := by
    cases H with
    | mk Hobj Hcoc Hiso Hone Hmul =>
      dsimp at hobj hcoc
      subst hobj
      have ht : Hcoc true = coalgToCocycle ramDeckData X true := eq_of_heq (hcoc true)
      intro a
      change Hcoc true ThreePt.p2 a = a
      rw [ht]
      exact hX_p2 a
  let a : H.obj ThreePt.p2 := iso.inv.hom ThreePt.p2 true
  have ha : iso.hom.hom ThreePt.p2 a = true :=
    congrFun (congrFun iso.hom_inv ThreePt.p2) true
  have heq := congrFun (congrFun (iso.hom.equivar true) ThreePt.p2) a
  change iso.hom.hom ThreePt.p2 (H.cocycle true ThreePt.p2 a) =
    !(iso.hom.hom ThreePt.p2 a) at heq
  rw [hH_p2 a, ha] at heq
  cases heq

end OMA.P_mo_419677

theorem OMA.solution : type_of% @OMA.S_mo_419677.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D G adj act gd X
    exact ⟨OMA.P_mo_419677.coalgToCocycle_one gd X,
      OMA.P_mo_419677.coalgToCocycle_mul gd X,
      fun g => ⟨OMA.P_mo_419677.nikioInv_comp_cocycle gd X g,
        OMA.P_mo_419677.cocycle_comp_nikioInv gd X g⟩⟩
  · intro C D G adj act bc
    refine ⟨OMA.P_mo_419677.coalgEquivHFP bc, ?_, ?_, ?_⟩
    · intro X
      exact ⟨rfl, fun _ => HEq.rfl⟩
    · intro Y
      exact ⟨rfl, HEq.rfl⟩
    · intro X₁ X₂
      exact ⟨OMA.P_mo_419677.coalgHomEquivHFPHom bc X₁ X₂, fun _ => HEq.rfl⟩
  · refine ⟨⟨OMA.P_mo_419677.covBaseChange, rfl⟩,
      ⟨OMA.P_mo_419677.covDescend,
        fun B => ⟨OMA.P_mo_419677.covDescendCompIso B⟩,
        fun X => ⟨OMA.P_mo_419677.covCompDescendIso X⟩⟩,
      OMA.P_mo_419677.covTwistedHFP_nontrivial, ?_⟩
    refine ⟨OMA.P_mo_419677.hfpToCoalg OMA.P_mo_419677.covBaseChange OMA.S_mo_419677.covTwistedHFP,
      rfl, fun g => ?_⟩
    exact heq_of_eq (OMA.P_mo_419677.covBaseChange.compProj_tuple
      OMA.S_mo_419677.covTwistedHFP.cocycle g)
  · exact ⟨OMA.P_mo_419677.no_ramBaseChange, OMA.P_mo_419677.ramTwistedHFP_not_in_image⟩
