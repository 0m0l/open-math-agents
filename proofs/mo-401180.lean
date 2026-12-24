import OMAStatements.S_mo_401180
import Mathlib

-- Problem: mo-401180
-- Upstream: https://mathoverflow.net/questions/401180
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_401180.Pf

abbrev grp (G : GroupObj) : Group G.Carrier :=
  { mul := G.mul, one := G.one, inv := G.inv, mul_assoc := G.mul_assoc,
    one_mul := G.one_mul, mul_one := G.mul_one, inv_mul_cancel := G.mul_left_inv }

theorem inv_uniq (G : GroupObj) (a b : G.Carrier) (h : G.mul a b = G.one) : b = G.inv a := by
  letI := grp G
  exact eq_inv_of_mul_eq_one_right (a := a) (b := b) h

theorem inv_can (G : GroupObj) (a b : G.Carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

theorem can_inv (G : GroupObj) (a b : G.Carrier) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]

theorem hom_inv {G H : GroupObj} (g : GroupHom G H) (a : G.Carrier) :
    g.toFun (G.inv a) = H.inv (g.toFun a) := by
  apply inv_uniq
  rw [← g.map_mul, G.mul_right_inv, g.map_one]

def homComp {G H K : GroupObj} (f : GroupHom G H) (g : GroupHom H K) : GroupHom G K where
  toFun := fun x => g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

def homId (G : GroupObj) : GroupHom G G := ⟨fun x => x, rfl, fun _ _ => rfl⟩

def isoSymmTrans {G H K : GroupObj} (e : GroupIso G H) (f : GroupIso G K) : GroupIso H K where
  toHom := homComp e.invHom f.toHom
  invHom := homComp f.invHom e.toHom
  left_inv := fun x => by
    change e.toHom.toFun (f.invHom.toFun (f.toHom.toFun (e.invHom.toFun x))) = x
    rw [f.left_inv, e.right_inv]
  right_inv := fun x => by
    change f.toHom.toFun (e.invHom.toFun (e.toHom.toFun (f.invHom.toFun x))) = x
    rw [e.left_inv, f.right_inv]

def ev {α : Type} (H : GroupObj) (f : α → H.Carrier) : List (SignedGen α) → H.Carrier
  | [] => H.one
  | SignedGen.pos a :: r => H.mul (f a) (ev H f r)
  | SignedGen.neg a :: r => H.mul (H.inv (f a)) (ev H f r)

theorem ev_append {α : Type} (H : GroupObj) (f : α → H.Carrier) (u v : List (SignedGen α)) :
    ev H f (u ++ v) = H.mul (ev H f u) (ev H f v) := by
  induction u with
  | nil => exact (H.one_mul _).symm
  | cons a r ih =>
    cases a with
    | pos a => simp only [List.cons_append, ev, ih, H.mul_assoc]
    | neg a => simp only [List.cons_append, ev, ih, H.mul_assoc]

section
variable {α : Type} {R : List (SignedGen α) → List (SignedGen α) → Prop}
    {h_pn : ∀ u v a, R (u ++ [SignedGen.pos a, SignedGen.neg a] ++ v) (u ++ v)}
    {h_np : ∀ u v a, R (u ++ [SignedGen.neg a, SignedGen.pos a] ++ v) (u ++ v)}
    {h_app : ∀ {w1 w2} (u v), R w1 w2 → R (u ++ w1 ++ v) (u ++ w2 ++ v)}

theorem wg_ind (P : (wordGroup R h_pn h_np h_app).Carrier → Prop)
    (h1 : P (wordGroup R h_pn h_np h_app).one)
    (hp : ∀ a, P (Quot.mk R [SignedGen.pos a]))
    (hi : ∀ x, P x → P ((wordGroup R h_pn h_np h_app).inv x))
    (hm : ∀ x y, P x → P y → P ((wordGroup R h_pn h_np h_app).mul x y)) : ∀ x, P x := by
  intro x
  induction x using Quot.ind with | _ w =>
  induction w with
  | nil => exact h1
  | cons a r ih =>
    cases a with
    | pos a => exact hm (Quot.mk R [SignedGen.pos a]) (Quot.mk R r) (hp a) ih
    | neg a => exact hm (Quot.mk R [SignedGen.neg a]) (Quot.mk R r) (hi _ (hp a)) ih

theorem wg_ext {H : GroupObj} (g g' : GroupHom (wordGroup R h_pn h_np h_app) H)
    (h : ∀ a, g.toFun (Quot.mk R [SignedGen.pos a]) = g'.toFun (Quot.mk R [SignedGen.pos a])) :
    ∀ x, g.toFun x = g'.toFun x := by
  apply wg_ind
  · rw [g.map_one, g'.map_one]
  · exact h
  · intro x hx; rw [hom_inv, hom_inv, hx]
  · intro x y hx hy; rw [g.map_mul, g'.map_mul, hx, hy]

theorem wg_comm (h : ∀ a b, (wordGroup R h_pn h_np h_app).mul
      (Quot.mk R [SignedGen.pos a]) (Quot.mk R [SignedGen.pos b]) =
      (wordGroup R h_pn h_np h_app).mul
      (Quot.mk R [SignedGen.pos b]) (Quot.mk R [SignedGen.pos a])) :
    ∀ x y, (wordGroup R h_pn h_np h_app).mul x y = (wordGroup R h_pn h_np h_app).mul y x := by
  letI := grp (wordGroup R h_pn h_np h_app)
  have key : ∀ y : (wordGroup R h_pn h_np h_app).Carrier,
      (∀ a, @Commute (wordGroup R h_pn h_np h_app).Carrier _ (Quot.mk R [SignedGen.pos a]) y) →
      ∀ x : (wordGroup R h_pn h_np h_app).Carrier, Commute x y := by
    intro y hy
    apply wg_ind
    · exact Commute.one_left y
    · exact hy
    · intro x hx; exact Commute.inv_left hx
    · intro x z hx hz; exact Commute.mul_left hx hz
  intro x y
  exact key y (fun a => (key _ (fun b => h b a) y).symm) x

def wgLift (H : GroupObj) (f : α → H.Carrier) (h : ∀ u v, R u v → ev H f u = ev H f v) :
    GroupHom (wordGroup R h_pn h_np h_app) H where
  toFun := Quot.lift (ev H f) h
  map_one := rfl
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact ev_append H f u v

end

theorem ev1 (X : SimplicialSet3) (H : GroupObj) (f : X.S1 → H.Carrier)
    (h1 : ∀ x, f (X.s0_0 x) = H.one)
    (h2 : ∀ σ, H.mul (f (X.d2_2 σ)) (f (X.d0_2 σ)) = f (X.d1_2 σ)) :
    ∀ u v, Pi1Rel X u v → ev H f u = ev H f v := by
  intro u v h
  cases h with
  | cancel_pos_neg u v e => simp only [ev_append, ev, H.mul_assoc, H.one_mul, can_inv]
  | cancel_neg_pos u v e => simp only [ev_append, ev, H.mul_assoc, H.one_mul, inv_can]
  | degen u v x => simp only [ev_append, ev, H.mul_assoc, H.one_mul, h1]
  | simplex2 u v σ => simp only [ev_append, ev, H.mul_one, h2]

theorem ev2 (X : SimplicialSet3) (H : GroupObj) (f : X.S2 → H.Carrier)
    (h1 : ∀ x, f (X.s0_1 x) = H.one) (h1' : ∀ x, f (X.s1_1 x) = H.one)
    (h2 : ∀ τ, H.mul (f (X.d1_3 τ)) (f (X.d3_3 τ)) = H.mul (f (X.d2_3 τ)) (f (X.d0_3 τ))) :
    ∀ u v, Pi2Rel X u v → ev H f u = ev H f v := by
  intro u v h
  cases h with
  | cancel_pos_neg u v e => simp only [ev_append, ev, H.mul_assoc, H.one_mul, can_inv]
  | cancel_neg_pos u v e => simp only [ev_append, ev, H.mul_assoc, H.one_mul, inv_can]
  | degen0 u v x => simp only [ev_append, ev, H.mul_assoc, H.one_mul, h1]
  | degen1 u v x => simp only [ev_append, ev, H.mul_assoc, H.one_mul, h1']
  | simplex3 u v σ => simp only [ev_append, ev, H.mul_one, h2]

theorem app1 (X : SimplicialSet3) {w1 w2 : List (SignedGen X.S1)}
    (u v : List (SignedGen X.S1)) (h : Pi1Rel X w1 w2) :
    Pi1Rel X (u ++ w1 ++ v) (u ++ w2 ++ v) := by
  cases h with
  | cancel_pos_neg a b e =>
    simpa [List.append_assoc] using Pi1Rel.cancel_pos_neg (X := X) (u ++ a) (b ++ v) e
  | cancel_neg_pos a b e =>
    simpa [List.append_assoc] using Pi1Rel.cancel_neg_pos (X := X) (u ++ a) (b ++ v) e
  | degen a b x =>
    simpa [List.append_assoc] using Pi1Rel.degen (X := X) (u ++ a) (b ++ v) x
  | simplex2 a b σ =>
    simpa [List.append_assoc] using Pi1Rel.simplex2 (X := X) (u ++ a) (b ++ v) σ

theorem app2 (X : SimplicialSet3) {w1 w2 : List (SignedGen X.S2)}
    (u v : List (SignedGen X.S2)) (h : Pi2Rel X w1 w2) :
    Pi2Rel X (u ++ w1 ++ v) (u ++ w2 ++ v) := by
  cases h with
  | cancel_pos_neg a b σ =>
    simpa [List.append_assoc] using Pi2Rel.cancel_pos_neg (X := X) (u ++ a) (b ++ v) σ
  | cancel_neg_pos a b σ =>
    simpa [List.append_assoc] using Pi2Rel.cancel_neg_pos (X := X) (u ++ a) (b ++ v) σ
  | degen0 a b e =>
    simpa [List.append_assoc] using Pi2Rel.degen0 (X := X) (u ++ a) (b ++ v) e
  | degen1 a b e =>
    simpa [List.append_assoc] using Pi2Rel.degen1 (X := X) (u ++ a) (b ++ v) e
  | simplex3 a b τ =>
    simpa [List.append_assoc] using Pi2Rel.simplex3 (X := X) (u ++ a) (b ++ v) τ

def lift1 (X : SimplicialSet3) (H : GroupObj) (f : X.S1 → H.Carrier)
    (h1 : ∀ x, f (X.s0_0 x) = H.one)
    (h2 : ∀ σ, H.mul (f (X.d2_2 σ)) (f (X.d0_2 σ)) = f (X.d1_2 σ)) :
    GroupHom (pi1Reduced X) H := wgLift (h_app := app1 X) H f (ev1 X H f h1 h2)

def lift2 (X : SimplicialSet3) (H : GroupObj) (f : X.S2 → H.Carrier)
    (h1 : ∀ x, f (X.s0_1 x) = H.one) (h1' : ∀ x, f (X.s1_1 x) = H.one)
    (h2 : ∀ τ, H.mul (f (X.d1_3 τ)) (f (X.d3_3 τ)) = H.mul (f (X.d2_3 τ)) (f (X.d0_3 τ))) :
    GroupHom (pi2DoubleReduced X) H := wgLift (h_app := app2 X) H f (ev2 X H f h1 h1' h2)

def g1 (X : SimplicialSet3) (e : X.S1) : (pi1Reduced X).Carrier :=
  Quot.mk (Pi1Rel X) [SignedGen.pos e]
def g2 (X : SimplicialSet3) (e : X.S2) : (pi2DoubleReduced X).Carrier :=
  Quot.mk (Pi2Rel X) [SignedGen.pos e]

theorem lift1_g (X H f h1 h2 e) : (lift1 X H f h1 h2).toFun (g1 X e) = f e := H.mul_one (f e)
theorem lift2_g (X H f h1 h1' h2 e) : (lift2 X H f h1 h1' h2).toFun (g2 X e) = f e :=
  H.mul_one (f e)

theorem ext1 {X : SimplicialSet3} {H : GroupObj} (g g' : GroupHom (pi1Reduced X) H)
    (h : ∀ a, g.toFun (g1 X a) = g'.toFun (g1 X a)) : ∀ x, g.toFun x = g'.toFun x :=
  wg_ext (h_app := app1 X) g g' h
theorem ext2 {X : SimplicialSet3} {H : GroupObj} (g g' : GroupHom (pi2DoubleReduced X) H)
    (h : ∀ a, g.toFun (g2 X a) = g'.toFun (g2 X a)) : ∀ x, g.toFun x = g'.toFun x :=
  wg_ext (h_app := app2 X) g g' h

theorem g1_degen (X : SimplicialSet3) (x : X.S0) : g1 X (X.s0_0 x) = (pi1Reduced X).one :=
  Quot.sound (Pi1Rel.degen [] [] x)
theorem g1_simplex (X : SimplicialSet3) (σ : X.S2) :
    (pi1Reduced X).mul (g1 X (X.d2_2 σ)) (g1 X (X.d0_2 σ)) = g1 X (X.d1_2 σ) :=
  Quot.sound (Pi1Rel.simplex2 [] [] σ)
theorem g2_degen0 (X : SimplicialSet3) (x : X.S1) :
    g2 X (X.s0_1 x) = (pi2DoubleReduced X).one :=
  Quot.sound (Pi2Rel.degen0 [] [] x)
theorem g2_simplex (X : SimplicialSet3) (σ : X.S3) :
    (pi2DoubleReduced X).mul (g2 X (X.d1_3 σ)) (g2 X (X.d3_3 σ)) =
    (pi2DoubleReduced X).mul (g2 X (X.d2_3 σ)) (g2 X (X.d0_3 σ)) :=
  Quot.sound (Pi2Rel.simplex3 [] [] σ)

section
variable (M : MonoidalCat)

theorem du_mul {X Y Z : M.cat.Obj} (c : M.cat.Hom (M.tensorObj X Y) Z) :
    (pi1Reduced (duskinNerve M)).mul (g1 (duskinNerve M) X) (g1 (duskinNerve M) Y) =
      g1 (duskinNerve M) Z :=
  g1_simplex (duskinNerve M) (Duskin2.mk X Y Z c)

theorem du_unit : g1 (duskinNerve M) M.unit = (pi1Reduced (duskinNerve M)).one :=
  g1_degen (duskinNerve M) ()

theorem du_hom {X Y : M.cat.Obj} (f : M.cat.Hom X Y) :
    g1 (duskinNerve M) X = g1 (duskinNerve M) Y := by
  have h := du_mul M (M.cat.comp (M.ruFwd X) f)
  rw [du_unit, (pi1Reduced (duskinNerve M)).mul_one] at h
  exact h

def eta : MonoidHom (pi0Monoid M) (pi1Reduced (duskinNerve M)).toMonoidObj where
  toFun := Quot.lift (fun X : M.cat.Obj => g1 (duskinNerve M) X) (fun _ _ h => by
    cases h with
    | edge e => exact du_hom M e.hom)
  map_one := du_unit M
  map_mul := fun a b => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    exact (du_mul M (M.cat.id (M.tensorObj X Y))).symm

def p0 (X : M.cat.Obj) : (pi0Monoid M).Carrier := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) X

theorem p0_hom {X Y : M.cat.Obj} (f : M.cat.Hom X Y) : p0 M X = p0 M Y :=
  Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat) (Nerve1.mk X Y f))

theorem eta_gc : IsGroupCompletion (pi0Monoid M) (pi1Reduced (duskinNerve M)) (eta M) := by
  intro H f
  refine ⟨lift1 (duskinNerve M) H (fun X => f.toFun (p0 M X)) (fun _ => f.map_one) ?_, ?_, ?_⟩
  · intro σ
    exact (f.map_mul (p0 M σ.X01) (p0 M σ.X12)).symm.trans (congrArg f.toFun (p0_hom M σ.cell))
  · intro m
    induction m using Quot.ind with | _ X =>
    exact lift1_g (duskinNerve M) H _ _ _ X
  · intro g' hg'
    apply ext1
    intro X
    exact (hg' (p0 M X)).trans (lift1_g (duskinNerve M) H
      (fun X => f.toFun (p0 M X)) _ _ X).symm

theorem eta_bij : IsBijective (eta M).toFun ↔ IsGrouplike (pi0Monoid M) := by
  constructor
  · rintro ⟨hi, hs⟩ x
    obtain ⟨y, hy⟩ := hs ((pi1Reduced (duskinNerve M)).inv ((eta M).toFun x))
    refine ⟨y, hi _ _ ?_, hi _ _ ?_⟩
    · rw [(eta M).map_mul, hy, (eta M).map_one]
      exact (pi1Reduced (duskinNerve M)).mul_right_inv _
    · rw [(eta M).map_mul, hy, (eta M).map_one]
      exact (pi1Reduced (duskinNerve M)).mul_left_inv _
  · intro h
    choose i hi1 hi2 using h
    obtain ⟨g, hg, -⟩ := eta_gc M ⟨pi0Monoid M, i, hi2, hi1⟩ ⟨fun x => x, rfl, fun _ _ => rfl⟩
    constructor
    · intro x y hxy
      have := congrArg g.toFun hxy
      rw [hg, hg] at this
      exact this
    · refine wg_ind (h_app := app1 (duskinNerve M)) _ ?_ ?_ ?_ ?_
      · exact ⟨_, (eta M).map_one⟩
      · intro X; exact ⟨p0 M X, rfl⟩
      · rintro _ ⟨m, rfl⟩
        refine ⟨i m, inv_uniq (pi1Reduced (duskinNerve M)) _ _ ?_⟩
        exact ((eta M).map_mul m (i m)).symm.trans
          ((congrArg (eta M).toFun (hi1 m)).trans (eta M).map_one)
      · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨_, (eta M).map_mul m n⟩
end

section
variable (B : BraidedMonoidalCat)

theorem st_rel {a b c d : B.mon.cat.Obj}
    (f : B.mon.cat.Hom (B.mon.tensorObj a b) (B.mon.tensorObj c d)) :
    (pi2DoubleReduced (streetNerve B)).mul (g2 (streetNerve B) a) (g2 (streetNerve B) b) =
    (pi2DoubleReduced (streetNerve B)).mul (g2 (streetNerve B) c) (g2 (streetNerve B) d) :=
  g2_simplex (streetNerve B) (Street3.mk b a c d f)

theorem st_unit : g2 (streetNerve B) B.mon.unit = (pi2DoubleReduced (streetNerve B)).one :=
  g2_degen0 (streetNerve B) ()

def brTo : GroupHom (pi1Reduced (duskinNerve B.mon)) (pi2DoubleReduced (streetNerve B)) :=
  lift1 (duskinNerve B.mon) _ (fun X => g2 (streetNerve B) X) (fun _ => st_unit B)
    (fun σ => by
      have h := st_rel B (B.mon.cat.comp σ.cell (B.mon.ruBwd σ.X02))
      rw [st_unit, (pi2DoubleReduced (streetNerve B)).mul_one] at h
      exact h)

def brInv : GroupHom (pi2DoubleReduced (streetNerve B)) (pi1Reduced (duskinNerve B.mon)) :=
  lift2 (streetNerve B) _ (fun X => g1 (duskinNerve B.mon) X)
    (fun _ => du_unit B.mon) (fun _ => du_unit B.mon)
    (fun τ => (du_mul B.mon τ.cell).trans (du_mul B.mon (B.mon.cat.id _)).symm)

theorem brTo_g (X : B.mon.cat.Obj) :
    (brTo B).toFun (g1 (duskinNerve B.mon) X) = g2 (streetNerve B) X :=
  lift1_g (duskinNerve B.mon) _ _ _ _ X

theorem brInv_g (X : B.mon.cat.Obj) :
    (brInv B).toFun (g2 (streetNerve B) X) = g1 (duskinNerve B.mon) X :=
  lift2_g (streetNerve B) _ _ _ _ _ X

def brIso : GroupIso (pi1Reduced (duskinNerve B.mon)) (pi2DoubleReduced (streetNerve B)) where
  toHom := brTo B
  invHom := brInv B
  left_inv := ext1 (homComp (brTo B) (brInv B)) (homId _) (fun a =>
    (congrArg (brInv B).toFun (brTo_g B a)).trans (brInv_g B a))
  right_inv := ext2 (homComp (brInv B) (brTo B)) (homId _) (fun a =>
    (congrArg (brTo B).toFun (brInv_g B a)).trans (brTo_g B a))

theorem st_pi1 (x : (pi1Reduced (streetNerve B)).Carrier) :
    x = (pi1Reduced (streetNerve B)).one := by
  have h := ext1 (homId (pi1Reduced (streetNerve B)))
    ⟨fun _ => (pi1Reduced (streetNerve B)).one, rfl,
      fun _ _ => ((pi1Reduced (streetNerve B)).mul_one _).symm⟩
    (fun _ => g1_degen (streetNerve B) ())
  exact h x
end

abbrev CN := discreteBraidedCat natMonoid Nat.add_comm

def natIso : MonoidIso (pi0Monoid CN.mon) natMonoid where
  toHom := ⟨Quot.lift (fun n : Nat => n) (fun _ _ h => by
      cases h with
      | edge e => exact e.hom.down), rfl, fun a b => by
        induction a using Quot.ind with | _ X =>
        induction b using Quot.ind with | _ Y => rfl⟩
  invHom := ⟨fun n => p0 CN.mon n, rfl, fun _ _ => rfl⟩
  left_inv := fun x => by induction x using Quot.ind with | _ X => rfl
  right_inv := fun _ => rfl

def intTo : GroupHom (pi1Reduced (duskinNerve CN.mon)) intGroup :=
  lift1 (duskinNerve CN.mon) intGroup (fun n => Int.ofNat n) (fun _ => rfl)
    (fun σ => congrArg Int.ofNat σ.cell.down)

def gen1 : (pi1Reduced (duskinNerve CN.mon)).Carrier := g1 (duskinNerve CN.mon) (1 : Nat)

def intInv : GroupHom intGroup (pi1Reduced (duskinNerve CN.mon)) :=
  letI := grp (pi1Reduced (duskinNerve CN.mon))
  ⟨fun z : Int => gen1 ^ z, zpow_zero gen1, fun a b => zpow_add gen1 a b⟩

theorem intInv_one : intInv.toFun (1 : Int) = gen1 := by
  letI := grp (pi1Reduced (duskinNerve CN.mon))
  exact zpow_one gen1

theorem intInv_nat (n : Nat) : intInv.toFun (Int.ofNat n) = g1 (duskinNerve CN.mon) n := by
  induction n with
  | zero => exact intInv.map_one.trans (du_unit CN.mon).symm
  | succ n ih =>
    have h := intInv.map_mul (Int.ofNat n) (1 : Int)
    rw [ih, intInv_one] at h
    exact h.trans (du_mul CN.mon (X := n) (Y := (1 : Nat)) (Z := n + 1) ⟨rfl⟩)

theorem intTo_g (n : Nat) : intTo.toFun (g1 (duskinNerve CN.mon) n) = Int.ofNat n :=
  lift1_g (duskinNerve CN.mon) intGroup _ _ _ n

theorem intTo_inv (n : Nat) : intTo.toFun (intInv.toFun (Int.ofNat n)) = Int.ofNat n := by
  rw [intInv_nat]; exact intTo_g n

def intIso : GroupIso (pi1Reduced (duskinNerve CN.mon)) intGroup where
  toHom := intTo
  invHom := intInv
  left_inv := ext1 (homComp intTo intInv) (homId _) (fun n =>
    (congrArg intInv.toFun (intTo_g n)).trans (intInv_nat n))
  right_inv := fun z : Int => by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · exact intTo_inv n
    · have h := hom_inv (homComp intInv intTo) (Int.ofNat n)
      exact h.trans (congrArg intGroup.inv (intTo_inv n))

section
variable (A : AbGroupObj)
abbrev CA := discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm

def abTo : GroupHom (pi1Reduced (duskinNerve (CA A).mon)) A.toGroupObj :=
  lift1 (duskinNerve (CA A).mon) A.toGroupObj (fun a => a) (fun _ => rfl)
    (fun σ => σ.cell.down)

def abInv : GroupHom A.toGroupObj (pi1Reduced (duskinNerve (CA A).mon)) :=
  ⟨fun a => g1 (duskinNerve (CA A).mon) a, du_unit (CA A).mon,
    fun _ _ => (du_mul (CA A).mon ⟨rfl⟩).symm⟩

theorem abTo_g (a : A.Carrier) : (abTo A).toFun (g1 (duskinNerve (CA A).mon) a) = a :=
  lift1_g (duskinNerve (CA A).mon) A.toGroupObj _ _ _ a

def abIso : GroupIso (pi1Reduced (duskinNerve (CA A).mon)) A.toGroupObj where
  toHom := abTo A
  invHom := abInv A
  left_inv := ext1 (homComp (abTo A) (abInv A)) (homId _) (fun a =>
    congrArg (abInv A).toFun (abTo_g A a))
  right_inv := abTo_g A

def em1 : SimplicialIso3 (duskinNerve (CA A).mon) (emK1 A) where
  f0 := fun x => x
  g0 := fun x => x
  f1 := fun x => x
  g1 := fun x => x
  f2 := fun s => ⟨s.X01, s.X12, s.X02, s.cell.down⟩
  g2 := fun s => ⟨s.a01, s.a12, s.a02, ⟨s.cocycle⟩⟩
  f3 := fun t => ⟨t.X01, t.X12, t.X23, t.X02, t.X13, t.X03,
    t.c012.down, t.c123.down, t.c023.down, t.c013.down⟩
  g3 := fun t => ⟨t.a01, t.a12, t.a23, t.a02, t.a13, t.a03,
    ⟨t.c012⟩, ⟨t.c123⟩, ⟨t.c023⟩, ⟨t.c013⟩, rfl⟩
  fg0 := fun _ => rfl
  gf0 := fun _ => rfl
  fg1 := fun _ => rfl
  gf1 := fun _ => rfl
  fg2 := fun _ => rfl
  gf2 := fun _ => rfl
  fg3 := fun _ => rfl
  gf3 := fun _ => rfl
  map_d0_1 := fun _ => rfl
  map_d1_1 := fun _ => rfl
  map_s0_0 := fun _ => rfl
  map_d0_2 := fun _ => rfl
  map_d1_2 := fun _ => rfl
  map_d2_2 := fun _ => rfl
  map_s0_1 := fun _ => rfl
  map_s1_1 := fun _ => rfl
  map_d0_3 := fun _ => rfl
  map_d1_3 := fun _ => rfl
  map_d2_3 := fun _ => rfl
  map_d3_3 := fun _ => rfl

def em2 : SimplicialIso3 (streetNerve (CA A)) (emK2 A) where
  f0 := fun x => x
  g0 := fun x => x
  f1 := fun x => x
  g1 := fun x => x
  f2 := fun x => x
  g2 := fun x => x
  f3 := fun t => ⟨t.X012, t.X023, t.X013, t.X123, t.cell.down⟩
  g3 := fun t => ⟨t.a012, t.a023, t.a013, t.a123, ⟨t.cocycle⟩⟩
  fg0 := fun _ => rfl
  gf0 := fun _ => rfl
  fg1 := fun _ => rfl
  gf1 := fun _ => rfl
  fg2 := fun _ => rfl
  gf2 := fun _ => rfl
  fg3 := fun _ => rfl
  gf3 := fun _ => rfl
  map_d0_1 := fun _ => rfl
  map_d1_1 := fun _ => rfl
  map_s0_0 := fun _ => rfl
  map_d0_2 := fun _ => rfl
  map_d1_2 := fun _ => rfl
  map_d2_2 := fun _ => rfl
  map_s0_1 := fun _ => rfl
  map_s1_1 := fun _ => rfl
  map_d0_3 := fun _ => rfl
  map_d1_3 := fun _ => rfl
  map_d2_3 := fun _ => rfl
  map_d3_3 := fun _ => rfl
end

end OMA.S_mo_401180.Pf

open OMA.S_mo_401180 OMA.S_mo_401180.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_401180.main := by
  refine ⟨fun M => ⟨?_, eta M, eta_gc M, eta_bij M⟩, fun B => ⟨?_, ?_, ?_, ?_, ⟨brIso B⟩⟩,
    ⟨⟨natIso⟩, ?_, ⟨intIso⟩, ⟨isoSymmTrans (brIso CN) intIso⟩⟩,
    fun A => ⟨?_, ⟨em1 A⟩, ⟨em2 A⟩, ⟨abIso A⟩, ⟨isoSymmTrans (brIso (CA A)) (abIso A)⟩⟩⟩
  · intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y => rfl
  · intro a b
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    exact p0_hom B.mon (B.braidFwd X Y)
  · intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y => rfl
  · intro x y
    rw [st_pi1 B x, st_pi1 B y]
  · exact wg_comm (h_app := app2 (streetNerve B)) (fun a b => st_rel B (B.braidFwd a b))
  · intro h
    obtain ⟨y, hy, -⟩ := h (p0 CN.mon (1 : Nat))
    induction y using Quot.ind with | _ n =>
    have h2 : Nat.add 1 n = 0 := congrArg natIso.toHom.toFun hy
    exact Nat.succ_ne_zero n ((Nat.add_comm n 1).trans h2)
  · intro x
    induction x using Quot.ind with | _ a =>
    exact ⟨p0 (CA A).mon (A.inv a), congrArg (p0 (CA A).mon) (A.mul_right_inv a),
      congrArg (p0 (CA A).mon) (A.mul_left_inv a)⟩
