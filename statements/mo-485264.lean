import Mathlib.Init

namespace OMA.S_mo_485264

/-!
Formalization of MathOverflow 485264 (Is this true of spinnable frame bundles Fr(M)?).

We model groups, group homomorphisms, principal G-bundles (via free right G-actions
and Cartan translation maps), induced principal bundles E_H x_H G, pullback bundles
(B phi)* E_G, two-stage lift triangles on the base M vs G_0-equivariant two-stage lift
triangles on the frame bundle P = Fr(M), their homotopy analogues over an interval
object I with fixed endpoint triangles, and the strict necessity of G_0-equivariance
via a concrete O(1) = Z/2Z separation.
-/

structure GroupData where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure GroupHomData (G H : GroupData) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)
  map_one : toFun G.one = H.one

def idHom (G : GroupData) : GroupHomData G G where
  toFun := fun g => g
  map_mul := fun _ _ => rfl
  map_one := rfl

def compHom {G1 G2 G3 : GroupData}
    (ψ : GroupHomData G1 G2) (φ : GroupHomData G2 G3) : GroupHomData G1 G3 where
  toFun := fun g => φ.toFun (ψ.toFun g)
  map_mul := fun a b => by
    rw [ψ.map_mul, φ.map_mul]
  map_one := by
    rw [ψ.map_one, φ.map_one]

structure RightGSet (G : GroupData) where
  Carrier : Type
  act : Carrier → G.Carrier → Carrier
  act_one : ∀ x, act x G.one = x
  act_mul : ∀ x g h, act (act x g) h = act x (G.mul g h)

def OrbitRel {G : GroupData} (X : RightGSet G) (x y : X.Carrier) : Prop :=
  ∃ g, X.act x g = y

def BaseSpace {G : GroupData} (X : RightGSet G) : Type :=
  Quot (OrbitRel X)

def proj {G : GroupData} (X : RightGSet G) : X.Carrier → BaseSpace X :=
  Quot.mk (OrbitRel X)

structure PrincipalBundle (G : GroupData) extends RightGSet G where
  act_free : ∀ x g h, act x g = act x h → g = h
  trans : ∀ x y, proj toRightGSet x = proj toRightGSet y → G.Carrier
  act_trans : ∀ x y (h : proj toRightGSet x = proj toRightGSet y), act x (trans x y h) = y

structure EquivMap {G H : GroupData} (φ : GroupHomData G H)
    (X : RightGSet G) (Y : RightGSet H) where
  toFun : X.Carrier → Y.Carrier
  map_act : ∀ x g, toFun (X.act x g) = Y.act (toFun x) (φ.toFun g)

def baseMap {G H : GroupData} {φ : GroupHomData G H}
    {X : RightGSet G} {Y : RightGSet H}
    (f : EquivMap φ X Y) : BaseSpace X → BaseSpace Y :=
  Quot.lift (fun x => proj Y (f.toFun x)) (by
    intro a b hab
    cases hab with
    | intro g hg =>
      subst hg
      apply Quot.sound
      exact ⟨φ.toFun g, (f.map_act a g).symm⟩)

def BalancedRel {H G : GroupData} (φ : GroupHomData H G) (E : RightGSet H)
    (p q : E.Carrier × G.Carrier) : Prop :=
  ∃ h, E.act p.1 h = q.1 ∧ p.2 = G.mul (φ.toFun h) q.2

def InducedCarrier {H G : GroupData} (φ : GroupHomData H G) (E : RightGSet H) : Type :=
  Quot (BalancedRel φ E)

def inducedAct {H G : GroupData} (φ : GroupHomData H G) (E : RightGSet H) :
    InducedCarrier φ E → G.Carrier → InducedCarrier φ E :=
  fun q g' =>
    Quot.liftOn q (fun p => Quot.mk (BalancedRel φ E) (p.1, G.mul p.2 g')) (by
      intro a b hab
      cases hab with
      | intro h hh =>
        apply Quot.sound
        refine ⟨h, hh.1, ?_⟩
        rw [hh.2, G.mul_assoc])

def InducedRightGSet {H G : GroupData} (φ : GroupHomData H G) (E : RightGSet H) :
    RightGSet G where
  Carrier := InducedCarrier φ E
  act := inducedAct φ E
  act_one := by
    intro q
    induction q using Quot.ind with
    | _ p =>
      change Quot.mk (BalancedRel φ E) (p.1, G.mul p.2 G.one) = Quot.mk (BalancedRel φ E) p
      rw [G.mul_one]
  act_mul := by
    intro q g1 g2
    induction q using Quot.ind with
    | _ p =>
      change Quot.mk (BalancedRel φ E) (p.1, G.mul (G.mul p.2 g1) g2) =
        Quot.mk (BalancedRel φ E) (p.1, G.mul p.2 (G.mul g1 g2))
      rw [G.mul_assoc]

def inducedToBase {H G : GroupData} (φ : GroupHomData H G) (E : RightGSet H) :
    InducedCarrier φ E → BaseSpace E :=
  Quot.lift (fun p => proj E p.1) (by
    intro a b hab
    cases hab with
    | intro h hh =>
      apply Quot.sound
      exact ⟨h, hh.1⟩)

def inducedToTotal {H G : GroupData} {φ : GroupHomData H G}
    {E_H : RightGSet H} {E_G : RightGSet G}
    (j : EquivMap φ E_H E_G) : InducedCarrier φ E_H → E_G.Carrier :=
  Quot.lift (fun p => E_G.act (j.toFun p.1) p.2) (by
    intro a b hab
    cases hab with
    | intro h hh =>
      rw [← hh.1, hh.2, j.map_act, E_G.act_mul])

def inducedTransition {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : RightGSet G2} {E1 : RightGSet G1}
    (j2 : EquivMap ψ E2 E1) :
    InducedCarrier (compHom ψ φ) E2 → InducedCarrier φ E1 :=
  Quot.lift (fun p => Quot.mk (BalancedRel φ E1) (j2.toFun p.1, p.2)) (by
    intro a b hab
    cases hab with
    | intro h hh =>
      apply Quot.sound
      refine ⟨ψ.toFun h, ?_, hh.2⟩
      rw [← j2.map_act, hh.1])

structure PullbackCarrier {H G : GroupData} {φ : GroupHomData H G}
    {E_H : RightGSet H} {E_G : RightGSet G}
    (j : EquivMap φ E_H E_G) where
  base : BaseSpace E_H
  total : E_G.Carrier
  compat : baseMap j base = proj E_G total

def PullbackRightGSet {H G : GroupData} {φ : GroupHomData H G}
    {E_H : RightGSet H} {E_G : RightGSet G}
    (j : EquivMap φ E_H E_G) : RightGSet G where
  Carrier := PullbackCarrier j
  act := fun x g =>
    { base := x.base
      total := E_G.act x.total g
      compat := by
        rw [x.compat]
        apply Quot.sound
        exact ⟨g, rfl⟩ }
  act_one := by
    intro x
    cases x with
    | mk b t c =>
      simp only [E_G.act_one]
  act_mul := by
    intro x g h
    cases x with
    | mk b t c =>
      simp only [E_G.act_mul]

structure BaseLiftTriangle {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet) where
  tau1 : BaseSpace P.toRightGSet → BaseSpace E1.toRightGSet
  tau2 : BaseSpace P.toRightGSet → BaseSpace E2.toRightGSet
  comm1 : ∀ m, baseMap j1 (tau1 m) = baseMap f0 m
  comm2 : ∀ m, baseMap j2 (tau2 m) = tau1 m

structure FrameLiftTriangle {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet) where
  f1 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet φ E1.toRightGSet)
  f2 : EquivMap (idHom G0) P.toRightGSet (InducedRightGSet (compHom ψ φ) E2.toRightGSet)
  comm1 : ∀ p, inducedToTotal j1 (f1.toFun p) = f0.toFun p
  comm2 : ∀ p, inducedTransition j2 (f2.toFun p) = f1.toFun p

structure IntervalData where
  Carrier : Type
  i0 : Carrier
  i1 : Carrier
  ne : i0 ≠ i1

structure BaseHomotopyTriangle {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (I : IntervalData)
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (B0 : BaseLiftTriangle j2 j1 (H0 I.i0))
    (B1 : BaseLiftTriangle j2 j1 (H0 I.i1)) where
  H1 : BaseSpace P.toRightGSet → I.Carrier → BaseSpace E1.toRightGSet
  H2 : BaseSpace P.toRightGSet → I.Carrier → BaseSpace E2.toRightGSet
  comm1 : ∀ m t, baseMap j1 (H1 m t) = baseMap (H0 t) m
  comm2 : ∀ m t, baseMap j2 (H2 m t) = H1 m t
  end1_i0 : ∀ m, H1 m I.i0 = B0.tau1 m
  end1_i1 : ∀ m, H1 m I.i1 = B1.tau1 m
  end2_i0 : ∀ m, H2 m I.i0 = B0.tau2 m
  end2_i1 : ∀ m, H2 m I.i1 = B1.tau2 m

structure FrameHomotopyTriangle {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    (I : IntervalData)
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (F0 : FrameLiftTriangle j2 j1 (H0 I.i0))
    (F1 : FrameLiftTriangle j2 j1 (H0 I.i1)) where
  L1 : I.Carrier → EquivMap (idHom G0) P.toRightGSet (InducedRightGSet φ E1.toRightGSet)
  L2 : I.Carrier → EquivMap (idHom G0) P.toRightGSet (InducedRightGSet (compHom ψ φ) E2.toRightGSet)
  comm1 : ∀ t p, inducedToTotal j1 ((L1 t).toFun p) = (H0 t).toFun p
  comm2 : ∀ t p, inducedTransition j2 ((L2 t).toFun p) = (L1 t).toFun p
  end1_i0 : L1 I.i0 = F0.f1
  end1_i1 : L1 I.i1 = F1.f1
  end2_i0 : L2 I.i0 = F0.f2
  end2_i1 : L2 I.i1 = F1.f2

theorem main :
    (∀ (H G : GroupData) (φ : GroupHomData H G)
        (E_H : PrincipalBundle H) (E_G : PrincipalBundle G)
        (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet),
      (∀ (x : InducedCarrier φ E_H.toRightGSet) (g1 g2 : G.Carrier),
        inducedAct φ E_H.toRightGSet x g1 = inducedAct φ E_H.toRightGSet x g2 → g1 = g2) ∧
      ∃ (Ψ : EquivMap (idHom G) (InducedRightGSet φ E_H.toRightGSet) (PullbackRightGSet j))
        (Φ : EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ E_H.toRightGSet)),
        (∀ x, Φ.toFun (Ψ.toFun x) = x) ∧
        (∀ y, Ψ.toFun (Φ.toFun y) = y) ∧
        (∀ x, (Ψ.toFun x).base = inducedToBase φ E_H.toRightGSet x) ∧
        (∀ x, (Ψ.toFun x).total = inducedToTotal j x)) ∧
    (∀ (G2 G1 G0 : GroupData)
        (ψ : GroupHomData G2 G1) (φ : GroupHomData G1 G0)
        (E2 : PrincipalBundle G2) (E1 : PrincipalBundle G1) (E0 : PrincipalBundle G0)
        (P : PrincipalBundle G0)
        (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
        (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
        (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet),
      ∃ (toBase : FrameLiftTriangle j2 j1 f0 → BaseLiftTriangle j2 j1 f0)
        (toFrame : BaseLiftTriangle j2 j1 f0 → FrameLiftTriangle j2 j1 f0),
        (∀ F, toFrame (toBase F) = F) ∧
        (∀ B, toBase (toFrame B) = B) ∧
        (∀ F p, (toBase F).tau1 (proj P.toRightGSet p) =
          inducedToBase φ E1.toRightGSet (F.f1.toFun p)) ∧
        (∀ F p, (toBase F).tau2 (proj P.toRightGSet p) =
          inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p))) ∧
    (∀ (G2 G1 G0 : GroupData)
        (ψ : GroupHomData G2 G1) (φ : GroupHomData G1 G0)
        (E2 : PrincipalBundle G2) (E1 : PrincipalBundle G1) (E0 : PrincipalBundle G0)
        (P : PrincipalBundle G0)
        (I : IntervalData)
        (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
        (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
        (H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
        (F0 : FrameLiftTriangle j2 j1 (H0 I.i0))
        (F1 : FrameLiftTriangle j2 j1 (H0 I.i1))
        (B0 : BaseLiftTriangle j2 j1 (H0 I.i0))
        (B1 : BaseLiftTriangle j2 j1 (H0 I.i1)),
      (∀ p, B0.tau1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (F0.f1.toFun p)) →
      (∀ p, B0.tau2 (proj P.toRightGSet p) = inducedToBase (compHom ψ φ) E2.toRightGSet (F0.f2.toFun p)) →
      (∀ p, B1.tau1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (F1.f1.toFun p)) →
      (∀ p, B1.tau2 (proj P.toRightGSet p) = inducedToBase (compHom ψ φ) E2.toRightGSet (F1.f2.toFun p)) →
      ∃ (toBaseH : FrameHomotopyTriangle I j2 j1 H0 F0 F1 → BaseHomotopyTriangle I j2 j1 H0 B0 B1)
        (toFrameH : BaseHomotopyTriangle I j2 j1 H0 B0 B1 → FrameHomotopyTriangle I j2 j1 H0 F0 F1),
        (∀ F, toFrameH (toBaseH F) = F) ∧
        (∀ B, toBaseH (toFrameH B) = B) ∧
        (∀ F p t, (toBaseH F).H1 (proj P.toRightGSet p) t =
          inducedToBase φ E1.toRightGSet ((F.L1 t).toFun p)) ∧
        (∀ F p t, (toBaseH F).H2 (proj P.toRightGSet p) t =
          inducedToBase (compHom ψ φ) E2.toRightGSet ((F.L2 t).toFun p))) ∧
    (∃ (G1 G0 : GroupData) (φ : GroupHomData G1 G0)
        (E1 : PrincipalBundle G1) (E0 : PrincipalBundle G0) (P : PrincipalBundle G0)
        (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
        (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
        (f1_raw : P.Carrier → InducedCarrier φ E1.toRightGSet),
      (∃ g : G0.Carrier, g ≠ G0.one) ∧
      (∀ p, inducedToTotal j1 (f1_raw p) = f0.toFun p) ∧
      ¬ (∃ τ1 : BaseSpace P.toRightGSet → BaseSpace E1.toRightGSet,
          ∀ p, τ1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (f1_raw p))) := by
  sorry

end OMA.S_mo_485264
