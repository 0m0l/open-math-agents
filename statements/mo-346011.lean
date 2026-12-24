import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_346011

/-!
# Formalization of MathOverflow 346011: Coarsifying persistence modules

We formalize the generalized (f, g)-interleaving theory for persistence modules
indexed over Nat, including:
1. Monotone super-identity shift maps O_I^+, shifted modules V[f], natural
   shift morphisms, (f, g)-interleavings, their composition, and the canonical
   two-sided inverse isomorphism on colimits at infinity V_infty ~= W_infty.
2. Sublevel-set coarse interleaving stability for functions f, g : X -> Nat
   related by upper control functions rho, theta in O_I^+.
3. Coarse-equivalence and (A, B)-quasi-isometry stability for Vietoris-Rips
   pi_0 persistence modules of metric spaces (yielding the affine scaling bound
   d_aff(V_X, V_Y) <= d_aff(X, Y)).
4. Non-degenerate positive and negative witnesses separating coarse/affine
   interleavings from additive interleavings and showing the colimit obstruction.
-/

/-- Super-identity monotone maps f : Nat -> Nat (the monoid O_I^+). -/
structure ShiftMap where
  toFun : Nat → Nat
  mono : ∀ {s t : Nat}, s ≤ t → toFun s ≤ toFun t
  ge_id : ∀ t : Nat, t ≤ toFun t

/-- Identity shift map. -/
def ShiftMap.id : ShiftMap where
  toFun := fun t => t
  mono := fun h => h
  ge_id := fun t => Nat.le_refl t

/-- Composition of shift maps: (g.comp f)(t) = g(f(t)). -/
def ShiftMap.comp (g f : ShiftMap) : ShiftMap where
  toFun := fun t => g.toFun (f.toFun t)
  mono := fun h => g.mono (f.mono h)
  ge_id := fun t => Nat.le_trans (f.ge_id t) (g.ge_id (f.toFun t))

/-- Additive translation shift map t |-> t + delta. -/
def ShiftMap.add (delta : Nat) : ShiftMap where
  toFun := fun t => t + delta
  mono := fun h => Nat.add_le_add_right h delta
  ge_id := fun t => Nat.le_add_right t delta

/-- Affine shift map t |-> A * t + B for A >= 1. -/
def ShiftMap.affine (A B : Nat) (hA : 1 ≤ A) : ShiftMap where
  toFun := fun t => A * t + B
  mono := fun h => Nat.add_le_add_right (Nat.mul_le_mul_left A h) B
  ge_id := fun t => by
    have h1 : 1 * t ≤ A * t := Nat.mul_le_mul_right t hA
    rw [Nat.one_mul] at h1
    exact Nat.le_trans h1 (Nat.le_add_right (A * t) B)

/-- A persistence module indexed over (Nat, <=) valued in Type. -/
structure PersMod where
  obj : Nat → Type
  trans : ∀ {s t : Nat}, s ≤ t → obj s → obj t
  trans_id : ∀ (t : Nat) (x : obj t), trans (Nat.le_refl t) x = x
  trans_comp : ∀ {r s t : Nat} (h1 : r ≤ s) (h2 : s ≤ t) (x : obj r),
    trans h2 (trans h1 x) = trans (Nat.le_trans h1 h2) x

/-- Morphism of persistence modules. -/
structure PersHom (V W : PersMod) where
  app : ∀ t : Nat, V.obj t → W.obj t
  nat : ∀ {s t : Nat} (h : s ≤ t) (x : V.obj s),
    W.trans h (app s x) = app t (V.trans h x)

/-- Shifted persistence module V[f] with V[f]_t = V_{f(t)}. -/
def PersMod.shift (V : PersMod) (f : ShiftMap) : PersMod where
  obj := fun t => V.obj (f.toFun t)
  trans := fun h => V.trans (f.mono h)
  trans_id := fun t x => V.trans_id (f.toFun t) x
  trans_comp := fun h1 h2 x => V.trans_comp (f.mono h1) (f.mono h2) x

/-- Canonical natural morphism V -> V[f] induced by t <= f(t). -/
def PersMod.shiftEta (V : PersMod) (f : ShiftMap) : PersHom V (V.shift f) where
  app := fun t x => V.trans (f.ge_id t) x
  nat := fun {s t} h x => by
    change V.trans (f.mono h) (V.trans (f.ge_id s) x) = V.trans (f.ge_id t) (V.trans h x)
    rw [V.trans_comp, V.trans_comp]

/-- Action of a shift map on a persistence morphism: F[f] : V[f] -> W[f]. -/
def PersHom.shift {V W : PersMod} (F : PersHom V W) (f : ShiftMap) :
    PersHom (V.shift f) (W.shift f) where
  app := fun t => F.app (f.toFun t)
  nat := fun h x => F.nat (f.mono h) x

/-- An (f, g)-interleaving between persistence modules V and W for f, g in O_I^+. -/
structure Interleaving (V W : PersMod) (f g : ShiftMap) where
  toW : PersHom V (W.shift f)
  toV : PersHom W (V.shift g)
  left_tri : ∀ (t : Nat) (x : V.obj t),
    toV.app (f.toFun t) (toW.app t x) = V.trans (ShiftMap.comp g f |>.ge_id t) x
  right_tri : ∀ (t : Nat) (y : W.obj t),
    toW.app (g.toFun t) (toV.app t y) = W.trans (ShiftMap.comp f g |>.ge_id t) y

/-- Equivalence relation defining the colimit at infinity V_infty = colim_t V_t. -/
def ColimRel (V : PersMod) (p q : Σ t : Nat, V.obj t) : Prop :=
  ∃ (u : Nat) (hp : p.1 ≤ u) (hq : q.1 ≤ u), V.trans hp p.2 = V.trans hq q.2

/-- Setoid for the colimit at infinity V_infty. -/
def colimSetoid (V : PersMod) : Setoid (Σ t : Nat, V.obj t) where
  r := ColimRel V
  iseqv := {
    refl := fun p => ⟨p.1, Nat.le_refl p.1, Nat.le_refl p.1, rfl⟩
    symm := fun ⟨u, hp, hq, heq⟩ => ⟨u, hq, hp, heq.symm⟩
    trans := fun {p q r} ⟨u1, hp1, hq1, he1⟩ ⟨u2, hq2, hr2, he2⟩ =>
      ⟨Nat.max u1 u2,
       Nat.le_trans hp1 (Nat.le_max_left u1 u2),
       Nat.le_trans hr2 (Nat.le_max_right u1 u2),
       by
         have h1 := congrArg (V.trans (Nat.le_max_left u1 u2)) he1
         have h2 := congrArg (V.trans (Nat.le_max_right u1 u2)) he2
         rw [V.trans_comp, V.trans_comp] at h1
         rw [V.trans_comp, V.trans_comp] at h2
         exact h1.trans h2⟩
  }

/-- Colimit at infinity V_infty = colim_{t in Nat} V_t. -/
def ColimInfty (V : PersMod) : Type := Quotient (colimSetoid V)

/-- Canonical map on colimits V_infty -> W_infty induced by F : V -> W[f]. -/
def colimMapOfShift {V W : PersMod} {f : ShiftMap} (F : PersHom V (W.shift f)) :
    ColimInfty V → ColimInfty W :=
  Quotient.lift (fun p => Quotient.mk (colimSetoid W) ⟨f.toFun p.1, F.app p.1 p.2⟩)
    (fun p q ⟨u, hp, hq, heq⟩ => by
      apply Quotient.sound
      refine ⟨f.toFun u, f.mono hp, f.mono hq, ?_⟩
      change (W.shift f).trans hp (F.app p.1 p.2) = (W.shift f).trans hq (F.app q.1 q.2)
      rw [F.nat hp p.2, F.nat hq q.2, heq])

/-- Sublevel-set persistence module S(f)_t = { x : X // f x <= t }. -/
def sublevelPersMod (X : Type) (f : X → Nat) : PersMod where
  obj := fun t => { x : X // f x ≤ t }
  trans := fun h x => ⟨x.1, Nat.le_trans x.2 h⟩
  trans_id := fun _ _ => rfl
  trans_comp := fun _ _ _ => rfl

/-- Constant persistence module with fiber A at every scale. -/
def constPersMod (A : Type) : PersMod where
  obj := fun _ => A
  trans := fun _ x => x
  trans_id := fun _ _ => rfl
  trans_comp := fun _ _ _ => rfl

/-- A metric space with Nat-valued distances. -/
structure NatMetricSpace where
  Carrier : Type
  dist : Carrier → Carrier → Nat
  dist_self : ∀ x : Carrier, dist x x = 0
  dist_symm : ∀ x y : Carrier, dist x y = dist y x
  dist_triangle : ∀ x y z : Carrier, dist x z ≤ dist x y + dist y z

/-- Connectedness relation in the Vietoris-Rips complex at scale t:
    transitive closure of dist x y <= t. -/
inductive VRRel (X : NatMetricSpace) (t : Nat) : X.Carrier → X.Carrier → Prop
  | refl (x : X.Carrier) : VRRel X t x x
  | step {x y z : X.Carrier} : X.dist x y ≤ t → VRRel X t y z → VRRel X t x z

/-- Equivalence relation for pi_0(VR_t(X)). -/
def vrSetoid (X : NatMetricSpace) (t : Nat) : Setoid X.Carrier where
  r := VRRel X t
  iseqv := {
    refl := VRRel.refl
    symm := by
      have htrans : ∀ {a b c : X.Carrier}, VRRel X t a b → VRRel X t b c → VRRel X t a c := by
        intro a b c hab hbc
        induction hab with
        | refl _ => exact hbc
        | step hd _ ih => exact VRRel.step hd (ih hbc)
      intro x y hxy
      induction hxy with
      | refl _ => exact VRRel.refl _
      | step hd _ ih =>
        rw [X.dist_symm] at hd
        exact htrans ih (VRRel.step hd (VRRel.refl _))
    trans := by
      intro a b c hab hbc
      induction hab with
      | refl _ => exact hbc
      | step hd _ ih => exact VRRel.step hd (ih hbc)
  }

/-- Vietoris-Rips pi_0 persistence module of a metric space X. -/
def vrPi0 (X : NatMetricSpace) : PersMod where
  obj := fun t => Quotient (vrSetoid X t)
  trans := fun {s t} h =>
    Quotient.lift (fun x => Quotient.mk (vrSetoid X t) x) (fun x y hxy => by
      apply Quotient.sound
      induction hxy with
      | refl a => exact VRRel.refl a
      | step hd _ ih => exact VRRel.step (Nat.le_trans hd h) ih)
  trans_id := fun t q => Quotient.inductionOn q (fun _ => rfl)
  trans_comp := fun _ _ q => Quotient.inductionOn q (fun _ => rfl)

/-- Coarse equivalence between metric spaces with upper control functions
    rho, theta in O_I^+ and closeness constant c : Nat. -/
structure CoarseEquiv (X Y : NatMetricSpace) (rho theta : ShiftMap) (c : Nat) where
  toY : X.Carrier → Y.Carrier
  toX : Y.Carrier → X.Carrier
  ctrlY : ∀ x1 x2 : X.Carrier, Y.dist (toY x1) (toY x2) ≤ rho.toFun (X.dist x1 x2)
  ctrlX : ∀ y1 y2 : Y.Carrier, X.dist (toX y1) (toX y2) ≤ theta.toFun (Y.dist y1 y2)
  closeX : ∀ x : X.Carrier, X.dist (toX (toY x)) x ≤ c
  closeY : ∀ y : Y.Carrier, Y.dist (toY (toX y)) y ≤ c

/-- An (A, B)-quasi-isometry is a coarse equivalence with affine control t |-> A*t + B. -/
def QuasiIsometry (X Y : NatMetricSpace) (A B c : Nat) (hA : 1 ≤ A) : Type :=
  CoarseEquiv X Y (ShiftMap.affine A B hA) (ShiftMap.affine A B hA) c

/-- Main theorem of MathOverflow 346011 (Coarsifying persistence modules):
    (1) Composition of generalized interleavings and canonical two-sided
        inverse isomorphism on colimits at infinity V_infty ~= W_infty.
    (2) Sublevel-set (rho, theta)-interleaving stability.
    (3) Coarse-equivalence stability for Vietoris-Rips pi_0 persistence modules
        and its affine quasi-isometry specialization (preserving the exact
        linear scaling factor A, i.e., d_aff(V_X, V_Y) <= d_aff(X, Y)).
    (4) Non-degenerate positive and negative witnesses:
        (a) a family of metric spaces (X_n, Y_n) that are uniformly
            (2, 0)-quasi-isometric (hence uniformly (2*t, 2*t)-interleaved),
            yet for every additive shift delta there exists n whose persistence
            modules are NOT (t + delta, t + delta)-interleaved;
        (b) a pair of persistence modules with non-isomorphic colimits at
            infinity that admit NO (f, g)-interleaving for any f, g in O_I^+. -/
theorem main :
    -- (1a) Composition of generalized interleavings
    (∀ (V W U : PersMod) (f1 g1 f2 g2 : ShiftMap),
      Nonempty (Interleaving V W f1 g1) →
      Nonempty (Interleaving W U f2 g2) →
      Nonempty (Interleaving V U (f2.comp f1) (g1.comp g2))) ∧
    -- (1b) Canonical two-sided inverse isomorphism on colimits at infinity
    (∀ (V W : PersMod) (f g : ShiftMap) (I : Interleaving V W f g),
      (∀ x : ColimInfty V, colimMapOfShift I.toV (colimMapOfShift I.toW x) = x) ∧
      (∀ y : ColimInfty W, colimMapOfShift I.toW (colimMapOfShift I.toV y) = y)) ∧
    -- (2) Sublevel-set coarse interleaving stability
    (∀ (X : Type) (f g : X → Nat) (rho theta : ShiftMap),
      (∀ x : X, f x ≤ rho.toFun (g x)) →
      (∀ x : X, g x ≤ theta.toFun (f x)) →
      Nonempty (Interleaving (sublevelPersMod X f) (sublevelPersMod X g) theta rho)) ∧
    -- (3a) Coarse-equivalence stability for Vietoris-Rips pi_0 persistence
    (∀ (X Y : NatMetricSpace) (rho theta : ShiftMap) (c : Nat),
      Nonempty (CoarseEquiv X Y rho theta c) →
      Nonempty (Interleaving (vrPi0 X) (vrPi0 Y)
        (ShiftMap.comp (ShiftMap.add c) rho)
        (ShiftMap.comp (ShiftMap.add c) theta))) ∧
    -- (3b) Quasi-isometry affine scaling stability (d_aff(V_X, V_Y) <= d_aff(X, Y))
    (∀ (X Y : NatMetricSpace) (A B c : Nat) (hA : 1 ≤ A),
      Nonempty (QuasiIsometry X Y A B c hA) →
      Nonempty (Interleaving (vrPi0 X) (vrPi0 Y)
        (ShiftMap.affine A (B + c) hA)
        (ShiftMap.affine A (B + c) hA))) ∧
    -- (4a) Positive witness: uniform (2, 0)-quasi-isometric family (X_n, Y_n)
    --      separating coarse/affine interleaving from every additive shift delta
    (∃ (X Y : Nat → NatMetricSpace),
      (∀ n : Nat, Nonempty (QuasiIsometry (X n) (Y n) 2 0 0 (by decide))) ∧
      (∀ n : Nat, Nonempty (Interleaving (vrPi0 (X n)) (vrPi0 (Y n))
        (ShiftMap.affine 2 0 (by decide)) (ShiftMap.affine 2 0 (by decide)))) ∧
      (∀ delta : Nat, ∃ n : Nat,
        ¬ Nonempty (Interleaving (vrPi0 (X n)) (vrPi0 (Y n))
          (ShiftMap.add delta) (ShiftMap.add delta)))) ∧
    -- (4b) Negative witness: persistence modules not (f, g)-interleaved for ANY f, g in O_I^+
    (∃ (V1 V2 : PersMod),
      Nonempty (V1.obj 0) ∧ Nonempty (V2.obj 0) ∧
      (∀ f g : ShiftMap, ¬ Nonempty (Interleaving V1 V2 f g))) := by
  sorry

end OMA.S_mo_346011
