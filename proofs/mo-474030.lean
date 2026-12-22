import OMAStatements.S_mo_474030

/-!
# Proof of MathOverflow 474030: Tannaka Reconstruction for Homotopy Types
-/

namespace OMA.S_mo_474030

/-! ## 1. Part 1: Group Tannaka Reconstruction (`Aut(omega) ≅ G`) -/

private theorem fiberAut_ext {G : Grp} {η θ : FiberAut G}
    (h : ∀ (A : GAction G) (a : A.Carrier), η.app A a = θ.app A a) : η = θ := by
  have hApp : η.app = θ.app := by
    funext A a
    exact h A a
  have hInv : η.inv = θ.inv := by
    funext A b
    have h1 : θ.app A (η.inv A b) = b := by
      rw [← h A (η.inv A b), η.right_inv]
    have h2 := congrArg (θ.inv A) h1
    rw [θ.left_inv] at h2
    exact h2
  rcases η with ⟨ea, ei, _, _, _⟩
  rcases θ with ⟨ta, ti, _, _, _⟩
  dsimp only at hApp hInv
  subst hApp
  subst hInv
  rfl

private def regAction (G : Grp) : GAction G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.one_mul
  act_mul := G.mul_assoc

private def orbitHom {G : Grp} (A : GAction G) (a : A.Carrier) :
    GActionHom (regAction G) A where
  toFun := fun h => A.act h a
  map_act := fun g h => A.act_mul g h a

private def tannakaInv (G : Grp) (η : FiberAut G) : G.Carrier :=
  η.app (regAction G) G.one

private theorem tannaka_group_iso (G : Grp) :
    ∃ (inv : FiberAut G → G.Carrier),
      (tannakaHom G G.one = fiberAutId G) ∧
      (∀ g h : G.Carrier,
        tannakaHom G (G.mul g h) = fiberAutComp (tannakaHom G g) (tannakaHom G h)) ∧
      (∀ g : G.Carrier, inv (tannakaHom G g) = g) ∧
      (∀ η : FiberAut G, tannakaHom G (inv η) = η) := by
  refine ⟨tannakaInv G, ?_, ?_, ?_, ?_⟩
  · apply fiberAut_ext
    intro A a
    exact A.act_one a
  · intro g h
    apply fiberAut_ext
    intro A a
    exact A.act_mul g h a
  · intro g
    exact G.mul_one g
  · intro η
    apply fiberAut_ext
    intro A a
    have hnat := η.nat (orbitHom A a) G.one
    change A.act (η.app (regAction G) G.one) a = η.app A a
    have h1 : (orbitHom A a).toFun G.one = a := A.act_one a
    rw [h1] at hnat
    exact hnat

/-! ## 2. Part 2: General Groupoid Yoneda-Tannaka Reconstruction -/

private theorem fiberNatIso_ext {X : Groupoid} {x y : X.Obj} {η θ : FiberNatIso X x y}
    (h : ∀ (F : LocalSys X) (a : F.obj x), η.app F a = θ.app F a) : η = θ := by
  have hApp : η.app = θ.app := by
    funext F a
    exact h F a
  have hInv : η.inv = θ.inv := by
    funext F b
    have h1 : θ.app F (η.inv F b) = b := by
      rw [← h F (η.inv F b), η.right_inv]
    have h2 := congrArg (θ.inv F) h1
    rw [θ.left_inv] at h2
    exact h2
  rcases η with ⟨ea, ei, _, _, _⟩
  rcases θ with ⟨ta, ti, _, _, _⟩
  dsimp only at hApp hInv
  subst hApp
  subst hInv
  rfl

private def repLocalSys (X : Groupoid) (x : X.Obj) : LocalSys X where
  obj := fun z => X.Hom x z
  map := fun f h => X.comp f h
  map_id := fun _ h => X.id_comp h
  map_comp := fun g f h => X.comp_assoc g f h

private def yonedaLocalSysHom (X : Groupoid) (F : LocalSys X) (x : X.Obj) (a : F.obj x) :
    LocalSysHom (repLocalSys X x) F where
  app := fun _ h => F.map h a
  nat := fun f h => F.map_comp f h a

private def parallelTransportInv (X : Groupoid) (x y : X.Obj) (η : FiberNatIso X x y) :
    X.Hom x y :=
  η.app (repLocalSys X x) (X.id x)

private theorem tannaka_groupoid_iso (X : Groupoid) :
    (∀ x : X.Obj, parallelTransport X (X.id x) = fiberNatIsoId X x) ∧
    (∀ (x y z : X.Obj) (g : X.Hom y z) (f : X.Hom x y),
      parallelTransport X (X.comp g f) =
        fiberNatIsoComp X (parallelTransport X g) (parallelTransport X f)) ∧
    (∀ x y : X.Obj,
      ∃ (inv : FiberNatIso X x y → X.Hom x y),
        (∀ γ : X.Hom x y, inv (parallelTransport X γ) = γ) ∧
        (∀ η : FiberNatIso X x y, parallelTransport X (inv η) = η)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply fiberNatIso_ext
    intro F a
    exact F.map_id x a
  · intro x y z g f
    apply fiberNatIso_ext
    intro F a
    exact F.map_comp g f a
  · intro x y
    refine ⟨parallelTransportInv X x y, ?_, ?_⟩
    · intro γ
      exact X.comp_id γ
    · intro η
      apply fiberNatIso_ext
      intro F a
      have hnat := η.nat (yonedaLocalSysHom X F x a) (X.id x)
      change F.map (η.app (repLocalSys X x) (X.id x)) a = η.app F a
      have h1 : (yonedaLocalSysHom X F x a).app x (X.id x) = a := F.map_id x a
      rw [h1] at hnat
      exact hnat

/-! ## 3. Part 3: Linear Representations and Monoidal Necessity -/

private theorem ab_add_cancel_left (A : AbGrp) (a b c : A.Carrier)
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg a) a, A.add_neg,
      A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_unique (A : AbGrp) (a b : A.Carrier)
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_cancel_left A a
  rw [h, A.add_neg]

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique
  rw [A.add_assoc, A.add_comm b, A.add_assoc, A.add_comm (A.neg b) b, A.add_neg, A.add_zero, A.add_neg]

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  symm
  apply ab_neg_unique
  rw [A.add_comm, A.add_neg]

private theorem linRepHom_zero {G : Grp} {V W : LinRep G} (f : LinRepHom V W) :
    f.toFun V.ab.zero = W.ab.zero := by
  apply ab_add_cancel_left W.ab (f.toFun V.ab.zero)
  rw [← f.map_add, V.ab.zero_add, W.ab.add_zero]

private theorem linRepHom_neg {G : Grp} {V W : LinRep G} (f : LinRepHom V W) (a : V.ab.Carrier) :
    f.toFun (V.ab.neg a) = W.ab.neg (f.toFun a) := by
  apply ab_neg_unique
  rw [← f.map_add, V.ab.add_neg, linRepHom_zero f]

private def linFiberId : LinFiberAut trivGrp where
  app := fun _ a => a
  inv := fun _ a => a
  map_add := fun _ _ _ => rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun _ _ => rfl

private def linFiberNeg : LinFiberAut trivGrp where
  app := fun V a => V.ab.neg a
  inv := fun V a => V.ab.neg a
  map_add := fun V a b => ab_neg_add V.ab a b
  left_inv := fun V a => ab_neg_neg V.ab a
  right_inv := fun V a => ab_neg_neg V.ab a
  nat := fun f a => linRepHom_neg f a

private theorem linFiber_two_distinct : ∃ η₁ η₂ : LinFiberAut trivGrp, η₁ ≠ η₂ := by
  refine ⟨linFiberId, linFiberNeg, ?_⟩
  intro h
  have h1 : linFiberId.app intUnitRep (1 : Int) = linFiberNeg.app intUnitRep (1 : Int) := by
    rw [h]
  change (1 : Int) = (-1 : Int) at h1
  cases h1

private theorem linFiber_unit_forces_id (η : LinFiberAut trivGrp)
    (h1 : η.app intUnitRep (1 : Int) = (1 : Int)) :
    ∀ n : Int, η.app intUnitRep n = n := by
  have h0 : η.app intUnitRep intUnitRep.ab.zero = intUnitRep.ab.zero := by
    apply ab_add_cancel_left intUnitRep.ab (η.app intUnitRep intUnitRep.ab.zero)
    rw [← η.map_add intUnitRep intUnitRep.ab.zero intUnitRep.ab.zero,
        intUnitRep.ab.zero_add, intUnitRep.ab.add_zero]
  have hNat : ∀ k : Nat, η.app intUnitRep (Int.ofNat k) = Int.ofNat k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
        have hstep : Int.ofNat (k + 1) = Int.add (Int.ofNat k) (1 : Int) := rfl
        rw [hstep]
        have hadd := η.map_add intUnitRep (Int.ofNat k) (1 : Int)
        change η.app intUnitRep (Int.add (Int.ofNat k) (1 : Int)) =
          Int.add (η.app intUnitRep (Int.ofNat k)) (η.app intUnitRep (1 : Int)) at hadd
        rw [hadd, ih, h1]
  have hNeg : ∀ a : intUnitRep.ab.Carrier,
      η.app intUnitRep (intUnitRep.ab.neg a) = intUnitRep.ab.neg (η.app intUnitRep a) := by
    intro a
    apply ab_neg_unique intUnitRep.ab (η.app intUnitRep a)
    rw [← η.map_add intUnitRep a (intUnitRep.ab.neg a), intUnitRep.ab.add_neg, h0]
  intro n
  cases n with
  | ofNat k => exact hNat k
  | negSucc k =>
      exact (hNeg (Int.ofNat (k + 1))).trans (congrArg Int.neg (hNat (k + 1)))

/-! ## 4. Part 4: Higher-Homotopy Obstruction (`K(Z/2, 2)` vs `pt2`) and 2-Local-System Detection -/

private def localSys2K2ToPt (F : LocalSys2 k2Z2) : LocalSys2 pt2 where
  obj := F.obj
  map1 := F.map1
  map1_id := F.map1_id
  map1_comp := F.map1_comp
  map2_eq := fun _ _ => rfl

private def localSys2PtToK2 (G : LocalSys2 pt2) : LocalSys2 k2Z2 where
  obj := G.obj
  map1 := G.map1
  map1_id := G.map1_id
  map1_comp := G.map1_comp
  map2_eq := fun _ _ => rfl

private theorem localSys2_cannot_distinguish_k2Z2 :
    ∃ (toPt : LocalSys2 k2Z2 → LocalSys2 pt2) (fromPt : LocalSys2 pt2 → LocalSys2 k2Z2),
      (∀ F, fromPt (toPt F) = F) ∧ (∀ G, toPt (fromPt G) = G) := by
  refine ⟨localSys2K2ToPt, localSys2PtToK2, ?_, ?_⟩
  · intro F
    cases F
    rfl
  · intro G
    cases G
    rfl

private def bz2Groupoid : Groupoid where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun b a => xor b a
  inv := fun a => a
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  comp_assoc := fun c b a => by cases c <;> cases b <;> cases a <;> rfl
  inv_comp := fun a => by cases a <;> rfl
  comp_inv := fun a => by cases a <;> rfl

private def k2Z2GrpdLocalSys : GrpdLocalSys2 k2Z2 where
  fiber := fun _ => bz2Groupoid
  map2 := fun α _ => α
  map2_id := fun _ _ => rfl
  map2_vcomp := fun _ _ _ _ => rfl

private theorem grpdLocalSys2_detects_k2Z2 :
    ∃ (α β : k2Z2.Hom2 (k2Z2.id1 ()) (k2Z2.id1 ())) (L : GrpdLocalSys2 k2Z2)
      (u : (L.fiber ()).Obj),
      α ≠ β ∧ L.map2 α u ≠ L.map2 β u := by
  refine ⟨false, true, k2Z2GrpdLocalSys, (), ?_, ?_⟩
  · intro h
    cases h
  · intro h
    cases h

end OMA.S_mo_474030

theorem OMA.solution : type_of% @OMA.S_mo_474030.main :=
  ⟨OMA.S_mo_474030.tannaka_group_iso,
   OMA.S_mo_474030.tannaka_groupoid_iso,
   ⟨OMA.S_mo_474030.linFiber_two_distinct,
    OMA.S_mo_474030.linFiber_unit_forces_id⟩,
   ⟨OMA.S_mo_474030.localSys2_cannot_distinguish_k2Z2,
    OMA.S_mo_474030.grpdLocalSys2_detects_k2Z2⟩⟩
