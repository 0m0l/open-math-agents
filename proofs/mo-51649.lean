import OMAStatements.S_mo_51649

open OMA.S_mo_51649

namespace OMA_mo_51649

-- ============================================================================
-- Section 0: Groupoid & AbGroup Helpers
-- ============================================================================

private lemma grpd_pi0_eq_iff {G : Grpd} {x y : G.Obj} :
    (Quot.mk (fun a b : G.Obj => Nonempty (G.Hom a b)) x : Pi0 G) =
    Quot.mk (fun a b : G.Obj => Nonempty (G.Hom a b)) y ↔ Nonempty (G.Hom x y) := by
  constructor
  · intro h
    let s : Setoid G.Obj := {
      r := fun a b => Nonempty (G.Hom a b)
      iseqv := {
        refl := fun a => ⟨G.id a⟩
        symm := fun ⟨f⟩ => ⟨G.inv f⟩
        trans := fun ⟨f⟩ ⟨g⟩ => ⟨G.comp g f⟩
      }
    }
    exact Quotient.exact (s := s) (show Quotient.mk s x = Quotient.mk s y from h)
  · intro h; exact Quot.sound h

private lemma grpd_fun_ext {G H : Grpd} {F1 F2 : GrpdFun G H}
    (hobj : F1.obj = F2.obj)
    (hmap : ∀ {x y : G.Obj} (f : G.Hom x y),
      HEq (F1.map f) (F2.map f)) : F1 = F2 := by
  cases F1; cases F2
  cases hobj
  have hm : ∀ (x y : G.Obj) (f : G.Hom x y), _ = _ := fun x y f => eq_of_heq (hmap f)
  have hm' : _ = _ := funext fun x => funext fun y => funext fun f => hm x y f
  cases hm'
  rfl

private lemma grpd_prestack_mor_ext {C : SmallCat} {X Y : GrpdPrestack C}
    {F1 F2 : GrpdPrestackMor X Y} (h : ∀ U, F1.app U = F2.app U) : F1 = F2 := by
  cases F1; cases F2
  have ha : _ = _ := funext h
  cases ha
  rfl

private lemma ab_add_zero (A : AbGroup) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private lemma ab_neg_neg (A : AbGroup) (x : A.G) : A.neg (A.neg x) = x := by
  calc A.neg (A.neg x)
      = A.add A.zero (A.neg (A.neg x)) := (A.zero_add _).symm
    _ = A.add (A.add x (A.neg x)) (A.neg (A.neg x)) := by rw [ab_add_right_neg]
    _ = A.add x (A.add (A.neg x) (A.neg (A.neg x))) := A.add_assoc _ _ _
    _ = A.add x A.zero := by rw [ab_add_right_neg]
    _ = x := ab_add_zero A x

private lemma ab_neg_add (A : AbGroup) (x y : A.G) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
        A.add_left_neg, ab_add_zero, A.add_left_neg]
  calc A.neg (A.add x y)
      = A.add A.zero (A.neg (A.add x y)) := (A.zero_add _).symm
    _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by rw [hsum]
    _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) := A.add_assoc _ _ _
    _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by rw [ab_add_right_neg]
    _ = A.add (A.neg x) (A.neg y) := ab_add_zero A _

private lemma ab_hom_neg {A B : AbGroup} (h : AbHom A B) (x : A.G) :
    h.toFun (A.neg x) = B.neg (h.toFun x) := by
  have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
    rw [← h.map_add, A.add_left_neg, h.map_zero]
  calc h.toFun (A.neg x)
      = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by rw [B.add_left_neg]
    _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
    _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by rw [B.add_comm (h.toFun x)]
    _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
    _ = B.neg (h.toFun x) := ab_add_zero B _

private lemma homology_eq_iff {C : ChainCpx} {n : Nat} {a b : Cycle C n} :
    (Quot.mk _ a : Homology C n) = Quot.mk _ b ↔
      ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = (C.obj n).add a.1 ((C.obj n).neg b.1) := by
  constructor
  · intro h
    let s : Setoid (Cycle C n) := {
      r := fun x y => ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = (C.obj n).add x.1 ((C.obj n).neg y.1)
      iseqv := {
        refl := fun x => ⟨(C.obj (n + 1)).zero, by rw [(C.d n).map_zero, ab_add_right_neg]⟩
        symm := fun {x y} ⟨z, hz⟩ => ⟨(C.obj (n + 1)).neg z, by
          rw [ab_hom_neg, hz, ab_neg_add, ab_neg_neg, (C.obj n).add_comm]⟩
        trans := fun {x y z} ⟨w1, hw1⟩ ⟨w2, hw2⟩ => ⟨(C.obj (n + 1)).add w1 w2, by
          rw [(C.d n).map_add, hw1, hw2, (C.obj n).add_assoc,
              ← (C.obj n).add_assoc ((C.obj n).neg y.1) y.1, (C.obj n).add_left_neg, (C.obj n).zero_add]⟩
      }
    }
    exact Quotient.exact (s := s) (show Quotient.mk s a = Quotient.mk s b from h)
  · intro h; exact Quot.sound h

private def zeroCycle (C : ChainCpx) (n : Nat) : Cycle C n :=
  ⟨(C.obj n).zero, by
    cases n with
    | zero => trivial
    | succ m => exact (C.d m).map_zero⟩

-- ============================================================================
-- Section 1: Part (1) — Image Factorization & Pullback Stability on Groupoids
-- ============================================================================

private def fullSubGrpd (G : Grpd) (P : G.Obj → Prop) : Grpd where
  Obj := { y : G.Obj // P y }
  Hom := fun a b => G.Hom a.1 b.1
  id := fun a => G.id a.1
  comp := fun g f => G.comp g f
  inv := fun f => G.inv f
  id_comp := fun f => G.id_comp f
  comp_id := fun f => G.comp_id f
  assoc := fun h g f => G.assoc h g f
  inv_comp := fun f => G.inv_comp f
  comp_inv := fun f => G.comp_inv f

private def imagePrestack {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) :
    GrpdPrestack C where
  sec := fun U => fullSubGrpd (Y.sec U) (fun y => ∃ x : (X.sec U).Obj, Nonempty ((Y.sec U).Hom ((F.app U).obj x) y))
  res := fun {U V} f => {
    obj := fun y => ⟨(Y.res f).obj y.1, by
      rcases y.2 with ⟨x, ⟨h⟩⟩
      refine ⟨(X.res f).obj x, ⟨?_⟩⟩
      have hnat : ((F.app U).comp (X.res f)).obj x = ((Y.res f).comp (F.app V)).obj x :=
        congrArg (fun φ : GrpdFun (X.sec V) (Y.sec U) => φ.obj x) (F.nat f)
      exact hnat.symm ▸ (Y.res f).map h⟩
    map := fun h => (Y.res f).map h
    map_id := fun _ => (Y.res f).map_id _
    map_comp := fun g h => (Y.res f).map_comp g h
  }
  res_id := fun U => by
    apply grpd_fun_ext
    · funext y
      apply Subtype.ext
      exact congrArg (fun φ : GrpdFun (Y.sec U) (Y.sec U) => φ.obj y.1) (Y.res_id U)
    · intro a b h
      have hrid := Y.res_id U
      have hcast : ∀ (φ : GrpdFun (Y.sec U) (Y.sec U)) (hφ : φ = GrpdFun.id (Y.sec U)),
          HEq (φ.map h) h := fun φ hφ => by cases hφ; exact HEq.rfl
      exact hcast (Y.res (C.id U)) hrid
  res_comp := fun {U V W} g f => by
    apply grpd_fun_ext
    · funext y
      apply Subtype.ext
      exact congrArg (fun φ : GrpdFun (Y.sec W) (Y.sec U) => φ.obj y.1) (Y.res_comp g f)
    · intro a b h
      have hrc := Y.res_comp g f
      have hcast : ∀ (φ ψ : GrpdFun (Y.sec W) (Y.sec U)) (hφ : φ = ψ),
          HEq (φ.map h) (ψ.map h) := fun φ ψ hφ => by cases hφ; exact HEq.rfl
      exact hcast (Y.res (C.comp g f)) ((Y.res f).comp (Y.res g)) hrc

private lemma part1_twoFiber_negOneTrunc {G H K : Grpd} (F : GrpdFun G K) (J : GrpdFun H K)
    (hF : IsGrpdNegOneTrunc F) : IsGrpdNegOneTrunc (twoFiberProj2 F J) := by
  constructor
  · intro q1 q2 heq
    induction q1 using Quot.ind with
    | _ p1 =>
    induction q2 using Quot.ind with
    | _ p2 =>
    rcases grpd_pi0_eq_iff.mp heq with ⟨β⟩
    -- K.comp (J.map β) p1.iso : F.obj p1.fst → J.obj p2.snd
    -- K.comp (K.inv p2.iso) (K.comp (J.map β) p1.iso) : F.obj p1.fst → F.obj p2.fst
    have hFiso : Nonempty (K.Hom (F.obj p1.fst) (F.obj p2.fst)) :=
      ⟨K.comp (K.inv p2.iso) (K.comp (J.map β) p1.iso)⟩
    have hGiso : Nonempty (G.Hom p1.fst p2.fst) :=
      grpd_pi0_eq_iff.mp (hF.1 (grpd_pi0_eq_iff.mpr hFiso))
    rcases hGiso with ⟨α0⟩
    -- Twist α0 by a loop in Aut_G(p1.fst) so that F.map α = K.comp (K.inv p2.iso) (K.comp (J.map β) p1.iso)
    let γ : K.Hom (F.obj p1.fst) (F.obj p1.fst) :=
      K.comp (F.map (G.inv α0)) (K.comp (K.inv p2.iso) (K.comp (J.map β) p1.iso))
    rcases (hF.2 p1.fst).2 γ with ⟨δ, hδ⟩
    let α : G.Hom p1.fst p2.fst := G.comp α0 δ
    apply grpd_pi0_eq_iff.mpr
    refine ⟨{ fst := α, snd := β, comm := ?_ }⟩
    have hFα : F.map α = K.comp (K.inv p2.iso) (K.comp (J.map β) p1.iso) := by
      dsimp only [α]
      dsimp only [pi1Map] at hδ
      rw [F.map_comp, hδ]
      dsimp only [γ]
      rw [← K.assoc, ← F.map_comp, G.comp_inv, F.map_id, K.id_comp]
    rw [hFα, ← K.assoc, K.comp_inv, K.id_comp]
    rfl
  · intro p
    constructor
    · intro m1 m2 heq
      cases m1 with | mk f1 s1 c1 =>
      cases m2 with | mk f2 s2 c2 =>
      dsimp only [pi1Map, twoFiberProj2] at heq
      subst heq
      have hF_eq : F.map f1 = F.map f2 := by
        have h1 : K.comp p.iso (F.map f1) = K.comp p.iso (F.map f2) := c1.symm.trans c2
        have h2 := congrArg (K.comp (K.inv p.iso)) h1
        rw [← K.assoc, ← K.assoc, K.inv_comp, K.id_comp, K.id_comp] at h2
        exact h2
      have hf : f1 = f2 := (hF.2 p.fst).1 hF_eq
      subst hf
      rfl
    · intro β
      let γ : K.Hom (F.obj p.fst) (F.obj p.fst) := K.comp (K.inv p.iso) (K.comp (J.map β) p.iso)
      rcases (hF.2 p.fst).2 γ with ⟨α, hα⟩
      refine ⟨{ fst := α, snd := β, comm := ?_ }, rfl⟩
      dsimp only [pi1Map] at hα
      rw [hα]
      dsimp only [γ]
      rw [← K.assoc, K.comp_inv, K.id_comp]
      rfl

private lemma part1 (C : SmallCat) (X Y : GrpdPrestack C) (F : GrpdPrestackMor X Y) :
    (∃ (I : GrpdPrestack C) (E : GrpdPrestackMor X I) (M : GrpdPrestackMor I Y),
      IsPrestackZeroConn E ∧ IsPrestackNegOneTrunc M ∧ M.comp E = F) ∧
    (IsPrestackZeroConn F ∧ IsPrestackNegOneTrunc F ↔ IsPrestackEquiv F) ∧
    (IsPrestackNegOneTrunc F → ∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
      IsGrpdNegOneTrunc (twoFiberProj2 (F.app U) (J.app U))) := by
  refine ⟨?_, ?_, fun hF Z J U => part1_twoFiber_negOneTrunc (F.app U) (J.app U) (hF U)⟩
  · let I := imagePrestack F
    let E : GrpdPrestackMor X I := {
      app := fun U => {
        obj := fun x => ⟨(F.app U).obj x, ⟨x, ⟨(Y.sec U).id ((F.app U).obj x)⟩⟩⟩
        map := fun h => (F.app U).map h
        map_id := fun x => (F.app U).map_id x
        map_comp := fun g h => (F.app U).map_comp g h
      }
      nat := fun {U V} f => by
        apply grpd_fun_ext
        · funext x
          apply Subtype.ext
          exact congrArg (fun φ : GrpdFun (X.sec V) (Y.sec U) => φ.obj x) (F.nat f)
        · intro a b h
          have hnat := F.nat f
          have hcast : ∀ (φ ψ : GrpdFun (X.sec V) (Y.sec U)) (hφ : φ = ψ),
              HEq (φ.map h) (ψ.map h) := fun φ ψ hφ => by cases hφ; exact HEq.rfl
          exact hcast ((F.app U).comp (X.res f)) ((Y.res f).comp (F.app V)) hnat
    }
    let M : GrpdPrestackMor I Y := {
      app := fun U => {
        obj := fun y => y.1
        map := fun h => h
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
      }
      nat := fun _ => rfl
    }
    refine ⟨I, E, M, ?_, ?_, ?_⟩
    · intro U q
      induction q using Quot.ind with
      | _ y =>
      rcases y.2 with ⟨x, ⟨h⟩⟩
      exact ⟨Quot.mk _ x, grpd_pi0_eq_iff.mpr ⟨h⟩⟩
    · intro U
      refine ⟨?_, fun y => ⟨fun _ _ h => h, fun h => ⟨h, rfl⟩⟩⟩
      intro q1 q2 heq
      induction q1 using Quot.ind with
      | _ y1 =>
      induction q2 using Quot.ind with
      | _ y2 =>
      exact grpd_pi0_eq_iff.mpr ((grpd_pi0_eq_iff (G := Y.sec U)).mp heq)
    · exact grpd_prestack_mor_ext fun U => rfl
  · constructor
    · rintro ⟨h0, h1⟩ U
      exact ⟨⟨(h1 U).1, h0 U⟩, (h1 U).2⟩
    · intro hEq
      exact ⟨fun U => (hEq U).1.2, fun U => ⟨(hEq U).1.1, (hEq U).2⟩⟩

-- ============================================================================
-- Section 2: Part (2) — Universal π_*-Monomorphism ↔ (-1)-Truncated
-- ============================================================================

private lemma part2 (C : SmallCat) (X Y : GrpdPrestack C) (F : GrpdPrestackMor X Y) :
    (∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
      IsGrpdPiMono (twoFiberProj2 (F.app U) (J.app U))) ↔
    IsPrestackNegOneTrunc F := by
  constructor
  · intro huniv U
    -- First, F.app U is a π_*-mono by taking Z = Y, J = id_Y
    let idY : GrpdPrestackMor Y Y := {
      app := fun V => GrpdFun.id (Y.sec V)
      nat := fun _ => rfl
    }
    have hY := huniv Y idY U
    have hpi0_inj : Function.Injective (pi0Map (F.app U)) := by
      intro q1 q2 heq
      induction q1 using Quot.ind with
      | _ x1 =>
      induction q2 using Quot.ind with
      | _ x2 =>
      rcases grpd_pi0_eq_iff.mp heq with ⟨γ⟩
      let p1 : TwoFiberObj (F.app U) (idY.app U) := ⟨x1, (F.app U).obj x1, (Y.sec U).id _⟩
      let p2 : TwoFiberObj (F.app U) (idY.app U) := ⟨x2, (F.app U).obj x2, (Y.sec U).id _⟩
      have hproj : pi0Map (twoFiberProj2 (F.app U) (idY.app U)) (Quot.mk _ p1) =
          pi0Map (twoFiberProj2 (F.app U) (idY.app U)) (Quot.mk _ p2) :=
        grpd_pi0_eq_iff.mpr ⟨γ⟩
      rcases grpd_pi0_eq_iff.mp (hY.1 hproj) with ⟨m⟩
      exact grpd_pi0_eq_iff.mpr ⟨m.fst⟩
    have hpi1_inj : ∀ x : (X.sec U).Obj, Function.Injective (pi1Map (F.app U) x) := by
      intro x f1 f2 heq
      let p : TwoFiberObj (F.app U) (idY.app U) := ⟨x, (F.app U).obj x, (Y.sec U).id _⟩
      let m1 : TwoFiberHom p p := ⟨f1, (F.app U).map f1, by dsimp only [p, idY, GrpdFun.id]; rw [(Y.sec U).id_comp, (Y.sec U).comp_id]⟩
      let m2 : TwoFiberHom p p := ⟨f2, (F.app U).map f2, by dsimp only [p, idY, GrpdFun.id]; rw [(Y.sec U).id_comp, (Y.sec U).comp_id]⟩
      have h1 : m1 = m2 := hY.2 p heq
      exact congrArg TwoFiberHom.fst h1
    -- Second, π_1(F.app U) is surjective by taking Z = X, J = F (self-pullback!)
    have hpi1_surj : ∀ x : (X.sec U).Obj, Function.Surjective (pi1Map (F.app U) x) := by
      intro x γ
      have hX := huniv X F U
      let p1 : TwoFiberObj (F.app U) (F.app U) := ⟨x, x, (Y.sec U).id _⟩
      let p2 : TwoFiberObj (F.app U) (F.app U) := ⟨x, x, γ⟩
      have hproj : pi0Map (twoFiberProj2 (F.app U) (F.app U)) (Quot.mk _ p1) =
          pi0Map (twoFiberProj2 (F.app U) (F.app U)) (Quot.mk _ p2) := rfl
      rcases grpd_pi0_eq_iff.mp (hX.1 hproj) with ⟨m⟩
      -- m.comm : (F.app U).map m.snd ∘ id = γ ∘ (F.app U).map m.fst
      refine ⟨(X.sec U).comp m.snd ((X.sec U).inv m.fst), ?_⟩
      dsimp only [pi1Map]
      have hc := m.comm
      dsimp only [p1, p2] at hc
      rw [(Y.sec U).comp_id] at hc
      rw [(F.app U).map_comp, hc, (Y.sec U).assoc, ← (F.app U).map_comp,
          (X.sec U).comp_inv, (F.app U).map_id, (Y.sec U).comp_id]
    exact ⟨hpi0_inj, fun x => ⟨hpi1_inj x, hpi1_surj x⟩⟩
  · intro hF Z J U
    have hneg := part1_twoFiber_negOneTrunc (F.app U) (J.app U) (hF U)
    exact ⟨hneg.1, fun p => (hneg.2 p).1⟩

-- ============================================================================
-- Section 3: Part (3) — Concrete Counterexample `* → B(ℤ/2)`
-- ============================================================================

private def unitGrpd : Grpd where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  inv := fun _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

private def bZ2Grpd : Grpd where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := xor
  inv := fun b => b
  id_comp := fun b => by cases b <;> rfl
  comp_id := fun b => by cases b <;> rfl
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  inv_comp := fun b => by cases b <;> rfl
  comp_inv := fun b => by cases b <;> rfl

private def constPrestack (C : SmallCat) (G : Grpd) : GrpdPrestack C where
  sec := fun _ => G
  res := fun _ => GrpdFun.id G
  res_id := fun _ => rfl
  res_comp := fun _ _ => rfl

private def ptToBZ2Fun : GrpdFun unitGrpd bZ2Grpd where
  obj := fun _ => PUnit.unit
  map := fun _ => false
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private lemma part3 (C : SmallCat) (hC : Nonempty C.Obj) :
    ∃ (X Y : GrpdPrestack C) (i : GrpdPrestackMor X Y),
      IsPrestackZeroConn i ∧
      IsPrestackPiMono i ∧
      ¬ IsPrestackEquiv i ∧
      ¬ IsPrestackNegOneTrunc i ∧
      ∃ U : C.Obj, ¬ IsGrpdPiMono (twoFiberProj2 (i.app U) (i.app U)) := by
  let X := constPrestack C unitGrpd
  let Y := constPrestack C bZ2Grpd
  let i : GrpdPrestackMor X Y := {
    app := fun _ => ptToBZ2Fun
    nat := fun _ => rfl
  }
  rcases hC with ⟨U0⟩
  refine ⟨X, Y, i, ?_, ?_, ?_, ?_, U0, ?_⟩
  · intro U q
    induction q using Quot.ind with
    | _ _ => exact ⟨Quot.mk _ PUnit.unit, rfl⟩
  · intro U
    refine ⟨?_, fun _ _ _ _ => rfl⟩
    intro q1 q2 _
    induction q1 using Quot.ind with
    | _ _ =>
    induction q2 using Quot.ind with
    | _ _ => rfl
  · intro hEq
    rcases (hEq U0).2 PUnit.unit |>.2 true with ⟨_, htrue⟩
    exact Bool.noConfusion htrue
  · intro hNeg
    rcases (hNeg U0).2 PUnit.unit |>.2 true with ⟨_, htrue⟩
    exact Bool.noConfusion htrue
  · intro hpi
    let p0 : TwoFiberObj ptToBZ2Fun ptToBZ2Fun := ⟨PUnit.unit, PUnit.unit, false⟩
    let p1 : TwoFiberObj ptToBZ2Fun ptToBZ2Fun := ⟨PUnit.unit, PUnit.unit, true⟩
    have heq : pi0Map (twoFiberProj2 ptToBZ2Fun ptToBZ2Fun) (Quot.mk _ p0) =
        pi0Map (twoFiberProj2 ptToBZ2Fun ptToBZ2Fun) (Quot.mk _ p1) := rfl
    rcases grpd_pi0_eq_iff.mp (hpi.1 heq) with ⟨m⟩
    have hc := m.comm
    exact Bool.noConfusion hc

-- ============================================================================
-- Section 4: Part (4) — Higher Degrees `n : Nat` (Chain Complexes)
-- ============================================================================

private lemma part4_piMono_iff (C D : ChainCpx) (f : ChainMap C D) :
    IsChainPiMono f ↔ ∀ n : Nat, Function.Surjective (connectingMap f n) := by
  constructor
  · intro hmono n q
    induction q using Quot.ind with
    | _ a =>
    cases n with
    | zero =>
      -- a : Cycle (HomotopyFiber f) 0, so a.1 : { t : C_0 × PUnit × D_1 // d_0 t.2.2 = f_0 t.1 - 0 }
      -- Hence (D.d 0).toFun a.1.1.2.2 = (f.map 0).toFun a.1.1.1, so [f_0 a.1.1.1] = [0] in H_0(D)!
      let c0 : Cycle C 0 := ⟨a.1.1.1, trivial⟩
      have hf0 : homologyMap f 0 (Quot.mk _ c0) = homologyMap f 0 (Quot.mk _ (zeroCycle C 0)) := by
        apply homology_eq_iff.mpr
        refine ⟨a.1.1.2.2, ?_⟩
        have hprop := a.1.2.symm
        change (D.d 0).toFun a.1.1.2.2 = (D.obj 0).add ((f.map 0).toFun a.1.1.1) ((D.obj 0).neg (D.obj 0).zero) at hprop
        dsimp only [c0, zeroCycle]
        rw [(f.map 0).map_zero, hprop]
      have hc0 : (Quot.mk _ c0 : Homology C 0) = Quot.mk _ (zeroCycle C 0) := hmono 0 hf0
      rcases homology_eq_iff.mp hc0 with ⟨c1, hc1⟩
      dsimp only [c0, zeroCycle] at hc1
      rw [ab_neg_zero, ab_add_zero] at hc1
      -- Now y = a.1.1.2.2 - f_1 c1 is a 1-cycle in D!
      let yv : (D.obj 1).G := (D.obj 1).add a.1.1.2.2 ((D.obj 1).neg ((f.map 1).toFun c1))
      have hy : IsCycle D 1 yv := by
        show (D.d 0).toFun yv = (D.obj 0).zero
        dsimp only [yv]
        rw [(D.d 0).map_add, ab_hom_neg, f.comm 0 c1, hc1]
        have hprop := a.1.2.symm
        change (D.d 0).toFun a.1.1.2.2 = (D.obj 0).add ((f.map 0).toFun a.1.1.1) ((D.obj 0).neg (D.obj 0).zero) at hprop
        rw [hprop, ab_neg_zero, ab_add_zero, ab_add_right_neg]
      refine ⟨Quot.mk _ ⟨yv, hy⟩, ?_⟩
      apply homology_eq_iff.mpr
      refine ⟨((C.obj 1).neg c1, PUnit.unit, (D.obj 2).zero), ?_⟩
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · show (C.d 0).toFun ((C.obj 1).neg c1) = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg a.1.1.1)
        rw [ab_hom_neg, hc1, (C.obj 0).zero_add]
      · show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun ((C.obj 1).neg c1)) ((D.obj 1).neg (D.obj 1).zero))
            ((D.obj 1).neg ((D.d 1).toFun (D.obj 2).zero)) =
            (D.obj 1).add yv ((D.obj 1).neg a.1.1.2.2)
        rw [ab_hom_neg, ab_neg_zero, ab_add_zero, (D.d 1).map_zero, ab_neg_zero, ab_add_zero]
        dsimp only [yv]
        rw [(D.obj 1).add_comm a.1.1.2.2, (D.obj 1).add_assoc, ab_add_right_neg, ab_add_zero]
    | succ m =>
      -- a : Cycle (HomotopyFiber f) (m + 1)
      -- a.1 : C_{m+1} × PUnit × D_{m+2}
      -- a.2 : d_{m+1}(a.1) = 0, i.e., C.d m a.1.1 = 0 AND f_{m+1} a.1.1 - D.d (m+1) a.1.2.2 = 0!
      have hc_cyc : IsCycle C (m + 1) a.1.1 := by
        cases m with
        | zero => exact congrArg (fun t => t.1.1) a.2
        | succ m' => exact congrArg Prod.fst a.2
      have hd_eq : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun a.1.1) ((D.obj (m + 1)).neg (D.obj (m + 1)).zero))
          ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun a.1.2.2)) = (D.obj (m + 1)).zero := by
        cases m with
        | zero => exact congrArg (fun t => t.1.2.2) a.2
        | succ m' => exact congrArg (fun t => t.2.2) a.2
      rw [ab_neg_zero, ab_add_zero] at hd_eq
      have hfd : (D.d (m + 1)).toFun a.1.2.2 = (f.map (m + 1)).toFun a.1.1 := by
        have h1 := congrArg (fun t => (D.obj (m + 1)).add t ((D.d (m + 1)).toFun a.1.2.2)) hd_eq
        rw [(D.obj (m + 1)).add_assoc, (D.obj (m + 1)).add_left_neg, ab_add_zero, (D.obj (m + 1)).zero_add] at h1
        exact h1.symm
      let cm : Cycle C (m + 1) := ⟨a.1.1, hc_cyc⟩
      have hfm : homologyMap f (m + 1) (Quot.mk _ cm) = homologyMap f (m + 1) (Quot.mk _ (zeroCycle C (m + 1))) := by
        apply homology_eq_iff.mpr
        refine ⟨a.1.2.2, ?_⟩
        dsimp only [cm, zeroCycle]
        rw [(f.map (m + 1)).map_zero, ab_neg_zero, ab_add_zero, hfd]
      have hcm : (Quot.mk _ cm : Homology C (m + 1)) = Quot.mk _ (zeroCycle C (m + 1)) := hmono (m + 1) hfm
      rcases homology_eq_iff.mp hcm with ⟨c2, hc2⟩
      dsimp only [cm, zeroCycle] at hc2
      rw [ab_neg_zero, ab_add_zero] at hc2
      let yv : (D.obj (m + 2)).G := (D.obj (m + 2)).add a.1.2.2 ((D.obj (m + 2)).neg ((f.map (m + 2)).toFun c2))
      have hy : IsCycle D (m + 2) yv := by
        show (D.d (m + 1)).toFun yv = (D.obj (m + 1)).zero
        dsimp only [yv]
        rw [(D.d (m + 1)).map_add, ab_hom_neg, f.comm (m + 1) c2, hc2, hfd, ab_add_right_neg]
      refine ⟨Quot.mk _ ⟨yv, hy⟩, ?_⟩
      apply homology_eq_iff.mpr
      refine ⟨((C.obj (m + 2)).neg c2, PUnit.unit, (D.obj (m + 3)).zero), ?_⟩
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · show (C.d (m + 1)).toFun ((C.obj (m + 2)).neg c2) = (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg a.1.1)
        rw [ab_hom_neg, hc2, (C.obj (m + 1)).zero_add]
      · show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun ((C.obj (m + 2)).neg c2)) ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
            ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun (D.obj (m + 3)).zero)) =
            (D.obj (m + 2)).add yv ((D.obj (m + 2)).neg a.1.2.2)
        rw [ab_hom_neg, ab_neg_zero, ab_add_zero, (D.d (m + 2)).map_zero, ab_neg_zero, ab_add_zero]
        dsimp only [yv]
        rw [(D.obj (m + 2)).add_comm a.1.2.2, (D.obj (m + 2)).add_assoc, ab_add_right_neg, ab_add_zero]
  · intro hsurj n q1 q2 heq
    induction q1 using Quot.ind with
    | _ a =>
    induction q2 using Quot.ind with
    | _ b =>
    rcases homology_eq_iff.mp heq with ⟨w, hw⟩
    -- w ∈ D_{n+1} with D.d n w = f_n a - f_n b = f_n (a - b)
    let ab : (C.obj n).G := (C.obj n).add a.1 ((C.obj n).neg b.1)
    have hfw : (D.d n).toFun w = (f.map n).toFun ab := by
      dsimp only [ab]
      rw [(f.map n).map_add, ab_hom_neg, hw]
    cases n with
    | zero =>
      let cyc : Cycle (HomotopyFiber f) 0 :=
        ⟨⟨(ab, PUnit.unit, w), by
          show (D.obj 0).add ((f.map 0).toFun ab) ((D.obj 0).neg (D.obj 0).zero) = (D.d 0).toFun w
          rw [ab_neg_zero, ab_add_zero, hfw]⟩, trivial⟩
      rcases hsurj 0 (Quot.mk _ cyc) with ⟨qy, hqy⟩
      induction qy using Quot.ind with
      | _ y =>
      rcases homology_eq_iff.mp hqy with ⟨z, hz⟩
      -- First coordinate of hz: (C.d 0).toFun z.1 = 0 - ab = -ab, so (C.d 0).toFun (-z.1) = ab!
      have hz1 : (C.d 0).toFun z.1 = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg ab) :=
        congrArg (fun t => t.1.1) hz
      rw [(C.obj 0).zero_add] at hz1
      apply homology_eq_iff.mpr
      refine ⟨(C.obj 1).neg z.1, ?_⟩
      rw [ab_hom_neg, hz1, ab_neg_neg]
    | succ m =>
      have hab_cyc : (C.d m).toFun ab = (C.obj m).zero := by
        dsimp only [ab]
        rw [(C.d m).map_add, ab_hom_neg, a.2, b.2, ab_neg_zero, (C.obj m).zero_add]
      let cyc : Cycle (HomotopyFiber f) (m + 1) :=
        ⟨(ab, PUnit.unit, w), by
          cases m with
          | zero =>
            apply Subtype.ext
            refine Prod.ext hab_cyc (Prod.ext rfl ?_)
            show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun ab) ((D.obj 1).neg (D.obj 1).zero))
                ((D.obj 1).neg ((D.d 1).toFun w)) = (D.obj 1).zero
            rw [ab_neg_zero, ab_add_zero, hfw, ab_add_right_neg]
          | succ m' =>
            refine Prod.ext hab_cyc (Prod.ext rfl ?_)
            show (D.obj (m' + 2)).add ((D.obj (m' + 2)).add ((f.map (m' + 2)).toFun ab) ((D.obj (m' + 2)).neg (D.obj (m' + 2)).zero))
                ((D.obj (m' + 2)).neg ((D.d (m' + 2)).toFun w)) = (D.obj (m' + 2)).zero
            rw [ab_neg_zero, ab_add_zero, hfw, ab_add_right_neg]⟩
      rcases hsurj (m + 1) (Quot.mk _ cyc) with ⟨qy, hqy⟩
      induction qy using Quot.ind with
      | _ y =>
      rcases homology_eq_iff.mp hqy with ⟨z, hz⟩
      have hz1 : (C.d (m + 1)).toFun z.1 = (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg ab) :=
        congrArg Prod.fst hz
      rw [(C.obj (m + 1)).zero_add] at hz1
      apply homology_eq_iff.mpr
      refine ⟨(C.obj (m + 2)).neg z.1, ?_⟩
      rw [ab_hom_neg, hz1, ab_neg_neg]

private lemma part4_negOneTrunc_iff_acyclic (C D : ChainCpx) (f : ChainMap C D) :
    IsChainNegOneTrunc f ↔ ∀ n : Nat, Subsingleton (Homology (HomotopyFiber f) n) := by
  constructor
  · rintro ⟨h0, hsucc⟩ n
    have hmono : IsChainPiMono f := fun k => by
      cases k with
      | zero => exact h0
      | succ k => exact (hsucc k).1
    have hsurj_conn := (part4_piMono_iff C D f).mp hmono n
    refine ⟨fun q1 q2 => ?_⟩
    -- Enough to show every q equals connectingMap f n (zeroCycle) = [0]!
    have hall0 : ∀ q : Homology (HomotopyFiber f) n, q = Quot.mk _ (zeroCycle (HomotopyFiber f) n) := by
      intro q
      rcases hsurj_conn q with ⟨qy, rfl⟩
      rcases (hsucc n).2 qy with ⟨qx, hqx⟩
      rw [← hqx]
      induction qx using Quot.ind with
      | _ x =>
      -- connectingMap f n (homologyMap f (n + 1) [x]) = [0]!
      apply homology_eq_iff.mpr
      refine ⟨(x.1, PUnit.unit, (D.obj (n + 2)).zero), ?_⟩
      cases n with
      | zero =>
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · show (C.d 0).toFun x.1 = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg (C.obj 0).zero)
          rw [x.2, ab_neg_zero, (C.obj 0).zero_add]
        · show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun x.1) ((D.obj 1).neg (D.obj 1).zero))
              ((D.obj 1).neg ((D.d 1).toFun (D.obj 2).zero)) =
              (D.obj 1).add ((f.map 1).toFun x.1) ((D.obj 1).neg (D.obj 1).zero)
          rw [(D.d 1).map_zero, ab_neg_zero, ab_add_zero]
      | succ m =>
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · show (C.d (m + 1)).toFun x.1 = (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg (C.obj (m + 1)).zero)
          rw [x.2, ab_neg_zero, (C.obj (m + 1)).zero_add]
        · show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun x.1) ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
              ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun (D.obj (m + 3)).zero)) =
              (D.obj (m + 2)).add ((f.map (m + 2)).toFun x.1) ((D.obj (m + 2)).neg (D.obj (m + 2)).zero)
          rw [(D.d (m + 2)).map_zero, ab_neg_zero, ab_add_zero]
    rw [hall0 q1, hall0 q2]
  · intro hacyc
    have hsurj_conn : ∀ n, Function.Surjective (connectingMap f n) := fun n q =>
      ⟨Quot.mk _ (zeroCycle D (n + 1)), (hacyc n).elim _ _⟩
    have hmono : IsChainPiMono f := (part4_piMono_iff C D f).mpr hsurj_conn
    refine ⟨hmono 0, fun n => ⟨hmono (n + 1), fun qy => ?_⟩⟩
    induction qy using Quot.ind with
    | _ y =>
    -- connectingMap f n [y] = [0] since Homology (HomotopyFiber f) n is Subsingleton!
    have h0 : connectingMap f n (Quot.mk _ y) = Quot.mk _ (zeroCycle (HomotopyFiber f) n) :=
      (hacyc n).elim _ _
    rcases homology_eq_iff.mp h0 with ⟨z, hz⟩
    cases n with
    | zero =>
      have hc_cyc : IsCycle C 1 z.1 := by
        have h1 : (C.d 0).toFun z.1 = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg (C.obj 0).zero) :=
          congrArg (fun t => t.1.1) hz
        rw [ab_neg_zero, (C.obj 0).zero_add] at h1
        exact h1
      have hd_eq : (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun z.1) ((D.obj 1).neg (D.obj 1).zero))
          ((D.obj 1).neg ((D.d 1).toFun z.2.2)) = (D.obj 1).add y.1 ((D.obj 1).neg (D.obj 1).zero) :=
        congrArg (fun t => t.1.2.2) hz
      rw [ab_neg_zero, ab_add_zero, ab_add_zero] at hd_eq
      refine ⟨Quot.mk _ ⟨z.1, hc_cyc⟩, ?_⟩
      apply homology_eq_iff.mpr
      refine ⟨z.2.2, ?_⟩
      have h1 := congrArg (fun t => (D.obj 1).add ((D.obj 1).add t ((D.d 1).toFun z.2.2)) ((D.obj 1).neg y.1)) hd_eq
      rw [(D.obj 1).add_assoc ((f.map 1).toFun z.1), (D.obj 1).add_left_neg, ab_add_zero,
          (D.obj 1).add_comm y.1, (D.obj 1).add_assoc, ab_add_right_neg, ab_add_zero] at h1
      exact h1.symm
    | succ m =>
      have hc_cyc : IsCycle C (m + 2) z.1 := by
        have h1 : (C.d (m + 1)).toFun z.1 = (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg (C.obj (m + 1)).zero) :=
          congrArg Prod.fst hz
        rw [ab_neg_zero, (C.obj (m + 1)).zero_add] at h1
        exact h1
      have hd_eq : (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun z.1) ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun z.2.2)) = (D.obj (m + 2)).add y.1 ((D.obj (m + 2)).neg (D.obj (m + 2)).zero) :=
        congrArg (fun t => t.2.2) hz
      rw [ab_neg_zero, ab_add_zero, ab_add_zero] at hd_eq
      refine ⟨Quot.mk _ ⟨z.1, hc_cyc⟩, ?_⟩
      apply homology_eq_iff.mpr
      refine ⟨z.2.2, ?_⟩
      have h1 := congrArg (fun t => (D.obj (m + 2)).add ((D.obj (m + 2)).add t ((D.d (m + 2)).toFun z.2.2)) ((D.obj (m + 2)).neg y.1)) hd_eq
      rw [(D.obj (m + 2)).add_assoc ((f.map (m + 2)).toFun z.1), (D.obj (m + 2)).add_left_neg, ab_add_zero,
          (D.obj (m + 2)).add_comm y.1, (D.obj (m + 2)).add_assoc, ab_add_right_neg, ab_add_zero] at h1
      exact h1.symm

private lemma part4_pullback_iff (C D : ChainCpx) (f : ChainMap C D) :
    (∀ (E : ChainCpx) (g : ChainMap E D), IsChainPiMono (homotopyPullbackProj2 f g)) ↔
    IsChainNegOneTrunc f := by
  constructor
  · intro huniv
    apply (part4_negOneTrunc_iff_acyclic C D f).mpr
    intro n
    have h0 := huniv zeroChainCpx (zeroToChainMap D) n
    refine ⟨fun q1 q2 => h0 ?_⟩
    induction q1 using Quot.ind with
    | _ _ =>
    induction q2 using Quot.ind with
    | _ _ => rfl
  · intro htrunc E g n q1 q2 heq
    have hacyc := (part4_negOneTrunc_iff_acyclic C D f).mp htrunc
    induction q1 using Quot.ind with
    | _ a =>
    induction q2 using Quot.ind with
    | _ b =>
    rcases homology_eq_iff.mp heq with ⟨e1, he1⟩
    -- e1 ∈ E_{n+1} with E.d n e1 = a_E - b_E!
    -- Subtract d(0, e1, 0) from (a - b) to get a cycle in HomotopyFiber f!
    cases n with
    | zero =>
      let c0 : (C.obj 0).G := (C.obj 0).add a.1.1.1 ((C.obj 0).neg b.1.1.1)
      let d1 : (D.obj 1).G := (D.obj 1).add ((D.obj 1).add a.1.1.2.2 ((D.obj 1).neg b.1.1.2.2)) ((g.map 1).toFun e1)
      have hprop : (D.d 0).toFun d1 = (D.obj 0).add ((f.map 0).toFun c0) ((D.obj 0).neg (D.obj 0).zero) := by
        dsimp only [d1, c0]
        rw [(D.d 0).map_add, (D.d 0).map_add, ab_hom_neg, g.comm 0 e1, he1,
            ← a.1.2, ← b.1.2, (f.map 0).map_add, ab_hom_neg, ab_neg_zero, ab_add_zero]
        -- (f a - g a) - (f b - g b) + (g a - g b) = f a - f b
        rw [ab_neg_add, ab_neg_neg, (g.map 0).map_add, ab_hom_neg]
        let A := D.obj 0
        let fa := (f.map 0).toFun a.1.1.1; let fb := (f.map 0).toFun b.1.1.1
        let ga := (g.map 0).toFun a.1.1.2.1; let gb := (g.map 0).toFun b.1.1.2.1
        show A.add (A.add (A.add fa (A.neg ga)) (A.add (A.neg fb) gb)) (A.add ga (A.neg gb)) = A.add fa (A.neg fb)
        rw [A.add_assoc (A.add fa (A.neg ga)), A.add_assoc (A.neg fb) gb,
            ← A.add_assoc gb ga, A.add_comm gb ga, A.add_assoc ga gb, ab_add_right_neg, ab_add_zero,
            A.add_comm (A.neg fb) ga, ← A.add_assoc (A.add fa (A.neg ga)),
            A.add_assoc fa (A.neg ga) ga, A.add_left_neg, ab_add_zero]
      let fibCyc : Cycle (HomotopyFiber f) 0 := ⟨⟨(c0, PUnit.unit, d1), hprop.symm⟩, trivial⟩
      have hfib0 : (Quot.mk _ fibCyc : Homology (HomotopyFiber f) 0) = Quot.mk _ (zeroCycle (HomotopyFiber f) 0) :=
        (hacyc 0).elim _ _
      rcases homology_eq_iff.mp hfib0 with ⟨z, hz⟩
      have hz1 : (C.d 0).toFun z.1 = c0 := by
        have h := congrArg (fun t => t.1.1) hz
        change (C.d 0).toFun z.1 = (C.obj 0).add c0 ((C.obj 0).neg (C.obj 0).zero) at h
        rwa [ab_neg_zero, ab_add_zero] at h
      have hz3 : (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun z.1) ((D.obj 1).neg (D.obj 1).zero))
          ((D.obj 1).neg ((D.d 1).toFun z.2.2)) = d1 := by
        have h := congrArg (fun t => t.1.2.2) hz
        change _ = (D.obj 1).add d1 ((D.obj 1).neg (D.obj 1).zero) at h
        rwa [ab_neg_zero, ab_add_zero] at h
      rw [ab_neg_zero, ab_add_zero] at hz3
      apply homology_eq_iff.mpr
      refine ⟨(z.1, e1, z.2.2), ?_⟩
      apply Subtype.ext
      refine Prod.ext hz1 (Prod.ext he1 ?_)
      show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun z.1) ((D.obj 1).neg ((g.map 1).toFun e1)))
          ((D.obj 1).neg ((D.d 1).toFun z.2.2)) = (D.obj 1).add a.1.1.2.2 ((D.obj 1).neg b.1.1.2.2)
      -- From hz3: f_1 z.1 - d_1 z.2.2 = (a_D - b_D) + g_1 e1
      have hrearr : (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun z.1) ((D.obj 1).neg ((g.map 1).toFun e1)))
          ((D.obj 1).neg ((D.d 1).toFun z.2.2)) =
          (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun z.1) ((D.obj 1).neg ((D.d 1).toFun z.2.2)))
            ((D.obj 1).neg ((g.map 1).toFun e1)) := by
        rw [(D.obj 1).add_assoc, (D.obj 1).add_comm ((D.obj 1).neg ((g.map 1).toFun e1)), ← (D.obj 1).add_assoc]
      rw [hrearr, hz3]
      dsimp only [d1]
      rw [(D.obj 1).add_assoc, ab_add_right_neg, ab_add_zero]
    | succ m =>
      let c1 : (C.obj (m + 1)).G := (C.obj (m + 1)).add a.1.1 ((C.obj (m + 1)).neg b.1.1)
      let d2 : (D.obj (m + 2)).G := (D.obj (m + 2)).add ((D.obj (m + 2)).add a.1.2.2 ((D.obj (m + 2)).neg b.1.2.2)) ((g.map (m + 2)).toFun e1)
      have ha1 : (C.d m).toFun a.1.1 = (C.obj m).zero := by
        cases m with | zero => exact congrArg (fun t => t.1.1) a.2 | succ _ => exact congrArg Prod.fst a.2
      have hb1 : (C.d m).toFun b.1.1 = (C.obj m).zero := by
        cases m with | zero => exact congrArg (fun t => t.1.1) b.2 | succ _ => exact congrArg Prod.fst b.2
      have ha3 : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun a.1.1) ((D.obj (m + 1)).neg ((g.map (m + 1)).toFun a.1.2.1)))
          ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun a.1.2.2)) = (D.obj (m + 1)).zero := by
        cases m with | zero => exact congrArg (fun t => t.1.2.2) a.2 | succ _ => exact congrArg (fun t => t.2.2) a.2
      have hb3 : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun b.1.1) ((D.obj (m + 1)).neg ((g.map (m + 1)).toFun b.1.2.1)))
          ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun b.1.2.2)) = (D.obj (m + 1)).zero := by
        cases m with | zero => exact congrArg (fun t => t.1.2.2) b.2 | succ _ => exact congrArg (fun t => t.2.2) b.2
      have hc1_cyc : (C.d m).toFun c1 = (C.obj m).zero := by
        dsimp only [c1]; rw [(C.d m).map_add, ab_hom_neg, ha1, hb1, ab_neg_zero, (C.obj m).zero_add]
      have hd2_eq : (D.obj (m + 1)).add ((D.obj (m + 1)).add ((f.map (m + 1)).toFun c1) ((D.obj (m + 1)).neg (D.obj (m + 1)).zero))
          ((D.obj (m + 1)).neg ((D.d (m + 1)).toFun d2)) = (D.obj (m + 1)).zero := by
        dsimp only [c1, d2]
        rw [ab_neg_zero, ab_add_zero, (f.map (m + 1)).map_add, ab_hom_neg,
            (D.d (m + 1)).map_add, (D.d (m + 1)).map_add, ab_hom_neg, g.comm (m + 1) e1, he1,
            (g.map (m + 1)).map_add, ab_hom_neg, ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg]
        -- Combine ha3 - hb3!
        let A := D.obj (m + 1)
        have ha3' : A.add ((f.map (m + 1)).toFun a.1.1) (A.neg ((D.d (m + 1)).toFun a.1.2.2)) = (g.map (m + 1)).toFun a.1.2.1 := by
          have h2 : A.add (A.add ((f.map (m + 1)).toFun a.1.1) (A.neg ((D.d (m + 1)).toFun a.1.2.2)))
              (A.neg ((g.map (m + 1)).toFun a.1.2.1)) = A.zero := by
            rw [A.add_assoc, A.add_comm (A.neg ((D.d (m + 1)).toFun a.1.2.2)), ← A.add_assoc]
            exact ha3
          have h3 := congrArg (fun t => A.add t ((g.map (m + 1)).toFun a.1.2.1)) h2
          rw [A.zero_add, A.add_assoc, A.add_left_neg, ab_add_zero] at h3
          exact h3
        have hb3' : A.add ((f.map (m + 1)).toFun b.1.1) (A.neg ((D.d (m + 1)).toFun b.1.2.2)) = (g.map (m + 1)).toFun b.1.2.1 := by
          have h2 : A.add (A.add ((f.map (m + 1)).toFun b.1.1) (A.neg ((D.d (m + 1)).toFun b.1.2.2)))
              (A.neg ((g.map (m + 1)).toFun b.1.2.1)) = A.zero := by
            rw [A.add_assoc, A.add_comm (A.neg ((D.d (m + 1)).toFun b.1.2.2)), ← A.add_assoc]
            exact hb3
          have h3 := congrArg (fun t => A.add t ((g.map (m + 1)).toFun b.1.2.1)) h2
          rw [A.zero_add, A.add_assoc, A.add_left_neg, ab_add_zero] at h3
          exact h3
        let fa := (f.map (m + 1)).toFun a.1.1; let fb := (f.map (m + 1)).toFun b.1.1
        let da := (D.d (m + 1)).toFun a.1.2.2; let db := (D.d (m + 1)).toFun b.1.2.2
        let ga := (g.map (m + 1)).toFun a.1.2.1; let gb := (g.map (m + 1)).toFun b.1.2.1
        show A.add (A.add fa (A.neg fb)) (A.add (A.add (A.neg da) db) (A.add (A.neg ga) gb)) = A.zero
        have hstep : A.add (A.add fa (A.neg fb)) (A.add (A.neg da) db) = A.add ga (A.neg gb) := by
          dsimp only [ga, gb]
          rw [← ha3', ← hb3', ab_neg_add, ab_neg_neg]
          rw [A.add_assoc fa (A.neg fb), ← A.add_assoc (A.neg fb) (A.neg da),
              A.add_comm (A.neg fb) (A.neg da), A.add_assoc (A.neg da), ← A.add_assoc fa]
        rw [← A.add_assoc, hstep, A.add_assoc, ← A.add_assoc (A.neg gb) (A.neg ga),
            A.add_comm (A.neg gb) (A.neg ga), A.add_assoc (A.neg ga), A.add_left_neg, ab_add_zero, ab_add_right_neg]
      let fibCyc : Cycle (HomotopyFiber f) (m + 1) :=
        ⟨(c1, PUnit.unit, d2), by
          cases m with
          | zero => exact Subtype.ext (Prod.ext hc1_cyc (Prod.ext rfl hd2_eq))
          | succ _ => exact Prod.ext hc1_cyc (Prod.ext rfl hd2_eq)⟩
      have hfib0 : (Quot.mk _ fibCyc : Homology (HomotopyFiber f) (m + 1)) =
          Quot.mk _ (zeroCycle (HomotopyFiber f) (m + 1)) := (hacyc (m + 1)).elim _ _
      rcases homology_eq_iff.mp hfib0 with ⟨z, hz⟩
      have hz1 : (C.d (m + 1)).toFun z.1 = c1 := by
        have h := congrArg Prod.fst hz
        change (C.d (m + 1)).toFun z.1 = (C.obj (m + 1)).add c1 ((C.obj (m + 1)).neg (C.obj (m + 1)).zero) at h
        rwa [ab_neg_zero, ab_add_zero] at h
      have hz3 : (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun z.1) ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun z.2.2)) = d2 := by
        have h := congrArg (fun t => t.2.2) hz
        change _ = (D.obj (m + 2)).add d2 ((D.obj (m + 2)).neg (D.obj (m + 2)).zero) at h
        rwa [ab_neg_zero, ab_add_zero] at h
      rw [ab_neg_zero, ab_add_zero] at hz3
      apply homology_eq_iff.mpr
      refine ⟨(z.1, e1, z.2.2), ?_⟩
      refine Prod.ext hz1 (Prod.ext he1 ?_)
      show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun z.1) ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun e1)))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun z.2.2)) = (D.obj (m + 2)).add a.1.2.2 ((D.obj (m + 2)).neg b.1.2.2)
      have hrearr : (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun z.1) ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun e1)))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun z.2.2)) =
          (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun z.1) ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun z.2.2)))
            ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun e1)) := by
        rw [(D.obj (m + 2)).add_assoc, (D.obj (m + 2)).add_comm ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun e1)), ← (D.obj (m + 2)).add_assoc]
      rw [hrearr, hz3]
      dsimp only [d2]
      rw [(D.obj (m + 2)).add_assoc, ab_add_right_neg, ab_add_zero]

-- ============================================================================
-- Section 5: Part (5) — Higher-Degree Counterexamples `0 → K(ℤ/2, m + 1)`
-- ============================================================================

private def z2AbGroup : AbGroup where
  G := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

private def kz2Cpx (k : Nat) : ChainCpx where
  obj := fun n => if n = k then z2AbGroup else zeroAbGroup
  d := fun n => {
    toFun := fun _ => (if n = k then z2AbGroup else zeroAbGroup).zero
    map_zero := rfl
    map_add := fun _ _ => ((if n = k then z2AbGroup else zeroAbGroup).zero_add _).symm
  }
  dd := fun _ _ => rfl

private lemma part5 (m : Nat) :
    ∃ D : ChainCpx,
      IsChainPiMono (zeroToChainMap D) ∧
      ¬ IsChainNegOneTrunc (zeroToChainMap D) ∧
      ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) ∧
      ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D)) := by
  let D := kz2Cpx (m + 1)
  have hmono : IsChainPiMono (zeroToChainMap D) := by
    intro n q1 q2 _
    induction q1 using Quot.ind with
    | _ a =>
    induction q2 using Quot.ind with
    | _ b =>
    cases a with | mk a ha =>
    cases b with | mk b hb =>
    cases a; cases b; rfl
  have hnotSub : ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) := by
    intro hsub
    -- Construct a nontrivial cycle in HomotopyFiber (zeroToChainMap D) at degree m with true in D_{m+1}!
    have hobj : D.obj (m + 1) = z2AbGroup := if_pos rfl
    let tBool : (D.obj (m + 1)).G := hobj.symm ▸ (true : Bool)
    let fBool : (D.obj (m + 1)).G := (D.obj (m + 1)).zero
    have hne : tBool ≠ fBool := by
      have h : ∀ (B : AbGroup) (e : B = z2AbGroup), (e.symm ▸ (true : Bool) : B.G) ≠ B.zero := by
        intro B e; subst e; exact Bool.noConfusion
      exact h (D.obj (m + 1)) hobj
    cases m with
    | zero =>
      let c1 : Cycle (HomotopyFiber (zeroToChainMap D)) 0 :=
        ⟨⟨(PUnit.unit, PUnit.unit, tBool), rfl⟩, trivial⟩
      let c0 : Cycle (HomotopyFiber (zeroToChainMap D)) 0 := zeroCycle (HomotopyFiber (zeroToChainMap D)) 0
      rcases homology_eq_iff.mp (hsub.elim (Quot.mk _ c1) (Quot.mk _ c0)) with ⟨z, hz⟩
      have h3 : (D.obj 1).add ((D.obj 1).add (D.obj 1).zero ((D.obj 1).neg (D.obj 1).zero))
          ((D.obj 1).neg ((D.d 1).toFun z.2.2)) = (D.obj 1).add tBool ((D.obj 1).neg fBool) :=
        congrArg (fun t => t.1.2.2) hz
      have hd0 : (D.d 1).toFun z.2.2 = (D.obj 1).zero := rfl
      rw [hd0, ab_neg_zero, (D.obj 1).zero_add, ab_add_zero, ab_add_zero] at h3
      exact hne h3.symm
    | succ m' =>
      let c1 : Cycle (HomotopyFiber (zeroToChainMap D)) (m' + 1) :=
        ⟨(PUnit.unit, PUnit.unit, tBool), by
          cases m' with
          | zero =>
            apply Subtype.ext
            refine Prod.ext rfl (Prod.ext rfl ?_)
            change (D.obj 1).add ((D.obj 1).add (D.obj 1).zero ((D.obj 1).neg (D.obj 1).zero))
              ((D.obj 1).neg (D.obj 1).zero) = (D.obj 1).zero
            rw [ab_neg_zero, (D.obj 1).zero_add, (D.obj 1).zero_add]
          | succ m'' =>
            refine Prod.ext rfl (Prod.ext rfl ?_)
            change (D.obj (m'' + 2)).add ((D.obj (m'' + 2)).add (D.obj (m'' + 2)).zero ((D.obj (m'' + 2)).neg (D.obj (m'' + 2)).zero))
              ((D.obj (m'' + 2)).neg (D.obj (m'' + 2)).zero) = (D.obj (m'' + 2)).zero
            rw [ab_neg_zero, (D.obj (m'' + 2)).zero_add, (D.obj (m'' + 2)).zero_add]⟩
      let c0 : Cycle (HomotopyFiber (zeroToChainMap D)) (m' + 1) := zeroCycle (HomotopyFiber (zeroToChainMap D)) (m' + 1)
      rcases homology_eq_iff.mp (hsub.elim (Quot.mk _ c1) (Quot.mk _ c0)) with ⟨z, hz⟩
      have h3 : (D.obj (m' + 2)).add ((D.obj (m' + 2)).add (D.obj (m' + 2)).zero ((D.obj (m' + 2)).neg (D.obj (m' + 2)).zero))
          ((D.obj (m' + 2)).neg ((D.d (m' + 2)).toFun z.2.2)) = (D.obj (m' + 2)).add tBool ((D.obj (m' + 2)).neg fBool) :=
        congrArg (fun t => t.2.2) hz
      have hd0 : (D.d (m' + 2)).toFun z.2.2 = (D.obj (m' + 2)).zero := rfl
      rw [hd0, ab_neg_zero, (D.obj (m' + 2)).zero_add, ab_add_zero, ab_add_zero] at h3
      exact hne h3.symm
  have hnotTrunc : ¬ IsChainNegOneTrunc (zeroToChainMap D) := fun h =>
    hnotSub ((part4_negOneTrunc_iff_acyclic zeroChainCpx D (zeroToChainMap D)).mp h m)
  have hnotPB : ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D)) := by
    intro hpb
    apply hnotSub
    refine ⟨fun q1 q2 => hpb m ?_⟩
    induction q1 using Quot.ind with
    | _ _ =>
    induction q2 using Quot.ind with
    | _ _ => rfl
  exact ⟨D, hmono, hnotTrunc, hnotSub, hnotPB⟩

end OMA_mo_51649

theorem OMA.solution : type_of% @OMA.S_mo_51649.main := by
  exact ⟨OMA_mo_51649.part1,
         OMA_mo_51649.part2,
         OMA_mo_51649.part3,
         fun C D f => ⟨OMA_mo_51649.part4_piMono_iff C D f,
                       OMA_mo_51649.part4_negOneTrunc_iff_acyclic C D f,
                       OMA_mo_51649.part4_pullback_iff C D f⟩,
         OMA_mo_51649.part5⟩
