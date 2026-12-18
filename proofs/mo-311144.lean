import OMAStatements.S_mo_311144
import Mathlib

-- Problem: mo-311144
-- Upstream: https://mathoverflow.net/questions/311144
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P311144
open OMA.S_mo_311144

theorem homExt {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have e : f = g := funext h
  subst e
  rfl

theorem homApp {A B : AbGrp} {f g : AbHom A B} (h : f = g) (x : A.Carrier) :
    f.toFun x = g.toFun x := by
  rw [h]

theorem pu (x y : PUnit) : x = y := by
  cases x
  cases y
  rfl

theorem addZero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem addNeg (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

theorem addCancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c := by
  have h2 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add_cancel, G.zero_add, G.zero_add] at h2
  exact h2

theorem eqOfSub (G : AbGrp) {a b : G.Carrier} (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 : G.add (G.add a (G.neg b)) b = G.add G.zero b := by rw [h]
  rw [G.add_assoc, G.neg_add_cancel, addZero, G.zero_add] at h2
  exact h2

theorem homZero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, addZero]
  exact addCancel B h

theorem homNeg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun x) (f.toFun (A.neg x)) = B.add (f.toFun x) (B.neg (f.toFun x)) := by
    rw [← f.map_add, addNeg, addNeg, homZero]
  exact addCancel B h

theorem negZero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add_cancel G.zero
  rw [addZero] at h
  exact h

theorem add4 (G : AbGrp) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, G.add_assoc]
  congr 1
  rw [← G.add_assoc, G.add_comm b c, G.add_assoc]

theorem negAdd (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply addCancel G (a := G.add a b)
  rw [addNeg, add4, addNeg, addNeg, G.zero_add]

theorem subAdd (G : AbGrp) (x y u v : G.Carrier) :
    G.add (G.add x y) (G.neg (G.add u v)) = G.add (G.add x (G.neg u)) (G.add y (G.neg v)) := by
  rw [negAdd, add4]

theorem addAddNeg (G : AbGrp) (u x : G.Carrier) : G.add u (G.add x (G.neg u)) = x := by
  rw [G.add_comm x, ← G.add_assoc, addNeg, G.zero_add]

theorem qAdd {X : AbGrp} (e : AbHom X X) (x y : X.Carrier) :
    X.add (X.add x y) (X.neg (e.toFun (X.add x y))) =
      X.add (X.add x (X.neg (e.toFun x))) (X.add y (X.neg (e.toFun y))) := by
  rw [e.map_add, subAdd]

theorem mc (F : ContraAbFunctor) {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B)
    (x : (F.obj C).Carrier) :
    (F.map (AbHom.comp g f)).toFun x = (F.map f).toFun ((F.map g).toFun x) :=
  homApp (F.map_comp g f) x

theorem mapIdApp (F : ContraAbFunctor) (A : AbGrp) (x : (F.obj A).Carrier) :
    (F.map (AbHom.id A)).toFun x = x :=
  homApp (F.map_id A) x

theorem e0 (A : AbGrp) :
    AbHom.comp (AbHom.zero A zeroGrp) (AbHom.zero zeroGrp A) = AbHom.id zeroGrp :=
  homExt (fun _ => pu _ _)

theorem rs (F : ContraAbFunctor) (A : AbGrp) (y : (F.obj zeroGrp).Carrier) :
    (F.map (AbHom.zero zeroGrp A)).toFun ((F.map (AbHom.zero A zeroGrp)).toFun y) = y := by
  rw [← mc F, e0 A, mapIdApp]

def prj1 (A B : AbGrp) : AbHom (biproduct A B) A where
  toFun p := p.1
  map_add _ _ := rfl

def prj2 (A B : AbGrp) : AbHom (biproduct A B) B where
  toFun p := p.2
  map_add _ _ := rfl

theorem splitIso {X Y K : AbGrp} (r : AbHom X Y) (s : AbHom Y X) (j : AbHom K X) (q : AbHom X K)
    (hrs : ∀ y, r.toFun (s.toFun y) = y) (hrj : ∀ k, r.toFun (j.toFun k) = Y.zero)
    (hqs : ∀ y, q.toFun (s.toFun y) = K.zero) (hqj : ∀ k, q.toFun (j.toFun k) = k)
    (hsum : ∀ x, X.add (s.toFun (r.toFun x)) (j.toFun (q.toFun x)) = x) :
    Nonempty (AbIso X (biproduct Y K)) :=
  ⟨{ toHom := { toFun := fun x => (r.toFun x, q.toFun x)
                map_add := fun x y => Prod.ext (r.map_add x y) (q.map_add x y) }
     invHom := { toFun := fun p => X.add (s.toFun p.1) (j.toFun p.2)
                 map_add := fun p1 p2 => by
                   show X.add (s.toFun (Y.add p1.1 p2.1)) (j.toFun (K.add p1.2 p2.2)) =
                     X.add (X.add (s.toFun p1.1) (j.toFun p1.2)) (X.add (s.toFun p2.1) (j.toFun p2.2))
                   rw [s.map_add, j.map_add]
                   exact add4 X _ _ _ _ }
     left_inv := hsum
     right_inv := fun p => Prod.ext
       (show r.toFun (X.add (s.toFun p.1) (j.toFun p.2)) = p.1 by
         rw [r.map_add, hrs, hrj, addZero])
       (show q.toFun (X.add (s.toFun p.1) (j.toFun p.2)) = p.2 by
         rw [q.map_add, hqs, hqj, K.zero_add]) }⟩

theorem splitKer {X Y : AbGrp} (r : AbHom X Y) (s : AbHom Y X)
    (hrs : ∀ y, r.toFun (s.toFun y) = y) :
    Nonempty (AbIso X (biproduct Y (kerSubgrp r))) :=
  splitIso r s { toFun := fun k => k.1, map_add := fun _ _ => rfl }
    { toFun := fun x => ⟨X.add x (X.neg (s.toFun (r.toFun x))), by
        rw [r.map_add, homNeg, hrs, addNeg]⟩
      map_add := fun x y => Subtype.ext (qAdd (AbHom.comp s r) x y) }
    hrs (fun k => k.2)
    (fun y => Subtype.ext (show X.add (s.toFun y) (X.neg (s.toFun (r.toFun (s.toFun y)))) = X.zero by
      rw [hrs, addNeg]))
    (fun k => Subtype.ext (show X.add k.1 (X.neg (s.toFun (r.toFun k.1))) = k.1 by
      rw [show r.toFun k.1 = Y.zero from k.2, homZero, negZero, addZero]))
    (fun x => addAddNeg X _ x)

theorem conj1 (F : ContraAbFunctor) (A : AbGrp) :
    Nonempty (AbIso (F.obj A) (biproduct (F.obj zeroGrp) (cr1 F A))) :=
  splitKer (F.map (AbHom.zero zeroGrp A)) (F.map (AbHom.zero A zeroGrp)) (rs F A)

theorem rinj (F : ContraAbFunctor) (A : AbGrp) (h : IsTrivialAb (cr1 F A))
    (u v : (F.obj A).Carrier)
    (huv : (F.map (AbHom.zero zeroGrp A)).toFun u = (F.map (AbHom.zero zeroGrp A)).toFun v) :
    u = v := by
  have hk := h ⟨(F.obj A).add u ((F.obj A).neg v), by rw [AbHom.map_add, homNeg, huv, addNeg]⟩
  exact eqOfSub _ (congrArg Subtype.val hk)

theorem conj2 (F : ContraAbFunctor) :
    IsConstantContra F ↔ ∀ A : AbGrp, IsTrivialAb (cr1 F A) := by
  constructor
  · intro h A x
    apply Subtype.ext
    have h1 := homApp (h (AbHom.id A)) x.1
    rw [F.map_id] at h1
    have hx : (F.map (AbHom.zero zeroGrp A)).toFun x.1 = (F.obj zeroGrp).zero := x.2
    have h2 : (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x.1) =
        (F.obj A).zero := by
      rw [hx, homZero]
    exact h1.trans h2
  · intro h A B f
    apply homExt
    intro y
    show (F.map f).toFun y =
      (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp B)).toFun y)
    apply rinj F A (h A)
    have e : AbHom.comp f (AbHom.zero zeroGrp A) = AbHom.zero zeroGrp B :=
      homExt (fun _ => homZero f)
    rw [rs, ← mc F, e]

theorem conj3 (F : ContraAbFunctor) (A V : AbGrp) :
    Nonempty (AbIso (dirDeriv F A V) (biproduct (cr1 F V) (cr2 F A V))) := by
  have hinrz : ∀ x : (F.obj (biproduct A V)).Carrier,
      (F.map (biproductInl A V)).toFun x = (F.obj A).zero →
      (F.map (AbHom.zero zeroGrp V)).toFun ((F.map (biproductInr A V)).toFun x) =
        (F.obj zeroGrp).zero := by
    intro x hx
    have e : AbHom.comp (biproductInr A V) (AbHom.zero zeroGrp V) =
        AbHom.comp (biproductInl A V) (AbHom.zero zeroGrp A) := rfl
    rw [← mc F, e, mc F, hx, homZero]
  have hinlp : ∀ y : (F.obj V).Carrier,
      (F.map (AbHom.zero zeroGrp V)).toFun y = (F.obj zeroGrp).zero →
      (F.map (biproductInl A V)).toFun ((F.map (prj2 A V)).toFun y) = (F.obj A).zero := by
    intro y hy
    have e : AbHom.comp (prj2 A V) (biproductInl A V) =
        AbHom.comp (AbHom.zero zeroGrp V) (AbHom.zero A zeroGrp) := rfl
    rw [← mc F, e, mc F, hy, homZero]
  have hinrp : ∀ y : (F.obj V).Carrier,
      (F.map (biproductInr A V)).toFun ((F.map (prj2 A V)).toFun y) = y := by
    intro y
    have e : AbHom.comp (prj2 A V) (biproductInr A V) = AbHom.id V := rfl
    rw [← mc F, e, mapIdApp]
  have hQ1 : ∀ x : (F.obj (biproduct A V)).Carrier,
      (F.map (biproductInl A V)).toFun x = (F.obj A).zero →
      (F.map (biproductInl A V)).toFun ((F.obj (biproduct A V)).add x ((F.obj (biproduct A V)).neg
        ((F.map (prj2 A V)).toFun ((F.map (biproductInr A V)).toFun x)))) = (F.obj A).zero := by
    intro x hx
    rw [AbHom.map_add, homNeg, hinlp _ (hinrz x hx), hx, negZero, addZero]
  have hQ2 : ∀ x : (F.obj (biproduct A V)).Carrier,
      (F.map (biproductInr A V)).toFun ((F.obj (biproduct A V)).add x ((F.obj (biproduct A V)).neg
        ((F.map (prj2 A V)).toFun ((F.map (biproductInr A V)).toFun x)))) = (F.obj V).zero := by
    intro x
    rw [AbHom.map_add, homNeg, hinrp, addNeg]
  have hqs : ∀ y : (F.obj V).Carrier,
      (F.obj (biproduct A V)).add ((F.map (prj2 A V)).toFun y) ((F.obj (biproduct A V)).neg
        ((F.map (prj2 A V)).toFun ((F.map (biproductInr A V)).toFun ((F.map (prj2 A V)).toFun y)))) =
        (F.obj (biproduct A V)).zero := by
    intro y
    rw [hinrp, addNeg]
  have hqj : ∀ k : (F.obj (biproduct A V)).Carrier,
      (F.map (biproductInr A V)).toFun k = (F.obj V).zero →
      (F.obj (biproduct A V)).add k ((F.obj (biproduct A V)).neg
        ((F.map (prj2 A V)).toFun ((F.map (biproductInr A V)).toFun k))) = k := by
    intro k hk
    rw [hk, homZero, negZero, addZero]
  exact splitIso (X := dirDeriv F A V) (Y := cr1 F V) (K := cr2 F A V)
    { toFun := fun x => ⟨(F.map (biproductInr A V)).toFun x.1, hinrz x.1 x.2⟩
      map_add := fun x y => Subtype.ext ((F.map (biproductInr A V)).map_add x.1 y.1) }
    { toFun := fun y => ⟨(F.map (prj2 A V)).toFun y.1, hinlp y.1 y.2⟩
      map_add := fun x y => Subtype.ext ((F.map (prj2 A V)).map_add x.1 y.1) }
    { toFun := fun k => ⟨k.1, k.2.1⟩
      map_add := fun _ _ => rfl }
    { toFun := fun x => ⟨(F.obj (biproduct A V)).add x.1 ((F.obj (biproduct A V)).neg
          ((F.map (prj2 A V)).toFun ((F.map (biproductInr A V)).toFun x.1))), hQ1 x.1 x.2, hQ2 x.1⟩
      map_add := fun x y => Subtype.ext
        (qAdd (AbHom.comp (F.map (prj2 A V)) (F.map (biproductInr A V))) x.1 y.1) }
    (fun y => Subtype.ext (hinrp y.1))
    (fun k => Subtype.ext k.2.2)
    (fun y => Subtype.ext (hqs y.1))
    (fun k => Subtype.ext (hqj k.1 k.2.2))
    (fun x => Subtype.ext (addAddNeg (F.obj (biproduct A V))
      ((F.map (prj2 A V)).toFun ((F.map (biproductInr A V)).toFun x.1)) x.1))

theorem redz (F : ContraAbFunctor) (hR : IsReducedContra F) {A B : AbGrp}
    (t : (F.obj B).Carrier) :
    (F.map (AbHom.comp (AbHom.zero zeroGrp B) (AbHom.zero A zeroGrp))).toFun t =
      (F.obj A).zero := by
  rw [mc F, hR ((F.map (AbHom.zero zeroGrp B)).toFun t), homZero]

theorem jinj (F : ContraAbFunctor) (A B : AbGrp) (h2 : IsTrivialAb (cr2 F A B))
    (u w : (F.obj (biproduct A B)).Carrier)
    (hl : (F.map (biproductInl A B)).toFun u = (F.map (biproductInl A B)).toFun w)
    (hr : (F.map (biproductInr A B)).toFun u = (F.map (biproductInr A B)).toFun w) : u = w := by
  have hk := h2 ⟨(F.obj (biproduct A B)).add u ((F.obj (biproduct A B)).neg w),
    by rw [AbHom.map_add, homNeg, hl, addNeg], by rw [AbHom.map_add, homNeg, hr, addNeg]⟩
  exact eqOfSub _ (congrArg Subtype.val hk)

theorem decomp (F : ContraAbFunctor) (hR : IsReducedContra F) (A B : AbGrp)
    (h2 : IsTrivialAb (cr2 F A B)) (z : (F.obj (biproduct A B)).Carrier) :
    z = (F.obj (biproduct A B)).add ((F.map (prj1 A B)).toFun ((F.map (biproductInl A B)).toFun z))
        ((F.map (prj2 A B)).toFun ((F.map (biproductInr A B)).toFun z)) := by
  apply jinj F A B h2
  · have e1 : AbHom.comp (prj1 A B) (biproductInl A B) = AbHom.id A := rfl
    have e2 : AbHom.comp (prj2 A B) (biproductInl A B) =
        AbHom.comp (AbHom.zero zeroGrp B) (AbHom.zero A zeroGrp) := rfl
    rw [AbHom.map_add, ← mc F (prj1 A B) (biproductInl A B),
      ← mc F (prj2 A B) (biproductInl A B), e1, e2, redz F hR, mapIdApp, addZero]
  · have e3 : AbHom.comp (prj1 A B) (biproductInr A B) =
        AbHom.comp (AbHom.zero zeroGrp A) (AbHom.zero B zeroGrp) := rfl
    have e4 : AbHom.comp (prj2 A B) (biproductInr A B) = AbHom.id B := rfl
    rw [AbHom.map_add, ← mc F (prj1 A B) (biproductInr A B),
      ← mc F (prj2 A B) (biproductInr A B), e3, e4, redz F hR, mapIdApp, (F.obj B).zero_add]

def pairHom {A B : AbGrp} (f g : AbHom A B) : AbHom A (biproduct B B) where
  toFun a := (f.toFun a, g.toFun a)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)

def sumHom (B : AbGrp) : AbHom (biproduct B B) B where
  toFun p := B.add p.1 p.2
  map_add x y := add4 B x.1 y.1 x.2 y.2

theorem conj4 (F : ContraAbFunctor) :
    IsReducedContra F → (IsAdditiveContra F ↔ ∀ A B : AbGrp, IsTrivialAb (cr2 F A B)) := by
  intro hR
  constructor
  · intro hadd A B x
    apply Subtype.ext
    have e : AbHom.id (biproduct A B) = AbHom.add (AbHom.comp (biproductInl A B) (prj1 A B))
        (AbHom.comp (biproductInr A B) (prj2 A B)) :=
      homExt (fun p => Prod.ext (addZero A p.1).symm (B.zero_add p.2).symm)
    have h1 := homApp (congrArg F.map e) x.1
    rw [F.map_id, hadd (AbHom.comp (biproductInl A B) (prj1 A B))
      (AbHom.comp (biproductInr A B) (prj2 A B))] at h1
    change x.1 = (F.obj (biproduct A B)).add
      ((F.map (AbHom.comp (biproductInl A B) (prj1 A B))).toFun x.1)
      ((F.map (AbHom.comp (biproductInr A B) (prj2 A B))).toFun x.1) at h1
    have hx1 : (F.map (biproductInl A B)).toFun x.1 = (F.obj A).zero := x.2.1
    have hx2 : (F.map (biproductInr A B)).toFun x.1 = (F.obj B).zero := x.2.2
    rw [mc F, mc F, hx1, hx2, homZero, homZero, (F.obj (biproduct A B)).zero_add] at h1
    exact h1
  · intro h2 A B f g
    apply homExt
    intro y
    show (F.map (AbHom.comp (sumHom B) (pairHom f g))).toFun y =
      (F.obj A).add ((F.map f).toFun y) ((F.map g).toFun y)
    have ep1 : AbHom.comp (prj1 B B) (pairHom f g) = f := homExt (fun _ => rfl)
    have ep2 : AbHom.comp (prj2 B B) (pairHom f g) = g := homExt (fun _ => rfl)
    have es1 : AbHom.comp (sumHom B) (biproductInl B B) = AbHom.id B :=
      homExt (fun b => addZero B b)
    have es2 : AbHom.comp (sumHom B) (biproductInr B B) = AbHom.id B :=
      homExt (fun b => B.zero_add b)
    rw [mc F, decomp F hR B B (h2 B B) ((F.map (sumHom B)).toFun y), AbHom.map_add,
      ← mc F (prj1 B B) (pairHom f g), ← mc F (prj2 B B) (pairHom f g), ep1, ep2,
      ← mc F (sumHom B) (biproductInl B B), ← mc F (sumHom B) (biproductInr B B), es1, es2,
      mapIdApp]

theorem conj5 : ∀ (K A : AbGrp), IsTrivialAb (cr1 (constContra K) A) :=
  fun _ _ x => Subtype.ext x.2

theorem bipDecomp (A B : AbGrp) (p : (biproduct A B).Carrier) :
    p = (biproduct A B).add (p.1, B.zero) (A.zero, p.2) :=
  Prod.ext (addZero A p.1).symm (B.zero_add p.2).symm

theorem dualZero (A B : AbGrp) (φ : AbHom (biproduct A B) intGrp)
    (hl : AbHom.comp φ (biproductInl A B) = AbHom.zero A intGrp)
    (hr : AbHom.comp φ (biproductInr A B) = AbHom.zero B intGrp) :
    φ = AbHom.zero (biproduct A B) intGrp := by
  apply homExt
  intro p
  have h1 := homApp hl p.1
  have h2 := homApp hr p.2
  change φ.toFun (p.1, B.zero) = intGrp.zero at h1
  change φ.toFun (A.zero, p.2) = intGrp.zero at h2
  show φ.toFun p = intGrp.zero
  exact ((congrArg φ.toFun (bipDecomp A B p)).trans (φ.map_add (p.1, B.zero) (A.zero, p.2))).trans
    ((congr (congrArg intGrp.add h1) h2).trans (intGrp.zero_add _))

theorem conj6 : IsNontrivialAb (cr1 dualIntFunctor intGrp) ∧
      ∀ A B : AbGrp, IsTrivialAb (cr2 dualIntFunctor A B) := by
  constructor
  · refine ⟨⟨AbHom.id intGrp, rfl⟩, fun h => ?_⟩
    have h1 := congrArg
      (fun x : (cr1 dualIntFunctor intGrp).Carrier => AbHom.toFun x.1 (1 : Int)) h
    change (1 : Int) = 0 at h1
    exact absurd h1 (by decide)
  · intro A B x
    exact Subtype.ext (dualZero A B x.1 x.2.1 x.2.2)

theorem bilinExt {A : AbGrp} {β γ : BilinInt A} (h : ∀ x y, β.eval x y = γ.eval x y) :
    β = γ := by
  obtain ⟨e1, l1, r1⟩ := β
  obtain ⟨e2, l2, r2⟩ := γ
  have e : e1 = e2 := funext (fun x => funext (fun y => h x y))
  subst e
  rfl

def betaEx : BilinInt (biproduct intGrp intGrp) where
  eval x y := Int.mul x.1 y.2
  add_left x y z := Int.add_mul x.1 y.1 z.2
  add_right x y z := Int.mul_add x.1 y.2 z.2

theorem conj7a : IsNontrivialAb (cr2 bilinIntFunctor intGrp intGrp) := by
  refine ⟨⟨betaEx, bilinExt (fun x _ => Int.mul_zero x), bilinExt (fun _ y => Int.zero_mul y)⟩,
    fun h => ?_⟩
  have h1 := congrArg (fun z : (cr2 bilinIntFunctor intGrp intGrp).Carrier =>
    BilinInt.eval z.1 ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))) h
  change (1 : Int) = 0 at h1
  exact absurd h1 (by decide)

def mk3 (A B C : AbGrp) (a : A.Carrier) (b : B.Carrier) (c : C.Carrier) :
    (biproduct (biproduct A B) C).Carrier := ((a, b), c)

theorem bilin3 (A B C : AbGrp) (β : BilinInt (biproduct (biproduct A B) C))
    (hAB : ∀ (a : A.Carrier) (b : B.Carrier) (a' : A.Carrier) (b' : B.Carrier),
      β.eval (mk3 A B C a b C.zero) (mk3 A B C a' b' C.zero) = 0)
    (hAC : ∀ (a : A.Carrier) (c : C.Carrier) (a' : A.Carrier) (c' : C.Carrier),
      β.eval (mk3 A B C a B.zero c) (mk3 A B C a' B.zero c') = 0)
    (hBC : ∀ (b : B.Carrier) (c : C.Carrier) (b' : B.Carrier) (c' : C.Carrier),
      β.eval (mk3 A B C A.zero b c) (mk3 A B C A.zero b' c') = 0)
    (a : A.Carrier) (b : B.Carrier) (c : C.Carrier)
    (a' : A.Carrier) (b' : B.Carrier) (c' : C.Carrier) :
    β.eval (mk3 A B C a b c) (mk3 A B C a' b' c') = 0 := by
  have hd : ∀ (a : A.Carrier) (b : B.Carrier) (c : C.Carrier),
      mk3 A B C a b c = (biproduct (biproduct A B) C).add
        ((biproduct (biproduct A B) C).add (mk3 A B C a B.zero C.zero) (mk3 A B C A.zero b C.zero))
        (mk3 A B C A.zero B.zero c) := by
    intro a b c
    exact Prod.ext (Prod.ext
      (show a = A.add (A.add a A.zero) A.zero by rw [addZero, addZero])
      (show b = B.add (B.add B.zero b) B.zero by rw [addZero, B.zero_add]))
      (show c = C.add (C.add C.zero C.zero) c by rw [C.zero_add, C.zero_add])
  rw [hd a b c, hd a' b' c']
  simp only [BilinInt.add_left, BilinInt.add_right, hAB, hAC, hBC, Int.add_zero]

theorem conj7b (A B C : AbGrp) : IsTrivialAb (cr3 bilinIntFunctor A B C) := by
  intro x
  apply Subtype.ext
  apply bilinExt
  intro u v
  obtain ⟨⟨a, b⟩, c⟩ := u
  obtain ⟨⟨a', b'⟩, c'⟩ := v
  exact bilin3 A B C x.1
    (fun a b a' b' => congrArg (fun γ : BilinInt (biproduct A B) => γ.eval (a, b) (a', b')) x.2.1)
    (fun a c a' c' => congrArg (fun γ : BilinInt (biproduct A C) => γ.eval (a, c) (a', c')) x.2.2.1)
    (fun b c b' c' => congrArg (fun γ : BilinInt (biproduct B C) => γ.eval (b, c) (b', c')) x.2.2.2)
    a b c a' b' c'

theorem conj8 : ∀ (T : DeltaFunctor) {A B C : AbGrp} (ses : ShortExactSeq A B C),
      (∀ c : ((T.obj 0).obj C).Carrier,
        ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c) ↔
      (∀ c : ((T.obj 0).obj C).Carrier,
        (T.delta 0 ses).toFun c = ((T.obj 1).obj A).zero) := by
  intro T A B C ses
  exact ⟨fun h c => (T.exact_right 0 ses c).mpr (h c),
    fun h c => (T.exact_right 0 ses c).mp (h c)⟩

theorem conj9 : ∀ (T : DeltaFunctor) (A : AbGrp),
      IsTrivialAb ((T.obj 1).obj A) →
        ∀ {B C : AbGrp} (ses : ShortExactSeq A B C) (c : ((T.obj 0).obj C).Carrier),
          ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c := by
  intro T A hA B C ses c
  exact (T.exact_right 0 ses c).mp (hA _)

theorem conj10 : ∀ (T : DeltaFunctor) {A I Q : AbGrp} (ses : ShortExactSeq A I Q),
      IsTrivialAb ((T.obj 1).obj I) →
        (∀ a : ((T.obj 1).obj A).Carrier,
          ∃ q : ((T.obj 0).obj Q).Carrier, (T.delta 0 ses).toFun q = a) ∧
        (∀ q : ((T.obj 0).obj Q).Carrier,
          (T.delta 0 ses).toFun q = ((T.obj 1).obj A).zero ↔
            ∃ x : ((T.obj 0).obj I).Carrier, ((T.obj 0).map ses.p).toFun x = q) := by
  intro T A I Q ses hI
  exact ⟨fun a => (T.exact_left 0 ses a).mp (hI _), fun q => T.exact_right 0 ses q⟩

theorem conj11 : ∀ (T : DeltaFunctor) (n : Nat) {A I Q : AbGrp} (ses : ShortExactSeq A I Q),
      IsTrivialAb ((T.obj n).obj I) →
      IsTrivialAb ((T.obj (n + 1)).obj I) →
        (∀ q₁ q₂ : ((T.obj n).obj Q).Carrier,
          (T.delta n ses).toFun q₁ = (T.delta n ses).toFun q₂ → q₁ = q₂) ∧
        (∀ a : ((T.obj (n + 1)).obj A).Carrier,
          ∃ q : ((T.obj n).obj Q).Carrier, (T.delta n ses).toFun q = a) := by
  intro T n A I Q ses h1 h2
  constructor
  · intro q1 q2 h
    have hk : (T.delta n ses).toFun (((T.obj n).obj Q).add q1 (((T.obj n).obj Q).neg q2)) =
        ((T.obj (n + 1)).obj A).zero := by
      rw [AbHom.map_add, homNeg, h, addNeg]
    obtain ⟨b, hb⟩ := (T.exact_right n ses _).mp hk
    rw [h1 b, homZero] at hb
    exact eqOfSub _ hb.symm
  · intro a
    exact (T.exact_left n ses a).mp (h2 _)

theorem tt {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) (h : A.add a a = A.zero) :
    B.add (f.toFun a) (f.toFun a) = B.zero := by
  rw [← f.map_add, h, homZero]

def twoTorF : AddFunctor where
  obj := twoTorsionGrp
  map f := { toFun := fun x => ⟨f.toFun x.1, tt f x.1 x.2⟩
             map_add := fun x y => Subtype.ext (f.map_add x.1 y.1) }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add_hom _ _ := rfl

theorem modTwoWD {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) (h : modTwoRel A x y) :
    modTwoRel B (f.toFun x) (f.toFun y) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨f.toFun z, by rw [← homNeg, ← f.map_add, hz, f.map_add]⟩

def modTwoMap {A B : AbGrp} (f : AbHom A B) : AbHom (modTwoGrp A) (modTwoGrp B) where
  toFun := Quotient.lift (fun a => Quotient.mk (modTwoSetoid B) (f.toFun a))
    (fun x y h => Quotient.sound (modTwoWD f x y h))
  map_add x y := Quotient.inductionOn₂ x y (fun a b =>
    congrArg (Quotient.mk (modTwoSetoid B)) (f.map_add a b))

def modTwoF : AddFunctor where
  obj := modTwoGrp
  map f := modTwoMap f
  map_id _ := homExt (fun x => Quotient.inductionOn x (fun _ => rfl))
  map_comp _ _ := homExt (fun x => Quotient.inductionOn x (fun _ => rfl))
  map_add_hom _ _ := homExt (fun x => Quotient.inductionOn x (fun _ => rfl))

def zeroF : AddFunctor where
  obj _ := zeroGrp
  map _ := AbHom.zero zeroGrp zeroGrp
  map_id _ := homExt (fun _ => pu _ _)
  map_comp _ _ := rfl
  map_add_hom _ _ := rfl

def Tobj : Nat → AddFunctor
  | 0 => twoTorF
  | 1 => modTwoF
  | _ + 2 => zeroF

theorem d0ex {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier) :
    ∃ a, ses.i.toFun a =
      B.add (Classical.choose (ses.p_surj c.1)) (Classical.choose (ses.p_surj c.1)) :=
  (ses.exact _).mp (by rw [ses.p.map_add, Classical.choose_spec (ses.p_surj c.1)]; exact c.2)

noncomputable def d0fun {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (c : (twoTorsionGrp C).Carrier) : (modTwoGrp A).Carrier :=
  Quotient.mk (modTwoSetoid A) (Classical.choose (d0ex ses c))

theorem d0spec {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier)
    (b : B.Carrier) (a : A.Carrier) (hb : ses.p.toFun b = c.1)
    (ha : ses.i.toFun a = B.add b b) :
    d0fun ses c = Quotient.mk (modTwoSetoid A) a := by
  have hb0 := Classical.choose_spec (ses.p_surj c.1)
  have ha0 := Classical.choose_spec (d0ex ses c)
  obtain ⟨a2, ha2⟩ := (ses.exact (B.add (Classical.choose (ses.p_surj c.1)) (B.neg b))).mp
    (by rw [ses.p.map_add, homNeg, hb, hb0, addNeg])
  apply Quotient.sound
  refine ⟨a2, ?_⟩
  apply ses.i_inj
  rw [ses.i.map_add, ses.i.map_add, homNeg, ha0, ha, ha2, subAdd]

noncomputable def delta0 {A B C : AbGrp} (ses : ShortExactSeq A B C) :
    AbHom (twoTorsionGrp C) (modTwoGrp A) where
  toFun := d0fun ses
  map_add x y := by
    obtain ⟨bx, hbx⟩ := ses.p_surj x.1
    obtain ⟨bz, hbz⟩ := ses.p_surj y.1
    obtain ⟨ax, hax⟩ := (ses.exact (B.add bx bx)).mp (by rw [ses.p.map_add, hbx]; exact x.2)
    obtain ⟨az, haz⟩ := (ses.exact (B.add bz bz)).mp (by rw [ses.p.map_add, hbz]; exact y.2)
    rw [d0spec ses x bx ax hbx hax, d0spec ses y bz az hbz haz]
    exact d0spec ses _ (B.add bx bz) (A.add ax az)
      (by show ses.p.toFun (B.add bx bz) = C.add x.1 y.1; rw [ses.p.map_add, hbx, hbz])
      (by rw [ses.i.map_add, hax, haz]; exact add4 B _ _ _ _)

noncomputable def Tdelta (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C) :
    AbHom ((Tobj n).obj C) ((Tobj (n + 1)).obj A) :=
  match n with
  | 0 => delta0 ses
  | _ + 1 => AbHom.zero _ _

theorem lez {A B C : AbGrp} (ses : ShortExactSeq A B C) (a₁ a₂ : (twoTorsionGrp A).Carrier)
    (h : (twoTorF.map ses.i).toFun a₁ = (twoTorF.map ses.i).toFun a₂) : a₁ = a₂ :=
  Subtype.ext (ses.i_inj a₁.1 a₂.1 (congrArg Subtype.val h))

theorem em0 {A B C : AbGrp} (ses : ShortExactSeq A B C) (b : (twoTorsionGrp B).Carrier) :
    (twoTorF.map ses.p).toFun b = (twoTorsionGrp C).zero ↔
      ∃ a, (twoTorF.map ses.i).toFun a = b := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (ses.exact b.1).mp (congrArg Subtype.val h)
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    apply ses.i_inj
    show ses.i.toFun (A.add a a) = ses.i.toFun A.zero
    rw [ses.i.map_add, ha, homZero]
    exact b.2
  · rintro ⟨a, rfl⟩
    exact Subtype.ext ((ses.exact (ses.i.toFun a.1)).mpr ⟨a.1, rfl⟩)

theorem em1 {A B C : AbGrp} (ses : ShortExactSeq A B C) (b : (modTwoGrp B).Carrier) :
    (modTwoMap ses.p).toFun b = (modTwoGrp C).zero ↔ ∃ a, (modTwoMap ses.i).toFun a = b := by
  constructor
  · refine Quotient.inductionOn b (fun b0 => ?_)
    intro h
    have h' : Quotient.mk (modTwoSetoid C) (ses.p.toFun b0) =
        Quotient.mk (modTwoSetoid C) C.zero := h
    obtain ⟨z, hz⟩ := Quotient.exact h'
    obtain ⟨w, hw⟩ := ses.p_surj z
    obtain ⟨a, ha⟩ := (ses.exact (B.add b0 (B.add (B.neg w) (B.neg w)))).mp (by
      rw [negZero, addZero] at hz
      rw [ses.p.map_add, ses.p.map_add, homNeg, hw, hz, ← negAdd, addNeg])
    refine ⟨Quotient.mk _ a, Quotient.sound ⟨B.neg w, ?_⟩⟩
    show B.add (ses.i.toFun a) (B.neg b0) = B.add (B.neg w) (B.neg w)
    rw [ha, B.add_comm b0, B.add_assoc, addNeg, addZero]
  · rintro ⟨a, rfl⟩
    refine Quotient.inductionOn a (fun a0 => ?_)
    exact Quotient.sound ⟨C.zero, by
      show C.add (ses.p.toFun (ses.i.toFun a0)) (C.neg C.zero) = C.add C.zero C.zero
      rw [(ses.exact (ses.i.toFun a0)).mpr ⟨a0, rfl⟩, negZero]⟩

theorem emAll (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (b : ((Tobj n).obj B).Carrier) :
    ((Tobj n).map ses.p).toFun b = ((Tobj n).obj C).zero ↔
      ∃ a, ((Tobj n).map ses.i).toFun a = b := by
  match n, b with
  | 0, b => exact em0 ses b
  | 1, b => exact em1 ses b
  | _ + 2, b => exact ⟨fun _ => ⟨zeroGrp.zero, pu _ _⟩, fun _ => pu _ _⟩

theorem er0 {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier) :
    (delta0 ses).toFun c = (modTwoGrp A).zero ↔ ∃ b, (twoTorF.map ses.p).toFun b = c := by
  constructor
  · intro h
    obtain ⟨b0, hb0⟩ := ses.p_surj c.1
    obtain ⟨a0, ha0⟩ := (ses.exact (B.add b0 b0)).mp (by rw [ses.p.map_add, hb0]; exact c.2)
    have hd : Quotient.mk (modTwoSetoid A) a0 = Quotient.mk (modTwoSetoid A) A.zero :=
      (d0spec ses c b0 a0 hb0 ha0).symm.trans h
    obtain ⟨z, hz⟩ := Quotient.exact hd
    rw [negZero, addZero] at hz
    refine ⟨⟨B.add b0 (B.neg (ses.i.toFun z)), ?_⟩, Subtype.ext ?_⟩
    · show B.add (B.add b0 (B.neg (ses.i.toFun z))) (B.add b0 (B.neg (ses.i.toFun z))) = B.zero
      rw [← subAdd, ← ses.i.map_add, ← hz, ha0, addNeg]
    · show ses.p.toFun (B.add b0 (B.neg (ses.i.toFun z))) = c.1
      rw [ses.p.map_add, homNeg, (ses.exact (ses.i.toFun z)).mpr ⟨z, rfl⟩, negZero, addZero, hb0]
  · rintro ⟨b, hb⟩
    have hb' : ses.p.toFun b.1 = c.1 := congrArg Subtype.val hb
    exact d0spec ses c b.1 A.zero hb' (by rw [homZero]; exact b.2.symm)

theorem modSurj {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (modTwoGrp C).Carrier) :
    ∃ b, (modTwoMap ses.p).toFun b = c := by
  refine Quotient.inductionOn c (fun c0 => ?_)
  obtain ⟨b0, hb0⟩ := ses.p_surj c0
  exact ⟨Quotient.mk _ b0, congrArg (Quotient.mk (modTwoSetoid C)) hb0⟩

theorem erAll (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (c : ((Tobj n).obj C).Carrier) :
    (Tdelta n ses).toFun c = ((Tobj (n + 1)).obj A).zero ↔
      ∃ b, ((Tobj n).map ses.p).toFun b = c := by
  match n, c with
  | 0, c => exact er0 ses c
  | 1, c => exact ⟨fun _ => modSurj ses c, fun _ => pu _ _⟩
  | _ + 2, c => exact ⟨fun _ => ⟨zeroGrp.zero, pu _ _⟩, fun _ => pu _ _⟩

theorem el0 {A B C : AbGrp} (ses : ShortExactSeq A B C) (a : (modTwoGrp A).Carrier) :
    (modTwoMap ses.i).toFun a = (modTwoGrp B).zero ↔ ∃ c, (delta0 ses).toFun c = a := by
  refine Quotient.inductionOn a (fun a0 => ?_)
  constructor
  · intro h
    have h' : Quotient.mk (modTwoSetoid B) (ses.i.toFun a0) =
        Quotient.mk (modTwoSetoid B) B.zero := h
    obtain ⟨z, hz⟩ := Quotient.exact h'
    rw [negZero, addZero] at hz
    refine ⟨⟨ses.p.toFun z, ?_⟩, d0spec ses _ z a0 rfl hz⟩
    show C.add (ses.p.toFun z) (ses.p.toFun z) = C.zero
    rw [← ses.p.map_add, ← hz]
    exact (ses.exact (ses.i.toFun a0)).mpr ⟨a0, rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨b0, hb0⟩ := ses.p_surj c.1
    obtain ⟨a1, ha1⟩ := (ses.exact (B.add b0 b0)).mp (by rw [ses.p.map_add, hb0]; exact c.2)
    have h1 : Quotient.mk (modTwoSetoid A) a0 = Quotient.mk (modTwoSetoid A) a1 :=
      hc.symm.trans (d0spec ses c b0 a1 hb0 ha1)
    rw [h1]
    exact Quotient.sound ⟨b0, by
      show B.add (ses.i.toFun a1) (B.neg B.zero) = B.add b0 b0
      rw [ha1, negZero, addZero]⟩

theorem elAll (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (a : ((Tobj (n + 1)).obj A).Carrier) :
    ((Tobj (n + 1)).map ses.i).toFun a = ((Tobj (n + 1)).obj B).zero ↔
      ∃ c, (Tdelta n ses).toFun c = a := by
  match n, a with
  | 0, a => exact el0 ses a
  | 1, a => exact ⟨fun _ => ⟨(modTwoGrp C).zero, pu _ _⟩, fun _ => pu _ _⟩
  | _ + 2, a => exact ⟨fun _ => ⟨zeroGrp.zero, pu _ _⟩, fun _ => pu _ _⟩

noncomputable def Tdf : DeltaFunctor where
  obj := Tobj
  delta := @Tdelta
  left_exact_zero := fun ses a₁ a₂ h => lez ses a₁ a₂ h
  exact_mid := fun n _ _ _ ses b => emAll n ses b
  exact_right := fun n _ _ _ ses c => erAll n ses c
  exact_left := fun n _ _ _ ses a => elAll n ses a

theorem part3 : ∃ T : DeltaFunctor,
      (∀ A : AbGrp, (T.obj 0).obj A = twoTorsionGrp A ∧ (T.obj 1).obj A = modTwoGrp A) ∧
      (∃ c : ((T.obj 0).obj zmod2Grp).Carrier,
        (T.delta 0 doubleIntSES).toFun c ≠ ((T.obj 1).obj intGrp).zero) ∧
      (IsNontrivialAb zmod3Grp ∧ IsTrivialAb ((T.obj 1).obj zmod3Grp)) := by
  refine ⟨Tdf, fun A => ⟨rfl, rfl⟩, ⟨⟨true, rfl⟩, ?_⟩, ⟨⟨1, by decide⟩, ?_⟩, ?_⟩
  · intro h
    have h2 : Quotient.mk (modTwoSetoid intGrp) (1 : Int) =
        Quotient.mk (modTwoSetoid intGrp) (0 : Int) :=
      (d0spec doubleIntSES ⟨true, rfl⟩ (1 : Int) (1 : Int) rfl rfl).symm.trans h
    obtain ⟨z, hz⟩ := Quotient.exact h2
    have hw : ∃ w : Int, (1 : Int) + -0 = w + w := ⟨z, hz⟩
    obtain ⟨w, hw⟩ := hw
    omega
  · intro h
    have h1 := congrArg Fin.val h
    exact absurd h1 (by decide)
  · intro x
    refine Quotient.inductionOn x (fun x0 => ?_)
    apply Quotient.sound
    refine ⟨⟨(2 * x0.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    apply Fin.ext
    show (x0.val + (3 - 0) % 3) % 3 = ((2 * x0.val) % 3 + (2 * x0.val) % 3) % 3
    omega

end OMA.P311144

theorem OMA.solution : type_of% @OMA.S_mo_311144.main :=
  ⟨OMA.P311144.conj1, OMA.P311144.conj2, OMA.P311144.conj3, OMA.P311144.conj4,
    OMA.P311144.conj5, OMA.P311144.conj6, ⟨OMA.P311144.conj7a, OMA.P311144.conj7b⟩,
    OMA.P311144.conj8, OMA.P311144.conj9, OMA.P311144.conj10, OMA.P311144.conj11,
    OMA.P311144.part3⟩
