import OMAStatements.S_mo_207758
import Mathlib

-- Problem: mo-207758
-- Upstream: https://mathoverflow.net/questions/207758
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207758
open OMA.S_mo_207758
variable {H G : Grp}

def liftHom (p : GrpHom H G) : NerveMap H G where
  f1 := p.toFun
  f2 := fun q => (p.toFun q.1, p.toFun q.2)
  s0_comm := p.map_one
  d0_comm := fun _ _ => rfl
  d1_comm := fun x y => (p.map_mul x y).symm
  d2_comm := fun _ _ => rfl
  s0_2_comm := fun x => congrArg (fun t => (t, p.toFun x)) p.map_one
  s1_2_comm := fun x => congrArg (fun t => (p.toFun x, t)) p.map_one

theorem based {f g : NerveMap H G} (h : f.f1 = g.f1) : NerveBasedHtpy f g :=
  ⟨⟨G.one, f.f1, fun x => G.mul_one _, fun x => by rw [G.one_mul, h]⟩, rfl⟩

theorem same {f g : NerveMap H G} (h : f.f1 = g.f1) : NerveFreeHtpy f g :=
  (based h).elim fun t _ => ⟨t⟩

theorem conj {f g : NerveMap H G} :
    NerveFreeHtpy f g ↔ HomConj (nervePi1 f) (nervePi1 g) := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.h0, fun x => (t.lower_tri x).trans (t.upper_tri x).symm⟩
  · rintro ⟨z, h⟩
    exact ⟨⟨z, fun x => G.mul z (g.f1 x), h, fun _ => rfl⟩⟩

theorem bij {A B : Type} (f : A → B) (g : B → A)
    (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y) : IsBijective f :=
  ⟨fun x y h => (l x).symm.trans ((congrArg g h).trans (l y)), fun y => ⟨g y, r y⟩⟩

theorem quotBij {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (g : B → A)
    (hf : ∀ x y, R x y → S (f x) (f y))
    (hg : ∀ x y, S x y → R (g x) (g y))
    (l : ∀ x, R (g (f x)) x) (r : ∀ y, S (f (g y)) y) :
    ∃ F : Quot R → Quot S, (∀ x, F (Quot.mk R x) = Quot.mk S (f x)) ∧ IsBijective F := by
  refine ⟨Quot.lift (fun x => Quot.mk S (f x)) (fun x y h => Quot.sound (hf x y h)),
    fun _ => rfl, bij _ (Quot.lift (fun y => Quot.mk R (g y))
      (fun x y h => Quot.sound (hg x y h))) ?_ ?_⟩
  · exact Quot.ind fun x => Quot.sound (l x)
  · exact Quot.ind fun y => Quot.sound (r y)

def undo (t : G.Carrier) (x : G.Carrier) := G.mul (G.inv t) (G.mul x t)

theorem cancelTrack {f : NerveMap G G} (t : NerveHtpy f (nerveId G)) (x : G.Carrier) :
    undo (G := G) t.h0 (f.f1 x) = x := by
  unfold undo
  rw [t.lower_tri, ← t.upper_tri, ← G.mul_assoc, G.mul_left_inv, G.one_mul]
  rfl

def auto (e : NerveSelfEquiv G) : GrpAut G := by
  let f := nervePi1 e.toMap
  let g := fun x => undo (G := G) e.left_htpy.h0 (e.invMap.f1 x)
  have l : ∀ x, g (f.toFun x) = x := cancelTrack e.left_htpy
  have inj : ∀ x y, f.toFun x = f.toFun y → x = y :=
    fun x y h => (l x).symm.trans ((congrArg g h).trans (l y))
  have r : ∀ x, f.toFun (g x) = x := by
    intro x
    let t := e.right_htpy
    let y := G.mul (G.inv t.h0) (G.mul x t.h0)
    have hy : f.toFun (e.invMap.f1 y) = x := by
      have a : G.mul (f.toFun (e.invMap.f1 y)) t.h0 = G.mul t.h0 y :=
        (t.lower_tri y).trans (t.upper_tri y).symm
      unfold y at a
      rw [← G.mul_assoc t.h0, G.mul_right_inv, G.one_mul] at a
      have b := congrArg (fun v => G.mul v (G.inv t.h0)) a
      rwa [G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one, G.mul_one] at b
    rw [← hy, l]
  refine ⟨f, ⟨g, inj _ _ ?_, fun x y => inj _ _ ?_⟩, l, r⟩
  · rw [r, f.map_one]
  · rw [r, f.map_mul, r, r]

def trivialTrack {f : NerveMap G G} (h : ∀ x, f.f1 x = x) :
    NerveHtpy f (nerveId G) :=
  ⟨G.one, id, fun x => (G.mul_one _).trans (h x), fun x => G.one_mul x⟩

def self (a : GrpAut G) : NerveSelfEquiv G :=
  ⟨liftHom a.toHom, liftHom a.invHom, trivialTrack a.left_inv, trivialTrack a.right_inv⟩

theorem innerOfEq {a b : GrpAut G} (h : a.toHom.toFun = b.toHom.toFun) :
    AutInnerEquiv a b :=
  ⟨G.one, fun x => by rw [G.mul_one, G.one_mul, h]⟩

def centerMap (t : NerveHtpy (nerveId G) (nerveId G)) : Center G :=
  ⟨t.h0, fun x => (t.lower_tri x).trans (t.upper_tri x).symm⟩

def track (z : Center G) : NerveHtpy (nerveId G) (nerveId G) :=
  ⟨z.val, fun x => G.mul z.val x, z.property, fun _ => rfl⟩

def product (x y : Bool × Fin 3) : Bool × Fin 3 :=
  (xor x.1 y.1, x.2 + if x.1 then -y.2 else y.2)

def symThree : Grp where
  Carrier := Bool × Fin 3
  one := (false, 0)
  mul := product
  inv := fun x => (x.1, if x.1 then x.2 else -x.2)
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

theorem central (z : Center symThree) : z.val = symThree.one := by
  have h : ∀ a : Bool × Fin 3, product (true,0) a = product a (true,0) →
      product (false,1) a = product a (false,1) → a = (false,0) := by decide
  exact h z.val (z.property (true,0)) (z.property (false,1))

def cocycle : MapToKA2 z2Grp z2Ab where
  c2 := fun x y => x && y
  s0_deg := by unfold z2Grp z2Ab; decide
  s1_deg := by unfold z2Grp z2Ab; decide
  d3_cond := by unfold z2Grp z2Ab; decide

def twist : ProdSelfMap z2Grp z2Ab where
  onBase := nerveId z2Grp
  onFiber := fun x y a => xor (x && y) a
  fiber_s0 := by unfold z2Grp z2Ab; decide
  fiber_s1 := by unfold z2Grp z2Ab; decide
  fiber_d3 := by unfold z2Grp z2Ab; decide

theorem obstruction (b : Bool → Bool) (h : b false = false) :
    true ≠ xor (b true) (xor (b false) (b true)) := by
  rw [h]
  cases b true <;> decide

end OMA.Aux_mo_207758

open OMA.S_mo_207758 OMA.Aux_mo_207758

theorem OMA.solution : type_of% @OMA.S_mo_207758.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro H G
    constructor
    · have well : ∀ f g : NerveMap H G, NerveBasedHtpy f g → nervePi1 f = nervePi1 g := by
        rintro f g ⟨t, ht⟩
        have h : f.f1 = g.f1 := by
          funext x
          have a := (t.lower_tri x).trans (t.upper_tri x).symm
          rwa [ht, G.mul_one, G.one_mul] at a
        cases f
        cases g
        dsimp only at h
        cases h
        rfl
      refine ⟨Quot.lift nervePi1 well, fun _ => rfl,
        bij _ (fun p => Quot.mk _ (liftHom p)) ?_ (fun _ => rfl)⟩
      exact Quot.ind fun f => Quot.sound (based (f := liftHom (nervePi1 f)) (g := f) rfl)
    · exact quotBij (R := @NerveFreeHtpy H G) (S := @HomConj H G) nervePi1 liftHom
        (fun _ _ => conj.mp) (fun x y => (conj (f := liftHom x) (g := liftHom y)).mpr)
        (fun _ => same rfl) (fun _ => ⟨G.one, fun _ => (G.mul_one _).trans (G.one_mul _).symm⟩)
  · intro G
    obtain ⟨d, hd, hb⟩ := quotBij (R := @NerveSelfEquivRel G) (S := @AutInnerEquiv G)
      auto self (fun x y => (conj (f := x.toMap) (g := y.toMap)).mp)
      (fun x y => (conj (f := (self x).toMap) (g := (self y).toMap)).mpr)
      (fun x => same (f := (self (auto x)).toMap) (g := x.toMap) rfl)
      (fun _ => innerOfEq rfl)
    refine ⟨d, hb, ?_, fun _ _ hi x y h => hi x y (hb.1 _ _ h)⟩
    intro x y
    refine ⟨auto x, auto y, hd x, hd y, ?_⟩
    intro z hz
    rw [hd]
    apply Quot.sound
    apply innerOfEq
    exact congrArg NerveMap.f1 hz
  · intro G
    refine ⟨centerMap, fun _ => rfl, bij _ track ?_ (fun _ => rfl)⟩
    rintro ⟨z, d, l, u⟩
    have h : (fun x => G.mul z x) = d := funext u
    cases h
    rfl
  · exact ⟨symThree, ⟨(true,0), (false,1), by change product (true,0) (false,1) ≠ product (false,1) (true,0); decide⟩, central, fun t => central (centerMap t)⟩
  · refine ⟨track (G := z2TorusGrp) ⟨(1,0), ?_⟩, ?_⟩
    · intro x
      exact Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
    · exact fun h => absurd (congrArg Prod.fst h) (by decide : (1 : Int) ≠ 0)
  · refine ⟨cocycle, ?_⟩
    rintro ⟨b,h,e⟩
    exact obstruction b h (e true true)
  · refine ⟨twist, ?_, rfl, (by intro a; cases a <;> rfl), ?_⟩
    · have h : (prodSelfComp twist twist).onFiber = (prodSelfId z2Grp z2Ab).onFiber := by
        funext x y a
        change xor (x && y) (xor (x && y) a) = a
        cases (x && y) <;> cases a <;> rfl
      have extFiber : ∀ p q : ProdSelfMap z2Grp z2Ab,
          p.onBase = q.onBase → p.onFiber = q.onFiber → p = q := by
        rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl rfl
        rfl
      exact extFiber _ _ rfl h
    · rintro ⟨_,b,h,e⟩
      exact obstruction b h (e true true false)
