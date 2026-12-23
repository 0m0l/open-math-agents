import OMAStatements.S_mo_460837
import Mathlib

-- Problem: mo-460837
-- Upstream: https://mathoverflow.net/questions/460837
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_460837
open OMA.S_mo_460837
variable {A B C : AbGroup}

theorem extH {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem az (G : AbGroup) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem diff (G : AbGroup) (x y : G.carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun t => G.add t y) h
    rwa [G.add_assoc, G.add_left_neg, az, G.zero_add] at e
  · rintro rfl
    rw [G.add_comm, G.add_left_neg]

theorem mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at e
  exact e.symm

theorem mn (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h := f.map_add (A.neg x) x
  rw [A.add_left_neg, mz] at h
  have e := congrArg (fun t => B.add t (B.neg (f.toFun x))) h
  rw [B.zero_add, B.add_assoc, (diff B _ _).mpr rfl, az] at e
  exact e.symm

def sph (d n : Nat) (A : AbGroup) (h : (n == 0 || n == d) = true) :
    AbIso (Homology (sphereComplex d A) n) A := by
  let G := sphereComplex d A
  suffices AbIso (Homology G n) (G.obj n) by
    have e : G.obj n = A := by simp [G, sphereComplex, h, sphereObj]
    exact Eq.mp (congrArg (AbIso (Homology G n)) e) this
  have cyc : ∀ x, (CycleSubgroup G n).mem x := by
    cases n
    · exact fun _ => trivial
    · exact fun _ => rfl
  let q := Quot.mk (QuotRel (BoundarySubgroup G n))
  refine ⟨⟨Quot.lift (fun z : (CycleSubgroup G n).toAbGroup.carrier => z.val) ?_, ?_⟩,
    ⟨fun x => q ⟨x, cyc x⟩, fun _ _ => rfl⟩, ?_, fun _ => rfl⟩
  · rintro a b ⟨y, hy⟩
    exact (diff (G.obj n) a.val b.val).mp hy.symm
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  · intro x
    induction x using Quot.ind
    rfl

def incl (A B : AbGroup) : AbHom A (AbProd A B) :=
  ⟨fun x => (x, B.zero), fun _ _ => Prod.ext rfl (B.zero_add _).symm⟩
def incr (A B : AbGroup) : AbHom B (AbProd A B) :=
  ⟨fun x => (A.zero, x), fun _ _ => Prod.ext (A.zero_add _).symm rfl⟩

def joinH (f : AbHom B A) (g : AbHom C A) : AbHom (AbProd B C) A :=
  ⟨fun x => A.add (f.toFun x.1) (g.toFun x.2), by
    intro x y
    change A.add (f.toFun (B.add x.1 y.1)) (g.toFun (C.add x.2 y.2)) = _
    rw [f.map_add, g.map_add, A.add_assoc, ← A.add_assoc (f.toFun y.1),
      A.add_comm (f.toFun y.1), A.add_assoc, A.add_assoc]⟩

def pairH (f : AbHom A B) (g : AbHom A C) : AbHom A (AbProd B C) :=
  ⟨fun x => (f.toFun x, g.toFun x), fun x y => Prod.ext (f.map_add x y) (g.map_add x y)⟩

def projL (B C : AbGroup) : AbHom (AbProd B C) B := ⟨fun x => x.1, fun _ _ => rfl⟩
def projR (B C : AbGroup) : AbHom (AbProd B C) C := ⟨fun x => x.2, fun _ _ => rfl⟩

open AbHom in
def alg (i : AbIso B A) (j : AbIso C A) :
    AbHom (AbProd B C) A ≃ AbHom A A × AbHom A A where
  toFun f := (comp f (comp (incl B C) i.invHom), comp f (comp (incr B C) j.invHom))
  invFun p := joinH (comp p.1 i.toHom) (comp p.2 j.toHom)
  left_inv f := by
    apply extH
    rintro ⟨x,y⟩
    dsimp only [joinH, comp, incl, incr]
    rw [i.left_inv, j.left_inv]
    exact (f.map_add (x,C.zero) (B.zero,y)).symm.trans (congrArg f.toFun (Prod.ext (az B x) (C.zero_add y)))
  right_inv p := by
    apply Prod.ext <;> apply extH <;> intro x <;>
      dsimp only [joinH, comp, incl, incr]
    · rw [i.right_inv, mz, mz, az]
    · rw [j.right_inv, mz, mz, A.zero_add]

open AbHom in
def coalg (i : AbIso B A) (j : AbIso C A) :
    AbHom A (AbProd B C) ≃ AbHom A A × AbHom A A where
  toFun f := (comp i.toHom (comp (projL B C) f), comp j.toHom (comp (projR B C) f))
  invFun p := pairH (comp i.invHom p.1) (comp j.invHom p.2)
  left_inv _ := extH fun _ => Prod.ext (i.left_inv _) (j.left_inv _)
  right_inv _ := Prod.ext (extH fun _ => i.right_inv _) (extH fun _ => j.right_inv _)

def red (A : AbGroup) : AbHom A (rp2H1Functor.obj A) :=
  ⟨fun x => Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 1)) ⟨x, rfl⟩,
    fun _ _ => rfl⟩

theorem twice (A : AbGroup) (x : A.carrier) :
    (red A).toFun (A.add x x) = (rp2H1Functor.obj A).zero := by
  apply Quot.sound
  refine ⟨x, ?_⟩
  change A.add x x = A.add (A.add x x) (A.neg A.zero)
  have h := A.add_left_neg A.zero
  rw [az] at h
  rw [h, az]

def descend (f : AbHom A A) (hf : ∀ a, f.toFun (A.add a a) = A.zero) :
    AbHom (rp2H1Functor.obj A) A := by
  refine ⟨Quot.lift (fun z : (CycleSubgroup (rp2Complex A) 1).toAbGroup.carrier =>
    f.toFun z.val) ?_, ?_⟩
  · rintro a b ⟨y,hy⟩
    change A.add y y = A.add a.val (A.neg b.val) at hy
    have e := hf y
    rw [hy, f.map_add a.val (A.neg b.val), mn f b.val] at e
    exact (diff A _ _).mp e
  · intro x y
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact f.map_add a.val b.val

def parity : (rp2H1Functor.obj intAb).carrier → Int :=
  Quot.lift (fun z : (CycleSubgroup (rp2Complex intAb) 1).toAbGroup.carrier =>
    Int.emod z.val 2) (by
      rintro a b ⟨y,h⟩
      have lemmaP (x w t : Int) (e : t + t = x + -w) : x % 2 = w % 2 := by omega
      exact lemmaP a.val b.val y h)

theorem tors (A : AbGroup) (f : AbHom (rp2H2Functor.obj A) A)
    (x : (rp2H2Functor.obj A).carrier) : A.add (f.toFun x) (f.toFun x) = A.zero := by
  rw [← f.map_add]
  suffices (rp2H2Functor.obj A).add x x = (rp2H2Functor.obj A).zero by rw [this, mz]
  induction x using Quot.ind with
  | _ z =>
    exact congrArg (Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 2))) (Subtype.ext z.property)

theorem uniqueInt (f : AbHom (rp2H1Functor.obj intAb) intAb) :
    f = AbHom.zero _ _ := by
  apply extH
  intro x
  induction x using Quot.ind with
  | _ z =>
    have e := (AbHom.comp f (red intAb)).map_add z.val z.val
    have u := twice intAb z.val
    dsimp only [AbHom.comp] at e
    rw [u, mz] at e
    let v : Int := f.toFun ((red intAb).toFun z.val)
    change (0 : Int) = v + v at e
    change v = 0
    omega

theorem initial (F : AbEndofunctor) (I : EndoAlg F) (h : IsInitialAlg I) :
    Nonempty (AbIso (F.obj I.carrier) I.carrier) := by
  obtain ⟨f,_⟩ := h ⟨F.obj I.carrier, F.map I.alg⟩
  let g : EndoAlgHom I I := ⟨AbHom.comp I.alg f.hom, by
    intro x
    change I.alg.toFun (f.hom.toFun (I.alg.toFun x)) = _
    rw [f.comm, F.map_comp]⟩
  let i : EndoAlgHom I I := ⟨AbHom.id _, fun x => congrArg I.alg.toFun (F.map_id _ x).symm⟩
  obtain ⟨_,u⟩ := h I
  have e : AbHom.comp I.alg f.hom = AbHom.id I.carrier :=
    extH fun x => (u g x).trans (u i x).symm
  refine ⟨⟨I.alg, f.hom, fun x => ?_, fun x => congrArg (fun t => t.toFun x) e⟩⟩
  exact (f.comm x).trans ((F.map_comp I.alg f.hom x).symm.trans (by rw [e, F.map_id]))

theorem terminal (F : AbEndofunctor) (T : EndoCoalg F) (h : IsTerminalCoalg T) :
    Nonempty (AbIso T.carrier (F.obj T.carrier)) := by
  obtain ⟨f,_⟩ := h ⟨F.obj T.carrier, F.map T.coalg⟩
  let g : EndoCoalgHom T T := ⟨AbHom.comp f.hom T.coalg, by
    intro x
    rw [F.map_comp]
    exact f.comm (T.coalg.toFun x)⟩
  let i : EndoCoalgHom T T := ⟨AbHom.id _, fun x => F.map_id _ _⟩
  obtain ⟨_,u⟩ := h T
  have e : AbHom.comp f.hom T.coalg = AbHom.id T.carrier :=
    extH fun x => (u g x).trans (u i x).symm
  refine ⟨⟨T.coalg, f.hom, fun x => congrArg (fun t => t.toFun x) e, fun x => ?_⟩⟩
  exact (f.comm x).symm.trans ((F.map_comp f.hom T.coalg x).symm.trans (by rw [e, F.map_id]))

theorem zeros (F : AbEndofunctor) (h : ∀ x : (F.obj zeroAb).carrier, x = (F.obj zeroAb).zero) :
    ∃ (I : EndoAlg F) (T : EndoCoalg F),
      I.carrier = zeroAb ∧ T.carrier = zeroAb ∧ IsInitialAlg I ∧ IsTerminalCoalg T := by
  refine ⟨⟨zeroAb, AbHom.zero _ _⟩, ⟨zeroAb, AbHom.zero _ _⟩, rfl, rfl, ?_, ?_⟩
  · intro X
    refine ⟨⟨AbHom.zero _ _, ?_⟩, fun g _ => mz g.hom⟩
    intro x
    change X.carrier.zero = X.alg.toFun ((F.map (AbHom.zero zeroAb X.carrier)).toFun x)
    rw [h x, mz, mz]
  · intro X
    exact ⟨⟨AbHom.zero _ _, fun _ => h _⟩, fun _ _ => rfl⟩

theorem hz (D : OMA.S_mo_460837.ChainComplex) (n : Nat)
    (h : ∀ x : (D.obj n).carrier, x = (D.obj n).zero)
    (x : (Homology D n).carrier) : x = (Homology D n).zero := by
  induction x using Quot.ind with
  | _ z => exact congrArg (Quot.mk (QuotRel (BoundarySubgroup D n))) (Subtype.ext (h z.val))

end OMA.Aux_mo_460837

open OMA.S_mo_460837 OMA.Aux_mo_460837

theorem OMA.solution : type_of% @OMA.S_mo_460837.main := by
  refine ⟨?_, ?_, ⟨uniqueInt, ?_⟩, ?_, initial, terminal, ?_, ?_⟩
  · intro d _ A
    let i := sph d 0 A rfl
    let j := sph d d A (by simp)
    exact ⟨⟨alg i j, (alg i j).symm, (alg i j).left_inv, (alg i j).right_inv⟩,
      ⟨coalg i j, (coalg i j).symm, (coalg i j).left_inv, (coalg i j).right_inv⟩⟩
  · intro A
    refine ⟨⟨fun f => ⟨AbHom.comp f (red A), fun x => ?_⟩,
      fun p => descend p.val p.property, ?_, fun _ => rfl⟩, tors A⟩
    · exact (congrArg f.toFun (twice A x)).trans (mz f)
    · intro f
      apply extH
      intro x
      induction x using Quot.ind
      rfl
  · refine ⟨red intAb, AbHom.zero _ _, fun e => ?_⟩
    have h := congrArg (fun f : AbHom intAb (rp2H1Functor.obj intAb) =>
      parity (f.toFun (1 : Int))) e
    exact absurd (show (1 : Int) = 0 from h) (by decide)
  · intro K E Q A S
    refine ⟨?_, fun φ => ⟨AbHom.comp φ S.retr, extH fun k => congrArg φ.toFun (S.retr_ι k)⟩, ?_⟩
    · intro f g e
      apply extH
      intro q
      have u := congrArg (fun t : AbHom E A => t.toFun (S.sect.toFun q)) e
      simpa only [AbHom.comp, S.π_sect] using u
    · intro f
      constructor
      · intro e
        refine ⟨AbHom.comp f S.sect, extH fun x => ?_⟩
        let y := S.sect.toFun (S.π.toFun x)
        have h : S.π.toFun (E.add x (E.neg y)) = Q.zero := by
          rw [S.π.map_add, mn]
          exact (diff Q _ _).mpr (S.π_sect _).symm
        obtain ⟨k,hk⟩ := (S.exact_mid _).mp h
        have u : f.toFun (S.ι.toFun k) = A.zero :=
          congrArg (fun t : AbHom K A => t.toFun k) e
        rw [hk, f.map_add, mn] at u
        exact (diff A _ _).mp u
      · rintro ⟨g,rfl⟩
        apply extH
        intro k
        exact (congrArg g.toFun ((S.exact_mid _).mpr ⟨k,rfl⟩)).trans (mz g)
  · intro d
    apply zeros
    intro x
    have h : ∀ n, ∀ y : ((sphereComplex d zeroAb).obj n).carrier,
        y = ((sphereComplex d zeroAb).obj n).zero := by
      intro n
      dsimp only [sphereComplex]
      cases (n == 0 || n == d) <;> exact fun _ => rfl
    exact Prod.ext (hz _ 0 (h 0) x.1) (hz _ d (h d) x.2)
  · exact zeros _ (hz (rp2Complex zeroAb) 1 (fun _ => rfl))
