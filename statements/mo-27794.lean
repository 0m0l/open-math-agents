/-
  Formalization of MathOverflow 27794: Relative canonical sheaf
  Source: https://lefttosolve.com/api/problems/mo-27794

  Question:
    For a proper flat holomorphic map f : X -> S with n-dimensional fibers
    over a reduced complex space S, is the relative canonical sheaf
    omega_{X/S} := H^{-n}(f^! O_S) a dualizing sheaf, implying that the two
    functors on Coh(S),
      G |-> H^{-n}(f^! G)   and   G |-> f^* G \otimes_{O_X} omega_{X/S},
    agree?

  Mathematical resolution (Answer: NO in general; YES under Cohen-Macaulay
  fibers, flat G, or t-torsion-freeness of H^{-n+1}(f^! O_S)):
    Representing f^! O_S by a bounded complex K^\bullet of S-flat sheaves
    concentrated in degrees [-n, 0], for any Cartier divisor V(t) subset S
    with skyscraper/quotient sheaf G = O_S / (t), derived base change gives
    a canonical short exact sequence:
      0 -> H^{-n}(K^\bullet)/t H^{-n}(K^\bullet)
        -> H^{-n}(K^\bullet / t K^\bullet)
        -> H^{-n+1}(K^\bullet)[t] -> 0.
    Hence the canonical comparison map
      alpha : f^* G \otimes omega_{X/S} -> H^{-n}(f^! G)
    is always injective, and is an isomorphism if and only if the next
    cohomology sheaf H^{-n+1}(f^! O_S) has no t-torsion.
    - When f has Cohen-Macaulay fibers (H^{-n+1}(f^! O_S) = 0), alpha is
      always an isomorphism.
    - For any locally free / finite-free sheaf G = O_S^r, the two functors
      agree unconditionally (even without Cohen-Macaulay fibers).
    - Even for non-Cohen-Macaulay trivial-product families where
      H^{-n+1}(f^! O_S) is nonzero yet S-flat (t-torsion-free), alpha is
      still an isomorphism at G = O_S / (t).
    - Over the smooth reduced base S = Spec(Z[t]), there is an explicit
      S-flat complex K^\bullet in degrees [-n, -n+1] modeling a flat
      degeneration of CM fibers to a non-CM special fiber at t = 0, with
      omega_{X/S} = H^{-n}(K^\bullet) \cong Z[t] (nonzero, free of rank 1)
      and H^{-n+1}(K^\bullet) \cong Z[t]/(t) (pure t-torsion), for which
      f^* G \otimes omega_{X/S} \cong Z while H^{-n}(f^! G) \cong Z \oplus Z,
      so no Z[t]-module (nor even Z-module) isomorphism exists between them.
-/

import Mathlib.Init

namespace OMA.S_mo_27794

/-! ## Section 1: Commutative Rings, Modules, Quotients, and Linear Maps -/

/-- A commutative unital ring constructed from first principles. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A commutative ring is reduced if it has no nonzero nilpotent elements
    (equivalently, x^2 = 0 implies x = 0). -/
def IsReduced (R : CRing) : Prop :=
  ∀ x : R.Carrier, R.mul x x = R.zero → x = R.zero

/-- An R-module over a commutative ring R. -/
structure RMod (R : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- An R-linear homomorphism between R-modules. -/
structure ModHom {R : CRing} (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- An R-module isomorphism given by explicit two-sided R-linear inverses. -/
structure ModIso {R : CRing} (M N : RMod R) where
  toHom : ModHom M N
  invHom : ModHom N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- An R-module is trivial (zero) if every element equals 0. -/
def IsZeroMod {R : CRing} (M : RMod R) : Prop :=
  ∀ x : M.Carrier, x = M.zero

/-- An R-module M is t-torsion-free if t * x = 0 implies x = 0. -/
def IsTTorsionFree {R : CRing} (M : RMod R) (t : R.Carrier) : Prop :=
  ∀ x : M.Carrier, M.smul t x = M.zero → x = M.zero

/-- An element x of M is t-torsion if t * x = 0. -/
def IsTTorsion {R : CRing} (M : RMod R) (t : R.Carrier) (x : M.Carrier) : Prop :=
  M.smul t x = M.zero

/-- The zero R-module on Unit. -/
def zeroMod (R : CRing) : RMod R where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- The regular module R over itself. -/
def selfMod (R : CRing) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_neg := R.add_neg
  smul_add := R.left_distrib
  add_smul r s x := by
    rw [R.mul_comm (R.add r s) x, R.left_distrib, R.mul_comm x r, R.mul_comm x s]
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

/-- Direct sum M \oplus N of two R-modules. -/
def prodMod {R : CRing} (M N : RMod R) : RMod R where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add p q := (M.add p.1 q.1, N.add p.2 q.2)
  neg p := (M.neg p.1, N.neg p.2)
  smul r p := (M.smul r p.1, N.smul r p.2)
  add_assoc p q s := Prod.ext (M.add_assoc p.1 q.1 s.1) (N.add_assoc p.2 q.2 s.2)
  add_comm p q := Prod.ext (M.add_comm p.1 q.1) (N.add_comm p.2 q.2)
  zero_add p := Prod.ext (M.zero_add p.1) (N.zero_add p.2)
  add_neg p := Prod.ext (M.add_neg p.1) (N.add_neg p.2)
  smul_add r p q := Prod.ext (M.smul_add r p.1 q.1) (N.smul_add r p.2 q.2)
  add_smul r s p := Prod.ext (M.add_smul r s p.1) (N.add_smul r s p.2)
  mul_smul r s p := Prod.ext (M.mul_smul r s p.1) (N.mul_smul r s p.2)
  one_smul p := Prod.ext (M.one_smul p.1) (N.one_smul p.2)

/-- Finite free power M^r = (Fin r -> M) of an R-module M. -/
def powMod {R : CRing} (M : RMod R) (r : Nat) : RMod R where
  Carrier := Fin r → M.Carrier
  zero _ := M.zero
  add f g i := M.add (f i) (g i)
  neg f i := M.neg (f i)
  smul a f i := M.smul a (f i)
  add_assoc f g h := funext fun i => M.add_assoc (f i) (g i) (h i)
  add_comm f g := funext fun i => M.add_comm (f i) (g i)
  zero_add f := funext fun i => M.zero_add (f i)
  add_neg f := funext fun i => M.add_neg (f i)
  smul_add a f g := funext fun i => M.smul_add a (f i) (g i)
  add_smul a b f := funext fun i => M.add_smul a b (f i)
  mul_smul a b f := funext fun i => M.mul_smul a b (f i)
  one_smul f := funext fun i => M.one_smul (f i)

/-- The zero R-module homomorphism. -/
def zeroModHom {R : CRing} (M N : RMod R) : ModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := by
    have h1 : N.smul r (N.add N.zero N.zero) = N.add (N.smul r N.zero) (N.smul r N.zero) :=
      N.smul_add r N.zero N.zero
    rw [N.zero_add] at h1
    have h2 := congrArg (fun u => N.add u (N.neg (N.smul r N.zero))) h1
    rw [N.add_neg, N.add_assoc, N.add_neg, N.add_comm (N.smul r N.zero) N.zero, N.zero_add] at h2
    exact h2

/-! ## Section 2: Quotient M / tM and Cochain Complexes with Cohomology -/

/-- Equivalence relation for the quotient module M / tM = M \otimes_R (R/(t)):
    x ~ y iff x - y = t * z for some z in M. -/
def modTRel {R : CRing} (M : RMod R) (t : R.Carrier) (x y : M.Carrier) : Prop :=
  ∃ z : M.Carrier, M.add x (M.neg y) = M.smul t z

/-- Carrier of M / tM. -/
def ModModTCarrier {R : CRing} (M : RMod R) (t : R.Carrier) : Type :=
  Quot (modTRel M t)

/-- Canonical projection M -> M / tM. -/
def modTMk {R : CRing} (M : RMod R) (t : R.Carrier) (x : M.Carrier) : ModModTCarrier M t :=
  Quot.mk (modTRel M t) x

/-- Addition on M / tM. -/
def modTAdd {R : CRing} (M : RMod R) (t : R.Carrier) :
    ModModTCarrier M t → ModModTCarrier M t → ModModTCarrier M t :=
  Quot.lift
    (fun x => Quot.lift (fun y => modTMk M t (M.add x y)) (fun y1 y2 hy => by
      rcases hy with ⟨z, hz⟩
      apply Quot.sound
      refine ⟨z, ?_⟩
      have hneg_add : M.neg (M.add x y2) = M.add (M.neg x) (M.neg y2) := by
        have h : M.add (M.add x y2) (M.add (M.neg x) (M.neg y2)) = M.zero := by
          rw [M.add_assoc, M.add_comm y2, ← M.add_assoc, ← M.add_assoc x (M.neg x),
              M.add_neg, M.zero_add, M.add_comm (M.neg y2), M.add_neg]
        have h2 := congrArg (fun u => M.add (M.neg (M.add x y2)) u) h
        rw [← M.add_assoc, M.add_comm (M.neg (M.add x y2)), M.add_neg, M.zero_add,
            M.add_comm _ M.zero, M.zero_add] at h2
        exact h2.symm
      rw [hneg_add, M.add_assoc, M.add_comm y1, ← M.add_assoc, ← M.add_assoc x (M.neg x),
          M.add_neg, M.zero_add, M.add_comm (M.neg y2), hz]))
    (fun x1 x2 hx => funext fun q => Quot.inductionOn q fun y => by
      rcases hx with ⟨z, hz⟩
      apply Quot.sound
      refine ⟨z, ?_⟩
      have hneg_add : M.neg (M.add x2 y) = M.add (M.neg x2) (M.neg y) := by
        have h : M.add (M.add x2 y) (M.add (M.neg x2) (M.neg y)) = M.zero := by
          rw [M.add_assoc, M.add_comm y, ← M.add_assoc, ← M.add_assoc x2 (M.neg x2),
              M.add_neg, M.zero_add, M.add_comm (M.neg y), M.add_neg]
        have h2 := congrArg (fun u => M.add (M.neg (M.add x2 y)) u) h
        rw [← M.add_assoc, M.add_comm (M.neg (M.add x2 y)), M.add_neg, M.zero_add,
            M.add_comm _ M.zero, M.zero_add] at h2
        exact h2.symm
      rw [hneg_add, M.add_assoc, M.add_comm y (M.add (M.neg x2) (M.neg y)),
          M.add_assoc (M.neg x2) (M.neg y) y, M.add_comm (M.neg y) y, M.add_neg,
          M.add_comm (M.neg x2) M.zero, M.zero_add, hz])

/-- Negation on M / tM. -/
def modTNeg {R : CRing} (M : RMod R) (t : R.Carrier) :
    ModModTCarrier M t → ModModTCarrier M t :=
  Quot.lift (fun x => modTMk M t (M.neg x)) (fun x1 x2 hx => by
    rcases hx with ⟨z, hz⟩
    apply Quot.sound
    refine ⟨M.neg z, ?_⟩
    have hneg_add : M.neg (M.add x1 (M.neg x2)) = M.add (M.neg x1) (M.neg (M.neg x2)) := by
      have h : M.add (M.add x1 (M.neg x2)) (M.add (M.neg x1) (M.neg (M.neg x2))) = M.zero := by
        rw [M.add_assoc, M.add_comm (M.neg x2), ← M.add_assoc, ← M.add_assoc x1 (M.neg x1),
            M.add_neg, M.zero_add, M.add_comm (M.neg (M.neg x2)), M.add_neg]
      have h2 := congrArg (fun u => M.add (M.neg (M.add x1 (M.neg x2))) u) h
      rw [← M.add_assoc, M.add_comm (M.neg _), M.add_neg, M.zero_add,
          M.add_comm _ M.zero, M.zero_add] at h2
      exact h2.symm
    have hsmul0 : M.smul t M.zero = M.zero := by
      have h1 : M.smul t (M.add M.zero M.zero) = M.add (M.smul t M.zero) (M.smul t M.zero) :=
        M.smul_add t M.zero M.zero
      rw [M.zero_add] at h1
      have h2 := congrArg (fun u => M.add u (M.neg (M.smul t M.zero))) h1
      rw [M.add_neg, M.add_assoc, M.add_neg, M.add_comm (M.smul t M.zero) M.zero, M.zero_add] at h2
      exact h2.symm
    have hsmul_neg : M.smul t (M.neg z) = M.neg (M.smul t z) := by
      have h : M.add (M.smul t z) (M.smul t (M.neg z)) = M.zero := by
        rw [← M.smul_add, M.add_neg, hsmul0]
      have h2 := congrArg (fun u => M.add (M.neg (M.smul t z)) u) h
      rw [← M.add_assoc, M.add_comm (M.neg _), M.add_neg, M.zero_add,
          M.add_comm _ M.zero, M.zero_add] at h2
      exact h2
    rw [← hneg_add, hz, hsmul_neg])

/-- Scalar multiplication on M / tM. -/
def modTSmul {R : CRing} (M : RMod R) (t : R.Carrier) (r : R.Carrier) :
    ModModTCarrier M t → ModModTCarrier M t :=
  Quot.lift (fun x => modTMk M t (M.smul r x)) (fun x1 x2 hx => by
    rcases hx with ⟨z, hz⟩
    apply Quot.sound
    refine ⟨M.smul r z, ?_⟩
    have hsmul0 : M.smul r M.zero = M.zero := by
      have h1 : M.smul r (M.add M.zero M.zero) = M.add (M.smul r M.zero) (M.smul r M.zero) :=
        M.smul_add r M.zero M.zero
      rw [M.zero_add] at h1
      have h2 := congrArg (fun u => M.add u (M.neg (M.smul r M.zero))) h1
      rw [M.add_neg, M.add_assoc, M.add_neg, M.add_comm (M.smul r M.zero) M.zero, M.zero_add] at h2
      exact h2.symm
    have hsmul_neg : M.smul r (M.neg x2) = M.neg (M.smul r x2) := by
      have h : M.add (M.smul r x2) (M.smul r (M.neg x2)) = M.zero := by
        rw [← M.smul_add, M.add_neg, hsmul0]
      have h2 := congrArg (fun u => M.add (M.neg (M.smul r x2)) u) h
      rw [← M.add_assoc, M.add_comm (M.neg _), M.add_neg, M.zero_add,
          M.add_comm _ M.zero, M.zero_add] at h2
      exact h2
    rw [← hsmul_neg, ← M.smul_add, hz, ← M.mul_smul, R.mul_comm r t, M.mul_smul])

/-- The quotient R-module M / tM representing M \otimes_R (R/(t)). -/
def modTMod {R : CRing} (M : RMod R) (t : R.Carrier) : RMod R where
  Carrier := ModModTCarrier M t
  zero := modTMk M t M.zero
  add := modTAdd M t
  neg := modTNeg M t
  smul := modTSmul M t
  add_assoc a b c := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.inductionOn c fun z => congrArg (modTMk M t) (M.add_assoc x y z)
  add_comm a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    congrArg (modTMk M t) (M.add_comm x y)
  zero_add a := Quot.inductionOn a fun x => congrArg (modTMk M t) (M.zero_add x)
  add_neg a := Quot.inductionOn a fun x => congrArg (modTMk M t) (M.add_neg x)
  smul_add r a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    congrArg (modTMk M t) (M.smul_add r x y)
  add_smul r s a := Quot.inductionOn a fun x => congrArg (modTMk M t) (M.add_smul r s x)
  mul_smul r s a := Quot.inductionOn a fun x => congrArg (modTMk M t) (M.mul_smul r s x)
  one_smul a := Quot.inductionOn a fun x => congrArg (modTMk M t) (M.one_smul x)

/-- Induced R-linear map M/tM -> N/tN from f : M -> N. -/
def modTMap {R : CRing} {M N : RMod R} (f : ModHom M N) (t : R.Carrier) :
    ModHom (modTMod M t) (modTMod N t) where
  toFun := Quot.lift (fun x => modTMk N t (f.toFun x)) (fun x1 x2 hx => by
    rcases hx with ⟨z, hz⟩
    apply Quot.sound
    refine ⟨f.toFun z, ?_⟩
    have hf0 : f.toFun M.zero = N.zero := by
      have h1 : f.toFun (M.add M.zero M.zero) = N.add (f.toFun M.zero) (f.toFun M.zero) :=
        f.map_add M.zero M.zero
      rw [M.zero_add] at h1
      have h2 := congrArg (fun u => N.add u (N.neg (f.toFun M.zero))) h1
      rw [N.add_neg, N.add_assoc, N.add_neg, N.add_comm (f.toFun M.zero) N.zero, N.zero_add] at h2
      exact h2.symm
    have hfneg : f.toFun (M.neg x2) = N.neg (f.toFun x2) := by
      have h1 : N.add (f.toFun x2) (f.toFun (M.neg x2)) = N.zero := by
        rw [← f.map_add, M.add_neg, hf0]
      have h2 := congrArg (fun u => N.add (N.neg (f.toFun x2)) u) h1
      rw [← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add,
          N.add_comm _ N.zero, N.zero_add] at h2
      exact h2
    rw [← hfneg, ← f.map_add, hz, f.map_smul])
  map_add a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    congrArg (modTMk N t) (f.map_add x y)
  map_smul r a := Quot.inductionOn a fun x =>
    congrArg (modTMk N t) (f.map_smul r x)

/-- A cochain complex of R-modules indexed by Int. -/
structure CoComplex (R : CRing) where
  obj : Int → RMod R
  d : ∀ k : Int, ModHom (obj k) (obj (k + 1))
  d_comp_d : ∀ (k : Int) (x : (obj k).Carrier),
    (d (k + 1)).toFun ((d k).toFun x) = (obj (k + 1 + 1)).zero

/-- A cochain complex K^\bullet is flat (t-torsion-free) in all degrees. -/
def ComplexTTorsionFree {R : CRing} (K : CoComplex R) (t : R.Carrier) : Prop :=
  ∀ k : Int, IsTTorsionFree (K.obj k) t

/-- Cocycles Z^k(K^\bullet) = ker(d^k). -/
def Cocycle {R : CRing} (K : CoComplex R) (k : Int) : Type :=
  { x : (K.obj k).Carrier // (K.d k).toFun x = (K.obj (k + 1)).zero }

/-- Coboundary equivalence relation on Z^k(K^\bullet):
    x ~ y iff x - y = d^{k-1}(b) for some b in K^{k-1}. -/
def cohomRel {R : CRing} (K : CoComplex R) (k : Int) (x y : Cocycle K k) : Prop :=
  ∃ b : (K.obj (k - 1)).Carrier,
    (K.obj k).add x.1 ((K.obj k).neg y.1) =
    cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
      ((K.d (k - 1)).toFun b)

/-- Carrier of the k-th cohomology module H^k(K^\bullet). -/
def CohomCarrier {R : CRing} (K : CoComplex R) (k : Int) : Type :=
  Quot (cohomRel K k)

/-- Constructor for cohomology classes [x] in H^k(K^\bullet). -/
def cohomMk {R : CRing} (K : CoComplex R) (k : Int)
    (x : (K.obj k).Carrier) (hx : (K.d k).toFun x = (K.obj (k + 1)).zero) :
    CohomCarrier K k :=
  Quot.mk (cohomRel K k) ⟨x, hx⟩

/-- Addition on H^k(K^\bullet). -/
def cohomAdd {R : CRing} (K : CoComplex R) (k : Int) :
    CohomCarrier K k → CohomCarrier K k → CohomCarrier K k :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => cohomMk K k ((K.obj k).add x.1 y.1) (by
        rw [(K.d k).map_add, x.2, y.2, (K.obj (k + 1)).zero_add]))
      (fun y1 y2 hy => by
        rcases hy with ⟨b, hb⟩
        apply Quot.sound
        refine ⟨b, ?_⟩
        have hneg_add : (K.obj k).neg ((K.obj k).add x.1 y2.1) =
            (K.obj k).add ((K.obj k).neg x.1) ((K.obj k).neg y2.1) := by
          have h : (K.obj k).add ((K.obj k).add x.1 y2.1)
              ((K.obj k).add ((K.obj k).neg x.1) ((K.obj k).neg y2.1)) = (K.obj k).zero := by
            rw [(K.obj k).add_assoc, (K.obj k).add_comm y2.1, ← (K.obj k).add_assoc,
                ← (K.obj k).add_assoc x.1 ((K.obj k).neg x.1), (K.obj k).add_neg,
                (K.obj k).zero_add, (K.obj k).add_comm ((K.obj k).neg y2.1), (K.obj k).add_neg]
          have h2 := congrArg (fun u => (K.obj k).add ((K.obj k).neg ((K.obj k).add x.1 y2.1)) u) h
          rw [← (K.obj k).add_assoc, (K.obj k).add_comm ((K.obj k).neg _), (K.obj k).add_neg,
              (K.obj k).zero_add, (K.obj k).add_comm _ (K.obj k).zero, (K.obj k).zero_add] at h2
          exact h2.symm
        change (K.obj k).add ((K.obj k).add x.1 y1.1) ((K.obj k).neg ((K.obj k).add x.1 y2.1)) = _
        rw [hneg_add, (K.obj k).add_assoc, (K.obj k).add_comm y1.1, ← (K.obj k).add_assoc,
            ← (K.obj k).add_assoc x.1 ((K.obj k).neg x.1), (K.obj k).add_neg,
            (K.obj k).zero_add, (K.obj k).add_comm ((K.obj k).neg y2.1), hb]))
    (fun x1 x2 hx => funext fun q => Quot.inductionOn q fun y => by
      rcases hx with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨b, ?_⟩
      have hneg_add : (K.obj k).neg ((K.obj k).add x2.1 y.1) =
          (K.obj k).add ((K.obj k).neg x2.1) ((K.obj k).neg y.1) := by
        have h : (K.obj k).add ((K.obj k).add x2.1 y.1)
            ((K.obj k).add ((K.obj k).neg x2.1) ((K.obj k).neg y.1)) = (K.obj k).zero := by
          rw [(K.obj k).add_assoc, (K.obj k).add_comm y.1, ← (K.obj k).add_assoc,
              ← (K.obj k).add_assoc x2.1 ((K.obj k).neg x2.1), (K.obj k).add_neg,
              (K.obj k).zero_add, (K.obj k).add_comm ((K.obj k).neg y.1), (K.obj k).add_neg]
        have h2 := congrArg (fun u => (K.obj k).add ((K.obj k).neg ((K.obj k).add x2.1 y.1)) u) h
        rw [← (K.obj k).add_assoc, (K.obj k).add_comm ((K.obj k).neg _), (K.obj k).add_neg,
            (K.obj k).zero_add, (K.obj k).add_comm _ (K.obj k).zero, (K.obj k).zero_add] at h2
        exact h2.symm
      change (K.obj k).add ((K.obj k).add x1.1 y.1) ((K.obj k).neg ((K.obj k).add x2.1 y.1)) = _
      rw [hneg_add, (K.obj k).add_assoc,
          (K.obj k).add_comm y.1 ((K.obj k).add ((K.obj k).neg x2.1) ((K.obj k).neg y.1)),
          (K.obj k).add_assoc ((K.obj k).neg x2.1) ((K.obj k).neg y.1) y.1,
          (K.obj k).add_comm ((K.obj k).neg y.1) y.1, (K.obj k).add_neg,
          (K.obj k).add_comm ((K.obj k).neg x2.1) (K.obj k).zero, (K.obj k).zero_add, hb])

/-- Negation on H^k(K^\bullet). -/
def cohomNeg {R : CRing} (K : CoComplex R) (k : Int) :
    CohomCarrier K k → CohomCarrier K k :=
  Quot.lift
    (fun x => cohomMk K k ((K.obj k).neg x.1) (by
      have hf0 : (K.d k).toFun (K.obj k).zero = (K.obj (k + 1)).zero := by
        have h1 := (K.d k).map_add (K.obj k).zero (K.obj k).zero
        rw [(K.obj k).zero_add] at h1
        have h2 := congrArg (fun u => (K.obj (k + 1)).add u ((K.obj (k + 1)).neg ((K.d k).toFun (K.obj k).zero))) h1
        rw [(K.obj (k + 1)).add_neg, (K.obj (k + 1)).add_assoc, (K.obj (k + 1)).add_neg,
            (K.obj (k + 1)).add_comm _ (K.obj (k + 1)).zero, (K.obj (k + 1)).zero_add] at h2
        exact h2.symm
      have hfneg : (K.d k).toFun ((K.obj k).neg x.1) = (K.obj (k + 1)).neg ((K.d k).toFun x.1) := by
        have h1 : (K.obj (k + 1)).add ((K.d k).toFun x.1) ((K.d k).toFun ((K.obj k).neg x.1)) =
                  (K.obj (k + 1)).zero := by
          rw [← (K.d k).map_add, (K.obj k).add_neg, hf0]
        have h2 := congrArg (fun u => (K.obj (k + 1)).add ((K.obj (k + 1)).neg ((K.d k).toFun x.1)) u) h1
        rw [← (K.obj (k + 1)).add_assoc, (K.obj (k + 1)).add_comm ((K.obj (k + 1)).neg _),
            (K.obj (k + 1)).add_neg, (K.obj (k + 1)).zero_add,
            (K.obj (k + 1)).add_comm _ (K.obj (k + 1)).zero, (K.obj (k + 1)).zero_add] at h2
        exact h2
      rw [hfneg, x.2]
      have h0 := (K.obj (k + 1)).add_neg (K.obj (k + 1)).zero
      rw [(K.obj (k + 1)).zero_add] at h0
      exact h0))
    (fun x1 x2 hx => by
      rcases hx with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨(K.obj (k - 1)).neg b, ?_⟩
      have hneg_add : (K.obj k).neg ((K.obj k).add x1.1 ((K.obj k).neg x2.1)) =
          (K.obj k).add ((K.obj k).neg x1.1) ((K.obj k).neg ((K.obj k).neg x2.1)) := by
        have h : (K.obj k).add ((K.obj k).add x1.1 ((K.obj k).neg x2.1))
            ((K.obj k).add ((K.obj k).neg x1.1) ((K.obj k).neg ((K.obj k).neg x2.1))) = (K.obj k).zero := by
          rw [(K.obj k).add_assoc, (K.obj k).add_comm ((K.obj k).neg x2.1), ← (K.obj k).add_assoc,
              ← (K.obj k).add_assoc x1.1 ((K.obj k).neg x1.1), (K.obj k).add_neg,
              (K.obj k).zero_add, (K.obj k).add_comm ((K.obj k).neg ((K.obj k).neg x2.1)),
              (K.obj k).add_neg]
        have h2 := congrArg (fun u => (K.obj k).add ((K.obj k).neg ((K.obj k).add x1.1 ((K.obj k).neg x2.1))) u) h
        rw [← (K.obj k).add_assoc, (K.obj k).add_comm ((K.obj k).neg _), (K.obj k).add_neg,
            (K.obj k).zero_add, (K.obj k).add_comm _ (K.obj k).zero, (K.obj k).zero_add] at h2
        exact h2.symm
      have hf0 : (K.d (k - 1)).toFun (K.obj (k - 1)).zero = (K.obj ((k - 1) + 1)).zero := by
        have h1 := (K.d (k - 1)).map_add (K.obj (k - 1)).zero (K.obj (k - 1)).zero
        rw [(K.obj (k - 1)).zero_add] at h1
        have h2 := congrArg (fun u => (K.obj ((k - 1) + 1)).add u ((K.obj ((k - 1) + 1)).neg ((K.d (k - 1)).toFun (K.obj (k - 1)).zero))) h1
        rw [(K.obj ((k - 1) + 1)).add_neg, (K.obj ((k - 1) + 1)).add_assoc,
            (K.obj ((k - 1) + 1)).add_neg,
            (K.obj ((k - 1) + 1)).add_comm _ (K.obj ((k - 1) + 1)).zero,
            (K.obj ((k - 1) + 1)).zero_add] at h2
        exact h2.symm
      have hfneg : (K.d (k - 1)).toFun ((K.obj (k - 1)).neg b) =
                   (K.obj ((k - 1) + 1)).neg ((K.d (k - 1)).toFun b) := by
        have h1 : (K.obj ((k - 1) + 1)).add ((K.d (k - 1)).toFun b) ((K.d (k - 1)).toFun ((K.obj (k - 1)).neg b)) =
                  (K.obj ((k - 1) + 1)).zero := by
          rw [← (K.d (k - 1)).map_add, (K.obj (k - 1)).add_neg, hf0]
        have h2 := congrArg (fun u => (K.obj ((k - 1) + 1)).add ((K.obj ((k - 1) + 1)).neg ((K.d (k - 1)).toFun b)) u) h1
        rw [← (K.obj ((k - 1) + 1)).add_assoc, (K.obj ((k - 1) + 1)).add_comm ((K.obj ((k - 1) + 1)).neg _),
            (K.obj ((k - 1) + 1)).add_neg, (K.obj ((k - 1) + 1)).zero_add,
            (K.obj ((k - 1) + 1)).add_comm _ (K.obj ((k - 1) + 1)).zero,
            (K.obj ((k - 1) + 1)).zero_add] at h2
        exact h2
      have hcast_neg :
          cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
            ((K.obj ((k - 1) + 1)).neg ((K.d (k - 1)).toFun b)) =
          (K.obj k).neg
            (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
              ((K.d (k - 1)).toFun b)) := by
        have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
            cast (congrArg (fun i => (K.obj i).Carrier) hj) ((K.obj j).neg u) =
            (K.obj k).neg (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) := by
          intro j hj; subst hj; intro u; rfl
        exact hgen _ (Int.sub_add_cancel k 1) _
      change (K.obj k).add ((K.obj k).neg x1.1) ((K.obj k).neg ((K.obj k).neg x2.1)) = _
      rw [← hneg_add, hb, hfneg, hcast_neg])

/-- Scalar multiplication on H^k(K^\bullet). -/
def cohomSmul {R : CRing} (K : CoComplex R) (k : Int) (r : R.Carrier) :
    CohomCarrier K k → CohomCarrier K k :=
  Quot.lift
    (fun x => cohomMk K k ((K.obj k).smul r x.1) (by
      rw [(K.d k).map_smul, x.2]
      have h1 := (K.obj (k + 1)).smul_add r (K.obj (k + 1)).zero (K.obj (k + 1)).zero
      rw [(K.obj (k + 1)).zero_add] at h1
      have h2 := congrArg (fun u => (K.obj (k + 1)).add u ((K.obj (k + 1)).neg ((K.obj (k + 1)).smul r (K.obj (k + 1)).zero))) h1
      rw [(K.obj (k + 1)).add_neg, (K.obj (k + 1)).add_assoc, (K.obj (k + 1)).add_neg,
          (K.obj (k + 1)).add_comm _ (K.obj (k + 1)).zero, (K.obj (k + 1)).zero_add] at h2
      exact h2.symm))
    (fun x1 x2 hx => by
      rcases hx with ⟨b, hb⟩
      apply Quot.sound
      refine ⟨(K.obj (k - 1)).smul r b, ?_⟩
      have hsmul0 : (K.obj k).smul r (K.obj k).zero = (K.obj k).zero := by
        have h1 := (K.obj k).smul_add r (K.obj k).zero (K.obj k).zero
        rw [(K.obj k).zero_add] at h1
        have h2 := congrArg (fun u => (K.obj k).add u ((K.obj k).neg ((K.obj k).smul r (K.obj k).zero))) h1
        rw [(K.obj k).add_neg, (K.obj k).add_assoc, (K.obj k).add_neg,
            (K.obj k).add_comm _ (K.obj k).zero, (K.obj k).zero_add] at h2
        exact h2.symm
      have hsmul_neg : (K.obj k).smul r ((K.obj k).neg x2.1) = (K.obj k).neg ((K.obj k).smul r x2.1) := by
        have h : (K.obj k).add ((K.obj k).smul r x2.1) ((K.obj k).smul r ((K.obj k).neg x2.1)) =
                 (K.obj k).zero := by
          rw [← (K.obj k).smul_add, (K.obj k).add_neg, hsmul0]
        have h2 := congrArg (fun u => (K.obj k).add ((K.obj k).neg ((K.obj k).smul r x2.1)) u) h
        rw [← (K.obj k).add_assoc, (K.obj k).add_comm ((K.obj k).neg _), (K.obj k).add_neg,
            (K.obj k).zero_add, (K.obj k).add_comm _ (K.obj k).zero, (K.obj k).zero_add] at h2
        exact h2
      have hcast_smul :
          cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
            ((K.obj ((k - 1) + 1)).smul r ((K.d (k - 1)).toFun b)) =
          (K.obj k).smul r
            (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
              ((K.d (k - 1)).toFun b)) := by
        have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
            cast (congrArg (fun i => (K.obj i).Carrier) hj) ((K.obj j).smul r u) =
            (K.obj k).smul r (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) := by
          intro j hj; subst hj; intro u; rfl
        exact hgen _ (Int.sub_add_cancel k 1) _
      change (K.obj k).add ((K.obj k).smul r x1.1) ((K.obj k).neg ((K.obj k).smul r x2.1)) = _
      rw [← hsmul_neg, ← (K.obj k).smul_add, hb, (K.d (k - 1)).map_smul, hcast_smul])

/-- The k-th cohomology R-module H^k(K^\bullet). -/
def cohomMod {R : CRing} (K : CoComplex R) (k : Int) : RMod R where
  Carrier := CohomCarrier K k
  zero := cohomMk K k (K.obj k).zero (by
    have h1 := (K.d k).map_add (K.obj k).zero (K.obj k).zero
    rw [(K.obj k).zero_add] at h1
    have h2 := congrArg (fun u => (K.obj (k + 1)).add u ((K.obj (k + 1)).neg ((K.d k).toFun (K.obj k).zero))) h1
    rw [(K.obj (k + 1)).add_neg, (K.obj (k + 1)).add_assoc, (K.obj (k + 1)).add_neg,
        (K.obj (k + 1)).add_comm _ (K.obj (k + 1)).zero, (K.obj (k + 1)).zero_add] at h2
    exact h2.symm)
  add := cohomAdd K k
  neg := cohomNeg K k
  smul := cohomSmul K k
  add_assoc a b c := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.inductionOn c fun z => by
      apply congrArg (Quot.mk (cohomRel K k))
      exact Subtype.ext ((K.obj k).add_assoc x.1 y.1 z.1)
  add_comm a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).add_comm x.1 y.1)
  zero_add a := Quot.inductionOn a fun x => by
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).zero_add x.1)
  add_neg a := Quot.inductionOn a fun x => by
    dsimp only [cohomAdd, cohomNeg, cohomMk]
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).add_neg x.1)
  smul_add r a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).smul_add r x.1 y.1)
  add_smul r s a := Quot.inductionOn a fun x => by
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).add_smul r s x.1)
  mul_smul r s a := Quot.inductionOn a fun x => by
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).mul_smul r s x.1)
  one_smul a := Quot.inductionOn a fun x => by
    apply congrArg (Quot.mk (cohomRel K k))
    exact Subtype.ext ((K.obj k).one_smul x.1)

/-- The derived base-change complex K^\bullet / t K^\bullet = K^\bullet \otimes^L_R (R/(t))
    for a complex K^\bullet of S-flat (t-torsion-free) modules. -/
def complexModT {R : CRing} (K : CoComplex R) (t : R.Carrier) : CoComplex R where
  obj k := modTMod (K.obj k) t
  d k := modTMap (K.d k) t
  d_comp_d k a := Quot.inductionOn a fun x =>
    congrArg (modTMk (K.obj (k + 1 + 1)) t) (K.d_comp_d k x)

/-- The finite-free base-change complex K^\bullet \otimes_R R^r = (K^\bullet)^r. -/
def complexPow {R : CRing} (K : CoComplex R) (r : Nat) : CoComplex R where
  obj k := powMod (K.obj k) r
  d k :=
    { toFun := fun f i => (K.d k).toFun (f i)
      map_add := fun f g => funext fun i => (K.d k).map_add (f i) (g i)
      map_smul := fun a f => funext fun i => (K.d k).map_smul a (f i) }
  d_comp_d k f := funext fun i => K.d_comp_d k (f i)

/-! ## Section 3: Canonical Base-Change Map alpha and Bockstein Relation delta -/

/-- The canonical comparison homomorphism
    alpha : H^k(K^\bullet) / t H^k(K^\bullet) -> H^k(K^\bullet / t K^\bullet),
    modeling f^* (O_S/(t)) \otimes omega_{X/S} -> H^{-n}(f^!(O_S/(t))) at k = -n. -/
def baseChangeAlpha {R : CRing} (K : CoComplex R) (t : R.Carrier) (k : Int) :
    ModHom (modTMod (cohomMod K k) t) (cohomMod (complexModT K t) k) where
  toFun :=
    Quot.lift
      (Quot.lift
        (fun x => cohomMk (complexModT K t) k (modTMk (K.obj k) t x.1)
          (congrArg (modTMk (K.obj (k + 1)) t) x.2))
        (fun x1 x2 hx => by
          rcases hx with ⟨b, hb⟩
          apply Quot.sound
          refine ⟨modTMk (K.obj (k - 1)) t b, ?_⟩
          have hcast :
              cast (congrArg (fun j => (modTMod (K.obj j) t).Carrier) (Int.sub_add_cancel k 1))
                (modTMk (K.obj ((k - 1) + 1)) t ((K.d (k - 1)).toFun b)) =
              modTMk (K.obj k) t
                (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
                  ((K.d (k - 1)).toFun b)) := by
            have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
                cast (congrArg (fun i => (modTMod (K.obj i) t).Carrier) hj) (modTMk (K.obj j) t u) =
                modTMk (K.obj k) t (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) := by
              intro j hj; subst hj; intro u; rfl
            exact hgen _ (Int.sub_add_cancel k 1) _
          change modTMk (K.obj k) t ((K.obj k).add x1.1 ((K.obj k).neg x2.1)) =
                 cast (congrArg (fun j => (modTMod (K.obj j) t).Carrier) (Int.sub_add_cancel k 1))
                   (modTMk (K.obj ((k - 1) + 1)) t ((K.d (k - 1)).toFun b))
          rw [hb, ← hcast]))
      (fun u1 u2 hu => by
        rcases hu with ⟨w, hw⟩
        refine Quot.inductionOn u1 (fun x1 hw => ?_) hw
        refine Quot.inductionOn u2 (fun x2 hw => ?_) hw
        refine Quot.inductionOn w (fun z hw => ?_) hw
        let M := cohomMod (complexModT K t) k
        let F : CohomCarrier K k → M.Carrier :=
          Quot.lift
            (fun x => cohomMk (complexModT K t) k (modTMk (K.obj k) t x.1)
              (congrArg (modTMk (K.obj (k + 1)) t) x.2))
            (fun y1 y2 hy => by
              rcases hy with ⟨b0, hb0⟩
              apply Quot.sound
              refine ⟨modTMk (K.obj (k - 1)) t b0, ?_⟩
              have hcast :
                  cast (congrArg (fun j => (modTMod (K.obj j) t).Carrier) (Int.sub_add_cancel k 1))
                    (modTMk (K.obj ((k - 1) + 1)) t ((K.d (k - 1)).toFun b0)) =
                  modTMk (K.obj k) t
                    (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
                      ((K.d (k - 1)).toFun b0)) := by
                have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
                    cast (congrArg (fun i => (modTMod (K.obj i) t).Carrier) hj) (modTMk (K.obj j) t u) =
                    modTMk (K.obj k) t (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) := by
                  intro j hj; subst hj; intro u; rfl
                exact hgen _ (Int.sub_add_cancel k 1) _
              change modTMk (K.obj k) t ((K.obj k).add y1.1 ((K.obj k).neg y2.1)) =
                     cast (congrArg (fun j => (modTMod (K.obj j) t).Carrier) (Int.sub_add_cancel k 1))
                       (modTMk (K.obj ((k - 1) + 1)) t ((K.d (k - 1)).toFun b0))
              rw [hb0, ← hcast])
        have hF : F ((cohomMod K k).add (Quot.mk (cohomRel K k) x1)
                      ((cohomMod K k).neg (Quot.mk (cohomRel K k) x2))) =
                  F ((cohomMod K k).smul t (Quot.mk (cohomRel K k) z)) :=
          congrArg F hw
        have htz0 : modTMk (K.obj k) t ((K.obj k).smul t z.1) =
                    modTMk (K.obj k) t (K.obj k).zero := by
          apply Quot.sound
          refine ⟨z.1, ?_⟩
          have h0 := (K.obj k).add_neg (K.obj k).zero
          rw [(K.obj k).zero_add] at h0
          rw [h0, (K.obj k).add_comm _ (K.obj k).zero, (K.obj k).zero_add]
        have htz_zero :
            F ((cohomMod K k).smul t (Quot.mk (cohomRel K k) z)) = M.zero := by
          apply congrArg (Quot.mk (cohomRel (complexModT K t) k))
          exact Subtype.ext htz0
        have hF_lin :
            M.add (F (Quot.mk (cohomRel K k) x1)) (M.neg (F (Quot.mk (cohomRel K k) x2))) =
            F ((cohomMod K k).add (Quot.mk (cohomRel K k) x1)
                 ((cohomMod K k).neg (Quot.mk (cohomRel K k) x2))) := by
          dsimp only [M, F, cohomMod, cohomAdd, cohomNeg, cohomMk]
          apply congrArg (Quot.mk (cohomRel (complexModT K t) k))
          exact Subtype.ext rfl
        have hdiff :
            M.add (F (Quot.mk (cohomRel K k) x1)) (M.neg (F (Quot.mk (cohomRel K k) x2))) = M.zero :=
          hF_lin.trans (hF.trans htz_zero)
        have hadd := congrArg (fun v => M.add v (F (Quot.mk (cohomRel K k) x2))) hdiff
        rw [M.add_assoc, M.add_comm (M.neg _), M.add_neg,
            M.add_comm _ M.zero, M.zero_add, M.zero_add] at hadd
        exact hadd)
  map_add a b := Quot.inductionOn a fun u => Quot.inductionOn b fun v =>
    Quot.inductionOn u fun x => Quot.inductionOn v fun y => rfl
  map_smul r a := Quot.inductionOn a fun u => Quot.inductionOn u fun x => rfl

/-- The connecting Bockstein relation
      deltaRel K t k c w : Prop
    relating c in H^k(K^\bullet / t K^\bullet) to w in H^{k+1}(K^\bullet):
    there exist x in K^k and y in K^{k+1} such that
      (1) d^k(x) = t * y,
      (2) pi(x) is a cocycle representing c in H^k(K^\bullet / t K^\bullet),
      (3) y is a cocycle representing w in H^{k+1}(K^\bullet). -/
def deltaRel {R : CRing} (K : CoComplex R) (t : R.Carrier) (k : Int)
    (c : (cohomMod (complexModT K t) k).Carrier)
    (w : (cohomMod K (k + 1)).Carrier) : Prop :=
  ∃ (x : (K.obj k).Carrier) (y : (K.obj (k + 1)).Carrier)
    (hx : (modTMap (K.d k) t).toFun (modTMk (K.obj k) t x) = (modTMod (K.obj (k + 1)) t).zero)
    (hy : (K.d (k + 1)).toFun y = (K.obj (k + 1 + 1)).zero),
    (K.d k).toFun x = (K.obj (k + 1)).smul t y ∧
    cohomMk (complexModT K t) k (modTMk (K.obj k) t x) hx = c ∧
    cohomMk K (k + 1) y hy = w

/-! ## Section 4: Concrete Polynomial Ring Z[t] and Concrete Families of Complexes -/

/-- Univariate integer polynomials Z[t] represented as finitely supported functions Nat -> Int. -/
abbrev ZPoly : Type :=
  { f : Nat → Int // ∃ N : Nat, ∀ k : Nat, N ≤ k → f k = 0 }

/-- Finite integer sum sum_{i=0}^{m} g(i). -/
def sumNatInt (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | m + 1 => sumNatInt g m + g (m + 1)

/-- Cauchy convolution product of two integer coefficient sequences. -/
def zpolyMulFn (f g : Nat → Int) (k : Nat) : Int :=
  sumNatInt (fun i => f i * g (k - i)) k

/-- The polynomial ring Z[t] as a CRing. -/
def zpolyRing : CRing where
  Carrier := ZPoly
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  one := ⟨fun k => if k == 0 then 1 else 0, ⟨1, fun k hk => by
    have hne : (k == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]⟩⟩
  add p q := ⟨fun k => p.1 k + q.1 k, by
    rcases p.2 with ⟨Np, hNp⟩
    rcases q.2 with ⟨Nq, hNq⟩
    refine ⟨Nat.max Np Nq, fun k hk => ?_⟩
    dsimp only
    rw [hNp k (Nat.le_trans (Nat.le_max_left Np Nq) hk),
        hNq k (Nat.le_trans (Nat.le_max_right Np Nq) hk), Int.add_zero]⟩
  mul p q := ⟨zpolyMulFn p.1 q.1, by
    rcases p.2 with ⟨Np, hNp⟩
    rcases q.2 with ⟨Nq, hNq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    have hzero : ∀ (g : Nat → Int) (m : Nat), (∀ i, i ≤ m → g i = 0) → sumNatInt g m = 0 := by
      intro g m
      induction m with
      | zero => intro h; exact h 0 (Nat.le_refl 0)
      | succ m' ih =>
        intro h
        dsimp only [sumNatInt]
        rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (m' + 1) (Nat.le_refl _), Int.add_zero]
    apply hzero
    intro i hi
    by_cases h1 : Np ≤ i
    · rw [hNp i h1, Int.zero_mul]
    · have h2 : Nq ≤ k - i := by omega
      rw [hNq (k - i) h2, Int.mul_zero]⟩
  neg p := ⟨fun k => -p.1 k, by
    rcases p.2 with ⟨Np, hNp⟩
    exact ⟨Np, fun k hk => by dsimp only; rw [hNp k hk]; rfl⟩⟩
  add_assoc p q r := Subtype.ext (funext fun k => Int.add_assoc (p.1 k) (q.1 k) (r.1 k))
  add_comm p q := Subtype.ext (funext fun k => Int.add_comm (p.1 k) (q.1 k))
  zero_add p := Subtype.ext (funext fun k => Int.zero_add (p.1 k))
  add_neg p := Subtype.ext (funext fun k => Int.add_right_neg (p.1 k))
  mul_assoc p q r := Subtype.ext (funext fun k => by
    dsimp only [zpolyMulFn]
    have hmul_r : ∀ (g : Nat → Int) (c : Int) (m : Nat),
        sumNatInt (fun i => g i * c) m = sumNatInt g m * c := by
      intro g c m
      induction m with
      | zero => rfl
      | succ m' ih => dsimp only [sumNatInt]; rw [ih, Int.add_mul]
    have hmul_l : ∀ (c : Int) (g : Nat → Int) (m : Nat),
        sumNatInt (fun i => c * g i) m = c * sumNatInt g m := by
      intro c g m
      induction m with
      | zero => rfl
      | succ m' ih => dsimp only [sumNatInt]; rw [ih, Int.mul_add]
    have hswap : ∀ (F : Nat → Nat → Int) (n : Nat),
        sumNatInt (fun s => sumNatInt (fun i => F i (s - i)) s) n =
        sumNatInt (fun i => sumNatInt (fun j => F i j) (n - i)) n := by
      intro F n
      induction n with
      | zero => rfl
      | succ n' ih =>
        dsimp only [sumNatInt]
        rw [ih]
        have hterm : ∀ m : Nat, m ≤ n' →
            sumNatInt (fun i => sumNatInt (fun j => F i j) (n' + 1 - i)) m =
            sumNatInt (fun i => sumNatInt (fun j => F i j) (n' - i)) m +
            sumNatInt (fun i => F i (n' + 1 - i)) m := by
          intro m hm
          induction m with
          | zero =>
            dsimp only [sumNatInt]
            have h1 : n' + 1 - 0 = (n' - 0) + 1 := by omega
            rw [h1]; rfl
          | succ m' ihm =>
            dsimp only [sumNatInt]
            rw [ihm (Nat.le_of_succ_le hm)]
            have h1 : n' + 1 - (m' + 1) = (n' - (m' + 1)) + 1 := by omega
            rw [h1]; dsimp only [sumNatInt]; omega
        rw [hterm n' (Nat.le_refl n'), Nat.sub_self]
        dsimp only [sumNatInt]; omega
    have hL :
        sumNatInt (fun s => sumNatInt (fun i => p.1 i * q.1 (s - i)) s * r.1 (k - s)) k =
        sumNatInt (fun s => sumNatInt (fun i => (p.1 i * q.1 (s - i)) * r.1 (k - s)) s) k := by
      congr 1; funext s; exact (hmul_r _ _ s).symm
    rw [hL]
    have hL2 :
        sumNatInt (fun s => sumNatInt (fun i => p.1 i * q.1 (s - i) * r.1 (k - s)) s) k =
        sumNatInt (fun s => sumNatInt (fun i => p.1 i * q.1 (s - i) * r.1 (k - (i + (s - i)))) s) k := by
      suffices ∀ m, sumNatInt (fun s => sumNatInt (fun i => p.1 i * q.1 (s - i) * r.1 (k - s)) s) m =
                    sumNatInt (fun s => sumNatInt (fun i => p.1 i * q.1 (s - i) * r.1 (k - (i + (s - i)))) s) m from this k
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
        dsimp only [sumNatInt]
        rw [ih]
        congr 1
        suffices ∀ t, t ≤ m' + 1 →
            sumNatInt (fun i => p.1 i * q.1 (m' + 1 - i) * r.1 (k - (m' + 1))) t =
            sumNatInt (fun i => p.1 i * q.1 (m' + 1 - i) * r.1 (k - (i + (m' + 1 - i)))) t from this _ (Nat.le_refl _)
        intro t ht
        induction t with
        | zero =>
          dsimp only [sumNatInt]
          rw [Nat.sub_zero, Nat.zero_add]
        | succ t' iht =>
          dsimp only [sumNatInt]
          rw [iht (Nat.le_of_succ_le ht)]
          have hadd : t' + 1 + (m' + 1 - (t' + 1)) = m' + 1 := by omega
          rw [hadd]
    rw [hL2, hswap (fun i j => p.1 i * q.1 j * r.1 (k - (i + j))) k]
    have hR :
        sumNatInt (fun i => p.1 i * sumNatInt (fun j => q.1 j * r.1 (k - i - j)) (k - i)) k =
        sumNatInt (fun i => sumNatInt (fun j => p.1 i * (q.1 j * r.1 (k - i - j))) (k - i)) k := by
      congr 1; funext i; exact (hmul_l _ _ (k - i)).symm
    rw [hR]
    congr 1; funext i; congr 1; funext j
    rw [Int.mul_assoc, Nat.sub_sub])
  mul_comm p q := Subtype.ext (funext fun k => by
    dsimp only [zpolyMulFn]
    have hrev : ∀ (g : Nat → Int), sumNatInt (fun i => g (k - i)) k = sumNatInt g k := by
      intro g
      suffices h : ∀ m : Nat, m ≤ k →
          sumNatInt (fun i => g (k - i)) m + sumNatInt g (k - m) =
          sumNatInt g k + g (k - m) by
        have h0 := h k (Nat.le_refl k)
        rw [Nat.sub_self] at h0
        dsimp only [sumNatInt] at h0
        omega
      intro m hm
      induction m with
      | zero =>
        dsimp only [sumNatInt]
        rw [Nat.sub_zero]; omega
      | succ m' ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        have hsub : k - m' = (k - (m' + 1)) + 1 := by omega
        dsimp only [sumNatInt]
        rw [hsub] at hprev
        dsimp only [sumNatInt] at hprev
        omega
    rw [← hrev (fun i => p.1 i * q.1 (k - i))]
    suffices ∀ m, m ≤ k →
        sumNatInt (fun i => p.1 (k - i) * q.1 (k - (k - i))) m =
        sumNatInt (fun i => q.1 i * p.1 (k - i)) m from this k (Nat.le_refl k)
    intro m hm
    induction m with
    | zero =>
      dsimp only [sumNatInt]
      rw [Nat.sub_zero, Nat.sub_self, Int.mul_comm]
    | succ m' ih =>
      dsimp only [sumNatInt]
      rw [ih (Nat.le_of_succ_le hm)]
      have hsub : k - (k - (m' + 1)) = m' + 1 := by omega
      rw [hsub, Int.mul_comm])
  one_mul p := Subtype.ext (funext fun k => by
    dsimp only [zpolyMulFn]
    suffices ∀ m, sumNatInt (fun i => (if (i == 0) = true then (1 : Int) else 0) * p.1 (k - i)) m = p.1 k from this k
    intro m
    induction m with
    | zero =>
      dsimp only [sumNatInt]
      rw [Nat.sub_zero]
      have h0 : (0 == 0) = true := rfl
      simp only [h0, ↓reduceIte, Int.one_mul]
    | succ m' ih =>
      dsimp only [sumNatInt]
      rw [ih]
      have hne : (m' + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero])
  left_distrib p q r := Subtype.ext (funext fun k => by
    dsimp only [zpolyMulFn]
    have hadd : ∀ (g1 g2 : Nat → Int) (m : Nat),
        sumNatInt (fun i => g1 i + g2 i) m = sumNatInt g1 m + sumNatInt g2 m := by
      intro g1 g2 m
      induction m with
      | zero => rfl
      | succ m' ih => dsimp only [sumNatInt]; rw [ih]; omega
    have h1 : (fun i => p.1 i * (q.1 (k - i) + r.1 (k - i))) =
              (fun i => p.1 i * q.1 (k - i) + p.1 i * r.1 (k - i)) :=
      funext fun i => Int.mul_add _ _ _
    rw [h1, hadd])

/-- The indeterminate t in Z[t]. -/
def zpolyVar : zpolyRing.Carrier :=
  ⟨fun k => if k == 1 then 1 else 0, ⟨2, fun k hk => by
    have hne : (k == 1) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]⟩⟩

/-- The concrete non-Cohen-Macaulay flat degeneration complex over Z[t]
    concentrated in degrees [-n, -n+1]:
      K^{-n}   = Z[t] \oplus Z[t]   (free of rank 2)
      K^{-n+1} = Z[t]               (free of rank 1)
      K^k      = 0                  otherwise
      d^{-n}(a, b) = t * b.
    Models a proper flat family with n-dimensional fibers over S = Spec(Z[t])
    whose generic fiber (t != 0) is Cohen-Macaulay while the special fiber
    at t = 0 is non-Cohen-Macaulay. -/
def nonCmObj (n : Nat) (k : Int) : RMod zpolyRing :=
  if k = -(Int.ofNat n) then prodMod (selfMod zpolyRing) (selfMod zpolyRing)
  else if k = -(Int.ofNat n) + 1 then selfMod zpolyRing
  else zeroMod zpolyRing

/-- Differential of the non-Cohen-Macaulay degeneration complex at degree -n. -/
def nonCmDiffAt (n : Nat) :
    ModHom (nonCmObj n (-(Int.ofNat n))) (nonCmObj n (-(Int.ofNat n) + 1)) :=
  have h1 : ¬ (-(Int.ofNat n) + 1 = -(Int.ofNat n)) := by omega
  have hdom : (nonCmObj n (-(Int.ofNat n))) = prodMod (selfMod zpolyRing) (selfMod zpolyRing) := by
    dsimp only [nonCmObj]; rw [if_pos rfl]
  have hcod : (nonCmObj n (-(Int.ofNat n) + 1)) = selfMod zpolyRing := by
    dsimp only [nonCmObj]; rw [if_neg h1, if_pos rfl]
  let core : ModHom (prodMod (selfMod zpolyRing) (selfMod zpolyRing)) (selfMod zpolyRing) :=
    { toFun := fun p => zpolyRing.mul zpolyVar p.2
      map_add := fun x y => zpolyRing.left_distrib zpolyVar x.2 y.2
      map_smul := fun r x => by
        let b : zpolyRing.Carrier := x.2
        exact (zpolyRing.mul_assoc zpolyVar r b).symm.trans
          ((congrArg (fun u => zpolyRing.mul u b) (zpolyRing.mul_comm zpolyVar r)).trans
            (zpolyRing.mul_assoc r zpolyVar b)) }
  hdom.symm ▸ hcod.symm ▸ core

/-- Differential of the non-Cohen-Macaulay degeneration complex. -/
def nonCmDiff (n : Nat) (k : Int) : ModHom (nonCmObj n k) (nonCmObj n (k + 1)) :=
  if h : k = -(Int.ofNat n) then
    h ▸ nonCmDiffAt n
  else
    zeroModHom (nonCmObj n k) (nonCmObj n (k + 1))

/-- The non-Cohen-Macaulay degeneration complex over Z[t]. -/
def nonCmComplex (n : Nat) : CoComplex zpolyRing where
  obj := nonCmObj n
  d := nonCmDiff n
  d_comp_d k x := by
    dsimp only [nonCmDiff]
    by_cases h : k = -(Int.ofNat n)
    · rw [dif_pos h]
      have hne : ¬ (k + 1 = -(Int.ofNat n)) := by omega
      rw [dif_neg hne]
      rfl
    · rw [dif_neg h]
      by_cases h1 : k + 1 = -(Int.ofNat n)
      · rw [dif_pos h1]
        have hx0 : (zeroModHom (nonCmObj n k) (nonCmObj n (k + 1))).toFun x =
                   (nonCmObj n (k + 1)).zero := rfl
        rw [hx0]
        have hzero_map : ∀ (M N : RMod zpolyRing) (f : ModHom M N), f.toFun M.zero = N.zero := by
          intro M N f
          have ha := f.map_add M.zero M.zero
          rw [M.zero_add] at ha
          have hb := congrArg (fun u => N.add u (N.neg (f.toFun M.zero))) ha
          rw [N.add_neg, N.add_assoc, N.add_neg, N.add_comm _ N.zero, N.zero_add] at hb
          exact hb.symm
        exact hzero_map _ _ _
      · rw [dif_neg h1]
        rfl

/-- The Cohen-Macaulay model complex over Z[t] concentrated in degree -n:
      K^{-n} = Z[t], K^k = 0 for k != -n. -/
def cmObj (n : Nat) (k : Int) : RMod zpolyRing :=
  if k = -(Int.ofNat n) then selfMod zpolyRing else zeroMod zpolyRing

/-- The Cohen-Macaulay model complex over Z[t]. -/
def cmComplex (n : Nat) : CoComplex zpolyRing where
  obj := cmObj n
  d k := zeroModHom (cmObj n k) (cmObj n (k + 1))
  d_comp_d _ _ := rfl

/-- The non-Cohen-Macaulay trivial-product complex over Z[t]:
      K^{-n} = Z[t], K^{-n+1} = Z[t], d = 0.
    Here H^{-n+1}(K^\bullet) = Z[t] != 0 (non-CM), yet it is t-torsion-free,
    so base change at G = Z[t]/(t) STILL succeeds! -/
def prodNonCmObj (n : Nat) (k : Int) : RMod zpolyRing :=
  if k = -(Int.ofNat n) then selfMod zpolyRing
  else if k = -(Int.ofNat n) + 1 then selfMod zpolyRing
  else zeroMod zpolyRing

/-- The non-Cohen-Macaulay trivial-product complex over Z[t]. -/
def prodNonCmComplex (n : Nat) : CoComplex zpolyRing where
  obj := prodNonCmObj n
  d k := zeroModHom (prodNonCmObj n k) (prodNonCmObj n (k + 1))
  d_comp_d _ _ := rfl

/-- Z as a Z[t]-module via evaluation at t = 0 (modeling O_S/(t) = k(0)). -/
def zEval0Mod : RMod zpolyRing where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul p a := p.1 0 * a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  smul_add p a b := Int.mul_add (p.1 0) a b
  add_smul p q a := Int.add_mul (p.1 0) (q.1 0) a
  mul_smul p q a := by
    change (p.1 0 * q.1 0) * a = p.1 0 * (q.1 0 * a)
    exact Int.mul_assoc (p.1 0) (q.1 0) a
  one_smul a := Int.one_mul a

/-! ## Section 5: Main Theorem (Complete Resolution of MO 27794) -/

/-- Complete formalization and resolution of MathOverflow 27794:
    1. Fundamental Base-Change Short Exact Sequence & Exact Criterion:
       For any commutative ring R, element t in R, degree k = -n, and cochain
       complex K^\bullet of t-torsion-free R-modules with K^{k-1} = 0:
         (a) alpha : H^k(K^\bullet)/t H^k(K^\bullet) -> H^k(K^\bullet / t K^\bullet)
             is ALWAYS injective.
         (b) The Bockstein relation deltaRel K t k defines a unique, total
             R-linear map into the t-torsion submodule H^{k+1}(K^\bullet)[t].
         (c) Exactness in the middle: deltaRel K t k c 0 <-> c in im(alpha).
         (d) Surjectivity of delta onto H^{k+1}(K^\bullet)[t].
         (e) Exact Criterion: alpha is surjective (hence an isomorphism) if
             and only if H^{k+1}(K^\bullet)[t] = 0.
    2. Affirmative Regimes (when the two functors DO agree):
       (a) Cohen-Macaulay fibers (H^{k+1}(K^\bullet) = 0) imply alpha is
           bijective for every t in R.
       (b) Finite-free (locally free) sheaves G = R^r: H^k(K^\bullet \otimes R^r)
           is canonically isomorphic to (H^k(K^\bullet))^r unconditionally,
           without any Cohen-Macaulay hypothesis.
       (c) Non-CM trivial-product family prodNonCmComplex n over Z[t]:
           H^{-n+1} is nonzero (non-CM) yet t-torsion-free, so alpha at
           G = Z[t]/(t) is STILL bijective.
    3. Negative Resolution of MO 27794 in General:
       Over the reduced base ring R = Z[t] (proved reduced) and for every
       fiber dimension n : Nat, the S-flat complex nonCmComplex n satisfies:
         (a) Every term is t-torsion-free and K^{-n-1} = 0.
         (b) omega_{X/S} = H^{-n}(K^\bullet) is isomorphic to Z[t] (nonzero,
             free of rank 1).
         (c) H^{-n+1}(K^\bullet) is isomorphic to Z = Z[t]/(t) (nonzero
             pure t-torsion).
         (d) For G = Z[t]/(t),
             f^* G \otimes omega_{X/S} = H^{-n}(K^\bullet)/t H^{-n}(K^\bullet)
             is isomorphic to Z, whereas
             H^{-n}(f^! G) = H^{-n}(K^\bullet / t K^\bullet)
             is isomorphic to Z \oplus Z.
         (e) Consequently, there does NOT exist ANY Z[t]-module isomorphism
             (and in fact no additive bijection at all) between
             H^{-n}(K^\bullet)/t H^{-n}(K^\bullet) and
             H^{-n}(K^\bullet / t K^\bullet), while for the Cohen-Macaulay
             model cmComplex n the comparison map alpha IS bijective. -/
theorem main :
    -- Part 1: Fundamental base-change exact sequence and exact criterion
    (∀ (R : CRing) (t : R.Carrier) (K : CoComplex R) (k : Int),
      ComplexTTorsionFree K t →
      IsZeroMod (K.obj (k - 1)) →
      -- (1a) alpha is always injective
      (∀ u1 u2, (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2 → u1 = u2) ∧
      -- (1b) deltaRel is total, functional, and lands in H^{k+1}(K)[t]
      (∀ c, ∃ w, deltaRel K t k c w ∧ IsTTorsion (cohomMod K (k + 1)) t w ∧
        ∀ w', deltaRel K t k c w' → w' = w) ∧
      -- (1c) exactness in the middle: ker(delta) = im(alpha)
      (∀ c, deltaRel K t k c (cohomMod K (k + 1)).zero ↔
        ∃ u, (baseChangeAlpha K t k).toFun u = c) ∧
      -- (1d) surjectivity of delta onto H^{k+1}(K)[t]
      (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → ∃ c, deltaRel K t k c w) ∧
      -- (1e) exact criterion: alpha is surjective iff H^{k+1}(K)[t] = 0
      ((∀ c, ∃ u, (baseChangeAlpha K t k).toFun u = c) ↔
        (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → w = (cohomMod K (k + 1)).zero))) ∧
    -- Part 2: Affirmative regimes (CM fibers, finite-free G, non-CM t-torsion-free family)
    ((∀ (R : CRing) (t : R.Carrier) (K : CoComplex R) (k : Int),
        ComplexTTorsionFree K t →
        IsZeroMod (K.obj (k - 1)) →
        IsZeroMod (cohomMod K (k + 1)) →
        (∀ u1 u2, (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2 → u1 = u2) ∧
        (∀ c, ∃ u, (baseChangeAlpha K t k).toFun u = c)) ∧
     (∀ (R : CRing) (K : CoComplex R) (r : Nat) (k : Int),
        Nonempty (ModIso (cohomMod (complexPow K r) k) (powMod (cohomMod K k) r))) ∧
     (∀ n : Nat,
        ¬ IsZeroMod (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)) ∧
        (∀ u1 u2,
          (baseChangeAlpha (prodNonCmComplex n) zpolyVar (-(Int.ofNat n))).toFun u1 =
          (baseChangeAlpha (prodNonCmComplex n) zpolyVar (-(Int.ofNat n))).toFun u2 → u1 = u2) ∧
        (∀ c, ∃ u,
          (baseChangeAlpha (prodNonCmComplex n) zpolyVar (-(Int.ofNat n))).toFun u = c))) ∧
    -- Part 3: Concrete counterexample over reduced base Z[t] refuting the general claim
    (IsReduced zpolyRing ∧
     ∀ n : Nat,
       ComplexTTorsionFree (nonCmComplex n) zpolyVar ∧
       IsZeroMod ((nonCmComplex n).obj (-(Int.ofNat n) - 1)) ∧
       Nonempty (ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n))) (selfMod zpolyRing)) ∧
       Nonempty (ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) zEval0Mod) ∧
       ¬ IsZeroMod (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) ∧
       Nonempty (ModIso
         (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar)
         zEval0Mod) ∧
       Nonempty (ModIso
         (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))
         (prodMod zEval0Mod zEval0Mod)) ∧
       ¬ Nonempty (ModIso
         (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar)
         (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))) ∧
       -- Contrast with the Cohen-Macaulay model cmComplex n
       (IsZeroMod (cohomMod (cmComplex n) (-(Int.ofNat n) + 1)) ∧
        (∀ u1 u2,
          (baseChangeAlpha (cmComplex n) zpolyVar (-(Int.ofNat n))).toFun u1 =
          (baseChangeAlpha (cmComplex n) zpolyVar (-(Int.ofNat n))).toFun u2 → u1 = u2) ∧
        (∀ c, ∃ u,
          (baseChangeAlpha (cmComplex n) zpolyVar (-(Int.ofNat n))).toFun u = c))) := by
  sorry

end OMA.S_mo_27794
