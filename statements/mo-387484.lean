import Mathlib.Init

/-!
# Problem mo-387484: Which algebra is F_p ⊗_{HH^*(F_p)} F_p?

Let p be a prime and let HH^*(F_p) = HH^*(F_p / Z) be the Hochschild cohomology of F_p
over Z, whose underlying E_1-ring is F_p[x] with |x| = 2. The derived tensor product
F_p ⊗_{HH^*(F_p)}^L F_p has cohomology F_p in cohomological degrees 0 and 1, and carries
an E_1-algebra structure over Z induced by the E_2-structure on HH^*(F_p).

By Koszul / double-centralizer duality over Z, this Z-dg-algebra is quasi-isomorphic to
RHom_Z(F_p, F_p) = End_Z(K_Z(p)), where K_Z(p) = (Z --p--> Z) is the Koszul resolution
of F_p over Z. We formalize the complete algebraic identification and separation theorem:

1. Cohomology and double centralizer of E_Z = End_Z(K_Z(p)):
   H^0(E_Z) ≅ F_p as rings, H^1(E_Z) ≅ F_p as abelian groups, H^n(E_Z) = 0 for n ∉ {0, 1},
   and the degree-0 centralizer of E_Z (acting on K_Z(p)) is isomorphic to Z as a ring.
2. Quasi-isomorphism invariance of the derived mod-p reduction functor
   A ↦ H^0(A ⊗_Z K_Z(p)): any finite zig-zag of Z-dg-algebra quasi-isomorphisms
   A ~ B induces a ring isomorphism H^0(A ⊗_Z K_Z(p)) ≅ H^0(B ⊗_Z K_Z(p)).
3. Separation from F_p-dg-algebras (including RHom_{F_p[[t]]}(F_p, F_p)):
   H^0(E_Z ⊗_Z K_Z(p)) ≅ F_p × F_p (split and reduced), whereas for every F_p-dga B
   with H^0(B) ≅ F_p and H^1(B) ≅ F_p (in particular End_R(K_R(t)) for any equal-char-p
   DVR-like ring R such as F_p[[t]], which we also construct), H^0(B ⊗_Z K_Z(p)) ≅ F_p[η]/(η^2)
   (non-reduced with nonzero nilpotent η), so E_Z is not quasi-isomorphic to B.
4. Separation from all totally ramified extensions A of Z_p with ramification index e ≥ 2:
   for any Z-torsion-free commutative ring A with non-zero-divisor π, A/(π) ≅ F_p, and
   p = u * π^e (u ∈ A^×, e ≥ 2), End_A(K_A(π)) has cohomology F_p in degrees 0 and 1,
   satisfies H^0(End_A(K_A(π)) ⊗_Z K_Z(p)) ≅ F_p[η]/(η^2), and is therefore not
   quasi-isomorphic to E_Z over Z. Moreover, such rings exist for every e ≥ 2
   (witnessed by Z[π]/(π^e - p)).
-/

namespace OMA.S_mo_387484

/-- Elementary primality predicate on natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- An abelian group. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Natural-number scalar multiplication in an abelian group. -/
def nsmul (G : AbGrp) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (nsmul G n x) x

/-- Integer scalar multiplication in an abelian group. -/
def zsmul (G : AbGrp) : Int → G.carrier → G.carrier
  | Int.ofNat n, x => nsmul G n x
  | Int.negSucc n, x => G.neg (nsmul G (n + 1) x)

/-- A unital associative ring. -/
structure RingObj extends AbGrp where
  one : carrier
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Natural-number powers in a ring. -/
def ringPow (R : RingObj) (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (ringPow R x n) x

/-- Isomorphism of unital associative rings. -/
def RingIso (R S : RingObj) : Prop :=
  ∃ f : R.carrier → S.carrier,
    f R.one = S.one ∧
    (∀ x y, f (R.add x y) = S.add (f x) (f y)) ∧
    (∀ x y, f (R.mul x y) = S.mul (f x) (f y)) ∧
    (∀ x y, f x = f y → x = y) ∧
    (∀ y, ∃ x, f x = y)

/-- The ring of integers Z. -/
def intRing : RingObj where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  one := 1
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- The trivial zero abelian group. -/
def unitAbGrp : AbGrp where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- The prime field F_p = Z / pZ realized on Fin p. -/
def fpRing (p : Nat) (hp : p ≥ 2) : RingObj where
  carrier := Fin p
  zero := ⟨0, by omega⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(p - a.val % p) % p, Nat.mod_lt _ (by omega)⟩
  add_assoc := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add := fun a => Fin.ext (by
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_left_neg := fun a => Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Nat.le_of_lt a.isLt),
      Nat.mod_self])
  add_comm := fun a b => Fin.ext (by dsimp only; rw [Nat.add_comm])
  one := ⟨1 % p, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
  mul_assoc := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  one_mul := fun a => Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt])
  mul_one := fun a => Fin.ext (by
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt a.isLt])
  left_distrib := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
  right_distrib := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])

/-- Product of two rings R × S. -/
def prodRing (R S : RingObj) : RingObj where
  carrier := R.carrier × S.carrier
  zero := (R.zero, S.zero)
  add := fun x y => (R.add x.1 y.1, S.add x.2 y.2)
  neg := fun x => (R.neg x.1, S.neg x.2)
  add_assoc := fun a b c => Prod.ext (R.add_assoc a.1 b.1 c.1) (S.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (R.zero_add a.1) (S.zero_add a.2)
  add_left_neg := fun a => Prod.ext (R.add_left_neg a.1) (S.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (R.add_comm a.1 b.1) (S.add_comm a.2 b.2)
  one := (R.one, S.one)
  mul := fun x y => (R.mul x.1 y.1, S.mul x.2 y.2)
  mul_assoc := fun a b c => Prod.ext (R.mul_assoc a.1 b.1 c.1) (S.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (R.one_mul a.1) (S.one_mul a.2)
  mul_one := fun a => Prod.ext (R.mul_one a.1) (S.mul_one a.2)
  left_distrib := fun a b c => Prod.ext (R.left_distrib a.1 b.1 c.1) (S.left_distrib a.2 b.2 c.2)
  right_distrib := fun a b c => Prod.ext (R.right_distrib a.1 b.1 c.1) (S.right_distrib a.2 b.2 c.2)

/-- Ring of dual numbers R[η]/(η^2). -/
def dualNumRing (R : RingObj) : RingObj where
  carrier := R.carrier × R.carrier
  zero := (R.zero, R.zero)
  add := fun x y => (R.add x.1 y.1, R.add x.2 y.2)
  neg := fun x => (R.neg x.1, R.neg x.2)
  add_assoc := fun a b c => Prod.ext (R.add_assoc a.1 b.1 c.1) (R.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (R.zero_add a.1) (R.zero_add a.2)
  add_left_neg := fun a => Prod.ext (R.add_left_neg a.1) (R.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (R.add_comm a.1 b.1) (R.add_comm a.2 b.2)
  one := (R.one, R.zero)
  mul := fun x y => (R.mul x.1 y.1, R.add (R.mul x.1 y.2) (R.mul x.2 y.1))
  mul_assoc := fun a b c => Prod.ext (R.mul_assoc a.1 b.1 c.1) (by
    dsimp only
    rw [R.left_distrib, R.right_distrib, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.add_assoc])
  one_mul := fun a => Prod.ext (R.one_mul a.1) (by
    dsimp only
    have h0 : R.mul R.zero a.1 = R.zero := by
      have h := R.right_distrib R.zero R.zero a.1
      rw [R.zero_add] at h
      have h1 := congrArg (fun z => R.add (R.neg (R.mul R.zero a.1)) z) h
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    rw [R.one_mul, h0, R.add_comm, R.zero_add])
  mul_one := fun a => Prod.ext (R.mul_one a.1) (by
    dsimp only
    have h0 : R.mul a.1 R.zero = R.zero := by
      have h := R.left_distrib a.1 R.zero R.zero
      rw [R.zero_add] at h
      have h1 := congrArg (fun z => R.add (R.neg (R.mul a.1 R.zero)) z) h
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    rw [h0, R.mul_one, R.zero_add])
  left_distrib := fun a b c => Prod.ext (R.left_distrib a.1 b.1 c.1) (by
    dsimp only
    rw [R.left_distrib, R.left_distrib, R.add_assoc, ← R.add_assoc (R.mul a.1 c.2),
      R.add_comm (R.mul a.1 c.2) (R.mul a.2 b.1), R.add_assoc (R.mul a.2 b.1), ← R.add_assoc])
  right_distrib := fun a b c => Prod.ext (R.right_distrib a.1 b.1 c.1) (by
    dsimp only
    rw [R.right_distrib, R.right_distrib, R.add_assoc, ← R.add_assoc (R.mul b.1 c.2),
      R.add_comm (R.mul b.1 c.2) (R.mul a.2 c.1), R.add_assoc (R.mul a.2 c.1), ← R.add_assoc])

/-- Sign (-1)^n in Z for an integer cohomological degree n. -/
def signInt (n : Int) : Int :=
  if n % 2 = 0 then 1 else -1

/-- A cochain differential graded algebra over Z. -/
structure ZDGA where
  deg : Int → AbGrp
  d : ∀ n : Int, (deg n).carrier → (deg (n + 1)).carrier
  d_add : ∀ n x y, d n ((deg n).add x y) = (deg (n + 1)).add (d n x) (d n y)
  d_sq : ∀ n x, d (n + 1) (d n x) = (deg ((n + 1) + 1)).zero
  one : (deg 0).carrier
  mul : ∀ m n : Int, (deg m).carrier → (deg n).carrier → (deg (m + n)).carrier
  d_one : d 0 one = (deg 1).zero
  mul_add_left : ∀ m n x y z,
    mul m n x ((deg n).add y z) = (deg (m + n)).add (mul m n x y) (mul m n x z)
  mul_add_right : ∀ m n x y z,
    mul m n ((deg m).add x y) z = (deg (m + n)).add (mul m n x z) (mul m n y z)
  mul_assoc : ∀ m n k x y z,
    (Int.add_assoc m n k) ▸ mul (m + n) k (mul m n x y) z = mul m (n + k) x (mul n k y z)
  one_mul : ∀ n x, (Int.zero_add n) ▸ mul 0 n one x = x
  mul_one : ∀ n x, (Int.add_zero n) ▸ mul n 0 x one = x
  d_mul : ∀ m n x y,
    d (m + n) (mul m n x y) =
      (deg ((m + n) + 1)).add
        ((by omega : (m + 1) + n = (m + n) + 1) ▸ mul (m + 1) n (d m x) y)
        (zsmul (deg ((m + n) + 1)) (signInt m)
          ((Int.add_assoc m n 1).symm ▸ mul m (n + 1) x (d n y)))

/-- Morphism of cochain Z-dg-algebras. -/
structure ZDGAHom (A B : ZDGA) where
  toFun : ∀ n : Int, (A.deg n).carrier → (B.deg n).carrier
  map_add : ∀ n x y, toFun n ((A.deg n).add x y) = (B.deg n).add (toFun n x) (toFun n y)
  map_d : ∀ n x, toFun (n + 1) (A.d n x) = B.d n (toFun n x)
  map_one : toFun 0 A.one = B.one
  map_mul : ∀ m n x y, toFun (m + n) (A.mul m n x y) = B.mul m n (toFun m x) (toFun n y)

/-- Cocycles in degree n of a Z-dga. -/
def Cocycle (A : ZDGA) (n : Int) : Type :=
  { x : (A.deg n).carrier // A.d n x = (A.deg (n + 1)).zero }

/-- Coboundary equivalence relation on degree-n cocycles. -/
def CohomRel (A : ZDGA) (n : Int) (x y : Cocycle A n) : Prop :=
  ∃ z : (A.deg (n - 1)).carrier,
    (A.deg n).add x.val ((A.deg n).neg y.val) = (by omega : (n - 1) + 1 = n) ▸ A.d (n - 1) z

/-- Degree-n cohomology quotient type H^n(A). -/
def Cohom (A : ZDGA) (n : Int) : Type :=
  Quot (CohomRel A n)

/-- Induced map on degree-n cohomology H^n(f) : H^n(A) → H^n(B). -/
def mapCohom {A B : ZDGA} (f : ZDGAHom A B) (n : Int) : Cohom A n → Cohom B n :=
  Quot.lift
    (fun x => Quot.mk (CohomRel B n)
      ⟨f.toFun n x.val, by
        rw [← f.map_d, x.property]
        have h := f.map_add (n + 1) (A.deg (n + 1)).zero (A.deg (n + 1)).zero
        rw [(A.deg (n + 1)).zero_add] at h
        have h1 := congrArg (fun z => (B.deg (n + 1)).add ((B.deg (n + 1)).neg (f.toFun (n + 1) (A.deg (n + 1)).zero)) z) h
        rw [(B.deg (n + 1)).add_left_neg, ← (B.deg (n + 1)).add_assoc,
          (B.deg (n + 1)).add_left_neg, (B.deg (n + 1)).zero_add] at h1
        exact h1.symm⟩)
    (fun a b ⟨z, hz⟩ => Quot.sound ⟨f.toFun (n - 1) z, by
      have hneg : ∀ (m : Int) (u : (A.deg m).carrier),
          f.toFun m ((A.deg m).neg u) = (B.deg m).neg (f.toFun m u) := by
        intro m u
        have h0 : f.toFun m (A.deg m).zero = (B.deg m).zero := by
          have h := f.map_add m (A.deg m).zero (A.deg m).zero
          rw [(A.deg m).zero_add] at h
          have h1 := congrArg (fun w => (B.deg m).add ((B.deg m).neg (f.toFun m (A.deg m).zero)) w) h
          rw [(B.deg m).add_left_neg, ← (B.deg m).add_assoc,
            (B.deg m).add_left_neg, (B.deg m).zero_add] at h1
          exact h1.symm
        have h := f.map_add m ((A.deg m).neg u) u
        rw [(A.deg m).add_left_neg, h0] at h
        have h1 := congrArg (fun w => (B.deg m).add w ((B.deg m).neg (f.toFun m u))) h
        rw [(B.deg m).zero_add, (B.deg m).add_assoc, (B.deg m).add_comm (f.toFun m u),
          (B.deg m).add_left_neg, (B.deg m).add_comm, (B.deg m).zero_add] at h1
        exact h1.symm
      rw [← hneg n b.val, ← f.map_add n a.val ((A.deg n).neg b.val), hz]
      have hcast : ∀ {k : Int} (hk : k = n) (v : (A.deg k).carrier),
          f.toFun n (hk ▸ v) = hk ▸ f.toFun k v := by
        intro k hk v; cases hk; rfl
      rw [hcast (by omega : (n - 1) + 1 = n) (A.d (n - 1) z), f.map_d]⟩)

/-- A Z-dga morphism is a quasi-isomorphism if it induces bijections on H^n for all n ∈ Z. -/
def IsQuasiIso {A B : ZDGA} (f : ZDGAHom A B) : Prop :=
  ∀ n : Int,
    (∀ x y : Cohom A n, mapCohom f n x = mapCohom f n y → x = y) ∧
    (∀ y : Cohom B n, ∃ x : Cohom A n, mapCohom f n x = y)

/-- Quasi-isomorphism equivalence (finite zig-zag of Z-dga quasi-isomorphisms). -/
inductive DGAQuasiIsoEquiv : ZDGA → ZDGA → Prop
  | refl (A : ZDGA) : DGAQuasiIsoEquiv A A
  | fwd {A B : ZDGA} (f : ZDGAHom A B) : IsQuasiIso f → DGAQuasiIsoEquiv A B
  | bwd {A B : ZDGA} (f : ZDGAHom B A) : IsQuasiIso f → DGAQuasiIsoEquiv A B
  | trans {A B C : ZDGA} : DGAQuasiIsoEquiv A B → DGAQuasiIsoEquiv B C → DGAQuasiIsoEquiv A C

/-- Predicate stating that H^n(A) is isomorphic as an abelian group to G. -/
def IsCohomAb (A : ZDGA) (n : Int) (G : AbGrp) : Prop :=
  ∃ e : Cohom A n → G.carrier,
    (∀ x y, e x = e y → x = y) ∧
    (∀ y, ∃ x, e x = y) ∧
    (∀ (a b : Cocycle A n),
      e (Quot.mk (CohomRel A n) ⟨(A.deg n).add a.val b.val, by
        rw [A.d_add, a.property, b.property, (A.deg (n + 1)).zero_add]⟩) =
      G.add (e (Quot.mk (CohomRel A n) a)) (e (Quot.mk (CohomRel A n) b)))

/-- Predicate stating that H^0(A) is isomorphic as a unital ring to R. -/
def IsCohom0Ring (A : ZDGA) (R : RingObj) : Prop :=
  ∃ e : Cohom A 0 → R.carrier,
    (∀ x y, e x = e y → x = y) ∧
    (∀ y, ∃ x, e x = y) ∧
    e (Quot.mk (CohomRel A 0) ⟨A.one, A.d_one⟩) = R.one ∧
    (∀ (a b : Cocycle A 0),
      e (Quot.mk (CohomRel A 0) ⟨(A.deg 0).add a.val b.val, by
        rw [A.d_add, a.property, b.property, (A.deg (0 + 1)).zero_add]⟩) =
      R.add (e (Quot.mk (CohomRel A 0) a)) (e (Quot.mk (CohomRel A 0) b))) ∧
    (∀ (a b : Cocycle A 0),
      e (Quot.mk (CohomRel A 0) ⟨(Int.add_zero 0) ▸ A.mul 0 0 a.val b.val, by
        have h0L : ∀ (u : (A.deg 0).carrier),
            A.mul (0 + 1) 0 (A.deg (0 + 1)).zero u = (A.deg ((0 + 1) + 0)).zero := by
          intro u
          have h := A.mul_add_right (0 + 1) 0 (A.deg (0 + 1)).zero (A.deg (0 + 1)).zero u
          rw [(A.deg (0 + 1)).zero_add] at h
          have h1 := congrArg (fun w => (A.deg ((0 + 1) + 0)).add ((A.deg ((0 + 1) + 0)).neg (A.mul (0 + 1) 0 (A.deg (0 + 1)).zero u)) w) h
          rw [(A.deg ((0 + 1) + 0)).add_left_neg, ← (A.deg ((0 + 1) + 0)).add_assoc,
            (A.deg ((0 + 1) + 0)).add_left_neg, (A.deg ((0 + 1) + 0)).zero_add] at h1
          exact h1.symm
        have h0R : ∀ (u : (A.deg 0).carrier),
            A.mul 0 (0 + 1) u (A.deg (0 + 1)).zero = (A.deg (0 + (0 + 1))).zero := by
          intro u
          have h := A.mul_add_left 0 (0 + 1) u (A.deg (0 + 1)).zero (A.deg (0 + 1)).zero
          rw [(A.deg (0 + 1)).zero_add] at h
          have h1 := congrArg (fun w => (A.deg (0 + (0 + 1))).add ((A.deg (0 + (0 + 1))).neg (A.mul 0 (0 + 1) u (A.deg (0 + 1)).zero)) w) h
          rw [(A.deg (0 + (0 + 1))).add_left_neg, ← (A.deg (0 + (0 + 1))).add_assoc,
            (A.deg (0 + (0 + 1))).add_left_neg, (A.deg (0 + (0 + 1))).zero_add] at h1
          exact h1.symm
        have hdm := A.d_mul 0 0 a.val b.val
        rw [a.property, b.property, h0L, h0R] at hdm
        have hcast0 : ∀ {k l : Int} (h : k = l),
            (h ▸ (A.deg k).zero : (A.deg l).carrier) = (A.deg l).zero := by
          intro k l h; cases h; rfl
        have hc1 := hcast0 (by omega : ((0 : Int) + 1) + 0 = (0 + 0) + 1)
        have hc2 := hcast0 (Int.add_assoc 0 0 1).symm
        rw [hc1, hc2] at hdm
        have hs0 : signInt 0 = 1 := by decide
        rw [hs0] at hdm
        change A.d (0 + 0) (A.mul 0 0 a.val b.val) =
          (A.deg ((0 + 0) + 1)).add (A.deg ((0 + 0) + 1)).zero
            ((A.deg ((0 + 0) + 1)).add (A.deg ((0 + 0) + 1)).zero (A.deg ((0 + 0) + 1)).zero) at hdm
        rw [(A.deg ((0 + 0) + 1)).zero_add, (A.deg ((0 + 0) + 1)).zero_add] at hdm
        have hcastd : ∀ {k : Int} (h : k = 0) (x : (A.deg k).carrier),
            A.d k x = (A.deg (k + 1)).zero → A.d 0 (h ▸ x) = (A.deg (0 + 1)).zero := by
          intro k h x hx; cases h; exact hx
        exact hcastd (Int.add_zero 0) (A.mul 0 0 a.val b.val) hdm⟩) =
      R.mul (e (Quot.mk (CohomRel A 0) a)) (e (Quot.mk (CohomRel A 0) b)))

/-- Predicate characterizing a Z-dga M as the derived mod-p reduction A ⊗_Z K_Z(p)
where K_Z(p) = (Z[u]/(u^2), |u| = -1, du = p). -/
def IsModPKoszul (p : Nat) (A M : ZDGA) : Prop :=
  ∃ e : ∀ n : Int, (M.deg n).carrier → (A.deg n).carrier × (A.deg (n + 1)).carrier,
    (∀ n x y, e n x = e n y → x = y) ∧
    (∀ n p0, ∃ x, e n x = p0) ∧
    e 0 M.one = (A.one, (A.deg (0 + 1)).zero) ∧
    (∀ n x y,
      e n ((M.deg n).add x y) =
        ((A.deg n).add (e n x).1 (e n y).1, (A.deg (n + 1)).add (e n x).2 (e n y).2)) ∧
    (∀ n x,
      e (n + 1) (M.d n x) =
        ((A.deg (n + 1)).add (A.d n (e n x).1)
          (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p (e n x).2)),
         A.d (n + 1) (e n x).2)) ∧
    (∀ m n x y,
      e (m + n) (M.mul m n x y) =
        (A.mul m n (e m x).1 (e n y).1,
         (A.deg ((m + n) + 1)).add
           ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) (e m x).1 (e n y).2)
           (zsmul (A.deg ((m + n) + 1)) (signInt n)
             ((by omega : (m + 1) + n = (m + n) + 1) ▸ A.mul (m + 1) n (e m x).2 (e n y).1))))

/-- Predicate characterizing a Z-dga E as the Koszul endomorphism dga End_R(K_R(π))
where K_R(π) = (R --π--> R) sits in cohomological degrees -1 and 0. -/
def IsKoszulEndDGA (R : RingObj) (pi : R.carrier) (E : ZDGA) : Prop :=
  (∃ eM1 : (E.deg (-1)).carrier → R.carrier,
   ∃ e0 : (E.deg 0).carrier → R.carrier × R.carrier,
   ∃ eP1 : (E.deg 1).carrier → R.carrier,
    (∀ x y, eM1 x = eM1 y → x = y) ∧ (∀ r, ∃ x, eM1 x = r) ∧
    (∀ x y, e0 x = e0 y → x = y) ∧ (∀ ab, ∃ x, e0 x = ab) ∧
    (∀ x y, eP1 x = eP1 y → x = y) ∧ (∀ r, ∃ x, eP1 x = r) ∧
    (∀ n : Int, n ≠ -1 → n ≠ 0 → n ≠ 1 → ∀ x : (E.deg n).carrier, x = (E.deg n).zero) ∧
    e0 E.one = (R.one, R.one) ∧
    (∀ x y, eM1 ((E.deg (-1)).add x y) = R.add (eM1 x) (eM1 y)) ∧
    (∀ x y, e0 ((E.deg 0).add x y) = (R.add (e0 x).1 (e0 y).1, R.add (e0 x).2 (e0 y).2)) ∧
    (∀ x y, eP1 ((E.deg 1).add x y) = R.add (eP1 x) (eP1 y)) ∧
    (∀ x y, e0 ((Int.add_zero 0) ▸ E.mul 0 0 x y) = (R.mul (e0 x).1 (e0 y).1, R.mul (e0 x).2 (e0 y).2)) ∧
    (∀ x y, eM1 ((by decide : (-1 : Int) + 0 = -1) ▸ E.mul (-1) 0 x y) = R.mul (eM1 x) (e0 y).1) ∧
    (∀ x y, eM1 ((by decide : (0 : Int) + (-1) = -1) ▸ E.mul 0 (-1) x y) = R.mul (e0 x).2 (eM1 y)) ∧
    (∀ x y, eP1 ((by decide : (1 : Int) + 0 = 1) ▸ E.mul 1 0 x y) = R.mul (eP1 x) (e0 y).2) ∧
    (∀ x y, eP1 ((by decide : (0 : Int) + 1 = 1) ▸ E.mul 0 1 x y) = R.mul (e0 x).1 (eP1 y)) ∧
    (∀ x y, e0 ((by decide : (-1 : Int) + 1 = 0) ▸ E.mul (-1) 1 x y) = (R.zero, R.mul (eM1 x) (eP1 y))) ∧
    (∀ x y, e0 ((by decide : (1 : Int) + (-1) = 0) ▸ E.mul 1 (-1) x y) = (R.mul (eP1 x) (eM1 y), R.zero)) ∧
    (∀ x, e0 ((by decide : (-1 : Int) + 1 = 0) ▸ E.d (-1) x) = (R.mul pi (eM1 x), R.mul pi (eM1 x))) ∧
    (∀ x, eP1 ((by decide : (0 : Int) + 1 = 1) ▸ E.d 0 x) = R.mul pi (R.add (e0 x).2 (R.neg (e0 x).1))) ∧
    (∀ x, E.d 1 x = (E.deg (1 + 1)).zero))

/-- An equal-characteristic-p regular local parameter ring (e.g. F_p[[t]] or F_p[t]):
a commutative ring of characteristic p with a non-zero-divisor t and residue field R/(t) ≅ F_p. -/
structure EqualCharParamRing (p : Nat) (hp : p ≥ 2) where
  R : RingObj
  mul_comm : ∀ a b, R.mul a b = R.mul b a
  char_p : ∀ x, nsmul R.toAbGrp p x = R.zero
  t : R.carrier
  t_nzd : ∀ x, R.mul t x = R.zero → x = R.zero
  res : R.carrier → (fpRing p hp).carrier
  res_one : res R.one = (fpRing p hp).one
  res_add : ∀ a b, res (R.add a b) = (fpRing p hp).add (res a) (res b)
  res_mul : ∀ a b, res (R.mul a b) = (fpRing p hp).mul (res a) (res b)
  res_surj : ∀ c, ∃ a, res a = c
  ker_res : ∀ a, res a = (fpRing p hp).zero ↔ ∃ b, a = R.mul t b

/-- A totally ramified extension ring of Z_p of ramification index e ≥ 2
(e.g. Z[π]/(π^e - p) or the ring of integers of a totally ramified extension of Q_p):
a Z-torsion-free commutative ring with uniformizer π, residue field A/(π) ≅ F_p,
and p * 1_A = u * π^e for a unit u ∈ A^×. -/
structure RamifiedExtRing (p : Nat) (hp : p ≥ 2) (e : Nat) where
  A : RingObj
  mul_comm : ∀ a b, A.mul a b = A.mul b a
  pi : A.carrier
  pi_nzd : ∀ x, A.mul pi x = A.zero → x = A.zero
  res : A.carrier → (fpRing p hp).carrier
  res_one : res A.one = (fpRing p hp).one
  res_add : ∀ a b, res (A.add a b) = (fpRing p hp).add (res a) (res b)
  res_mul : ∀ a b, res (A.mul a b) = (fpRing p hp).mul (res a) (res b)
  res_surj : ∀ c, ∃ a, res a = c
  ker_res : ∀ a, res a = (fpRing p hp).zero ↔ ∃ b, a = A.mul pi b
  u : A.carrier
  u_inv : A.carrier
  u_mul_inv : A.mul u u_inv = A.one
  eisenstein : nsmul A.toAbGrp p A.one = A.mul u (ringPow A pi e)

/-- The degree-0 centralizer ring of a Z-dga E: elements x ∈ E^0 with d x = 0 that
commute with all elements of E in degrees -1, 0, 1 (capturing End_{E_Z}(K_Z(p)) ≅ Z). -/
def IsCentralizer0Ring (E : ZDGA) (C : RingObj) : Prop :=
  ∃ ι : C.carrier → (E.deg 0).carrier,
    (∀ x y, ι x = ι y → x = y) ∧
    ι C.one = E.one ∧
    (∀ x y, ι (C.add x y) = (E.deg 0).add (ι x) (ι y)) ∧
    (∀ x y, ι (C.mul x y) = (Int.add_zero 0) ▸ E.mul 0 0 (ι x) (ι y)) ∧
    (∀ z : (E.deg 0).carrier,
      (E.d 0 z = (E.deg (0 + 1)).zero ∧
       (∀ y : (E.deg (-1)).carrier,
         (by decide : (0 : Int) + (-1) = -1) ▸ E.mul 0 (-1) z y =
         (by decide : (-1 : Int) + 0 = -1) ▸ E.mul (-1) 0 y z) ∧
       (∀ y : (E.deg 0).carrier, E.mul 0 0 z y = E.mul 0 0 y z) ∧
       (∀ y : (E.deg 1).carrier,
         (by decide : (0 : Int) + 1 = 1) ▸ E.mul 0 1 z y =
         (by decide : (1 : Int) + 0 = 1) ▸ E.mul 1 0 y z)) ↔
      ∃ c : C.carrier, ι c = z)

/-- Main theorem for mo-387484:
For every prime p, RHom_Z(F_p, F_p) = End_Z(K_Z(p)) exists as a Z-dga E_Z with:
(1) Cohomology F_p in degrees 0 and 1 (0 elsewhere) and double centralizer Z;
(2) Derived mod-p reduction A ↦ H^0(A ⊗_Z K_Z(p)) is well-defined and invariant
    under arbitrary finite zig-zags of Z-dga quasi-isomorphisms;
(3) H^0(E_Z ⊗_Z K_Z(p)) ≅ F_p × F_p (split reduced), whereas every F_p-dga B with
    H^0(B) ≅ F_p and H^1(B) ≅ F_p satisfies H^0(B ⊗_Z K_Z(p)) ≅ F_p[η]/(η^2) and is
    not quasi-isomorphic to E_Z; moreover, an EqualCharParamRing (realizing F_p[[t]])
    exists and its Koszul endomorphism dga End_R(K_R(t)) is not quasi-isomorphic to E_Z;
(4) For every e ≥ 2 and every RamifiedExtRing A of ramification index e, End_A(K_A(π))
    exists, has cohomology F_p in degrees 0 and 1, satisfies
    H^0(End_A(K_A(π)) ⊗_Z K_Z(p)) ≅ F_p[η]/(η^2), and is not quasi-isomorphic to E_Z;
    moreover, a concrete RamifiedExtRing exists for every e ≥ 2. -/
theorem main :
    ∀ (p : Nat) (hp : IsPrimeNat p),
      let Fp := fpRing p hp.1
      ∃ E_Z : ZDGA,
        IsKoszulEndDGA intRing (Int.ofNat p) E_Z ∧
        -- (1) Cohomology and double centralizer of E_Z = RHom_Z(F_p, F_p)
        IsCohom0Ring E_Z Fp ∧
        IsCohomAb E_Z 1 Fp.toAbGrp ∧
        (∀ n : Int, n ≠ 0 → n ≠ 1 → IsCohomAb E_Z n unitAbGrp) ∧
        IsCentralizer0Ring E_Z intRing ∧
        -- (2) Derived mod-p reduction exists and is a Z-dga quasi-isomorphism invariant
        (∀ A : ZDGA, ∃ M : ZDGA, IsModPKoszul p A M) ∧
        (∀ A B MA MB : ZDGA, ∀ RA RB : RingObj,
          DGAQuasiIsoEquiv A B →
          IsModPKoszul p A MA → IsModPKoszul p B MB →
          IsCohom0Ring MA RA → IsCohom0Ring MB RB →
          RingIso RA RB) ∧
        -- (3) Mod-p invariant of E_Z is F_p × F_p; separation from all F_p-dgas and F_p[[t]]
        (∀ MZ : ZDGA, IsModPKoszul p E_Z MZ → IsCohom0Ring MZ (prodRing Fp Fp)) ∧
        (∀ B : ZDGA,
          (∀ n x, nsmul (B.deg n) p x = (B.deg n).zero) →
          IsCohom0Ring B Fp → IsCohomAb B 1 Fp.toAbGrp →
          (∀ MB : ZDGA, IsModPKoszul p B MB → IsCohom0Ring MB (dualNumRing Fp)) ∧
          ¬ DGAQuasiIsoEquiv E_Z B) ∧
        (∃ R : EqualCharParamRing p hp.1,
          ∃ E_R : ZDGA,
            IsKoszulEndDGA R.R R.t E_R ∧
            IsCohom0Ring E_R Fp ∧
            IsCohomAb E_R 1 Fp.toAbGrp ∧
            (∀ n : Int, n ≠ 0 → n ≠ 1 → IsCohomAb E_R n unitAbGrp) ∧
            ¬ DGAQuasiIsoEquiv E_Z E_R) ∧
        -- (4) Separation from all totally ramified extensions of Z_p of ramification index e ≥ 2
        (∀ e : Nat, e ≥ 2 →
          Nonempty (RamifiedExtRing p hp.1 e) ∧
          (∀ A : RamifiedExtRing p hp.1 e,
            ∃ E_A : ZDGA,
              IsKoszulEndDGA A.A A.pi E_A ∧
              IsCohom0Ring E_A Fp ∧
              IsCohomAb E_A 1 Fp.toAbGrp ∧
              (∀ n : Int, n ≠ 0 → n ≠ 1 → IsCohomAb E_A n unitAbGrp) ∧
              (∀ MA : ZDGA, IsModPKoszul p E_A MA → IsCohom0Ring MA (dualNumRing Fp)) ∧
              ¬ DGAQuasiIsoEquiv E_Z E_A)) := by
  sorry

end OMA.S_mo_387484
