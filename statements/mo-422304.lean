import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-422304: Hasse Principle for H^2 of a Maximal Torus of a Quasisplit Group

Formalizes the Galois-cohomological mechanism behind the Hasse principle in
dimension 2 for maximal tori T (equivalently Sha^1(Gamma, X*(T)) = 0 by
Poitou-Tate duality):
1. Vanishing of H^1(Gamma, M) for finite-exponent groups acting trivially on
   torsion-free lattices (split tori).
2. Constructive Shapiro's Lemma for H^1 on coinduced/permutation Gamma-modules
   (quasi-trivial tori, covering split, adjoint quasisplit, and simply
   connected quasisplit groups) and closure under direct products.
3. Explicit biquadratic counterexample Sha^1_cyc(V_4, I_{V_4}) != 0: a 1-cocycle
   on the Klein four-group V_4 with values in the augmentation lattice I_{V_4}
   that is non-trivial globally in H^1(V_4, I_{V_4}) yet becomes a 1-coboundary
   upon restriction to every cyclic subgroup of V_4.
-/

namespace OMA.S_mo_422304

/-- A group structure. -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : carrier, mul one a = a
  mul_one : ∀ a : carrier, mul a one = a
  mul_inv_cancel : ∀ a : carrier, mul a (inv a) = one
  inv_mul_cancel : ∀ a : carrier, mul (inv a) a = one

/-- Natural-number power in a group. -/
def grpPow (G : Grp) (x : G.carrier) : Nat → G.carrier
  | 0 => G.one
  | n + 1 => G.mul x (grpPow G x n)

/-- A group homomorphism H -> G. -/
structure GrpHom (H G : Grp) where
  toFun : H.carrier → G.carrier
  map_one : toFun H.one = G.one
  map_mul : ∀ a b : H.carrier, toFun (H.mul a b) = G.mul (toFun a) (toFun b)

/-- An additive abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_comm : ∀ a b : carrier, add a b = add b a
  neg_add_cancel : ∀ a : carrier, add (neg a) a = zero

/-- Natural-number scalar multiplication in an abelian group. -/
def abNsmul (A : AbGroup) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, x => A.add x (abNsmul A n x)

/-- A left G-module structure on an additive abelian group. -/
structure GModule (G : Grp) where
  A : AbGroup
  act : G.carrier → A.carrier → A.carrier
  act_one : ∀ m : A.carrier, act G.one m = m
  act_mul : ∀ (g h : G.carrier) (m : A.carrier), act (G.mul g h) m = act g (act h m)
  act_zero : ∀ g : G.carrier, act g A.zero = A.zero
  act_add : ∀ (g : G.carrier) (x y : A.carrier), act g (A.add x y) = A.add (act g x) (act g y)
  act_neg : ∀ (g : G.carrier) (x : A.carrier), act g (A.neg x) = A.neg (act g x)

/-- A 1-cocycle c : G -> M in Z^1(G, M). -/
structure Cocycle1 {G : Grp} (M : GModule G) where
  toFun : G.carrier → M.A.carrier
  cocycle_law : ∀ g h : G.carrier, toFun (G.mul g h) = M.A.add (toFun g) (M.act g (toFun h))

/-- Predicate asserting that a 1-cocycle is a 1-coboundary in B^1(G, M). -/
def IsCoboundary1 {G : Grp} (M : GModule G) (c : Cocycle1 M) : Prop :=
  ∃ m : M.A.carrier, ∀ g : G.carrier, c.toFun g = M.A.add (M.act g m) (M.A.neg m)

/-- Vanishing of H^1(G, M): every 1-cocycle is a 1-coboundary. -/
def H1Trivial {G : Grp} (M : GModule G) : Prop :=
  ∀ c : Cocycle1 M, IsCoboundary1 M c

/-- Direct product of two G-modules. -/
def prodModule {G : Grp} (M1 M2 : GModule G) : GModule G where
  A :=
    { carrier := M1.A.carrier × M2.A.carrier
      zero := (M1.A.zero, M2.A.zero)
      add := fun x y => (M1.A.add x.1 y.1, M2.A.add x.2 y.2)
      neg := fun x => (M1.A.neg x.1, M2.A.neg x.2)
      add_assoc := fun a b c => Prod.ext (M1.A.add_assoc a.1 b.1 c.1) (M2.A.add_assoc a.2 b.2 c.2)
      zero_add := fun a => Prod.ext (M1.A.zero_add a.1) (M2.A.zero_add a.2)
      add_zero := fun a => Prod.ext (M1.A.add_zero a.1) (M2.A.add_zero a.2)
      add_comm := fun a b => Prod.ext (M1.A.add_comm a.1 b.1) (M2.A.add_comm a.2 b.2)
      neg_add_cancel := fun a => Prod.ext (M1.A.neg_add_cancel a.1) (M2.A.neg_add_cancel a.2) }
  act := fun g x => (M1.act g x.1, M2.act g x.2)
  act_one := fun x => Prod.ext (M1.act_one x.1) (M2.act_one x.2)
  act_mul := fun g h x => Prod.ext (M1.act_mul g h x.1) (M2.act_mul g h x.2)
  act_zero := fun g => Prod.ext (M1.act_zero g) (M2.act_zero g)
  act_add := fun g x y => Prod.ext (M1.act_add g x.1 y.1) (M2.act_add g x.2 y.2)
  act_neg := fun g x => Prod.ext (M1.act_neg g x.1) (M2.act_neg g x.2)

/-- Coinduced G-module Coind_H^G(M) = { f : G -> M | f(h g) = h . f(g) }. -/
def coindModule {H G : Grp} (ι : GrpHom H G) (M : GModule H) : GModule G where
  A :=
    { carrier := { f : G.carrier → M.A.carrier //
        ∀ (h : H.carrier) (x : G.carrier), f (G.mul (ι.toFun h) x) = M.act h (f x) }
      zero := ⟨fun _ => M.A.zero, fun h _ => (M.act_zero h).symm⟩
      add := fun f1 f2 =>
        ⟨fun x => M.A.add (f1.val x) (f2.val x),
         fun h x => by dsimp; rw [f1.property h x, f2.property h x, M.act_add]⟩
      neg := fun f =>
        ⟨fun x => M.A.neg (f.val x),
         fun h x => by dsimp; rw [f.property h x, M.act_neg]⟩
      add_assoc := fun a b c => Subtype.ext (funext fun x => M.A.add_assoc (a.val x) (b.val x) (c.val x))
      zero_add := fun a => Subtype.ext (funext fun x => M.A.zero_add (a.val x))
      add_zero := fun a => Subtype.ext (funext fun x => M.A.add_zero (a.val x))
      add_comm := fun a b => Subtype.ext (funext fun x => M.A.add_comm (a.val x) (b.val x))
      neg_add_cancel := fun a => Subtype.ext (funext fun x => M.A.neg_add_cancel (a.val x)) }
  act := fun g f =>
    ⟨fun x => f.val (G.mul x g),
     fun h x => by dsimp; rw [G.mul_assoc, f.property h (G.mul x g)]⟩
  act_one := fun f => Subtype.ext (funext fun x => by change f.val (G.mul x G.one) = f.val x; rw [G.mul_one])
  act_mul := fun g1 g2 f => Subtype.ext (funext fun x => by
    change f.val (G.mul x (G.mul g1 g2)) = f.val (G.mul (G.mul x g1) g2)
    rw [G.mul_assoc])
  act_zero := fun _ => Subtype.ext (funext fun _ => rfl)
  act_add := fun _ _ _ => Subtype.ext (funext fun _ => rfl)
  act_neg := fun _ _ => Subtype.ext (funext fun _ => rfl)

/-- Klein four-group V_4 = Z/2Z x Z/2Z. -/
def v4Grp : Grp where
  carrier := Bool × Bool
  one := (false, false)
  mul p q := (xor p.1 q.1, xor p.2 q.2)
  inv p := p
  mul_assoc a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_one a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_inv_cancel a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  inv_mul_cancel a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

/-- Sum of an integer-valued function over all four elements of V_4. -/
def v4Sum (f : Bool × Bool → Int) : Int :=
  f (false, false) + f (true, false) + f (false, true) + f (true, true)

/-- Augmentation lattice I_{V_4} = ker(Z[V_4] -> Z) as a left V_4-module. -/
def augLatticeV4 : GModule v4Grp where
  A :=
    { carrier := { f : Bool × Bool → Int // v4Sum f = 0 }
      zero := ⟨fun _ => 0, rfl⟩
      add := fun f1 f2 =>
        ⟨fun x => f1.val x + f2.val x, by
          unfold v4Sum
          dsimp
          have h1 := f1.property
          have h2 := f2.property
          unfold v4Sum at h1 h2
          omega⟩
      neg := fun f =>
        ⟨fun x => -f.val x, by
          unfold v4Sum
          dsimp
          have h1 := f.property
          unfold v4Sum at h1
          omega⟩
      add_assoc := fun a b c => Subtype.ext (funext fun x => Int.add_assoc (a.val x) (b.val x) (c.val x))
      zero_add := fun a => Subtype.ext (funext fun x => Int.zero_add (a.val x))
      add_zero := fun a => Subtype.ext (funext fun x => Int.add_zero (a.val x))
      add_comm := fun a b => Subtype.ext (funext fun x => Int.add_comm (a.val x) (b.val x))
      neg_add_cancel := fun a => Subtype.ext (funext fun x => Int.add_left_neg (a.val x)) }
  act := fun g f =>
    ⟨fun x => f.val (v4Grp.mul g x), by
      have hf := f.property
      unfold v4Sum at hf ⊢
      cases g with | mk g1 g2 =>
      cases g1 <;> cases g2
      · change f.val (false, false) + f.val (true, false) + f.val (false, true) + f.val (true, true) = 0; omega
      · change f.val (false, true) + f.val (true, true) + f.val (false, false) + f.val (true, false) = 0; omega
      · change f.val (true, false) + f.val (false, false) + f.val (true, true) + f.val (false, true) = 0; omega
      · change f.val (true, true) + f.val (false, true) + f.val (true, false) + f.val (false, false) = 0; omega⟩
  act_one := fun f => Subtype.ext (funext fun x => by
    cases x with | mk x1 x2 =>
    cases x1 <;> cases x2 <;> rfl)
  act_mul := fun g h f => Subtype.ext (funext fun x => by
    change f.val (v4Grp.mul (v4Grp.mul g h) x) = f.val (v4Grp.mul h (v4Grp.mul g x))
    cases g with | mk g1 g2 =>
    cases h with | mk h1 h2 =>
    cases x with | mk x1 x2 =>
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> cases x1 <;> cases x2 <;> rfl)
  act_zero := fun _ => Subtype.ext (funext fun _ => rfl)
  act_add := fun _ _ _ => Subtype.ext (funext fun _ => rfl)
  act_neg := fun _ _ => Subtype.ext (funext fun _ => rfl)

/-- A 1-cocycle on V_4 becomes a 1-coboundary on every cyclic subgroup <sigma> = {1, sigma}. -/
def IsLocallyTrivialOnCyclic (c : Cocycle1 augLatticeV4) : Prop :=
  ∀ σ : v4Grp.carrier, ∃ m : augLatticeV4.A.carrier,
    ∀ g : v4Grp.carrier, (g = v4Grp.one ∨ g = σ) →
      c.toFun g = augLatticeV4.A.add (augLatticeV4.act g m) (augLatticeV4.A.neg m)

theorem main :
    (∀ (G : Grp) (e : Nat) (M : GModule G),
      0 < e →
      (∀ g : G.carrier, grpPow G g e = G.one) →
      (∀ (g : G.carrier) (m : M.A.carrier), M.act g m = m) →
      (∀ m : M.A.carrier, abNsmul M.A e m = M.A.zero → m = M.A.zero) →
      H1Trivial M) ∧
    (∀ (H G : Grp) (ι : GrpHom H G) (M : GModule H),
      H1Trivial M → H1Trivial (coindModule ι M)) ∧
    (∀ (G : Grp) (M1 M2 : GModule G),
      H1Trivial M1 → H1Trivial M2 → H1Trivial (prodModule M1 M2)) ∧
    (∃ c : Cocycle1 augLatticeV4,
      ¬ IsCoboundary1 augLatticeV4 c ∧ IsLocallyTrivialOnCyclic c) := by
  sorry

end OMA.S_mo_422304
