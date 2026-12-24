import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_208422

/-!
Formalization of MathOverflow 208422:
"Determining a scheme X is affine from Qcoh(X)"

Let `X` be a scheme (a locally ringed space locally isomorphic to affine schemes `Spec R`)
with global sections ring `A = Γ(X, O_X)`. Assume the canonical Stacks Project Tag 01BH
adjunction between `Mod_A` and `QCoh(X)` is an adjoint equivalence (both the unit
`M → Γ(X, M̃)` and counit `Γ(X, F)̃ → F` are natural isomorphisms).

Then `X` is affine: there exists a canonical morphism of locally ringed spaces
`f : X → Spec Γ(X, O_X)` (characterized by inducing the canonical global-sections-to-stalk
maps `A → O_{X, x}` at every point `x ∈ X`), and every such canonical morphism is an
isomorphism of locally ringed spaces.
-/

/-- A commutative ring with unity. -/
structure CommRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Natural number powers in a commutative ring. -/
def rpow (R : CommRing) (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (rpow R x n) x

/-- A unital homomorphism of commutative rings. -/
structure RingHom (R S : CommRing) where
  toFun : R.carrier → S.carrier
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- An ideal of a commutative ring. -/
structure Ideal (R : CommRing) where
  mem : R.carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  mul_mem : ∀ r {a}, mem a → mem (R.mul r a)

/-- A prime ideal of a commutative ring. -/
structure PrimeIdeal (R : CommRing) where
  toIdeal : Ideal R
  one_not_mem : ¬ toIdeal.mem R.one
  mul_mem_or : ∀ {a b}, toIdeal.mem (R.mul a b) → toIdeal.mem a ∨ toIdeal.mem b

/-- An element of a commutative ring is a unit if it admits a multiplicative inverse. -/
def IsUnit (R : CommRing) (x : R.carrier) : Prop :=
  ∃ y : R.carrier, R.mul x y = R.one

/-- A commutative local ring: nontrivial, and if `a + b` is a unit then `a` or `b` is a unit. -/
structure LocalRing where
  toRing : CommRing
  nontrivial : toRing.one ≠ toRing.zero
  isLocal : ∀ a b, IsUnit toRing (toRing.add a b) → IsUnit toRing a ∨ IsUnit toRing b

/-- A ring homomorphism between local rings is local if it reflects units. -/
def IsLocalHom {A B : LocalRing} (φ : RingHom A.toRing B.toRing) : Prop :=
  ∀ x, IsUnit B.toRing (φ.toFun x) → IsUnit A.toRing x

/-- A module over a commutative ring `R`. -/
structure RMod (R : CommRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-linear map between `R`-modules. -/
structure RModHom {R : CommRing} (M N : RMod R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Setoid defining the localization `R_p` at a prime ideal `p`. -/
def locPrimeSetoid (R : CommRing) (p : PrimeIdeal R) :
    Setoid (R.carrier × { s : R.carrier // ¬ p.toIdeal.mem s }) where
  r x y := ∃ u : R.carrier, ¬ p.toIdeal.mem u ∧
    R.mul u (R.mul y.2.1 x.1) = R.mul u (R.mul x.2.1 y.1)
  iseqv := {
    refl := fun _ => ⟨R.one, p.one_not_mem, rfl⟩
    symm := fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩
    trans := fun {x y z} ⟨u, hu, hxy⟩ ⟨v, hv, hyz⟩ =>
      let sMul : ∀ {s t : R.carrier}, ¬ p.toIdeal.mem s → ¬ p.toIdeal.mem t →
          ¬ p.toIdeal.mem (R.mul s t) := fun hs ht hst =>
        match p.mul_mem_or hst with | Or.inl h => hs h | Or.inr h => ht h
      let mul_lc : ∀ a b c : R.carrier, R.mul a (R.mul b c) = R.mul b (R.mul a c) := fun a b c => by
        rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
      ⟨R.mul (R.mul u v) y.2.1, sMul (sMul hu hv) y.2.2, by
        have h1 : R.mul (R.mul (R.mul u v) y.2.1) (R.mul z.2.1 x.1) =
                  R.mul (R.mul v z.2.1) (R.mul u (R.mul y.2.1 x.1)) := by
          rw [R.mul_assoc u v, R.mul_assoc u, R.mul_assoc v, R.mul_assoc v z.2.1,
              mul_lc y.2.1 z.2.1, mul_lc u v, mul_lc u z.2.1]
        have h2 : R.mul (R.mul v z.2.1) (R.mul u (R.mul x.2.1 y.1)) =
                  R.mul (R.mul u x.2.1) (R.mul v (R.mul z.2.1 y.1)) := by
          rw [R.mul_assoc v z.2.1, R.mul_assoc u x.2.1,
              mul_lc z.2.1 u, mul_lc v u, mul_lc z.2.1 x.2.1, mul_lc v x.2.1]
        have h3 : R.mul (R.mul u x.2.1) (R.mul v (R.mul y.2.1 z.1)) =
                  R.mul (R.mul (R.mul u v) y.2.1) (R.mul x.2.1 z.1) := by
          rw [R.mul_assoc u x.2.1, R.mul_assoc u v, R.mul_assoc u, R.mul_assoc v,
              mul_lc x.2.1 v, mul_lc x.2.1 y.2.1]
        rw [h1, hxy, h2, hyz, h3]⟩
  }

/-- The localization `R_p` of a commutative ring `R` at a prime ideal `p`, as a local ring. -/
def locAtPrime (R : CommRing) (p : PrimeIdeal R) : LocalRing :=
  let Pair := R.carrier × { s : R.carrier // ¬ p.toIdeal.mem s }
  let S := locPrimeSetoid R p
  let Q := Quotient S
  let add_zero : ∀ a : R.carrier, R.add a R.zero = a := fun a => by
    rw [R.add_comm, R.zero_add]
  let mul_one : ∀ a : R.carrier, R.mul a R.one = a := fun a => by
    rw [R.mul_comm, R.one_mul]
  let mul_lc : ∀ a b c : R.carrier, R.mul a (R.mul b c) = R.mul b (R.mul a c) := fun a b c => by
    rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
  let mul_zero : ∀ a : R.carrier, R.mul a R.zero = R.zero := fun a => by
    have h1 : R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) = R.zero := R.add_left_neg _
    have h2 : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
      have h0 : R.add R.zero R.zero = R.zero := R.zero_add R.zero
      calc R.mul a R.zero = R.mul a (R.add R.zero R.zero) := by rw [h0]
        _ = R.add (R.mul a R.zero) (R.mul a R.zero) := R.left_distrib a R.zero R.zero
    calc R.mul a R.zero = R.add R.zero (R.mul a R.zero) := (R.zero_add _).symm
      _ = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by rw [h1]
      _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) :=
            R.add_assoc _ _ _
      _ = R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := by rw [← h2]
      _ = R.zero := h1
  let mul_neg : ∀ a b : R.carrier, R.mul a (R.neg b) = R.neg (R.mul a b) := fun a b => by
    have hsum : R.add (R.mul a (R.neg b)) (R.mul a b) = R.zero := by
      rw [← R.left_distrib, R.add_left_neg, mul_zero]
    calc R.mul a (R.neg b) = R.add (R.mul a (R.neg b)) R.zero := (add_zero _).symm
      _ = R.add (R.mul a (R.neg b)) (R.add (R.mul a b) (R.neg (R.mul a b))) := by
            rw [R.add_comm (R.mul a b), R.add_left_neg]
      _ = R.add (R.add (R.mul a (R.neg b)) (R.mul a b)) (R.neg (R.mul a b)) :=
            (R.add_assoc _ _ _).symm
      _ = R.add R.zero (R.neg (R.mul a b)) := by rw [hsum]
      _ = R.neg (R.mul a b) := R.zero_add _
  let sMul : ∀ {s t : R.carrier}, ¬ p.toIdeal.mem s → ¬ p.toIdeal.mem t →
      ¬ p.toIdeal.mem (R.mul s t) := fun hs ht hst =>
    match p.mul_mem_or hst with | Or.inl h => hs h | Or.inr h => ht h
  let addPair : Pair → Pair → Pair := fun x y =>
    (R.add (R.mul y.2.1 x.1) (R.mul x.2.1 y.1), ⟨R.mul x.2.1 y.2.1, sMul x.2.2 y.2.2⟩)
  let addQ : Q → Q → Q :=
    @Quotient.lift₂ Pair Pair Q S S (fun x y => @Quotient.mk Pair S (addPair x y))
      (fun a₁ b₁ a₂ b₂ ⟨u, hu, ha⟩ ⟨v, hv, hb⟩ => @Quotient.sound Pair S _ _ ⟨R.mul u v, sMul hu hv, by
        show R.mul (R.mul u v) (R.mul (R.mul a₂.2.1 b₂.2.1) (R.add (R.mul b₁.2.1 a₁.1) (R.mul a₁.2.1 b₁.1))) =
             R.mul (R.mul u v) (R.mul (R.mul a₁.2.1 b₁.2.1) (R.add (R.mul b₂.2.1 a₂.1) (R.mul a₂.2.1 b₂.1)))
        rw [R.left_distrib, R.left_distrib, R.left_distrib, R.left_distrib]
        congr 1
        · have lhs : R.mul (R.mul u v) (R.mul (R.mul a₂.2.1 b₂.2.1) (R.mul b₁.2.1 a₁.1)) =
                     R.mul (R.mul v (R.mul b₁.2.1 b₂.2.1)) (R.mul u (R.mul a₂.2.1 a₁.1)) := by
            rw [R.mul_assoc u v, R.mul_assoc a₂.2.1 b₂.2.1, R.mul_assoc v, R.mul_assoc b₁.2.1 b₂.2.1,
                mul_lc u v, mul_lc b₂.2.1 b₁.2.1, mul_lc a₂.2.1 b₁.2.1, mul_lc a₂.2.1 b₂.2.1,
                mul_lc u b₁.2.1, mul_lc u b₂.2.1]
          have rhs : R.mul (R.mul u v) (R.mul (R.mul a₁.2.1 b₁.2.1) (R.mul b₂.2.1 a₂.1)) =
                     R.mul (R.mul v (R.mul b₁.2.1 b₂.2.1)) (R.mul u (R.mul a₁.2.1 a₂.1)) := by
            rw [R.mul_assoc u v, R.mul_assoc a₁.2.1 b₁.2.1, R.mul_assoc v, R.mul_assoc b₁.2.1 b₂.2.1,
                mul_lc u v, mul_lc a₁.2.1 b₁.2.1, mul_lc u b₁.2.1, mul_lc a₁.2.1 b₂.2.1, mul_lc u b₂.2.1]
          rw [lhs, rhs, ha]
        · have lhs : R.mul (R.mul u v) (R.mul (R.mul a₂.2.1 b₂.2.1) (R.mul a₁.2.1 b₁.1)) =
                     R.mul (R.mul u (R.mul a₁.2.1 a₂.2.1)) (R.mul v (R.mul b₂.2.1 b₁.1)) := by
            rw [R.mul_assoc u v, R.mul_assoc a₂.2.1 b₂.2.1, R.mul_assoc u, R.mul_assoc a₁.2.1 a₂.2.1,
                mul_lc v a₂.2.1, mul_lc b₂.2.1 a₁.2.1, mul_lc v a₁.2.1, mul_lc a₂.2.1 a₁.2.1]
          have rhs : R.mul (R.mul u v) (R.mul (R.mul a₁.2.1 b₁.2.1) (R.mul a₂.2.1 b₂.1)) =
                     R.mul (R.mul u (R.mul a₁.2.1 a₂.2.1)) (R.mul v (R.mul b₁.2.1 b₂.1)) := by
            rw [R.mul_assoc u v, R.mul_assoc a₁.2.1 b₁.2.1, R.mul_assoc u, R.mul_assoc a₁.2.1 a₂.2.1,
                mul_lc v a₁.2.1, mul_lc b₁.2.1 a₂.2.1, mul_lc v a₂.2.1]
          rw [lhs, rhs, hb]⟩)
  let negQ : Q → Q :=
    @Quotient.lift Pair Q S (fun x => @Quotient.mk Pair S (R.neg x.1, x.2))
      (fun a b ⟨u, hu, h⟩ => @Quotient.sound Pair S _ _ ⟨u, hu, by
        show R.mul u (R.mul b.2.1 (R.neg a.1)) = R.mul u (R.mul a.2.1 (R.neg b.1))
        rw [mul_neg, mul_neg, mul_neg, mul_neg, h]⟩)
  let mulPair : Pair → Pair → Pair := fun x y =>
    (R.mul x.1 y.1, ⟨R.mul x.2.1 y.2.1, sMul x.2.2 y.2.2⟩)
  let mulQ : Q → Q → Q :=
    @Quotient.lift₂ Pair Pair Q S S (fun x y => @Quotient.mk Pair S (mulPair x y))
      (fun a₁ b₁ a₂ b₂ ⟨u, hu, ha⟩ ⟨v, hv, hb⟩ => @Quotient.sound Pair S _ _ ⟨R.mul u v, sMul hu hv, by
        show R.mul (R.mul u v) (R.mul (R.mul a₂.2.1 b₂.2.1) (R.mul a₁.1 b₁.1)) =
             R.mul (R.mul u v) (R.mul (R.mul a₁.2.1 b₁.2.1) (R.mul a₂.1 b₂.1))
        have lhs : R.mul (R.mul u v) (R.mul (R.mul a₂.2.1 b₂.2.1) (R.mul a₁.1 b₁.1)) =
                   R.mul (R.mul u (R.mul a₂.2.1 a₁.1)) (R.mul v (R.mul b₂.2.1 b₁.1)) := by
          rw [R.mul_assoc u v, R.mul_assoc a₂.2.1 b₂.2.1, R.mul_assoc u, R.mul_assoc a₂.2.1 a₁.1,
              mul_lc v a₂.2.1, mul_lc b₂.2.1 a₁.1, mul_lc v a₁.1]
        have rhs : R.mul (R.mul u v) (R.mul (R.mul a₁.2.1 b₁.2.1) (R.mul a₂.1 b₂.1)) =
                   R.mul (R.mul u (R.mul a₁.2.1 a₂.1)) (R.mul v (R.mul b₁.2.1 b₂.1)) := by
          rw [R.mul_assoc u v, R.mul_assoc a₁.2.1 b₁.2.1, R.mul_assoc u, R.mul_assoc a₁.2.1 a₂.1,
              mul_lc v a₁.2.1, mul_lc b₁.2.1 a₂.1, mul_lc v a₂.1]
        rw [lhs, rhs, ha, hb]⟩)
  let zeroQ : Q := @Quotient.mk Pair S (R.zero, ⟨R.one, p.one_not_mem⟩)
  let oneQ : Q := @Quotient.mk Pair S (R.one, ⟨R.one, p.one_not_mem⟩)
  let ring : CommRing := {
    carrier := Q
    zero := zeroQ
    one := oneQ
    add := addQ
    neg := negQ
    mul := mulQ
    add_assoc := fun x y z => by
      refine Quotient.inductionOn x fun a => Quotient.inductionOn y fun b => Quotient.inductionOn z fun c => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        rw [R.one_mul, R.one_mul]
        show R.mul (R.mul a.2.1 (R.mul b.2.1 c.2.1))
               (R.add (R.mul c.2.1 (R.add (R.mul b.2.1 a.1) (R.mul a.2.1 b.1)))
                      (R.mul (R.mul a.2.1 b.2.1) c.1)) =
             R.mul (R.mul (R.mul a.2.1 b.2.1) c.2.1)
               (R.add (R.mul (R.mul b.2.1 c.2.1) a.1)
                      (R.mul a.2.1 (R.add (R.mul c.2.1 b.1) (R.mul b.2.1 c.1))))
        rw [R.mul_assoc a.2.1 b.2.1 c.2.1]
        congr 1
        rw [R.left_distrib c.2.1, R.left_distrib a.2.1, R.add_assoc]
        congr 1
        · rw [← R.mul_assoc c.2.1 b.2.1 a.1, R.mul_comm c.2.1 b.2.1]
        · congr 1
          · rw [← R.mul_assoc c.2.1 a.2.1 b.1, R.mul_comm c.2.1 a.2.1, R.mul_assoc]
          · rw [R.mul_assoc]⟩
    zero_add := fun x => by
      refine Quotient.inductionOn x fun a => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul a.2.1 (R.add (R.mul a.2.1 R.zero) (R.mul R.one a.1))) =
             R.mul R.one (R.mul (R.mul R.one a.2.1) a.1)
        rw [mul_zero, R.zero_add, R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩
    add_comm := fun x y => by
      refine Quotient.inductionOn x fun a => Quotient.inductionOn y fun b => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul (R.mul b.2.1 a.2.1) (R.add (R.mul b.2.1 a.1) (R.mul a.2.1 b.1))) =
             R.mul R.one (R.mul (R.mul a.2.1 b.2.1) (R.add (R.mul a.2.1 b.1) (R.mul b.2.1 a.1)))
        rw [R.mul_comm b.2.1 a.2.1, R.add_comm (R.mul b.2.1 a.1)]⟩
    add_left_neg := fun x => by
      refine Quotient.inductionOn x fun a => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul R.one (R.add (R.mul a.2.1 (R.neg a.1)) (R.mul a.2.1 a.1))) =
             R.mul R.one (R.mul (R.mul a.2.1 a.2.1) R.zero)
        rw [mul_neg, R.add_left_neg, mul_zero, mul_zero, mul_zero, mul_zero]⟩
    mul_assoc := fun x y z => by
      refine Quotient.inductionOn x fun a => Quotient.inductionOn y fun b => Quotient.inductionOn z fun c => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul (R.mul a.2.1 (R.mul b.2.1 c.2.1)) (R.mul (R.mul a.1 b.1) c.1)) =
             R.mul R.one (R.mul (R.mul (R.mul a.2.1 b.2.1) c.2.1) (R.mul a.1 (R.mul b.1 c.1)))
        rw [R.mul_assoc a.2.1 b.2.1 c.2.1, R.mul_assoc a.1 b.1 c.1]⟩
    one_mul := fun x => by
      refine Quotient.inductionOn x fun a => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul a.2.1 (R.mul R.one a.1)) =
             R.mul R.one (R.mul (R.mul R.one a.2.1) a.1)
        rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul]⟩
    mul_comm := fun x y => by
      refine Quotient.inductionOn x fun a => Quotient.inductionOn y fun b => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        show R.mul R.one (R.mul (R.mul b.2.1 a.2.1) (R.mul a.1 b.1)) =
             R.mul R.one (R.mul (R.mul a.2.1 b.2.1) (R.mul b.1 a.1))
        rw [R.mul_comm b.2.1 a.2.1, R.mul_comm a.1 b.1]⟩
    left_distrib := fun x y z => by
      refine Quotient.inductionOn x fun a => Quotient.inductionOn y fun b => Quotient.inductionOn z fun c => ?_
      exact @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, by
        rw [R.one_mul, R.one_mul]
        show R.mul (R.mul (R.mul a.2.1 b.2.1) (R.mul a.2.1 c.2.1))
               (R.mul a.1 (R.add (R.mul c.2.1 b.1) (R.mul b.2.1 c.1))) =
             R.mul (R.mul a.2.1 (R.mul b.2.1 c.2.1))
               (R.add (R.mul (R.mul a.2.1 c.2.1) (R.mul a.1 b.1))
                      (R.mul (R.mul a.2.1 b.2.1) (R.mul a.1 c.1)))
        rw [R.left_distrib a.1, R.left_distrib, R.left_distrib]
        congr 1
        · rw [R.mul_assoc (R.mul a.2.1 b.2.1), R.mul_assoc a.2.1 b.2.1,
              mul_lc b.2.1 (R.mul a.2.1 c.2.1), ← R.mul_assoc a.2.1 (R.mul a.2.1 c.2.1),
              R.mul_assoc a.2.1 (R.mul b.2.1 c.2.1), mul_lc (R.mul b.2.1 c.2.1) (R.mul a.2.1 c.2.1),
              ← R.mul_assoc a.2.1 (R.mul a.2.1 c.2.1)]
          congr 1
          rw [R.mul_assoc b.2.1 c.2.1, mul_lc c.2.1 a.1, ← R.mul_assoc a.1 c.2.1,
              R.mul_comm a.1 c.2.1, R.mul_assoc c.2.1 a.1]
        · rw [R.mul_assoc (R.mul a.2.1 b.2.1), mul_lc (R.mul a.2.1 b.2.1) (R.mul a.2.1 c.2.1),
              mul_lc (R.mul a.2.1 c.2.1) (R.mul a.2.1 b.2.1),
              mul_lc (R.mul a.2.1 (R.mul b.2.1 c.2.1)) (R.mul a.2.1 b.2.1)]
          congr 1
          rw [R.mul_assoc a.2.1 c.2.1, R.mul_assoc a.2.1 (R.mul b.2.1 c.2.1),
              R.mul_assoc b.2.1 c.2.1, mul_lc a.1 b.2.1, mul_lc c.2.1 b.2.1]⟩
  }
  {
    toRing := ring
    nontrivial := fun h => by
      rcases @Quotient.exact Pair S _ _ h with ⟨u, hu, heq⟩
      rw [R.one_mul, R.one_mul, mul_zero] at heq
      have h0 : p.toIdeal.mem u := by
        rw [mul_one] at heq
        rw [heq]
        exact p.toIdeal.zero_mem
      exact hu h0
    isLocal := fun x y => by
      refine Quotient.inductionOn x fun a => Quotient.inductionOn y fun b h => ?_
      rcases h with ⟨z, hz⟩
      refine Quotient.inductionOn z (fun c hmul => ?_) hz
      rcases @Quotient.exact Pair S _ _ hmul with ⟨u, hu, heq⟩
      dsimp only [mulPair, addPair] at heq
      rw [R.one_mul, mul_one] at heq
      have hnotp : ¬ p.toIdeal.mem (R.mul u (R.mul (R.add (R.mul b.2.1 a.1) (R.mul a.2.1 b.1)) c.1)) := by
        rw [heq]
        exact sMul hu (sMul (sMul a.2.2 b.2.2) c.2.2)
      have hnotSum : ¬ p.toIdeal.mem (R.add (R.mul b.2.1 a.1) (R.mul a.2.1 b.1)) := fun hmem =>
        hnotp (p.toIdeal.mul_mem u (by rw [R.mul_comm]; exact p.toIdeal.mul_mem c.1 hmem))
      have hcases : ¬ p.toIdeal.mem a.1 ∨ ¬ p.toIdeal.mem b.1 := by
        by_cases ha : p.toIdeal.mem a.1
        · right
          intro hb
          exact hnotSum (p.toIdeal.add_mem (p.toIdeal.mul_mem b.2.1 ha) (p.toIdeal.mul_mem a.2.1 hb))
        · exact Or.inl ha
      rcases hcases with ha | hb
      · left
        refine ⟨@Quotient.mk Pair S (a.2.1, ⟨a.1, ha⟩), @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, ?_⟩⟩
        dsimp only [mulPair]
        rw [R.one_mul, R.one_mul, R.one_mul, mul_one, R.mul_comm a.1 a.2.1]
      · right
        refine ⟨@Quotient.mk Pair S (b.2.1, ⟨b.1, hb⟩), @Quotient.sound Pair S _ _ ⟨R.one, p.one_not_mem, ?_⟩⟩
        dsimp only [mulPair]
        rw [R.one_mul, R.one_mul, R.one_mul, mul_one, R.mul_comm b.1 b.2.1]
  }

/-- Canonical fraction `a / s` in the localization `R_p`. -/
def locPrimeMk (R : CommRing) (p : PrimeIdeal R) (a s : R.carrier) (hs : ¬ p.toIdeal.mem s) :
    (locAtPrime R p).toRing.carrier :=
  @Quotient.mk _ (locPrimeSetoid R p) (a, ⟨s, hs⟩)

/-- A locally ringed space: a topological space with a sheaf of commutative rings and
    local ring stalks realizing the direct limit of sections at each point. -/
structure LocallyRingedSpace where
  carrier : Type
  isOpen : (carrier → Prop) → Prop
  isOpen_univ : isOpen (fun _ => True)
  isOpen_inter : ∀ U V, isOpen U → isOpen V → isOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (carrier → Prop) → Prop), (∀ U, S U → isOpen U) →
    isOpen (fun x => ∃ U, S U ∧ U x)
  sec : ∀ U, isOpen U → CommRing
  res : ∀ {U V} (hU : isOpen U) (hV : isOpen V), (∀ x, V x → U x) → RingHom (sec U hU) (sec V hV)
  res_id : ∀ {U} (hU : isOpen U) s, (res hU hU (fun _ hx => hx)).toFun s = s
  res_comp : ∀ {U V W} (hU : isOpen U) (hV : isOpen V) (hW : isOpen W)
    (hVU : ∀ x, V x → U x) (hWV : ∀ x, W x → V x) s,
    (res hV hW hWV).toFun ((res hU hV hVU).toFun s) =
      (res hU hW (fun x hx => hVU x (hWV x hx))).toFun s
  sheaf_sep : ∀ {U} (hU : isOpen U) (I : Type) (V : I → carrier → Prop)
    (hV : ∀ i, isOpen (V i)) (hVU : ∀ i x, V i x → U x),
    (∀ x, U x → ∃ i, V i x) → ∀ (s t : (sec U hU).carrier),
    (∀ i, (res hU (hV i) (hVU i)).toFun s = (res hU (hV i) (hVU i)).toFun t) → s = t
  sheaf_glue : ∀ {U} (hU : isOpen U) (I : Type) (V : I → carrier → Prop)
    (hV : ∀ i, isOpen (V i)) (hVU : ∀ i x, V i x → U x),
    (∀ x, U x → ∃ i, V i x) → ∀ (s : ∀ i, (sec (V i) (hV i)).carrier),
    (∀ i j,
      (res (hV i) (isOpen_inter _ _ (hV i) (hV j)) (fun _ h => h.1)).toFun (s i) =
      (res (hV j) (isOpen_inter _ _ (hV i) (hV j)) (fun _ h => h.2)).toFun (s j)) →
    ∃ t : (sec U hU).carrier, ∀ i, (res hU (hV i) (hVU i)).toFun t = s i
  stalk : carrier → LocalRing
  germ : ∀ {U} (hU : isOpen U) x, U x → RingHom (sec U hU) (stalk x).toRing
  germ_res : ∀ {U V} (hU : isOpen U) (hV : isOpen V) (hVU : ∀ x, V x → U x) x (hx : V x) s,
    (germ hV x hx).toFun ((res hU hV hVU).toFun s) = (germ hU x (hVU x hx)).toFun s
  germ_surj : ∀ x (g : (stalk x).toRing.carrier),
    ∃ U, ∃ hU : isOpen U, ∃ hx : U x, ∃ s : (sec U hU).carrier, (germ hU x hx).toFun s = g
  germ_eq : ∀ {U} (hU : isOpen U) x (hx : U x) (s t : (sec U hU).carrier),
    (germ hU x hx).toFun s = (germ hU x hx).toFun t →
    ∃ V, ∃ hV : isOpen V, ∃ hVU : (∀ y, V y → U y), V x ∧
      (res hU hV hVU).toFun s = (res hU hV hVU).toFun t

/-- The open subspace `X|_U` of a locally ringed space `X` on an open subset `U`. -/
def openSubspace (X : LocallyRingedSpace) (U : X.carrier → Prop) (hU : X.isOpen U) :
    LocallyRingedSpace :=
  let liftOpen (W : { x : X.carrier // U x } → Prop) : X.carrier → Prop :=
    fun x => ∃ hx : U x, W ⟨x, hx⟩
  {
    carrier := { x : X.carrier // U x }
    isOpen := fun W => X.isOpen (liftOpen W)
    isOpen_univ := by
      have hEq : liftOpen (fun _ => True) = U :=
        funext fun x => propext ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, trivial⟩⟩
      rw [hEq]
      exact hU
    isOpen_inter := fun W₁ W₂ h₁ h₂ => by
      have hEq : liftOpen (fun x => W₁ x ∧ W₂ x) = (fun x => liftOpen W₁ x ∧ liftOpen W₂ x) :=
        funext fun x => propext ⟨fun ⟨hx, h1, h2⟩ => ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩, fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, h1, h2⟩⟩
      rw [hEq]
      exact X.isOpen_inter _ _ h₁ h₂
    isOpen_sUnion := fun S hS => by
      have hEq : liftOpen (fun x => ∃ W, S W ∧ W x) =
          (fun x => ∃ W', (∃ W, S W ∧ W' = liftOpen W) ∧ W' x) :=
        funext fun x => propext
          ⟨fun ⟨hx, W, hSW, hWx⟩ => ⟨liftOpen W, ⟨W, hSW, rfl⟩, ⟨hx, hWx⟩⟩,
           fun ⟨_, ⟨W, hSW, hEqW⟩, h⟩ => by subst hEqW; exact let ⟨hx, hWx⟩ := h; ⟨hx, W, hSW, hWx⟩⟩
      rw [hEq]
      exact X.isOpen_sUnion _ (fun _ ⟨W, hSW, hEqW⟩ => hEqW ▸ hS W hSW)
    sec := fun W hW => X.sec (liftOpen W) hW
    res := fun hW₁ hW₂ hsub => X.res hW₁ hW₂ (fun _ ⟨hx, hw⟩ => ⟨hx, hsub _ hw⟩)
    res_id := fun hW s => X.res_id hW s
    res_comp := fun h₁ h₂ h₃ h₂₁ h₃₂ s => X.res_comp h₁ h₂ h₃ _ _ s
    sheaf_sep := fun hW I V hV hVW hcov s t hEq =>
      X.sheaf_sep hW I (fun i => liftOpen (V i)) hV
        (fun i _ ⟨hx, hv⟩ => ⟨hx, hVW i _ hv⟩)
        (fun _ ⟨hx, hw⟩ => let ⟨i, hi⟩ := hcov _ hw; ⟨i, hx, hi⟩) s t hEq
    sheaf_glue := fun hW I V hV hVW hcov s hcompat => by
      have hEqInter : ∀ i j, liftOpen (fun x => V i x ∧ V j x) =
          (fun x => liftOpen (V i) x ∧ liftOpen (V j) x) := fun i j =>
        funext fun x => propext ⟨fun ⟨hx, h1, h2⟩ => ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩, fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, h1, h2⟩⟩
      refine X.sheaf_glue hW I (fun i => liftOpen (V i)) hV
        (fun i _ ⟨hx, hv⟩ => ⟨hx, hVW i _ hv⟩)
        (fun _ ⟨hx, hw⟩ => let ⟨i, hi⟩ := hcov _ hw; ⟨i, hx, hi⟩) s (fun i j => ?_)
      have htr : ∀ (A B : X.carrier → Prop) (hEq : A = B) (hA : X.isOpen A) (hB : X.isOpen B)
          (hAi : ∀ x, A x → liftOpen (V i) x) (hAj : ∀ x, A x → liftOpen (V j) x)
          (hBi : ∀ x, B x → liftOpen (V i) x) (hBj : ∀ x, B x → liftOpen (V j) x),
          (X.res (hV i) hA hAi).toFun (s i) = (X.res (hV j) hA hAj).toFun (s j) →
          (X.res (hV i) hB hBi).toFun (s i) = (X.res (hV j) hB hBj).toFun (s j) := by
        intro A B hEq
        subst hEq
        intro hA hB hAi hAj hBi hBj hc
        exact hc
      exact htr _ _ (hEqInter i j) _ (X.isOpen_inter _ _ (hV i) (hV j)) _ _ _ _ (hcompat i j)
    stalk := fun x => X.stalk x.1
    germ := fun hW x hx => X.germ hW x.1 ⟨x.2, hx⟩
    germ_res := fun h₁ h₂ hsub x hx s => X.germ_res h₁ h₂ _ x.1 ⟨x.2, hx⟩ s
    germ_surj := fun x g => by
      rcases X.germ_surj x.1 g with ⟨V, hV, hxV, s, hs⟩
      let W : { y : X.carrier // U y } → Prop := fun y => V y.1
      have hEq : liftOpen W = (fun y => U y ∧ V y) :=
        funext fun y => propext ⟨fun ⟨hy, hv⟩ => ⟨hy, hv⟩, fun ⟨hy, hv⟩ => ⟨hy, hv⟩⟩
      have hW : X.isOpen (liftOpen W) := by rw [hEq]; exact X.isOpen_inter U V hU hV
      refine ⟨W, hW, hxV, (X.res hV hW (fun y ⟨_, hv⟩ => hv)).toFun s, ?_⟩
      rw [X.germ_res, hs]
    germ_eq := fun hW x hx s t hEq => by
      rcases X.germ_eq hW x.1 ⟨x.2, hx⟩ s t hEq with ⟨V, hV, hVW, hxV, hres⟩
      let W' : { y : X.carrier // U y } → Prop := fun y => V y.1
      have hEqLift : liftOpen W' = V :=
        funext fun y => propext ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨(hVW y hv).1, hv⟩⟩
      have hW' : X.isOpen (liftOpen W') := by rw [hEqLift]; exact hV
      refine ⟨W', hW', fun y hy => (hVW y.1 hy).2, hxV, ?_⟩
      have htr : ∀ (A B : X.carrier → Prop) (hEqAB : A = B) (hA : X.isOpen A) (hB : X.isOpen B)
          (hAW : ∀ y, A y → liftOpen _ y) (hBW : ∀ y, B y → liftOpen _ y),
          (X.res hW hA hAW).toFun s = (X.res hW hA hAW).toFun t →
          (X.res hW hB hBW).toFun s = (X.res hW hB hBW).toFun t := by
        intro A B hEqAB
        subst hEqAB
        intro _ _ _ _ hc
        exact hc
      exact htr V (liftOpen W') hEqLift.symm hV hW' hVW _ hres
  }

/-- A morphism of locally ringed spaces. -/
structure LRSMap (X Y : LocallyRingedSpace) where
  toFun : X.carrier → Y.carrier
  continuous : ∀ V, Y.isOpen V → X.isOpen (fun x => V (toFun x))
  secMap : ∀ V (hV : Y.isOpen V), RingHom (Y.sec V hV) (X.sec (fun x => V (toFun x)) (continuous V hV))
  secMap_res : ∀ {V W} (hV : Y.isOpen V) (hW : Y.isOpen W) (hWV : ∀ y, W y → V y) s,
    (X.res (continuous V hV) (continuous W hW) (fun x hx => hWV (toFun x) hx)).toFun
      ((secMap V hV).toFun s) =
    (secMap W hW).toFun ((Y.res hV hW hWV).toFun s)
  stalkMap : ∀ x, RingHom (Y.stalk (toFun x)).toRing (X.stalk x).toRing
  stalkMap_local : ∀ x, IsLocalHom (stalkMap x)
  stalkMap_germ : ∀ {V} (hV : Y.isOpen V) x (hx : V (toFun x)) s,
    (stalkMap x).toFun ((Y.germ hV (toFun x) hx).toFun s) =
      (X.germ (continuous V hV) x hx).toFun ((secMap V hV).toFun s)

/-- A morphism of locally ringed spaces is an isomorphism when it is an open bijection
    inducing bijections on all rings of sections and all stalks. -/
def IsLRSIsomorphism {X Y : LocallyRingedSpace} (f : LRSMap X Y) : Prop :=
  (∀ x₁ x₂, f.toFun x₁ = f.toFun x₂ → x₁ = x₂) ∧
  (∀ y, ∃ x, f.toFun x = y) ∧
  (∀ U, X.isOpen U → Y.isOpen (fun y => ∃ x, U x ∧ f.toFun x = y)) ∧
  (∀ V (hV : Y.isOpen V),
    (∀ a b, (f.secMap V hV).toFun a = (f.secMap V hV).toFun b → a = b) ∧
    (∀ b, ∃ a, (f.secMap V hV).toFun a = b)) ∧
  (∀ x,
    (∀ a b, (f.stalkMap x).toFun a = (f.stalkMap x).toFun b → a = b) ∧
    (∀ b, ∃ a, (f.stalkMap x).toFun a = b))

/-- The affine scheme `Spec R` as a locally ringed space, with the Zariski topology
    and the sheaf of locally fractional functions into the localizations `R_p`. -/
def Spec (R : CommRing) : LocallyRingedSpace :=
  let sMul : ∀ (p : PrimeIdeal R) {s t : R.carrier},
      ¬ p.toIdeal.mem s → ¬ p.toIdeal.mem t → ¬ p.toIdeal.mem (R.mul s t) :=
    fun p {_ _} hs ht hst => match p.mul_mem_or hst with | Or.inl h => hs h | Or.inr h => ht h
  let isOpenZar : (PrimeIdeal R → Prop) → Prop := fun U =>
    ∀ p, U p → ∃ s : R.carrier, ¬ p.toIdeal.mem s ∧ ∀ q, ¬ q.toIdeal.mem s → U q
  let IsLocFrac (U : PrimeIdeal R → Prop)
      (t : ∀ p, U p → (locAtPrime R p).toRing.carrier) : Prop :=
    ∀ p, U p → ∃ s : R.carrier, ¬ p.toIdeal.mem s ∧
      ∃ hsub : (∀ q, ¬ q.toIdeal.mem s → U q),
      ∃ a b : R.carrier, ∀ q (hq : ¬ q.toIdeal.mem s),
        ∃ hb : ¬ q.toIdeal.mem b, t q (hsub q hq) = locPrimeMk R q a b hb
  let secRing (U : PrimeIdeal R → Prop) (hU : isOpenZar U) : CommRing := {
    carrier := { t : ∀ p, U p → (locAtPrime R p).toRing.carrier // IsLocFrac U t }
    zero := ⟨fun p _ => (locAtPrime R p).toRing.zero, fun p hp => by
      rcases hU p hp with ⟨s, hs, hsub⟩
      exact ⟨s, hs, hsub, R.zero, R.one, fun q _ => ⟨q.one_not_mem, rfl⟩⟩⟩
    one := ⟨fun p _ => (locAtPrime R p).toRing.one, fun p hp => by
      rcases hU p hp with ⟨s, hs, hsub⟩
      exact ⟨s, hs, hsub, R.one, R.one, fun q _ => ⟨q.one_not_mem, rfl⟩⟩⟩
    add := fun t₁ t₂ =>
      ⟨fun p hp => (locAtPrime R p).toRing.add (t₁.1 p hp) (t₂.1 p hp), fun p hp => by
        rcases t₁.2 p hp with ⟨s₁, hs₁, hsub₁, a₁, b₁, ht₁⟩
        rcases t₂.2 p hp with ⟨s₂, hs₂, hsub₂, a₂, b₂, ht₂⟩
        refine ⟨R.mul s₁ s₂, sMul p hs₁ hs₂, fun q hq => hsub₁ q (fun h => hq (by
            rw [R.mul_comm]; exact q.toIdeal.mul_mem s₂ h)),
          R.add (R.mul b₂ a₁) (R.mul b₁ a₂), R.mul b₁ b₂, fun q hq => ?_⟩
        have hq₁ : ¬ q.toIdeal.mem s₁ := fun h => hq (by rw [R.mul_comm]; exact q.toIdeal.mul_mem s₂ h)
        have hq₂ : ¬ q.toIdeal.mem s₂ := fun h => hq (q.toIdeal.mul_mem s₁ h)
        rcases ht₁ q hq₁ with ⟨hb₁, heq₁⟩
        rcases ht₂ q hq₂ with ⟨hb₂, heq₂⟩
        refine ⟨sMul q hb₁ hb₂, ?_⟩
        dsimp only
        rw [heq₁, heq₂]
        rfl⟩
    neg := fun t =>
      ⟨fun p hp => (locAtPrime R p).toRing.neg (t.1 p hp), fun p hp => by
        rcases t.2 p hp with ⟨s, hs, hsub, a, b, ht⟩
        refine ⟨s, hs, hsub, R.neg a, b, fun q hq => ?_⟩
        rcases ht q hq with ⟨hb, heq⟩
        refine ⟨hb, ?_⟩
        dsimp only
        rw [heq]
        rfl⟩
    mul := fun t₁ t₂ =>
      ⟨fun p hp => (locAtPrime R p).toRing.mul (t₁.1 p hp) (t₂.1 p hp), fun p hp => by
        rcases t₁.2 p hp with ⟨s₁, hs₁, hsub₁, a₁, b₁, ht₁⟩
        rcases t₂.2 p hp with ⟨s₂, hs₂, hsub₂, a₂, b₂, ht₂⟩
        refine ⟨R.mul s₁ s₂, sMul p hs₁ hs₂, fun q hq => hsub₁ q (fun h => hq (by
            rw [R.mul_comm]; exact q.toIdeal.mul_mem s₂ h)),
          R.mul a₁ a₂, R.mul b₁ b₂, fun q hq => ?_⟩
        have hq₁ : ¬ q.toIdeal.mem s₁ := fun h => hq (by rw [R.mul_comm]; exact q.toIdeal.mul_mem s₂ h)
        have hq₂ : ¬ q.toIdeal.mem s₂ := fun h => hq (q.toIdeal.mul_mem s₁ h)
        rcases ht₁ q hq₁ with ⟨hb₁, heq₁⟩
        rcases ht₂ q hq₂ with ⟨hb₂, heq₂⟩
        refine ⟨sMul q hb₁ hb₂, ?_⟩
        dsimp only
        rw [heq₁, heq₂]
        rfl⟩
    add_assoc := fun a b c => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.add_assoc _ _ _)
    zero_add := fun a => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.zero_add _)
    add_comm := fun a b => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.add_comm _ _)
    add_left_neg := fun a => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.add_left_neg _)
    mul_assoc := fun a b c => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.mul_assoc _ _ _)
    one_mul := fun a => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.one_mul _)
    mul_comm := fun a b => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.mul_comm _ _)
    left_distrib := fun a b c => Subtype.ext (funext fun p => funext fun hp => (locAtPrime R p).toRing.left_distrib _ _ _)
  }
  {
    carrier := PrimeIdeal R
    isOpen := isOpenZar
    isOpen_univ := fun p _ => ⟨R.one, p.one_not_mem, fun _ _ => trivial⟩
    isOpen_inter := fun U V hU hV p ⟨hpU, hpV⟩ => by
      rcases hU p hpU with ⟨s₁, hs₁, hsub₁⟩
      rcases hV p hpV with ⟨s₂, hs₂, hsub₂⟩
      refine ⟨R.mul s₁ s₂, sMul p hs₁ hs₂, fun q hq =>
        ⟨hsub₁ q (fun h => hq (by rw [R.mul_comm]; exact q.toIdeal.mul_mem s₂ h)),
         hsub₂ q (fun h => hq (q.toIdeal.mul_mem s₁ h))⟩⟩
    isOpen_sUnion := fun S hS p ⟨U, hSU, hpU⟩ => by
      rcases hS U hSU p hpU with ⟨s, hs, hsub⟩
      exact ⟨s, hs, fun q hq => ⟨U, hSU, hsub q hq⟩⟩
    sec := secRing
    res := fun _ hV hVU => {
      toFun := fun t => ⟨fun p hp => t.1 p (hVU p hp), fun p hp => by
        rcases t.2 p (hVU p hp) with ⟨s₁, hs₁, _, a, b, ht⟩
        rcases hV p hp with ⟨s₂, hs₂, hsub₂⟩
        refine ⟨R.mul s₁ s₂, sMul p hs₁ hs₂,
          fun q hq => hsub₂ q (fun h => hq (q.toIdeal.mul_mem s₁ h)),
          a, b, fun q hq => ht q (fun h => hq (by rw [R.mul_comm]; exact q.toIdeal.mul_mem s₂ h))⟩⟩
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl
    }
    res_id := fun _ _ => rfl
    res_comp := fun _ _ _ _ _ _ => rfl
    sheaf_sep := fun _ _ V _ hVU hcov s t hEq => Subtype.ext (funext fun p => funext fun hp => by
      rcases hcov p hp with ⟨i, hi⟩
      exact congrFun (congrFun (congrArg Subtype.val (hEq i)) p) hi)
    sheaf_glue := fun _ _ V _ hVU hcov s hcompat => by
      let tFun : ∀ p, _ → (locAtPrime R p).toRing.carrier := fun p hp =>
        let i := Classical.choose (hcov p hp)
        (s i).1 p (Classical.choose_spec (hcov p hp))
      have ht_eq : ∀ i p (hp : V i p), tFun p (hVU i p hp) = (s i).1 p hp := fun i p hp => by
        dsimp only [tFun]
        let j := Classical.choose (hcov p (hVU i p hp))
        have hj : V j p := Classical.choose_spec (hcov p (hVU i p hp))
        exact congrFun (congrFun (congrArg Subtype.val (hcompat j i)) p) ⟨hj, hp⟩
      refine ⟨⟨tFun, fun p hp => ?_⟩, fun i => Subtype.ext (funext fun p => funext fun hpi => ht_eq i p hpi)⟩
      rcases hcov p hp with ⟨i, hi⟩
      rcases (s i).2 p hi with ⟨f, hf, hsub, a, b, hsf⟩
      refine ⟨f, hf, fun q hq => hVU i q (hsub q hq), a, b, fun q hq => ?_⟩
      rcases hsf q hq with ⟨hb, heq⟩
      exact ⟨hb, by rw [ht_eq i q (hsub q hq), heq]⟩
    stalk := fun p => locAtPrime R p
    germ := fun _ p hp => {
      toFun := fun t => t.1 p hp
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl
    }
    germ_res := fun _ _ _ _ _ _ => rfl
    germ_surj := fun p g => @Quotient.ind _ (locPrimeSetoid R p)
      (fun g => ∃ U, ∃ hU : isOpenZar U, ∃ hx : U p, ∃ s : (secRing U hU).carrier, s.1 p hx = g)
      (fun pair => by
        let D : PrimeIdeal R → Prop := fun q => ¬ q.toIdeal.mem pair.2.1
        have hD : isOpenZar D := fun q hq => ⟨pair.2.1, hq, fun _ h => h⟩
        let secD : (secRing D hD).carrier :=
          ⟨fun q hq => locPrimeMk R q pair.1 pair.2.1 hq,
           fun q hq => ⟨pair.2.1, hq, fun _ h => h, pair.1, pair.2.1, fun _ h => ⟨h, rfl⟩⟩⟩
        exact ⟨D, hD, pair.2.2, secD, rfl⟩) g
    germ_eq := fun _ p hp s t hEq => by
      rcases s.2 p hp with ⟨f₁, hf₁, hsub₁, a₁, b₁, hs₁⟩
      rcases t.2 p hp with ⟨f₂, hf₂, hsub₂, a₂, b₂, ht₂⟩
      rcases hs₁ p hf₁ with ⟨hb₁, heq₁⟩
      rcases ht₂ p hf₂ with ⟨hb₂, heq₂⟩
      have hq : locPrimeMk R p a₁ b₁ hb₁ = locPrimeMk R p a₂ b₂ hb₂ := by
        rw [← heq₁, ← heq₂]; exact hEq
      rcases @Quotient.exact _ (locPrimeSetoid R p) _ _ hq with ⟨u, hu, hmul⟩
      let f := R.mul (R.mul f₁ f₂) u
      have hf : ¬ p.toIdeal.mem f := sMul p (sMul p hf₁ hf₂) hu
      let V : PrimeIdeal R → Prop := fun q => ¬ q.toIdeal.mem f
      have hV : isOpenZar V := fun q hq => ⟨f, hq, fun _ h => h⟩
      have hVf₁ : ∀ q, V q → ¬ q.toIdeal.mem f₁ := fun q hq h =>
        hq (by
          show q.toIdeal.mem (R.mul (R.mul f₁ f₂) u)
          rw [R.mul_assoc, R.mul_comm f₁]
          exact q.toIdeal.mul_mem _ h)
      have hVf₂ : ∀ q, V q → ¬ q.toIdeal.mem f₂ := fun q hq h =>
        hq (by
          show q.toIdeal.mem (R.mul (R.mul f₁ f₂) u)
          rw [R.mul_comm f₁ f₂, R.mul_assoc, R.mul_comm f₂]
          exact q.toIdeal.mul_mem _ h)
      have hVu : ∀ q, V q → ¬ q.toIdeal.mem u := fun q hq h =>
        hq (q.toIdeal.mul_mem (R.mul f₁ f₂) h)
      refine ⟨V, hV, fun q hq => hsub₁ q (hVf₁ q hq), hf, Subtype.ext (funext fun q => funext fun hq => ?_)⟩
      rcases hs₁ q (hVf₁ q hq) with ⟨hqb₁, hqs⟩
      rcases ht₂ q (hVf₂ q hq) with ⟨hqb₂, hqt⟩
      show s.1 q (hsub₁ q (hVf₁ q hq)) = t.1 q (hsub₁ q (hVf₁ q hq))
      rw [hqs, hqt]
      exact @Quotient.sound _ (locPrimeSetoid R q) _ _ ⟨u, hVu q hq, hmul⟩
  }

/-- An open subset `U` of a locally ringed space `X` is affine if `X|_U` is isomorphic
    to `Spec R` for some commutative ring `R`. -/
def IsAffineOpen (X : LocallyRingedSpace) (U : X.carrier → Prop) : Prop :=
  ∃ hU : X.isOpen U, ∃ R : CommRing, ∃ φ : LRSMap (openSubspace X U hU) (Spec R),
    IsLRSIsomorphism φ

/-- A scheme: a locally ringed space covered by affine open subsets. -/
structure Scheme where
  toLRS : LocallyRingedSpace
  affineCover : ∀ x : toLRS.carrier, ∃ U : toLRS.carrier → Prop, IsAffineOpen toLRS U ∧ U x

/-- The commutative ring of global sections `Γ(X, O_X)` of a locally ringed space `X`. -/
def globalSec (X : LocallyRingedSpace) : CommRing :=
  X.sec (fun _ => True) X.isOpen_univ

/-- The principal open subset `U_s = { x ∈ U | s_x ∈ O_{X, x}^× }` for `s ∈ O_X(U)`. -/
def principalOpen (X : LocallyRingedSpace) (U : X.carrier → Prop) (hU : X.isOpen U)
    (s : (X.sec U hU).carrier) : X.carrier → Prop :=
  fun x => ∃ hx : U x, IsUnit (X.stalk x).toRing ((X.germ hU x hx).toFun s)

/-- A sheaf of `O_X`-modules on a locally ringed space `X`. -/
structure OModule (X : LocallyRingedSpace) where
  sec : ∀ U (hU : X.isOpen U), RMod (X.sec U hU)
  res : ∀ {U V} (hU : X.isOpen U) (hV : X.isOpen V), (∀ x, V x → U x) →
    (sec U hU).carrier → (sec V hV).carrier
  res_add : ∀ {U V} (hU : X.isOpen U) (hV : X.isOpen V) (hVU : ∀ x, V x → U x) m₁ m₂,
    res hU hV hVU ((sec U hU).add m₁ m₂) = (sec V hV).add (res hU hV hVU m₁) (res hU hV hVU m₂)
  res_smul : ∀ {U V} (hU : X.isOpen U) (hV : X.isOpen V) (hVU : ∀ x, V x → U x) r m,
    res hU hV hVU ((sec U hU).smul r m) =
      (sec V hV).smul ((X.res hU hV hVU).toFun r) (res hU hV hVU m)
  res_id : ∀ {U} (hU : X.isOpen U) m, res hU hU (fun _ hx => hx) m = m
  res_comp : ∀ {U V W} (hU : X.isOpen U) (hV : X.isOpen V) (hW : X.isOpen W)
    (hVU : ∀ x, V x → U x) (hWV : ∀ x, W x → V x) m,
    res hV hW hWV (res hU hV hVU m) = res hU hW (fun x hx => hVU x (hWV x hx)) m
  sheaf_sep : ∀ {U} (hU : X.isOpen U) (I : Type) (V : I → X.carrier → Prop)
    (hV : ∀ i, X.isOpen (V i)) (hVU : ∀ i x, V i x → U x),
    (∀ x, U x → ∃ i, V i x) → ∀ (m₁ m₂ : (sec U hU).carrier),
    (∀ i, res hU (hV i) (hVU i) m₁ = res hU (hV i) (hVU i) m₂) → m₁ = m₂
  sheaf_glue : ∀ {U} (hU : X.isOpen U) (I : Type) (V : I → X.carrier → Prop)
    (hV : ∀ i, X.isOpen (V i)) (hVU : ∀ i x, V i x → U x),
    (∀ x, U x → ∃ i, V i x) → ∀ (m : ∀ i, (sec (V i) (hV i)).carrier),
    (∀ i j,
      res (hV i) (X.isOpen_inter _ _ (hV i) (hV j)) (fun _ h => h.1) (m i) =
      res (hV j) (X.isOpen_inter _ _ (hV i) (hV j)) (fun _ h => h.2) (m j)) →
    ∃ t : (sec U hU).carrier, ∀ i, res hU (hV i) (hVU i) t = m i

/-- A morphism of sheaves of `O_X`-modules. -/
structure OModuleHom {X : LocallyRingedSpace} (F G : OModule X) where
  secMap : ∀ U (hU : X.isOpen U), (F.sec U hU).carrier → (G.sec U hU).carrier
  map_add : ∀ U (hU : X.isOpen U) x y,
    secMap U hU ((F.sec U hU).add x y) = (G.sec U hU).add (secMap U hU x) (secMap U hU y)
  map_smul : ∀ U (hU : X.isOpen U) r x,
    secMap U hU ((F.sec U hU).smul r x) = (G.sec U hU).smul r (secMap U hU x)
  map_res : ∀ {U V} (hU : X.isOpen U) (hV : X.isOpen V) (hVU : ∀ x, V x → U x) x,
    G.res hU hV hVU (secMap U hU x) = secMap V hV (F.res hU hV hVU x)

/-- An `O_X`-module `F` on a scheme `X` is quasi-coherent if for every affine open `U ⊆ X`
    and every `s ∈ O_X(U)`, the localization map `F(U)_s → F(U_s)` is bijective. -/
def IsQuasiCoherent (X : LocallyRingedSpace) (F : OModule X) : Prop :=
  ∀ U (hU : X.isOpen U), IsAffineOpen X U → ∀ s : (X.sec U hU).carrier,
    ∀ (hUs : X.isOpen (principalOpen X U hU s)),
    let Us := principalOpen X U hU s
    let hsub : ∀ x, Us x → U x := fun _ hx => hx.1
    (∀ m : (F.sec U hU).carrier,
      F.res hU hUs hsub m = (F.sec Us hUs).zero →
      ∃ k : Nat, (F.sec U hU).smul (rpow (X.sec U hU) s k) m = (F.sec U hU).zero) ∧
    (∀ t : (F.sec Us hUs).carrier,
      ∃ k : Nat, ∃ m : (F.sec U hU).carrier,
        F.res hU hUs hsub m =
          (F.sec Us hUs).smul (rpow (X.sec Us hUs) ((X.res hU hUs hsub).toFun s) k) t)

/-- A quasi-coherent `O_X`-module. -/
structure QCoh (X : LocallyRingedSpace) where
  toMod : OModule X
  isQCoh : IsQuasiCoherent X toMod

/-- Global sections `Γ(X, F)` as a `Γ(X, O_X)`-module. -/
def globalSecMod (X : LocallyRingedSpace) (F : OModule X) : RMod (globalSec X) :=
  F.sec (fun _ => True) X.isOpen_univ

/-- Induced map `Γ(X, φ) : Γ(X, F) → Γ(X, G)` on global sections. -/
def globalSecMap (X : LocallyRingedSpace) {F G : OModule X} (φ : OModuleHom F G) :
    RModHom (globalSecMod X F) (globalSecMod X G) := {
  toFun := φ.secMap (fun _ => True) X.isOpen_univ
  map_add := φ.map_add (fun _ => True) X.isOpen_univ
  map_smul := φ.map_smul (fun _ => True) X.isOpen_univ
}

/-- The Stacks Project Tag 01BH adjunction between `Mod_{Γ(X, O_X)}` and `QCoh(X)`
    is an adjoint equivalence: a functor `tilde : Mod_A → QCoh(X)` left adjoint to `Γ(X, -)`
    whose unit `M → Γ(X, M̃)` and counit `Γ(X, F)̃ → F` are natural isomorphisms. -/
structure Tag01BHAdjunctionEquiv (X : Scheme) where
  tilde : RMod (globalSec X.toLRS) → QCoh X.toLRS
  tildeMap : ∀ {M N : RMod (globalSec X.toLRS)},
    RModHom M N → OModuleHom (tilde M).toMod (tilde N).toMod
  tilde_id : ∀ (M : RMod (globalSec X.toLRS)) U hU x,
    (tildeMap { toFun := fun y => y, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl : RModHom M M }).secMap U hU x = x
  tilde_comp : ∀ {M N P : RMod (globalSec X.toLRS)} (f : RModHom M N) (g : RModHom N P) U hU x,
    (tildeMap { toFun := fun y => g.toFun (f.toFun y),
                map_add := fun a b => by rw [f.map_add, g.map_add],
                map_smul := fun r a => by rw [f.map_smul, g.map_smul] : RModHom M P }).secMap U hU x =
      (tildeMap g).secMap U hU ((tildeMap f).secMap U hU x)
  unit : ∀ M : RMod (globalSec X.toLRS), RModHom M (globalSecMod X.toLRS (tilde M).toMod)
  unit_bij : ∀ M,
    (∀ x y, (unit M).toFun x = (unit M).toFun y → x = y) ∧
    (∀ y, ∃ x, (unit M).toFun x = y)
  unit_nat : ∀ {M N : RMod (globalSec X.toLRS)} (f : RModHom M N) x,
    (globalSecMap X.toLRS (tildeMap f)).toFun ((unit M).toFun x) = (unit N).toFun (f.toFun x)
  counit : ∀ F : QCoh X.toLRS,
    OModuleHom (tilde (globalSecMod X.toLRS F.toMod)).toMod F.toMod
  counit_bij : ∀ F U hU,
    (∀ x y, (counit F).secMap U hU x = (counit F).secMap U hU y → x = y) ∧
    (∀ y, ∃ x, (counit F).secMap U hU x = y)
  counit_nat : ∀ {F G : QCoh X.toLRS} (φ : OModuleHom F.toMod G.toMod) U hU x,
    φ.secMap U hU ((counit F).secMap U hU x) =
      (counit G).secMap U hU ((tildeMap (globalSecMap X.toLRS φ)).secMap U hU x)
  triangle_left : ∀ (M : RMod (globalSec X.toLRS)) U hU x,
    (counit (tilde M)).secMap U hU ((tildeMap (unit M)).secMap U hU x) = x
  triangle_right : ∀ (F : QCoh X.toLRS) x,
    (globalSecMap X.toLRS (counit F)).toFun ((unit (globalSecMod X.toLRS F.toMod)).toFun x) = x

/-- A morphism `f : X → Spec Γ(X, O_X)` is the canonical morphism associated to `X` if
    at every point `x ∈ X`, `f_x^#` sends `a / 1 ∈ Γ(X, O_X)_{f(x)}` to the germ `a_x ∈ O_{X, x}`. -/
def IsCanonicalSpecMap (X : LocallyRingedSpace) (f : LRSMap X (Spec (globalSec X))) : Prop :=
  ∀ x a,
    (f.stalkMap x).toFun
      (locPrimeMk (globalSec X) (f.toFun x) a (globalSec X).one (f.toFun x).one_not_mem) =
    (X.germ X.isOpen_univ x trivial).toFun a

/-- Main theorem (MO 208422):
    If `X` is a scheme such that the Stacks Project Tag 01BH adjunction between
    `Mod_{Γ(X, O_X)}` and `QCoh(X)` is an adjoint equivalence, then `X` is affine:
    there exists a canonical morphism `f : X → Spec Γ(X, O_X)`, and every such
    canonical morphism is an isomorphism of locally ringed spaces. -/
theorem main :
    ∀ (X : Scheme), Tag01BHAdjunctionEquiv X →
      (∃ f : LRSMap X.toLRS (Spec (globalSec X.toLRS)),
        IsCanonicalSpecMap X.toLRS f ∧ IsLRSIsomorphism f) ∧
      (∀ f : LRSMap X.toLRS (Spec (globalSec X.toLRS)),
        IsCanonicalSpecMap X.toLRS f → IsLRSIsomorphism f) := by
  sorry

end OMA.S_mo_208422
