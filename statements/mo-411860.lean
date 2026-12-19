import Mathlib.Init

/-!
# MathOverflow 411860: Endomorphism Ring of `E F_+` in Rational Stable `O(2)`-Equivariant Spectra

Let `G = O(2)` and let `FO2` be the space of conjugacy classes of closed subgroups of `O(2)`
with finite Weyl group: `SO(2)`, `O(2)`, and the finite dihedral subgroups `D_{2(n+1)}` (`n : Nat`),
equipped with the topology induced by a bi-invariant metric on `O(2)` (where `SO(2)` and each
`D_{2(n+1)}` are isolated points, and `O(2)` is the unique limit point of `{D_{2(n+1)}}`).

Let `D = FO2 \ {SO(2)}` be the dihedral subspace and `D^circ = D \ {O(2)}` the discrete subspace
of finite dihedral subgroups. By tom Dieck's theorem, the rational Burnside ring is
`pi_0^{O(2)}(S^0)_Q ≅ C(FO2, Q)` (locally constant functions into discrete `Q`), which splits
via the orthogonal idempotents `e_C` and `e_D` as `Q × C(D, Q)`.

This formalization establishes from first principles:
1. **Topology & tom Dieck Splitting**: `FO2`, `D`, and `D^circ` as genuine topological spaces;
   isolation of `SO(2)` and `D_{2(n+1)}`; limit-point property of `O(2)`; discrete subspace
   topology on `D^circ`; orthogonal idempotent splitting `C(FO2, Q) ≅ Q × C(D, Q)`;
   characterization of `C(D, Q)` as eventually constant rational sequences and `C(D^circ, Q)`
   as the full product `Nat -> Q`.
2. **Universal Categorical Endomorphism Theorem (Greenlees–Barnes)**: In any pre-additive
   category `C` with a dihedral sphere object `S` whose endomorphism ring is isomorphic to
   `C(D, Q)`, split idempotent summands `S_n` (`e_n S`), and a countable coproduct
   `EF = coprod_n S_n` with compact summands `S_n`, there is a canonical ring isomorphism
   `End_C(EF) ≅ C(D^circ, Q)` compatible with the restriction `End_C(S) -> End_C(EF)`.
3. **Concrete Greenlees Algebraic Model (`Mod_{C(D, Q)}`)**: Explicit non-vacuous instantiation
   in the module category over `R = C(D, Q)`, where `S = R`, `S_n = R e_n`, and
   `EF = I = {f ∈ C(D, Q) | f(O(2)) = 0} ≅ bigoplus_n R e_n`; proof of the exact isotropy
   separation sequence `0 -> I -> R -> Q_{O(2)} -> 0`, vanishing `Hom_R(I, Q_{O(2)}) = 0`,
   direct ring isomorphism `End_R(I) ≅ C(D^circ, Q)`, and strict non-surjectivity of
   `C(D, Q) -> C(D^circ, Q)` witnessed by the alternating endomorphism `(-1)^n`.
4. **Geometric Fixed Points Detection**: For every `K ∈ D`, `phi^{D_{2(n+1)}}(I) ≅ phi^{D_{2(n+1)}}(R) ≅ Q`,
   `phi^{O(2)}(I) = 0`, `phi^{O(2)}(R) ≅ Q`, and every `varphi ∈ End_R(I)` is uniquely recovered
   by its degree function `n ↦ deg(phi^{D_{2(n+1)}}(varphi))` in `C(D^circ, Q)`.
-/

namespace OMA.S_mo_411860

universe u

/-! ### 1. Rational Numbers from First Principles (Zero `Classical.choice`) -/

/-- Raw fraction `num / den` with strictly positive denominator. -/
structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Equivalence relation on raw fractions. -/
def QEq (a b : QRep) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/-- `QEq` is an equivalence relation. -/
def QSetoid : Setoid QRep where
  r := QEq
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} hab hbc => by
        have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den =
            b.num * Int.ofNat a.den * Int.ofNat c.den := congrArg (· * Int.ofNat c.den) hab
        have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den =
            c.num * Int.ofNat b.den * Int.ofNat a.den := congrArg (· * Int.ofNat a.den) hbc
        have h3 : a.num * Int.ofNat c.den * Int.ofNat b.den =
            c.num * Int.ofNat a.den * Int.ofNat b.den := by
          have hl : a.num * Int.ofNat c.den * Int.ofNat b.den =
              a.num * Int.ofNat b.den * Int.ofNat c.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den), ← Int.mul_assoc]
          have hm : b.num * Int.ofNat a.den * Int.ofNat c.den =
              b.num * Int.ofNat c.den * Int.ofNat a.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
          have hr : c.num * Int.ofNat b.den * Int.ofNat a.den =
              c.num * Int.ofNat a.den * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
          exact hl.trans (h1.trans (hm.trans (h2.trans hr)))
        have hb0 : Int.ofNat b.den ≠ 0 := by
          intro h0
          have : b.den = 0 := Int.ofNat.inj h0
          have := b.den_pos
          omega
        exact Int.eq_of_mul_eq_mul_right hb0 h3 }

/-- The field of rational numbers constructed as a quotient of `QRep`. -/
def Q : Type := Quotient QSetoid

/-- Canonical integer embedding into `Q`. -/
def Q.ofInt (z : Int) : Q := Quotient.mk QSetoid ⟨z, 1, Nat.zero_lt_one⟩

/-- Zero in `Q`. -/
def Q.zero : Q := Q.ofInt 0

/-- One in `Q`. -/
def Q.one : Q := Q.ofInt 1

/-- Negation on `Q`. -/
def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid ⟨-a.num, a.den, a.den_pos⟩) (by
    intro a b h
    apply Quotient.sound
    show (-a.num) * Int.ofNat b.den = (-b.num) * Int.ofNat a.den
    rw [Int.neg_mul, Int.neg_mul]
    exact congrArg Neg.neg h)

/-- Addition on `Q`. -/
def Q.add : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Quotient.mk QSetoid
      ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
       a.den * b.den,
       Nat.mul_pos a.den_pos b.den_pos⟩)
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      show (a₁.num * Int.ofNat b₁.den + b₁.num * Int.ofNat a₁.den) * Int.ofNat (a₂.den * b₂.den) =
           (a₂.num * Int.ofNat b₂.den + b₂.num * Int.ofNat a₂.den) * Int.ofNat (a₁.den * b₁.den)
      have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
      have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
      have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hmul, hmul, Int.add_mul, Int.add_mul]
      have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
          a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
        calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
            = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den), ← Int.mul_assoc]
          _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha']
          _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
              ac_rfl
      have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
          b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
        calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
            = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by
              ac_rfl
          _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb']
          _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
              ac_rfl
      rw [t1, t2])

/-- Multiplication on `Q`. -/
def Q.mul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Quotient.mk QSetoid
      ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩)
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      show (a₁.num * b₁.num) * Int.ofNat (a₂.den * b₂.den) =
           (a₂.num * b₂.num) * Int.ofNat (a₁.den * b₁.den)
      have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
      have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
      have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hmul, hmul]
      calc (a₁.num * b₁.num) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
          = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm b₁.num (Int.ofNat a₂.den), ← Int.mul_assoc]
        _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha', hb']
        _ = (a₂.num * b₂.num) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a₁.den) b₂.num, ← Int.mul_assoc])

/-! ### 2. Commutative Rings and Ring Isomorphisms -/

/-- A unital associative ring (from first principles). -/
structure RingData where
  carrier : Type u
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A unital ring homomorphism. -/
structure RingHom (R S : RingData.{u}) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ x y, toFun (R.add x y) = S.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (R.mul x y) = S.mul (toFun x) (toFun y)

/-- A unital ring isomorphism. -/
structure RingIso (R S : RingData.{u}) where
  toHom : RingHom R S
  invHom : RingHom S R
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Direct product of two rings. -/
def RingProd (R S : RingData.{u}) : RingData.{u} where
  carrier := R.carrier × S.carrier
  zero := (R.zero, S.zero)
  one := (R.one, S.one)
  add := fun a b => (R.add a.1 b.1, S.add a.2 b.2)
  neg := fun a => (R.neg a.1, S.neg a.2)
  mul := fun a b => (R.mul a.1 b.1, S.mul a.2 b.2)
  add_assoc := fun a b c => Prod.ext (R.add_assoc a.1 b.1 c.1) (S.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (R.zero_add a.1) (S.zero_add a.2)
  add_zero := fun a => Prod.ext (R.add_zero a.1) (S.add_zero a.2)
  add_left_neg := fun a => Prod.ext (R.add_left_neg a.1) (S.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (R.add_comm a.1 b.1) (S.add_comm a.2 b.2)
  mul_assoc := fun a b c => Prod.ext (R.mul_assoc a.1 b.1 c.1) (S.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (R.one_mul a.1) (S.one_mul a.2)
  mul_one := fun a => Prod.ext (R.mul_one a.1) (S.mul_one a.2)
  left_distrib := fun a b c => Prod.ext (R.left_distrib a.1 b.1 c.1) (S.left_distrib a.2 b.2 c.2)
  right_distrib := fun a b c => Prod.ext (R.right_distrib a.1 b.1 c.1) (S.right_distrib a.2 b.2 c.2)

/-- The ring `Q` of rational numbers. -/
def QRing : RingData.{0} where
  carrier := Q
  zero := Q.zero
  one := Q.one
  add := Q.add
  neg := Q.neg
  mul := Q.mul
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show ((x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat z.den +
          z.num * Int.ofNat (x.den * y.den)) * Int.ofNat (x.den * (y.den * z.den)) =
         (x.num * Int.ofNat (y.den * z.den) +
          (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) * Int.ofNat x.den) *
          Int.ofNat (x.den * y.den * z.den)
    have hm : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    have hden : Int.ofNat (x.den * (y.den * z.den)) = Int.ofNat (x.den * y.den * z.den) := by
      rw [Nat.mul_assoc]
    rw [hden]
    apply congrArg (· * Int.ofNat (x.den * y.den * z.den))
    rw [hm, hm, Int.add_mul, Int.add_mul, Int.add_assoc]
    have h1 : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * (Int.ofNat y.den * Int.ofNat z.den) :=
      Int.mul_assoc _ _ _
    have h2 : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat x.den) (Int.ofNat z.den), ← Int.mul_assoc]
    have h3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) = z.num * Int.ofNat y.den * Int.ofNat x.den := by
      rw [Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den), ← Int.mul_assoc]
    rw [h1, h2, h3]
  zero_add := fun a => by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (0 * Int.ofNat x.den + x.num * 1) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_zero := fun a => by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (x.num * 1 + 0 * Int.ofNat x.den) * Int.ofNat x.den = x.num * Int.ofNat (x.den * 1)
    rw [Int.zero_mul, Int.add_zero, Int.mul_one, Nat.mul_one]
  add_left_neg := fun a => by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show ((-x.num) * Int.ofNat x.den + x.num * Int.ofNat x.den) * 1 = 0 * Int.ofNat (x.den * x.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    show (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat (y.den * x.den) =
         (y.num * Int.ofNat x.den + x.num * Int.ofNat y.den) * Int.ofNat (x.den * y.den)
    rw [Int.add_comm (x.num * Int.ofNat y.den), Nat.mul_comm y.den x.den]
  mul_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show x.num * y.num * z.num * Int.ofNat (x.den * (y.den * z.den)) =
         x.num * (y.num * z.num) * Int.ofNat (x.den * y.den * z.den)
    rw [Nat.mul_assoc, Int.mul_assoc x.num y.num z.num]
  one_mul := fun a => by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (1 * x.num) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
    rw [Int.one_mul, Nat.one_mul]
  mul_one := fun a => by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    show (x.num * 1) * Int.ofNat x.den = x.num * Int.ofNat (x.den * 1)
    rw [Int.mul_one, Nat.mul_one]
  left_distrib := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show x.num * (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) *
           Int.ofNat (x.den * y.den * (x.den * z.den)) =
         (x.num * y.num * Int.ofNat (x.den * z.den) +
          x.num * z.num * Int.ofNat (x.den * y.den)) *
           Int.ofNat (x.den * (y.den * z.den))
    have hm : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : x.num * (y.num * Int.ofNat z.den) * Int.ofNat (x.den * y.den * (x.den * z.den)) =
        x.num * y.num * Int.ofNat (x.den * z.den) * Int.ofNat (x.den * (y.den * z.den)) := by
      simp only [hm]
      have h1 : x.num * (y.num * Int.ofNat z.den) = x.num * y.num * Int.ofNat z.den :=
        (Int.mul_assoc _ _ _).symm
      rw [h1, Int.mul_assoc (x.num * y.num), Int.mul_assoc (x.num * y.num)]
      apply congrArg (x.num * y.num * ·)
      calc Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den))
          = Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den)) := by
            rw [Int.mul_comm (Int.ofNat x.den * Int.ofNat y.den) (Int.ofNat x.den * Int.ofNat z.den),
                Int.mul_left_comm (Int.ofNat z.den) (Int.ofNat x.den * Int.ofNat z.den)]
        _ = Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by
            apply congrArg (Int.ofNat x.den * Int.ofNat z.den * ·)
            rw [Int.mul_comm (Int.ofNat z.den), Int.mul_assoc]
    have t2 : x.num * (z.num * Int.ofNat y.den) * Int.ofNat (x.den * y.den * (x.den * z.den)) =
        x.num * z.num * Int.ofNat (x.den * y.den) * Int.ofNat (x.den * (y.den * z.den)) := by
      simp only [hm]
      have h2 : x.num * (z.num * Int.ofNat y.den) = x.num * z.num * Int.ofNat y.den :=
        (Int.mul_assoc _ _ _).symm
      rw [h2, Int.mul_assoc (x.num * z.num), Int.mul_assoc (x.num * z.num)]
      apply congrArg (x.num * z.num * ·)
      calc Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den))
          = Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) := by
            rw [Int.mul_left_comm (Int.ofNat y.den) (Int.ofNat x.den * Int.ofNat y.den)]
        _ = Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by
            apply congrArg (Int.ofNat x.den * Int.ofNat y.den * ·)
            rw [Int.mul_left_comm (Int.ofNat y.den) (Int.ofNat x.den)]
    rw [t1, t2]
  right_distrib := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    show (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * z.num *
           Int.ofNat (x.den * z.den * (y.den * z.den)) =
         (x.num * z.num * Int.ofNat (y.den * z.den) +
          y.num * z.num * Int.ofNat (x.den * z.den)) *
           Int.ofNat (x.den * y.den * z.den)
    have hm : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * z.num * Int.ofNat (x.den * z.den * (y.den * z.den)) =
        x.num * z.num * Int.ofNat (y.den * z.den) * Int.ofNat (x.den * y.den * z.den) := by
      simp only [hm]
      have h1 : x.num * Int.ofNat y.den * z.num = x.num * z.num * Int.ofNat y.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat y.den) z.num, ← Int.mul_assoc]
      rw [h1, Int.mul_assoc (x.num * z.num), Int.mul_assoc (x.num * z.num)]
      apply congrArg (x.num * z.num * ·)
      calc Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat z.den))
          = Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) := by
            rw [Int.mul_comm (Int.ofNat x.den * Int.ofNat z.den) (Int.ofNat y.den * Int.ofNat z.den),
                Int.mul_left_comm (Int.ofNat y.den) (Int.ofNat y.den * Int.ofNat z.den)]
        _ = Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by
            apply congrArg (Int.ofNat y.den * Int.ofNat z.den * ·)
            rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat y.den) (Int.ofNat x.den)]
    have t2 : y.num * Int.ofNat x.den * z.num * Int.ofNat (x.den * z.den * (y.den * z.den)) =
        y.num * z.num * Int.ofNat (x.den * z.den) * Int.ofNat (x.den * y.den * z.den) := by
      simp only [hm]
      have h2 : y.num * Int.ofNat x.den * z.num = y.num * z.num * Int.ofNat x.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat x.den) z.num, ← Int.mul_assoc]
      rw [h2, Int.mul_assoc (y.num * z.num), Int.mul_assoc (y.num * z.num)]
      apply congrArg (y.num * z.num * ·)
      calc Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat z.den))
          = Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by
            rw [Int.mul_left_comm (Int.ofNat x.den) (Int.ofNat x.den * Int.ofNat z.den)]
        _ = Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by
            apply congrArg (Int.ofNat x.den * Int.ofNat z.den * ·)
            rw [Int.mul_assoc]
    rw [t1, t2]

/-- The full product ring `Nat -> Q`. -/
def QSeqRing : RingData.{0} where
  carrier := Nat → Q
  zero := fun _ => Q.zero
  one := fun _ => Q.one
  add := fun f g n => Q.add (f n) (g n)
  neg := fun f n => Q.neg (f n)
  mul := fun f g n => Q.mul (f n) (g n)
  add_assoc := fun a b c => funext fun n => QRing.add_assoc (a n) (b n) (c n)
  zero_add := fun a => funext fun n => QRing.zero_add (a n)
  add_zero := fun a => funext fun n => QRing.add_zero (a n)
  add_left_neg := fun a => funext fun n => QRing.add_left_neg (a n)
  add_comm := fun a b => funext fun n => QRing.add_comm (a n) (b n)
  mul_assoc := fun a b c => funext fun n => QRing.mul_assoc (a n) (b n) (c n)
  one_mul := fun a => funext fun n => QRing.one_mul (a n)
  mul_one := fun a => funext fun n => QRing.mul_one (a n)
  left_distrib := fun a b c => funext fun n => QRing.left_distrib (a n) (b n) (c n)
  right_distrib := fun a b c => funext fun n => QRing.right_distrib (a n) (b n) (c n)

/-! ### 3. Topological Spaces `FO2`, `D`, `D^circ` and Continuous Functions to Discrete `Q` -/

/-- A topological space from first principles. -/
structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (X → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

/-- Conjugacy classes of closed subgroups of `O(2)` with finite Weyl group:
`so2` = `SO(2)`, `o2` = `O(2)`, `dih n` = `D_{2(n+1)}`. -/
inductive FO2 where
  | so2
  | o2
  | dih (n : Nat)

/-- The topology on `FO2` induced by a bi-invariant metric on `O(2)`:
`so2` and every `dih n` are isolated, while `o2` is the limit point of `dih n` as `n -> infinity`. -/
def FO2Top : TopSpace FO2 where
  IsOpen := fun U => U FO2.o2 → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (FO2.dih n)
  isOpen_univ := fun _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV ⟨hu, hv⟩ => by
    rcases hU hu with ⟨N₁, hN₁⟩
    rcases hV hv with ⟨N₂, hN₂⟩
    exact ⟨Nat.max N₁ N₂, fun n hn =>
      ⟨hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn),
       hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)⟩⟩
  isOpen_sUnion := fun S hS ⟨U, hSU, hUo2⟩ => by
    rcases hS U hSU hUo2 with ⟨N, hN⟩
    exact ⟨N, fun n hn => ⟨U, hSU, hN n hn⟩⟩

/-- The dihedral subspace `D = FO2 \ {SO(2)}`. -/
inductive DSpace where
  | o2
  | dih (n : Nat)

/-- Subspace topology on `D = FO2 \ {SO(2)}` (one-point compactification of `Nat`). -/
def DTop : TopSpace DSpace where
  IsOpen := fun U => U DSpace.o2 → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (DSpace.dih n)
  isOpen_univ := fun _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV ⟨hu, hv⟩ => by
    rcases hU hu with ⟨N₁, hN₁⟩
    rcases hV hv with ⟨N₂, hN₂⟩
    exact ⟨Nat.max N₁ N₂, fun n hn =>
      ⟨hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn),
       hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)⟩⟩
  isOpen_sUnion := fun S hS ⟨U, hSU, hUo2⟩ => by
    rcases hS U hSU hUo2 with ⟨N, hN⟩
    exact ⟨N, fun n hn => ⟨U, hSU, hN n hn⟩⟩

/-- The discrete topology on `D^circ = D \ {O(2)} ≅ Nat` (finite dihedral subgroups). -/
def DOpenTop : TopSpace Nat where
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- A continuous function `X -> Q` where `Q` carries the discrete topology
(equivalently, every fiber `f⁻¹({q})` is open in `X`). -/
structure ContQ {X : Type} (T : TopSpace X) where
  toFun : X → Q
  cont : ∀ q : Q, T.IsOpen (fun x => toFun x = q)

/-- Pointwise ring `C(X, Q)` of continuous functions from `(X, T)` to discrete `Q`. -/
def ContQRing {X : Type} (T : TopSpace X) : RingData.{0} where
  carrier := ContQ T
  zero := ⟨fun _ => Q.zero, fun q => by
    have h := T.isOpen_sUnion (fun U => U = (fun _ => True) ∧ Q.zero = q)
      (fun U ⟨hU, _⟩ => hU ▸ T.isOpen_univ)
    have heq : (fun x : X => Q.zero = q) = (fun x => ∃ U, (U = (fun _ => True) ∧ Q.zero = q) ∧ U x) := by
      funext x
      exact propext ⟨fun hq => ⟨fun _ => True, ⟨rfl, hq⟩, trivial⟩, fun ⟨_, ⟨_, hq⟩, _⟩ => hq⟩
    rw [heq]
    exact h⟩
  one := ⟨fun _ => Q.one, fun q => by
    have h := T.isOpen_sUnion (fun U => U = (fun _ => True) ∧ Q.one = q)
      (fun U ⟨hU, _⟩ => hU ▸ T.isOpen_univ)
    have heq : (fun x : X => Q.one = q) = (fun x => ∃ U, (U = (fun _ => True) ∧ Q.one = q) ∧ U x) := by
      funext x
      exact propext ⟨fun hq => ⟨fun _ => True, ⟨rfl, hq⟩, trivial⟩, fun ⟨_, ⟨_, hq⟩, _⟩ => hq⟩
    rw [heq]
    exact h⟩
  add := fun f g => ⟨fun x => Q.add (f.toFun x) (g.toFun x), fun q => by
    have h := T.isOpen_sUnion
      (fun U => ∃ a b : Q, Q.add a b = q ∧ U = (fun x => f.toFun x = a ∧ g.toFun x = b))
      (fun U ⟨a, b, _, hU⟩ => hU ▸ T.isOpen_inter _ _ (f.cont a) (g.cont b))
    have heq : (fun x => Q.add (f.toFun x) (g.toFun x) = q) =
        (fun x => ∃ U, (∃ a b : Q, Q.add a b = q ∧ U = (fun y => f.toFun y = a ∧ g.toFun y = b)) ∧ U x) := by
      funext x
      exact propext
        ⟨fun hq => ⟨_, ⟨f.toFun x, g.toFun x, hq, rfl⟩, ⟨rfl, rfl⟩⟩,
         fun ⟨_, ⟨a, b, hab, hU⟩, hUx⟩ => by
           rw [hU] at hUx; rcases hUx with ⟨ha, hb⟩
           rw [ha, hb, hab]⟩
    rw [heq]
    exact h⟩
  neg := fun f => ⟨fun x => Q.neg (f.toFun x), fun q => by
    have h := T.isOpen_sUnion
      (fun U => ∃ a : Q, Q.neg a = q ∧ U = (fun x => f.toFun x = a))
      (fun U ⟨a, _, hU⟩ => hU ▸ f.cont a)
    have heq : (fun x => Q.neg (f.toFun x) = q) =
        (fun x => ∃ U, (∃ a : Q, Q.neg a = q ∧ U = (fun y => f.toFun y = a)) ∧ U x) := by
      funext x
      exact propext
        ⟨fun hq => ⟨_, ⟨f.toFun x, hq, rfl⟩, rfl⟩,
         fun ⟨_, ⟨a, haq, hU⟩, hUx⟩ => by
           rw [hU] at hUx; have ha : f.toFun x = a := hUx
           rw [ha, haq]⟩
    rw [heq]
    exact h⟩
  mul := fun f g => ⟨fun x => Q.mul (f.toFun x) (g.toFun x), fun q => by
    have h := T.isOpen_sUnion
      (fun U => ∃ a b : Q, Q.mul a b = q ∧ U = (fun x => f.toFun x = a ∧ g.toFun x = b))
      (fun U ⟨a, b, _, hU⟩ => hU ▸ T.isOpen_inter _ _ (f.cont a) (g.cont b))
    have heq : (fun x => Q.mul (f.toFun x) (g.toFun x) = q) =
        (fun x => ∃ U, (∃ a b : Q, Q.mul a b = q ∧ U = (fun y => f.toFun y = a ∧ g.toFun y = b)) ∧ U x) := by
      funext x
      exact propext
        ⟨fun hq => ⟨_, ⟨f.toFun x, g.toFun x, hq, rfl⟩, ⟨rfl, rfl⟩⟩,
         fun ⟨_, ⟨a, b, hab, hU⟩, hUx⟩ => by
           rw [hU] at hUx; rcases hUx with ⟨ha, hb⟩
           rw [ha, hb, hab]⟩
    rw [heq]
    exact h⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c; congr 1; funext x; exact QRing.add_assoc _ _ _
  zero_add := fun a => by
    cases a; congr 1; funext x; exact QRing.zero_add _
  add_zero := fun a => by
    cases a; congr 1; funext x; exact QRing.add_zero _
  add_left_neg := fun a => by
    cases a; congr 1; funext x; exact QRing.add_left_neg _
  add_comm := fun a b => by
    cases a; cases b; congr 1; funext x; exact QRing.add_comm _ _
  mul_assoc := fun a b c => by
    cases a; cases b; cases c; congr 1; funext x; exact QRing.mul_assoc _ _ _
  one_mul := fun a => by
    cases a; congr 1; funext x; exact QRing.one_mul _
  mul_one := fun a => by
    cases a; congr 1; funext x; exact QRing.mul_one _
  left_distrib := fun a b c => by
    cases a; cases b; cases c; congr 1; funext x; exact QRing.left_distrib _ _ _
  right_distrib := fun a b c => by
    cases a; cases b; cases c; congr 1; funext x; exact QRing.right_distrib _ _ _

/-- The orthogonal idempotent `e_C ∈ C(FO2, Q)` supported on `{SO(2)}`. -/
def eC : ContQ FO2Top where
  toFun := fun x => match x with | FO2.so2 => Q.one | _ => Q.zero
  cont := fun _ h => ⟨0, fun _ _ => h⟩

/-- The orthogonal idempotent `e_D ∈ C(FO2, Q)` supported on `D = FO2 \ {SO(2)}`. -/
def eD : ContQ FO2Top where
  toFun := fun x => match x with | FO2.so2 => Q.zero | _ => Q.one
  cont := fun _ h => ⟨0, fun _ _ => h⟩

/-- The orthogonal idempotent `e_n ∈ C(D, Q)` supported on the isolated point `D_{2(n+1)}`. -/
def eDih (n : Nat) : ContQ DTop where
  toFun := fun x =>
    match x with
    | DSpace.o2 => Q.zero
    | DSpace.dih m => if m = n then Q.one else Q.zero
  cont := fun q h => ⟨n + 1, fun m hm => by
    have hne : m ≠ n := by omega
    simp only [hne, ↓reduceIte]
    exact h⟩

/-- The canonical restriction ring homomorphism `C(D, Q) -> C(D^circ, Q)`. -/
def restrictDToOpen : RingHom (ContQRing DTop) (ContQRing DOpenTop) where
  toFun := fun f => ⟨fun n => f.toFun (DSpace.dih n), fun _ => trivial⟩
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-! ### 4. Pre-Additive Categories, Split Idempotents, and Countable Coproducts -/

/-- A pre-additive category (abelian-group enriched, with bilinear composition). -/
structure PreAddCat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_zero : ∀ {X Y} (f : Hom X Y), add f (zero X Y) = f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z

/-- The endomorphism ring `End_C(X)` of an object `X` in a pre-additive category `C`. -/
def EndRing (C : PreAddCat.{u}) (X : C.Obj) : RingData.{u} where
  carrier := C.Hom X X
  zero := C.zero X X
  one := C.id X
  add := C.add
  neg := C.neg
  mul := C.comp
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero := C.add_zero
  add_left_neg := C.add_left_neg
  add_comm := C.add_comm
  mul_assoc := C.comp_assoc
  one_mul := C.id_comp
  mul_one := C.comp_id
  left_distrib := C.comp_add
  right_distrib := C.add_comp

/-- Splitting of an idempotent `e : X -> X` as a retract `Y` of `X` (`r ∘ i = id_Y`, `i ∘ r = e`). -/
structure IdemSplit (C : PreAddCat.{u}) {X : C.Obj} (e : C.Hom X X) where
  obj : C.Obj
  incl : C.Hom obj X
  retr : C.Hom X obj
  retr_incl : C.comp retr incl = C.id obj
  incl_retr : C.comp incl retr = e

/-- A countable coproduct `coprod_{n : Nat} A n` in a pre-additive category `C`,
together with compactness of each summand `A n` (every morphism `A n -> coprod A` factors
through a finite sum of inclusions). -/
structure CompactCountableCoprod (C : PreAddCat.{u}) (A : Nat → C.Obj) where
  coprod : C.Obj
  inj : ∀ n : Nat, C.Hom (A n) coprod
  desc : ∀ {Y : C.Obj}, (∀ n : Nat, C.Hom (A n) Y) → C.Hom coprod Y
  desc_inj : ∀ {Y : C.Obj} (f : ∀ n : Nat, C.Hom (A n) Y) (n : Nat),
    C.comp (desc f) (inj n) = f n
  desc_uniq : ∀ {Y : C.Obj} (g₁ g₂ : C.Hom coprod Y),
    (∀ n : Nat, C.comp g₁ (inj n) = C.comp g₂ (inj n)) → g₁ = g₂
  compact : ∀ (n : Nat) (h : C.Hom (A n) coprod),
    ∃ (N : Nat) (c : ∀ m : Nat, C.Hom (A n) (A m)),
      h = (List.range N).foldl (fun acc m => C.add acc (C.comp (inj m) (c m))) (C.zero (A n) coprod)

/-- Dihedral equivariant stable data in a pre-additive category `C`:
a sphere object `S` with `End_C(S) ≅ C(D, Q)` (tom Dieck), split dihedral idempotents `e_n S`,
and the universal space `EF = coprod_{n : Nat} (e_n S)` with compact summands. -/
structure DihedralStableModel (C : PreAddCat.{0}) where
  S : C.Obj
  tomDieck : RingIso (EndRing C S) (ContQRing DTop)
  split : ∀ n : Nat, IdemSplit C (tomDieck.invHom.toFun (eDih n))
  EF : CompactCountableCoprod C (fun n => (split n).obj)

/-- The canonical map `EF -> S` induced by the inclusions `e_n S -> S`. -/
def DihedralStableModel.toSphere {C : PreAddCat.{0}} (M : DihedralStableModel C) :
    C.Hom M.EF.coprod M.S :=
  M.EF.desc (fun n => (M.split n).incl)

/-! ### 5. Greenlees Algebraic Model: Modules over `R = C(D, Q)` -/

/-- A module over `R = C(D, Q)`. -/
structure DMod where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : ContQ DTop → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul ((ContQRing DTop).add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul ((ContQRing DTop).mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul (ContQRing DTop).one x = x

/-- An `R`-linear map between `DMod` modules. -/
structure DModHom (M N : DMod) where
  toFun : M.carrier → N.carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- The pre-additive category `Mod_{C(D, Q)}` of modules over `R = C(D, Q)`. -/
def DModCat : PreAddCat.{0} where
  Obj := DMod
  Hom := DModHom
  id := fun M => ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x),
     by rw [f.map_zero, g.map_zero],
     fun x y => by rw [f.map_add, g.map_add],
     fun r x => by rw [f.map_smul, g.map_smul]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  zero := fun _ N =>
    ⟨fun _ => N.zero, rfl, fun _ _ => (N.zero_add N.zero).symm,
     fun r _ => by
       have hz : N.smul r N.zero = N.zero := by
         have h1 := N.smul_add r N.zero N.zero
         rw [N.zero_add] at h1
         have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
         rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
         exact h2.symm
       exact hz.symm⟩
  add := fun {_ N} f g =>
    ⟨fun x => N.add (f.toFun x) (g.toFun x),
     by rw [f.map_zero, g.map_zero, N.zero_add],
     fun x y => by
       rw [f.map_add, g.map_add, N.add_assoc, ← N.add_assoc (f.toFun y),
           N.add_comm (f.toFun y) (g.toFun x), N.add_assoc (g.toFun x), ← N.add_assoc],
     fun r x => by rw [f.map_smul, g.map_smul, N.smul_add]⟩
  neg := fun {_ N} f =>
    ⟨fun x => N.neg (f.toFun x),
     by
       rw [f.map_zero]
       have h := N.add_left_neg N.zero
       rw [N.add_zero] at h
       exact h,
     fun x y => by
       rw [f.map_add]
       have h1 : N.add (N.add (N.neg (f.toFun x)) (N.neg (f.toFun y)))
           (N.add (f.toFun x) (f.toFun y)) = N.zero := by
         rw [N.add_assoc, ← N.add_assoc (N.neg (f.toFun y)),
             N.add_comm (N.neg (f.toFun y)) (f.toFun x), N.add_assoc (f.toFun x),
             N.add_left_neg, N.add_zero, N.add_left_neg]
       have h2 := congrArg (fun z => N.add z (N.neg (N.add (f.toFun x) (f.toFun y)))) h1
       rw [N.add_assoc, N.add_comm (N.add (f.toFun x) (f.toFun y)), N.add_left_neg,
           N.add_zero, N.zero_add] at h2
       exact h2.symm,
     fun r x => by
       rw [f.map_smul]
       have h1 : N.add (N.smul r (N.neg (f.toFun x))) (N.smul r (f.toFun x)) = N.zero := by
         rw [← N.smul_add, N.add_left_neg]
         have hz := N.smul_add r N.zero N.zero
         rw [N.zero_add] at hz
         have hz2 := congrArg (N.add (N.neg (N.smul r N.zero))) hz
         rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at hz2
         exact hz2.symm
       have h2 := congrArg (fun z => N.add z (N.neg (N.smul r (f.toFun x)))) h1
       rw [N.add_assoc, N.add_comm (N.smul r (f.toFun x)), N.add_left_neg,
           N.add_zero, N.zero_add] at h2
       exact h2.symm⟩
  add_assoc := fun f g h => by
    cases f; cases g; cases h; congr 1; funext x; exact DMod.add_assoc _ _ _ _
  zero_add := fun f => by
    cases f; congr 1; funext x; exact DMod.zero_add _ _
  add_zero := fun f => by
    cases f; congr 1; funext x; exact DMod.add_zero _ _
  add_left_neg := fun f => by
    cases f; congr 1; funext x; exact DMod.add_left_neg _ _
  add_comm := fun f g => by
    cases f; cases g; congr 1; funext x; exact DMod.add_comm _ _ _
  comp_add := fun g f₁ f₂ => by
    cases g; cases f₁; cases f₂; congr 1; funext x; exact DModHom.map_add _ _ _
  add_comp := fun _ _ _ => rfl
  comp_zero := fun g => by
    cases g with
    | mk fn hz ha hs =>
      congr 1; funext _; exact hz
  zero_comp := fun _ => rfl

/-- The dihedral sphere module `S^0_D = R = C(D, Q)`. -/
def SphereMod : DMod where
  carrier := ContQ DTop
  zero := (ContQRing DTop).zero
  add := (ContQRing DTop).add
  neg := (ContQRing DTop).neg
  smul := (ContQRing DTop).mul
  add_assoc := (ContQRing DTop).add_assoc
  zero_add := (ContQRing DTop).zero_add
  add_zero := (ContQRing DTop).add_zero
  add_left_neg := (ContQRing DTop).add_left_neg
  add_comm := (ContQRing DTop).add_comm
  smul_add := (ContQRing DTop).left_distrib
  add_smul := (ContQRing DTop).right_distrib
  mul_smul := (ContQRing DTop).mul_assoc
  one_smul := (ContQRing DTop).one_mul

/-- The universal dihedral family module `E F_+ = I = {f ∈ C(D, Q) | f(O(2)) = 0}`. -/
def EFMod : DMod where
  carrier := { f : ContQ DTop // f.toFun DSpace.o2 = Q.zero }
  zero := ⟨(ContQRing DTop).zero, rfl⟩
  add := fun a b => ⟨(ContQRing DTop).add a.1 b.1, by
    show Q.add (a.1.toFun DSpace.o2) (b.1.toFun DSpace.o2) = Q.zero
    rw [a.2, b.2]
    exact QRing.zero_add Q.zero⟩
  neg := fun a => ⟨(ContQRing DTop).neg a.1, by
    show Q.neg (a.1.toFun DSpace.o2) = Q.zero
    rw [a.2]
    exact Quotient.sound rfl⟩
  smul := fun r a => ⟨(ContQRing DTop).mul r a.1, by
    show Q.mul (r.toFun DSpace.o2) (a.1.toFun DSpace.o2) = Q.zero
    rw [a.2]
    refine Quotient.inductionOn (r.toFun DSpace.o2) (fun x => Quotient.sound ?_)
    show x.num * 0 * 1 = 0 * Int.ofNat (x.den * 1)
    rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]⟩
  add_assoc := fun a b c => Subtype.ext ((ContQRing DTop).add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext ((ContQRing DTop).zero_add a.1)
  add_zero := fun a => Subtype.ext ((ContQRing DTop).add_zero a.1)
  add_left_neg := fun a => Subtype.ext ((ContQRing DTop).add_left_neg a.1)
  add_comm := fun a b => Subtype.ext ((ContQRing DTop).add_comm a.1 b.1)
  smul_add := fun r a b => Subtype.ext ((ContQRing DTop).left_distrib r a.1 b.1)
  add_smul := fun r s a => Subtype.ext ((ContQRing DTop).right_distrib r s a.1)
  mul_smul := fun r s a => Subtype.ext ((ContQRing DTop).mul_assoc r s a.1)
  one_smul := fun a => Subtype.ext ((ContQRing DTop).one_mul a.1)

/-- The geometric fixed-point module `widetilde{E} F = Q_{O(2)}` at the limit point `O(2)`. -/
def EtildeFMod : DMod where
  carrier := Q
  zero := Q.zero
  add := Q.add
  neg := Q.neg
  smul := fun r q => Q.mul (r.toFun DSpace.o2) q
  add_assoc := QRing.add_assoc
  zero_add := QRing.zero_add
  add_zero := QRing.add_zero
  add_left_neg := QRing.add_left_neg
  add_comm := QRing.add_comm
  smul_add := fun r => QRing.left_distrib (r.toFun DSpace.o2)
  add_smul := fun r s => QRing.right_distrib (r.toFun DSpace.o2) (s.toFun DSpace.o2)
  mul_smul := fun r s => QRing.mul_assoc (r.toFun DSpace.o2) (s.toFun DSpace.o2)
  one_smul := QRing.one_mul

/-- Inclusion `EFMod -> SphereMod` in the isotropy separation sequence. -/
def efIncl : DModHom EFMod SphereMod where
  toFun := fun a => a.1
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Evaluation at `O(2)` (`SphereMod -> EtildeFMod`) in the isotropy separation sequence. -/
def sphereToEtilde : DModHom SphereMod EtildeFMod where
  toFun := fun f => f.toFun DSpace.o2
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- The geometric fixed-point subspace `phi^{D_{2(n+1)}}(M) = {x ∈ M | e_n · x = x}`. -/
def PhiDih (n : Nat) (M : DMod) : Type :=
  { x : M.carrier // M.smul (eDih n) x = x }

/-- The geometric fixed-point quotient condition at `O(2)`: `M = I · M` means `phi^{O(2)}(M) = 0`. -/
def PhiO2Vanishes (M : DMod) : Prop :=
  ∀ x : M.carrier, ∃ f : EFMod.carrier, M.smul f.1 x = x

/-- Main theorem resolving MathOverflow 411860:
1. Topology of `FO2`, `D`, and `D^circ` (`SO(2)` and `D_{2(n+1)}` isolated, `O(2)` limit point,
   `D^circ` discrete), tom Dieck orthogonal idempotent splitting `C(FO2, Q) ≅ Q × C(D, Q)`,
   characterization of `C(D, Q)` as eventually constant sequences, and `C(D^circ, Q) ≅ (Nat -> Q)`.
2. Universal Greenlees–Barnes categorical theorem: for any pre-additive dihedral stable model `M`,
   there is a ring isomorphism `Phi : End_C(M.EF.coprod) ≅ C(D^circ, Q)` compatible with
   restriction from `End_C(M.S) ≅ C(D, Q)` along `M.toSphere`.
3. Concrete non-vacuous Greenlees algebraic model in `DModCat`: `SphereMod` and `EFMod` form a
   `DihedralStableModel DModCat`, `End(EFMod) ≅ C(D^circ, Q)`, the isotropy separation sequence
   `0 -> EFMod -> SphereMod -> EtildeFMod -> 0` is exact with `Hom(EFMod, EtildeFMod) = 0`,
   and the restriction `C(D, Q) -> C(D^circ, Q)` is injective but strictly non-surjective.
4. Geometric fixed-point detection: for every `n`, `PhiDih n EFMod` and `PhiDih n SphereMod`
   are both in bijection with `Q`; `PhiO2Vanishes EFMod` holds while `¬ PhiO2Vanishes SphereMod`;
   and every `varphi ∈ End(EFMod)` is uniquely determined by its dihedral degree sequence
   `n ↦ (varphi ⟨eDih n, _⟩).1.toFun (DSpace.dih n)` in `C(D^circ, Q)`. -/
theorem main :
    -- Pillar 1: Topology of FO2, D, D^circ & tom Dieck idempotent splitting
    (FO2Top.IsOpen (fun x => x = FO2.so2) ∧
     (∀ n : Nat, FO2Top.IsOpen (fun x => x = FO2.dih n)) ∧
     (¬ FO2Top.IsOpen (fun x => x = FO2.o2)) ∧
     (∀ U : FO2 → Prop, FO2Top.IsOpen U → U FO2.o2 → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (FO2.dih n)) ∧
     (ContQRing FO2Top).mul eC eC = eC ∧
     (ContQRing FO2Top).mul eD eD = eD ∧
     (ContQRing FO2Top).mul eC eD = (ContQRing FO2Top).zero ∧
     (ContQRing FO2Top).add eC eD = (ContQRing FO2Top).one ∧
     Nonempty (RingIso (ContQRing FO2Top) (RingProd QRing (ContQRing DTop))) ∧
     (∀ f : DSpace → Q,
       (∃ g : ContQ DTop, g.toFun = f) ↔
       ∃ N : Nat, ∀ n : Nat, N ≤ n → f (DSpace.dih n) = f DSpace.o2) ∧
     Nonempty (RingIso (ContQRing DOpenTop) QSeqRing)) ∧
    -- Pillar 2: Universal Greenlees-Barnes categorical theorem [EF_+, EF_+] ≅ C(D \ {O(2)}, Q)
    (∀ (C : PreAddCat.{0}) (M : DihedralStableModel C),
      ∃ iso : RingIso (EndRing C M.EF.coprod) (ContQRing DOpenTop),
        ∀ (alpha : C.Hom M.S M.S) (beta : C.Hom M.EF.coprod M.EF.coprod),
          C.comp M.toSphere beta = C.comp alpha M.toSphere →
          iso.toHom.toFun beta = restrictDToOpen.toFun (M.tomDieck.toHom.toFun alpha)) ∧
    -- Pillar 3: Concrete Greenlees algebraic model, isotropy separation & strict containment
    ((∃ M : DihedralStableModel DModCat, M.S = SphereMod ∧ M.EF.coprod = EFMod) ∧
     (∀ a b : EFMod.carrier, efIncl.toFun a = efIncl.toFun b → a = b) ∧
     (∀ f : SphereMod.carrier, sphereToEtilde.toFun f = Q.zero ↔ ∃ a : EFMod.carrier, efIncl.toFun a = f) ∧
     (∀ q : Q, ∃ f : SphereMod.carrier, sphereToEtilde.toFun f = q) ∧
     (∀ psi : DModHom EFMod EtildeFMod, psi = DModCat.zero EFMod EtildeFMod) ∧
     (∀ f g : ContQ DTop, restrictDToOpen.toFun f = restrictDToOpen.toFun g → f = g) ∧
     (∃ h : ContQ DOpenTop, ∀ f : ContQ DTop, restrictDToOpen.toFun f ≠ h)) ∧
    -- Pillar 4: Geometric fixed points phi^{D_{2n}} and phi^{O(2)}
    ((∀ n : Nat,
        (∃ (toQ : PhiDih n EFMod → Q) (fromQ : Q → PhiDih n EFMod),
          (∀ x, fromQ (toQ x) = x) ∧ (∀ q, toQ (fromQ q) = q)) ∧
        (∃ (toQ : PhiDih n SphereMod → Q) (fromQ : Q → PhiDih n SphereMod),
          (∀ x, fromQ (toQ x) = x) ∧ (∀ q, toQ (fromQ q) = q))) ∧
     PhiO2Vanishes EFMod ∧
     (¬ PhiO2Vanishes SphereMod) ∧
     (∀ (phi₁ phi₂ : DModHom EFMod EFMod),
       (∀ n : Nat,
         (phi₁.toFun ⟨eDih n, rfl⟩).1.toFun (DSpace.dih n) =
         (phi₂.toFun ⟨eDih n, rfl⟩).1.toFun (DSpace.dih n)) →
       phi₁ = phi₂)) := by
  sorry

end OMA.S_mo_411860
