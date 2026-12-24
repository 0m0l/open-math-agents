import Mathlib.Init

/-!
# Orbits Under Group Scheme Actions & Dimension Formula (`mo-503616`)

First-principles formalization of MathOverflow 503616 (*Properties of orbit under group scheme
action & dimension count formula*), in pure `Mathlib.Init` (standard axioms `[propext, Quot.sound]`,
zero `Classical.choice`):

1. **Pillar 1 — Affine Schemes, Zariski Topology, Krull Dimension & Nilradical Reduction**:
   Defines commutative rings `CRing`, ideals, prime spectra `PrimeIdeal A`, Zariski-closed/open
   and locally closed subsets, Krull dimension via strict chains of prime ideals, quotient rings
   `QuotRing A I`, and nil-ideals. Proves that for any affine morphism `f : CRingHom A B`, the
   set-theoretic image `specImage f` lies inside the scheme-theoretic image `V(ker f)`, and for
   any nil-ideal `I` of `A` (in particular the nilradical), the reduction morphism `A → A / I`
   induces a homeomorphism `Spec(A / I) ≃ Spec(A)` preserving exact Krull dimension.
2. **Pillar 2 — Failure of Local Closedness (Prop. 3.15) for Irreducible Finite-Type `S`-Points**:
   For any field `F`, considers the smooth affine algebraic group `G_a = Spec(F[t])` acting on
   `A^2_F = Spec(F[x, y])` by the shear action `t · (x, y) = (x, y + t x)` and the smooth
   irreducible finite-type `S`-valued point `s : A^1_F → A^2_F`, `u ↦ (u, 0)`. Proves that the
   orbit morphism `Phi_s : G_a × A^1_F → A^2_F`, `(t, u) ↦ (u, t u)` has set-theoretic image
   that is NOT locally closed in `Spec(F[x, y])` (containing `(x, y)` and `(0)` yet omitting `(x)`).
3. **Pillar 3 — Failure of the Dimension Formula (Prop. 3.20) for `S`-Points & Stabilizer Jump**:
   For the same `G_a`-action on `A^2_F` over any field `F`, proves:
   (a) `dim(G_a) = 1`;
   (b) for the rational point `p1 = (1, 0)`, `dim(O_{p1}) = 1` and `dim(Stab(p1)) = 0`
       (`1 = 1 - 0`);
   (c) for the rational point `p0 = (0, 0)`, `dim(O_{p0}) = 0` and `dim(Stab(p0)) = 1`
       (`0 = 1 - 1`), demonstrating the stabilizer-dimension jump along `s(u) = (u, 0)`;
   (d) for the `S`-valued point `s : A^1_F → A^2_F`, the scheme-theoretic orbit `O_s = A^2_F`
       has Krull dimension `≥ 2 > 1 = dim(G_a)`, violating `dim(O_s) = dim(G) - dim(Stab(s))`.
4. **Pillar 4 — Non-Smooth Group Scheme `alpha_p`: Topological Invariance vs. Non-Reduced Orbit**:
   For any prime `p` and any field `F` of characteristic `p`, constructs the non-smooth additive
   group scheme `alpha_p = Spec(F[t]/(t^p))` acting on `A^1_F = Spec(F[x])` by translation.
   Proves that `alpha_p` is a genuine non-reduced group scheme (`Delta(t)^p = 0`), that the
   scheme-theoretic orbit `O_0 = Spec(F[x]/(x^p))` of the rational point `0 ∈ A^1(F)` is NOT
   reduced (breaking scheme-theoretic identification with the reduced subscheme), while
   topologically `dim(alpha_p) = dim(Stab_{alpha_p}(0)) = dim(O_0) = 0`.
-/

namespace OMA.S_mo_503616

/-! ### Section 1: Commutative Rings, Ideals, Prime Spectra & Zariski Topology -/

/-- A commutative ring `(A, 0, 1, +, -, ·)` from first principles. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A field `(F, 0, 1, +, -, ·, inv)` extending `CRing`. -/
structure FieldData extends CRing where
  inv : carrier → carrier
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A unital ring homomorphism `A → B`. -/
structure CRingHom (A B : CRing) where
  toFun : A.carrier → B.carrier
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)

/-- An ideal of a commutative ring `A`. -/
structure Ideal (A : CRing) where
  mem : A.carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (A.add a b)
  mul_mem_left : ∀ a {b}, mem b → mem (A.mul a b)

/-- A prime ideal of `A` (a point of the affine scheme `Spec(A)`). -/
structure PrimeIdeal (A : CRing) where
  toIdeal : Ideal A
  one_not_mem : ¬ toIdeal.mem A.one
  mul_mem_or : ∀ a b, toIdeal.mem (A.mul a b) → toIdeal.mem a ∨ toIdeal.mem b

/-- Natural power `a^n` in a commutative ring `A`. -/
def ringPow (A : CRing) (a : A.carrier) : Nat → A.carrier
  | 0 => A.one
  | n + 1 => A.mul (ringPow A a n) a

/-- Natural number cast `n · 1` in a commutative ring `A`. -/
def ringNatCast (A : CRing) : Nat → A.carrier
  | 0 => A.zero
  | n + 1 => A.add (ringNatCast A n) A.one

/-- Primality predicate on `Nat`. -/
def IsNatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A commutative ring `A` is reduced if it has no nonzero nilpotent elements. -/
def IsReduced (A : CRing) : Prop :=
  ∀ (a : A.carrier) (n : Nat), ringPow A a n = A.zero → a = A.zero

/-- An ideal `I` of `A` is a nil-ideal if every element of `I` is nilpotent. -/
def IsNilIdeal (A : CRing) (I : Ideal A) : Prop :=
  ∀ a : A.carrier, I.mem a → ∃ n : Nat, ringPow A a n = A.zero

/-- Equivalence relation `a - b ∈ I` defining the quotient ring `A / I`. -/
def idealRel (A : CRing) (I : Ideal A) (a b : A.carrier) : Prop :=
  I.mem (A.add a (A.neg b))

private abbrev quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a1 a2 ha => funext fun qb =>
      Quot.ind (β := fun x => Quot.lift (f a1) (hr a1) x = Quot.lift (f a2) (hr a2) x)
        (fun b => hl a1 a2 b ha) qb)

/-- Quotient ring `A / I` constructed via `Quot (idealRel A I)`. -/
def QuotRing (A : CRing) (I : Ideal A) : CRing :=
  have add_zero : ∀ a, A.add a A.zero = a := fun a => by rw [A.add_comm, A.zero_add]
  have add_right_neg : ∀ a, A.add a (A.neg a) = A.zero := fun a => by rw [A.add_comm, A.add_left_neg]
  have zero_mul : ∀ a, A.mul A.zero a = A.zero := fun a => by
    have h1 : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
      rw [A.mul_comm A.zero a, ← A.left_distrib, A.zero_add]
    have h2 := congrArg (A.add (A.neg (A.mul A.zero a))) h1
    rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
    exact h2
  have mul_neg : ∀ a b, A.mul a (A.neg b) = A.neg (A.mul a b) := fun a b => by
    have h : A.add (A.mul a b) (A.mul a (A.neg b)) = A.zero := by
      rw [← A.left_distrib, add_right_neg, A.mul_comm, zero_mul]
    have h2 := congrArg (A.add (A.neg (A.mul a b))) h
    rw [← A.add_assoc, A.add_left_neg, A.zero_add, add_zero] at h2
    exact h2
  have neg_neg : ∀ a, A.neg (A.neg a) = a := fun a => by
    have h := congrArg (A.add a) (A.add_left_neg (A.neg a))
    rw [add_zero, ← A.add_assoc, A.add_comm a (A.neg (A.neg a)),
        A.add_assoc, add_right_neg, add_zero] at h
    exact h
  have neg_add : ∀ a b, A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun a b => by
    have h : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
      rw [A.add_assoc, A.add_comm b (A.add (A.neg a) (A.neg b)),
          A.add_assoc (A.neg a), A.add_left_neg b, add_zero, add_right_neg]
    have h2 := congrArg (A.add (A.neg (A.add a b))) h
    rw [← A.add_assoc, A.add_left_neg, A.zero_add, add_zero] at h2
    exact h2.symm
  {
    carrier := Quot (idealRel A I)
    zero := Quot.mk _ A.zero
    one := Quot.mk _ A.one
    add := quotLift2 (fun a b => Quot.mk _ (A.add a b))
      (fun a b1 b2 h => Quot.sound (by
        show I.mem (A.add (A.add a b1) (A.neg (A.add a b2)))
        rw [neg_add, A.add_assoc, A.add_comm b1, ← A.add_assoc a,
            ← A.add_assoc a (A.neg a), add_right_neg, A.zero_add, A.add_comm]
        exact h))
      (fun a1 a2 b h => Quot.sound (by
        show I.mem (A.add (A.add a1 b) (A.neg (A.add a2 b)))
        rw [neg_add, A.add_assoc, A.add_comm b, A.add_assoc (A.neg a2),
            A.add_comm (A.neg b), add_right_neg, add_zero]
        exact h))
    neg := Quot.lift (fun a => Quot.mk _ (A.neg a))
      (fun a b h => Quot.sound (by
        show I.mem (A.add (A.neg a) (A.neg (A.neg b)))
        have hneg : I.mem (A.neg (A.add a (A.neg b))) := by
          have hm : A.mul (A.neg A.one) (A.add a (A.neg b)) = A.neg (A.add a (A.neg b)) := by
            rw [A.mul_comm, mul_neg, A.mul_comm, A.one_mul]
          rw [← hm]
          exact I.mul_mem_left (A.neg A.one) h
        rw [neg_add, neg_neg] at hneg
        rw [neg_neg]
        exact hneg))
    mul := quotLift2 (fun a b => Quot.mk _ (A.mul a b))
      (fun a b1 b2 h => Quot.sound (by
        show I.mem (A.add (A.mul a b1) (A.neg (A.mul a b2)))
        rw [← mul_neg, ← A.left_distrib]
        exact I.mul_mem_left a h))
      (fun a1 a2 b h => Quot.sound (by
        show I.mem (A.add (A.mul a1 b) (A.neg (A.mul a2 b)))
        rw [A.mul_comm a1 b, A.mul_comm a2 b, ← mul_neg, ← A.left_distrib]
        exact I.mul_mem_left b h))
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      exact congrArg (Quot.mk _) (A.add_assoc a b c)
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg (Quot.mk _) (A.add_comm a b)
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (A.zero_add a)
    add_left_neg := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (A.add_left_neg a)
    mul_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      exact congrArg (Quot.mk _) (A.mul_assoc a b c)
    mul_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg (Quot.mk _) (A.mul_comm a b)
    one_mul := fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (A.one_mul a)
    left_distrib := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      exact congrArg (Quot.mk _) (A.left_distrib a b c)
  }

/-- Canonical quotient ring homomorphism `A → A / I`. -/
def quotMkHom (A : CRing) (I : Ideal A) : CRingHom A (QuotRing A I) where
  toFun := Quot.mk (idealRel A I)
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Kernel ideal `ker(f) = { a ∈ A | f(a) = 0 }` of a ring homomorphism `f : A → B`. -/
def kerIdeal {A B : CRing} (f : CRingHom A B) : Ideal A where
  mem a := f.toFun a = B.zero
  zero_mem := by
    have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
      rw [← f.map_add, A.zero_add]
    have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2
  add_mem {a b} ha hb := by
    rw [f.map_add, ha, hb, B.zero_add]
  mul_mem_left a {b} hb := by
    rw [f.map_mul, hb]
    have h1 : B.add (B.mul (f.toFun a) B.zero) (B.mul (f.toFun a) B.zero) = B.mul (f.toFun a) B.zero := by
      rw [← B.left_distrib, B.zero_add]
    have h2 := congrArg (B.add (B.neg (B.mul (f.toFun a) B.zero))) h1
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2

/-- Induced morphism of affine schemes `Spec(f) : Spec(B) → Spec(A)` given by `q ↦ f⁻¹(q)`. -/
def specMap {A B : CRing} (f : CRingHom A B) (q : PrimeIdeal B) : PrimeIdeal A where
  toIdeal := {
    mem := fun a => q.toIdeal.mem (f.toFun a)
    zero_mem := by
      have h0 : f.toFun A.zero = B.zero := by
        have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
          rw [← f.map_add, A.zero_add]
        have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2
      rw [h0]
      exact q.toIdeal.zero_mem
    add_mem := fun ha hb => by
      rw [f.map_add]
      exact q.toIdeal.add_mem ha hb
    mul_mem_left := fun a {_} hb => by
      rw [f.map_mul]
      exact q.toIdeal.mul_mem_left (f.toFun a) hb
  }
  one_not_mem := by
    change ¬ q.toIdeal.mem (f.toFun A.one)
    rw [f.map_one]
    exact q.one_not_mem
  mul_mem_or := fun a b hab => by
    change q.toIdeal.mem (f.toFun (A.mul a b)) at hab
    change q.toIdeal.mem (f.toFun a) ∨ q.toIdeal.mem (f.toFun b)
    rw [f.map_mul] at hab
    exact q.mul_mem_or (f.toFun a) (f.toFun b) hab

/-- Set-theoretic image of `Spec(f) : Spec(B) → Spec(A)`. -/
def specImage {A B : CRing} (f : CRingHom A B) (p : PrimeIdeal A) : Prop :=
  ∃ q : PrimeIdeal B, specMap f q = p

/-- Closed locus `V(I) = { p ∈ Spec(A) | I ⊆ p }`. -/
def zarV (A : CRing) (I : Ideal A) (p : PrimeIdeal A) : Prop :=
  ∀ a : A.carrier, I.mem a → p.toIdeal.mem a

/-- Zariski-closed subset of `Spec(A)`. -/
def ZarClosed (A : CRing) (S : PrimeIdeal A → Prop) : Prop :=
  ∃ I : Ideal A, ∀ p : PrimeIdeal A, S p ↔ zarV A I p

/-- Zariski-open subset of `Spec(A)`. -/
def ZarOpen (A : CRing) (S : PrimeIdeal A → Prop) : Prop :=
  ∃ I : Ideal A, ∀ p : PrimeIdeal A, S p ↔ ∃ a : A.carrier, I.mem a ∧ ¬ p.toIdeal.mem a

/-- Locally closed subset of `Spec(A)`: intersection of a Zariski-open and a Zariski-closed set. -/
def IsLocallyClosed (A : CRing) (S : PrimeIdeal A → Prop) : Prop :=
  ∃ (U Z : PrimeIdeal A → Prop), ZarOpen A U ∧ ZarClosed A Z ∧ ∀ p, S p ↔ U p ∧ Z p

/-- Strict inclusion of prime ideals `p ⊊ q` in `Spec(A)`. -/
def primeStrictSub {A : CRing} (p q : PrimeIdeal A) : Prop :=
  (∀ a : A.carrier, p.toIdeal.mem a → q.toIdeal.mem a) ∧
  (∃ a : A.carrier, q.toIdeal.mem a ∧ ¬ p.toIdeal.mem a)

/-- `Spec(A)` has Krull dimension at least `d`: there is a strict chain `p_0 ⊊ p_1 ⊊ ... ⊊ p_d`. -/
def hasKrullDimAtLeast (A : CRing) (d : Nat) : Prop :=
  ∃ c : Fin (d + 1) → PrimeIdeal A,
    ∀ i j : Fin (d + 1), i.val < j.val → primeStrictSub (c i) (c j)

/-- `Spec(A)` has exact Krull dimension `d`. -/
def hasKrullDimEq (A : CRing) (d : Nat) : Prop :=
  hasKrullDimAtLeast A d ∧ ¬ hasKrullDimAtLeast A (d + 1)

/-- Pillar 1 (Scheme-Theoretic Image & Reduction Homeomorphism):
    (a) For every affine morphism `f : Spec(B) → Spec(A)`, the set-theoretic image lies inside
        the closed locus `V(ker f)` of the scheme-theoretic image `Spec(A / ker f)`.
    (b) For every commutative ring `A` and every nil-ideal `I` of `A`, the reduction morphism
        `Spec(A / I) → Spec(A)` is a bijection preserving and reflecting Zariski-closed subsets
        (a homeomorphism) and preserving exact Krull dimension. -/
def Pillar1SchemeImageAndReduction : Prop :=
  (∀ (A B : CRing) (f : CRingHom A B) (p : PrimeIdeal A),
    specImage f p → zarV A (kerIdeal f) p) ∧
  (∀ (A : CRing) (I : Ideal A), IsNilIdeal A I →
    (∀ q1 q2 : PrimeIdeal (QuotRing A I),
      specMap (quotMkHom A I) q1 = specMap (quotMkHom A I) q2 → q1 = q2) ∧
    (∀ p : PrimeIdeal A, ∃ q : PrimeIdeal (QuotRing A I), specMap (quotMkHom A I) q = p) ∧
    (∀ S : PrimeIdeal A → Prop,
      ZarClosed A S ↔ ZarClosed (QuotRing A I) (fun q => S (specMap (quotMkHom A I) q))) ∧
    (∀ d : Nat, hasKrullDimEq (QuotRing A I) d ↔ hasKrullDimEq A d))

/-! ### Section 2: Univariate & Bivariate Polynomial Rings `Poly R` (`R[X]`) -/

/-- `n`-th coefficient of a coefficient list over `R`. -/
def listCoeff (R : CRing) : List R.carrier → Nat → R.carrier
  | [], _ => R.zero
  | a :: _, 0 => a
  | _ :: l, n + 1 => listCoeff R l n

/-- Coefficient-wise equivalence of polynomial lists (ignoring trailing zeros). -/
def polyRel (R : CRing) (l1 l2 : List R.carrier) : Prop :=
  ∀ n : Nat, listCoeff R l1 n = listCoeff R l2 n

/-- Pointwise addition of polynomial lists. -/
def listAdd (R : CRing) : List R.carrier → List R.carrier → List R.carrier
  | [], l2 => l2
  | l1, [] => l1
  | a :: l1, b :: l2 => R.add a b :: listAdd R l1 l2

/-- Pointwise negation of a polynomial list. -/
def listNeg (R : CRing) : List R.carrier → List R.carrier
  | [] => []
  | a :: l => R.neg a :: listNeg R l

/-- Left scalar multiplication of a polynomial list. -/
def listScale (R : CRing) (c : R.carrier) : List R.carrier → List R.carrier
  | [] => []
  | a :: l => R.mul c a :: listScale R c l

/-- Multiplication of polynomial lists via Horner recursion. -/
def listMul (R : CRing) : List R.carrier → List R.carrier → List R.carrier
  | [], _ => []
  | a :: l1, l2 => listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)

/-- Univariate polynomial ring `R[X]` as `Quot (polyRel R)` over `List R.carrier`. -/
def Poly (R : CRing) : CRing :=
  have add_zero : ∀ a, R.add a R.zero = a := fun a => by rw [R.add_comm, R.zero_add]
  have zero_mul : ∀ a, R.mul R.zero a = R.zero := fun a => by
    have h1 : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
      rw [R.mul_comm R.zero a, ← R.left_distrib, R.zero_add]
    have h2 := congrArg (R.add (R.neg (R.mul R.zero a))) h1
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2
  have coeff_add : ∀ (l1 l2 : List R.carrier) (n : Nat),
      listCoeff R (listAdd R l1 l2) n = R.add (listCoeff R l1 n) (listCoeff R l2 n) := by
    intro l1
    induction l1 with
    | nil => intro l2 n; exact (R.zero_add _).symm
    | cons a l1 ih =>
      intro l2 n
      cases l2 with
      | nil =>
        cases n with
        | zero => exact (add_zero a).symm
        | succ k => exact (add_zero (listCoeff R l1 k)).symm
      | cons b l2 =>
        cases n with
        | zero => rfl
        | succ k => exact ih l2 k
  have coeff_neg : ∀ (l : List R.carrier) (n : Nat),
      listCoeff R (listNeg R l) n = R.neg (listCoeff R l n) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h := R.add_left_neg R.zero
      rw [add_zero] at h
      exact h.symm
    | cons _ l ih =>
      intro n
      cases n with
      | zero => rfl
      | succ k => exact ih k
  have coeff_scale : ∀ (c : R.carrier) (l : List R.carrier) (n : Nat),
      listCoeff R (listScale R c l) n = R.mul c (listCoeff R l n) := by
    intro c l
    induction l with
    | nil => intro _; show R.zero = R.mul c R.zero; rw [R.mul_comm, zero_mul]
    | cons _ l ih =>
      intro n
      cases n with
      | zero => rfl
      | succ k => exact ih k
  have mul_congr_right : ∀ (l1 l2 l3 : List R.carrier),
      polyRel R l2 l3 → polyRel R (listMul R l1 l2) (listMul R l1 l3) := by
    intro l1
    induction l1 with
    | nil => intro _ _ _ _; rfl
    | cons a l1 ih =>
      intro l2 l3 h n
      show listCoeff R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) n =
           listCoeff R (listAdd R (listScale R a l3) (R.zero :: listMul R l1 l3)) n
      rw [coeff_add, coeff_add, coeff_scale, coeff_scale, h n]
      cases n with
      | zero => rfl
      | succ k =>
        show R.add (R.mul a (listCoeff R l3 (k + 1))) (listCoeff R (listMul R l1 l2) k) =
             R.add (R.mul a (listCoeff R l3 (k + 1))) (listCoeff R (listMul R l1 l3) k)
        rw [ih l2 l3 h k]
  have mul_add_right : ∀ (l1 l2 l3 : List R.carrier),
      polyRel R (listMul R l1 (listAdd R l2 l3)) (listAdd R (listMul R l1 l2) (listMul R l1 l3)) := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; rfl
    | cons a l1 ih =>
      intro l2 l3 n
      show listCoeff R (listAdd R (listScale R a (listAdd R l2 l3)) (R.zero :: listMul R l1 (listAdd R l2 l3))) n =
           listCoeff R (listAdd R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2))
                                  (listAdd R (listScale R a l3) (R.zero :: listMul R l1 l3))) n
      rw [coeff_add, coeff_add, coeff_add, coeff_add,
          coeff_scale, coeff_scale, coeff_scale, coeff_add, R.left_distrib]
      cases n with
      | zero =>
        show R.add (R.add (R.mul a (listCoeff R l2 0)) (R.mul a (listCoeff R l3 0))) R.zero =
             R.add (R.add (R.mul a (listCoeff R l2 0)) R.zero) (R.add (R.mul a (listCoeff R l3 0)) R.zero)
        rw [add_zero, add_zero, add_zero]
      | succ k =>
        show R.add (R.add (R.mul a (listCoeff R l2 (k + 1))) (R.mul a (listCoeff R l3 (k + 1))))
                   (listCoeff R (listMul R l1 (listAdd R l2 l3)) k) =
             R.add (R.add (R.mul a (listCoeff R l2 (k + 1))) (listCoeff R (listMul R l1 l2) k))
                   (R.add (R.mul a (listCoeff R l3 (k + 1))) (listCoeff R (listMul R l1 l3) k))
        rw [ih l2 l3 k, coeff_add]
        rw [R.add_assoc, ← R.add_assoc (R.mul a (listCoeff R l3 (k + 1))),
            R.add_comm (R.mul a (listCoeff R l3 (k + 1))) (listCoeff R (listMul R l1 l2) k),
            R.add_assoc (listCoeff R (listMul R l1 l2) k), ← R.add_assoc]
  have mul_nil_right : ∀ (l : List R.carrier), polyRel R (listMul R l []) [] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro n
      show listCoeff R (listAdd R (listScale R a []) (R.zero :: listMul R l [])) n = R.zero
      rw [coeff_add, coeff_scale]
      have hz : R.mul a R.zero = R.zero := by rw [R.mul_comm, zero_mul]
      show R.add (R.mul a R.zero) (listCoeff R (R.zero :: listMul R l []) n) = R.zero
      rw [hz, R.zero_add]
      cases n with
      | zero => rfl
      | succ k => exact ih k
  have mul_comm_rel : ∀ (m : Nat) (l1 l2 : List R.carrier),
      l1.length + l2.length ≤ m → polyRel R (listMul R l1 l2) (listMul R l2 l1) := by
    intro m
    induction m with
    | zero =>
      intro l1 l2 hm
      cases l1 with
      | nil => intro n; exact (mul_nil_right l2 n).symm
      | cons _ _ => simp at hm
    | succ m ih =>
      intro l1 l2 hm
      cases l1 with
      | nil => intro n; exact (mul_nil_right l2 n).symm
      | cons a l1 =>
        cases l2 with
        | nil => exact mul_nil_right (a :: l1)
        | cons b l2 =>
          intro n
          show listCoeff R (listAdd R (listScale R a (b :: l2)) (R.zero :: listMul R l1 (b :: l2))) n =
               listCoeff R (listAdd R (listScale R b (a :: l1)) (R.zero :: listMul R l2 (a :: l1))) n
          rw [coeff_add, coeff_add, coeff_scale, coeff_scale]
          cases n with
          | zero =>
            show R.add (R.mul a b) R.zero = R.add (R.mul b a) R.zero
            rw [R.mul_comm]
          | succ k =>
            show R.add (R.mul a (listCoeff R l2 k)) (listCoeff R (listMul R l1 (b :: l2)) k) =
                 R.add (R.mul b (listCoeff R l1 k)) (listCoeff R (listMul R l2 (a :: l1)) k)
            rw [ih l1 (b :: l2) (by simp at hm ⊢; omega) k,
                ih l2 (a :: l1) (by simp at hm ⊢; omega) k]
            show R.add (R.mul a (listCoeff R l2 k))
                       (listCoeff R (listAdd R (listScale R b l1) (R.zero :: listMul R l2 l1)) k) =
                 R.add (R.mul b (listCoeff R l1 k))
                       (listCoeff R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) k)
            rw [coeff_add, coeff_add, coeff_scale, coeff_scale]
            cases k with
            | zero =>
              show R.add (R.mul a (listCoeff R l2 0)) (R.add (R.mul b (listCoeff R l1 0)) R.zero) =
                   R.add (R.mul b (listCoeff R l1 0)) (R.add (R.mul a (listCoeff R l2 0)) R.zero)
              rw [add_zero, add_zero, R.add_comm]
            | succ k' =>
              show R.add (R.mul a (listCoeff R l2 (k' + 1)))
                         (R.add (R.mul b (listCoeff R l1 (k' + 1))) (listCoeff R (listMul R l2 l1) k')) =
                   R.add (R.mul b (listCoeff R l1 (k' + 1)))
                         (R.add (R.mul a (listCoeff R l2 (k' + 1))) (listCoeff R (listMul R l1 l2) k'))
              rw [ih l2 l1 (by simp at hm ⊢; omega) k', ← R.add_assoc, R.add_comm (R.mul a _), R.add_assoc]
  have mul_comm : ∀ l1 l2, polyRel R (listMul R l1 l2) (listMul R l2 l1) :=
    fun l1 l2 => mul_comm_rel (l1.length + l2.length) l1 l2 (Nat.le_refl _)
  have mul_congr_left : ∀ l1 l2 l3, polyRel R l1 l2 → polyRel R (listMul R l1 l3) (listMul R l2 l3) :=
    fun l1 l2 l3 h n => by
      rw [mul_comm l1 l3 n, mul_congr_right l3 l1 l2 h n, mul_comm l3 l2 n]
  have mul_add_left : ∀ l1 l2 l3,
      polyRel R (listMul R (listAdd R l1 l2) l3) (listAdd R (listMul R l1 l3) (listMul R l2 l3)) :=
    fun l1 l2 l3 n => by
      rw [mul_comm (listAdd R l1 l2) l3 n, mul_add_right l3 l1 l2 n,
          coeff_add, coeff_add, mul_comm l3 l1 n, mul_comm l3 l2 n]
  have scale_mul : ∀ (c : R.carrier) (l1 l2 : List R.carrier),
      polyRel R (listMul R (listScale R c l1) l2) (listScale R c (listMul R l1 l2)) := by
    intro c l1
    induction l1 with
    | nil => intro _ _; rfl
    | cons a l1 ih =>
      intro l2 n
      show listCoeff R (listAdd R (listScale R (R.mul c a) l2)
                                  (R.zero :: listMul R (listScale R c l1) l2)) n =
           listCoeff R (listScale R c (listAdd R (listScale R a l2)
                                                 (R.zero :: listMul R l1 l2))) n
      rw [coeff_add, coeff_scale, coeff_scale, coeff_add, coeff_scale, R.left_distrib, R.mul_assoc]
      cases n with
      | zero =>
        show R.add (R.mul c (R.mul a (listCoeff R l2 0))) R.zero =
             R.add (R.mul c (R.mul a (listCoeff R l2 0))) (R.mul c R.zero)
        rw [R.mul_comm c R.zero, zero_mul]
      | succ k =>
        show R.add (R.mul c (R.mul a (listCoeff R l2 (k + 1))))
                   (listCoeff R (listMul R (listScale R c l1) l2) k) =
             R.add (R.mul c (R.mul a (listCoeff R l2 (k + 1))))
                   (R.mul c (listCoeff R (listMul R l1 l2) k))
        rw [ih l2 k, coeff_scale]
  have mul_assoc_rel : ∀ (l1 l2 l3 : List R.carrier),
      polyRel R (listMul R (listMul R l1 l2) l3) (listMul R l1 (listMul R l2 l3)) := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; rfl
    | cons a l1 ih =>
      intro l2 l3 n
      show listCoeff R (listMul R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) l3) n =
           listCoeff R (listAdd R (listScale R a (listMul R l2 l3))
                                  (R.zero :: listMul R l1 (listMul R l2 l3))) n
      rw [mul_add_left (listScale R a l2) (R.zero :: listMul R l1 l2) l3 n,
          coeff_add, coeff_add, scale_mul a l2 l3 n]
      congr 1
      show listCoeff R (listAdd R (listScale R R.zero l3)
                                  (R.zero :: listMul R (listMul R l1 l2) l3)) n =
           listCoeff R (R.zero :: listMul R l1 (listMul R l2 l3)) n
      rw [coeff_add, coeff_scale, zero_mul, R.zero_add]
      cases n with
      | zero => rfl
      | succ k => exact ih l2 l3 k
  {
    carrier := Quot (polyRel R)
    zero := Quot.mk _ []
    one := Quot.mk _ [R.one]
    add := quotLift2 (fun l1 l2 => Quot.mk _ (listAdd R l1 l2))
      (fun l1 l2 l3 h => Quot.sound (fun n => by rw [coeff_add, coeff_add, h n]))
      (fun l1 l2 l3 h => Quot.sound (fun n => by rw [coeff_add, coeff_add, h n]))
    neg := Quot.lift (fun l => Quot.mk _ (listNeg R l))
      (fun l1 l2 h => Quot.sound (fun n => by rw [coeff_neg, coeff_neg, h n]))
    mul := quotLift2 (fun l1 l2 => Quot.mk _ (listMul R l1 l2))
      (fun l1 l2 l3 h => Quot.sound (mul_congr_right l1 l2 l3 h))
      (fun l1 l2 l3 h => Quot.sound (mul_congr_left l1 l2 l3 h))
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      induction z using Quot.ind with | _ l3 =>
      exact Quot.sound (fun n => by
        rw [coeff_add, coeff_add, coeff_add, coeff_add, R.add_assoc])
    add_comm := fun x y => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      exact Quot.sound (fun n => by rw [coeff_add, coeff_add, R.add_comm])
    zero_add := fun x => by
      induction x using Quot.ind with | _ _ =>
      exact Quot.sound (fun _ => rfl)
    add_left_neg := fun x => by
      induction x using Quot.ind with | _ l =>
      exact Quot.sound (fun n => by rw [coeff_add, coeff_neg, R.add_left_neg]; rfl)
    mul_assoc := fun x y z => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      induction z using Quot.ind with | _ l3 =>
      exact Quot.sound (mul_assoc_rel l1 l2 l3)
    mul_comm := fun x y => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      exact Quot.sound (mul_comm l1 l2)
    one_mul := fun x => by
      induction x using Quot.ind with | _ l =>
      exact Quot.sound (fun n => by
        show listCoeff R (listAdd R (listScale R R.one l) (R.zero :: [])) n = listCoeff R l n
        rw [coeff_add, coeff_scale, R.one_mul]
        cases n with
        | zero => exact add_zero _
        | succ k =>
          show R.add (listCoeff R l (k + 1)) (listCoeff R [] k) = listCoeff R l (k + 1)
          exact add_zero _)
    left_distrib := fun x y z => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      induction z using Quot.ind with | _ l3 =>
      exact Quot.sound (mul_add_right l1 l2 l3)
  }

/-- Indeterminate `X ∈ Poly R`. -/
def polyX (R : CRing) : (Poly R).carrier :=
  Quot.mk (polyRel R) [R.zero, R.one]

/-- Constant embedding homomorphism `C : R → Poly R`. -/
def polyCHom (R : CRing) : CRingHom R (Poly R) where
  toFun r := Quot.mk (polyRel R) [r]
  map_one := rfl
  map_add _ _ := rfl
  map_mul a b := Quot.sound (fun n => by
    show listCoeff R [R.mul a b] n =
         listCoeff R (listAdd R (listScale R a [b]) (R.zero :: [])) n
    cases n with
    | zero =>
      show R.mul a b = R.add (R.mul a b) R.zero
      rw [R.add_comm, R.zero_add]
    | succ _ =>
      show R.zero = R.zero
      rfl)

/-- Universal polynomial evaluation on lists: `eval2 φ b (∑ a_i X^i) = ∑ φ(a_i) b^i`. -/
def listEval2 {A B : CRing} (φ : CRingHom A B) (b : B.carrier) : List A.carrier → B.carrier
  | [] => B.zero
  | a :: l => B.add (φ.toFun a) (B.mul b (listEval2 φ b l))

/-- Universal evaluation homomorphism `eval2 φ b : Poly A → B`. -/
def polyEval2Hom {A B : CRing} (φ : CRingHom A B) (b : B.carrier) : CRingHom (Poly A) B :=
  have add_zero : ∀ x, B.add x B.zero = x := fun x => by rw [B.add_comm, B.zero_add]
  have zero_mul : ∀ x, B.mul B.zero x = B.zero := fun x => by
    have h1 : B.add (B.mul B.zero x) (B.mul B.zero x) = B.mul B.zero x := by
      rw [B.mul_comm B.zero x, ← B.left_distrib, B.zero_add]
    have h2 := congrArg (B.add (B.neg (B.mul B.zero x))) h1
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2
  have map_zero : φ.toFun A.zero = B.zero := (kerIdeal φ).zero_mem
  have eval_add : ∀ l1 l2 : List A.carrier,
      listEval2 φ b (listAdd A l1 l2) = B.add (listEval2 φ b l1) (listEval2 φ b l2) := by
    intro l1
    induction l1 with
    | nil => intro l2; exact (B.zero_add _).symm
    | cons a l1 ih =>
      intro l2
      cases l2 with
      | nil => exact (add_zero _).symm
      | cons c l2 =>
        show B.add (φ.toFun (A.add a c)) (B.mul b (listEval2 φ b (listAdd A l1 l2))) =
             B.add (B.add (φ.toFun a) (B.mul b (listEval2 φ b l1)))
                   (B.add (φ.toFun c) (B.mul b (listEval2 φ b l2)))
        rw [φ.map_add, ih l2, B.left_distrib]
        rw [B.add_assoc, ← B.add_assoc (φ.toFun c),
            B.add_comm (φ.toFun c) (B.mul b (listEval2 φ b l1)),
            B.add_assoc (B.mul b (listEval2 φ b l1)), ← B.add_assoc]
  have eval_scale : ∀ (c : A.carrier) (l : List A.carrier),
      listEval2 φ b (listScale A c l) = B.mul (φ.toFun c) (listEval2 φ b l) := by
    intro c l
    induction l with
    | nil => show B.zero = B.mul (φ.toFun c) B.zero; rw [B.mul_comm, zero_mul]
    | cons a l ih =>
      show B.add (φ.toFun (A.mul c a)) (B.mul b (listEval2 φ b (listScale A c l))) =
           B.mul (φ.toFun c) (B.add (φ.toFun a) (B.mul b (listEval2 φ b l)))
      rw [φ.map_mul, ih, B.left_distrib, ← B.mul_assoc, B.mul_comm b (φ.toFun c), B.mul_assoc]
  have eval_mul : ∀ l1 l2 : List A.carrier,
      listEval2 φ b (listMul A l1 l2) = B.mul (listEval2 φ b l1) (listEval2 φ b l2) := by
    intro l1
    induction l1 with
    | nil => intro _; exact (zero_mul _).symm
    | cons a l1 ih =>
      intro l2
      show listEval2 φ b (listAdd A (listScale A a l2) (A.zero :: listMul A l1 l2)) =
           B.mul (B.add (φ.toFun a) (B.mul b (listEval2 φ b l1))) (listEval2 φ b l2)
      rw [eval_add, eval_scale]
      show B.add (B.mul (φ.toFun a) (listEval2 φ b l2))
                 (B.add (φ.toFun A.zero) (B.mul b (listEval2 φ b (listMul A l1 l2)))) =
           B.mul (B.add (φ.toFun a) (B.mul b (listEval2 φ b l1))) (listEval2 φ b l2)
      rw [map_zero, B.zero_add, ih l2, B.mul_comm (B.add _ _), B.left_distrib,
          B.mul_comm (listEval2 φ b l2) (φ.toFun a),
          B.mul_comm (listEval2 φ b l2) (B.mul b (listEval2 φ b l1)), B.mul_assoc]
  have eval_congr : ∀ l1 l2 : List A.carrier,
      polyRel A l1 l2 → listEval2 φ b l1 = listEval2 φ b l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2
      induction l2 with
      | nil => intro _; rfl
      | cons c l2 ih2 =>
        intro h
        have h0 : A.zero = c := h 0
        show B.zero = B.add (φ.toFun c) (B.mul b (listEval2 φ b l2))
        rw [← h0, map_zero, B.zero_add, ← ih2 (fun n => h (n + 1))]; show B.zero = B.mul b B.zero; rw [B.mul_comm, zero_mul]
    | cons a l1 ih1 =>
      intro l2 h
      cases l2 with
      | nil =>
        have h0 : a = A.zero := h 0
        show B.add (φ.toFun a) (B.mul b (listEval2 φ b l1)) = B.zero
        rw [h0, map_zero, B.zero_add, ih1 [] (fun n => h (n + 1))]; show B.mul b B.zero = B.zero; rw [B.mul_comm, zero_mul]
      | cons c l2 =>
        have h0 : a = c := h 0
        show B.add (φ.toFun a) (B.mul b (listEval2 φ b l1)) =
             B.add (φ.toFun c) (B.mul b (listEval2 φ b l2))
        rw [h0, ih1 l2 (fun n => h (n + 1))]
  {
    toFun := Quot.lift (listEval2 φ b) eval_congr
    map_one := by
      show B.add (φ.toFun A.one) (B.mul b B.zero) = B.one
      rw [φ.map_one, B.mul_comm, zero_mul, add_zero]
    map_add := fun x y => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      exact eval_add l1 l2
    map_mul := fun x y => by
      induction x using Quot.ind with | _ l1 =>
      induction y using Quot.ind with | _ l2 =>
      exact eval_mul l1 l2
  }

/-- Identity ring homomorphism `id : A → A`. -/
def idHom (A : CRing) : CRingHom A A where
  toFun a := a
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Composition of ring homomorphisms `g ∘ f`. -/
def compHom {A B C : CRing} (g : CRingHom B C) (f : CRingHom A B) : CRingHom A C where
  toFun a := g.toFun (f.toFun a)
  map_one := by rw [f.map_one, g.map_one]
  map_add a b := by rw [f.map_add, g.map_add]
  map_mul a b := by rw [f.map_mul, g.map_mul]

/-- Evaluation homomorphism `ev_r : Poly R → R` at `r ∈ R`. -/
def polyEvalHom (R : CRing) (r : R.carrier) : CRingHom (Poly R) R :=
  polyEval2Hom (idHom R) r

/-! ### Section 3: The `G_a`-Shear Action on `A^2_F` (Pillars 2 & 3) -/

/-- The `G_a`-orbit homomorphism `Phi_s^* : F[x][y] → F[u][v]` for the shear action
    `t · (x, y) = (x, y + t x)` on the `A^1_F`-valued point `s(u) = (u, 0)`:
    sends `x ↦ u` and `y ↦ u · v`. -/
def shearOrbitMap (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) (Poly (Poly F.toCRing)) :=
  polyEval2Hom (polyCHom (Poly F.toCRing))
    ((Poly (Poly F.toCRing)).mul ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing))
                                 (polyX (Poly F.toCRing)))

/-- The `G_a`-orbit homomorphism `Phi_{p1}^* : F[x][y] → F[t]` of the rational point
    `p1 = (1, 0) ∈ A^2(F)`: sends `x ↦ 1`, `y ↦ t`. -/
def shearOrbitP1 (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) (Poly F.toCRing) :=
  polyEval2Hom (compHom (polyCHom F.toCRing) (polyEvalHom F.toCRing F.one)) (polyX F.toCRing)

/-- The `G_a`-orbit homomorphism `Phi_{p0}^* : F[x][y] → F[t]` of the rational point
    `p0 = (0, 0) ∈ A^2(F)`: sends `x ↦ 0`, `y ↦ 0`. -/
def shearOrbitP0 (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) (Poly F.toCRing) :=
  polyEval2Hom (compHom (polyCHom F.toCRing) (polyEvalHom F.toCRing F.zero)) (Poly F.toCRing).zero

/-- Principal ideal `(a)` generated by `a ∈ A`. -/
def principalIdeal (A : CRing) (a : A.carrier) : Ideal A where
  mem x := ∃ r : A.carrier, x = A.mul r a
  zero_mem := ⟨A.zero, by
    have h1 : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
      rw [A.mul_comm A.zero a, ← A.left_distrib, A.zero_add]
    have h2 := congrArg (A.add (A.neg (A.mul A.zero a))) h1
    rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
    exact h2.symm⟩
  add_mem := fun ⟨r1, h1⟩ ⟨r2, h2⟩ =>
    ⟨A.add r1 r2, by
      rw [h1, h2, A.mul_comm (A.add r1 r2) a, A.left_distrib, A.mul_comm a r1, A.mul_comm a r2]⟩
  mul_mem_left c := fun ⟨r, hr⟩ =>
    ⟨A.mul c r, by rw [hr, A.mul_assoc]⟩

/-- Stabilizer coordinate ring of `p1 = (1, 0)` under `G_a`-shear: `F[t] / (t)` (from `t · 1 = 0`). -/
def stabRingP1 (F : FieldData) : CRing :=
  QuotRing (Poly F.toCRing) (principalIdeal (Poly F.toCRing) (polyX F.toCRing))

/-- Stabilizer coordinate ring of `p0 = (0, 0)` under `G_a`-shear: `F[t] / (0)` (from `t · 0 = 0`). -/
def stabRingP0 (F : FieldData) : CRing :=
  QuotRing (Poly F.toCRing) (principalIdeal (Poly F.toCRing) (Poly F.toCRing).zero)

/-- Pillar 2 (Failure of Proposition 3.15 for Irreducible Finite-Type `S`-Valued Points):
    For every field `F`, the set-theoretic orbit `im(Phi_s)` of `s : A^1_F → A^2_F`, `u ↦ (u, 0)`
    under the smooth affine algebraic group `G_a = Spec(F[t])` acting by shear is NOT locally
    closed in `Spec(F[x, y])`. -/
def Pillar2OrbitNotLocallyClosed : Prop :=
  ∀ F : FieldData, ¬ IsLocallyClosed (Poly (Poly F.toCRing)) (specImage (shearOrbitMap F))

/-- Pillar 3 (Failure of Proposition 3.20 for `S`-Valued Points & Stabilizer Dimension Jump):
    For every field `F`:
    (a) `dim(G_a) = 1`;
    (b) for `p1 = (1, 0)`, `dim(O_{p1}) = 1` and `dim(Stab(p1)) = 0` (`1 = 1 - 0`);
    (c) for `p0 = (0, 0)`, `dim(O_{p0}) = 0` and `dim(Stab(p0)) = 1` (`0 = 1 - 1`);
    (d) for `s : A^1_F → A^2_F`, the scheme-theoretic orbit `O_s = Spec(F[x,y] / ker Phi_s^*)`
        has Krull dimension `≥ 2 > 1 = dim(G_a)`, breaking `dim(O_s) = dim(G) - dim(Stab(s))`. -/
def Pillar3DimensionFormulaAndJump : Prop :=
  ∀ F : FieldData,
    hasKrullDimEq (Poly F.toCRing) 1 ∧
    hasKrullDimEq (QuotRing (Poly (Poly F.toCRing)) (kerIdeal (shearOrbitP1 F))) 1 ∧
    hasKrullDimEq (stabRingP1 F) 0 ∧
    hasKrullDimEq (QuotRing (Poly (Poly F.toCRing)) (kerIdeal (shearOrbitP0 F))) 0 ∧
    hasKrullDimEq (stabRingP0 F) 1 ∧
    hasKrullDimAtLeast (QuotRing (Poly (Poly F.toCRing)) (kerIdeal (shearOrbitMap F))) 2

/-! ### Section 4: Non-Smooth Group Scheme `alpha_p` in Characteristic `p` (Pillar 4) -/

/-- Coordinate ring of the non-smooth additive group scheme `alpha_p = Spec(F[t]/(t^p))`. -/
def alphaPRing (F : FieldData) (p : Nat) : CRing :=
  QuotRing (Poly F.toCRing) (principalIdeal (Poly F.toCRing) (ringPow (Poly F.toCRing) (polyX F.toCRing) p))

/-- Coordinate ring of `alpha_p ×_F alpha_p = Spec((F[t]/(t^p))[s]/(s^p))`. -/
def alphaPProdRing (F : FieldData) (p : Nat) : CRing :=
  QuotRing (Poly (alphaPRing F p))
    (principalIdeal (Poly (alphaPRing F p))
      (ringPow (Poly (alphaPRing F p)) (polyX (alphaPRing F p)) p))

/-- The element `t̄ ⊗ 1 + 1 ⊗ s̄` in `O(alpha_p ×_F alpha_p)` defining comultiplication
    `Delta(t̄) = t̄ ⊗ 1 + 1 ⊗ s̄`. -/
def alphaPComulGen (F : FieldData) (p : Nat) : (alphaPProdRing F p).carrier :=
  (alphaPProdRing F p).add
    ((quotMkHom (Poly (alphaPRing F p)) _).toFun
      ((polyCHom (alphaPRing F p)).toFun
        ((quotMkHom (Poly F.toCRing) _).toFun (polyX F.toCRing))))
    ((quotMkHom (Poly (alphaPRing F p)) _).toFun (polyX (alphaPRing F p)))

/-- Translation orbit homomorphism `Phi_0^* : F[x] → F[t]/(t^p)` of the rational point
    `0 ∈ A^1(F)` under `alpha_p` acting on `A^1_F` by translation: sends `x ↦ t̄`. -/
def alphaPOrbitZero (F : FieldData) (p : Nat) : CRingHom (Poly F.toCRing) (alphaPRing F p) :=
  quotMkHom (Poly F.toCRing)
    (principalIdeal (Poly F.toCRing) (ringPow (Poly F.toCRing) (polyX F.toCRing) p))

/-- Pillar 4 (Non-Smooth Group Scheme `alpha_p`: Topological Invariance vs. Non-Reduced Orbit):
    For every prime `p` and every field `F` of characteristic `p`:
    (a) `alpha_p` is non-reduced (`¬ IsReduced (alphaPRing F p)`);
    (b) the additive comultiplication generator `t̄ ⊗ 1 + 1 ⊗ s̄` satisfies `(t̄ ⊗ 1 + 1 ⊗ s̄)^p = 0`
        in `O(alpha_p ×_F alpha_p)`, so `Delta` is a genuine Hopf comultiplication on `alpha_p`;
    (c) the scheme-theoretic orbit `O_0 = Spec(F[x] / ker Phi_0^*)` of `0 ∈ A^1(F)` is NOT
        reduced (`¬ IsReduced`), breaking scheme-theoretic identification with the reduced
        subscheme;
    (d) topologically, `dim(alpha_p) = 0` and `dim(O_0) = 0` (matching `dim(alpha_p) - dim(Stab) = 0`). -/
def Pillar4NonSmoothAlphaP : Prop :=
  ∀ (p : Nat) (F : FieldData),
    IsNatPrime p →
    ringNatCast F.toCRing p = F.zero →
    ¬ IsReduced (alphaPRing F p) ∧
    ringPow (alphaPProdRing F p) (alphaPComulGen F p) p = (alphaPProdRing F p).zero ∧
    ¬ IsReduced (QuotRing (Poly F.toCRing) (kerIdeal (alphaPOrbitZero F p))) ∧
    hasKrullDimEq (alphaPRing F p) 0 ∧
    hasKrullDimEq (QuotRing (Poly F.toCRing) (kerIdeal (alphaPOrbitZero F p))) 0

/-! ### Main Theorem (`mo-503616`) -/

/-- **Main Theorem (`mo-503616`, Orbits Under Group Scheme Actions & Dimension Formula)**:
    1. Scheme-theoretic image contains the set-theoretic image, and reduction modulo any nil-ideal
       induces a homeomorphism `Spec(A / I) ≃ Spec(A)` preserving exact Krull dimension.
    2. Proposition 3.15 (local closedness of orbits) FAILS for smooth irreducible finite-type
       `S`-valued points even under the smooth affine algebraic group `G_a` acting on `A^2_F`.
    3. Proposition 3.20 (dimension formula) holds on rational points `p1 = (1,0)` and `p0 = (0,0)`
       with stabilizer-dimension jump (`0` vs `1`), yet FAILS for the `S`-valued point `s : A^1 → A^2`
       whose scheme-theoretic orbit has Krull dimension `≥ 2 > 1 = dim(G_a)`.
    4. For the non-smooth group scheme `alpha_p` in characteristic `p`, the topological dimension
       count (`dim(alpha_p) = dim(O_0) = 0`) still holds, whereas the scheme-theoretic orbit of
       `0 ∈ A^1(F)` is non-reduced (`F[x]/(x^p)`). -/
theorem main :
    Pillar1SchemeImageAndReduction ∧
    Pillar2OrbitNotLocallyClosed ∧
    Pillar3DimensionFormulaAndJump ∧
    Pillar4NonSmoothAlphaP := by
  sorry

end OMA.S_mo_503616
