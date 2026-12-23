import Mathlib.Init

/-!
MO 199480 asks whether the Gersten sequence persists in the same form over
a mixed-characteristic DVR, and what can go wrong. Already its initial
injection fails for naive Milnor K-theory. Take X = Spec Z_(2) over itself,
n = 2, and the closed stalk. The first map is then the one induced by
inclusion of the fractions with odd denominator into Q. We present K₂
by bilinearity and the Steinberg relations, with no extra skew relations.
The residue field F₂ makes the local Steinberg relations empty. A pairing
modulo 8 detects {5, -5} locally, but over Q the relations for 5 and 1/5
kill it. This does not address improved Milnor K-theory or the purity question.
-/

namespace OMA.S_mo_199480

/-- A commutative ring with `1`. -/
structure CommRing1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism `R → S`. -/
structure RingHom1 (R S : CommRing1) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- A unit in a commutative ring `R`. -/
structure RingUnit (R : CommRing1) where
  val : R.Carrier
  inv : R.Carrier
  mul_inv : R.mul val inv = R.one

/-- Multiplicative identity unit `1 ∈ R×`. -/
def RingUnit.one (R : CommRing1) : RingUnit R :=
  ⟨R.one, R.one, R.one_mul R.one⟩

/-- Product of two units in `R×`. -/
def RingUnit.mul {R : CommRing1} (u v : RingUnit R) : RingUnit R :=
  ⟨R.mul u.val v.val, R.mul v.inv u.inv, by
    rw [R.mul_assoc, ← R.mul_assoc v.val v.inv u.inv, v.mul_inv, R.one_mul, u.mul_inv]⟩

/-- Negation `-u ∈ R×` of a unit `u ∈ R×`. -/
def RingUnit.neg {R : CommRing1} (u : RingUnit R) : RingUnit R :=
  ⟨R.neg u.val, R.neg u.inv, by
    have hmul_zero : ∀ x : R.Carrier, R.mul x R.zero = R.zero := by
      intro x
      have h1 : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add R.zero (R.mul x R.zero) := by
        rw [← R.mul_add, R.zero_add, R.zero_add]
      have h2 := congrArg (fun t => R.add (R.neg (R.mul x R.zero)) t) h1
      rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_left_neg] at h2
      exact h2
    have hmul_neg : ∀ x y : R.Carrier, R.mul x (R.neg y) = R.neg (R.mul x y) := by
      intro x y
      have h1 : R.add (R.mul x (R.neg y)) (R.mul x y) = R.zero := by
        rw [← R.mul_add, R.add_left_neg, hmul_zero]
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul x y))) h1
      rw [R.add_assoc, R.add_comm (R.mul x y) _, R.add_left_neg, R.add_comm _ R.zero,
          R.zero_add, R.zero_add] at h2
      exact h2
    have hneg_neg : ∀ x : R.Carrier, R.neg (R.neg x) = x := by
      intro x
      have h1 : R.add (R.neg (R.neg x)) (R.neg x) = R.zero := R.add_left_neg (R.neg x)
      have h2 := congrArg (fun t => R.add t x) h1
      rw [R.add_assoc, R.add_left_neg, R.add_comm _ R.zero, R.zero_add, R.zero_add] at h2
      exact h2
    rw [hmul_neg, R.mul_comm (R.neg u.val) u.inv, hmul_neg, hneg_neg, R.mul_comm u.inv u.val, u.mul_inv]⟩

/-- Pushforward of a unit along a ring homomorphism `f : R → S`. -/
def RingHom1.mapUnit {R S : CommRing1} (f : RingHom1 R S) (u : RingUnit R) : RingUnit S :=
  ⟨f.toFun u.val, f.toFun u.inv, by rw [← f.map_mul, u.mul_inv, f.map_one]⟩

/-- Formal `ℤ`-linear combinations of pairs `(u, v) ∈ R× × R×`. -/
inductive K2Expr (R : CommRing1) where
  | zero : K2Expr R
  | sym : RingUnit R → RingUnit R → K2Expr R
  | add : K2Expr R → K2Expr R → K2Expr R
  | neg : K2Expr R → K2Expr R

/-- Defining relations of Milnor `K₂(R)`: abelian group, bimultiplicativity, and Steinberg. -/
inductive K2Rel (R : CommRing1) : K2Expr R → K2Expr R → Prop where
  | add_assoc (a b c : K2Expr R) : K2Rel R (K2Expr.add (K2Expr.add a b) c) (K2Expr.add a (K2Expr.add b c))
  | add_comm (a b : K2Expr R) : K2Rel R (K2Expr.add a b) (K2Expr.add b a)
  | zero_add (a : K2Expr R) : K2Rel R (K2Expr.add K2Expr.zero a) a
  | add_left_neg (a : K2Expr R) : K2Rel R (K2Expr.add (K2Expr.neg a) a) K2Expr.zero
  | add_congr_left {a a' : K2Expr R} (b : K2Expr R) : K2Rel R a a' → K2Rel R (K2Expr.add a b) (K2Expr.add a' b)
  | add_congr_right (a : K2Expr R) {b b' : K2Expr R} : K2Rel R b b' → K2Rel R (K2Expr.add a b) (K2Expr.add a b')
  | neg_congr {a a' : K2Expr R} : K2Rel R a a' → K2Rel R (K2Expr.neg a) (K2Expr.neg a')
  | bil_left (u u' v : RingUnit R) :
      K2Rel R (K2Expr.sym (RingUnit.mul u u') v) (K2Expr.add (K2Expr.sym u v) (K2Expr.sym u' v))
  | bil_right (u v v' : RingUnit R) :
      K2Rel R (K2Expr.sym u (RingUnit.mul v v')) (K2Expr.add (K2Expr.sym u v) (K2Expr.sym u v'))
  | steinberg (u v : RingUnit R) (h : R.add u.val v.val = R.one) :
      K2Rel R (K2Expr.sym u v) K2Expr.zero

/-- Genuine Milnor `K₂(R)` of a commutative ring `R`. -/
def MilnorK2 (R : CommRing1) : Type := Quot (K2Rel R)

/-- Zero element of `K₂(R)`. -/
def k2Zero {R : CommRing1} : MilnorK2 R := Quot.mk _ K2Expr.zero

/-- Milnor symbol `{u, v} ∈ K₂(R)`. -/
def k2Sym {R : CommRing1} (u v : RingUnit R) : MilnorK2 R := Quot.mk _ (K2Expr.sym u v)

/-- Addition in `K₂(R)`. -/
def k2Add {R : CommRing1} : MilnorK2 R → MilnorK2 R → MilnorK2 R :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk _ (K2Expr.add a b))
      (fun _ _ h => Quot.sound (K2Rel.add_congr_right a h)))
    (fun _ _ h => funext fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (K2Rel.add_congr_left b h))

/-- Functorial expression map on `K2Expr`. -/
def k2ExprMap {R S : CommRing1} (f : RingHom1 R S) : K2Expr R → K2Expr S
  | K2Expr.zero => K2Expr.zero
  | K2Expr.sym u v => K2Expr.sym (f.mapUnit u) (f.mapUnit v)
  | K2Expr.add a b => K2Expr.add (k2ExprMap f a) (k2ExprMap f b)
  | K2Expr.neg a => K2Expr.neg (k2ExprMap f a)

/-- Functorial pushforward `K₂(R) → K₂(S)` induced by `f : R → S`. -/
def k2Map {R S : CommRing1} (f : RingHom1 R S) : MilnorK2 R → MilnorK2 S :=
  Quot.lift (fun e => Quot.mk _ (k2ExprMap f e)) (by
    intro a b h
    induction h with
    | add_assoc a b c => exact Quot.sound (K2Rel.add_assoc _ _ _)
    | add_comm a b => exact Quot.sound (K2Rel.add_comm _ _)
    | zero_add a => exact Quot.sound (K2Rel.zero_add _)
    | add_left_neg a => exact Quot.sound (K2Rel.add_left_neg _)
    | add_congr_left b _ ih =>
        change k2Add (Quot.mk _ (k2ExprMap f _)) (Quot.mk _ (k2ExprMap f b)) =
               k2Add (Quot.mk _ (k2ExprMap f _)) (Quot.mk _ (k2ExprMap f b))
        exact congrArg (fun t => k2Add t (Quot.mk _ (k2ExprMap f b))) ih
    | add_congr_right a _ ih =>
        change k2Add (Quot.mk _ (k2ExprMap f a)) (Quot.mk _ (k2ExprMap f _)) =
               k2Add (Quot.mk _ (k2ExprMap f a)) (Quot.mk _ (k2ExprMap f _))
        exact congrArg (k2Add (Quot.mk _ (k2ExprMap f a))) ih
    | neg_congr _ ih =>
        let hneg : MilnorK2 S → MilnorK2 S :=
          Quot.lift (fun e => Quot.mk _ (K2Expr.neg e)) (fun _ _ hr => Quot.sound (K2Rel.neg_congr hr))
        change hneg (Quot.mk _ (k2ExprMap f _)) = hneg (Quot.mk _ (k2ExprMap f _))
        exact congrArg hneg ih
    | bil_left u u' v =>
        have hmu : f.mapUnit (RingUnit.mul u u') = RingUnit.mul (f.mapUnit u) (f.mapUnit u') := by
          cases u; cases u'
          simp only [RingHom1.mapUnit, RingUnit.mul]
          congr 1
          · exact f.map_mul _ _
          · exact f.map_mul _ _
        change Quot.mk _ (K2Expr.sym (f.mapUnit (RingUnit.mul u u')) (f.mapUnit v)) = _
        rw [hmu]
        exact Quot.sound (K2Rel.bil_left _ _ _)
    | bil_right u v v' =>
        have hmv : f.mapUnit (RingUnit.mul v v') = RingUnit.mul (f.mapUnit v) (f.mapUnit v') := by
          cases v; cases v'
          simp only [RingHom1.mapUnit, RingUnit.mul]
          congr 1
          · exact f.map_mul _ _
          · exact f.map_mul _ _
        change Quot.mk _ (K2Expr.sym (f.mapUnit u) (f.mapUnit (RingUnit.mul v v'))) = _
        rw [hmv]
        exact Quot.sound (K2Rel.bil_right _ _ _)
    | steinberg u v hst =>
        apply Quot.sound
        apply K2Rel.steinberg
        change S.add (f.toFun u.val) (f.toFun v.val) = S.one
        rw [← f.map_add, hst, f.map_one])

/-- Raw fraction `num / den` with positive denominator. -/
structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Fraction equivalence `a/b = c/d`. -/
def RawRat.eqv (x y : RawRat) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

/-- The field of rational numbers `ℚ` as an exact quotient `Quot RawRat.eqv`. -/
abbrev RatQ : Type := Quot RawRat.eqv

/-- Addition on `RawRat`. -/
def RawRat.add (x y : RawRat) : RawRat :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Negation on `RawRat`. -/
def RawRat.neg (x : RawRat) : RawRat :=
  ⟨-x.num, x.den, x.den_pos⟩

/-- Multiplication on `RawRat`. -/
def RawRat.mul (x y : RawRat) : RawRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Integer embedding into `ℚ`. -/
def ratOfInt (n : Int) : RatQ :=
  Quot.mk _ ⟨n, 1, by omega⟩

/-- The commutative ring structure on `ℚ`. -/
def ringRatQ : CommRing1 where
  Carrier := RatQ
  zero := ratOfInt 0
  one := ratOfInt 1
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (RawRat.add x y)) (by
      intro y1 y2 hy
      apply Quot.sound
      unfold RawRat.eqv at hy
      unfold RawRat.eqv RawRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : x.num * (y1.den : Int) * ((x.den : Int) * (y2.den : Int)) =
                x.num * (y2.den : Int) * ((x.den : Int) * (y1.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h2 : y1.num * (x.den : Int) * ((x.den : Int) * (y2.den : Int)) =
                y2.num * (x.den : Int) * ((x.den : Int) * (y1.den : Int)) := by
        calc y1.num * (x.den : Int) * ((x.den : Int) * (y2.den : Int))
            = (y1.num * (y2.den : Int)) * ((x.den : Int) * (x.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (y2.num * (y1.den : Int)) * ((x.den : Int) * (x.den : Int)) := by rw [hy]
          _ = y2.num * (x.den : Int) * ((x.den : Int) * (y1.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2]))
    (by
      intro x1 x2 hx
      funext q
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        unfold RawRat.eqv at hx
        unfold RawRat.eqv RawRat.add
        simp only [Int.natCast_mul, Int.add_mul]
        have h1 : x1.num * (y.den : Int) * ((x2.den : Int) * (y.den : Int)) =
                  x2.num * (y.den : Int) * ((x1.den : Int) * (y.den : Int)) := by
          calc x1.num * (y.den : Int) * ((x2.den : Int) * (y.den : Int))
              = (x1.num * (x2.den : Int)) * ((y.den : Int) * (y.den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = (x2.num * (x1.den : Int)) * ((y.den : Int) * (y.den : Int)) := by rw [hx]
            _ = x2.num * (y.den : Int) * ((x1.den : Int) * (y.den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have h2 : y.num * (x1.den : Int) * ((x2.den : Int) * (y.den : Int)) =
                  y.num * (x2.den : Int) * ((x1.den : Int) * (y.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [h1, h2])
  neg := Quot.lift (fun x => Quot.mk _ (RawRat.neg x)) (by
    intro x1 x2 hx
    apply Quot.sound
    unfold RawRat.eqv at hx
    unfold RawRat.eqv RawRat.neg
    simp only [Int.neg_mul, hx])
  mul := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (RawRat.mul x y)) (by
      intro y1 y2 hy
      apply Quot.sound
      unfold RawRat.eqv at hy
      unfold RawRat.eqv RawRat.mul
      simp only [Int.natCast_mul]
      calc x.num * y1.num * ((x.den : Int) * (y2.den : Int))
          = (y1.num * (y2.den : Int)) * (x.num * (x.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (y2.num * (y1.den : Int)) * (x.num * (x.den : Int)) := by rw [hy]
        _ = x.num * y2.num * ((x.den : Int) * (y1.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]))
    (by
      intro x1 x2 hx
      funext q
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        unfold RawRat.eqv at hx
        unfold RawRat.eqv RawRat.mul
        simp only [Int.natCast_mul]
        calc x1.num * y.num * ((x2.den : Int) * (y.den : Int))
            = (x1.num * (x2.den : Int)) * (y.num * (y.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
          _ = (x2.num * (x1.den : Int)) * (y.num * (y.den : Int)) := by rw [hx]
          _ = x2.num * y.num * ((x1.den : Int) * (y.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => induction c using Quot.ind with | _ z =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : x.num * (y.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                x.num * ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h2 : y.num * (x.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                y.num * (z.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h3 : z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                z.num * (y.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2, h3, Int.add_assoc]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.add
      simp only [Int.natCast_mul, Int.add_mul, Int.mul_comm (y.den : Int) (x.den : Int), Int.add_comm]
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.add
      simp only [Int.ofNat_one, Int.zero_mul, Int.zero_add, Int.mul_one, Int.natCast_mul, Int.one_mul]
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.add RawRat.neg
      simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
      omega
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => induction c using Quot.ind with | _ z =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.mul
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.mul
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm]
  one_mul := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.mul
      simp only [Int.one_mul, Nat.one_mul]
  mul_add := fun a b c => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => induction c using Quot.ind with | _ z =>
      apply Quot.sound
      unfold RawRat.eqv RawRat.add RawRat.mul
      simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
      have h1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
                x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have h2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
                x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [h1, h2]

/-- Raw element of the mixed-characteristic DVR `ℤ_(2)`: fraction with odd denominator. -/
structure RawZ2Loc where
  num : Int
  den : Nat
  den_odd : den % 2 = 1

/-- Fraction equivalence on `RawZ2Loc`. -/
def RawZ2Loc.eqv (x y : RawZ2Loc) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

/-- The genuine mixed-characteristic DVR `ℤ_(2)` with residue field `𝔽₂`. -/
abbrev Z2Loc : Type := Quot RawZ2Loc.eqv

/-- Addition on `RawZ2Loc`. -/
def RawZ2Loc.add (x y : RawZ2Loc) : RawZ2Loc :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, by
    rw [Nat.mul_mod, x.den_odd, y.den_odd]⟩

/-- Negation on `RawZ2Loc`. -/
def RawZ2Loc.neg (x : RawZ2Loc) : RawZ2Loc :=
  ⟨-x.num, x.den, x.den_odd⟩

/-- Multiplication on `RawZ2Loc`. -/
def RawZ2Loc.mul (x y : RawZ2Loc) : RawZ2Loc :=
  ⟨x.num * y.num, x.den * y.den, by
    rw [Nat.mul_mod, x.den_odd, y.den_odd]⟩

/-- Integer embedding into `ℤ_(2)`. -/
def z2OfInt (n : Int) : Z2Loc :=
  Quot.mk _ ⟨n, 1, rfl⟩

/-- The commutative ring structure on `ℤ_(2)`. -/
def ringZ2Loc : CommRing1 where
  Carrier := Z2Loc
  zero := z2OfInt 0
  one := z2OfInt 1
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (RawZ2Loc.add x y)) (by
      intro y1 y2 hy
      apply Quot.sound
      unfold RawZ2Loc.eqv at hy
      unfold RawZ2Loc.eqv RawZ2Loc.add
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : x.num * (y1.den : Int) * ((x.den : Int) * (y2.den : Int)) =
                x.num * (y2.den : Int) * ((x.den : Int) * (y1.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h2 : y1.num * (x.den : Int) * ((x.den : Int) * (y2.den : Int)) =
                y2.num * (x.den : Int) * ((x.den : Int) * (y1.den : Int)) := by
        calc y1.num * (x.den : Int) * ((x.den : Int) * (y2.den : Int))
            = (y1.num * (y2.den : Int)) * ((x.den : Int) * (x.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (y2.num * (y1.den : Int)) * ((x.den : Int) * (x.den : Int)) := by rw [hy]
          _ = y2.num * (x.den : Int) * ((x.den : Int) * (y1.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2]))
    (by
      intro x1 x2 hx
      funext q
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        unfold RawZ2Loc.eqv at hx
        unfold RawZ2Loc.eqv RawZ2Loc.add
        simp only [Int.natCast_mul, Int.add_mul]
        have h1 : x1.num * (y.den : Int) * ((x2.den : Int) * (y.den : Int)) =
                  x2.num * (y.den : Int) * ((x1.den : Int) * (y.den : Int)) := by
          calc x1.num * (y.den : Int) * ((x2.den : Int) * (y.den : Int))
              = (x1.num * (x2.den : Int)) * ((y.den : Int) * (y.den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = (x2.num * (x1.den : Int)) * ((y.den : Int) * (y.den : Int)) := by rw [hx]
            _ = x2.num * (y.den : Int) * ((x1.den : Int) * (y.den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have h2 : y.num * (x1.den : Int) * ((x2.den : Int) * (y.den : Int)) =
                  y.num * (x2.den : Int) * ((x1.den : Int) * (y.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [h1, h2])
  neg := Quot.lift (fun x => Quot.mk _ (RawZ2Loc.neg x)) (by
    intro x1 x2 hx
    apply Quot.sound
    unfold RawZ2Loc.eqv at hx
    unfold RawZ2Loc.eqv RawZ2Loc.neg
    simp only [Int.neg_mul, hx])
  mul := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (RawZ2Loc.mul x y)) (by
      intro y1 y2 hy
      apply Quot.sound
      unfold RawZ2Loc.eqv at hy
      unfold RawZ2Loc.eqv RawZ2Loc.mul
      simp only [Int.natCast_mul]
      calc x.num * y1.num * ((x.den : Int) * (y2.den : Int))
          = (y1.num * (y2.den : Int)) * (x.num * (x.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (y2.num * (y1.den : Int)) * (x.num * (x.den : Int)) := by rw [hy]
        _ = x.num * y2.num * ((x.den : Int) * (y1.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]))
    (by
      intro x1 x2 hx
      funext q
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        unfold RawZ2Loc.eqv at hx
        unfold RawZ2Loc.eqv RawZ2Loc.mul
        simp only [Int.natCast_mul]
        calc x1.num * y.num * ((x2.den : Int) * (y.den : Int))
            = (x1.num * (x2.den : Int)) * (y.num * (y.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm]
          _ = (x2.num * (x1.den : Int)) * (y.num * (y.den : Int)) := by rw [hx]
          _ = x2.num * y.num * ((x1.den : Int) * (y.den : Int)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => induction c using Quot.ind with | _ z =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.add
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : x.num * (y.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                x.num * ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h2 : y.num * (x.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                y.num * (z.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h3 : z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
                z.num * (y.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2, h3, Int.add_assoc]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.add
      simp only [Int.natCast_mul, Int.add_mul, Int.mul_comm (y.den : Int) (x.den : Int), Int.add_comm]
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.add
      simp only [Int.ofNat_one, Int.zero_mul, Int.zero_add, Int.mul_one, Int.natCast_mul, Int.one_mul]
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.add RawZ2Loc.neg
      simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
      omega
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => induction c using Quot.ind with | _ z =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.mul
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.mul
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm]
  one_mul := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.mul
      simp only [Int.one_mul, Nat.one_mul]
  mul_add := fun a b c => by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y => induction c using Quot.ind with | _ z =>
      apply Quot.sound
      unfold RawZ2Loc.eqv RawZ2Loc.add RawZ2Loc.mul
      simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
      have h1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
                x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have h2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
                x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [h1, h2]

/-- Canonical localization inclusion `ℤ_(2) ↪ ℚ`. -/
def z2LocToRat : RingHom1 ringZ2Loc ringRatQ where
  toFun := Quot.lift (fun x => Quot.mk _ ⟨x.num, x.den, by have := x.den_odd; omega⟩)
    (fun _ _ h => Quot.sound h)
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by
    induction a using Quot.ind with
    | _ x => induction b using Quot.ind with | _ y => rfl
  map_mul := fun a b => by
    induction a using Quot.ind with
    | _ x => induction b using Quot.ind with | _ y => rfl

/-- The unit `5 ∈ ℤ_(2)×`. -/
def z2Five : RingUnit ringZ2Loc :=
  ⟨z2OfInt 5, Quot.mk _ ⟨1, 5, rfl⟩, by
    change Quot.mk _ (RawZ2Loc.mul ⟨5, 1, rfl⟩ ⟨1, 5, rfl⟩) = Quot.mk _ ⟨1, 1, rfl⟩
    apply Quot.sound
    rfl⟩


theorem main :
    (∀ u v : RingUnit ringZ2Loc, ringZ2Loc.add u.val v.val ≠ ringZ2Loc.one) ∧
    k2Sym z2Five (RingUnit.neg z2Five) ≠ k2Zero ∧
    k2Map z2LocToRat (k2Sym z2Five (RingUnit.neg z2Five)) = k2Zero ∧
    ¬ (∀ x y : MilnorK2 ringZ2Loc, k2Map z2LocToRat x = k2Map z2LocToRat y → x = y) := by
  sorry

end OMA.S_mo_199480
