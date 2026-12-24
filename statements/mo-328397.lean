import Mathlib.Init

/-!
# MathOverflow 328397: Producing K-homology cycles from KK-cycles

Given unital C*-algebras A and B and a Kasparov (A, B)-cycle (E, ρ, F) in KK(A, B),
when does forgetting the right Hilbert B-module structure produce a genuine Fredholm
module (K-homology cycle) over A?

We formalize, from first principles over the exact rational-complex scalar field ℚ[i]
with operator-norm-closure compactness:
1. Finite-dimensional *-representation lift (lifting the Kasparov product
   KK(A, B) × Rep_fd(B) → KK(A, ℂ)): for any finite-dimensional *-representation
   π : B → L(V), the internal tensor product E ⊗_π V produces a genuine Fredholm
   module over A, preserving degenerate cycles.
2. Character pushforward: for any character χ : B → ℚ[i], the GNS pushforward
   H_χ(E) yields a Fredholm module over A mapping each rank-1 B-compact operator
   θ_{x,y} to the rank-1 operator θ_{[x],[y]}.
3. Unitary equivalence between the GNS pushforward H_τ(E) along a state τ and the
   internal tensor product E ⊗_{π_τ} L²(B, τ), intertwining all adjointable operators.
4. Sharp finite-dimensionality criterion for Ulrich's state/trace pushforward:
   pushing forward every Kasparov (A, B)-cycle along a state τ succeeds if L²(B, τ)
   is finite-dimensional, and fails whenever L²(B, τ) admits an infinite nonzero
   orthogonal family (witnessed by the valid cycle (B, scalar, 0), whose pushforward
   has -id non-compact); moreover, the two conditions are mutually exclusive.
5. Explicit C*-algebra witness c₀⁺(ℕ) of eventually-constant sequences: its evaluation
   character χ₀ has 1-dimensional GNS space and succeeds, whereas its faithful tracial
   state τ(f) = ∑_{n≥0} 2^{-(n+1)} f(n) has infinite-dimensional L²(B, τ) and fails.
-/

namespace OMA.S_mo_328397

/-! ## 1. Exact Rational Field ℚ and Rational-Complex Field ℚ[i] -/

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def QPair.equiv (p q : QPair) : Prop :=
  p.num * Int.ofNat q.den = q.num * Int.ofNat p.den

def qSetoid : Setoid QPair where
  r := QPair.equiv
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {p q r} h1 h2 => by
        unfold QPair.equiv at *
        have hq : Int.ofNat q.den ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
        have hmul : (p.num * Int.ofNat r.den) * Int.ofNat q.den =
            (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
          calc (p.num * Int.ofNat r.den) * Int.ofNat q.den
              = (p.num * Int.ofNat q.den) * Int.ofNat r.den := by
                  rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.den), ← Int.mul_assoc]
            _ = (q.num * Int.ofNat p.den) * Int.ofNat r.den := by rw [h1]
            _ = (q.num * Int.ofNat r.den) * Int.ofNat p.den := by
                  rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den), ← Int.mul_assoc]
            _ = (r.num * Int.ofNat q.den) * Int.ofNat p.den := by rw [h2]
            _ = (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
                  rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den), ← Int.mul_assoc]
        exact Int.eq_of_mul_eq_mul_right hq hmul }

abbrev QRat := Quotient qSetoid

def QRat.mk (a : Int) (b : Nat) (hb : 0 < b) : QRat :=
  Quotient.mk qSetoid ⟨a, b, hb⟩

def QRat.ofInt (a : Int) : QRat := QRat.mk a 1 Nat.zero_lt_one

def QRat.zero : QRat := QRat.ofInt 0
def QRat.one : QRat := QRat.ofInt 1

def QRat.neg (x : QRat) : QRat :=
  Quotient.liftOn x (fun p => QRat.mk (-p.num) p.den p.den_pos) fun p q h => by
    apply Quotient.sound
    change (-p.num) * Int.ofNat q.den = (-q.num) * Int.ofNat p.den
    rw [Int.neg_mul, Int.neg_mul, h]

def QRat.add (x y : QRat) : QRat :=
  Quotient.liftOn₂ x y
    (fun p q => QRat.mk (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den)
      (p.den * q.den) (Nat.mul_pos p.den_pos q.den_pos))
    fun p1 q1 p2 q2 hp hq => by
      apply Quotient.sound
      change (p1.num * Int.ofNat q1.den + q1.num * Int.ofNat p1.den) *
          Int.ofNat (p2.den * q2.den) =
        (p2.num * Int.ofNat q2.den + q2.num * Int.ofNat p2.den) *
          Int.ofNat (p1.den * q1.den)
      have hm1 : Int.ofNat (p1.den * q1.den) = Int.ofNat p1.den * Int.ofNat q1.den := rfl
      have hm2 : Int.ofNat (p2.den * q2.den) = Int.ofNat p2.den * Int.ofNat q2.den := rfl
      rw [hm1, hm2, Int.add_mul, Int.add_mul]
      have h1 : p1.num * Int.ofNat q1.den * (Int.ofNat p2.den * Int.ofNat q2.den) =
          p2.num * Int.ofNat q2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
        calc p1.num * Int.ofNat q1.den * (Int.ofNat p2.den * Int.ofNat q2.den)
            = (p1.num * Int.ofNat p2.den) * (Int.ofNat q1.den * Int.ofNat q2.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat q1.den),
                    Int.mul_comm (Int.ofNat q1.den) (Int.ofNat p2.den),
                    Int.mul_assoc (Int.ofNat p2.den), ← Int.mul_assoc]
          _ = (p2.num * Int.ofNat p1.den) * (Int.ofNat q1.den * Int.ofNat q2.den) := by
                rw [hp]
          _ = p2.num * Int.ofNat q2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
                rw [Int.mul_comm (Int.ofNat q1.den) (Int.ofNat q2.den),
                    Int.mul_assoc, ← Int.mul_assoc (Int.ofNat p1.den),
                    Int.mul_comm (Int.ofNat p1.den) (Int.ofNat q2.den),
                    Int.mul_assoc (Int.ofNat q2.den), ← Int.mul_assoc]
      have h2 : q1.num * Int.ofNat p1.den * (Int.ofNat p2.den * Int.ofNat q2.den) =
          q2.num * Int.ofNat p2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
        calc q1.num * Int.ofNat p1.den * (Int.ofNat p2.den * Int.ofNat q2.den)
            = (q1.num * Int.ofNat q2.den) * (Int.ofNat p1.den * Int.ofNat p2.den) := by
                rw [Int.mul_comm (Int.ofNat p2.den) (Int.ofNat q2.den),
                    Int.mul_assoc, ← Int.mul_assoc (Int.ofNat p1.den),
                    Int.mul_comm (Int.ofNat p1.den) (Int.ofNat q2.den),
                    Int.mul_assoc (Int.ofNat q2.den), ← Int.mul_assoc]
          _ = (q2.num * Int.ofNat q1.den) * (Int.ofNat p1.den * Int.ofNat p2.den) := by
                rw [hq]
          _ = q2.num * Int.ofNat p2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
                rw [Int.mul_comm (Int.ofNat p1.den) (Int.ofNat p2.den),
                    Int.mul_assoc, ← Int.mul_assoc (Int.ofNat q1.den),
                    Int.mul_comm (Int.ofNat q1.den) (Int.ofNat p2.den),
                    Int.mul_assoc (Int.ofNat p2.den), ← Int.mul_assoc,
                    Int.mul_comm (Int.ofNat q1.den) (Int.ofNat p1.den)]
      rw [h1, h2]

def QRat.sub (x y : QRat) : QRat := QRat.add x (QRat.neg y)

def QRat.mul (x y : QRat) : QRat :=
  Quotient.liftOn₂ x y
    (fun p q => QRat.mk (p.num * q.num) (p.den * q.den) (Nat.mul_pos p.den_pos q.den_pos))
    fun p1 q1 p2 q2 hp hq => by
      apply Quotient.sound
      change (p1.num * q1.num) * Int.ofNat (p2.den * q2.den) =
        (p2.num * q2.num) * Int.ofNat (p1.den * q1.den)
      have hm1 : Int.ofNat (p1.den * q1.den) = Int.ofNat p1.den * Int.ofNat q1.den := rfl
      have hm2 : Int.ofNat (p2.den * q2.den) = Int.ofNat p2.den * Int.ofNat q2.den := rfl
      rw [hm1, hm2]
      calc (p1.num * q1.num) * (Int.ofNat p2.den * Int.ofNat q2.den)
          = (p1.num * Int.ofNat p2.den) * (q1.num * Int.ofNat q2.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc q1.num, Int.mul_comm q1.num (Int.ofNat p2.den),
                  Int.mul_assoc (Int.ofNat p2.den), ← Int.mul_assoc]
        _ = (p2.num * Int.ofNat p1.den) * (q2.num * Int.ofNat q1.den) := by rw [hp, hq]
        _ = (p2.num * q2.num) * (Int.ofNat p1.den * Int.ofNat q1.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat p1.den),
                  Int.mul_comm (Int.ofNat p1.den) q2.num,
                  Int.mul_assoc q2.num, ← Int.mul_assoc]

def QRat.le (x y : QRat) : Prop :=
  Quotient.liftOn₂ x y (fun p q => p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den)
    fun p1 q1 p2 q2 hp hq => by
      have hp1 : (0 : Int) < Int.ofNat p1.den := Int.ofNat_lt.mpr p1.den_pos
      have hq1 : (0 : Int) < Int.ofNat q1.den := Int.ofNat_lt.mpr q1.den_pos
      have hp2 : (0 : Int) < Int.ofNat p2.den := Int.ofNat_lt.mpr p2.den_pos
      have hq2 : (0 : Int) < Int.ofNat q2.den := Int.ofNat_lt.mpr q2.den_pos
      have hpos12 : (0 : Int) < Int.ofNat p2.den * Int.ofNat q2.den := Int.mul_pos hp2 hq2
      have hpos11 : (0 : Int) < Int.ofNat p1.den * Int.ofNat q1.den := Int.mul_pos hp1 hq1
      have hL : p1.num * Int.ofNat q1.den * (Int.ofNat p2.den * Int.ofNat q2.den) =
          p2.num * Int.ofNat q2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
        calc p1.num * Int.ofNat q1.den * (Int.ofNat p2.den * Int.ofNat q2.den)
            = (p1.num * Int.ofNat p2.den) * (Int.ofNat q1.den * Int.ofNat q2.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat q1.den),
                    Int.mul_comm (Int.ofNat q1.den) (Int.ofNat p2.den),
                    Int.mul_assoc (Int.ofNat p2.den), ← Int.mul_assoc]
          _ = (p2.num * Int.ofNat p1.den) * (Int.ofNat q1.den * Int.ofNat q2.den) := by rw [hp]
          _ = p2.num * Int.ofNat q2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
                rw [Int.mul_comm (Int.ofNat q1.den) (Int.ofNat q2.den),
                    Int.mul_assoc, ← Int.mul_assoc (Int.ofNat p1.den),
                    Int.mul_comm (Int.ofNat p1.den) (Int.ofNat q2.den),
                    Int.mul_assoc (Int.ofNat q2.den), ← Int.mul_assoc]
      have hR : q1.num * Int.ofNat p1.den * (Int.ofNat p2.den * Int.ofNat q2.den) =
          q2.num * Int.ofNat p2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
        calc q1.num * Int.ofNat p1.den * (Int.ofNat p2.den * Int.ofNat q2.den)
            = (q1.num * Int.ofNat q2.den) * (Int.ofNat p1.den * Int.ofNat p2.den) := by
                rw [Int.mul_comm (Int.ofNat p2.den) (Int.ofNat q2.den),
                    Int.mul_assoc, ← Int.mul_assoc (Int.ofNat p1.den),
                    Int.mul_comm (Int.ofNat p1.den) (Int.ofNat q2.den),
                    Int.mul_assoc (Int.ofNat q2.den), ← Int.mul_assoc]
          _ = (q2.num * Int.ofNat q1.den) * (Int.ofNat p1.den * Int.ofNat p2.den) := by rw [hq]
          _ = q2.num * Int.ofNat p2.den * (Int.ofNat p1.den * Int.ofNat q1.den) := by
                rw [Int.mul_comm (Int.ofNat p1.den) (Int.ofNat p2.den),
                    Int.mul_assoc, ← Int.mul_assoc (Int.ofNat q1.den),
                    Int.mul_comm (Int.ofNat q1.den) (Int.ofNat p2.den),
                    Int.mul_assoc (Int.ofNat p2.den), ← Int.mul_assoc,
                    Int.mul_comm (Int.ofNat q1.den) (Int.ofNat p1.den)]
      apply propext
      constructor
      · intro h
        have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos12)
        rw [hL, hR] at hm
        exact Int.le_of_mul_le_mul_right hm hpos11
      · intro h
        have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos11)
        rw [← hL, ← hR] at hm
        exact Int.le_of_mul_le_mul_right hm hpos12

def QRat.lt (x y : QRat) : Prop := QRat.le x y ∧ x ≠ y

structure QComplex where
  re : QRat
  im : QRat

def QComplex.zero : QComplex := ⟨QRat.zero, QRat.zero⟩
def QComplex.one : QComplex := ⟨QRat.one, QRat.zero⟩
def QComplex.ofRat (r : QRat) : QComplex := ⟨r, QRat.zero⟩

def QComplex.add (z w : QComplex) : QComplex :=
  ⟨QRat.add z.re w.re, QRat.add z.im w.im⟩

def QComplex.mul (z w : QComplex) : QComplex :=
  ⟨QRat.sub (QRat.mul z.re w.re) (QRat.mul z.im w.im),
   QRat.add (QRat.mul z.re w.im) (QRat.mul z.im w.re)⟩

def QComplex.conj (z : QComplex) : QComplex :=
  ⟨z.re, QRat.neg z.im⟩

/-! ## 2. Unital C*-Algebras over ℚ[i] -/

structure CStarAlg where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : QComplex → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  star : Carrier → Carrier
  IsPos : Carrier → Prop
  normSq : Carrier → QRat
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  smul_one : ∀ a, smul QComplex.one a = a
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (QComplex.add c d) a = add (smul c a) (smul d a)
  smul_mul_assoc : ∀ c d a, smul (QComplex.mul c d) a = smul c (smul d a)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_mul_left : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  smul_mul_right : ∀ c a b, mul a (smul c b) = smul c (mul a b)
  star_invol : ∀ a, star (star a) = a
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_smul : ∀ c a, star (smul c a) = smul (QComplex.conj c) (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_one : star one = one
  pos_star_mul : ∀ a, IsPos (mul (star a) a)
  pos_add : ∀ a b, IsPos a → IsPos b → IsPos (add a b)
  pos_smul : ∀ r a, QRat.le QRat.zero r → IsPos a → IsPos (smul (QComplex.ofRat r) a)
  pos_conj : ∀ a b, IsPos a → IsPos (mul (mul (star b) a) b)
  normSq_nonneg : ∀ a, QRat.le QRat.zero (normSq a)
  normSq_zero_iff : ∀ a, normSq a = QRat.zero ↔ a = zero
  normSq_star : ∀ a, normSq (star a) = normSq a
  normSq_mul_le : ∀ a b, QRat.le (normSq (mul a b)) (QRat.mul (normSq a) (normSq b))
  normSq_cstar : ∀ a, normSq (mul (star a) a) = QRat.mul (normSq a) (normSq a)
  star_mul_le_normSq : ∀ a,
    IsPos (add (smul (QComplex.ofRat (normSq a)) one) (neg (mul (star a) a)))
  pos_upper_bound : ∀ a, IsPos a →
    ∃ C : QRat, QRat.le QRat.zero C ∧ IsPos (add (smul (QComplex.ofRat C) one) (neg a))

/-! ## 3. Graded Pre-Hilbert Spaces, Compact Operators, and Fredholm Modules -/

structure PreHilbert where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : QComplex → Carrier → Carrier
  grading : Carrier → Carrier
  inner : Carrier → Carrier → QComplex
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_one : ∀ x, smul QComplex.one x = x
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (QComplex.add c d) x = add (smul c x) (smul d x)
  smul_mul_assoc : ∀ c d x, smul (QComplex.mul c d) x = smul c (smul d x)
  grading_add : ∀ x y, grading (add x y) = add (grading x) (grading y)
  grading_smul : ∀ c x, grading (smul c x) = smul c (grading x)
  grading_invol : ∀ x, grading (grading x) = x
  grading_unitary : ∀ x y, inner (grading x) (grading y) = inner x y
  inner_add_right : ∀ x y z, inner x (add y z) = QComplex.add (inner x y) (inner x z)
  inner_smul_right : ∀ c x y, inner x (smul c y) = QComplex.mul c (inner x y)
  inner_conj : ∀ x y, QComplex.conj (inner x y) = inner y x
  inner_self_im : ∀ x, (inner x x).im = QRat.zero
  inner_self_nonneg : ∀ x, QRat.le QRat.zero (inner x x).re
  inner_self_eq_zero : ∀ x, (inner x x).re = QRat.zero → x = zero

structure BoundedOp (H : PreHilbert) where
  toFun : H.Carrier → H.Carrier
  adj : H.Carrier → H.Carrier
  map_add : ∀ x y, toFun (H.add x y) = H.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (H.smul c x) = H.smul c (toFun x)
  adj_spec : ∀ x y, H.inner (toFun x) y = H.inner x (adj y)
  bounded : ∃ C : QRat, QRat.le QRat.zero C ∧
    ∀ x, QRat.le (H.inner (toFun x) (toFun x)).re (QRat.mul C (H.inner x x).re)

def FiniteRankSum (H : PreHilbert) : List (H.Carrier × H.Carrier) → H.Carrier → H.Carrier
  | [], _ => H.zero
  | (u, v) :: rest, z => H.add (H.smul (H.inner v z) u) (FiniteRankSum H rest z)

def IsCompactH (H : PreHilbert) (T : H.Carrier → H.Carrier) : Prop :=
  ∀ eps : QRat, QRat.lt QRat.zero eps →
    ∃ pairs : List (H.Carrier × H.Carrier),
      ∀ z : H.Carrier,
        let d := H.add (T z) (H.neg (FiniteRankSum H pairs z))
        QRat.le (H.inner d d).re (QRat.mul eps (H.inner z z).re)

def LinCombH (H : PreHilbert) : List (QComplex × H.Carrier) → H.Carrier
  | [] => H.zero
  | (c, v) :: rest => H.add (H.smul c v) (LinCombH H rest)

def HasFinSpan (H : PreHilbert) : Prop :=
  ∃ basis : List H.Carrier,
    ∀ x : H.Carrier, ∃ coeffs : List QComplex,
      coeffs.length = basis.length ∧ x = LinCombH H (coeffs.zip basis)

def HasInfOrthog (H : PreHilbert) : Prop :=
  ∃ e : Nat → H.Carrier,
    (∀ n, QRat.lt QRat.zero (H.inner (e n) (e n)).re) ∧
    (∀ m n, m ≠ n → H.inner (e m) (e n) = QComplex.zero)

structure FredholmModule (A : CStarAlg) where
  space : PreHilbert
  rep : A.Carrier → BoundedOp space
  opF : BoundedOp space
  rep_one : ∀ x, (rep A.one).toFun x = x
  rep_add : ∀ a b x, (rep (A.add a b)).toFun x = space.add ((rep a).toFun x) ((rep b).toFun x)
  rep_smul : ∀ c a x, (rep (A.smul c a)).toFun x = space.smul c ((rep a).toFun x)
  rep_mul : ∀ a b x, (rep (A.mul a b)).toFun x = (rep a).toFun ((rep b).toFun x)
  rep_star : ∀ a x, (rep (A.star a)).toFun x = (rep a).adj x
  rep_even : ∀ a x, (rep a).toFun (space.grading x) = space.grading ((rep a).toFun x)
  opF_odd : ∀ x, opF.toFun (space.grading x) = space.neg (space.grading (opF.toFun x))
  comm_compact : ∀ a,
    IsCompactH space (fun x =>
      space.add ((rep a).toFun (opF.toFun x)) (space.neg (opF.toFun ((rep a).toFun x))))
  sq_compact : ∀ a,
    IsCompactH space (fun x =>
      (rep a).toFun (space.add (opF.toFun (opF.toFun x)) (space.neg x)))
  sa_compact : ∀ a,
    IsCompactH space (fun x =>
      (rep a).toFun (space.add (opF.toFun x) (space.neg (opF.adj x))))

def IsDegenerateFredholm {A : CStarAlg} (M : FredholmModule A) : Prop :=
  (∀ a x, (M.rep a).toFun (M.opF.toFun x) = M.opF.toFun ((M.rep a).toFun x)) ∧
  (∀ a x, (M.rep a).toFun (M.opF.toFun (M.opF.toFun x)) = (M.rep a).toFun x) ∧
  (∀ a x, (M.rep a).toFun (M.opF.toFun x) = (M.rep a).toFun (M.opF.adj x))

/-! ## 4. Graded Hilbert B-Modules and Kasparov (A, B)-Cycles -/

structure HilbertMod (B : CStarAlg) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smulC : QComplex → Carrier → Carrier
  smulB : Carrier → B.Carrier → Carrier
  grading : Carrier → Carrier
  inner : Carrier → Carrier → B.Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smulC_one : ∀ x, smulC QComplex.one x = x
  smulC_add : ∀ c x y, smulC c (add x y) = add (smulC c x) (smulC c y)
  add_smulC : ∀ c d x, smulC (QComplex.add c d) x = add (smulC c x) (smulC d x)
  smulC_mul_assoc : ∀ c d x, smulC (QComplex.mul c d) x = smulC c (smulC d x)
  smulB_one : ∀ x, smulB x B.one = x
  smulB_add_left : ∀ x y b, smulB (add x y) b = add (smulB x b) (smulB y b)
  smulB_add_right : ∀ x a b, smulB x (B.add a b) = add (smulB x a) (smulB x b)
  smulB_mul : ∀ x a b, smulB x (B.mul a b) = smulB (smulB x a) b
  smulB_smulC : ∀ c x b, smulB (smulC c x) b = smulC c (smulB x b)
  smulB_smulC_right : ∀ c x b, smulB x (B.smul c b) = smulC c (smulB x b)
  grading_add : ∀ x y, grading (add x y) = add (grading x) (grading y)
  grading_smulC : ∀ c x, grading (smulC c x) = smulC c (grading x)
  grading_smulB : ∀ x b, grading (smulB x b) = smulB (grading x) b
  grading_invol : ∀ x, grading (grading x) = x
  grading_unitary : ∀ x y, inner (grading x) (grading y) = inner x y
  inner_add_right : ∀ x y z, inner x (add y z) = B.add (inner x y) (inner x z)
  inner_smulC_right : ∀ c x y, inner x (smulC c y) = B.smul c (inner x y)
  inner_smulB_right : ∀ x y b, inner x (smulB y b) = B.mul (inner x y) b
  inner_star : ∀ x y, B.star (inner x y) = inner y x
  inner_pos : ∀ x, B.IsPos (inner x x)
  inner_eq_zero : ∀ x, inner x x = B.zero → x = zero
  cauchy_bound : ∀ y, ∃ C : QRat, QRat.le QRat.zero C ∧
    ∀ z, B.IsPos (B.add (B.smul (QComplex.ofRat C) (inner z z))
      (B.neg (B.mul (B.star (inner y z)) (inner y z))))

structure AdjointableOp {B : CStarAlg} (E : HilbertMod B) where
  toFun : E.Carrier → E.Carrier
  adj : E.Carrier → E.Carrier
  map_add : ∀ x y, toFun (E.add x y) = E.add (toFun x) (toFun y)
  map_smulC : ∀ c x, toFun (E.smulC c x) = E.smulC c (toFun x)
  map_smulB : ∀ x b, toFun (E.smulB x b) = E.smulB (toFun x) b
  adj_spec : ∀ x y, E.inner (toFun x) y = E.inner x (adj y)
  bounded : ∃ C : QRat, QRat.le QRat.zero C ∧
    ∀ x, B.IsPos (B.add (B.smul (QComplex.ofRat C) (E.inner x x))
      (B.neg (E.inner (toFun x) (toFun x))))

def FiniteRankSumB {B : CStarAlg} (E : HilbertMod B) :
    List (E.Carrier × E.Carrier) → E.Carrier → E.Carrier
  | [], _ => E.zero
  | (x, y) :: rest, z => E.add (E.smulB x (E.inner y z)) (FiniteRankSumB E rest z)

def IsCompactB {B : CStarAlg} (E : HilbertMod B) (T : E.Carrier → E.Carrier) : Prop :=
  ∀ eps : QRat, QRat.lt QRat.zero eps →
    ∃ pairs : List (E.Carrier × E.Carrier),
      ∀ z : E.Carrier,
        let d := E.add (T z) (E.neg (FiniteRankSumB E pairs z))
        B.IsPos (B.add (B.smul (QComplex.ofRat eps) (E.inner z z)) (B.neg (E.inner d d)))

structure KasparovCycle (A B : CStarAlg) where
  mod : HilbertMod B
  rep : A.Carrier → AdjointableOp mod
  opF : AdjointableOp mod
  rep_one : ∀ x, (rep A.one).toFun x = x
  rep_add : ∀ a b x, (rep (A.add a b)).toFun x = mod.add ((rep a).toFun x) ((rep b).toFun x)
  rep_smul : ∀ c a x, (rep (A.smul c a)).toFun x = mod.smulC c ((rep a).toFun x)
  rep_mul : ∀ a b x, (rep (A.mul a b)).toFun x = (rep a).toFun ((rep b).toFun x)
  rep_star : ∀ a x, (rep (A.star a)).toFun x = (rep a).adj x
  rep_even : ∀ a x, (rep a).toFun (mod.grading x) = mod.grading ((rep a).toFun x)
  opF_odd : ∀ x, opF.toFun (mod.grading x) = mod.neg (mod.grading (opF.toFun x))
  comm_compact : ∀ a,
    IsCompactB mod (fun x =>
      mod.add ((rep a).toFun (opF.toFun x)) (mod.neg (opF.toFun ((rep a).toFun x))))
  sq_compact : ∀ a,
    IsCompactB mod (fun x =>
      (rep a).toFun (mod.add (opF.toFun (opF.toFun x)) (mod.neg x)))
  sa_compact : ∀ a,
    IsCompactB mod (fun x =>
      (rep a).toFun (mod.add (opF.toFun x) (mod.neg (opF.adj x))))

def IsDegenerateCycle {A B : CStarAlg} (C : KasparovCycle A B) : Prop :=
  (∀ a x, (C.rep a).toFun (C.opF.toFun x) = C.opF.toFun ((C.rep a).toFun x)) ∧
  (∀ a x, (C.rep a).toFun (C.opF.toFun (C.opF.toFun x)) = (C.rep a).toFun x) ∧
  (∀ a x, (C.rep a).toFun (C.opF.toFun x) = (C.rep a).toFun (C.opF.adj x))

/-! ## 5. States, Characters, Finite-Dimensional *-Representations, and Pushforwards -/

structure State (B : CStarAlg) where
  eval : B.Carrier → QComplex
  map_add : ∀ a b, eval (B.add a b) = QComplex.add (eval a) (eval b)
  map_smul : ∀ c a, eval (B.smul c a) = QComplex.mul c (eval a)
  map_one : eval B.one = QComplex.one
  map_star : ∀ a, eval (B.star a) = QComplex.conj (eval a)
  pos_im : ∀ a, B.IsPos a → (eval a).im = QRat.zero
  pos_re : ∀ a, B.IsPos a → QRat.le QRat.zero (eval a).re

def IsTracial {B : CStarAlg} (τ : State B) : Prop :=
  ∀ a b, τ.eval (B.mul a b) = τ.eval (B.mul b a)

def IsFaithful {B : CStarAlg} (τ : State B) : Prop :=
  ∀ a, τ.eval (B.mul (B.star a) a) = QComplex.zero → a = B.zero

structure Character (B : CStarAlg) extends State B where
  map_mul : ∀ a b, eval (B.mul a b) = QComplex.mul (eval a) (eval b)

structure StarRep (B : CStarAlg) (V : PreHilbert) where
  act : B.Carrier → BoundedOp V
  act_one : ∀ v, (act B.one).toFun v = v
  act_add : ∀ a b v, (act (B.add a b)).toFun v = V.add ((act a).toFun v) ((act b).toFun v)
  act_smul : ∀ c a v, (act (B.smul c a)).toFun v = V.smul c ((act a).toFun v)
  act_mul : ∀ a b v, (act (B.mul a b)).toFun v = (act a).toFun ((act b).toFun v)
  act_star : ∀ a v, (act (B.star a)).toFun v = (act a).adj v
  act_pos : ∀ a v, B.IsPos a →
    (V.inner v ((act a).toFun v)).im = QRat.zero ∧
    QRat.le QRat.zero (V.inner v ((act a).toFun v)).re

structure FinDimRep (B : CStarAlg) where
  space : PreHilbert
  rep : StarRep B space
  fin_dim : HasFinSpan space

def IsGNSPushforward {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    (H : PreHilbert) (Φ : E.Carrier → H.Carrier) : Prop :=
  (∀ h, ∃ x, Φ x = h) ∧
  (∀ x y, Φ (E.add x y) = H.add (Φ x) (Φ y)) ∧
  (∀ c x, Φ (E.smulC c x) = H.smul c (Φ x)) ∧
  (∀ x, Φ (E.grading x) = H.grading (Φ x)) ∧
  (∀ x y, H.inner (Φ x) (Φ y) = τ.eval (E.inner x y))

def IsGNSOfAlg (B : CStarAlg) (τ : State B)
    (H : PreHilbert) (Φ : B.Carrier → H.Carrier) : Prop :=
  (∀ h, ∃ b, Φ b = h) ∧
  (∀ a b, Φ (B.add a b) = H.add (Φ a) (Φ b)) ∧
  (∀ c b, Φ (B.smul c b) = H.smul c (Φ b)) ∧
  (∀ a b, H.inner (Φ a) (Φ b) = τ.eval (B.mul (B.star a) b))

def IsInternalTensorProd {B : CStarAlg} (E : HilbertMod B) (V : PreHilbert)
    (π : StarRep B V) (H : PreHilbert) (Φ : E.Carrier → V.Carrier → H.Carrier) : Prop :=
  (∀ h, ∃ pairs : List (E.Carrier × V.Carrier),
    h = pairs.foldr (fun p acc => H.add (Φ p.1 p.2) acc) H.zero) ∧
  (∀ x y v, Φ (E.add x y) v = H.add (Φ x v) (Φ y v)) ∧
  (∀ x v w, Φ x (V.add v w) = H.add (Φ x v) (Φ x w)) ∧
  (∀ c x v, Φ (E.smulC c x) v = H.smul c (Φ x v)) ∧
  (∀ c x v, Φ x (V.smul c v) = H.smul c (Φ x v)) ∧
  (∀ x b v, Φ (E.smulB x b) v = Φ x ((π.act b).toFun v)) ∧
  (∀ x v, H.grading (Φ x v) = Φ (E.grading x) v) ∧
  (∀ x y v w, H.inner (Φ x v) (Φ y w) = V.inner v ((π.act (E.inner x y)).toFun w))

def StatePushforwardValid (B : CStarAlg) (τ : State B) : Prop :=
  ∀ (A : CStarAlg) (C : KasparovCycle A B),
    ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → M.space.Carrier),
      IsGNSPushforward C.mod τ M.space Φ ∧
      (∀ a x, (M.rep a).toFun (Φ x) = Φ ((C.rep a).toFun x)) ∧
      (∀ x, M.opF.toFun (Φ x) = Φ (C.opF.toFun x))

/-! ## 6. Concrete C*-Algebra Witness: Eventually-Constant Sequences c₀⁺(ℕ) -/

structure EvConstRaw where
  seq : Nat → QComplex
  bound : Nat
  limit : QComplex
  is_const : ∀ n, bound ≤ n → seq n = limit

def EvConstRaw.equiv (f g : EvConstRaw) : Prop :=
  ∀ n, f.seq n = g.seq n

def evConstSetoid : Setoid EvConstRaw where
  r := EvConstRaw.equiv
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h1 h2 n => (h1 n).trans (h2 n)⟩

abbrev EvConstCarrier := Quotient evConstSetoid

def EvConstCarrier.eval (f : EvConstCarrier) (n : Nat) : QComplex :=
  Quotient.liftOn f (fun r => r.seq n) fun _ _ h => h n

def pow2Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2Nat n

def invPow2 (n : Nat) : QRat :=
  let rec pos : ∀ k, 0 < pow2Nat k
    | 0 => Nat.zero_lt_one
    | k + 1 => Nat.mul_pos (Nat.succ_pos 1) (pos k)
  QRat.mk 1 (pow2Nat n) (pos n)

def weightedPrefixSum (f : Nat → QComplex) : Nat → QComplex
  | 0 => QComplex.zero
  | n + 1 => QComplex.add (weightedPrefixSum f n)
      (QComplex.mul (QComplex.ofRat (invPow2 (n + 1))) (f n))

def EvConstTraceVal (r : EvConstRaw) : QComplex :=
  QComplex.add (weightedPrefixSum r.seq r.bound)
    (QComplex.mul (QComplex.ofRat (invPow2 r.bound)) r.limit)

/-! ## 7. Main Theorem -/

theorem main :
    -- (1) Finite-dimensional *-representation lift (Kasparov product lift)
    (∀ (A B : CStarAlg) (π : FinDimRep B) (C : KasparovCycle A B),
      ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → π.space.Carrier → M.space.Carrier),
        IsInternalTensorProd C.mod π.space π.rep M.space Φ ∧
        (∀ a x v, (M.rep a).toFun (Φ x v) = Φ ((C.rep a).toFun x) v) ∧
        (∀ x v, M.opF.toFun (Φ x v) = Φ (C.opF.toFun x) v) ∧
        (IsDegenerateCycle C → IsDegenerateFredholm M)) ∧
    -- (2) Character pushforward maps rank-1 B-compact operators to rank-1 operators
    (∀ (A B : CStarAlg) (χ : Character B) (C : KasparovCycle A B),
      ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → M.space.Carrier),
        IsGNSPushforward C.mod χ.toState M.space Φ ∧
        (∀ a x, (M.rep a).toFun (Φ x) = Φ ((C.rep a).toFun x)) ∧
        (∀ x, M.opF.toFun (Φ x) = Φ (C.opF.toFun x)) ∧
        (∀ x y z, Φ (C.mod.smulB x (C.mod.inner y z)) =
          M.space.smul (M.space.inner (Φ y) (Φ z)) (Φ x))) ∧
    -- (3) GNS pushforward H_τ(E) is unitarily equivalent to E ⊗_{π_τ} L²(B, τ)
    (∀ (B : CStarAlg) (τ : State B) (E : HilbertMod B),
      ∃ (L2 Hτ : PreHilbert) (ι : B.Carrier → L2.Carrier) (πτ : StarRep B L2)
        (Φτ : E.Carrier → Hτ.Carrier) (Ψ : E.Carrier → L2.Carrier → Hτ.Carrier),
        IsGNSOfAlg B τ L2 ι ∧
        (∀ a b, (πτ.act a).toFun (ι b) = ι (B.mul a b)) ∧
        IsGNSPushforward E τ Hτ Φτ ∧
        IsInternalTensorProd E L2 πτ Hτ Ψ ∧
        (∀ x b, Ψ x (ι b) = Φτ (E.smulB x b)) ∧
        (∀ (T : AdjointableOp E), ∃ (Tτ : BoundedOp Hτ),
          (∀ x, Tτ.toFun (Φτ x) = Φτ (T.toFun x)) ∧
          (∀ x v, Tτ.toFun (Ψ x v) = Ψ (T.toFun x) v))) ∧
    -- (4) Sharp finite-dimensionality criterion for state/trace pushforward
    (∀ (B : CStarAlg) (τ : State B) (L2 : PreHilbert) (ι : B.Carrier → L2.Carrier),
      IsGNSOfAlg B τ L2 ι →
      (HasFinSpan L2 → StatePushforwardValid B τ) ∧
      (HasInfOrthog L2 → ¬ StatePushforwardValid B τ) ∧
      ¬ (HasFinSpan L2 ∧ HasInfOrthog L2)) ∧
    -- (5) Concrete C*-algebra witness c₀⁺(ℕ): character succeeds, faithful trace fails
    (∃ (B : CStarAlg) (e : EvConstCarrier → B.Carrier) (eInv : B.Carrier → EvConstCarrier)
      (χ₀ : Character B) (τ : State B),
      (∀ f, eInv (e f) = f) ∧
      (∀ b, e (eInv b) = b) ∧
      (∀ f g n, EvConstCarrier.eval (eInv (B.add (e f) (e g))) n =
        QComplex.add (EvConstCarrier.eval f n) (EvConstCarrier.eval g n)) ∧
      (∀ f g n, EvConstCarrier.eval (eInv (B.mul (e f) (e g))) n =
        QComplex.mul (EvConstCarrier.eval f n) (EvConstCarrier.eval g n)) ∧
      (∀ f n, EvConstCarrier.eval (eInv (B.star (e f))) n =
        QComplex.conj (EvConstCarrier.eval f n)) ∧
      (∀ f, χ₀.eval (e f) = EvConstCarrier.eval f 0) ∧
      (∀ r : EvConstRaw, τ.eval (e (Quotient.mk evConstSetoid r)) = EvConstTraceVal r) ∧
      IsTracial τ ∧
      IsFaithful τ ∧
      StatePushforwardValid B χ₀.toState ∧
      ¬ StatePushforwardValid B τ) := by
  sorry

end OMA.S_mo_328397
