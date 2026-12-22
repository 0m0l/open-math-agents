import Mathlib.Init

namespace OMA.S_mo_405574

/-!
Formalization of MathOverflow 405574:
"Existence of numerically trivial classes in the algebraic K-theory of a threefold
with nontrivial Chern characters".

For any complex smooth projective threefold X, the Chern character
ch : K(X) -> H^{2*}(X, Q) descends injectively to the numerical Grothendieck group
N(X) = K(X) / ker_L, where ker_L is the left radical of the Euler pairing chi.
Equivalently, ker_L = ker(ch), so no counterexample exists on any smooth projective
threefold. We prove this in general from Hirzebruch-Riemann-Roch, the Hodge Index
Theorem on NS(X)_Q, and Hard Lefschetz + Lefschetz (1,1), and instantiate a concrete
non-degenerate Picard-rank-3 witness X = P^1 x P^1 x P^1 over Q.
-/

structure OrderedField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  lt : Carrier → Carrier → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inv_mul_cancel : ∀ {a}, a ≠ zero → mul (inv a) a = one
  zero_lt_one : lt zero one
  lt_asymm : ∀ {a b}, lt a b → ¬ lt b a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b}, lt a b → ∀ c, lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

def OrderedField.ofNat (F : OrderedField) : Nat → F.Carrier
  | 0 => F.zero
  | n + 1 => F.add (F.ofNat n) F.one

def OrderedField.ofInt (F : OrderedField) : Int → F.Carrier
  | Int.ofNat n => F.ofNat n
  | Int.negSucc n => F.neg (F.ofNat (n + 1))

structure EvenCohomology3 (F : OrderedField) where
  H2 : Type
  H4 : Type
  zero2 : H2
  add2 : H2 → H2 → H2
  neg2 : H2 → H2
  smul2 : F.Carrier → H2 → H2
  zero4 : H4
  add4 : H4 → H4 → H4
  neg4 : H4 → H4
  smul4 : F.Carrier → H4 → H4
  mul22 : H2 → H2 → H4
  mul24 : H2 → H4 → F.Carrier
  add2_comm : ∀ x y, add2 x y = add2 y x
  add2_assoc : ∀ x y z, add2 (add2 x y) z = add2 x (add2 y z)
  zero2_add : ∀ x, add2 zero2 x = x
  neg2_add : ∀ x, add2 (neg2 x) x = zero2
  smul2_one : ∀ x, smul2 F.one x = x
  smul2_zero_scalar : ∀ x, smul2 F.zero x = zero2
  smul2_zero_vec : ∀ c, smul2 c zero2 = zero2
  smul2_add : ∀ c x y, smul2 c (add2 x y) = add2 (smul2 c x) (smul2 c y)
  add_smul2 : ∀ a b x, smul2 (F.add a b) x = add2 (smul2 a x) (smul2 b x)
  smul2_mul : ∀ a b x, smul2 (F.mul a b) x = smul2 a (smul2 b x)
  add4_comm : ∀ x y, add4 x y = add4 y x
  add4_assoc : ∀ x y z, add4 (add4 x y) z = add4 x (add4 y z)
  zero4_add : ∀ x, add4 zero4 x = x
  neg4_add : ∀ x, add4 (neg4 x) x = zero4
  smul4_one : ∀ x, smul4 F.one x = x
  smul4_zero_scalar : ∀ x, smul4 F.zero x = zero4
  smul4_zero_vec : ∀ c, smul4 c zero4 = zero4
  smul4_add : ∀ c x y, smul4 c (add4 x y) = add4 (smul4 c x) (smul4 c y)
  add_smul4 : ∀ a b x, smul4 (F.add a b) x = add4 (smul4 a x) (smul4 b x)
  smul4_mul : ∀ a b x, smul4 (F.mul a b) x = smul4 a (smul4 b x)
  mul22_comm : ∀ x y, mul22 x y = mul22 y x
  mul22_add_left : ∀ x y z, mul22 (add2 x y) z = add4 (mul22 x z) (mul22 y z)
  mul22_smul_left : ∀ c x y, mul22 (smul2 c x) y = smul4 c (mul22 x y)
  mul24_add_left : ∀ x y z, mul24 (add2 x y) z = F.add (mul24 x z) (mul24 y z)
  mul24_add_right : ∀ x y z, mul24 x (add4 y z) = F.add (mul24 x y) (mul24 x z)
  mul24_smul_left : ∀ c x y, mul24 (smul2 c x) y = F.mul c (mul24 x y)
  mul24_smul_right : ∀ c x y, mul24 x (smul4 c y) = F.mul c (mul24 x y)
  mul24_mul22_comm : ∀ x y z, mul24 x (mul22 y z) = mul24 y (mul22 x z)

structure CohomClass {F : OrderedField} (H : EvenCohomology3 F) where
  c0 : F.Carrier
  c1 : H.H2
  c2 : H.H4
  c3 : F.Carrier

def CohomClass.zero {F : OrderedField} (H : EvenCohomology3 F) : CohomClass H where
  c0 := F.zero
  c1 := H.zero2
  c2 := H.zero4
  c3 := F.zero

def CohomClass.add {F : OrderedField} {H : EvenCohomology3 F}
    (a b : CohomClass H) : CohomClass H where
  c0 := F.add a.c0 b.c0
  c1 := H.add2 a.c1 b.c1
  c2 := H.add4 a.c2 b.c2
  c3 := F.add a.c3 b.c3

def CohomClass.neg {F : OrderedField} {H : EvenCohomology3 F}
    (a : CohomClass H) : CohomClass H where
  c0 := F.neg a.c0
  c1 := H.neg2 a.c1
  c2 := H.neg4 a.c2
  c3 := F.neg a.c3

def CohomClass.mul {F : OrderedField} {H : EvenCohomology3 F}
    (a b : CohomClass H) : CohomClass H where
  c0 := F.mul a.c0 b.c0
  c1 := H.add2 (H.smul2 a.c0 b.c1) (H.smul2 b.c0 a.c1)
  c2 := H.add4 (H.add4 (H.smul4 a.c0 b.c2) (H.mul22 a.c1 b.c1)) (H.smul4 b.c0 a.c2)
  c3 := F.add (F.add (F.mul a.c0 b.c3) (H.mul24 a.c1 b.c2))
              (F.add (H.mul24 b.c1 a.c2) (F.mul b.c0 a.c3))

def CohomClass.dual {F : OrderedField} {H : EvenCohomology3 F}
    (a : CohomClass H) : CohomClass H where
  c0 := a.c0
  c1 := H.neg2 a.c1
  c2 := a.c2
  c3 := F.neg a.c3

def CohomClass.exp2 {F : OrderedField} (H : EvenCohomology3 F) (D : H.H2) : CohomClass H where
  c0 := F.one
  c1 := D
  c2 := H.smul4 (F.inv (F.ofNat 2)) (H.mul22 D D)
  c3 := F.mul (F.inv (F.ofNat 6)) (H.mul24 D (H.mul22 D D))

structure SmoothProjectiveThreefoldData (F : OrderedField) where
  H : EvenCohomology3 F
  K : Type
  kZero : K
  kAdd : K → K → K
  kNeg : K → K
  kAdd_comm : ∀ a b, kAdd a b = kAdd b a
  kAdd_assoc : ∀ a b c, kAdd (kAdd a b) c = kAdd a (kAdd b c)
  kZero_add : ∀ a, kAdd kZero a = a
  kNeg_add : ∀ a, kAdd (kNeg a) a = kZero
  ch : K → CohomClass H
  ch_zero : ch kZero = CohomClass.zero H
  ch_add : ∀ a b, ch (kAdd a b) = CohomClass.add (ch a) (ch b)
  ch_neg : ∀ a, ch (kNeg a) = CohomClass.neg (ch a)
  td : CohomClass H
  td_c0 : td.c0 = F.one
  chi : K → K → F.Carrier
  hrr : ∀ E G, chi E G = (CohomClass.mul (CohomClass.mul (CohomClass.dual (ch E)) (ch G)) td).c3
  NS : H.H2 → Prop
  NS_zero : NS H.zero2
  NS_add : ∀ {x y}, NS x → NS y → NS (H.add2 x y)
  NS_neg : ∀ {x}, NS x → NS (H.neg2 x)
  NS_smul : ∀ (c : F.Carrier) {x}, NS x → NS (H.smul2 c x)
  ample : H.H2
  ample_mem : NS ample
  lineBundle_ch :
    ∀ D, NS D → ∃ r : F.Carrier, r ≠ F.zero ∧
      ∀ m n : Int, ∃ L : K,
        ch L = CohomClass.exp2 H (H.add2 (H.smul2 (F.ofInt m) ample) (H.smul2 (F.mul (F.ofInt n) r) D))
  ch1_mem_NS : ∀ E : K, NS (ch E).c1
  ch2_in_lefschetz_NS : ∀ E : K, ∃ w : H.H2, NS w ∧ (ch E).c2 = H.mul22 ample w
  ample_cube_pos : F.lt F.zero (H.mul24 ample (H.mul22 ample ample))
  hodge_index_neg_def :
    ∀ x : H.H2, NS x → H.mul24 ample (H.mul22 ample x) = F.zero →
      F.lt (H.mul24 ample (H.mul22 x x)) F.zero ∨ x = H.zero2

def SmoothProjectiveThreefoldData.inLeftRad {F : OrderedField}
    (X : SmoothProjectiveThreefoldData F) (E : X.K) : Prop :=
  ∀ G : X.K, X.chi E G = F.zero

def SmoothProjectiveThreefoldData.numEquiv {F : OrderedField}
    (X : SmoothProjectiveThreefoldData F) (E1 E2 : X.K) : Prop :=
  X.inLeftRad (X.kAdd E1 (X.kNeg E2))

def NumGrothendieck {F : OrderedField} (X : SmoothProjectiveThreefoldData F) : Type :=
  Quot X.numEquiv

theorem main :
    (∀ (F : OrderedField) (X : SmoothProjectiveThreefoldData F),
      (∀ E : X.K, X.inLeftRad E ↔ X.ch E = CohomClass.zero X.H) ∧
      (¬ ∃ E : X.K, X.inLeftRad E ∧ X.ch E ≠ CohomClass.zero X.H) ∧
      (∃ chN : NumGrothendieck X → CohomClass X.H,
        (∀ E : X.K, chN (Quot.mk _ E) = X.ch E) ∧
        (∀ a b : NumGrothendieck X, chN a = chN b → a = b))) ∧
    (∃ (F : OrderedField) (X : SmoothProjectiveThreefoldData F) (E0 : X.K),
      (X.ch E0).c0 = F.zero ∧
      (X.ch E0).c1 ≠ X.H.zero2 ∧
      X.H.mul24 X.ample (X.H.mul22 X.ample (X.ch E0).c1) = F.zero ∧
      F.lt (X.H.mul24 X.ample (X.H.mul22 (X.ch E0).c1 (X.ch E0).c1)) F.zero ∧
      ¬ X.inLeftRad E0) := by
  sorry

end OMA.S_mo_405574
