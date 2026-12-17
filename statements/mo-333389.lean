import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-333389: Lifting of Curves in Characteristic Zero

Formalizes the lifting of morphisms f : A^1 -> G/H along a quotient pi : G -> G/H
by a closed reductive subgroup H <= G over an algebraically closed field of
characteristic zero:
1. Pullback H-torsor equivalence and uniqueness of lifts up to H-valued morphisms.
2. Triviality of H^1(X, H) from triviality on H^0 (connected component) and pi_0(H).
3. Constructive proof of K[t]^x = K^x for integral domains and explicit lifting of
   all morphisms A^1_K -> G_m / mu_n to G_m over an n-th-root-closed field K.
4. Sharp degree obstruction showing lifting fails on G_m = A^1 \ {0} for n >= 2.
-/

namespace OMA.S_mo_333389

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

/-- Quotient projection pi : G -> Q by a subgroup H <= G. -/
structure QuotientProj (G H : Grp) (Q : Type) where
  incl : H.carrier → G.carrier
  incl_inj : ∀ h1 h2 : H.carrier, incl h1 = incl h2 → h1 = h2
  pi : G.carrier → Q
  pi_eq_iff : ∀ g1 g2 : G.carrier, pi g1 = pi g2 ↔ ∃ h : H.carrier, G.mul g1 (incl h) = g2

/-- A pointed set modeling a non-abelian cohomology set H^1(X, -). -/
structure PointedSet where
  carrier : Type
  pt : carrier

/-- Exactness at the middle term of a sequence of pointed sets A -> B -> C. -/
structure ExactPointedSeq (A B C : PointedSet) where
  iota : A.carrier → B.carrier
  q : B.carrier → C.carrier
  iota_pt : iota A.pt = B.pt
  q_pt : q B.pt = C.pt
  exact : ∀ b : B.carrier, q b = C.pt → ∃ a : A.carrier, iota a = b

/-- A commutative integral domain with decidable equality to zero. -/
structure IntDomain where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_comm : ∀ a b : carrier, add a b = add b a
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : carrier, mul one a = a
  mul_one : ∀ a : carrier, mul a one = a
  mul_comm : ∀ a b : carrier, mul a b = mul b a
  left_distrib : ∀ a b c : carrier, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : carrier, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : carrier, mul zero a = zero
  mul_zero : ∀ a : carrier, mul a zero = zero
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b : carrier, mul a b = zero → a = zero ∨ b = zero
  decZero : ∀ a : carrier, Decidable (a = zero)

/-- Finite sum sum_{i < n} f(i) in an integral domain. -/
def finSum (D : IntDomain) (f : Nat → D.carrier) : Nat → D.carrier
  | 0 => D.zero
  | n + 1 => D.add (finSum D f n) (f n)

/-- Natural-number power in an integral domain. -/
def domPow (D : IntDomain) (x : D.carrier) : Nat → D.carrier
  | 0 => D.one
  | n + 1 => D.mul x (domPow D x n)

/-- A univariate polynomial over D represented by its coefficient sequence with a degree bound. -/
structure Poly (D : IntDomain) where
  coeff : Nat → D.carrier
  bound : Nat
  coeff_gt : ∀ i : Nat, bound < i → coeff i = D.zero

/-- Extensional equality of polynomials (agreeing on all coefficients). -/
def PolyEq {D : IntDomain} (p q : Poly D) : Prop :=
  ∀ i : Nat, p.coeff i = q.coeff i

/-- Constant polynomial c in D[t]. -/
def polyConst (D : IntDomain) (c : D.carrier) : Poly D where
  coeff := fun i => match i with | 0 => c | _ + 1 => D.zero
  bound := 0
  coeff_gt := fun i hi => by
    cases i with
    | zero => omega
    | succ _ => rfl

/-- Cauchy product of two polynomials in D[t]. -/
def polyMul (D : IntDomain) (p q : Poly D) : Poly D where
  coeff := fun k => finSum D (fun i => D.mul (p.coeff i) (q.coeff (k - i))) (k + 1)
  bound := p.bound + q.bound
  coeff_gt := fun k hk => by
    have hterm : ∀ i : Nat, i < k + 1 → D.mul (p.coeff i) (q.coeff (k - i)) = D.zero := by
      intro i hi
      cases Nat.lt_or_ge p.bound i with
      | inl hpi => rw [p.coeff_gt i hpi, D.zero_mul]
      | inr hle =>
        have hqi : q.bound < k - i := by omega
        rw [q.coeff_gt (k - i) hqi, D.mul_zero]
    have hsum : ∀ n : Nat, (∀ i : Nat, i < n → D.mul (p.coeff i) (q.coeff (k - i)) = D.zero) →
        finSum D (fun i => D.mul (p.coeff i) (q.coeff (k - i))) n = D.zero := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        change D.add (finSum D _ m) (D.mul (p.coeff m) (q.coeff (k - m))) = D.zero
        rw [ih (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m), D.zero_add]
    exact hsum (k + 1) hterm

/-- Natural-number power of a polynomial in D[t]. -/
def polyPow (D : IntDomain) (p : Poly D) : Nat → Poly D
  | 0 => polyConst D D.one
  | n + 1 => polyMul D p (polyPow D p n)

/-- A polynomial u is a unit in D[t] if there exists v with u * v = 1. -/
def IsPolyUnit (D : IntDomain) (u : Poly D) : Prop :=
  ∃ v : Poly D, PolyEq (polyMul D u v) (polyConst D D.one)

/-- A group equipped with an additive degree homomorphism L -> Int. -/
structure GradedUnitGrp (L : Grp) where
  deg : L.carrier → Int
  deg_one : deg L.one = 0
  deg_mul : ∀ a b : L.carrier, deg (L.mul a b) = deg a + deg b

theorem main :
    (∀ (G H : Grp) (Q X : Type) (P : QuotientProj G H Q) (f : X → Q),
      ((∃ f_lift : X → G.carrier, ∀ x : X, P.pi (f_lift x) = f x) ↔
        Nonempty (∀ x : X, { g : G.carrier // P.pi g = f x })) ∧
      (∀ f1 f2 : X → G.carrier,
        (∀ x : X, P.pi (f1 x) = f x) →
        (∀ x : X, P.pi (f2 x) = f x) →
        ∀ x : X, ∃ h : H.carrier, G.mul (f1 x) (P.incl h) = f2 x ∧
          ∀ h' : H.carrier, G.mul (f1 x) (P.incl h') = f2 x → h' = h)) ∧
    (∀ (A B C : PointedSet) (E : ExactPointedSeq A B C),
      (∀ a : A.carrier, a = A.pt) →
      (∀ c : C.carrier, c = C.pt) →
      ∀ b : B.carrier, b = B.pt) ∧
    (∀ (D : IntDomain) (u : Poly D),
      IsPolyUnit D u →
      u.coeff 0 ≠ D.zero ∧ ∀ i : Nat, 0 < i → u.coeff i = D.zero) ∧
    (∀ (D : IntDomain) (n : Nat),
      (∀ c : D.carrier, c ≠ D.zero → ∃ inv_c : D.carrier, D.mul c inv_c = D.one) →
      (∀ c : D.carrier, c ≠ D.zero → ∃ r : D.carrier, domPow D r n = c) →
      ∀ u : Poly D, IsPolyUnit D u →
        ∃ w : Poly D, IsPolyUnit D w ∧ PolyEq (polyPow D w n) u) ∧
    (∀ (L : Grp) (degL : GradedUnitGrp L) (t : L.carrier),
      degL.deg t = 1 →
      ∀ n : Nat, 2 ≤ n → ¬ ∃ v : L.carrier, grpPow L v n = t) := by
  sorry

end OMA.S_mo_333389
