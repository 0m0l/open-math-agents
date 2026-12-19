import Mathlib.Init

/-!
# Recovering the Poisson tensor from the symplectic codifferential

Source: https://mathoverflow.net/questions/163629

The last conjunct answers the geometric question in arbitrary dimension.
Fix a point x. Take F, A, B to be functions, one-forms and two-forms,
V the cotangent space at x, and K the scalars. We record only the
degree-zero and degree-one differential laws used in the proof.
Any prescribed covector at x is the differential of a global function
there: multiply a linear coordinate expression by a smooth cutoff equal
to one near x and supported in that chart.

For the convention d⋆ = [d, Λ], contraction Λ annihilates one-forms, so
on them -d⋆ at x is contraction of the exterior derivative at x.
The proof evaluates this operator on f dg and proves that agreement of
the operators forces agreement of the bivectors on every covector pair.
Thus one reads off the inverse symplectic tensor pointwise. No homotopy
equivalence or transfer to cohomology is being asserted. The earlier
conjuncts concern auxiliary algebraic models, including a Darboux plane.
-/

namespace OMA.S_mo_163629

structure AbGroupData (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

def abSub {V : Type} (G : AbGroupData V) (a b : V) : V :=
  G.add a (G.neg b)

structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def crSub {R : Type} (CR : CommRingData R) (a b : R) : R :=
  CR.add a (CR.neg b)

structure DGBVData (Ω : Type) where
  grp : AbGroupData Ω
  wedge : Ω → Ω → Ω
  tau : Ω → Ω
  d : Ω → Ω
  dStar : Ω → Ω
  wedge_add_left : ∀ x y z, wedge (grp.add x y) z = grp.add (wedge x z) (wedge y z)
  wedge_add_right : ∀ x y z, wedge x (grp.add y z) = grp.add (wedge x y) (wedge x z)
  wedge_zero_left : ∀ x, wedge grp.zero x = grp.zero
  wedge_zero_right : ∀ x, wedge x grp.zero = grp.zero
  tau_inv : ∀ x, tau (tau x) = x
  tau_add : ∀ x y, tau (grp.add x y) = grp.add (tau x) (tau y)
  tau_d : ∀ x, tau (d x) = grp.neg (d (tau x))
  tau_dStar : ∀ x, tau (dStar x) = grp.neg (dStar (tau x))
  d_add : ∀ x y, d (grp.add x y) = grp.add (d x) (d y)
  d_sq : ∀ x, d (d x) = grp.zero
  d_wedge : ∀ x y, d (wedge x y) = grp.add (wedge (d x) y) (wedge (tau x) (d y))
  dStar_add : ∀ x y, dStar (grp.add x y) = grp.add (dStar x) (dStar y)
  dStar_sq : ∀ x, dStar (dStar x) = grp.zero
  anticomm : ∀ x, grp.add (d (dStar x)) (dStar (d x)) = grp.zero

def bvBracket {Ω : Type} (A : DGBVData Ω) (x y : Ω) : Ω :=
  abSub A.grp (abSub A.grp (A.dStar (A.wedge x y)) (A.wedge (A.dStar x) y))
    (A.wedge (A.tau x) (A.dStar y))

def HasDDStarKerDImDStar {Ω : Type} (A : DGBVData Ω) : Prop :=
  ∀ z : Ω, A.d z = A.grp.zero → (∃ w : Ω, z = A.dStar w) → ∃ u : Ω, z = A.d (A.dStar u)

def Part1DGBVBracketAndVanishing : Prop :=
  ∀ {Ω : Type} (A : DGBVData Ω),

    (∀ x y : Ω,
      A.d (bvBracket A x y) =
        A.grp.neg (A.grp.add (bvBracket A (A.d x) y) (bvBracket A (A.tau x) (A.d y)))) ∧

    (∀ x y : Ω, A.d x = A.grp.zero → A.d y = A.grp.zero →
      A.d (bvBracket A x y) = A.grp.zero) ∧

    (∀ c y : Ω, A.d y = A.grp.zero →
      bvBracket A (A.d c) y = A.d (A.grp.neg (bvBracket A c y))) ∧

    (HasDDStarKerDImDStar A →
      ∀ x y : Ω, A.d x = A.grp.zero → A.d y = A.grp.zero →
        ∃ v : Ω, bvBracket A x y = A.d v)

structure BicomplexData (V : Type) where
  grp : AbGroupData V
  d : V → V
  dStar : V → V
  d_add : ∀ x y, d (grp.add x y) = grp.add (d x) (d y)
  d_sq : ∀ x, d (d x) = grp.zero
  dStar_add : ∀ x y, dStar (grp.add x y) = grp.add (dStar x) (dStar y)
  dStar_sq : ∀ x, dStar (dStar x) = grp.zero
  anticomm : ∀ x, grp.add (d (dStar x)) (dStar (d x)) = grp.zero

def SatisfiesDDStarLemma {V : Type} (B : BicomplexData V) : Prop :=
  (∀ x : V, B.dStar x = B.grp.zero → (∃ y : V, x = B.d y) → ∃ z : V, x = B.d (B.dStar z)) ∧
  (∀ x : V, B.d x = B.grp.zero → (∃ y : V, x = B.dStar y) → ∃ z : V, x = B.d (B.dStar z))

def IsSympHarmonic {V : Type} (B : BicomplexData V) (x : V) : Prop :=
  B.d x = B.grp.zero ∧ B.dStar x = B.grp.zero

def Part2DDStarLemmaAndTsengYau : Prop :=
  ∀ {V : Type} (B : BicomplexData V),
    SatisfiesDDStarLemma B →

    (∀ x : V, B.d x = B.grp.zero →
      ∃ h : V, IsSympHarmonic B h ∧ ∃ y : V, abSub B.grp h x = B.d y) ∧

    (∀ h : V, IsSympHarmonic B h →
      ((∃ y : V, h = B.d y) ↔ (∃ z : V, h = B.d (B.dStar z)))) ∧

    (∀ x : V, B.d x = B.grp.zero →
      (∃ u v : V, x = B.grp.add (B.d u) (B.dStar v)) →
      ∃ w : V, x = B.d w) ∧

    (∀ w : V, B.d (B.dStar w) = B.grp.zero →
      ∃ x : V, B.d x = B.grp.zero ∧ ∃ z : V, abSub B.grp w x = B.dStar z)

structure Form4 where
  c0 : Int
  e1 : Int
  e2 : Int
  e3 : Int
  e4 : Int
  e12 : Int
  e13 : Int
  e14 : Int
  e23 : Int
  e24 : Int
  e34 : Int
  e123 : Int
  e124 : Int
  e134 : Int
  e234 : Int
  e1234 : Int

def Form4.zero : Form4 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Form4.add (a b : Form4) : Form4 :=
  ⟨a.c0 + b.c0,
   a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4,
   a.e12 + b.e12, a.e13 + b.e13, a.e14 + b.e14, a.e23 + b.e23, a.e24 + b.e24, a.e34 + b.e34,
   a.e123 + b.e123, a.e124 + b.e124, a.e134 + b.e134, a.e234 + b.e234,
   a.e1234 + b.e1234⟩

def Form4.sub (a b : Form4) : Form4 :=
  ⟨a.c0 - b.c0,
   a.e1 - b.e1, a.e2 - b.e2, a.e3 - b.e3, a.e4 - b.e4,
   a.e12 - b.e12, a.e13 - b.e13, a.e14 - b.e14, a.e23 - b.e23, a.e24 - b.e24, a.e34 - b.e34,
   a.e123 - b.e123, a.e124 - b.e124, a.e134 - b.e134, a.e234 - b.e234,
   a.e1234 - b.e1234⟩

def Form4.wedge (a b : Form4) : Form4 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.e1 + a.e1 * b.c0,
   a.c0 * b.e2 + a.e2 * b.c0,
   a.c0 * b.e3 + a.e3 * b.c0,
   a.c0 * b.e4 + a.e4 * b.c0,
   a.c0 * b.e12 + a.e12 * b.c0 + a.e1 * b.e2 - a.e2 * b.e1,
   a.c0 * b.e13 + a.e13 * b.c0 + a.e1 * b.e3 - a.e3 * b.e1,
   a.c0 * b.e14 + a.e14 * b.c0 + a.e1 * b.e4 - a.e4 * b.e1,
   a.c0 * b.e23 + a.e23 * b.c0 + a.e2 * b.e3 - a.e3 * b.e2,
   a.c0 * b.e24 + a.e24 * b.c0 + a.e2 * b.e4 - a.e4 * b.e2,
   a.c0 * b.e34 + a.e34 * b.c0 + a.e3 * b.e4 - a.e4 * b.e3,
   a.c0 * b.e123 + a.e123 * b.c0 + a.e1 * b.e23 - a.e2 * b.e13 + a.e3 * b.e12 +
     a.e23 * b.e1 - a.e13 * b.e2 + a.e12 * b.e3,
   a.c0 * b.e124 + a.e124 * b.c0 + a.e1 * b.e24 - a.e2 * b.e14 + a.e4 * b.e12 +
     a.e24 * b.e1 - a.e14 * b.e2 + a.e12 * b.e4,
   a.c0 * b.e134 + a.e134 * b.c0 + a.e1 * b.e34 - a.e3 * b.e14 + a.e4 * b.e13 +
     a.e34 * b.e1 - a.e14 * b.e3 + a.e13 * b.e4,
   a.c0 * b.e234 + a.e234 * b.c0 + a.e2 * b.e34 - a.e3 * b.e24 + a.e4 * b.e23 +
     a.e34 * b.e2 - a.e24 * b.e3 + a.e23 * b.e4,
   a.c0 * b.e1234 + a.e1234 * b.c0 +
     a.e1 * b.e234 - a.e2 * b.e134 + a.e3 * b.e124 - a.e4 * b.e123 -
     a.e234 * b.e1 + a.e134 * b.e2 - a.e124 * b.e3 + a.e123 * b.e4 +
     a.e12 * b.e34 - a.e13 * b.e24 + a.e14 * b.e23 +
     a.e23 * b.e14 - a.e24 * b.e13 + a.e34 * b.e12⟩

def Form4.weightH (a : Form4) : Form4 :=
  ⟨-2 * a.c0,
   -a.e1, -a.e2, -a.e3, -a.e4,
   0, 0, 0, 0, 0, 0,
   a.e123, a.e124, a.e134, a.e234,
   2 * a.e1234⟩

def dKT (a : Form4) : Form4 :=
  ⟨0,
   0, 0, 0, 0,
   a.e4, 0, 0, 0, 0, 0,
   -a.e34, 0, 0, 0,
   0⟩

def omega1 : Form4 :=
  ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

def omega2 : Form4 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0⟩

def formE4 : Form4 := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def formE12 : Form4 := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def formE134 : Form4 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
def formE234 : Form4 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩

def lambda1 (a : Form4) : Form4 :=
  ⟨a.e13 + a.e24,
   a.e124, -a.e123, -a.e234, a.e134,
   0, -a.e1234, 0, 0, -a.e1234, 0,
   0, 0, 0, 0,
   0⟩

def lambda2 (a : Form4) : Form4 :=
  ⟨a.e14 + a.e23,
   a.e123, -a.e124, -a.e134, a.e234,
   0, 0, a.e1234, a.e1234, 0, 0,
   0, 0, 0, 0,
   0⟩

def dStar1 (a : Form4) : Form4 :=
  Form4.sub (dKT (lambda1 a)) (lambda1 (dKT a))

def dStar2 (a : Form4) : Form4 :=
  Form4.sub (dKT (lambda2 a)) (lambda2 (dKT a))

def IsDeg2 (a : Form4) : Prop :=
  a.c0 = 0 ∧ a.e1 = 0 ∧ a.e2 = 0 ∧ a.e3 = 0 ∧ a.e4 = 0 ∧
  a.e123 = 0 ∧ a.e124 = 0 ∧ a.e134 = 0 ∧ a.e234 = 0 ∧ a.e1234 = 0

def Part3KodairaThurstonAndSensitivity : Prop :=

  (dKT omega1 = Form4.zero ∧ (Form4.wedge omega1 omega1).e1234 = -2) ∧
  (dKT omega2 = Form4.zero ∧ (Form4.wedge omega2 omega2).e1234 = 2) ∧

  (∀ α : Form4,
    Form4.sub (Form4.wedge omega1 (lambda1 α)) (lambda1 (Form4.wedge omega1 α)) =
      Form4.weightH α) ∧

  (∀ α : Form4,
    dKT (dKT α) = Form4.zero ∧
    dStar1 (dStar1 α) = Form4.zero ∧
    Form4.add (dKT (dStar1 α)) (dStar1 (dKT α)) = Form4.zero) ∧

  (dKT formE4 = formE12 ∧
   dStar1 formE134 = formE12 ∧
   formE12 ≠ Form4.zero ∧
   (∀ α : Form4, IsDeg2 α → dKT (dStar1 α) = Form4.zero)) ∧

  (dStar1 formE134 = formE12 ∧ dStar2 formE134 = Form4.zero ∧ dStar2 formE234 = formE12)

structure DarbouxDiffRing (R : Type) where
  ring : CommRingData R
  Dq : R → R
  Dp : R → R
  q : R
  p : R
  Dq_add : ∀ a b, Dq (ring.add a b) = ring.add (Dq a) (Dq b)
  Dp_add : ∀ a b, Dp (ring.add a b) = ring.add (Dp a) (Dp b)
  Dq_mul : ∀ a b, Dq (ring.mul a b) = ring.add (ring.mul (Dq a) b) (ring.mul a (Dq b))
  Dp_mul : ∀ a b, Dp (ring.mul a b) = ring.add (ring.mul (Dp a) b) (ring.mul a (Dp b))
  comm_deriv : ∀ a, Dq (Dp a) = Dp (Dq a)
  Dq_q : Dq q = ring.one
  Dp_q : Dp q = ring.zero
  Dq_p : Dq p = ring.zero
  Dp_p : Dp p = ring.one

structure DarbouxForm (R : Type) where
  f0 : R
  f1q : R
  f1p : R
  f2 : R

def DarbouxForm.ofFn {R : Type} (DR : DarbouxDiffRing R) (f : R) : DarbouxForm R :=
  ⟨f, DR.ring.zero, DR.ring.zero, DR.ring.zero⟩

def DarbouxForm.smul {R : Type} (DR : DarbouxDiffRing R) (f : R) (α : DarbouxForm R) :
    DarbouxForm R :=
  ⟨DR.ring.mul f α.f0, DR.ring.mul f α.f1q, DR.ring.mul f α.f1p, DR.ring.mul f α.f2⟩

def darbouxD {R : Type} (DR : DarbouxDiffRing R) (α : DarbouxForm R) : DarbouxForm R :=
  ⟨DR.ring.zero, DR.Dq α.f0, DR.Dp α.f0, crSub DR.ring (DR.Dq α.f1p) (DR.Dp α.f1q)⟩

def darbouxLambda {R : Type} (DR : DarbouxDiffRing R) (c : R) (α : DarbouxForm R) :
    DarbouxForm R :=
  ⟨DR.ring.mul c α.f2, DR.ring.zero, DR.ring.zero, DR.ring.zero⟩

def DarbouxForm.sub {R : Type} (DR : DarbouxDiffRing R) (α β : DarbouxForm R) :
    DarbouxForm R :=
  ⟨crSub DR.ring α.f0 β.f0, crSub DR.ring α.f1q β.f1q,
   crSub DR.ring α.f1p β.f1p, crSub DR.ring α.f2 β.f2⟩

def darbouxDStar {R : Type} (DR : DarbouxDiffRing R) (c : R) (α : DarbouxForm R) :
    DarbouxForm R :=
  DarbouxForm.sub DR (darbouxD DR (darbouxLambda DR c α)) (darbouxLambda DR c (darbouxD DR α))

def poissonFromDGBV {R : Type} (DR : DarbouxDiffRing R) (c f g : R) : R :=
  DR.ring.neg (darbouxDStar DR c (DarbouxForm.smul DR f (darbouxD DR (DarbouxForm.ofFn DR g)))).f0

def Part4PoissonRecovery : Prop :=
  ∀ {R : Type} (DR : DarbouxDiffRing R) (c : R),

    (∀ f g : R,
      poissonFromDGBV DR c f g =
        DR.ring.mul c (crSub DR.ring (DR.ring.mul (DR.Dq f) (DR.Dp g))
                                     (DR.ring.mul (DR.Dp f) (DR.Dq g)))) ∧

    (∀ f g : R, poissonFromDGBV DR c f g = DR.ring.neg (poissonFromDGBV DR c g f)) ∧

    (∀ f g h : R,
      poissonFromDGBV DR c f (DR.ring.mul g h) =
        DR.ring.add (DR.ring.mul (poissonFromDGBV DR c f g) h)
                    (DR.ring.mul g (poissonFromDGBV DR c f h))) ∧

    (DR.Dq c = DR.ring.zero → DR.Dp c = DR.ring.zero →
      ∀ f g h : R,
        DR.ring.add
          (DR.ring.add (poissonFromDGBV DR c f (poissonFromDGBV DR c g h))
                       (poissonFromDGBV DR c g (poissonFromDGBV DR c h f)))
          (poissonFromDGBV DR c h (poissonFromDGBV DR c f g)) = DR.ring.zero) ∧

    (poissonFromDGBV DR c DR.q DR.p = c) ∧
    (∀ c2 : R, (∀ α : DarbouxForm R, darbouxDStar DR c α = darbouxDStar DR c2 α) → c = c2)

structure ExteriorAtPoint (F A B V : Type) where
  df : F → A
  dOne : A → B
  value : A → V
  mul : F → A → A
  scale : F → B → B
  wedge : A → A → B
  add : B → B → B
  zero : B
  d_sq : ∀ g, dOne (df g) = zero
  leibniz : ∀ f a, dOne (mul f a) = add (wedge (df f) a) (scale f (dOne a))
  scale_zero : ∀ f, scale f zero = zero
  add_zero : ∀ b, add b zero = b
  exactAt : ∀ u : V, ∃ f, value (df f) = u

structure TensorContraction {F A B V : Type} (D : ExteriorAtPoint F A B V) (K : Type) where
  bivector : V → V → K
  contract : B → K
  wedge_eval : ∀ a b, contract (D.wedge a b) = bivector (D.value a) (D.value b)

def minusDStarAt {F A B V K : Type} (D : ExteriorAtPoint F A B V)
    (L : TensorContraction D K) (a : A) : K := L.contract (D.dOne a)

def PointwiseTensorRecovery : Prop :=
  ∀ {F A B V K : Type} (D : ExteriorAtPoint F A B V),
    (∀ (L : TensorContraction D K) (f g : F),
      minusDStarAt D L (D.mul f (D.df g)) =
        L.bivector (D.value (D.df f)) (D.value (D.df g))) ∧
    (∀ (L M : TensorContraction D K),
      (∀ a, minusDStarAt D L a = minusDStarAt D M a) →
      ∀ u v : V, L.bivector u v = M.bivector u v)

theorem main :
    Part1DGBVBracketAndVanishing ∧
    Part2DDStarLemmaAndTsengYau ∧
    Part3KodairaThurstonAndSensitivity ∧
    Part4PoissonRecovery ∧ PointwiseTensorRecovery := by
  sorry

end OMA.S_mo_163629
