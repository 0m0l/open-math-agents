import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_233860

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

/-- Natural number cast into a commutative ring `k`. -/
def natCast (k : CommRing) : Nat → k.carrier
  | 0 => k.zero
  | n + 1 => k.add (natCast k n) k.one

/-- Integer cast into a commutative ring `k`. -/
def intCast (k : CommRing) : Int → k.carrier
  | Int.ofNat n => natCast k n
  | Int.negSucc n => k.neg (natCast k (n + 1))

/-- A non-trivial commutative `ℚ`-algebra (base ring of characteristic `0`, e.g. `ℂ`). -/
structure CharZeroBase extends CommRing where
  one_ne_zero : one ≠ zero
  invNat : ∀ n : Nat, n ≠ 0 → ∃ u : carrier, mul (natCast toCommRing n) u = one

/-- An associative unital `k`-algebra. -/
structure AssocAlg (k : CommRing) where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k.carrier → carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul k.one a = a
  mul_smul : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_mul : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  mul_smul_right : ∀ r a b, mul a (smul r b) = smul r (mul a b)

/-- Power `a^n` in an associative `k`-algebra. -/
def algPow {k : CommRing} (A : AssocAlg k) (a : A.carrier) : Nat → A.carrier
  | 0 => A.one
  | n + 1 => A.mul (algPow A a n) a

/-- A Lie algebra over `k`. -/
structure LieAlg (k : CommRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k.carrier → carrier → carrier
  bracket : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul k.one a = a
  mul_smul : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)
  bracket_add_left : ∀ a b c, bracket (add a b) c = add (bracket a c) (bracket b c)
  bracket_add_right : ∀ a b c, bracket a (add b c) = add (bracket a b) (bracket a c)
  bracket_smul_left : ∀ r a b, bracket (smul r a) b = smul r (bracket a b)
  bracket_smul_right : ∀ r a b, bracket a (smul r b) = smul r (bracket a b)
  bracket_self : ∀ a, bracket a a = zero
  jacobi : ∀ a b c,
    add (add (bracket a (bracket b c)) (bracket b (bracket c a))) (bracket c (bracket a b)) = zero

/-- The commutator Lie algebra `A_Lie` associated to an associative `k`-algebra `A`,
    with bracket `[a, b] = a b - b a`. -/
def commutatorLie {k : CommRing} (A : AssocAlg k) : LieAlg k where
  carrier := A.carrier
  zero := A.zero
  add := A.add
  neg := A.neg
  smul := A.smul
  bracket := fun a b => A.add (A.mul a b) (A.neg (A.mul b a))
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  add_left_neg := A.add_left_neg
  one_smul := A.one_smul
  mul_smul := A.mul_smul
  smul_add := A.smul_add
  add_smul := A.add_smul
  bracket_add_left := fun a b c => by
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => by rw [A.add_comm, A.zero_add]
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
      have hs : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg v), A.add_comm (A.neg v) u, A.add_assoc u,
            A.add_left_neg, hadd_zero, A.add_left_neg]
      have h1 := congrArg (fun z => A.add (A.neg (A.add u v)) z) hs
      rw [A.add_comm (A.neg (A.add u v)) (A.add _ _), A.add_assoc, A.add_comm (A.add u v),
          A.add_left_neg, hadd_zero, hadd_zero] at h1
      exact h1.symm
    rw [A.right_distrib, A.left_distrib, hneg_add,
        A.add_assoc, ← A.add_assoc (A.mul b c), A.add_comm (A.mul b c) (A.neg (A.mul c a)),
        A.add_assoc (A.neg (A.mul c a)), ← A.add_assoc]
  bracket_add_right := fun a b c => by
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => by rw [A.add_comm, A.zero_add]
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
      have hs : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg v), A.add_comm (A.neg v) u, A.add_assoc u,
            A.add_left_neg, hadd_zero, A.add_left_neg]
      have h1 := congrArg (fun z => A.add (A.neg (A.add u v)) z) hs
      rw [A.add_comm (A.neg (A.add u v)) (A.add _ _), A.add_assoc, A.add_comm (A.add u v),
          A.add_left_neg, hadd_zero, hadd_zero] at h1
      exact h1.symm
    rw [A.left_distrib, A.right_distrib, hneg_add,
        A.add_assoc, ← A.add_assoc (A.mul a c), A.add_comm (A.mul a c) (A.neg (A.mul b a)),
        A.add_assoc (A.neg (A.mul b a)), ← A.add_assoc]
  bracket_smul_left := fun r a b => by
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => by rw [A.add_comm, A.zero_add]
    have hsmul_zero : A.smul r A.zero = A.zero := by
      have h : A.add (A.smul r A.zero) (A.smul r A.zero) = A.smul r A.zero := by
        rw [← A.smul_add, A.zero_add]
      have h1 := congrArg (fun z => A.add (A.neg (A.smul r A.zero)) z) h
      rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1
    have hsmul_neg : ∀ u, A.smul r (A.neg u) = A.neg (A.smul r u) := fun u => by
      have hsum : A.add (A.smul r (A.neg u)) (A.smul r u) = A.zero := by
        rw [← A.smul_add, A.add_left_neg, hsmul_zero]
      have h1 := congrArg (fun z => A.add z (A.neg (A.smul r u))) hsum
      rw [A.add_assoc, A.add_comm (A.smul r u), A.add_left_neg, hadd_zero, A.zero_add] at h1
      exact h1
    rw [A.smul_mul, A.mul_smul_right, A.smul_add, hsmul_neg]
  bracket_smul_right := fun r a b => by
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => by rw [A.add_comm, A.zero_add]
    have hsmul_zero : A.smul r A.zero = A.zero := by
      have h : A.add (A.smul r A.zero) (A.smul r A.zero) = A.smul r A.zero := by
        rw [← A.smul_add, A.zero_add]
      have h1 := congrArg (fun z => A.add (A.neg (A.smul r A.zero)) z) h
      rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1
    have hsmul_neg : ∀ u, A.smul r (A.neg u) = A.neg (A.smul r u) := fun u => by
      have hsum : A.add (A.smul r (A.neg u)) (A.smul r u) = A.zero := by
        rw [← A.smul_add, A.add_left_neg, hsmul_zero]
      have h1 := congrArg (fun z => A.add z (A.neg (A.smul r u))) hsum
      rw [A.add_assoc, A.add_comm (A.smul r u), A.add_left_neg, hadd_zero, A.zero_add] at h1
      exact h1
    rw [A.mul_smul_right, A.smul_mul, A.smul_add, hsmul_neg]
  bracket_self := fun a => by rw [A.add_comm, A.add_left_neg]
  jacobi := fun a b c => by
    have hadd_zero : ∀ u, A.add u A.zero = u := fun u => by rw [A.add_comm, A.zero_add]
    have hadd_right_neg : ∀ u, A.add u (A.neg u) = A.zero := fun u => by rw [A.add_comm, A.add_left_neg]
    have hmul_zero_l : ∀ v, A.mul A.zero v = A.zero := fun v => by
      have h : A.add (A.mul A.zero v) (A.mul A.zero v) = A.mul A.zero v := by
        rw [← A.right_distrib, A.zero_add]
      have h1 := congrArg (fun z => A.add (A.neg (A.mul A.zero v)) z) h
      rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1
    have hmul_zero_r : ∀ u, A.mul u A.zero = A.zero := fun u => by
      have h : A.add (A.mul u A.zero) (A.mul u A.zero) = A.mul u A.zero := by
        rw [← A.left_distrib, A.zero_add]
      have h1 := congrArg (fun z => A.add (A.neg (A.mul u A.zero)) z) h
      rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1
    have hmul_neg_l : ∀ u v, A.mul (A.neg u) v = A.neg (A.mul u v) := fun u v => by
      have hsum : A.add (A.mul (A.neg u) v) (A.mul u v) = A.zero := by
        rw [← A.right_distrib, A.add_left_neg, hmul_zero_l]
      have h1 := congrArg (fun z => A.add z (A.neg (A.mul u v))) hsum
      rw [A.add_assoc, hadd_right_neg, hadd_zero, A.zero_add] at h1
      exact h1
    have hmul_neg_r : ∀ u v, A.mul u (A.neg v) = A.neg (A.mul u v) := fun u v => by
      have hsum : A.add (A.mul u (A.neg v)) (A.mul u v) = A.zero := by
        rw [← A.left_distrib, A.add_left_neg, hmul_zero_r]
      have h1 := congrArg (fun z => A.add z (A.neg (A.mul u v))) hsum
      rw [A.add_assoc, hadd_right_neg, hadd_zero, A.zero_add] at h1
      exact h1
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
      have hs : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg v), A.add_comm (A.neg v) u, A.add_assoc u,
            A.add_left_neg, hadd_zero, A.add_left_neg]
      have h1 := congrArg (fun z => A.add (A.neg (A.add u v)) z) hs
      rw [A.add_comm (A.neg (A.add u v)) (A.add _ _), A.add_assoc, A.add_comm (A.add u v),
          A.add_left_neg, hadd_zero, hadd_zero] at h1
      exact h1.symm
    have hneg_neg : ∀ u, A.neg (A.neg u) = u := fun u => by
      have h1 := congrArg (fun z => A.add z u) (A.add_left_neg (A.neg u))
      rw [A.add_assoc, A.add_left_neg, hadd_zero, A.zero_add] at h1
      exact h1
    rw [A.left_distrib, A.right_distrib, A.left_distrib, A.right_distrib,
        A.left_distrib, A.right_distrib,
        hmul_neg_r, hmul_neg_l, hmul_neg_r, hmul_neg_l, hmul_neg_r, hmul_neg_l,
        hneg_add, hneg_add, hneg_add, hneg_neg, hneg_neg, hneg_neg,
        A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc]
    let p1 := A.mul a (A.mul b c)
    let p2 := A.mul a (A.mul c b)
    let p3 := A.mul b (A.mul c a)
    let p4 := A.mul b (A.mul a c)
    let p5 := A.mul c (A.mul a b)
    let p6 := A.mul c (A.mul b a)
    change A.add (A.add (A.add (A.add p1 (A.neg p2)) (A.add (A.neg p3) p6))
                        (A.add (A.add p3 (A.neg p4)) (A.add (A.neg p5) p2)))
                 (A.add (A.add p5 (A.neg p6)) (A.add (A.neg p1) p4)) = A.zero
    have hpair : ∀ x y : A.carrier,
        A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := fun x y => by
      rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
          hadd_right_neg, hadd_zero, hadd_right_neg]
    have hmerge : ∀ u₁ u₂ v₁ v₂ : A.carrier,
        A.add (A.add u₁ u₂) (A.add v₁ v₂) = A.add (A.add u₁ v₁) (A.add u₂ v₂) := fun u₁ u₂ v₁ v₂ => by
      rw [A.add_assoc, ← A.add_assoc u₂, A.add_comm u₂ v₁, A.add_assoc v₁, ← A.add_assoc]
    rw [hmerge (A.add p1 (A.neg p2)) (A.add (A.neg p3) p6) (A.add p3 (A.neg p4)) (A.add (A.neg p5) p2),
        hmerge p1 (A.neg p2) p3 (A.neg p4),
        hmerge (A.neg p3) p6 (A.neg p5) p2,
        A.add_comm (A.neg p3) (A.neg p5), A.add_comm p6 p2,
        hmerge (A.add p1 p3) (A.add (A.neg p2) (A.neg p4)) (A.add (A.neg p5) (A.neg p3)) (A.add p2 p6),
        hmerge p1 p3 (A.neg p5) (A.neg p3), hadd_right_neg p3, hadd_zero,
        hmerge (A.neg p2) (A.neg p4) p2 p6, A.add_left_neg p2, A.zero_add,
        hmerge (A.add p1 (A.neg p5)) (A.add (A.neg p4) p6) (A.add p5 (A.neg p6)) (A.add (A.neg p1) p4),
        hmerge p1 (A.neg p5) p5 (A.neg p6),
        hmerge (A.neg p4) p6 (A.neg p1) p4,
        A.add_comm (A.neg p4) (A.neg p1), A.add_comm p6 p4,
        hmerge (A.add p1 p5) (A.add (A.neg p5) (A.neg p6)) (A.add (A.neg p1) (A.neg p4)) (A.add p4 p6),
        hmerge p1 p5 (A.neg p1) (A.neg p4), hadd_right_neg p1, A.zero_add,
        hmerge (A.neg p5) (A.neg p6) p4 p6, A.add_comm (A.neg p6) p6, hadd_right_neg p6, hadd_zero,
        A.add_comm (A.neg p5) p4]
    exact hpair p5 (A.neg p4) |> fun h => by
      rw [hneg_neg] at h
      rw [A.add_comm p4 (A.neg p5)]
      exact h

/-- A `k`-linear functional `φ : g → k` on a Lie algebra `g`. -/
structure LieLinearForm {k : CommRing} (g : LieAlg k) where
  toFun : g.carrier → k.carrier
  map_add : ∀ x y, toFun (g.add x y) = k.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (g.smul r x) = k.mul r (toFun x)

/-- Chevalley–Eilenberg 1-cocycle condition `d_CE(φ)(x, y) = -φ([x, y]) = 0`. -/
def IsCE1Cocycle {k : CommRing} (g : LieAlg k) (φ : LieLinearForm g) : Prop :=
  ∀ x y : g.carrier, φ.toFun (g.bracket x y) = k.zero

/-- A bilinear skew-symmetric Chevalley–Eilenberg 2-cocycle `ω : g × g → k`. -/
structure CE2Cocycle {k : CommRing} (g : LieAlg k) where
  toFun : g.carrier → g.carrier → k.carrier
  map_add_left : ∀ x y z, toFun (g.add x y) z = k.add (toFun x z) (toFun y z)
  map_add_right : ∀ x y z, toFun x (g.add y z) = k.add (toFun x y) (toFun x z)
  map_smul_left : ∀ r x y, toFun (g.smul r x) y = k.mul r (toFun x y)
  map_smul_right : ∀ r x y, toFun x (g.smul r y) = k.mul r (toFun x y)
  alt : ∀ x, toFun x x = k.zero
  cocycle : ∀ x y z,
    k.add (k.add (toFun (g.bracket x y) z) (toFun (g.bracket y z) x)) (toFun (g.bracket z x) y) = k.zero

/-- `ω` is a Chevalley–Eilenberg 2-coboundary if `ω(x, y) = λ([x, y])` for some linear form `λ`. -/
def IsCE2Coboundary {k : CommRing} (g : LieAlg k) (ω : CE2Cocycle g) : Prop :=
  ∃ lam : LieLinearForm g, ∀ x y : g.carrier, ω.toFun x y = lam.toFun (g.bracket x y)

/-- The subalgebra of an associative `k`-algebra `A` generated by Weyl generators `x, ∂`
    (the Weyl algebra `D(𝔸¹_k) = k⟨x, ∂ | [∂, x] = 1⟩`). -/
inductive WeylSubalg {k : CommRing} (A : AssocAlg k) (x d : A.carrier) : A.carrier → Prop
  | mono (m n : Nat) : WeylSubalg A x d (A.mul (algPow A x m) (algPow A d n))
  | add {a b : A.carrier} : WeylSubalg A x d a → WeylSubalg A x d b → WeylSubalg A x d (A.add a b)
  | smul (r : k.carrier) {a : A.carrier} : WeylSubalg A x d a → WeylSubalg A x d (A.smul r a)

/-- Finite sum `∑_{i=0}^{len-1} f(lo + i)` in a commutative ring `k`. -/
def intSum (k : CommRing) (lo : Int) : Nat → (Int → k.carrier) → k.carrier
  | 0, _ => k.zero
  | n + 1, f => k.add (intSum k lo n f) (f (lo + (n : Int)))

/-- A finite-band `ℤ × ℤ` operator on Laurent polynomials `k[t, t⁻¹]`
    (Feigin–Tsygan algebra of generalized Jacobi matrices, containing `D(𝔾_m)`). -/
structure BandOp (k : CommRing) where
  val : Int → Int → k.carrier
  width : Nat
  vanish : ∀ r c : Int, (width : Int) < r - c ∨ (width : Int) < c - r → val r c = k.zero

/-- Equality of finite-band operators as matrices (ignoring redundant width slack). -/
def BandOpEq {k : CommRing} (A B : BandOp k) : Prop :=
  ∀ r c : Int, A.val r c = B.val r c

/-- The shift operator `t^m` (`(t^m)_{r, c} = δ_{r, c + m}`) on `k[t, t⁻¹]`. -/
def shiftOp (k : CommRing) (m : Int) : BandOp k where
  val := fun r c => if r = c + m then k.one else k.zero
  width := m.natAbs
  vanish := fun r c h => by
    rw [if_neg (by omega)]

/-- The Euler operator `D = t ∂_t` (`D_{r, c} = c · δ_{r, c}`) on `k[t, t⁻¹]`. -/
def eulerOp (k : CommRing) : BandOp k where
  val := fun r c => if r = c then intCast k c else k.zero
  width := 0
  vanish := fun r c h => by
    rw [if_neg (by omega)]

/-- The derivative operator `∂_t = t⁻¹ D` (`(∂_t)_{r, c} = c · δ_{r, c - 1}`) on `k[t, t⁻¹]`. -/
def derivOp (k : CommRing) : BandOp k where
  val := fun r c => if r = c - 1 then intCast k c else k.zero
  width := 1
  vanish := fun r c h => by
    rw [if_neg (by omega)]

/-- Multiplication of finite-band operators: `(A B)_{r, c} = ∑_s A_{r, s} B_{s, c}`. -/
def bandMul {k : CommRing} (A B : BandOp k) : BandOp k where
  val := fun r c =>
    intSum k (c - (B.width : Int)) (2 * B.width + 1) (fun s => k.mul (A.val r s) (B.val s c))
  width := A.width + B.width
  vanish := fun r c h => by
    have hmul_zero_l : ∀ v, k.mul k.zero v = k.zero := fun v => by
      have h0 : k.add (k.mul k.zero v) (k.mul k.zero v) = k.mul k.zero v := by
        rw [k.mul_comm, ← k.left_distrib, k.zero_add, k.mul_comm]
      have h1 := congrArg (fun z => k.add (k.neg (k.mul k.zero v)) z) h0
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
      exact h1
    have hsum0 : ∀ (lo : Int) (n : Nat) (f : Int → k.carrier),
        (∀ i : Nat, i < n → f (lo + (i : Int)) = k.zero) → intSum k lo n f = k.zero := fun lo n f hf => by
      induction n with
      | zero => rfl
      | succ m ih =>
        show k.add (intSum k lo m f) (f (lo + (m : Int))) = k.zero
        rw [ih (fun i hi => hf i (by omega)), hf m (by omega), k.zero_add]
    apply hsum0
    intro i hi
    have hA : A.val r (c - (B.width : Int) + (i : Int)) = k.zero :=
      A.vanish r (c - (B.width : Int) + (i : Int)) (by omega)
    rw [hA, hmul_zero_l]

/-- Addition of finite-band operators. -/
def bandAdd {k : CommRing} (A B : BandOp k) : BandOp k where
  val := fun r c => k.add (A.val r c) (B.val r c)
  width := A.width + B.width
  vanish := fun r c h => by
    rw [A.vanish r c (by omega), B.vanish r c (by omega), k.zero_add]

/-- Negation of a finite-band operator. -/
def bandNeg {k : CommRing} (A : BandOp k) : BandOp k where
  val := fun r c => k.neg (A.val r c)
  width := A.width
  vanish := fun r c h => by
    rw [A.vanish r c h]
    have h0 := k.add_left_neg k.zero
    rw [k.add_comm, k.zero_add] at h0
    exact h0

/-- Scalar multiplication of a finite-band operator. -/
def bandSmul {k : CommRing} (r : k.carrier) (A : BandOp k) : BandOp k where
  val := fun i j => k.mul r (A.val i j)
  width := A.width
  vanish := fun i j h => by
    rw [A.vanish i j h]
    have h0 : k.add (k.mul r k.zero) (k.mul r k.zero) = k.mul r k.zero := by
      rw [← k.left_distrib, k.zero_add]
    have h1 := congrArg (fun z => k.add (k.neg (k.mul r k.zero)) z) h0
    rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
    exact h1

/-- Commutator `[A, B] = A B - B A` of finite-band operators. -/
def bandBracket {k : CommRing} (A B : BandOp k) : BandOp k :=
  bandAdd (bandMul A B) (bandNeg (bandMul B A))

/-- The Kac–Peterson / Radul / Japanese 2-cocycle on finite-band operators (and on `D(𝔾_m)`):
    `Ψ(A, B) = ∑_{r ≥ 0, s < 0} (A_{r, s} B_{s, r} - B_{r, s} A_{s, r})`. -/
def kacPetersonCocycle {k : CommRing} (A B : BandOp k) : k.carrier :=
  let W := A.width + B.width
  intSum k 0 W (fun r =>
    intSum k (-(W : Int)) W (fun s =>
      k.add (k.mul (A.val r s) (B.val s r)) (k.neg (k.mul (B.val r s) (A.val s r)))))

/-- Main theorem (MO 233860 — Lie algebra cohomology of differential operators):
    1. **Trace characterization of `H¹_CE(A_Lie, k)` & central extensions**:
       - For any associative `k`-algebra `A`, a linear form `φ : A → k` is a Chevalley–Eilenberg
         1-cocycle of `A_Lie` if and only if `φ` is a trace (`∀ a b, φ(ab) = φ(ba)`).
       - Every CE 2-coboundary `ω(x, y) = λ([x, y])` is a CE 2-cocycle, and every CE 2-cocycle
         `ω` on a Lie algebra `g` defines a central extension Lie algebra on `g × k`.
    2. **Perfectness and vanishing of `H¹_CE` for the Weyl algebra `D(𝔸¹_k)` in characteristic 0**:
       For any associative algebra `A` over a characteristic-0 base `k` with Weyl generators
       `x, ∂` satisfying `[∂, x] = 1`:
       - `[∂, x^{m+1} ∂^n] = (m + 1) · x^m ∂^n` for all `m, n : ℕ`;
       - Every CE 1-cocycle `φ` on `A_Lie` vanishes on the entire Weyl subalgebra `D(𝔸¹_k)`
         (in particular `H¹_CE(D(𝔸¹_k), k) = 0` and `D(𝔸¹_k)` admits no nonzero trace).
    3. **Algebra of differential operators on `𝔾_m = 𝔸¹ \ {0}` inside `BandOp k` & non-trivial `H²_CE`**:
       In `BandOp k` over any characteristic-0 base `k`:
       - The operators `t = shiftOp k 1`, `t⁻¹ = shiftOp k (-1)`, `D = eulerOp k`, and
         `∂_t = derivOp k` satisfy `t t⁻¹ = 1`, `t⁻¹ t = 1`, `[∂_t, t] = 1`, `[D, t] = t`, and
         `[D, t⁻¹] = -t⁻¹` (modulo `BandOpEq`);
       - The Kac–Peterson / Radul 2-cocycle `Ψ` is bilinear, skew-symmetric, respects `BandOpEq`,
         and satisfies the Chevalley–Eilenberg 2-cocycle Jacobi identity on all of `BandOp k`;
       - `[t, t⁻¹] = 0` yet `Ψ(t, t⁻¹) = 1 ≠ 0`, so `Ψ` is not a CE 2-coboundary for any linear
         functional `λ` respecting `BandOpEq`, proving `H²_CE(D(𝔾_m), k) ≠ 0`. -/
theorem main :
    (∀ (k : CommRing) (A : AssocAlg k) (φ : LieLinearForm (commutatorLie A)),
      IsCE1Cocycle (commutatorLie A) φ ↔ ∀ a b : A.carrier, φ.toFun (A.mul a b) = φ.toFun (A.mul b a)) ∧
    (∀ (k : CommRing) (g : LieAlg k) (lam : LieLinearForm g),
      ∃ ω : CE2Cocycle g, (∀ x y, ω.toFun x y = lam.toFun (g.bracket x y)) ∧ IsCE2Coboundary g ω) ∧
    (∀ (k : CommRing) (g : LieAlg k) (ω : CE2Cocycle g),
      ∃ (ext : LieAlg k) (h : ext.carrier = (g.carrier × k.carrier)),
        ∀ (x y : g.carrier) (c d : k.carrier),
          Eq.mp h (ext.bracket (Eq.mpr h (x, c)) (Eq.mpr h (y, d))) = (g.bracket x y, ω.toFun x y)) ∧
    (∀ (k : CharZeroBase) (A : AssocAlg k.toCommRing) (x d : A.carrier),
      A.add (A.mul d x) (A.neg (A.mul x d)) = A.one →
      (∀ m n : Nat,
        A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
              (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
        A.smul (natCast k.toCommRing (m + 1)) (A.mul (algPow A x m) (algPow A d n))) ∧
      (∀ (φ : LieLinearForm (commutatorLie A)),
        IsCE1Cocycle (commutatorLie A) φ →
        ∀ a : A.carrier, WeylSubalg A x d a → φ.toFun a = k.zero)) ∧
    (∀ (k : CharZeroBase),
      BandOpEq (bandMul (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1))) (shiftOp k.toCommRing 0) ∧
      BandOpEq (bandMul (shiftOp k.toCommRing (-1)) (shiftOp k.toCommRing 1)) (shiftOp k.toCommRing 0) ∧
      BandOpEq (bandBracket (derivOp k.toCommRing) (shiftOp k.toCommRing 1)) (shiftOp k.toCommRing 0) ∧
      BandOpEq (bandBracket (eulerOp k.toCommRing) (shiftOp k.toCommRing 1)) (shiftOp k.toCommRing 1) ∧
      BandOpEq (bandBracket (eulerOp k.toCommRing) (shiftOp k.toCommRing (-1)))
        (bandNeg (shiftOp k.toCommRing (-1))) ∧
      (∀ A B : BandOp k.toCommRing, kacPetersonCocycle A A = k.zero ∧
        kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A)) ∧
      (∀ A B C : BandOp k.toCommRing,
        k.add (k.add (kacPetersonCocycle (bandBracket A B) C)
                     (kacPetersonCocycle (bandBracket B C) A))
              (kacPetersonCocycle (bandBracket C A) B) = k.zero) ∧
      (BandOpEq (bandBracket (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)))
        (bandSmul k.zero (shiftOp k.toCommRing 0)) ∧
       kacPetersonCocycle (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)) = k.one ∧
       ∀ (lam : BandOp k.toCommRing → k.carrier),
         (∀ X Y, BandOpEq X Y → lam X = lam Y) →
         (∀ X Y, lam (bandAdd X Y) = k.add (lam X) (lam Y)) →
         ¬ (∀ X Y, kacPetersonCocycle X Y = lam (bandBracket X Y)))) := by
  sorry

end OMA.S_mo_233860
