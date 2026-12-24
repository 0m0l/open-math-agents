import Mathlib.Init

/-!
# Formal Statement for mo-491404:
# Hall-Littlewood polynomials as point counting

Reference: MathOverflow 491404 ("Hall-Littlewood polynomials as point counting").

This formalization establishes from first principles (sole import `Mathlib.Init`, zero
`Classical.choice`) the exact finite-field point-counting interpretations of Hall-Littlewood
polynomials `P_lambda(x; t)`, Kostka-Foulkes polynomials `K_{lambda, mu}(t)`, and Hall
polynomials `g^lambda_{mu, nu}(q)` over an arbitrary finite field `F_q`:

1. **Macdonald Hall-Littlewood Polynomials & Boundary Specializations**:
   - Exact `S_3`-alternant definition of `P_lambda(x_0, x_1, x_2; t)` for all partitions of
     weight `1, 2, 3`, clearing denominators via `v_lambda(t) * Delta(x) * P_lambda(x; t)`.
   - Boundary specializations `P_lambda(x; 0) = s_lambda(x)` (Schur polynomials) and
     `P_lambda(x; 1) = m_lambda(x)` (monomial symmetric polynomials).
   - Exact Kostka-Foulkes transition `s_lambda(x) = sum_mu K_{lambda, mu}(t) * P_mu(x; t)`
     and homogenized inversion `K_homog(lambda, mu; 1, t) = K_{lambda, mu}(t)`,
     `K_homog(lambda, mu; q, 1) = tilde{K}_{lambda, mu}(q) = q^{n(mu)} K_{lambda, mu}(q^{-1})`.
   - Hall-Littlewood Pieri multiplication `P_mu(x; t) * P_{(1)}(x; t) = sum_lambda f^lambda_{mu,(1)}(t) P_lambda(x; t)`
     linking the structure constants `f^lambda_{mu,nu}(t)` to the Hall polynomials
     `g^lambda_{mu,nu}(q) = q^{n(lambda)-n(mu)-n(nu)} f^lambda_{mu,nu}(q^{-1})`.

2. **Variety #1 — Springer Fibers `B_u(F_q)` (Complete `u`-Invariant Flags in `F_q^3`)**:
   - Over an arbitrary finite field `K` of cardinality `q >= 2`, for every nilpotent Jordan type
     `mu in {(3), (2,1), (1,1,1)}`, the Springer fiber `B_{u_mu}(F_q)` of complete `u_mu`-invariant
     flags `0 < V_1 < V_2 < F_q^3` has exact cardinality (via explicit bijection with `Fin N`)
     `|B_{u_mu}(F_q)| = sum_{lambda |- 3} f^lambda * tilde{K}_{lambda, mu}(q)`:
     `1` for `mu = (3)`, `2q + 1` for `mu = (2,1)`, and `q^3 + 2q^2 + 2q + 1` for `mu = (1,1,1)`.

3. **Variety #2 — Spaltenstein Partial Flags & Hall Submodule Counting over `F_q`**:
   - For every Jordan type `mu |- 3`, the 1-step Spaltenstein variety `Gr(1, 3)^{u_mu}(F_q)` of
     `u_mu`-invariant lines has exact cardinality `tilde{K}_{(3), mu}(q) + tilde{K}_{(2,1), mu}(q)`
     (`1`, `q + 1`, `q^2 + q + 1`).
   - In the nilpotent `F_q[T]`-module `M_{(2,1)} = (F_q^3, u_{(2,1)})`, the `u_{(2,1)}`-invariant
     lines with quotient of type `(1,1)` and `(2)` have exact cardinalities `1 = g^{(2,1)}_{(1,1),(1)}(q)`
     and `q = g^{(2,1)}_{(2),(1)}(q)`, matching the Hall-Littlewood Pieri structure constants.

4. **General-`n` Flag Variety & Grassmannian `q`-Analogues**:
   - For all `q, n, k : Nat`, the Gaussian `q`-binomial `qBinom q n k` satisfies the cell-decomposition
     recursion, `qBinom q n k * qFact q k * qFact q (n - k) = qFact q n` (`k <= n`), and
     `glOrder q n = (q - 1)^n * q^(n*(n-1)/2) * qFact q n` for all `q >= 1`, identifying
     `|Fl_n(F_q)| = |GL_n(F_q)| / |B_n(F_q)| = [n]_q!`.

5. **Non-Vacuity**: Concrete finite fields `finFieldF2` (`q = 2`) and `finFieldF3` (`q = 3`).
-/

namespace OMA.S_mo_491404

/-- First-principles finite field `F_q` with carrier `Fin q` and `2 <= q`. -/
structure FinField where
  q : Nat
  hq : 2 ≤ q
  zero : Fin q
  one : Fin q
  add : Fin q → Fin q → Fin q
  neg : Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  inv : Fin q → Fin q
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

/-- Concrete finite field `F_2` on `Fin 2`. -/
def finFieldF2 : FinField where
  q := 2
  hq := by decide
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.1 + b.1) % 2, Nat.mod_lt _ (by decide)⟩
  neg a := a
  mul a b := ⟨(a.1 * b.1) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide
  one_ne_zero := by decide

/-- Concrete finite field `F_3` on `Fin 3`. -/
def finFieldF3 : FinField where
  q := 3
  hq := by decide
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.1 + b.1) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.1) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.1 * b.1) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide
  one_ne_zero := by decide

/-- Constructive exact cardinality `|alpha| = N` via an explicit bijection with `Fin N`. -/
def EquivFin (α : Type) (N : Nat) : Prop :=
  ∃ (toFun : α → Fin N) (invFun : Fin N → α),
    (∀ a, invFun (toFun a) = a) ∧ (∀ i, toFun (invFun i) = i)

/-- Partitions of `3`. -/
inductive Partition3 : Type
  | p3
  | p21
  | p111
  deriving DecidableEq

/-- Parts `(lam_0, lam_1, lam_2)` of a partition of `3`. -/
def part3Tuple : Partition3 → Nat × Nat × Nat
  | .p3 => (3, 0, 0)
  | .p21 => (2, 1, 0)
  | .p111 => (1, 1, 1)

/-- Macdonald `n(mu) = sum_i (i - 1) * mu_i` for partitions of `3`. -/
def nPart3 : Partition3 → Nat
  | .p3 => 0
  | .p21 => 1
  | .p111 => 3

/-- Dimension `f^lambda = dim S^lambda` of the symmetric group irreducible representation. -/
def fDeg3 : Partition3 → Nat
  | .p3 => 1
  | .p21 => 2
  | .p111 => 1

/-- Vandermonde determinant `(x0 - x1)(x0 - x2)(x1 - x2)`. -/
def vdm3 (x0 x1 x2 : Int) : Int :=
  (x0 - x1) * (x0 - x2) * (x1 - x2)

/-- One term of the `S_3` Macdonald Hall-Littlewood alternant. -/
def hlTerm (a b c : Nat) (t u v w : Int) : Int :=
  u ^ a * v ^ b * w ^ c * (u - t * v) * (u - t * w) * (v - t * w)

/-- Full `S_3` Macdonald Hall-Littlewood alternant
`sum_{w in S_3} sgn(w) x_{w(0)}^a x_{w(1)}^b x_{w(2)}^c prod_{i<j} (x_{w(i)} - t x_{w(j)})`. -/
def hlAlternant (a b c : Nat) (t x0 x1 x2 : Int) : Int :=
  hlTerm a b c t x0 x1 x2
  - hlTerm a b c t x0 x2 x1
  - hlTerm a b c t x1 x0 x2
  + hlTerm a b c t x1 x2 x0
  + hlTerm a b c t x2 x0 x1
  - hlTerm a b c t x2 x1 x0

/-- Monomial symmetric polynomials `m_lambda(x_0, x_1, x_2)` for weight `3`. -/
def monSym3 (μ : Partition3) (x0 x1 x2 : Int) : Int :=
  match μ with
  | .p3 => x0 ^ 3 + x1 ^ 3 + x2 ^ 3
  | .p21 =>
    x0 ^ 2 * x1 + x0 ^ 2 * x2 + x1 ^ 2 * x0 + x1 ^ 2 * x2 + x2 ^ 2 * x0 + x2 ^ 2 * x1
  | .p111 => x0 * x1 * x2

/-- Schur polynomials `s_lambda(x_0, x_1, x_2)` for weight `3`. -/
def schur3 (lam : Partition3) (x0 x1 x2 : Int) : Int :=
  match lam with
  | .p3 => monSym3 .p3 x0 x1 x2 + monSym3 .p21 x0 x1 x2 + monSym3 .p111 x0 x1 x2
  | .p21 => monSym3 .p21 x0 x1 x2 + 2 * monSym3 .p111 x0 x1 x2
  | .p111 => monSym3 .p111 x0 x1 x2

/-- Macdonald normalization `v_lambda(t)` in 3 variables for weight `3`. -/
def vLam3 (lam : Partition3) (t : Int) : Int :=
  match lam with
  | .p3 => 1 + t
  | .p21 => 1
  | .p111 => (1 + t) * (1 + t + t ^ 2)

/-- Hall-Littlewood polynomials `P_lambda(x_0, x_1, x_2; t)` for weight `3`. -/
def hlP3 (lam : Partition3) (t x0 x1 x2 : Int) : Int :=
  match lam with
  | .p3 =>
    monSym3 .p3 x0 x1 x2
    + (1 - t) * monSym3 .p21 x0 x1 x2
    + (1 - t) ^ 2 * monSym3 .p111 x0 x1 x2
  | .p21 =>
    monSym3 .p21 x0 x1 x2 + (2 - t - t ^ 2) * monSym3 .p111 x0 x1 x2
  | .p111 => monSym3 .p111 x0 x1 x2

/-- Hall-Littlewood polynomial `P_{(2)}(x_0, x_1, x_2; t)`. -/
def hlP2 (t x0 x1 x2 : Int) : Int :=
  (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + (1 - t) * (x0 * x1 + x0 * x2 + x1 * x2)

/-- Hall-Littlewood polynomial `P_{(1,1)}(x_0, x_1, x_2; t)`. -/
def hlP11 (x0 x1 x2 : Int) : Int :=
  x0 * x1 + x0 * x2 + x1 * x2

/-- Hall-Littlewood polynomial `P_{(1)}(x_0, x_1, x_2; t)`. -/
def hlP1 (x0 x1 x2 : Int) : Int :=
  x0 + x1 + x2

/-- Homogenized Kostka-Foulkes polynomial `K_homog(lambda, mu; q, t)` of degree `n(mu)`:
specializes at `q = 1` to `K_{lambda, mu}(t)` and at `t = 1` to `tilde{K}_{lambda, mu}(q)`. -/
def kfHomog (lam μ : Partition3) (q t : Int) : Int :=
  match lam, μ with
  | .p3, .p3 => 1
  | .p3, .p21 => t
  | .p3, .p111 => t ^ 3
  | .p21, .p21 => q
  | .p21, .p111 => q ^ 2 * t + q * t ^ 2
  | .p111, .p111 => q ^ 3
  | _, _ => 0

/-- Modified Kostka-Foulkes polynomial `tilde{K}_{lambda, mu}(q) = q^{n(mu)} K_{lambda, mu}(q^{-1})`. -/
def kfTilde (lam μ : Partition3) (q : Nat) : Nat :=
  match lam, μ with
  | .p3, .p3 => 1
  | .p3, .p21 => 1
  | .p3, .p111 => 1
  | .p21, .p21 => q
  | .p21, .p111 => q * q + q
  | .p111, .p111 => q * q * q
  | _, _ => 0

/-- Green / Springer point-count polynomial `sum_{lambda |- 3} f^lambda * tilde{K}_{lambda, mu}(q)`. -/
def springerCount (μ : Partition3) (q : Nat) : Nat :=
  fDeg3 .p3 * kfTilde .p3 μ q + fDeg3 .p21 * kfTilde .p21 μ q + fDeg3 .p111 * kfTilde .p111 μ q

/-- Spaltenstein 1-step partial-flag point-count polynomial `tilde{K}_{(3), mu}(q) + tilde{K}_{(2,1), mu}(q)`. -/
def spalt12Count (μ : Partition3) (q : Nat) : Nat :=
  kfTilde .p3 μ q + kfTilde .p21 μ q

/-- 3-dimensional vector space `K^3` over a finite field `K`. -/
def Vec3 (K : FinField) : Type := Fin K.q × Fin K.q × Fin K.q

/-- Scalar multiplication on `K^3`. -/
def smul3 (K : FinField) (c : Fin K.q) (v : Vec3 K) : Vec3 K :=
  (K.mul c v.1, K.mul c v.2.1, K.mul c v.2.2)

/-- Standard bilinear pairing on `K^3`. -/
def dot3 (K : FinField) (w v : Vec3 K) : Fin K.q :=
  K.add (K.add (K.mul w.1 v.1) (K.mul w.2.1 v.2.1)) (K.mul w.2.2 v.2.2)

/-- Canonical projective normalization: first nonzero coordinate equals `1`. -/
def IsNormVec3 (K : FinField) (v : Vec3 K) : Prop :=
  v.1 = K.one ∨
  (v.1 = K.zero ∧ v.2.1 = K.one) ∨
  (v.1 = K.zero ∧ v.2.1 = K.zero ∧ v.2.2 = K.one)

/-- Projective plane `P(K^3)` (1-dimensional subspaces of `K^3`). -/
def Line3 (K : FinField) : Type := { v : Vec3 K // IsNormVec3 K v }

/-- Dual projective plane `P((K^3)^*)` (2-dimensional subspaces `ker(w)` of `K^3`). -/
def Plane3 (K : FinField) : Type := { w : Vec3 K // IsNormVec3 K w }

/-- Complete flag variety `Fl_3(K) = {(L, W) : L subset W}`. -/
def Flag3 (K : FinField) : Type :=
  { p : Line3 K × Plane3 K // dot3 K p.2.1 p.1.1 = K.zero }

/-- Canonical nilpotent endomorphism `u_mu : K^3 -> K^3` of Jordan type `mu |- 3`. -/
def nilpOp (K : FinField) (μ : Partition3) (v : Vec3 K) : Vec3 K :=
  match μ with
  | .p3 => (v.2.1, v.2.2, K.zero)
  | .p21 => (v.2.1, K.zero, K.zero)
  | .p111 => (K.zero, K.zero, K.zero)

/-- `u`-invariance of the line `span(v)`. -/
def LineInv (K : FinField) (μ : Partition3) (v : Vec3 K) : Prop :=
  ∃ c : Fin K.q, nilpOp K μ v = smul3 K c v

/-- `u`-invariance of the 2-plane `ker(w)`. -/
def PlaneInv (K : FinField) (μ : Partition3) (w : Vec3 K) : Prop :=
  ∀ x : Vec3 K, dot3 K w x = K.zero → dot3 K w (nilpOp K μ x) = K.zero

/-- Springer fiber `B_{u_mu}(K)` of complete `u_mu`-invariant flags in `K^3`. -/
def SpringerFiber3 (K : FinField) (μ : Partition3) : Type :=
  { fl : Flag3 K // LineInv K μ fl.1.1.1 ∧ PlaneInv K μ fl.1.2.1 }

/-- Spaltenstein 1-step variety `Gr(1, 3)^{u_mu}(K)` of `u_mu`-invariant lines in `K^3`. -/
def InvLine3 (K : FinField) (μ : Partition3) : Type :=
  { l : Line3 K // LineInv K μ l.1 }

/-- Quotient-zero predicate: `im(u_mu) subseteq span(v)`, so `u_mu` acts as `0` on `K^3 / span(v)`. -/
def QuotZero (K : FinField) (μ : Partition3) (v : Vec3 K) : Prop :=
  ∀ x : Vec3 K, ∃ c : Fin K.q, nilpOp K μ x = smul3 K c v

/-- Hall submodule count set `{L <= M_{(2,1)} : M_{(2,1)}/L ~= M_{(1,1)}}`. -/
def HallSub21To11 (K : FinField) : Type :=
  { l : InvLine3 K .p21 // QuotZero K .p21 l.1.1 }

/-- Hall submodule count set `{L <= M_{(2,1)} : M_{(2,1)}/L ~= M_{(2)}}`. -/
def HallSub21To2 (K : FinField) : Type :=
  { l : InvLine3 K .p21 // ¬ QuotZero K .p21 l.1.1 }

/-- `q`-integer `[n]_q = 1 + q + ... + q^{n-1}`. -/
def qInt (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + q * qInt q n

/-- `q`-factorial `[n]_q! = prod_{k=1}^n [k]_q = |Fl_n(F_q)|`. -/
def qFact (q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => qInt q (n + 1) * qFact q n

/-- Gaussian `q`-binomial coefficient `binom(n, k)_q = |Gr(k, n)(F_q)|`. -/
def qBinom (q : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

/-- Helper product `prod_{i=0}^{k-1} (q^m - q^i)`. -/
def glOrderAux (q m : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => (q ^ m - q ^ i) * glOrderAux q m i

/-- Order `|GL_n(F_q)| = prod_{i=0}^{n-1} (q^n - q^i)`. -/
def glOrder (q n : Nat) : Nat :=
  glOrderAux q n n

/-- Main theorem (mo-491404):
1. **Macdonald Hall-Littlewood Polynomials, Specializations, Kostka-Foulkes & Pieri**:
   - Exact `S_3`-alternant identities `hlAlternant = v_lambda(t) * Delta(x) * P_lambda(x; t)`
     for all partitions of weights `1, 2, 3`.
   - Boundary specializations `P_lambda(x; 0) = s_lambda(x)` and `P_lambda(x; 1) = m_lambda(x)`.
   - Kostka-Foulkes transition `s_lambda(x) = sum_mu K_{lambda, mu}(t) P_mu(x; t)` and
     homogenized inversion `kfHomog(lambda, mu; q, 1) = tilde{K}_{lambda, mu}(q)` with
     degree `n(mu)`.
   - Hall-Littlewood Pieri multiplications `P_{(2)} * P_{(1)} = P_{(3)} + P_{(2,1)}` and
     `P_{(1,1)} * P_{(1)} = P_{(2,1)} + (1 + t + t^2) P_{(1,1,1)}`.
2. **Springer Fiber Point Counting over Arbitrary Finite Field `F_q`**:
   For every `K : FinField` and every Jordan type `mu |- 3`,
   `|SpringerFiber3 K mu| = springerCount mu K.q = sum_lambda f^lambda * tilde{K}_{lambda, mu}(q)`.
3. **Spaltenstein Partial Flags & Hall Submodule Point Counting over `F_q`**:
   For every `K : FinField` and every `mu |- 3`,
   `|InvLine3 K mu| = spalt12Count mu K.q = tilde{K}_{(3), mu}(q) + tilde{K}_{(2,1), mu}(q)`,
   `|HallSub21To11 K| = 1`, and `|HallSub21To2 K| = K.q`.
4. **General-`n` Grassmannian & Flag Variety `q`-Analogues**:
   For all `q, n, k : Nat`, `k <= n -> qBinom q n k * qFact q k * qFact q (n - k) = qFact q n`,
   and for all `1 <= q`, `glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n`.
5. **Non-Vacuity**: `finFieldF2.q = 2` and `finFieldF3.q = 3`. -/
theorem main :
    (∀ (lam : Partition3) (t x0 x1 x2 : Int),
      let (a, b, c) := part3Tuple lam
      hlAlternant a b c t x0 x1 x2 = vLam3 lam t * vdm3 x0 x1 x2 * hlP3 lam t x0 x1 x2 ∧
      hlP3 lam 0 x0 x1 x2 = schur3 lam x0 x1 x2 ∧
      hlP3 lam 1 x0 x1 x2 = monSym3 lam x0 x1 x2 ∧
      schur3 lam x0 x1 x2 =
        kfHomog lam .p3 1 t * hlP3 .p3 t x0 x1 x2 +
        kfHomog lam .p21 1 t * hlP3 .p21 t x0 x1 x2 +
        kfHomog lam .p111 1 t * hlP3 .p111 t x0 x1 x2) ∧
    (∀ (lam μ : Partition3) (q : Nat),
      kfHomog lam μ (q : Int) 1 = (kfTilde lam μ q : Int) ∧
      ∀ (s : Int), kfHomog lam μ (s * (q : Int)) s = s ^ nPart3 μ * (kfTilde lam μ q : Int)) ∧
    (∀ (t x0 x1 x2 : Int),
      hlAlternant 2 0 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP2 t x0 x1 x2 ∧
      hlAlternant 1 1 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP11 x0 x1 x2 ∧
      hlAlternant 1 0 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP1 x0 x1 x2 ∧
      hlP2 t x0 x1 x2 * hlP1 x0 x1 x2 =
        hlP3 .p3 t x0 x1 x2 + hlP3 .p21 t x0 x1 x2 ∧
      hlP11 x0 x1 x2 * hlP1 x0 x1 x2 =
        hlP3 .p21 t x0 x1 x2 + (1 + t + t ^ 2) * hlP3 .p111 t x0 x1 x2) ∧
    (∀ (K : FinField) (μ : Partition3),
      EquivFin (SpringerFiber3 K μ) (springerCount μ K.q) ∧
      EquivFin (InvLine3 K μ) (spalt12Count μ K.q)) ∧
    (∀ (K : FinField),
      EquivFin (HallSub21To11 K) 1 ∧
      EquivFin (HallSub21To2 K) K.q) ∧
    (∀ (q n k : Nat),
      (k ≤ n → qBinom q n k * qFact q k * qFact q (n - k) = qFact q n) ∧
      (1 ≤ q → glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n)) ∧
    (finFieldF2.q = 2 ∧ finFieldF3.q = 3) := by
  sorry

end OMA.S_mo_491404
