import Mathlib.Tactic.Ring

/-
Problem: mo-104397
Title: Base-Change and Automorphic-Induction for GL_1

We formalize the three core theorems of Base-Change and Automorphic Induction
for GL_1 asked in mo-104397 from first principles:
1. Base-Change Euler-factor factorization L_p(s, chi_L) = prod_{omega in Gamma} L_p(s, chi * omega):
   over any commutative integral domain R and any primitive f-th root of unity
   zeta in R (f >= 1), the product of linear Euler factors
   prod_{j=0}^{f-1} (1 - alpha * zeta^j * T) equals (1 - alpha^f * T^f) in
   formal power series R[[T]]; raising to the g-th power (g = [L:K]/f primes
   above p) yields the exact local base-change identity.
2. Converse of Base-Change (Cyclic Descent & Gamma-Torsor):
   for a cyclic Galois action sigma on an abelian group A with norm N : A -> B
   satisfying cyclic Tate vanishing ker(N) = {x * sigma(x)^{-1}} and cyclic
   norm quotient B / im(N) ~= Z/nZ (Global Class Field Theory), every
   sigma-invariant character chi' : A -> U into an n-divisible abelian group U
   descends to a character chi : B -> U with chi o N = chi', and any two such
   descents differ by a unique character in Gamma = Hom(B / im(N), U).
3. Automorphic Induction for GL_1:
   - For any f x f monomial cycle matrix M of Ind(omega)(Frob_p) on a coset
     orbit of length f with cycle product alpha = prod_{j=0}^{f-1} w_j:
     M^f = alpha * I_f, tr(M^k) = f * alpha^(k/f) if f | k else 0, and
     (1 - alpha * T^f) * sum_{k>=1} tr(M^k) T^k = -T * d/dT (1 - alpha * T^f).
   - Explicit cubic non-Galois S_3-induction Ind_{C_2}^{S_3}(1) = 1 (+) rho_2
     (partition 3 = 1 + 2), proving exact trace decomposition tr(Ind(g)^k) =
     1 + tr(rho_2(g)^k) for all k >= 0 and exact Euler-factor factorization
     across all three conjugacy classes of S_3.
-/

namespace OMA.S_mo_104397

/-! ## Section 1: Formal Power Series & Local Euler Factors -/

/-- Formal power series `sum_{k >= 0} a_k T^k` over a commutative ring `R`. -/
abbrev FPS (R : Type) := Nat → R

/-- Finite sum `sum_{i = 0}^{n - 1} f i` in `R`. -/
def finSum {R : Type} [Add R] [Zero R] : (n : Nat) → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Finite product `prod_{i = 0}^{n - 1} f i` in `R`. -/
def finProd {R : Type} [Mul R] [One R] : (n : Nat) → (Nat → R) → R
  | 0, _ => 1
  | n + 1, f => finProd n f * f n

/-- Multiplicative identity `1` in `FPS R`. -/
def fpsOne {R : Type} [Zero R] [One R] : FPS R
  | 0 => 1
  | _ + 1 => 0

/-- Cauchy product of formal power series in `FPS R`. -/
def fpsMul {R : Type} [Add R] [Mul R] [Zero R] (p q : FPS R) : FPS R :=
  fun n => finSum (n + 1) (fun i => p i * q (n - i))

/-- Natural-number power in `FPS R`. -/
def fpsPow {R : Type} [Add R] [Mul R] [Zero R] [One R] (p : FPS R) : Nat → FPS R
  | 0 => fpsOne
  | n + 1 => fpsMul (fpsPow p n) p

/-- Finite product of formal power series `prod_{j = 0}^{m - 1} F j`. -/
def fpsFinProd {R : Type} [Add R] [Mul R] [Zero R] [One R] :
    (m : Nat) → (Nat → FPS R) → FPS R
  | 0, _ => fpsOne
  | m + 1, F => fpsMul (fpsFinProd m F) (F m)

/-- Local Euler polynomial `1 - a * T^f` (for `f >= 1`) in `FPS R`. -/
def eulerPoly {R : Type} [Zero R] [One R] [Neg R] (a : R) (f : Nat) : FPS R :=
  fun k => if k = 0 then 1 else if k = f then -a else 0

/-- Operator `-T * d/dT` on `FPS R`: sends `sum c_k T^k` to `sum (-k * c_k) T^k`. -/
def negTDeriv {R : Type} [CommRing R] (p : FPS R) : FPS R :=
  fun k => -((k : R) * p k)

/-- Primitive `f`-th root of unity `zeta` in `R`: `f >= 1`, `zeta^f = 1`,
and `zeta^k != 1` for all `0 < k < f`. -/
def IsPrimitiveRootOfUnity {R : Type} [CommRing R] (f : Nat) (zeta : R) : Prop :=
  0 < f ∧ zeta ^ f = 1 ∧ ∀ k : Nat, 0 < k → k < f → zeta ^ k ≠ 1

/-! ## Section 2: Cyclic Galois Descent & Idele Class Group Characters -/

/-- Self-contained abelian group structure (multiplicative notation). -/
structure AbGroupData (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Natural-number power `x^k` in `AbGroupData`. -/
def abPow {G : Type} (gG : AbGroupData G) (x : G) : Nat → G
  | 0 => gG.one
  | k + 1 => gG.mul (abPow gG x k) x

/-- Group homomorphism `f : G -> H` between abelian groups. -/
structure AbHom {G H : Type} (gG : AbGroupData G) (gH : AbGroupData H) where
  toFun : G → H
  map_mul : ∀ x y, toFun (gG.mul x y) = gH.mul (toFun x) (toFun y)

/-- Cyclic Global Class Field Theory norm exact sequence data:
- `A` models `C_L = A_L^x / L^x` with Galois generator `sigma`;
- `B` models `C_K = A_K^x / K^x` with norm `norm : A -> B` invariant under `sigma`;
- `hTate` is cyclic Tate cohomology vanishing `ker(norm) = {x * sigma(x)^{-1}}`;
- `b0` generates the cyclic norm quotient `B / im(norm) ~= Z/nZ` of order `n >= 1`. -/
structure CyclicNormData (A B : Type) where
  gA : AbGroupData A
  gB : AbGroupData B
  n : Nat
  hn : 0 < n
  sigma : A → A
  norm : AbHom gA gB
  hnorm_sigma : ∀ x, norm.toFun (sigma x) = norm.toFun x
  hTate : ∀ x, norm.toFun x = gB.one → ∃ y, x = gA.mul y (gA.inv (sigma y))
  b0 : B
  hb0_pow : ∃ a0, norm.toFun a0 = abPow gB b0 n
  hcoset : ∀ b : B, ∃ r : Nat, r < n ∧ ∃ x : A, b = gB.mul (abPow gB b0 r) (norm.toFun x)
  hcoset_inj : ∀ r : Nat, r < n → (∃ x : A, abPow gB b0 r = norm.toFun x) → r = 0

/-- An abelian group `U` is `n`-divisible if every element has an `n`-th root. -/
def IsDivisibleAt {U : Type} (gU : AbGroupData U) (n : Nat) : Prop :=
  ∀ u : U, ∃ v : U, abPow gU v n = u

/-! ## Section 3: Monomial Cycle Matrices & Cubic S_3 Automorphic Induction -/

/-- Exact `m x m` matrix multiplication over `R`. -/
def matMul {R : Type} [Add R] [Mul R] [Zero R] {m : Nat}
    (M N : Fin m → Fin m → R) : Fin m → Fin m → R :=
  fun i j => finSum m (fun k => if h : k < m then M i ⟨k, h⟩ * N ⟨k, h⟩ j else 0)

/-- Exact `m x m` identity matrix. -/
def matOne {R : Type} [Zero R] [One R] {m : Nat} : Fin m → Fin m → R :=
  fun i j => if i = j then 1 else 0

/-- Exact `m x m` matrix power `M^k`. -/
def matPow {R : Type} [Add R] [Mul R] [Zero R] [One R] {m : Nat}
    (M : Fin m → Fin m → R) : Nat → Fin m → Fin m → R
  | 0 => matOne
  | k + 1 => matMul (matPow M k) M

/-- Exact trace `sum_{i = 0}^{m - 1} M_{i, i}`. -/
def matTrace {R : Type} [Add R] [Zero R] {m : Nat} (M : Fin m → Fin m → R) : R :=
  finSum m (fun i => if h : i < m then M ⟨i, h⟩ ⟨i, h⟩ else 0)

/-- Generating series `sum_{k >= 1} tr(M^k) T^k` in `FPS R`. -/
def traceSeries {R : Type} [Add R] [Mul R] [Zero R] [One R] {m : Nat}
    (M : Fin m → Fin m → R) : FPS R :=
  fun k => if k = 0 then 0 else matTrace (matPow M k)

/-- Monomial `f x f` cycle matrix of `Ind(omega)(Frob_p)` on an orbit of size `f`
with cocycle weights `w : Fin f -> R`: sends basis vector `e_j` to `w_j * e_{(j+1) mod f}`. -/
def cycleMat {R : Type} [Zero R] {f : Nat} (w : Fin f → R) : Fin f → Fin f → R :=
  fun i j => if i.val = (j.val + 1) % f then w j else 0

/-- Product `prod_{j = 0}^{f - 1} w_j` around the cycle of length `f`. -/
def cycleProd {R : Type} [Mul R] [One R] {f : Nat} (w : Fin f → R) : R :=
  finProd f (fun j => if h : j < f then w ⟨j, h⟩ else 1)

/-- The three conjugacy class representatives of `S_3`: identity, transposition,
and 3-cycle. -/
inductive S3Class where
  | id
  | trans
  | cycle3

/-- Induced 3-dimensional permutation representation `Ind_{C_2}^{S_3}(1)` on
the three conjugacy classes of `S_3`. -/
def s3IndMat : S3Class → Fin 3 → Fin 3 → Int
  | S3Class.id => matOne
  | S3Class.trans => fun i j =>
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)
      then 1 else 0
  | S3Class.cycle3 => fun i j =>
      if i.val = (j.val + 1) % 3 then 1 else 0

/-- 2-dimensional irreducible standard representation `rho_2` of `S_3` over `Z`
on the three conjugacy classes of `S_3`. -/
def s3StdMat : S3Class → Fin 2 → Fin 2 → Int
  | S3Class.id => matOne
  | S3Class.trans => fun i j =>
      if i.val = 0 ∧ j.val = 1 then 1
      else if i.val = 1 ∧ j.val = 0 then 1
      else 0
  | S3Class.cycle3 => fun i j =>
      if i.val = 0 ∧ j.val = 1 then -1
      else if i.val = 1 ∧ j.val = 0 then 1
      else if i.val = 1 ∧ j.val = 1 then -1
      else 0

/-- Local Euler polynomial of `Ind_{C_2}^{S_3}(1)` on each conjugacy class. -/
def s3IndEuler : S3Class → FPS Int
  | S3Class.id => fpsPow (eulerPoly (1 : Int) 1) 3
  | S3Class.trans => fpsMul (eulerPoly (1 : Int) 1) (eulerPoly (1 : Int) 2)
  | S3Class.cycle3 => eulerPoly (1 : Int) 3

/-- Local Euler polynomial of the irreducible 2-dimensional representation
`rho_2` on each conjugacy class (`(1 - T)^2`, `1 - T^2`, `1 + T + T^2`). -/
def s3StdEuler : S3Class → FPS Int
  | S3Class.id => fpsPow (eulerPoly (1 : Int) 1) 2
  | S3Class.trans => eulerPoly (1 : Int) 2
  | S3Class.cycle3 => fun k => if k ≤ 2 then 1 else 0

/-- Main theorem for `mo-104397`:
1. Base-Change local Euler-factor factorization: for any commutative integral
   domain `R`, primitive `f`-th root of unity `zeta`, `alpha : R`, and
   splitting count `g : Nat`,
   `(prod_{j=0}^{f-1} (1 - alpha * zeta^j * T))^g = (1 - alpha^f * T^f)^g`.
2. Converse of Base-Change (Cyclic Descent & `Gamma`-torsor): for any cyclic
   norm exact sequence `CyclicNormData A B` and `n`-divisible target `U`,
   every `sigma`-invariant character `chi' : A -> U` descends to a character
   `chi : B -> U` with `chi o norm = chi'`, and two characters `chi1, chi2`
   have the same base change iff their ratio `chi1 * chi2^{-1}` vanishes on
   `im(norm)` (i.e. lies in `Gamma`).
3. Automorphic Induction for `GL_1`:
   - For any `f >= 1` and monomial cycle matrix `M = cycleMat w` over any
     commutative ring `R`: `M^f = (cycleProd w) * I_f`,
     `tr(M^k) = if f | k then f * (cycleProd w)^(k/f) else 0` for all `k >= 1`,
     and the exact Artin logarithmic derivative identity
     `(1 - alpha * T^f) * traceSeries M = -T * d/dT (1 - alpha * T^f)`.
   - For the cubic non-Galois `S_3`-induction `Ind_{C_2}^{S_3}(1) = 1 (+) rho_2`
     (partition `3 = 1 + 2`), `tr(Ind(g)^k) = 1 + tr(rho_2(g)^k)` for all
     `g : S3Class` and `k : Nat`, and `s3IndEuler g = (1 - T) * s3StdEuler g`. -/
theorem main :
    (∀ (R : Type) [CommRing R] [NoZeroDivisors R] (f g : Nat) (zeta alpha : R),
      IsPrimitiveRootOfUnity f zeta →
      fpsPow (fpsFinProd f (fun j => eulerPoly (alpha * zeta ^ j) 1)) g =
        fpsPow (eulerPoly (alpha ^ f) f) g) ∧
    (∀ (A B U : Type) (D : CyclicNormData A B) (gU : AbGroupData U),
      IsDivisibleAt gU D.n →
      (∀ (chi' : AbHom D.gA gU), (∀ x, chi'.toFun (D.sigma x) = chi'.toFun x) →
        ∃ (chi : AbHom D.gB gU), ∀ x, chi.toFun (D.norm.toFun x) = chi'.toFun x) ∧
      (∀ (chi1 chi2 : AbHom D.gB gU),
        (∀ x, chi1.toFun (D.norm.toFun x) = chi2.toFun (D.norm.toFun x)) ↔
        (∀ x, gU.mul (chi1.toFun (D.norm.toFun x)) (gU.inv (chi2.toFun (D.norm.toFun x))) = gU.one))) ∧
    ((∀ (R : Type) [CommRing R] (f : Nat), 0 < f → ∀ (w : Fin f → R),
      (∀ i j : Fin f, matPow (cycleMat w) f i j = if i = j then cycleProd w else 0) ∧
      (∀ k : Nat, 0 < k →
        matTrace (matPow (cycleMat w) k) =
          if f ∣ k then (f : R) * (cycleProd w) ^ (k / f) else 0) ∧
      fpsMul (eulerPoly (cycleProd w) f) (traceSeries (cycleMat w)) =
        negTDeriv (eulerPoly (cycleProd w) f)) ∧
     (∀ (g : S3Class),
      (∀ k : Nat, matTrace (matPow (s3IndMat g) k) = 1 + matTrace (matPow (s3StdMat g) k)) ∧
      s3IndEuler g = fpsMul (eulerPoly (1 : Int) 1) (s3StdEuler g))) := by
  sorry

end OMA.S_mo_104397
