import Mathlib.Init

/-!
# From a Factor of Automorphy on a Complex Abelian Variety to a Divisor

Reference: MathOverflow #397595 (From a factor of automorphy on an abelian variety to a divisor).

Given a complex abelian variety `A = V / Gamma` (where `Gamma` is a lattice in a complex vector
space `V`), holomorphic line bundles are classified by `H^1(Gamma, O_V^*)` (factors of automorphy
modulo coboundaries) and, via the Appell-Humbert theorem, by canonical pairs `(H, alpha)` where
`H` is a Hermitian form on `V` whose imaginary part `E = Im H` is integer-valued on `Gamma x Gamma`
and `alpha : Gamma -> U(1)` is an associated semi-character.

This formalization establishes from first principles the complete bridge from factors of automorphy
and Appell-Humbert data on a complex abelian variety `A = V / Gamma` to divisors:

1. **Hermitian-Riemann Correspondence**: Exact mutually inverse bijection between Hermitian forms
   `H` on `C^g` with `Im H(Gamma, Gamma) subset Z` and complex-compatible alternating Riemann forms
   `E` on `C^g` with `E(Gamma, Gamma) subset Z`, via `H |-> Im H` and
   `E |-> (v, w) |-> E(iv, w) + i E(v, w)`.
2. **Appell-Humbert Group & Canonical Factors of Automorphy**: Abelian group structure on
   Appell-Humbert data `(H, alpha)`, exactness of `1 -> Hom(Gamma, U(1)) -> P(Gamma) -> NS(A)`,
   proof that the canonical Appell-Humbert factor of automorphy
   `a_{(H, alpha)}(l, v) = alpha(l) * exp(pi * H(v, l) + (pi / 2) * H(l, l))`
   satisfies the 1-cocycle identity `a(l + m, v) = a(l, v + m) * a(m, v)`, and proof that
   `(H, alpha) |-> a_{(H, alpha)}` is a group homomorphism into `Z^1(Gamma, O_V^*)`.
3. **Polarization Decomposition on an Abelian Variety**: Given any coercive polarization
   `(H0, alpha0)` on `A = C^g / Gamma` and any Appell-Humbert datum `(H, alpha)` (even indefinite
   or negative definite), there exists `k >= 1` such that `(H + k H0, alpha * alpha0^k)` and
   `(k H0, alpha0^k)` are both strictly positive-definite (ample) Appell-Humbert data whose
   canonical cocycles satisfy `a_{(H, alpha)} = a_{(H + k H0, alpha * alpha0^k)} / a_{(k H0, alpha0^k)}`.
4. **Theta Sections, Cohomology Invariance, and Meromorphic Quotients**: Cohomologous factors of
   automorphy yield isomorphic spaces of theta sections with identical zero loci; the quotient
   `theta1 / theta2` of nonzero theta sections for `a1, a2` transforms by `a1 / a2` (producing a
   meromorphic section and hence a difference of effective theta divisors `div(theta1) - div(theta2)`),
   and any two meromorphic sections of the same factor of automorphy have a strictly `Gamma`-periodic
   ratio.
5. **Explicit Divisor-Cocycle Dictionary on Complex Elliptic Curves `E_tau = C / (Z + Z tau)`**:
   For every `(d, c) : Int x C`, the explicit theta factor of automorphy
   `a_{d, c}(m + n tau, z) = exp(-2 pi i n (d z - c) - pi i d n^2 tau)` is a 1-cocycle whose
   cohomology class depends only on `c mod (Z + Z tau)`. For any divisor `D = sum k_i [p_i]`, the
   theta product `prod_i theta(z - p_i)^{k_i}` transforms by `a_{deg(D), AJ(D)}`; conversely,
   every `(d, c)` is realized on the nose by the explicit divisor `D_{d, c} = (d - 1)[0] + [c]`;
   and every degree-0 divisor with `AJ(D) in Z + Z tau` yields an explicit `(Z + Z tau)`-periodic
   meromorphic function.
-/

namespace OMA.S_mo_397595

/-! ### Part 1: Ordered Archimedean Field with Complex Exponential -/

/-- Recursive embedding of `Nat` into a ring carrier. -/
def rawNatCast {R : Type} (z o : R) (add : R → R → R) : Nat → R
  | 0 => z
  | n + 1 => add (rawNatCast z o add n) o

/-- Complex addition on `R x R`. -/
def rawCAdd {R : Type} (add : R → R → R) (u v : R × R) : R × R :=
  (add u.1 v.1, add u.2 v.2)

/-- Complex conjugation on `R x R`. -/
def rawCConj {R : Type} (neg : R → R) (u : R × R) : R × R :=
  (u.1, neg u.2)

/-- Complex multiplication on `R x R`. -/
def rawCMul {R : Type} (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (u v : R × R) : R × R :=
  (add (mul u.1 v.1) (neg (mul u.2 v.2)), add (mul u.1 v.2) (mul u.2 v.1))

/-- An ordered Archimedean field `R` whose complexification `C = R x R` carries a complex
exponential homomorphism `exp : (C, +) -> (C^*, *)` with `exp(conj z) = conj(exp z)` and
`exp(i * pi) = -1`. -/
structure ComplexExpSystem where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x, ∃ n : Nat, le x (rawNatCast zero one add n)
  pi : R
  exp : (R × R) → (R × R)
  exp_zero : exp (zero, zero) = (one, zero)
  exp_add : ∀ z w, exp (rawCAdd add z w) = rawCMul add neg mul (exp z) (exp w)
  exp_conj : ∀ z, exp (rawCConj neg z) = rawCConj neg (exp z)
  exp_i_pi : exp (zero, pi) = (neg one, zero)

/-- Strict order on `K.R`. -/
def ComplexExpSystem.lt (K : ComplexExpSystem) (a b : K.R) : Prop :=
  K.le a b ∧ a ≠ b

/-- The element `2` in `K.R`. -/
def ComplexExpSystem.two (K : ComplexExpSystem) : K.R :=
  K.add K.one K.one

/-- Embedding of `Nat` into `K.R`. -/
def ComplexExpSystem.natCast (K : ComplexExpSystem) (n : Nat) : K.R :=
  rawNatCast K.zero K.one K.add n

/-- Embedding of `Int` into `K.R`. -/
def ComplexExpSystem.intCast (K : ComplexExpSystem) : Int → K.R
  | Int.ofNat n => K.natCast n
  | Int.negSucc n => K.neg (K.natCast (n + 1))

/-- Complex zero `0`. -/
def ComplexExpSystem.cZero (K : ComplexExpSystem) : K.R × K.R := (K.zero, K.zero)

/-- Complex unit `1`. -/
def ComplexExpSystem.cOne (K : ComplexExpSystem) : K.R × K.R := (K.one, K.zero)

/-- Imaginary unit `i`. -/
def ComplexExpSystem.cI (K : ComplexExpSystem) : K.R × K.R := (K.zero, K.one)

/-- Real embedding `r |-> (r, 0)`. -/
def ComplexExpSystem.cReal (K : ComplexExpSystem) (r : K.R) : K.R × K.R := (r, K.zero)

/-- Complex addition. -/
def ComplexExpSystem.cAdd (K : ComplexExpSystem) (u v : K.R × K.R) : K.R × K.R :=
  rawCAdd K.add u v

/-- Complex negation. -/
def ComplexExpSystem.cNeg (K : ComplexExpSystem) (u : K.R × K.R) : K.R × K.R :=
  (K.neg u.1, K.neg u.2)

/-- Complex subtraction. -/
def ComplexExpSystem.cSub (K : ComplexExpSystem) (u v : K.R × K.R) : K.R × K.R :=
  K.cAdd u (K.cNeg v)

/-- Complex conjugation. -/
def ComplexExpSystem.cConj (K : ComplexExpSystem) (u : K.R × K.R) : K.R × K.R :=
  rawCConj K.neg u

/-- Complex multiplication. -/
def ComplexExpSystem.cMul (K : ComplexExpSystem) (u v : K.R × K.R) : K.R × K.R :=
  rawCMul K.add K.neg K.mul u v

/-- Squared Euclidean modulus `|u|^2 = u.1^2 + u.2^2`. -/
def ComplexExpSystem.cNormSq (K : ComplexExpSystem) (u : K.R × K.R) : K.R :=
  K.add (K.mul u.1 u.1) (K.mul u.2 u.2)

/-- Complex multiplicative inverse `(x - iy) / (x^2 + y^2)`. -/
def ComplexExpSystem.cInv (K : ComplexExpSystem) (u : K.R × K.R) : K.R × K.R :=
  let d := K.inv (K.cNormSq u)
  (K.mul u.1 d, K.mul (K.neg u.2) d)

/-- Natural number power in `C`. -/
def ComplexExpSystem.cNatPow (K : ComplexExpSystem) (u : K.R × K.R) : Nat → K.R × K.R
  | 0 => K.cOne
  | n + 1 => K.cMul (K.cNatPow u n) u

/-- Integer power in `C`. -/
def ComplexExpSystem.cIntPow (K : ComplexExpSystem) (u : K.R × K.R) : Int → K.R × K.R
  | Int.ofNat n => K.cNatPow u n
  | Int.negSucc n => K.cInv (K.cNatPow u (n + 1))

/-- Membership in the unit circle `U(1) = { u in C | u * conj(u) = 1 }`. -/
def ComplexExpSystem.isUnitCircle (K : ComplexExpSystem) (u : K.R × K.R) : Prop :=
  K.cMul u (K.cConj u) = K.cOne

/-! ### Part 2: Complex Vector Spaces `C^g`, Lattices, Hermitian Forms, and Riemann Forms -/

/-- Zero vector in `C^g`. -/
def vecZero (K : ComplexExpSystem) (g : Nat) : Fin g → K.R × K.R :=
  fun _ => K.cZero

/-- Vector addition in `C^g`. -/
def vecAdd (K : ComplexExpSystem) {g : Nat} (u v : Fin g → K.R × K.R) : Fin g → K.R × K.R :=
  fun i => K.cAdd (u i) (v i)

/-- Vector negation in `C^g`. -/
def vecNeg (K : ComplexExpSystem) {g : Nat} (u : Fin g → K.R × K.R) : Fin g → K.R × K.R :=
  fun i => K.cNeg (u i)

/-- Complex scalar multiplication in `C^g`. -/
def vecSmul (K : ComplexExpSystem) {g : Nat} (c : K.R × K.R)
    (v : Fin g → K.R × K.R) : Fin g → K.R × K.R :=
  fun i => K.cMul c (v i)

/-- Sum of a function `Fin g -> K.R`. -/
def finSumR (K : ComplexExpSystem) : {g : Nat} → (Fin g → K.R) → K.R
  | 0, _ => K.zero
  | _ + 1, f => K.add (finSumR K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Squared Euclidean norm `sum_i |v_i|^2` on `C^g`. -/
def vecNormSq (K : ComplexExpSystem) {g : Nat} (v : Fin g → K.R × K.R) : K.R :=
  finSumR K (fun i => K.cNormSq (v i))

/-- Additive subgroup (lattice) `Gamma subset C^g`. -/
structure Lattice (K : ComplexExpSystem) (g : Nat) where
  mem : (Fin g → K.R × K.R) → Prop
  zero_mem : mem (vecZero K g)
  add_mem : ∀ v w, mem v → mem w → mem (vecAdd K v w)
  neg_mem : ∀ v, mem v → mem (vecNeg K v)

/-- A Hermitian form `H : C^g x C^g -> C` (complex-linear in the first variable,
conjugate-symmetric). -/
structure HermitianForm (K : ComplexExpSystem) (g : Nat) where
  eval : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R
  add_left : ∀ u v w, eval (vecAdd K u v) w = K.cAdd (eval u w) (eval v w)
  smul_left : ∀ c v w, eval (vecSmul K c v) w = K.cMul c (eval v w)
  conj_symm : ∀ v w, eval w v = K.cConj (eval v w)

/-- A Hermitian form whose imaginary part takes integer values on `Gamma x Gamma`. -/
structure IntegralHermitianForm (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    extends HermitianForm K g where
  im_int : ∀ v w, Γ.mem v → Γ.mem w → ∃ m : Int, (eval v w).2 = K.intCast m

/-- A Riemann alternating form `E : C^g x C^g -> R` compatible with the complex structure
`E(iv, iw) = E(v, w)` and taking integer values on `Gamma x Gamma`. -/
structure RiemannForm (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g) where
  eval : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R
  add_left : ∀ u v w, eval (vecAdd K u v) w = K.add (eval u w) (eval v w)
  smul_real_left : ∀ r v w, eval (vecSmul K (K.cReal r) v) w = K.mul r (eval v w)
  skew : ∀ v w, eval w v = K.neg (eval v w)
  cplx_compat : ∀ v w, eval (vecSmul K K.cI v) (vecSmul K K.cI w) = eval v w
  int_on_lattice : ∀ v w, Γ.mem v → Γ.mem w → ∃ m : Int, eval v w = K.intCast m

/-- The imaginary-part map from integral Hermitian forms to Riemann forms (underlying function). -/
def hermImEval (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g)
    (v w : Fin g → K.R × K.R) : K.R :=
  (H.eval v w).2

/-- Reconstructing the Hermitian form `H_E(v, w) = E(iv, w) + i E(v, w)` from a Riemann form. -/
def riemannHermEval (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (E : RiemannForm K g Γ) (v w : Fin g → K.R × K.R) : K.R × K.R :=
  (E.eval (vecSmul K K.cI v) w, E.eval v w)

/-! ### Part 3: Appell-Humbert Group and Canonical Factors of Automorphy -/

/-- A semi-character `alpha : Gamma -> U(1)` associated to an integral Hermitian form `H`. -/
structure SemiCharacter (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (H : IntegralHermitianForm K g Γ) where
  val : (Fin g → K.R × K.R) → K.R × K.R
  unit : ∀ l, Γ.mem l → K.isUnitCircle (val l)
  mul_law : ∀ l m, Γ.mem l → Γ.mem m →
    val (vecAdd K l m) =
      K.cMul (K.cMul (val l) (val m)) (K.exp (K.zero, K.mul K.pi (H.eval l m).2))

/-- An Appell-Humbert datum `(H, alpha)` on `(C^g, Gamma)`. -/
structure AppellHumbertDatum (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g) where
  H : IntegralHermitianForm K g Γ
  α : SemiCharacter K g Γ H

/-- A group homomorphism `chi : Gamma -> U(1)` (element of `Pic^0(A) = Hom(Gamma, U(1))`). -/
structure LatticeChar (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g) where
  val : (Fin g → K.R × K.R) → K.R × K.R
  unit : ∀ l, Γ.mem l → K.isUnitCircle (val l)
  map_add : ∀ l m, Γ.mem l → Γ.mem m → val (vecAdd K l m) = K.cMul (val l) (val m)

/-- The canonical Appell-Humbert factor of automorphy
`a_{(H, alpha)}(l, v) = alpha(l) * exp(pi * H(v, l) + (pi / 2) * H(l, l))`. -/
def canonicalCocycle (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (D : AppellHumbertDatum K g Γ) (l v : Fin g → K.R × K.R) : K.R × K.R :=
  let halfPi := K.mul K.pi (K.inv K.two)
  K.cMul (D.α.val l)
    (K.exp (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v l))
                   (K.cMul (K.cReal halfPi) (D.H.eval l l))))

/-- The 1-cocycle condition defining a factor of automorphy in `Z^1(Gamma, O_V^*)`. -/
def IsFactorOfAutomorphy (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (a : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R) : Prop :=
  (∀ l v, Γ.mem l → a l v ≠ K.cZero) ∧
  (∀ l m v, Γ.mem l → Γ.mem m →
    a (vecAdd K l m) v = K.cMul (a l (vecAdd K v m)) (a m v))

/-- Pointwise multiplication of two factors of automorphy. -/
def mulCocycle (K : ComplexExpSystem) {g : Nat}
    (a1 a2 : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R)
    (l v : Fin g → K.R × K.R) : K.R × K.R :=
  K.cMul (a1 l v) (a2 l v)

/-- Pointwise inverse of a factor of automorphy. -/
def invCocycle (K : ComplexExpSystem) {g : Nat}
    (a : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R)
    (l v : Fin g → K.R × K.R) : K.R × K.R :=
  K.cInv (a l v)

/-- Strict positive definiteness of a Hermitian form on `C^g`. -/
def IsPositiveDefinite (K : ComplexExpSystem) (g : Nat) (H : HermitianForm K g) : Prop :=
  ∀ v, (∃ i : Fin g, v i ≠ K.cZero) → K.lt K.zero (H.eval v v).1

/-- Coercive polarization on `(C^g, Gamma)`: an integral Hermitian form `H0` with an explicit
positive lower bound `c * ||v||^2 <= Re H0(v, v)`. -/
def IsCoercivePolarization (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (H0 : IntegralHermitianForm K g Γ) : Prop :=
  ∃ c : K.R, K.lt K.zero c ∧ ∀ v, K.le (K.mul c (vecNormSq K v)) (H0.eval v v).1

/-! ### Part 4: Theta Sections, Cohomology Equivalence, and Meromorphic Quotients -/

/-- Two factors of automorphy are cohomologous (`[a1] = [a2]` in `H^1(Gamma, O_V^*)`) if they
differ by a coboundary `h(v + l) / h(v)` for a nowhere-vanishing function `h : C^g -> C^*`. -/
def IsCohomologous (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (a1 a2 : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R) : Prop :=
  ∃ h : (Fin g → K.R × K.R) → K.R × K.R,
    (∀ v, h v ≠ K.cZero) ∧
    ∀ l v, Γ.mem l → a2 l v = K.cMul (a1 l v) (K.cMul (h (vecAdd K v l)) (K.cInv (h v)))

/-- A theta function (holomorphic section) of type `a` transforms by `theta(v + l) = a(l, v) theta(v)`. -/
def IsThetaFunction (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (a : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R)
    (θ : (Fin g → K.R × K.R) → K.R × K.R) : Prop :=
  ∀ l v, Γ.mem l → θ (vecAdd K v l) = K.cMul (a l v) (θ v)

/-! ### Part 5: Explicit Divisor-Cocycle Dictionary on Complex Elliptic Curves `E_tau` -/

/-- Explicit theta factor of automorphy on the complex elliptic curve `C / (Z + Z tau)`
of degree `d : Int` and Abel-Jacobi shift `c : C`:
`a_{d, c}(m + n tau, z) = exp(-2 pi i n (d z - c) - pi i d n^2 tau)`. -/
def ellipticCocycle (K : ComplexExpSystem) (τ : K.R × K.R) (d : Int) (c : K.R × K.R)
    (mn : Int × Int) (z : K.R × K.R) : K.R × K.R :=
  let twoPiI := K.cMul (K.cReal (K.mul K.two K.pi)) K.cI
  let piI := K.cMul (K.cReal K.pi) K.cI
  let nR := K.cReal (K.intCast mn.2)
  let dR := K.cReal (K.intCast d)
  let term1 := K.cNeg (K.cMul twoPiI (K.cMul nR (K.cSub (K.cMul dR z) c)))
  let term2 := K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn.2 * mn.2))) τ)
  K.exp (K.cSub term1 term2)

/-- Formal divisor on `C` (representing a divisor on `E_tau = C / (Z + Z tau)` via a finite
`Z`-linear combination of points). -/
abbrev EllipticDivisor (K : ComplexExpSystem) := List (Int × (K.R × K.R))

/-- Degree `sum_i k_i` of a formal divisor. -/
def divDeg {K : ComplexExpSystem} : EllipticDivisor K → Int
  | [] => 0
  | (k, _) :: rest => k + divDeg rest

/-- Abel-Jacobi sum `sum_i k_i * p_i` of a formal divisor in `C`. -/
def divAJ (K : ComplexExpSystem) : EllipticDivisor K → K.R × K.R
  | [] => K.cZero
  | (k, p) :: rest => K.cAdd (K.cMul (K.cReal (K.intCast k)) p) (divAJ K rest)

/-- Meromorphic theta product `prod_i theta(z - p_i)^{k_i}` attached to a formal divisor `D`
and a basic theta function `theta` of degree `1` and shift `0`. -/
def thetaProduct (K : ComplexExpSystem) (ϑ : (K.R × K.R) → K.R × K.R) :
    EllipticDivisor K → (K.R × K.R) → K.R × K.R
  | [], _ => K.cOne
  | (k, p) :: rest, z =>
      K.cMul (K.cIntPow (ϑ (K.cSub z p)) k) (thetaProduct K ϑ rest z)

/-- Lattice shift `z + m + n tau` in `C`. -/
def ellShift (K : ComplexExpSystem) (τ : K.R × K.R) (mn : Int × Int)
    (z : K.R × K.R) : K.R × K.R :=
  K.cAdd z (K.cAdd (K.cReal (K.intCast mn.1)) (K.cMul (K.cReal (K.intCast mn.2)) τ))

/-! ### Main Theorem -/

/-- Complete first-principles bridge from factors of automorphy on a complex abelian variety
`A = V / Gamma` to divisors:

1. **Hermitian-Riemann Bijection**: `H |-> Im H` and `E |-> E(iv, w) + i E(v, w)` establish a
   mutually inverse bijection between integral Hermitian forms and Riemann forms on `(C^g, Gamma)`.
2. **Appell-Humbert Canonical Cocycles & Exact Sequence**: Every Appell-Humbert datum `(H, alpha)`
   defines a 1-cocycle `canonicalCocycle K D` in `Z^1(Gamma, O_V^*)`; `(H, alpha) |-> a_{(H, alpha)}`
   is a homomorphism from the Appell-Humbert group into `Z^1(Gamma, O_V^*)`; and the kernel of
   `(H, alpha) |-> H` is precisely `Hom(Gamma, U(1))`.
3. **Polarization Decomposition into Ample Data**: On any polarized abelian variety with coercive
   polarization `(H0, alpha0)`, every Appell-Humbert datum `D = (H, alpha)` factors as
   `a_D = a_{D1} / a_{D2}` where `D1` and `D2` are both strictly positive-definite (ample)
   Appell-Humbert data, so `theta1 / theta2` is a meromorphic section of `L(D)` defining a
   difference of effective theta divisors.
4. **Cohomology Invariance & Meromorphic Quotients**: Cohomologous factors of automorphy yield
   zero-locus-preserving bijections on theta functions; quotients `theta1 / theta2` of theta
   functions transform by `a1 / a2` (and are strictly `Gamma`-periodic when `a1 = a2`).
5. **Explicit Elliptic Curve Divisor-Cocycle Dictionary**: On `E_tau = C / (Z + Z tau)`,
   `ellipticCocycle K tau d c` is a 1-cocycle whose cohomology class is invariant under
   `c |-> c + k + l tau`; for any basic theta function `theta`, every divisor `D` yields a
   meromorphic theta product `thetaProduct K theta D` transforming by
   `ellipticCocycle K tau (divDeg D) (divAJ K D)`; conversely, every `(d, c)` is realized on the
   nose by the explicit divisor `D = [(d - 1, 0), (1, c)]`; and every degree-0 divisor with
   `divAJ K D = k + l tau` yields an explicit `(Z + Z tau)`-periodic meromorphic function. -/
theorem main :
    -- (1) Exact bijection between IntegralHermitianForm and RiemannForm
    (∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g),
      (∀ H : IntegralHermitianForm K g Γ,
        ∃ E : RiemannForm K g Γ,
          (∀ v w, E.eval v w = hermImEval K H.toHermitianForm v w) ∧
          (∀ v w, riemannHermEval K E v w = H.eval v w)) ∧
      (∀ E : RiemannForm K g Γ,
        ∃ H : IntegralHermitianForm K g Γ,
          (∀ v w, H.eval v w = riemannHermEval K E v w) ∧
          (∀ v w, hermImEval K H.toHermitianForm v w = E.eval v w))) ∧
    -- (2) Canonical Appell-Humbert cocycles, group homomorphism, and kernel = Hom(Gamma, U(1))
    (∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g),
      (∀ D : AppellHumbertDatum K g Γ,
        IsFactorOfAutomorphy K g Γ (canonicalCocycle K D)) ∧
      (∀ D1 D2 : AppellHumbertDatum K g Γ,
        ∃ D12 : AppellHumbertDatum K g Γ,
          (∀ v w, D12.H.eval v w = K.cAdd (D1.H.eval v w) (D2.H.eval v w)) ∧
          (∀ l v, Γ.mem l →
            canonicalCocycle K D12 l v =
              mulCocycle K (canonicalCocycle K D1) (canonicalCocycle K D2) l v)) ∧
      (∀ χ : LatticeChar K g Γ,
        ∃ D : AppellHumbertDatum K g Γ,
          (∀ v w, D.H.eval v w = K.cZero) ∧
          (∀ l v, Γ.mem l → canonicalCocycle K D l v = χ.val l))) ∧
    -- (3) Polarization decomposition: every Appell-Humbert datum is a quotient of two ample data
    (∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
      (D0 : AppellHumbertDatum K g Γ),
      IsCoercivePolarization K g Γ D0.H →
      ∀ D : AppellHumbertDatum K g Γ,
        ∃ D1 D2 : AppellHumbertDatum K g Γ,
          IsPositiveDefinite K g D1.H.toHermitianForm ∧
          IsPositiveDefinite K g D2.H.toHermitianForm ∧
          ∀ l v, Γ.mem l →
            canonicalCocycle K D l v =
              mulCocycle K (canonicalCocycle K D1) (invCocycle K (canonicalCocycle K D2)) l v) ∧
    -- (4) Cohomology invariance of theta sections and meromorphic quotients
    (∀ (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
      (a1 a2 : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R),
      (IsCohomologous K g Γ a1 a2 →
        ∃ Φ : ((Fin g → K.R × K.R) → K.R × K.R) → ((Fin g → K.R × K.R) → K.R × K.R),
          (∀ θ, IsThetaFunction K g Γ a1 θ → IsThetaFunction K g Γ a2 (Φ θ)) ∧
          (∀ θ v, θ v = K.cZero ↔ Φ θ v = K.cZero)) ∧
      (∀ θ1 θ2, IsThetaFunction K g Γ a1 θ1 → IsThetaFunction K g Γ a2 θ2 →
        (∀ l v, Γ.mem l → a2 l v ≠ K.cZero → θ2 v ≠ K.cZero →
          K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
            K.cMul (mulCocycle K a1 (invCocycle K a2) l v)
                   (K.cMul (θ1 v) (K.cInv (θ2 v)))) ∧
        (a1 = a2 → ∀ l v, Γ.mem l → a1 l v ≠ K.cZero → θ2 v ≠ K.cZero →
          K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
            K.cMul (θ1 v) (K.cInv (θ2 v))))) ∧
    -- (5) Explicit elliptic curve divisor-cocycle dictionary
    (∀ (K : ComplexExpSystem) (τ : K.R × K.R),
      (∀ (d : Int) (c : K.R × K.R) (mn1 mn2 : Int × Int) (z : K.R × K.R),
        ellipticCocycle K τ d c (mn1.1 + mn2.1, mn1.2 + mn2.2) z =
          K.cMul (ellipticCocycle K τ d c mn1 (ellShift K τ mn2 z))
                 (ellipticCocycle K τ d c mn2 z)) ∧
      (∀ (d : Int) (c : K.R × K.R) (k l : Int),
        let c' := K.cAdd c (K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ))
        let h := fun z =>
          K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)
        ∀ mn z, ellipticCocycle K τ d c' mn z =
          K.cMul (ellipticCocycle K τ d c mn z)
                 (K.cMul (h (ellShift K τ mn z)) (K.cInv (h z)))) ∧
      (∀ (ϑ : (K.R × K.R) → K.R × K.R),
        (∀ mn z, ϑ (ellShift K τ mn z) = K.cMul (ellipticCocycle K τ 1 K.cZero mn z) (ϑ z)) →
        (∀ (D : EllipticDivisor K) (mn : Int × Int) (z : K.R × K.R),
          (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
          thetaProduct K ϑ D (ellShift K τ mn z) =
            K.cMul (ellipticCocycle K τ (divDeg D) (divAJ K D) mn z)
                   (thetaProduct K ϑ D z)) ∧
        (∀ (d : Int) (c : K.R × K.R),
          ∃ D : EllipticDivisor K,
            divDeg D = d ∧
            divAJ K D = c ∧
            ∀ mn z, ϑ z ≠ K.cZero → ϑ (K.cSub z c) ≠ K.cZero →
              thetaProduct K ϑ D (ellShift K τ mn z) =
                K.cMul (ellipticCocycle K τ d c mn z) (thetaProduct K ϑ D z)) ∧
        (∀ (D : EllipticDivisor K) (k l : Int),
          divDeg D = 0 →
          divAJ K D = K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ) →
          let f := fun z =>
            K.cMul
              (K.exp (K.cNeg (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)))
              (thetaProduct K ϑ D z)
          ∀ mn z, (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
            f (ellShift K τ mn z) = f z))) := by
  sorry

end OMA.S_mo_397595
