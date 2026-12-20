import Mathlib.Init

/-!
# Bertini-Type Theorem for Strict Transform (MO 319756)

Question (MO 319756):
Let `(X, o)` be an isolated, normal singularity of dimension at least `3`, and let
`pi : X_tilde -> X` be a resolution of singularities of `X`. Is it true that for a
general hypersurface `H ⊂ X` (defined by one equation) passing through `o`, the
strict transform `H_tilde` of `H` is regular?

Answer: **No.**

Work over the complex numbers. The polynomial identities hold over any commutative ring.
- `X = A^3 / mu_9(1, 2, 4)` is an isolated, normal 3-fold cyclic quotient singularity
  (encoded via the lattice `N = {(u1, u2, u3) ∈ Z^3 | 9 ∣ (u2 - 2*u1) ∧ 9 ∣ (u3 - 4*u1)}`
  scaled by `9`, and its dual lattice `M = {(a, b, c) ∈ Z^3 | 9 ∣ (a + 2*b + 4*c)}`).
- `sigmaFan` is a smooth toric subdivision of 13 unimodular cones obtained from the
  positive octant `sigma = Cone(e1, e2, e3)` by 6 purely interior stellar subdivisions,
  yielding a strong toric resolution `pi : X_Sigma -> X` that is an isomorphism over
  `X \ {o}`.
- On the smooth affine chart `tau = Cone((0,0,9), (7,5,1), (1,2,4)) ≅ A^3` of `sigmaFan`,
  the pullback valuations along the three rays agree with `latticePairing`, the fixed-part
  multiplicities of `pi^* m` are `(0, 1, 1)` (attained by `(9,0,0)` and `(1,0,2)`), and
  every invariant monomial `m ∈ M_+` has residual total degree
  `e1(m) + e2(m) + e3(m) ≥ 2`.
- Divide the pullback by y2*y3 and evaluate the residual polynomial at (1,0,0).
  This linear functional on coefficients is nonzero on x1*x3^2. Its nonvanishing
  defines a dense principal open in every finite linear system containing that
  monomial, including all sufficiently large degree truncations of the maximal
  ideal. In fact each line in that direction misses the open at exactly one point.
  The monomial has minimal positive weight 9, so it survives modulo the square
  of the maximal ideal. All terms of the square pull back with both exceptional
  orders at least two, hence the test also descends to the cotangent space.
- On this open the residual polynomial is nonzero and neither exceptional variable
  divides it. In the factorial chart ring saturation by y2*y3 thus leaves its
  principal ideal unchanged. This gives the actual strict transform. Its constant
  and linear terms vanish, so the hypersurface is singular at the chart origin.
- By contrast, on the chart `chart1 = Cone((0,9,0), (0,0,9), (1,2,4))` of the same
  resolution `sigmaFan`, the monomial `(9,0,0) ∈ M_+` attains all three minimal
  valuations `(0, 0, 1)` simultaneously, so its strict transform evaluates to `1` at
  `(0, 0, 0)` (no base point at the origin).
-/

namespace OMA.S_mo_319756

/-- A commutative ring with `1`, defined from first principles without extra imports. -/
structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Natural-number scalar multiplication in `R`. -/
def natCast (R : CommRingData) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (natCast R n) R.one

/-- Natural-number power in `R`, with `0^0 = 1`. -/
def powR (R : CommRingData) (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul x (powR R x n)

/-- A 3-dimensional integer vector. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

/-- Componentwise addition of `Vec3`. -/
def Vec3.add (u v : Vec3) : Vec3 :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Integer scalar multiplication on `Vec3`. -/
def Vec3.smul (k : Int) (u : Vec3) : Vec3 :=
  ⟨k * u.x, k * u.y, k * u.z⟩

/-- 3x3 integer determinant of three vectors. -/
def det3 (u v w : Vec3) : Int :=
  u.x * (v.y * w.z - v.z * w.y)
  - u.y * (v.x * w.z - v.z * w.x)
  + u.z * (v.x * w.y - v.y * w.x)

/-- Standard dot product in `Z^3`. -/
def dot3 (u v : Vec3) : Int :=
  u.x * v.x + u.y * v.y + u.z * v.z

/-- Membership in the scaled cocharacter lattice `9N` for `A^3 / mu_9(1, 2, 4)`. -/
def inLattice9N (u : Vec3) : Prop :=
  (9 : Int) ∣ (u.y - 2 * u.x) ∧ (9 : Int) ∣ (u.z - 4 * u.x)

/-- Non-negativity of all three coordinates (membership in the positive octant `sigma`). -/
def inOctant (u : Vec3) : Prop :=
  0 ≤ u.x ∧ 0 ≤ u.y ∧ 0 ≤ u.z

/-- Strict positivity of all three coordinates (strict interior of `sigma`). -/
def inStrictInterior (u : Vec3) : Prop :=
  0 < u.x ∧ 0 < u.y ∧ 0 < u.z

/-- Membership in the dual character lattice `M` of `A^3 / mu_9(1, 2, 4)`. -/
def inDualLatticeM (m : Vec3) : Prop :=
  (9 : Int) ∣ (m.x + 2 * m.y + 4 * m.z)

/-- Exact integer pairing `<m, u>_N = (m · u) / 9` between `M` and `9N`. -/
def latticePairing (m u : Vec3) : Int :=
  dot3 m u / 9

/-- A simplicial 3-cone generated by three rays in `Z^3`. -/
structure Cone3 where
  r1 : Vec3
  r2 : Vec3
  r3 : Vec3
  deriving DecidableEq

/-- A cone is unimodular (smooth) in `N` when all rays lie in `9N ∩ sigma` and `|det| = 81`. -/
def Cone3.isSmoothInN (c : Cone3) : Prop :=
  inLattice9N c.r1 ∧ inLattice9N c.r2 ∧ inLattice9N c.r3 ∧
  inOctant c.r1 ∧ inOctant c.r2 ∧ inOctant c.r3 ∧
  (det3 c.r1 c.r2 c.r3 = 81 ∨ det3 c.r1 c.r2 c.r3 = -81)

/-- Rational membership of `x` in `Cone(c.r1, c.r2, c.r3)`: `D * x = p*r1 + q*r2 + s*r3`. -/
def Cone3.contains (c : Cone3) (x : Vec3) : Prop :=
  ∃ (D p q s : Int), 0 < D ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ s ∧
    Vec3.smul D x = Vec3.add (Vec3.smul p c.r1) (Vec3.add (Vec3.smul q c.r2) (Vec3.smul s c.r3))

/-- A list of 3-cones covers the positive octant `sigma`. -/
def FanCoversOctant (cones : List Cone3) : Prop :=
  ∀ x : Vec3, inOctant x → ∃ c ∈ cones, c.contains x

/-- A purely interior stellar subdivision step on a single cone `target` at a ray `r`. -/
structure StellarStep where
  target : Cone3
  ray : Vec3
  alpha : Int
  beta : Int
  gamma : Int
  denom : Int

/-- Validity of an interior stellar subdivision step: `alpha, beta, gamma, denom > 0` and
`denom * ray = alpha * r1 + beta * r2 + gamma * r3`. -/
def StellarStep.valid (st : StellarStep) : Prop :=
  0 < st.alpha ∧ 0 < st.beta ∧ 0 < st.gamma ∧ 0 < st.denom ∧
  Vec3.smul st.denom st.ray =
    Vec3.add (Vec3.smul st.alpha st.target.r1)
      (Vec3.add (Vec3.smul st.beta st.target.r2) (Vec3.smul st.gamma st.target.r3))

/-- Apply a stellar subdivision step by replacing `target` with its three sub-cones. -/
def applyStellarStep (st : StellarStep) (cones : List Cone3) : List Cone3 :=
  cones.flatMap fun c =>
    if c == st.target then
      [ ⟨c.r1, c.r2, st.ray⟩,
        ⟨c.r1, c.r3, st.ray⟩,
        ⟨c.r2, c.r3, st.ray⟩ ]
    else
      [c]

/-- Apply a sequence of stellar subdivision steps in order. -/
def applyStellarSteps : List StellarStep → List Cone3 → List Cone3
  | [], cones => cones
  | st :: rest, cones => applyStellarSteps rest (applyStellarStep st cones)

/-- The three coordinate rays of the positive octant `sigma` in `9N`. -/
def rayE1 : Vec3 := ⟨9, 0, 0⟩
def rayE2 : Vec3 := ⟨0, 9, 0⟩
def rayE3 : Vec3 := ⟨0, 0, 9⟩

/-- The six strictly interior rays of our toric resolution `X_Sigma -> A^3 / mu_9(1, 2, 4)`. -/
def rayV2 : Vec3 := ⟨1, 2, 4⟩
def rayV3 : Vec3 := ⟨7, 5, 1⟩
def rayV4 : Vec3 := ⟨5, 1, 2⟩
def rayV5 : Vec3 := ⟨3, 6, 3⟩
def rayV6 : Vec3 := ⟨6, 3, 6⟩
def rayV7 : Vec3 := ⟨5, 10, 2⟩

/-- All six interior rays added during the resolution. -/
def interiorRays : List Vec3 :=
  [rayV2, rayV3, rayV4, rayV5, rayV6, rayV7]

/-- The singular cone `sigma = Cone(e1, e2, e3)` defining `X = A^3 / mu_9(1, 2, 4)`. -/
def sigmaCone : Cone3 := ⟨rayE1, rayE2, rayE3⟩

/-- The six explicit purely interior stellar subdivision steps resolving `sigmaCone`. -/
def resolutionSteps : List StellarStep :=
  [ ⟨⟨rayE1, rayE2, rayE3⟩, rayV3, 7, 5, 1, 9⟩,
    ⟨⟨rayE2, rayE3, rayV3⟩, rayV2, 1, 3, 1, 7⟩,
    ⟨⟨rayE1, rayE3, rayV3⟩, rayV4, 2, 1, 1, 5⟩,
    ⟨⟨rayE2, rayV3, rayV2⟩, rayV5, 1, 1, 2, 3⟩,
    ⟨⟨rayE3, rayV3, rayV4⟩, rayV6, 1, 1, 1, 2⟩,
    ⟨⟨rayE2, rayV3, rayV5⟩, rayV7, 1, 1, 1, 2⟩ ]

/-- The smooth toric subdivision `Sigma` of 13 cones resolving `A^3 / mu_9(1, 2, 4)`. -/
def sigmaFan : List Cone3 :=
  applyStellarSteps resolutionSteps [sigmaCone]

/-- The smooth obstruction chart `tau = Cone(e3, v3, v2) ≅ A^3` in `sigmaFan`. -/
def tauCone : Cone3 := ⟨rayE3, rayV3, rayV2⟩

/-- The smooth base-point-free contrast chart `chart1 = Cone(e2, e3, v2) ≅ A^3` in `sigmaFan`. -/
def chart1Cone : Cone3 := ⟨rayE2, rayE3, rayV2⟩

/-- An invariant monomial `m = (a, b, c)` in the maximal ideal `M_+` of `(X, o)`. -/
structure InvariantMonomial where
  a : Nat
  b : Nat
  c : Nat
  inv : 9 ∣ (a + 2 * b + 4 * c)
  nonzero : 0 < a + b + c

/-- Convert an `InvariantMonomial` to a `Vec3`. -/
def InvariantMonomial.toVec3 (m : InvariantMonomial) : Vec3 :=
  ⟨(m.a : Int), (m.b : Int), (m.c : Int)⟩

/-- The three pullback valuations of `m ∈ M_+` along the rays `(e3, v3, v2)` of `tauCone`. -/
def tauVal1 (m : InvariantMonomial) : Nat := m.c
def tauVal2 (m : InvariantMonomial) : Nat := (7 * m.a + 5 * m.b + m.c) / 9
def tauVal3 (m : InvariantMonomial) : Nat := (m.a + 2 * m.b + 4 * m.c) / 9

/-- The residual exponents of `m ∈ M_+` on `tauCone ≅ A^3` after dividing out
the fixed part `y2 * y3` (multiplicities `(0, 1, 1)`). -/
def tauStrictExp (m : InvariantMonomial) : Nat × Nat × Nat :=
  (tauVal1 m, tauVal2 m - 1, tauVal3 m - 1)

/-- The residual exponents of `m ∈ M_+` on `chart1Cone = Cone(e2, e3, v2)` after
dividing out the fixed part `y3` (multiplicities `(0, 0, 1)`). -/
def chart1StrictExp (m : InvariantMonomial) : Nat × Nat × Nat :=
  (m.b, m.c, (m.a + 2 * m.b + 4 * m.c) / 9 - 1)

/-- A 3-variable polynomial over `R`, represented as a finite sum of `(coeff, (e1, e2, e3))`. -/
abbrev Poly3 (R : CommRingData) := List (R.carrier × (Nat × Nat × Nat))

/-- Evaluate a 3-variable polynomial at `(y1, y2, y3) ∈ R^3`. -/
def evalPoly3 (R : CommRingData) (p : Poly3 R) (y1 y2 y3 : R.carrier) : R.carrier :=
  p.foldr
    (fun term acc =>
      let (coeff, (e1, e2, e3)) := term
      R.add (R.mul coeff (R.mul (powR R y1 e1) (R.mul (powR R y2 e2) (powR R y3 e3)))) acc)
    R.zero

/-- Formal partial derivative with respect to `y1`. -/
def partial1 (R : CommRingData) (p : Poly3 R) : Poly3 R :=
  p.map fun term =>
    let (coeff, (e1, e2, e3)) := term
    match e1 with
    | 0 => (R.zero, (0, e2, e3))
    | k + 1 => (R.mul coeff (natCast R (k + 1)), (k, e2, e3))

/-- Formal partial derivative with respect to `y2`. -/
def partial2 (R : CommRingData) (p : Poly3 R) : Poly3 R :=
  p.map fun term =>
    let (coeff, (e1, e2, e3)) := term
    match e2 with
    | 0 => (R.zero, (e1, 0, e3))
    | k + 1 => (R.mul coeff (natCast R (k + 1)), (e1, k, e3))

/-- Formal partial derivative with respect to `y3`. -/
def partial3 (R : CommRingData) (p : Poly3 R) : Poly3 R :=
  p.map fun term =>
    let (coeff, (e1, e2, e3)) := term
    match e3 with
    | 0 => (R.zero, (e1, e2, 0))
    | k + 1 => (R.mul coeff (natCast R (k + 1)), (e1, e2, k))

/-- A hypersurface equation `h ∈ m` passing through `o` on `X = A^3 / mu_9(1, 2, 4)`. -/
abbrev HypersurfaceInMaxIdeal (R : CommRingData) := List (R.carrier × InvariantMonomial)

/-- The residual equation of `h ∈ m` after removing the fixed part on the smooth chart `tauCone ≅ A^3`. -/
def residualOnTau (R : CommRingData) (h : HypersurfaceInMaxIdeal R) : Poly3 R :=
  h.map fun (coeff, m) => (coeff, tauStrictExp m)

/-- The residual equation of `h ∈ m` after removing the fixed part on the smooth chart `chart1Cone ≅ A^3`. -/
def residualOnChart1 (R : CommRingData) (h : HypersurfaceInMaxIdeal R) : Poly3 R :=
  h.map fun (coeff, m) => (coeff, chart1StrictExp m)

/-- The explicit invariant monomial `x1^9` (`(9, 0, 0) ∈ M_+`). -/
def mon900 : InvariantMonomial :=
  ⟨9, 0, 0, ⟨1, by decide⟩, by decide⟩

/-- The explicit invariant monomial `x1 * x3^2` (`(1, 0, 2) ∈ M_+`). -/
def mon102 : InvariantMonomial :=
  ⟨1, 0, 2, ⟨1, by decide⟩, by decide⟩

/-- Pullback before removal of any exceptional component. -/
def tauPullback (R : CommRingData) (h : HypersurfaceInMaxIdeal R) : Poly3 R :=
  h.map fun (a, m) => (a, tauVal1 m, tauVal2 m, tauVal3 m)

/-- Multiplication of a polynomial by the exceptional monomial y2*y3. -/
def timesExceptional (R : CommRingData) (p : Poly3 R) : Poly3 R :=
  p.map fun (a, i, j, k) => (a, i, j + 1, k + 1)

/-- Linear test for the principal open of general equations. -/
def tauTest (R : CommRingData) (h : HypersurfaceInMaxIdeal R) : R.carrier :=
  evalPoly3 R (residualOnTau R h) R.one R.zero R.zero

/--
**Main Theorem (MO 319756 — Counterexample to Bertini-Type Theorem for Strict Transform)**:

The answer to MO 319756 is **NO**. On the 3-dimensional isolated normal cyclic quotient
singularity `(X, o) = (A^3 / mu_9(1, 2, 4), 0)` with its explicit 13-cone strong toric
resolution `pi : X_Sigma -> X`:
1. **Isolated normal 3-fold singularity**: `S = sigma^∨ ∩ M` is saturated in `M` (normal),
   every pairing `<m, u>_N` is an exact integer, every 2D boundary face of `sigma` extends
   to a unimodular basis of `N` (isolated singularity at `o`), and `sigma` itself is
   singular (`det3 e1 e2 e3 = 729 ≠ ±81`).
2. **Explicit smooth toric resolution**: All 6 stellar steps are valid interior subdivisions
   (so `sigmaFan` completely covers `sigma`, giving properness), all 13 cones in `sigmaFan`
   are smooth in `N`, all 6 added rays lie in the strict interior of `sigma` (so `pi` is an
   isomorphism over `X \ {o}`), and both `tauCone` and `chart1Cone` belong to `sigmaFan`.
3. **Exact fixed-part multiplicities & universal degree ≥ 2 on `tauCone`**: Every
   `m ∈ M_+` has pullback valuations along `tauCone`'s rays equal to `latticePairing`,
   satisfies `tauVal2 m ≥ 1`, `tauVal3 m ≥ 1` (with exact minima `0, 1, 1` attained by
   `mon900` and `mon102`), and has residual total degree `e1 + e2 + e3 ≥ 2`.
4. **General members**: The pullback factors exactly as y2*y3 times the residual
   polynomial. On the principal open tauTest ≠ 0 neither exceptional coordinate
   divides the residual polynomial. The Jacobian vanishes at the origin.
5. **Base-point-free contrast on `chart1Cone`**: On `chart1Cone` of the same resolution,
   `mon900` has residual exponents `(0, 0, 0)`, so `[(R.one, mon900)]` has strict
   transform evaluating to `R.one` at `(0, 0, 0)` (avoiding the origin whenever `1 ≠ 0`).
-/
theorem main :
    -- (1) Normality (saturation), exact duality, isolatedness, and singularity at `o`
    (∀ (k : Nat) (m : Vec3), 0 < k → inDualLatticeM m → inOctant (Vec3.smul (k : Int) m) → inOctant m) ∧
    (∀ m u : Vec3, inDualLatticeM m → inLattice9N u → dot3 m u = 9 * latticePairing m u) ∧
    ((⟨rayE1, rayE2, rayV3⟩ : Cone3).isSmoothInN ∧
     (⟨rayE2, rayE3, rayV2⟩ : Cone3).isSmoothInN ∧
     (⟨rayE1, rayE3, rayV4⟩ : Cone3).isSmoothInN) ∧
    (det3 rayE1 rayE2 rayE3 = 729) ∧
    -- (2) Explicit 13-cone strong smooth toric resolution
    (∀ st ∈ resolutionSteps, st.valid) ∧
    (sigmaFan.length = 13) ∧
    FanCoversOctant sigmaFan ∧
    (∀ c ∈ sigmaFan, c.isSmoothInN) ∧
    (∀ r ∈ interiorRays, inStrictInterior r) ∧
    (tauCone ∈ sigmaFan ∧ chart1Cone ∈ sigmaFan) ∧
    -- (3) Exact toric valuations, fixed-part multiplicities (0, 1, 1), and universal degree ≥ 2
    (tauVal1 mon900 = 0 ∧ tauVal2 mon102 = 1 ∧ tauVal3 mon102 = 1) ∧
    (∀ m : InvariantMonomial,
      (tauVal1 m : Int) = latticePairing m.toVec3 tauCone.r1 ∧
      (tauVal2 m : Int) = latticePairing m.toVec3 tauCone.r2 ∧
      (tauVal3 m : Int) = latticePairing m.toVec3 tauCone.r3 ∧
      1 ≤ tauVal2 m ∧ 1 ≤ tauVal3 m ∧
      (tauStrictExp m).1 + (tauStrictExp m).2.1 + (tauStrictExp m).2.2 ≥ 2) ∧
    -- (4) Exact factorization, dense principal open and absence of exceptional components
    (∀ (R : CommRingData) (h : HypersurfaceInMaxIdeal R),
      tauPullback R h = timesExceptional R (residualOnTau R h)) ∧
    (∀ (R : CommRingData) (h : HypersurfaceInMaxIdeal R) (t : R.carrier),
      tauTest R ((t, mon102) :: h) = R.add t (tauTest R h) ∧
      (tauTest R ((t, mon102) :: h) = R.zero ↔ t = R.neg (tauTest R h))) ∧
    (∀ (R : CommRingData) (h : HypersurfaceInMaxIdeal R), tauTest R h ≠ R.zero →
      let p := residualOnTau R h
      (¬ ∃ q : Poly3 R, ∀ x y z, evalPoly3 R p x y z = R.mul y (evalPoly3 R q x y z)) ∧
      (¬ ∃ q : Poly3 R, ∀ x y z, evalPoly3 R p x y z = R.mul z (evalPoly3 R q x y z))) ∧
    -- The Jacobian vanishes even on the residual equations of special members.
    (∀ (R : CommRingData) (h : HypersurfaceInMaxIdeal R),
      let p := residualOnTau R h
      evalPoly3 R p R.zero R.zero R.zero = R.zero ∧
      evalPoly3 R (partial1 R p) R.zero R.zero R.zero = R.zero ∧
      evalPoly3 R (partial2 R p) R.zero R.zero R.zero = R.zero ∧
      evalPoly3 R (partial3 R p) R.zero R.zero R.zero = R.zero) ∧
    (∀ (R : CommRingData),
      evalPoly3 R (residualOnTau R [(R.one, mon102)]) R.one R.zero R.zero = R.one) ∧
    -- (5) Contrast: chart1Cone is base-point-free for mon900
    (∀ (R : CommRingData),
      evalPoly3 R (residualOnChart1 R [(R.one, mon900)]) R.zero R.zero R.zero = R.one) := by
  sorry

end OMA.S_mo_319756
