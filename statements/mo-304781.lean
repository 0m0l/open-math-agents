import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_304781

/-- Penner lambda-length (cluster A-coordinate) triple of an ideal triangulation
of the once-punctured hyperbolic torus. -/
structure LambdaTriple (F : Type) where
  a : F
  b : F
  c : F

/-- Geodesic trace (hyperbolic length) triple `(2 cosh(l_a/2), 2 cosh(l_b/2), 2 cosh(l_c/2))`
associated to three mutually once-intersecting simple closed curves defining adjacent
pants decompositions of the once-punctured torus. -/
structure TraceTriple (F : Type) where
  x : F
  y : F
  z : F

/-- The Fricke-Markov cubic polynomial, which vanishes on the cusped hyperbolic
Teichmuller locus of the once-punctured torus. -/
def frickePoly {F : Type} [Field F] (T : TraceTriple F) : F :=
  T.x * T.x + T.y * T.y + T.z * T.z - T.x * T.y * T.z

/-- Penner-Fock-Goncharov map sending cluster A-coordinates `(a, b, c)` to the
hyperbolic pants-geodesic trace coordinates `(x, y, z)`. -/
def lambdaToTrace {F : Type} [Field F] (L : LambdaTriple F) : TraceTriple F :=
  let s := L.a * L.a + L.b * L.b + L.c * L.c
  ⟨s / (L.b * L.c), s / (L.c * L.a), s / (L.a * L.b)⟩

/-- Markov cluster A-mutation (ideal triangulation flip) at the first edge. -/
def mutateA1 {F : Type} [Field F] (L : LambdaTriple F) : LambdaTriple F :=
  ⟨(L.b * L.b + L.c * L.c) / L.a, L.b, L.c⟩

/-- Markov cluster A-mutation (ideal triangulation flip) at the second edge. -/
def mutateA2 {F : Type} [Field F] (L : LambdaTriple F) : LambdaTriple F :=
  ⟨L.a, (L.a * L.a + L.c * L.c) / L.b, L.c⟩

/-- Pants-decomposition flip (Vieta-Markov exchange) on the first geodesic trace. -/
def mutateT1 {F : Type} [Field F] (T : TraceTriple F) : TraceTriple F :=
  ⟨(T.y * T.y + T.z * T.z) / T.x, T.y, T.z⟩

/-- Square-rooted Fock-Goncharov shear coordinates `(b/c, c/a, a/b)` determined by
the lambda-lengths of an ideal triangulation of the once-punctured torus. -/
def shearFromLambda {F : Type} [Field F] (L : LambdaTriple F) : F × F × F :=
  (L.b / L.c, L.c / L.a, L.a / L.b)

/-- Fenchel-Nielsen Dehn twist along the first pants geodesic, fixing `x` and
shifting the transverse geodesic traces `(y, z) -> (z, x * z - y)`. -/
def dehnTwist1 {F : Type} [Field F] (T : TraceTriple F) : TraceTriple F :=
  ⟨T.x, T.z, T.x * T.z - T.y⟩

/-- Cluster algebra and Fenchel-Nielsen correspondence for the once-punctured
hyperbolic torus (the elementary pants-decomposition building block):
1. Penner lambda-lengths map into the Fricke-Markov locus `x^2 + y^2 + z^2 - xyz = 0`,
   and positive rational lambda-lengths always yield strictly hyperbolic geodesic
   traces `x, y, z > 2` (determining unique positive Fenchel-Nielsen lengths).
2. Ideal triangulation cluster A-mutation `mutateA1` is equivariant with the
   pants-geodesic Vieta-Markov exchange `mutateT1`, satisfies both the multiplicative
   cluster exchange relation `x * x' = y^2 + z^2` and additive Vieta relation
   `x + x' = y * z`, and both mutations are involutions.
3. Each hyperbolic pants-geodesic trace is an explicit positive Laurent polynomial
   in the Fock-Goncharov shear coordinates `(s1, s2, s3)` with `s1 * s2 * s3 = 1`.
4. The Fenchel-Nielsen Dehn twist preserves the Fricke-Markov locus and coincides
   with the transverse Vieta-Markov cluster exchange.
5. Three-step Markov cluster mutation exhibits exact Laurent cancellation of the
   non-monomial denominator `b^2 + c^2`, producing a positive-coefficient Laurent
   polynomial in `(a, b, c)`. -/
theorem main :
    (∀ {F : Type} [Field F] (L : LambdaTriple F),
      L.a ≠ 0 → L.b ≠ 0 → L.c ≠ 0 →
        frickePoly (lambdaToTrace L) = 0) ∧
    (∀ (L : LambdaTriple ℚ),
      0 < L.a → 0 < L.b → 0 < L.c →
        2 < (lambdaToTrace L).x ∧ 2 < (lambdaToTrace L).y ∧ 2 < (lambdaToTrace L).z) ∧
    (∀ {F : Type} [Field F] (L : LambdaTriple F),
      L.a ≠ 0 → L.b ≠ 0 → L.c ≠ 0 →
      L.b * L.b + L.c * L.c ≠ 0 →
      L.a * L.a + L.b * L.b + L.c * L.c ≠ 0 →
        lambdaToTrace (mutateA1 L) = mutateT1 (lambdaToTrace L) ∧
        (lambdaToTrace L).x * (mutateT1 (lambdaToTrace L)).x =
          (lambdaToTrace L).y * (lambdaToTrace L).y + (lambdaToTrace L).z * (lambdaToTrace L).z ∧
        (lambdaToTrace L).x + (mutateT1 (lambdaToTrace L)).x =
          (lambdaToTrace L).y * (lambdaToTrace L).z ∧
        mutateA1 (mutateA1 L) = L ∧
        mutateT1 (mutateT1 (lambdaToTrace L)) = lambdaToTrace L) ∧
    (∀ {F : Type} [Field F] (L : LambdaTriple F),
      L.a ≠ 0 → L.b ≠ 0 → L.c ≠ 0 →
        let s := shearFromLambda L
        s.1 * s.2.1 * s.2.2 = 1 ∧
        (lambdaToTrace L).x = s.1 + s.1⁻¹ + s.1⁻¹ * (s.2.1 * s.2.1)⁻¹ ∧
        (lambdaToTrace L).y = s.2.1 + s.2.1⁻¹ + s.2.1⁻¹ * (s.2.2 * s.2.2)⁻¹ ∧
        (lambdaToTrace L).z = s.2.2 + s.2.2⁻¹ + s.2.2⁻¹ * (s.1 * s.1)⁻¹) ∧
    (∀ {F : Type} [Field F] (T : TraceTriple F),
      frickePoly T = 0 →
        frickePoly (dehnTwist1 T) = 0 ∧
        (T.y ≠ 0 →
          dehnTwist1 T = ⟨T.x, T.z, (T.x * T.x + T.z * T.z) / T.y⟩)) ∧
    (∀ {F : Type} [Field F] (L : LambdaTriple F),
      L.a ≠ 0 → L.b ≠ 0 →
      L.b * L.b + L.c * L.c ≠ 0 →
        let L3 := mutateA1 (mutateA2 (mutateA1 L))
        L3.a * (L.a * L.a * L.a * (L.b * L.b)) =
          (L.b * L.b + L.c * L.c) * (L.b * L.b + L.c * L.c) * (L.b * L.b + L.c * L.c) +
          2 * (L.a * L.a) * (L.c * L.c) * (L.b * L.b + L.c * L.c) +
          (L.a * L.a) * (L.a * L.a) * (L.c * L.c)) := by
  sorry

end OMA.S_mo_304781
