import Mathlib

/-!
# Lang's height conjecture over a finite-field rational function field

Vesselin Dimitrov, https://mathoverflow.net/questions/169116

This states the question's nonzero-derivative part. The sentence asking whether
the argument goes through for curves whose j-invariant has non-zero derivative
is read with the preceding paragraph's conclusion. The canonical height of
each non-torsion point is bounded below by an absolute positive constant times
the degree of the minimal discriminant. The constant precedes the choice of
finite field, as in the question's absolute-constant formulation.

The Szpiro inequality is the hypothesis, as granted with constant 6 in the
question's parenthetical sentence. We state it as a degree inequality, with
degrees weighted by residue degrees and with the place at infinity included. Heights use degrees
over the given constant field, in accord with the comparison to a discriminant
degree. The canonical height is half the limit of the x-coordinate heights of
successive doublings divided by the corresponding powers of four. The conductor
includes the Swan term in characteristics two and three, since the question
allows every finite field. The Swan term uses the lower ramification groups of
the five-torsion field, which have the same wild invariant dimensions as the
five-adic Tate module in those characteristics.

The proof of the height bound uses the function-field case of Theorem 4.1.
In its proof the archimedean multiplier in equation (21) is 1 for function
fields. See https://webusers.imj-prg.fr/~marc.hindry/MarcJoe.pdf. The application
to a separable j-map is discussed in the proof of Proposition 7.6 at
https://webusers.imj-prg.fr/~marc.hindry/BrauerSiegel_Final.pdf#page=35,
cited in the thread.

Numerical controls for the published estimate used M = N = 24, L = lcm(1,…,23), and
c = 13 / (144 · 2 · 25 · 26 · L²). The lower-bound term was compared with cD
for every integral pair 0 ≤ F ≤ 13 and 0 ≤ D ≤ 6F, where F is the conductor
degree and D the discriminant degree. Equality held exactly at D = 6F. For the curve
y² + xy = x³ + T² + T + 1 over F₂(T), the derivative of j is nonzero and that
of j² is zero. For P = (1,T), the first six doublings gave x-heights
2, 8, 32, 128, 512, 2048. Each normalized value was 1/4, above c times the
minimal discriminant degree 12.

Not stated here: the lower-bound questions for unrestricted curves and the
effect of Frobenius on them. This deduction uses the granted inequality for
curves with nonzero j-derivative.
-/

namespace OMA.S_mo_169116

open scoped Classical

universe u

abbrev Place (k : Type u) [Field k] :=
  Option (IsDedekindDomain.HeightOneSpectrum (Polynomial k))

noncomputable def placeValuation {k : Type u} [Field k] :
    Place k → Valuation (RatFunc k) (WithZero (Multiplicative ℤ))
  | none => RatFunc.inftyValuation k
  | some v => v.valuation (RatFunc k)

noncomputable def placeDegree {k : Type u} [Field k] : Place k → ℕ
  | none => 1
  | some v => Module.finrank k (Polynomial k ⧸ v.asIdeal)

def integralAt {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) : Prop :=
  let w := placeValuation v
  w E.a₁ ≤ 1 ∧ w E.a₂ ≤ 1 ∧ w E.a₃ ≤ 1 ∧ w E.a₄ ≤ 1 ∧ w E.a₆ ≤ 1

noncomputable def minimalModel {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) : WeierstrassCurve (RatFunc k) :=
  Classical.epsilon fun W =>
    (∃ C : WeierstrassCurve.VariableChange (RatFunc k), W = C • E) ∧
    integralAt v W ∧
    ∀ C : WeierstrassCurve.VariableChange (RatFunc k), integralAt v (C • E) →
      placeValuation v (C • E).Δ ≤ placeValuation v W.Δ

noncomputable def minimalDiscriminantDegree {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) : ℝ :=
  ∑' v : Place k, (placeDegree v : ℝ) *
    ((-WithZero.log (placeValuation v (minimalModel v E).Δ) : ℤ) : ℝ)

noncomputable def tameConductorExponent {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) : ℝ :=
  let W := minimalModel v E
  let w := placeValuation v
  if w W.Δ = 1 then 0 else if w W.c₄ = 1 then 1 else 2

noncomputable def fiveTorsionField {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] :
    IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)) :=
  IntermediateField.adjoin (RatFunc k) {z |
    ∃ P : (E.map (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)))).toAffine.Point,
      (5 : ℕ) • P = 0 ∧
        match P with
        | .zero => False
        | .some x y _ => z = x ∨ z = y}

noncomputable def valuationAbove {k : Type u} [Field k]
    (L : Type u) [Field L] [Algebra (RatFunc k) L] (v : Place k) :
    Valuation L (WithZero (Multiplicative ℤ)) :=
  Classical.epsilon fun w : Valuation L (WithZero (Multiplicative ℤ)) =>
    Function.Surjective w ∧
      ∀ x : RatFunc k, w (algebraMap (RatFunc k) L x) ≤ 1 ↔ placeValuation v x ≤ 1

def lowerRamificationGroup {K L : Type u} [Field K] [Field L] [Algebra K L]
    (w : Valuation L (WithZero (Multiplicative ℤ))) (i : ℕ) :=
  {σ : L ≃ₐ[K] L // ∀ z : L, w z ≤ 1 → w (σ z - z) ≤ WithZero.exp (-(i : ℤ) - 1)}

noncomputable def wildConductorExponent {k : Type u} [Field k] (v : Place k)
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] : ℝ :=
  let L := ↥(fiveTorsionField E)
  let w := valuationAbove L v
  let G := lowerRamificationGroup (K := RatFunc k) w
  let W := E.map (algebraMap (RatFunc k) L)
  ∑' i : ℕ,
    let fixedPoints := Nat.card {P : W.toAffine.Point // (5 : ℕ) • P = 0 ∧
      ∀ σ : G (i + 1), match P with
      | .zero => True
      | .some x y _ => σ.val x = x ∧ σ.val y = y}
    let codimension : ℝ := if fixedPoints = 1 then 2 else if fixedPoints = 5 then 1 else 0
    (Nat.card (G (i + 1)) : ℝ) / (Nat.card (G 0) : ℝ) * codimension

noncomputable def conductorDegree {k : Type u} [Field k]
    (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic] : ℝ :=
  ∑' v : Place k, (placeDegree v : ℝ) * (tameConductorExponent v E +
    if (2 : k) = 0 ∨ (3 : k) = 0 then wildConductorExponent v E else 0)

noncomputable def rationalDerivative {k : Type u} [Field k] (r : RatFunc k) : RatFunc k :=
  let f := algebraMap (Polynomial k) (RatFunc k)
  f (r.num.derivative * r.denom - r.num * r.denom.derivative) / f r.denom ^ 2

noncomputable def xHeight {k : Type u} [Field k] {E : WeierstrassCurve (RatFunc k)} :
    E.toAffine.Point → ℝ
  | .zero => 0
  | .some x _ _ => (max x.num.natDegree x.denom.natDegree : ℕ)

noncomputable def canonicalHeight {k : Type u} [Field k] {E : WeierstrassCurve (RatFunc k)}
    [E.IsElliptic] (P : E.toAffine.Point) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => xHeight ((2 ^ n : ℕ) • P) / (2 * (4 : ℝ) ^ n)

def nonTorsion {k : Type u} [Field k] {E : WeierstrassCurve (RatFunc k)}
    [E.IsElliptic] (P : E.toAffine.Point) : Prop :=
  ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

def SzpiroInequality : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic],
    rationalDerivative E.j ≠ 0 → minimalDiscriminantDegree E ≤ 6 * conductorDegree E

theorem main : SzpiroInequality.{u} →
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : Type u) [Field k] [Finite k] (E : WeierstrassCurve (RatFunc k)) [E.IsElliptic],
        rationalDerivative E.j ≠ 0 → ∀ P : E.toAffine.Point, nonTorsion P →
          c * minimalDiscriminantDegree E ≤ canonicalHeight P := by
  sorry

end OMA.S_mo_169116
