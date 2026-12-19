import Mathlib

/-!
# Kernel of an étale isogeny of prime degree between elliptic curves

Source: https://mathoverflow.net/questions/111457
Asker: Taekyung Kim
Credit: @evnsnclr

For a cyclic prime-degree isogeny from a semistable elliptic curve over ℚ, the
question asks whether its extension to Néron models is étale exactly when its
geometric kernel is isomorphic to ℤ/ℓℤ with the trivial Galois action.

The phrase *a semistable elliptic curve defined over ℚ* is represented using
an integral global minimal Weierstrass equation. At each prime the source has
good or multiplicative reduction, as tested by Δ and c₄. The target also has
a global minimal equation, with no separate assumption on its reduction.
Every elliptic curve over ℚ admits such an equation.

For *a cyclic ℓ-isogeny φ : E → E′* and the prime degree in the title, we use
rational functions on the equations after completing the square, writing
Y = y + (a₁x + a₃)/2. The functions x′ = f(x) and Y′ = f′(x)Y/c satisfy the
target equation and give a rational map extending to the smooth projective
curves. The simple pole of f at x = ∞ makes the map send the identity to the
identity. Its degree equals the degree of f because the source and target
x-coordinate maps both have degree two. In characteristic zero the kernel
then has prime order and is cyclic. Conversely any such isogeny commutes with
negation, so x′ is rational in x, and its pullback on invariant differentials
gives the nonzero scalar c. The degree range includes ℓ = 2, as in the
question and the discussion of the counterexample in comment 286964.

The comment at https://mathoverflow.net/questions/111457#comment286890_111457
specifies that *φ is étale* refers to the extension to Néron models.
The global minimal equations give generators of the Néron differential
lattices. The pullback is multiplication by c since the differential in
the completed-square coordinates is dx/(2Y). The extension is étale
exactly when the induced map on these lattices is an isomorphism, that is,
when c = ±1. This can be tested at the identity in each fiber by translation.
Vatsal gives the differential criterion on p. 4 of
https://personal.math.ubc.ca/~vatsal/research/optimal6.pdf.

For *isomorphic to ℤ/ℓℤ as a Gal(ℚ̄/ℚ)-module*, the cyclic kernel has trivial
action exactly when every geometric kernel point is rational. The identity
is rational and the other kernel points are precisely the affine points
with x a pole of f. Rationality of their completed-square coordinates is
equivalent to rationality of their original coordinates.

Numerical controls for ℓ = 2 used the equations y² + xy = x³ + 4x + 1
and y² + xy = x³ - x. Their (Δ, c₄) pairs are (-4225, -191) and (65, 49).
The discriminant valuations are below 12 at every prime, and each Δ is
coprime to its c₄, checking minimality and semistability. At x = 1 through 11,
exact rational arithmetic compared both sides of the isogeny equation for
f = (x² + 4)/(4x + 1), c = 2 and for the reverse map f = x - 1/x, c = 1.
The finite poles are respectively -1/4 and 0, both with Y = 0 on the
corresponding source. Both kernels are rational. The multiplier test fails
for the first map and passes for the reverse map.

Not stated here: the request for references, which is bibliographic.
-/

namespace OMA.S_mo_111457

/-- Global minimality, expressed by divisibility of integral discriminants. -/
def GlobalMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (V : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
    C • W.baseChange ℚ = V.baseChange ℚ → W.Δ ∣ V.Δ

def Semistable (W : WeierstrassCurve ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ ∨ ¬ (p : ℤ) ∣ W.c₄

/-- The right-hand side of the equation Y² = F(x) after completing the square. -/
def completedSquare {K : Type*} [Field K] (W : WeierstrassCurve K) (x : K) : K :=
  x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ + ((W.a₁ * x + W.a₃) / 2) ^ 2

noncomputable def rationalDerivative (f : RatFunc ℚ) : RatFunc ℚ :=
  let lift := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  (lift (f.num.derivative * f.denom - f.num * f.denom.derivative)) /
    (lift f.denom) ^ 2

/-- At prime index ℓ, a cyclic isogeny in completed-square coordinates.
The parameter c is the pullback multiplier on invariant differentials. -/
structure CyclicIsogeny (W W' : WeierstrassCurve ℤ) (ℓ : ℕ) where
  xMap : RatFunc ℚ
  multiplier : ℚ
  multiplier_ne_zero : multiplier ≠ 0
  degree : xMap.num.natDegree = ℓ
  pole_at_infinity : xMap.num.natDegree = xMap.denom.natDegree + 1
  equation :
    (RatFunc.C multiplier) ^ 2 * completedSquare (W'.baseChange (RatFunc ℚ)) xMap =
      rationalDerivative xMap ^ 2 * completedSquare (W.baseChange (RatFunc ℚ)) RatFunc.X

/-- The geometric kernel is pointwise rational over ℚ. -/
def RationalKernel {W W' : WeierstrassCurve ℤ} {ℓ : ℕ}
    (φ : CyclicIsogeny W W' ℓ) : Prop :=
  ∀ x y : AlgebraicClosure ℚ,
    y ^ 2 = completedSquare (W.baseChange (AlgebraicClosure ℚ)) x →
    φ.xMap.denom.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x = 0 →
    ∃ a b : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) a = x ∧
      algebraMap ℚ (AlgebraicClosure ℚ) b = y

theorem main :
    ∀ (W W' : WeierstrassCurve ℤ) (ℓ : ℕ),
      (W.baseChange ℚ).IsElliptic → (W'.baseChange ℚ).IsElliptic →
      GlobalMinimal W → GlobalMinimal W' → Semistable W → ℓ.Prime →
      ∀ φ : CyclicIsogeny W W' ℓ,
        (φ.multiplier = 1 ∨ φ.multiplier = -1) ↔ RationalKernel φ := by
  sorry

end OMA.S_mo_111457
