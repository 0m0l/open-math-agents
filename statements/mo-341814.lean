import Mathlib

/-!
# Field of definition for sheaves

Source: https://mathoverflow.net/questions/341814/field-of-definition-for-sheaves

Which algebraic line bundles on the moduli stack of stable elliptic curves over ℂ
admit a real structure? In particular, does the Hodge line bundle, with fiber
`H⁰(E, Ω¹_E)` at a smooth elliptic curve `E`, admit one?
The answer is that every line bundle, including the Hodge line bundle, is the
complexification of a line bundle on the standard real moduli stack.

We use the short Weierstrass quotient presentation of the compactified stack
of one-pointed genus-one curves. Over either field `K = ℝ, ℂ`,
the atlas parametrizes `y² = x³ + ax + b` on `Spec K[a,b] \ {0}`.
The omitted origin gives the cuspidal cubic. Cubics with zero discriminant
and nonzero coefficient pair remain in the atlas. The group `Gₘ` acts by
`(a,b) ↦ (u^4 a,u^6 b)`. These formulas are defined over ℝ.

A line bundle on this quotient is a `Gₘ`-equivariant line bundle on the atlas.
Its pullbacks to the invariant opens `D(a)` and `D(b)` are trivial because the
coordinate rings `K[a⁻¹,a,b]` and `K[a,b⁻¹,b]` are factorial affine domains.
On each chart the action in a trivialization is multiplication by a unit on
the product of that chart with `Gₘ`. On `D(a)` every such unit is a monomial
`c a^i u^k`. At `u = 1` the action is the identity, so `c = 1` and `i = 0`.
On `D(b)` the same argument gives a character `u^k`.
On the intersection every unit is `c a^m b^n`. Thus two chart weights and
one invertible transition monomial describe every bundle. The same unit
computation on the individual charts gives every change of trivializations.
These are identities in the chart rings, so the presentation retains the
action of stabilizers and works over arbitrary test schemes.

The Hodge line is trivialized on the atlas by the invariant differential
`dx/(2y)`, a generator of the dualizing sheaf on the stable fibers.
The pullback under `x' = u^2 x, y' = u^3 y` scales this generator by `u⁻¹`.
Transporting the fiber in the direction of the action therefore has weight
`1`. See Fulton and Olsson, https://arxiv.org/abs/0704.2214, for the
Weierstrass presentation and the invariant differential.
-/

namespace OMA.S_mo_341814

/-- Equivariant gluing data in the two short Weierstrass charts. If the
fiber coordinates are `v_a` and `v_b`, the gluing rule is
`v_b = transition * a^aPower * b^bPower * v_a`. -/
structure LineBundleData (K : Type) [Field K] where
  aWeight : ℤ
  bWeight : ℤ
  transition : Kˣ
  aPower : ℤ
  bPower : ℤ
  equivariant : bWeight = aWeight + 4 * aPower + 6 * bPower

/-- An isomorphism sends `v_a` to `r * a^i * v_a` and `v_b` to
`s * b^j * v_b`. The first two equations give equivariance on the
charts, and the other three give compatibility on the overlap. -/
def Isomorphic {K : Type} [Field K] (L M : LineBundleData K) : Prop :=
  ∃ (r s : Kˣ) (i j : ℤ),
    M.aWeight = L.aWeight + 4 * i ∧
    M.bWeight = L.bWeight + 6 * j ∧
    M.aPower + i = L.aPower ∧
    M.bPower = L.bPower + j ∧
    M.transition * r = s * L.transition

/-- Scalar extension along the standard embedding ℝ → ℂ. -/
def complexify (L : LineBundleData ℝ) : LineBundleData ℂ where
  aWeight := L.aWeight
  bWeight := L.bWeight
  transition := Units.map Complex.ofRealHom.toMonoidHom L.transition
  aPower := L.aPower
  bPower := L.bPower
  equivariant := L.equivariant

/-- The line associated to the character `u ↦ u^k`, with identity
transition on the intersection. -/
def characterLine (K : Type) [Field K] (k : ℤ) : LineBundleData K where
  aWeight := k
  bWeight := k
  transition := 1
  aPower := 0
  bPower := 0
  equivariant := by simp

/-- The Hodge line with its invariant differential trivialization. -/
noncomputable def hodgeLine : LineBundleData ℂ :=
  characterLine ℂ 1

/-- The algebraic line bundle comes from a line bundle on the real form. -/
def HasRealStructure (L : LineBundleData ℂ) : Prop :=
  ∃ M : LineBundleData ℝ, Isomorphic L (complexify M)

theorem main :
    (∀ L : LineBundleData ℂ, HasRealStructure L) ∧ HasRealStructure hodgeLine := by
  sorry

end OMA.S_mo_341814
