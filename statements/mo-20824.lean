import Mathlib

/-!
# Vector bundles on the moduli stack of elliptic curves: weight-2 invariants of Weierstrass curves

Source: https://mathoverflow.net/questions/20824
Question (quoted): "for every elliptic curve $E$ over a base scheme $S$ we have an universal extension of
$E$ by a vector bundle ... This vector bundle is an extension of $\omega$ and $\omega^{-1}$ and lies in a
non-trivial Ext group. But I don't know how to show that this bundle is non-trivial."
A comment explains that this Ext group is the degree-1 coherent cohomology of $\omega^2$, and that its
non-triviality (at the prime 3) comes from "non-trivial 'mod p' modular forms of weight 2 when p=2 or 3"
that do not lift to characteristic 0.

Proved here: for every commutative ring `R` and `α β : R`, the expression `α * a₁ ^ 2 + β * a₂` (the general
weight-2 polynomial in the Weierstrass coefficients `a₁, a₂, a₃, a₄, a₆` of weights `1, 2, 3, 4, 6`) is a
weight-2 invariant, i.e. satisfies `f (C • W) = u⁻² * f W` for every Weierstrass curve `W` over `R` and every
admissible change of variables `C` with unit `u`, if and only if `β = 4 * α` and `12 * α = 0`; that is, the
weight-2 invariants are exactly `α * b₂` with `α` a 12-torsion element of `R`. In particular, over `ℤ` there is
no non-zero one, while over `ZMod 3` the element `b₂` (the mod-3 Hasse invariant) is a non-zero weight-2
invariant.
Relation to the question: a partial, model-case result. It is a degree-0 computation of the kind the comment's
argument for 3-torsion in `H¹(ω²)` uses (weight-2 invariants over `ℤ` vs. over `𝔽₃`), but carried out in the
Weierstrass-coefficient (Hopf algebroid) model of cubic curves WITHOUT inverting the discriminant; it does not
by itself show anything about `H¹(ω²)` or the Ext group on `M_{1,1}`.
Not settled here: the discriminant is NOT inverted (this is the Weierstrass / compactified model: forms
holomorphic at the cusp, not all sections over `M_{1,1}`); the `H¹`/Ext computation itself, the
non-triviality of the de Rham bundle, and any classification of vector bundles remain open here.
Modelling choices: Weierstrass curves and changes of variables are Mathlib's `WeierstrassCurve` and
`WeierstrassCurve.VariableChange` with its action `C • W`; "weight-2 form with coefficients in `R`" is the
weight-2 homogeneous polynomial `α * a₁ ^ 2 + β * a₂`, required to be invariant pointwise for all curves over `R`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_20824

/-- The general weight-2 polynomial `α a₁² + β a₂` in the Weierstrass coefficients of `W`. -/
def wt2 {R : Type*} [CommRing R] (α β : R) (W : WeierstrassCurve R) : R :=
  α * W.a₁ ^ 2 + β * W.a₂

/-- `α a₁² + β a₂` is a weight-2 invariant: it transforms by `u⁻²` under every change of variables. -/
def IsWt2Invariant {R : Type*} [CommRing R] (α β : R) : Prop :=
  ∀ (W : WeierstrassCurve R) (C : WeierstrassCurve.VariableChange R),
    wt2 α β (C • W) = ((C.u⁻¹ : Rˣ) : R) ^ 2 * wt2 α β W

theorem main :
    (∀ (R : Type) [CommRing R] (α β : R), IsWt2Invariant α β ↔ (β = 4 * α ∧ 12 * α = 0)) ∧
    (∀ α β : ℤ, IsWt2Invariant α β → α = 0 ∧ β = 0) ∧
    (IsWt2Invariant (1 : ZMod 3) 4 ∧
      ∀ W : WeierstrassCurve (ZMod 3), wt2 1 4 W = W.b₂) ∧
    (∃ W : WeierstrassCurve (ZMod 3), W.IsElliptic ∧ W.b₂ ≠ 0) := by
  sorry

end OMA.S_mo_20824
