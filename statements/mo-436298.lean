import Mathlib

open scoped OnePoint
open Set

namespace OMA.S_mo_436298

/-- The complex projective line in its affine coordinate, with the point at infinity. -/
abbrev Sphere := OnePoint ℂ

/-- The affine coordinate of a projective pair `[a : b]`. -/
noncomputable def projectiveValue (a b : ℂ) : Sphere :=
  if b = 0 then ∞ else ↑(a / b)

/-- A holomorphic map of the complex projective line given by two homogeneous
quadratics with no common zero. The two conditions on the pairs check the
entire affine chart and its point at infinity, respectively. -/
def ProjectiveQuadratic (f : Sphere → Sphere) : Prop :=
  ∃ a b c d e g : ℂ,
    (a ≠ 0 ∨ d ≠ 0) ∧
    (∀ z : ℂ, a * z^2 + b * z + c ≠ 0 ∨ d * z^2 + e * z + g ≠ 0) ∧
    f ∞ = projectiveValue a d ∧
    ∀ z : ℂ, f ↑z = projectiveValue (a * z^2 + b * z + c) (d * z^2 + e * z + g)

/-- A degree-two Galois branched cover of the complex projective line. Its
branch values are exactly the singleton fibers. The deck involution accounts
for the whole fiber, so every other fiber has two points. -/
def DoubleCover (f : Sphere → Sphere) (B : Set Sphere) : Prop :=
  ProjectiveQuadratic f ∧ Continuous f ∧ Function.Surjective f ∧ IsCoveringMapOn f Bᶜ ∧
    (∀ y, y ∈ B ↔ ∃ z, f ⁻¹' {y} = {z}) ∧
    ∃ τ : Sphere ≃ₜ Sphere, Function.Involutive τ ∧
      ∀ x y, f x = f y ↔ y = x ∨ y = τ x

/-- The inclusion induced by deleting the larger set of punctures. -/
def inclusionCompl {B C : Set Sphere} (h : C ⊆ B) : C(↥(Bᶜ), ↥(Cᶜ)) :=
  ⟨Set.inclusion (compl_subset_compl.mpr h), continuous_subtype_val.subtype_mk _⟩

/-- A counterexample to the transitivity proposed in MathOverflow 436298.
The covering maps are genuine double covers of the sphere. We require both
that no point of the first branch locus is a ramification point of the second
map and that the second map has no branch value in the first branch locus. -/
theorem main :
    ∃ (p q : Sphere → Sphere) (R B : Set Sphere) (r : Sphere) (x : ↥(Rᶜ)),
      DoubleCover p R ∧ DoubleCover q B ∧ r ∈ R ∧
      Disjoint R B ∧ Disjoint R (q ⁻¹' B) ∧
      ∃ h : q ⁻¹' {q r} ⊆ R,
        ∃ hp : IsCoveringMap (Rᶜ.restrictPreimage p),
          ∃ u v : (Rᶜ.restrictPreimage p) ⁻¹' {x},
            ¬ ∃ γ : FundamentalGroup ↥(Rᶜ) x,
              FundamentalGroup.map (inclusionCompl h) x γ = 1 ∧
                hp.monodromyPerm x γ u = v := by sorry

end OMA.S_mo_436298
