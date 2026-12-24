import OMAStatements.S_mo_133771

/-!
# Reduction R1 for mo-133771 (modified Hasse principle for curves)

Credit: @bigdegenenergy

Split by membership in the family of diagonal conics `x² - u y² = p z²`
(`p` an odd prime, `u` a nonsquare modulo `p`), where membership is expressed by the
point-transfer property: every `K`-point of `C` (for a characteristic-zero field `K`)
yields a nontrivial `K`-solution of the conic equation.

* H1 (provable now): for such curves the target holds with `n = 1`. Indeed a nontrivial
  `ℚ_p`-solution can be scaled to `ℤ_p` with one unit coordinate; reducing modulo `p`
  gives `x² ≡ u y²`, so `p ∣ x, y` since `u` is a nonsquare; then `p² ∣ p z²` gives
  `p ∣ z`, a contradiction. So `C(ℚ_p) = ∅`, and `ArisesFromLocalPoint` at `ℚ_p`
  (which needs a `ℚ_p`-point) fails for every embedding.
* H2 (open remainder): the target for all admissible curves outside this family
  (including the everywhere locally soluble higher-genus case).

`main` combines them by a case split on family membership.
-/

namespace OMA.R_mo_133771_R1

open AlgebraicGeometry CategoryTheory Limits
open OMA.S_mo_133771 (RatPts Div divDeg GalFixesPic ContinuousJacCocycle ArisesFromLocalPoint)

def H1 : Prop :=
  ∀ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℚ))
    [IsProper sC] [SmoothOfRelativeDimension 1 sC] [GeometricallyIntegral sC]
    (D_P : Div sC ℚ),
    divDeg sC ℚ D_P = 1 →
    GalFixesPic sC ℚ D_P →
    IsEmpty (RatPts sC ℚ) →
    ∀ (p : ℕ) (u : ℤ), p.Prime → p ≠ 2 → (∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) →
    (∀ (K : Type) [Field K] [CharZero K], Nonempty (RatPts sC K) →
      ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 - (u : K) * y ^ 2 = (p : K) * z ^ 2) →
    ∃ n : ℕ, 0 < n ∧
      ∀ c : ContinuousJacCocycle sC n,
        (∃ (q : ℕ) (_ : Fact q.Prime),
          ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic q),
            ¬ ArisesFromLocalPoint sC (Padic q) D_P n ι c) ∨
        (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
          ¬ ArisesFromLocalPoint sC ℝ D_P n ι c)

def H2 : Prop :=
  ∀ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℚ))
    [IsProper sC] [SmoothOfRelativeDimension 1 sC] [GeometricallyIntegral sC]
    (D_P : Div sC ℚ),
    divDeg sC ℚ D_P = 1 →
    GalFixesPic sC ℚ D_P →
    IsEmpty (RatPts sC ℚ) →
    ¬ (∃ (p : ℕ) (u : ℤ), p.Prime ∧ p ≠ 2 ∧ (∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) ∧
      (∀ (K : Type) [Field K] [CharZero K], Nonempty (RatPts sC K) →
        ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 - (u : K) * y ^ 2 = (p : K) * z ^ 2)) →
    ∃ n : ℕ, 0 < n ∧
      ∀ c : ContinuousJacCocycle sC n,
        (∃ (q : ℕ) (_ : Fact q.Prime),
          ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic q),
            ¬ ArisesFromLocalPoint sC (Padic q) D_P n ι c) ∨
        (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
          ¬ ArisesFromLocalPoint sC ℝ D_P n ι c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_133771.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  intro C sC i1 i2 i3 D_P hdeg hfix hempty
  by_cases hc : ∃ (p : ℕ) (u : ℤ), p.Prime ∧ p ≠ 2 ∧ (∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) ∧
      (∀ (K : Type) [Field K] [CharZero K], Nonempty (RatPts sC K) →
        ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 - (u : K) * y ^ 2 = (p : K) * z ^ 2)
  · obtain ⟨p, u, hp, hp2, hu, ht⟩ := hc
    exact h1 C sC D_P hdeg hfix hempty p u hp hp2 hu ht
  · exact h2 C sC D_P hdeg hfix hempty hc

end OMA.R_mo_133771_R1
