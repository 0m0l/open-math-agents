import Mathlib

/-!
# Projective metrics induced by p-norms

Source [MathOverflow 199839](https://mathoverflow.net/questions/199839).

The complex case discussed in the comments is modeled in projective dimension
at least two. A projective point is represented by a q-unit vector, up to a
unit complex scalar. The proposed p-distance on representatives is used as
a length metric. One measures the p-length of paths of q-unit vectors and
minimizes over paths ending at any unit-scalar representative of the target.
This is the intrinsic construction in which the choice p = q = 2 gives the
Fubini–Study distance up to normalization.

Path length is the extended variation on the unit interval. The statement
requires finite minimizing paths to exist. For distinct projective points,
the projective line is modeled by the complex linear span of the two vector
representatives. The choices in the post are q = p and the Hölder conjugate
of p, with the endpoint exponents one and infinity included.
-/

namespace OMA.S_mo_199839

open scoped ENNReal

abbrev Coordinates (n : ℕ) := Fin n → ℂ

abbrev Curve (n : ℕ) := C(unitInterval, Coordinates n)

def Admissible {n : ℕ} (q : ℝ≥0∞) (x y : Coordinates n) (γ : Curve n) : Prop :=
  (∀ t, ‖WithLp.toLp q (γ t)‖ = 1) ∧
    γ 0 = x ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ γ 1 = c • y

noncomputable def curveLength {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : Curve n) : ℝ≥0∞ :=
  eVariationOn (fun t => WithLp.toLp p (γ t)) Set.univ

def IsShortest {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y : Coordinates n) (γ : Curve n) : Prop :=
  Admissible q x y γ ∧ curveLength p γ < ⊤ ∧
    ∀ δ : Curve n, Admissible q x y δ → curveLength p γ ≤ curveLength p δ

def HasProjectiveGeodesics (n : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ x y : Coordinates n, ‖WithLp.toLp q x‖ = 1 → ‖WithLp.toLp q y‖ = 1 →
    (¬ ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • y) →
    (∃ γ : Curve n, IsShortest p q x y γ) ∧
      ∀ γ : Curve n, IsShortest p q x y γ →
        ∀ t, γ t ∈ Submodule.span ℂ ({x, y} : Set (Coordinates n))

theorem main :
    ∃ (n : ℕ) (p q : ℝ≥0∞) (hp : 1 ≤ p),
      3 ≤ n ∧ 1 ≤ q ∧ p ≠ 2 ∧ (q = p ∨ ENNReal.HolderConjugate p q) ∧
        letI : Fact (1 ≤ p) := ⟨hp⟩
        HasProjectiveGeodesics n p q := by
  sorry

end OMA.S_mo_199839
