import Mathlib

/-!
# A strong maximum principle for varifolds of arbitrary codimension

Source: https://mathoverflow.net/questions/439461

For the negative answer, it suffices to test the proposed principle at `k = 1`
in Euclidean three-space with the closed upper half-space as the chosen side.
Its boundary is a two-sided flat hypersurface, so its principal curvatures are zero.
The line space below is the unoriented Grassmannian, represented by rank-one
orthogonal projectors in Euclidean coordinates. The coordinate space carries its
usual product topology and Borel structure.
-/

open Set MeasureTheory

namespace OMA.S_mo_439461

noncomputable section

abbrev Space := ℝ × ℝ × ℝ

def dot (u v : Space) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

abbrev TangentLine := {P : Space →L[ℝ] Space //
  ∃ u : Space, dot u u = 1 ∧ ∀ v, P v = dot u v • u}

abbrev Varifold := Measure (Space × TangentLine)

def side : Set Space := {p | 0 ≤ p.2.2}

def barrier : Set Space := {p | p.2.2 = 0}

/-- The tangential divergence of the scalar test field `f • a`. Such tests,
summed over the coordinate directions, give all compactly supported test fields. -/
def variation (f : Space → ℝ) (a : Space) (z : Space × TangentLine) : ℝ :=
  fderiv ℝ f z.1 (z.2.val a)

def Stationary (V : Varifold) : Prop :=
  ∀ (f : Space → ℝ) (a : Space), ContDiff ℝ 1 f → HasCompactSupport f →
    Integrable (variation f a) V ∧ (∫ z, variation f a z ∂V) = 0

theorem main :
    ∀ V : Varifold, IsLocallyFiniteMeasure V → Stationary V →
      IsConnected V.fst.support → V.fst.support ⊆ side →
        Disjoint V.fst.support barrier ∨ V.fst.support ⊆ barrier := by
  sorry

end

end OMA.S_mo_439461
