import Mathlib

/-!
Source: https://mathoverflow.net/questions/408356

Do the leaves of algebraic foliations on complex projective space satisfy the Liouville property
that every plurisubharmonic function bounded from above is constant?

We state the universal claim for a subclass sufficient to test it: rank-one foliations on
projective four-space given in an affine chart by a polynomial vector field `(1, P)` over
`ℚ`. Homogenizing the affine vector field extends its line field to a coherent involutive
subsheaf of the projective tangent sheaf, with the hyperplane at infinity invariant. The regular
leaves in this chart are assembled by analytic continuation of local solution graphs. We
quantify over those leaves that are global graphs, requiring that every local solution obtained
by continuation of the graph stays in the graph. The complex coordinate on the graph identifies
plurisubharmonicity with subharmonicity, given by upper semicontinuity and the submean inequality.
-/

namespace OMA.S_mo_408356

open Set Metric

/-- The three polynomial coordinates of the vector field after the time coordinate. -/
abbrev Field := Fin 3 → MvPolynomial (Fin 3) ℚ

noncomputable def velocity (P : Field) (x : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℂ) x (P i)

def Solves (P : Field) (U : Set ℂ) (f : ℂ → Fin 3 → ℂ) : Prop :=
  ∀ z ∈ U, ∀ i, HasDerivAt (fun t ↦ f t i) (velocity P (f z) i) z

/-- A solution graph closed under continuation by local solution graphs over open disks. -/
def IsGraphLeaf (P : Field) (U : Set ℂ) (f : ℂ → Fin 3 → ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Solves P U f ∧
    ∀ c : ℂ, ∀ r : ℝ, ∀ g : ℂ → Fin 3 → ℂ, Solves P (ball c r) g →
      (∃ z ∈ U ∩ ball c r, f =ᶠ[nhds z] g) →
      ball c r ⊆ U ∧ EqOn f g (ball c r)

def Subharmonic (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  UpperSemicontinuousOn u U ∧
    ∀ z : ℂ, ∀ r : ℝ, 0 < r → closedBall z r ⊆ U → u z ≤ Real.circleAverage u z r

theorem main : ∀ (P : Field) (U : Set ℂ) (f : ℂ → Fin 3 → ℂ), IsGraphLeaf P U f →
    ∀ u : ℂ → ℝ, Subharmonic U u → BddAbove (u '' U) → ∃ a : ℝ, ∀ z ∈ U, u z = a := by
  sorry

end OMA.S_mo_408356
