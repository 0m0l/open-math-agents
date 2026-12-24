import Mathlib

namespace OMA.S_mo_334732

open scoped Manifold ContDiff

abbrev ComplexSpace (n : ℕ) := Fin n → ℂ

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Smooth differential forms in the chosen charts, with the covariant change of coordinates. -/
structure SmoothForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (k : ℕ) where
  inChart : M → E → E [⋀^Fin k]→L[ℝ] ℝ
  smooth : ∀ p, ContDiffOn ℝ ∞ (inChart p) (chartAt E p).target
  compatible : ∀ p q x, x ∈ (chartAt E p).source → x ∈ (chartAt E q).source →
    inChart p (chartAt E p x) = (inChart q (chartAt E q x)).compContinuousLinearMap
      (fderiv ℝ (chartAt E q ∘ (chartAt E p).symm) (chartAt E p x))

def IsClosed {k : ℕ} (a : SmoothForm E M k) : Prop :=
  ∀ p u, u ∈ (chartAt E p).target → extDeriv (a.inChart p) u = 0

noncomputable def complexStructure : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

def IsTypeOneOne (a : SmoothForm E M 2) : Prop :=
  ∀ p u, u ∈ (chartAt E p).target → ∀ v : Fin 2 → E,
    a.inChart p u (complexStructure ∘ v) = a.inChart p u v

def SameDeRhamClass (a b : SmoothForm E M 2) : Prop :=
  IsClosed a ∧ IsClosed b ∧
    ∃ α : SmoothForm E M 1, ∀ p u, u ∈ (chartAt E p).target →
      a.inChart p u - b.inChart p u = extDeriv (α.inChart p) u

/-- On functions, i ∂ ∂̄ is one half of d applied to the one-form −df ∘ J. -/
noncomputable def iDelDelBar (f : E → ℝ) (u : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • extDeriv
    (fun v ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      ((fderiv ℝ f v).comp complexStructure)) u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']

/-- The local coefficient of a pullback at a point of the source chart. -/
noncomputable def pullbackInChart {k : ℕ} (a : SmoothForm E' M' k) (f : M → M')
    (p : M) (u : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  let x := (chartAt E p).symm u
  let y := f x
  let targetChart := chartAt E' y
  (a.inChart y (targetChart y)).compContinuousLinearMap
    (fderiv ℝ (targetChart ∘ f ∘ (chartAt E p).symm) u)

def PullbackEq (a b : SmoothForm E M 2) (f : M → M) : Prop :=
  ∀ p u, u ∈ (chartAt E p).target → pullbackInChart a f p u = b.inChart p u

def PullbackCohomologous (a b : SmoothForm E M 2) (f : M → M) : Prop :=
  ∃ φ : M → ℝ,
    (∀ p, ContDiffOn ℝ ∞ (φ ∘ (chartAt E p).symm) (chartAt E p).target) ∧
    ∀ p u, u ∈ (chartAt E p).target →
      pullbackInChart a f p u - b.inChart p u = iDelDelBar (φ ∘ (chartAt E p).symm) u

end Forms

section Kahler

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (ComplexSpace n) Y]

/-- The Hermitian metric of a Kähler form on a coordinate domain, in the coordinate basis. -/
noncomputable def hermitianMatrix
    (a : SmoothForm (ComplexSpace n) Y 2) (p : Y) (u : ComplexSpace n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦
    let e : ComplexSpace n := Pi.single i 1
    let f : ComplexSpace n := Pi.single j 1
    (a.inChart p u ![e, complexStructure f] : ℂ) + Complex.I * a.inChart p u ![e, f]

/-- The Ricci form represents the real first Chern class up to a nonzero constant. -/
def HasKahlerFormWithExactRicci : Prop :=
  ∃ a : SmoothForm (ComplexSpace n) Y 2,
    IsTypeOneOne a ∧ IsClosed a ∧
    (∀ p u, u ∈ (chartAt (ComplexSpace n) p).target →
      ∀ v : ComplexSpace n, v ≠ 0 → 0 < a.inChart p u ![v, complexStructure v]) ∧
    ∃ α : SmoothForm (ComplexSpace n) Y 1,
      ∀ p u, u ∈ (chartAt (ComplexSpace n) p).target →
        extDeriv (α.inChart p) u =
          iDelDelBar (fun v ↦ Real.log (hermitianMatrix a p v).det.re) u

end Kahler

/--
MathOverflow 334732, asked by user105103.
https://mathoverflow.net/questions/334732

Let Y be a compact Kähler manifold with vanishing first Chern class.
If two cohomologous (1,1)-forms on ℂ^m × Y agree on each fiber over ℂ^m,
does some biholomorphic automorphism pull one back to the other exactly
or up to i ∂ ∂̄ of a global smooth function?

The opening phrase (1,1)-forms uses real forms, expressed as J-invariant
alternating forms on the real tangent space. The cohomology in H² uses closed
real forms and a global real one-form as a witness for equality of classes.
The potential in the last sentence is a smooth real function. These are the
real de Rham and potential conventions used in the preceding revision.
That revision also specifies that the compact Calabi–Yau manifold has
vanishing real first Chern class. Exactness of the Ricci form encodes this
condition. Aut in the final sentence means biholomorphic automorphisms,
and both alternatives there are retained.
https://mathoverflow.net/posts/334732/revisions

Numerical controls used m = n = 2 with Y the square complex two-torus.
For the sum of the two base area forms and the first fiber area form, and
its perturbation by (dx₁ ∧ dv₂ − dy₁ ∧ du₂)/2, the coordinate matrices were
J-invariant and had equal nonzero fiber blocks. Their determinants were
0 and 1/16. The mixed matrix was compared with the exterior derivative of
(x₁ dv₂ − y₁ du₂)/2. On the complex line the operator on the potential |z|²
gave 2 dx ∧ dy, checking its normalization.
-/
theorem main :
    ∀ (m n : ℕ) (Y : Type*) [TopologicalSpace Y] [T2Space Y]
      [SecondCountableTopology Y] [CompactSpace Y] [ChartedSpace (ComplexSpace n) Y]
      [IsManifold (𝓘(ℂ, ComplexSpace n)) ω Y],
    letI : ChartedSpace (ComplexSpace m × ComplexSpace n) (ComplexSpace m × Y) :=
      prodChartedSpace (ComplexSpace m) (ComplexSpace m) (ComplexSpace n) Y
    HasKahlerFormWithExactRicci (n := n) (Y := Y) →
    ∀ (η omega : SmoothForm (ComplexSpace m × ComplexSpace n) (ComplexSpace m × Y) 2),
    IsTypeOneOne η → IsTypeOneOne omega →
    (∀ z : ComplexSpace m, ∀ p : Y, ∀ u ∈ (chartAt (ComplexSpace n) p).target,
      pullbackInChart η (fun y : Y ↦ (z, y)) p u =
        pullbackInChart omega (fun y : Y ↦ (z, y)) p u) →
    SameDeRhamClass omega η →
    ∃ T : (ComplexSpace m × Y) ≃ₜ (ComplexSpace m × Y),
      ContMDiff ((𝓘(ℂ, ComplexSpace m)).prod (𝓘(ℂ, ComplexSpace n)))
        ((𝓘(ℂ, ComplexSpace m)).prod (𝓘(ℂ, ComplexSpace n))) ∞ T ∧
      ContMDiff ((𝓘(ℂ, ComplexSpace m)).prod (𝓘(ℂ, ComplexSpace n)))
        ((𝓘(ℂ, ComplexSpace m)).prod (𝓘(ℂ, ComplexSpace n))) ∞ T.symm ∧
      (PullbackEq omega η T ∨ PullbackCohomologous omega η T) := by
  sorry

end OMA.S_mo_334732
