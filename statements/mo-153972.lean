import Mathlib

/-!
# A symplectic structure for cotangent bundle

Source: https://mathoverflow.net/questions/153972
Asked by Ali Taghavi.

Does the full cotangent bundle of every compact smooth manifold admit a
symplectic form for which its Gromov width is finite?

The phrase 'a relevant capacity' is read as Gromov width, as suggested by
the appeal to Gromov non-squeezing and John Pardon's comment
https://mathoverflow.net/questions/153972#comment394794_153972.
By monotonicity and ball normalization, Gromov width is bounded above by
every normalized capacity defined on all symplectic manifolds.
Finiteness means that the numbers πr² of the standard open balls of radius r
admitting a symplectic embedding have a real upper bound.
The phrase 'compact manifold' uses the smooth Hausdorff, second-countable,
boundaryless convention, consistent with the open disk and S⁷ in the post.
The width uses the usual positive symplectic dimension convention, as in the
disk example. In dimension zero every positive-radius ball is a point.
The author's reply about lifted diffeomorphisms leaves the form unrestricted
beyond the symplectic and capacity conditions.

As a numerical control, for n = 1, 2, 3 the standard pairing was checked
on all coordinate basis pairs against the matrix with blocks 0, I, −I, 0.
Reciprocal base and fiber scalings by factors 1/2 and 2, and 1/4 and 4,
were checked on the same pairs against the unscaled pairing.

Not stated here: dependence on the differential structure of M, including
the S⁷ example, is the separate follow-up question.
-/

namespace OMA.S_mo_153972

open scoped Manifold ContDiff Topology BigOperators

abbrev BaseModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev CotangentBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseModel n) M] :=
  Bundle.TotalSpace (BaseModel n →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, BaseModel n) x →L[ℝ] Bundle.Trivial M ℝ x)

noncomputable abbrev CotangentModel (n : ℕ) :=
  (𝓘(ℝ, BaseModel n)).prod 𝓘(ℝ, BaseModel n →L[ℝ] ℝ)

abbrev BallModel (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

abbrev TwoForm {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) :=
  (x : X) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2)

noncomputable def formInChart {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) (σ : TwoForm (X := X) I) (x : X)
    (z : E) : ContinuousAlternatingMap ℝ E ℝ (Fin 2) :=
  let e := extChartAt I x
  (σ (e.symm z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, E) I e.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

def IsSymplectic {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) (σ : TwoForm (X := X) I) : Prop :=
  (∀ x, ContDiffOn ℝ ∞ (formInChart I σ x) (extChartAt I x).target ∧
    ∀ z ∈ (extChartAt I x).target, extDeriv (formInChart I σ x) z = 0) ∧
  (∀ x (u : TangentSpace I x), (∀ v, σ x ![u, v] = 0) → u = 0)

noncomputable def standardPairing {n : ℕ} (u v : BallModel n) : ℝ :=
  ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

def AdmitsSymplecticBall {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (BaseModel n) M] [IsManifold 𝓘(ℝ, BaseModel n) ∞ M]
    (σ : TwoForm (X := CotangentBundle n M) (CotangentModel n)) (r : ℝ) : Prop :=
  let B := Metric.ball (0 : BallModel n) r
  ∃ f : BallModel n → CotangentBundle n M,
    ContMDiffOn 𝓘(ℝ, BallModel n) (CotangentModel n) ∞ f B ∧
    Topology.IsEmbedding (fun z : B ↦ f z) ∧
    ∀ z ∈ B, ∀ u v : BallModel n,
      let d := mfderiv 𝓘(ℝ, BallModel n) (CotangentModel n) f z
      let toTangent := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      σ (f z) ![d (toTangent u), d (toTangent v)] = standardPairing u v

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (M : Type*) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (BaseModel n) M] [IsManifold 𝓘(ℝ, BaseModel n) ∞ M],
    ∃ σ : TwoForm (X := CotangentBundle n M) (CotangentModel n),
      IsSymplectic (CotangentModel n) σ ∧
      BddAbove {a : ℝ | ∃ r > 0, a = Real.pi * r ^ 2 ∧ AdmitsSymplecticBall (n := n) (M := M) σ r} := by
  sorry

end OMA.S_mo_153972
