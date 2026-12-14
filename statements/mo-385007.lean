import Mathlib

/-!
# Holomorphic symplectic embeddings into a projectivized cotangent bundle

Source: https://mathoverflow.net/questions/385007

The specific question asks when a holomorphic symplectic manifold (W, ω) embeds
into ℙT* M for some complex manifold M, with the pullback of dλ equal to ω.
Here λ is a scalar holomorphic contact form on an open neighborhood of the image.
No equivariance is imposed. The criterion is exactness with a global holomorphic
primitive. For every k ≥ 0 the construction uses M = W × ℂ^k × ℂ.
The open subset of ℙT* M where the coefficient on the last factor is nonzero
has a unique representative p + dz for each covector line. Its holomorphic model
is T*(W × ℂ^k) × ℂ, with canonical contact form θ + dz, where θ is the
tautological cotangent form. The same criterion gives an embedding into the
ordinary holomorphic cotangent bundle with its canonical symplectic form.
Necessity is stated for any holomorphic ambient one-form, so applies to any
contact-form neighborhood, including neighborhoods outside the displayed chart.

The scaling-action case in the question follows from this criterion. For a
holomorphic action with pullback t^m ω and m ≠ 0, its generator Z satisfies
ℒ_Z ω = m ω. Cartan's formula and closedness give the primitive m⁻¹ ι_Z ω.

The condition on the two-form is expressed as d(f*λ) = ω, using the commutation
of exterior derivative and pullback. All manifolds are finite dimensional,
Hausdorff, second countable, and without boundary in the main claim.
-/

namespace OMA.S_mo_385007

open scoped Manifold ContDiff Bundle

section Forms

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {F K Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]

abbrev OneForm (I : ModelWithCorners ℂ E H) :=
  (x : X) → TangentSpace I x →L[ℂ] ℂ

abbrev Cotangent (I : ModelWithCorners ℂ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] :=
  Bundle.TotalSpace (E →L[ℂ] ℂ)
    (fun x : X ↦ TangentSpace I x →L[ℂ] Bundle.Trivial X ℂ x)

noncomputable abbrev cotModel (I : ModelWithCorners ℂ E H) := I.prod 𝓘(ℂ, E →L[ℂ] ℂ)

def HolomorphicOne (I : ModelWithCorners ℂ E H) [IsManifold I 1 X] (a : OneForm (X := X) I) : Prop :=
  ContMDiff I (cotModel I) ∞ (fun x ↦ (⟨x, a x⟩ : Cotangent I X))

abbrev Form (I : ModelWithCorners ℂ E H) (r : ℕ) :=
  (x : X) → (TangentSpace I x) [⋀^Fin r]→L[ℂ] ℂ

noncomputable def inChart (I : ModelWithCorners ℂ E H) {r : ℕ}
    (a : Form (X := X) I r) (x : X) (u : E) : E [⋀^Fin r]→L[ℂ] ℂ :=
  let e := extChartAt I x
  (a (e.symm u)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℂ, E) I e.symm (Set.range I) u)

noncomputable def exterior (I : ModelWithCorners ℂ E H) {r : ℕ}
    (a : Form (X := X) I r) : Form (X := X) I (r + 1) :=
  fun x ↦ (extDerivWithin (inChart I a x) (Set.range I) (extChartAt I x x)).compContinuousLinearMap
    (mfderiv I 𝓘(ℂ, E) (extChartAt I x) x)

noncomputable def dOne (I : ModelWithCorners ℂ E H)
    (a : OneForm (X := X) I) : Form (X := X) I 2 :=
  exterior I (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℂ (TangentSpace I x) ℂ (0 : Fin 1) (a x))

def Symplectic (I : ModelWithCorners ℂ E H) (w : Form (X := X) I 2) : Prop :=
  (∀ x, ContDiffOn ℂ ∞ (inChart I w x) (extChartAt I x).target) ∧
  exterior I w = 0 ∧
  ∀ x (v : TangentSpace I x), (∀ u, w x ![v, u] = 0) → v = 0

def Exact (I : ModelWithCorners ℂ E H) [IsManifold I 1 X] (w : Form (X := X) I 2) : Prop :=
  ∃ a : OneForm (X := X) I, HolomorphicOne I a ∧ dOne I a = w

noncomputable def pull (I : ModelWithCorners ℂ E H) (J : ModelWithCorners ℂ F K)
    (f : X → Y) (a : OneForm (X := Y) J) : OneForm (X := X) I :=
  fun x ↦ (a (f x)).comp (mfderiv I J f x)

def Realizes (I : ModelWithCorners ℂ E H) (J : ModelWithCorners ℂ F K)
    (w : Form (X := X) I 2) (a : OneForm (X := Y) J) : Prop :=
  ∃ f : X → Y, ContMDiff I J ∞ f ∧ Topology.IsEmbedding f ∧
    (∀ x, Function.Injective (mfderiv I J f x)) ∧ dOne I (pull I J f a) = w

noncomputable def tautological (I : ModelWithCorners ℂ E H) [IsManifold I 1 X] :
    OneForm (X := Cotangent I X) (cotModel I) :=
  fun p ↦ p.2.comp (mfderiv (cotModel I) I Bundle.TotalSpace.proj p)

/-- The affine part of the projectivized cotangent bundle of X × ℂ in
which the last cotangent coordinate is normalized to one. -/
abbrev ContactChart (I : ModelWithCorners ℂ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] := Cotangent I X × ℂ

noncomputable abbrev contactModel (I : ModelWithCorners ℂ E H) :=
  (cotModel I).prod 𝓘(ℂ, ℂ)

/-- At a line with normalized representative p + dz, the form evaluates
that covector on the projection of the tangent vector to the base X × ℂ. -/
noncomputable def normalizedContact (I : ModelWithCorners ℂ E H) [IsManifold I 1 X] :
    OneForm (X := ContactChart I X) (contactModel I) :=
  fun q ↦
    pull (contactModel I) (cotModel I) (@Prod.fst (Cotangent I X) ℂ) (tautological (X := X) I) q +
    pull (contactModel I) 𝓘(ℂ, ℂ) (@Prod.snd (Cotangent I X) ℂ)
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) q

end Forms

abbrev Space (n : ℕ) := Fin n → ℂ

theorem main :
  ∀ {n : ℕ} {W : Type} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (Space n) W]
    [IsManifold 𝓘(ℂ, Space n) ∞ W] (w : Form (X := W) 𝓘(ℂ, Space n) 2),
    Symplectic 𝓘(ℂ, Space n) w →
    (∀ k : ℕ, let I := (𝓘(ℂ, Space n)).prod 𝓘(ℂ, Space k)
      (Exact 𝓘(ℂ, Space n) w ↔
        Realizes 𝓘(ℂ, Space n) (cotModel I) w
          (tautological (X := W × Space k) I)) ∧
      (Exact 𝓘(ℂ, Space n) w ↔
        Realizes 𝓘(ℂ, Space n) (contactModel I) w
          (normalizedContact (X := W × Space k) I))) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (a : OneForm (X := Y) 𝓘(ℂ, E)), HolomorphicOne 𝓘(ℂ, E) a →
        Realizes 𝓘(ℂ, Space n) 𝓘(ℂ, E) w a → Exact 𝓘(ℂ, Space n) w) := by
  sorry

end OMA.S_mo_385007
