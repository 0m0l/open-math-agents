import Mathlib

/-!
# Do Kähler realizations of symplectic manifolds exist?

Source: https://mathoverflow.net/questions/232623
Credit: @bufoproover

Given a smooth symplectic manifold `(S, ω)`, with no analyticity assumption,
does there exist a Kähler or almost-Kähler manifold `K` and a surjective
Poisson submersion `π : K → S`?

The motivating example is the real-part projection from `ℂ^(2n)` to `ℝ^(2n)`.
For indices `1 ≤ j ≤ n`, the complex coordinates are `xⱼ + i yⱼ` and
`pⱼ + i qⱼ`, where `i` denotes the imaginary unit. The target has form
`∑ⱼ dxⱼ ∧ dpⱼ`, and the source has form
`∑ⱼ dxⱼ ∧ dpⱼ + ∑ⱼ dyⱼ ∧ dqⱼ`. The projection is Poisson. This construction
extends by complexification to any finite-dimensional real symplectic
vector space. The question does not require `K` to be a complexification.

Manifolds are finite-dimensional, Hausdorff, second-countable, and without
boundary. There is no connectedness or compactness requirement or prescribed
dimension for `K`. A symplectic form is a smooth, closed, pointwise
nondegenerate real alternating two-form. An almost-Kähler source has a
smooth real-linear tangent endomorphism `J` with `J² = -id` that preserves
its symplectic form `Ω` and satisfies `Ω(v, Jv) > 0` for each nonzero `v`.
In the Kähler alternative, the charts have holomorphic transition maps and
`J` is multiplication by the imaginary unit in those charts. Lean uses
zero-based `Fin` indices for coordinate slots and for arguments of forms.

The map is a smooth submersion and is onto. The Poisson condition uses the
brackets induced by `Ω` and `ω`. Equivalently, for each `x` and each vector
`w` tangent to `S` at `π x`, pulling back `ω(w, ·)` along `dπₓ` and then
inverting contraction with `Ω` gives a vector that maps to `w` under `dπₓ`.
-/

namespace OMA.S_mo_232623

open scoped Manifold ContDiff

abbrev TwoForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace (𝓘(ℝ, E)) x) ℝ (Fin 2)

noncomputable def formInChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (form : TwoForm E M) (x : M) (y : E) :
    ContinuousAlternatingMap ℝ E ℝ (Fin 2) :=
  let e := chartAt E x
  let D : E →L[ℝ] TangentSpace (𝓘(ℝ, E)) (e.symm y) :=
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (e.symm : E → M) y
  (form (e.symm y)).compContinuousLinearMap D

def IsSymplectic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (form : TwoForm E M) : Prop :=
  (∀ x : M,
    ContDiffOn ℝ ∞ (formInChart (E := E) form x) (chartAt E x).target ∧
      ∀ y ∈ (chartAt E x).target, extDeriv (formInChart (E := E) form x) y = 0) ∧
  (∀ (x : M) (v : TangentSpace (𝓘(ℝ, E)) x),
    (∀ w : TangentSpace (𝓘(ℝ, E)) x, form x ![v, w] = 0) → v = 0)

def Compatible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (form : TwoForm E M)
    (J : (x : M) → TangentSpace (𝓘(ℝ, E)) x → TangentSpace (𝓘(ℝ, E)) x) :
    Prop :=
  (∀ x v, J x (J x v) = -v) ∧
  (∀ x v w, form x ![J x v, J x w] = form x ![v, w]) ∧
  (∀ x v, v ≠ 0 → 0 < form x ![v, J x v])

def HasCompatibleAlmostComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (form : TwoForm E M) : Prop :=
  ∃ J : (x : M) → TangentSpace (𝓘(ℝ, E)) x →L[ℝ] TangentSpace (𝓘(ℝ, E)) x,
    ContMDiff (𝓘(ℝ, E)).tangent (𝓘(ℝ, E)).tangent ∞
      (fun p : TangentBundle (𝓘(ℝ, E)) M =>
        (⟨p.proj, J p.proj p.snd⟩ : TangentBundle (𝓘(ℝ, E)) M)) ∧
    Compatible (E := E) form (fun x v => J x v)

abbrev ComplexModel (m : ℕ) := Fin m → ℂ

def HasCompatibleComplex {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (ComplexModel m) M]
    (form : TwoForm (ComplexModel m) M) : Prop :=
  IsManifold (𝓘(ℂ, ComplexModel m)) 1 M ∧
    Compatible (E := ComplexModel m) form
      (fun _ v => show ComplexModel m from Complex.I • (show ComplexModel m from v))

def IsPoissonFor {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    (sourceForm : TwoForm E M) (targetForm : TwoForm F N) (f : M → N) : Prop :=
  ∀ (x : M) (w : TangentSpace (𝓘(ℝ, F)) (f x)),
    let D := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f x
    ∃ v : TangentSpace (𝓘(ℝ, E)) x,
      (∀ z : TangentSpace (𝓘(ℝ, E)) x,
        sourceForm x ![v, z] = targetForm (f x) ![w, D z]) ∧
      D v = w

def HasRealization.{u} {n : ℕ} {S : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
    [IsManifold (𝓡 n) ∞ S]
    (targetForm : TwoForm (EuclideanSpace ℝ (Fin n)) S) : Prop :=
  ∃ (m : ℕ) (K : Type u) (tK : TopologicalSpace K),
    letI : TopologicalSpace K := tK
    ∃ cK : ChartedSpace (ComplexModel m) K,
      letI : ChartedSpace (ComplexModel m) K := cK
      ∃ hK : IsManifold (𝓘(ℝ, ComplexModel m)) ∞ K,
        letI : IsManifold (𝓘(ℝ, ComplexModel m)) ∞ K := hK
        T2Space K ∧ SecondCountableTopology K ∧
          ∃ (sourceForm : TwoForm (ComplexModel m) K) (π : K → S),
            IsSymplectic (E := ComplexModel m) sourceForm ∧
            (HasCompatibleComplex (m := m) sourceForm ∨
              HasCompatibleAlmostComplex (E := ComplexModel m) sourceForm) ∧
            Function.Surjective π ∧
            Manifold.IsSubmersion (𝓘(ℝ, ComplexModel m)) (𝓡 n) ∞ π ∧
            IsPoissonFor (E := ComplexModel m) (F := EuclideanSpace ℝ (Fin n))
              sourceForm targetForm π

theorem main :
    ∀ (n : ℕ) (S : Type*) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S]
      (targetForm : TwoForm (EuclideanSpace ℝ (Fin n)) S),
      IsSymplectic (E := EuclideanSpace ℝ (Fin n)) targetForm →
        HasRealization (n := n) (S := S) targetForm := by
  sorry

end OMA.S_mo_232623
