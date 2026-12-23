import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Writing a Taylor series with covariant derivatives (connections)?

Source: https://mathoverflow.net/questions/401387
Credit: @TeranUpchurch

A connection on a vector bundle `E → M` is a map `d_E : Ω^0(E) → Ω^1(E)` extending uniquely to
`d_E : Ω^p(E) → Ω^{p+1}(E)` via the graded Leibniz rule
`d_E (ω ⊗ s) = dω ⊗ s + (-1)^p ω ∧ d_E s`, with curvature `d_E ∘ d_E`.
The question asks whether one can write a Taylor series (or analogous expansion) using `d_E`
so that, in particular, `d_E ∘ d_E` captures the curved part of the second-order terms.

Reading choices:
* Since Taylor expansion of a section is local around a basepoint `x`, we work in a local chart
  and local trivialization of `E → M`, modeled on a real normed space `X` (base) and a real
  Banach space `F` (fiber), where every smooth connection is given by a smooth connection `1`-form
  `A : X → X →L[ℝ] (F →L[ℝ] F)` via `∇_v s(x) = D_x s(v) + A(x)(v)(s(x))`, and `p`-forms use
  Mathlib's `extDeriv` on `X → X [⋀^Fin p]→L[ℝ] F`.
* We state the complete answer in three linked parts for every smooth connection `A`:
  1. The exterior covariant derivative `extCovDeriv A` satisfies the graded Leibniz rule `(*)`
     in every degree `p`.
  2. Curvature `d_E ∘ d_E` is `C^∞`-linear (tensorial) and equals the commutator
     `∇_u (∇_v s) - ∇_v (∇_u s)`, splitting the second covariant derivative into its symmetric
     radial Taylor part and its antisymmetric curved part `(1/2) (d_E ∘ d_E)(s)`.
  3. Along every ray `t ↦ x + t • v`, there is a unique (invertible) backward parallel transport
     `P x v t : F →L[ℝ] F` solving `P' t = P t ∘ A (x + t • v) v`, `P 0 = id`, yielding:
     - the all-order covariant Taylor formula with integral remainder for `P x v 1 (s (x + v))`
       in terms of the iterated covariant derivatives `∇_v^k s(x)`, and
     - the second-order Taylor expansion along broken parallelogram paths
       `x → x + ε u → x + ε u + ε v`, showing that the difference between the two opposite
       parallelogram paths has exact `ε^2`-coefficient `(d_E ∘ d_E)(s)(x)(u, v)` (and the
       difference against the straight diagonal has exact `ε^2`-coefficient
       `(1/2) (d_E ∘ d_E)(s)(x)(u, v)`).
-/

namespace OMA.S_mo_401387

open Filter
open scoped ContDiff Topology

/-- A connection `1`-form in a local trivialization `X × F`. -/
abbrev ConnForm (X F : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  X → X →L[ℝ] (F →L[ℝ] F)

/-- Directional covariant derivative `∇_v s(x) = D_x s(v) + A(x)(v)(s(x))`. -/
noncomputable def covDeriv {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ConnForm X F) (v : X) (s : X → F) (x : X) : F :=
  fderiv ℝ s x v + A x v (s x)

/-- Iterated directional covariant derivative `∇_v^k s`. -/
noncomputable def iterCovDeriv {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ConnForm X F) (v : X) : ℕ → (X → F) → (X → F)
  | 0, s => s
  | k + 1, s => covDeriv A v (iterCovDeriv A v k s)

/-- View a section `s : X → F` as an `F`-valued `0`-form. -/
def asZeroForm {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : X → F) (x : X) : X [⋀^Fin 0]→L[ℝ] F :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ X (Fin 0) (s x)

/-- Tensor product `ω ⊗ s` of a scalar `p`-form `ω` with a section `s`. -/
def tensorSection {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}
    (α : X → X [⋀^Fin p]→L[ℝ] ℝ) (s : X → F) (x : X) : X [⋀^Fin p]→L[ℝ] F :=
  (α x).smulRight (s x)

/-- Wedge action `A ∧ η` of an `End(F)`-valued `1`-form `A` on an `F`-valued `p`-form `η`:
`(A ∧ η)(x)(v_0, ..., v_p) = ∑ i, (-1)^i A(x)(v_i)(η(x)(v_0, ..., v̂_i, ..., v_p))`. -/
noncomputable def wedgeEnd {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}
    (A : ConnForm X F) (η : X → X [⋀^Fin p]→L[ℝ] F) (x : X) : X [⋀^Fin (p + 1)]→L[ℝ] F :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousLinearMap.compContinuousAlternatingMapCLM (𝕜 := ℝ) (E := X) (F := F) (G := F)
        (ι := Fin p)).flip (η x)).comp (A x))

/-- Exterior covariant derivative `d_E : Ω^p(X, F) → Ω^{p+1}(X, F)` given by `d_E η = dη + A ∧ η`. -/
noncomputable def extCovDeriv {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}
    (A : ConnForm X F) (η : X → X [⋀^Fin p]→L[ℝ] F) (x : X) : X [⋀^Fin (p + 1)]→L[ℝ] F :=
  extDeriv η x + wedgeEnd A η x

/-- Wedge product `ω ∧ β` of a scalar `p`-form `ω` with an `F`-valued `1`-form `β`:
`(ω ∧ β)(x)(v_0, ..., v_p) = ∑ i, (-1)^{p - i} ω(x)(v_0, ..., v̂_i, ..., v_p) • β(x)(v_i)`. -/
noncomputable def wedgeScalarOneForm {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}
    (α : X → X [⋀^Fin p]→L[ℝ] ℝ) (β : X → X [⋀^Fin 1]→L[ℝ] F) (x : X) :
    X [⋀^Fin (p + 1)]→L[ℝ] F :=
  ((-1 : ℝ) ^ p) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((((ContinuousLinearMap.compContinuousAlternatingMapCLM (𝕜 := ℝ) (E := X) (F := ℝ) (G := F)
        (ι := Fin p)).flip (α x)).comp
      (ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ))).comp
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := F)
        (0 : Fin 1)).symm (β x)))

/-- Backward parallel transport along `t ↦ x + t • v`: `Q t : F →L[ℝ] F` transports vectors from
the fiber over `x + t • v` back to the fiber over `x`, satisfying `Q 0 = id` and
`Q'(t) = Q(t) ∘ A(x + t • v)(v)` so that `(d/dt)(Q(t)(s(x + t • v))) = Q(t)(∇_v s(x + t • v))`. -/
def IsParallelTransport {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ConnForm X F) (x v : X) (Q : ℝ → (F →L[ℝ] F)) : Prop :=
  Q 0 = ContinuousLinearMap.id ℝ F ∧
    ∀ t : ℝ, HasDerivAt Q ((Q t).comp (A (x + t • v) v)) t

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (A : ConnForm X F), ContDiff ℝ ∞ A →
      (∀ (p : ℕ) (α : X → X [⋀^Fin p]→L[ℝ] ℝ) (s : X → F) (x : X),
        DifferentiableAt ℝ α x → DifferentiableAt ℝ s x →
        extCovDeriv A (tensorSection α s) x =
          tensorSection (extDeriv α) s x +
            ((-1 : ℝ) ^ p) • wedgeScalarOneForm α (extCovDeriv A (asZeroForm s)) x) ∧
      (∀ (f : X → ℝ) (s : X → F) (x : X), ContDiff ℝ ∞ f → ContDiff ℝ ∞ s →
        extCovDeriv A (extCovDeriv A (asZeroForm (fun y => f y • s y))) x =
          f x • extCovDeriv A (extCovDeriv A (asZeroForm s)) x) ∧
      (∀ (s : X → F) (x u v : X), ContDiff ℝ ∞ s →
        extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v] =
          covDeriv A u (covDeriv A v s) x - covDeriv A v (covDeriv A u s) x ∧
        covDeriv A u (covDeriv A v s) x =
          (2 : ℝ)⁻¹ •
              (iterCovDeriv A (u + v) 2 s x - iterCovDeriv A u 2 s x - iterCovDeriv A v 2 s x) +
            (2 : ℝ)⁻¹ • extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v]) ∧
      ∃ P : X → X → ℝ → (F →L[ℝ] F),
        (∀ x v : X,
          IsParallelTransport A x v (P x v) ∧
          (∀ Q : ℝ → (F →L[ℝ] F), IsParallelTransport A x v Q → Q = P x v) ∧
          (∀ t : ℝ, ∃ e : F ≃L[ℝ] F, e.toContinuousLinearMap = P x v t)) ∧
        (∀ (s : X → F) (x v : X) (n : ℕ), ContDiff ℝ ∞ s →
          P x v 1 (s (x + v)) =
            (∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ • iterCovDeriv A v k s x) +
              (Nat.factorial n : ℝ)⁻¹ •
                ∫ t in (0 : ℝ)..1,
                  (1 - t) ^ n • P x v t (iterCovDeriv A v (n + 1) s (x + t • v))) ∧
        (∀ (s : X → F) (x u v : X), ContDiff ℝ ∞ s →
          Tendsto
            (fun ε : ℝ =>
              ε⁻¹ ^ 2 •
                (P x (ε • u) 1 (P (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
                  s x - ε • (covDeriv A u s x + covDeriv A v s x)))
            (𝓝[≠] 0)
            (𝓝 ((2 : ℝ)⁻¹ • iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
              (2 : ℝ)⁻¹ • iterCovDeriv A v 2 s x)) ∧
          Tendsto
            (fun ε : ℝ =>
              ε⁻¹ ^ 2 •
                (P x (ε • u) 1 (P (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
                  P x (ε • v) 1 (P (x + ε • v) (ε • u) 1 (s (x + ε • u + ε • v)))))
            (𝓝[≠] 0)
            (𝓝 (extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v])) ∧
          Tendsto
            (fun ε : ℝ =>
              ε⁻¹ ^ 2 •
                (P x (ε • u) 1 (P (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
                  P x (ε • (u + v)) 1 (s (x + ε • u + ε • v))))
            (𝓝[≠] 0)
            (𝓝 ((2 : ℝ)⁻¹ • extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v]))) := by
  sorry

end OMA.S_mo_401387
