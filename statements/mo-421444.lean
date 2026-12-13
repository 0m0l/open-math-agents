import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Problem `mo-421444`: Convex optimization over compact sets defined as Aumann set-valued integrals

Source: https://mathoverflow.net/questions/421444

Let `(X, P)` be a probability measure space, `K ⊆ ℝ^d` a nonempty compact convex set, and
`M : X → (ℝ^d →L[ℝ] ℝ^n)` a measurable operator-valued map with `x ↦ ‖M x‖` integrable under `P`.
Consider the set-valued map `F(x) = M(x) K` and its Aumann integral
`A = ∫_X F dP = { ∫_X M(x) (f x) dP(x) | f ∈ L^1(P), f(x) ∈ K a.e. }`.

The question asks for a general framework for minimizing an `L`-smooth convex function `φ : ℝ^n → ℝ`
over `A` with explicit rates of convergence, starting with the linear case `φ(z) = ⟨w, z⟩`.

We establish a complete Frank–Wolfe (Conditional Gradient) framework in three parts:
1. **Geometry of `A`**: `A` is nonempty, convex, and bounded with explicit diameter bound
   `D = 2 R ∫_X ‖M x‖ dP(x)` whenever `K ⊆ closedBall 0 R`.
2. **Exact Linear Minimization Oracle (LMO) duality**: For every `w ∈ ℝ^n`,
   `inf_{z ∈ A} ⟨w, z⟩ = ∫_X (inf_{y ∈ K} ⟨w, M(x) y⟩) dP(x)`,
   and for every `ε > 0` an explicit measurable finite-range selection `f : X → K` produces
   `s = ∫_X M(x) (f x) dP(x) ∈ A` attaining the infimum within `ε`.
3. **Frank–Wolfe convergence rates**:
   - Unconditionally, for any `δ > 0`, measurable finite-net Aumann LMO selections yield a
     feasible Frank–Wolfe sequence `z_{k+1} = (1 - γ_k) z_k + γ_k s_k` (`γ_k = 2/(k+2)`) in `A`
     satisfying `φ(z_k) - φ(z*) ≤ (2 L D^2 + δ) / (k + 2)` for all `k ≥ 1` and `z* ∈ A`.
   - Whenever an exact LMO sequence `s_k ∈ argmin_{z ∈ A} ⟨∇φ(z_k), z⟩` is used, the sharp rate
     `φ(z_k) - φ(z*) ≤ 2 L D^2 / (k + 2)` holds for all `k ≥ 1` and `z* ∈ A`.
-/

open MeasureTheory Set

namespace OMA.S_mo_421444

/-- The Aumann integral `∫_X M(x) K dP(x)` of the set-valued map `x ↦ M(x) K`. -/
def aumannIntegral {X : Type*} [MeasurableSpace X] (P : Measure X) {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ f : X → EuclideanSpace ℝ (Fin d),
    AEStronglyMeasurable f P ∧ (∀ᵐ x ∂P, f x ∈ K) ∧ z = ∫ x, M x (f x) ∂P}

/-- Main theorem answering `mo-421444`:
1. Convexity, nonemptiness, and diameter bound of the Aumann integral `A = ∫_X M(x) K dP(x)`.
2. Exact linear minimization duality `inf_{z ∈ A} ⟨w, z⟩ = ∫_X inf_{y ∈ K} ⟨w, M(x) y⟩ dP(x)`
   with constructive measurable `ε`-optimal selections.
3. Frank–Wolfe optimization framework for any `L`-smooth convex `φ` over `A`, giving both
   unconditional constructive `O(1/k)` convergence via measurable `ε_k`-LMO selections and the
   sharp `2 L D^2 / (k + 2)` rate for exact LMO steps. -/
theorem main :
    ∀ {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
      {d n : ℕ}
      (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (K : Set (EuclideanSpace ℝ (Fin d))),
      StronglyMeasurable M →
      Integrable (fun x => ‖M x‖) P →
      K.Nonempty →
      IsCompact K →
      Convex ℝ K →
      ((aumannIntegral P M K).Nonempty ∧
       Convex ℝ (aumannIntegral P M K) ∧
       (∀ R : ℝ, 0 ≤ R → (∀ y ∈ K, ‖y‖ ≤ R) →
         ∀ z₁ ∈ aumannIntegral P M K, ∀ z₂ ∈ aumannIntegral P M K,
           ‖z₁ - z₂‖ ≤ 2 * R * ∫ x, ‖M x‖ ∂P)) ∧
      (∀ w : EuclideanSpace ℝ (Fin n),
        Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P ∧
        sInf ((fun z => inner ℝ w z) '' aumannIntegral P M K) =
          ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ f : X → EuclideanSpace ℝ (Fin d),
            StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
            (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K ∧
            inner ℝ w (∫ x, M x (f x) ∂P) ≤
              (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε)) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
         (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
         (L : NNReal) (R : ℝ),
        0 ≤ R →
        (∀ y ∈ K, ‖y‖ ≤ R) →
        ConvexOn ℝ Set.univ φ →
        (∀ x, HasGradientAt φ (g x) x) →
        LipschitzWith L g →
        let D : ℝ := 2 * R * ∫ x, ‖M x‖ ∂P
        (∀ δ : ℝ, 0 < δ →
          ∃ (z s : ℕ → EuclideanSpace ℝ (Fin n)),
            (∀ k, z k ∈ aumannIntegral P M K) ∧
            (∀ k, ∃ f : X → EuclideanSpace ℝ (Fin d),
              StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧ s k = ∫ x, M x (f x) ∂P) ∧
            (∀ k, z (k + 1) =
              (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k) ∧
            (∀ k, 1 ≤ k → ∀ zStar ∈ aumannIntegral P M K,
              φ (z k) - φ zStar ≤ (2 * (L : ℝ) * D ^ 2 + δ) / ((k : ℝ) + 2))) ∧
        (∀ (z s : ℕ → EuclideanSpace ℝ (Fin n)),
          z 0 ∈ aumannIntegral P M K →
          (∀ k, s k ∈ aumannIntegral P M K) →
          (∀ k, ∀ z' ∈ aumannIntegral P M K,
            inner ℝ (g (z k)) (s k) ≤ inner ℝ (g (z k)) z') →
          (∀ k, z (k + 1) =
            (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k) →
          (∀ k, z k ∈ aumannIntegral P M K) ∧
          (∀ k, 1 ≤ k → ∀ zStar ∈ aumannIntegral P M K,
            φ (z k) - φ zStar ≤ (2 * (L : ℝ) * D ^ 2) / ((k : ℝ) + 2)))) := by
  sorry

end OMA.S_mo_421444
