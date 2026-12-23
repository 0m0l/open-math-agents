import Mathlib

/-!
# Dependence of a flow on the field at fixed finite regularity

Source: https://mathoverflow.net/questions/381910 (Thibaut Mazuir)
Credit: @asieke

For finite k ≥ 1 the general guarantee into C^k is continuity. In
particular the answer to the C^(k−1) question is affirmative in general
only when k = 1. One must distinguish differentiating a trajectory from
differentiating the whole map in the norm which controls k derivatives.

Here is the positive assertion in ambient coordinates. The Banach
parameter space V can itself be the C^k space of vector fields. For a
smooth compact manifold embedded in Euclidean space, extend a tangent
field by composing its ambient components with a smooth tubular
retraction, cutting off within the tube. This is a bounded linear
extension into compactly supported C^k fields with fixed compact support.
Its joint evaluation is C^k (the parameter occurs linearly, and spatial
derivatives through k are continuous in the sup norm). Such fields are
complete, and the ambient flow restricts to the given flow by uniqueness.
Uniform convergence of spatial derivatives on the embedded manifold
implies the C^k conclusion in any finite collection of relatively compact
coordinate charts by the chain rule. The theorem also permits nonlinear
parameters and arbitrary Banach state spaces.

The negative assertion uses the compact flat two-torus with both periods
2π. Fields of the form (a,u(x)) have lifted flow
(x + at, y + rise(a,u,t,x)). We verify the flow equations. The kth
derivative at zero of the vertical time-one displacement is a bounded
linear observation in the displacement chart. Even this scalar map has
no additive first-order approximation at zero. It also has no uniform
modulus of continuity on any neighborhood of zero. The size condition
is exactly the maximum C^k norm on these fields. All witnesses may be
taken smooth.
-/

namespace OMA.S_mo_381910

open Set Real

def Flow {V E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : V × E → E) (g : ℝ → V × E → E) : Prop :=
  (∀ z, g 0 z = z.2) ∧
  (∀ t s z, g (s+t) z = g s (z.1,g t z)) ∧
  ∀ z t, HasDerivAt (fun s => g s z) (b (z.1,g t z)) t

noncomputable def rise (a : ℝ) (u : ℝ → ℝ) (t x : ℝ) := ∫ s in (0:ℝ)..t, u (x+a*s)

noncomputable def observe (k : ℕ) (a : ℝ) (u : ℝ → ℝ) :=
  iteratedDeriv k (rise a u 1) 0

def Small (k : ℕ) (r a : ℝ) (u : ℝ → ℝ) : Prop :=
  |a| ≤ r ∧ Function.Periodic u (2*π) ∧ ContDiff ℝ ⊤ u ∧
    ∀ j ≤ k, ∀ x, |iteratedDeriv j u x| ≤ r

def FirstOrder (k : ℕ) : Prop :=
  ∃ L : ℝ → (ℝ → ℝ) → ℝ, (∀ a u, L a u = L a 0 + L 0 u) ∧
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) δ, ∀ a u, Small k r a u →
      |observe k a u - L a u| ≤ ε*r

theorem main :
    ∀ k : ℕ, 1 ≤ k →
    (∀ (V E : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (b : V × E → E) (g : ℝ → V × E → E), ContDiff ℝ k b → Flow b g →
      ∀ t : ℝ, ContDiff ℝ k (g t) ∧
        ∀ (K : Set E), IsCompact K → ∀ p : V, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
          ∀ q : V, ‖q-p‖ < δ → ∀ j ≤ k, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ j (fun y => g t (q,y)) x -
              iteratedFDeriv ℝ j (fun y => g t (p,y)) x‖ < ε) ∧
    (∀ (a : ℝ) (u : ℝ → ℝ), Continuous u → Function.Periodic u (2*π) →
      Flow (fun z : Unit × (ℝ × ℝ) => (a,u z.2.1))
        (fun t z => (z.2.1+a*t,z.2.2+rise a u t z.2.1)) ∧
      ∀ t, Function.Periodic (rise a u t) (2*π)) ∧
    (∀ r > (0:ℝ), ∀ δ > (0:ℝ), ∃ a ∈ Ioo (0:ℝ) δ, ∃ u,
      Small k r a u ∧ |observe k a u - observe k 0 u| ≥ r) ∧
    ¬ FirstOrder k := by
  sorry

end OMA.S_mo_381910
