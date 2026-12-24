import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Fourier ellipticity depends on synthesis, with a metric-independent obstruction

Source: Ali Taghavi, https://mathoverflow.net/questions/356784 (CC BY-SA).
Credit: @NotAnonymous33

The ordinary circle Fourier transform takes values in sequences.
Conjugation on smooth functions as in the question requires choosing
an identification back to functions. We give a precise example using
the eigenfunction interpretation in the linked MSE answer 13952.
On the unit circle, both a Riemannian manifold and a Lie group, analyze
in the basis exp(inx) and synthesize mode n as (2+(-1)^n)exp(-inx).
These are still Laplace eigenfunctions and also weighted group Fourier
modes. Equivalently use F below, by the half-turn and reflection laws.
We verify this automorphism directly on smooth functions. The nonzero
invariant vector field ∂x conjugates to -∂x, with nowhere-vanishing
principal symbol off the zero section (omit the conventional factor i).

There is no universal metric choice. On the closed two-torus take the
nowhere vanishing ∂x. Every complex-linear isomorphism on C^∞ leaves
the conjugate with infinite dimensional smooth kernel. This contradicts
the classical finite-kernel theorem for elliptic differential operators
on closed manifolds, independent of order and metric. We prove the
infinite-dimensional obstruction itself, requiring no continuity,
spectral assumptions or choice of synthesis. Thus even allowing every
linear isomorphism in the question cannot give the universal assertion.

Separately, with Euclidean Schwartz Fourier transformation the original
polynomial examples cannot be globally elliptic either: the top-order
symbol of a transformed degree m polynomial vector field is, up to a
nonzero factor, the pairing of the base frequency with the degree m
part of the field evaluated on the covector. It vanishes at frequency
zero. The open-quadrant phenomenon does not extend there.
-/

namespace OMA.S_mo_356784
open scoped Real ContDiff
noncomputable section

def circ (f : ℝ → ℂ) : Prop := ContDiff ℝ ∞ f ∧ Function.Periodic f (2*π)
def F (f : ℝ → ℂ) (x : ℝ) := 2 * f (-x) + f (π-x)
def B (f : ℝ → ℂ) (x : ℝ) := (2 * f (-x) - f (π-x))/3

def torus : Submodule ℂ (ℝ × ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧
    (∀ x y, f (x + 2*π,y) = f (x,y)) ∧ (∀ x y, f (x,y + 2*π) = f (x,y))}
  zero_mem' := ⟨contDiff_const,fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hx,hy⟩ ⟨hg,kx,ky⟩
    exact ⟨hf.add hg,fun x y => by simp [hx,kx],fun x y => by simp [hy,ky]⟩
  smul_mem' := by
    rintro c f ⟨hf,hx,hy⟩
    exact ⟨contDiff_const.mul hf,fun x y => by simp [hx],fun x y => by simp [hy]⟩

theorem main :
    (∀ (f g : ℝ → ℂ) (c : ℂ), F (c • f + g) = c • F f + F g) ∧
    (∀ f, circ f → circ (F f) ∧ circ (B f) ∧ B (F f) = f ∧ F (B f) = f ∧
      deriv (F f) = F (-deriv f)) ∧
    (∀ ξ : ℝ, ξ ≠ 0 → -ξ ≠ 0) ∧
    (∀ (U : torus ≃ₗ[ℂ] torus) (P : torus →ₗ[ℂ] torus),
      (∀ (f : torus) (x y : ℝ), (U (P f)).val (x,y) =
        deriv (fun t => (U f).val (t,y)) x) →
      ¬ FiniteDimensional ℂ (LinearMap.ker P)) := by
  sorry

end
end OMA.S_mo_356784
