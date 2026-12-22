import Mathlib

/-!
# Sensitivity of terminal positivity to a diffusion coefficient
Source: https://mathoverflow.net/questions/417861
Credit: @seionwon

Use the Gaussian Euler scheme in the source to specify the law of the
bounded uniformly elliptic Lipschitz diffusion, by its one-time limits.
An opposite-half-line estimate gives an exponentially small sensitivity
from any fixed starting point away from zero, and a square-root bound
for a bounded starting density. The grid bound is uniform in its size.
-/
namespace OMA.S_mo_417861
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

abbrev Coeff := ℝ → ℝ → ℝ
abbrev Surface := ℝ → ℝ → ℝ

def regular (T M : ℝ) (a : Coeff) : Prop :=
  Continuous (Function.uncurry a) ∧
  ∀ t ∈ Icc 0 T, (∀ z, 1 ≤ a t z ∧ a t z ≤ M) ∧
    ∀ x y, |a t x-a t y| ≤ M*|x-y|

def close (T L : ℝ) (a b : Coeff) : Prop :=
  ∀ t ∈ Icc 0 T, (∀ z, |a t z-b t z| ≤ L) ∧
    ∀ x y, |(a t x-b t x)-(a t y-b t y)| ≤ L*|x-y|

def backward (a : Coeff) (h : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => if 0 < x then 1 else 0
  | k+1, j, x => ∫ y, backward a h k (j+1) y
      ∂gaussianReal x (h*(a ((j:ℝ)*h) x)^2).toNNReal

def grid (a : Coeff) (N : ℕ) (t x : ℝ) :=
  backward a (t/(N+1:ℝ)) (N+1) 0 x

def law (T : ℝ) (a : Coeff) (p : Surface) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ x, Tendsto (fun N => grid a N t x) atTop (𝓝 (p t x))

def bounds (T C c L : ℝ) (p q : Surface) : Prop :=
  ∀ t ∈ Ioc 0 T,
    (∀ x, |p t x-q t x| ≤ C*L*Real.exp (-(c/t)*x^2)) ∧
    ∀ H : ℝ, 0 ≤ H → ∀ h : ℝ → ℝ, Integrable h → (∀ᵐ x ∂volume, |h x| ≤ H) →
      |∫ x, h x*(p t x-q t x)| ≤ C*L*H*Real.sqrt t

theorem main : ∀ T M : ℝ, 0 < T → 1 ≤ M → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ a b : Coeff, regular T M a → regular T M b → ∀ L : ℝ, 0 ≤ L → close T L a b →
    ∃ p q : Surface, law T a p ∧ law T b q ∧
      (∀ N, bounds T C c L (grid a N) (grid b N)) ∧ bounds T C c L p q := by
  sorry
end
end OMA.S_mo_417861
