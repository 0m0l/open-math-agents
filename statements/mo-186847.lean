import Mathlib
/-! # What is the purpose of the definition of metric regularity modulus?
Source: https://mathoverflow.net/questions/186847
The modulus gives arbitrarily sharp local error bounds, but does not by itself
specify a radius, even for continuous bijections on the real line. For a bijection
the two distances to fibers are distances to singletons.
-/
namespace OMA.S_mo_186847

def localConstants {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : X → Set Y) (p : X) (q : Y) : Set ℝ :=
  {k | 0 < k ∧ ∃ r > (0 : ℝ), ∀ x y, dist x p < r → dist y q < r →
    Metric.infEDist x {z | y ∈ F z} ≤ ENNReal.ofReal k * Metric.infEDist y (F x)}

def bijectiveConstants (f g : ℝ → ℝ) : Set ℝ :=
  {k | 0 < k ∧ ∃ r > (0 : ℝ), ∀ x y : ℝ, |x| < r → |y| < r →
    |x - g y| ≤ k * |y - f x|}

theorem main :
    (∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (F : X → Set Y) (p : X) (q : Y),
      (localConstants F p q).Nonempty → ∀ k : ℝ,
      sInf (localConstants F p q) < k → k ∈ localConstants F p q) ∧
    (∀ a : ℝ, a ≠ 0 → sInf (bijectiveConstants (fun x => a*x) (fun y => y/a)) = 1/|a|) ∧
    (∀ r k : ℝ, 0 < r → 1 ≤ k → ∃ f g : ℝ → ℝ,
      Continuous f ∧ Continuous g ∧ Function.LeftInverse f g ∧ Function.RightInverse f g ∧
      f 0 = 0 ∧ sInf (bijectiveConstants f g) = 1 ∧
      ∃ x y : ℝ, |x| < r ∧ |y| < r ∧ k * |y - f x| < |x - g y|) := by sorry
end OMA.S_mo_186847
