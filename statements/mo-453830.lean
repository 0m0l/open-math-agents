import Mathlib

/-!
# Which functions have all the common universal-existential properties of continuous functions?
Source: https://mathoverflow.net/questions/453830

The proposed characterization by the intermediate value property is false.
There is a real function with that property on all intervals which fails the
universal-existential sentence `fixedPointSentence`, although all continuous
real functions satisfy it. Maximum is a continuous binary auxiliary operation.
The sentence quantifies universally over the two endpoints of a comparison and
existentially over a prospective fixed point. Its remaining operations are
equality and the tested unary function. The function built in the proof even
takes every real value on every open interval and has no fixed point, so the
variant raised in Joel David Hamkins's comment (surjective on every interval)
also fails, though the theorem records only the intermediate value property.
This leaves the question of whether
Conway's particular base-13 function is universal-existential-continuish open.
There are no answers on the source page.
-/

namespace OMA.S_mo_453830

def fixedPointSentence (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, ∃ z : ℝ,
    (max a (f a) = f a ∧ max (f b) b = b) → f z = z

theorem main :
    (∀ g : ℝ → ℝ, Continuous g → fixedPointSentence g) ∧
    ∃ f : ℝ → ℝ,
      (∀ a b : ℝ, a ≤ b → ∀ y ∈ Set.uIcc (f a) (f b),
        ∃ z ∈ Set.Icc a b, f z = y) ∧
      ¬ fixedPointSentence f := by
  sorry

end OMA.S_mo_453830
