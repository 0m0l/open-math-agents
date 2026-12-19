import Mathlib

/-!
# Rotation set vs existence of rotation number
Source: https://mathoverflow.net/questions/373717
I was told that, when $\rho(F)$ is an interval, there are points where the limit $\rho\left(F,x\right)=\lim_{n\to\infty}\frac{1}{n}\left(F^{n}(x)-x\right)$ don't exist. How can I show it?
The separate request for a simple example is omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
The circle is ℝ/ℤ. The source distinguishes an interval from a singleton, so its interval case has positive length.
-/
namespace OMA.S_mo_373717

noncomputable def displacement (F : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ((F^[n]) x - x) / (n : ℝ)

theorem main :
    ∀ (f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))) (F : ℝ → ℝ),
    Continuous F →
    (∀ x : ℝ, (↑(F x) : AddCircle (1 : ℝ)) = f (↑x : AddCircle (1 : ℝ))) →
    (∀ x : ℝ, F (x + 1) = F x + 1) →
    (∃ a b : ℝ, a < b ∧
      closure (Set.range (fun x : ℝ => Filter.limsup (displacement F x) Filter.atTop)) =
        Set.Icc a b) →
    ∃ x : ℝ, ¬ ∃ r : ℝ, Filter.Tendsto (displacement F x) Filter.atTop (nhds r) := by
  sorry

end OMA.S_mo_373717
