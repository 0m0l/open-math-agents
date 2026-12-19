import Mathlib

/-!
https://mathoverflow.net/questions/345872 asks whether Schwartz initial data
alone imply uniqueness for the free Schrödinger equation, without a decay
assumption on the solution at later times. Qiuye Jia points to a
counterexample in Tao's book.

We ask for uniqueness among classical solutions of the forward Cauchy
problem. They are jointly continuous through time zero, differentiable
in time and twice continuously differentiable in space at positive times.
The Laplacian sums the ordinary second derivatives along coordinate lines.
The Schwartz hypothesis applies to the initial datum.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_345872

abbrev E (n : ℕ) := Fin n → ℝ

noncomputable def lap {n} (f : E n → ℂ) (x : E n) : ℂ :=
  ∑ i : Fin n, deriv (deriv (fun s : ℝ => f (Function.update x i s))) (x i)

def Solves {n} (u : ℝ → E n → ℂ) (f : SchwartzMap (E n) ℂ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ x, u 0 x = f x) ∧ ∀ t, 0 < t → ContDiff ℝ 2 (u t) ∧
    ∀ x, HasDerivAt (fun s => u s x) (Complex.I * lap (u t) x) t

theorem main : ∀ (n : ℕ) (_ : 0 < n) (f : SchwartzMap (E n) ℂ)
    (u v : ℝ → E n → ℂ), Solves u f → Solves v f → ∀ t, 0 ≤ t → u t = v t := by
  sorry

end OMA.S_mo_345872
