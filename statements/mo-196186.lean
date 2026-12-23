import Mathlib

/-!
# Poisson summation for continuous functions with power decay

The question asks whether the twisted Poisson summation formula for a primitive character `χ` extends
to functions with a singularity at `0`, noting that the formula is always stated for continuous `f`
with `|f(t)| + |f̂(t)| ≪ (1 + |t|)^(-1-δ)`. Formalized here: the untwisted formula (`χ` trivial,
`x = 1`) under that decay hypothesis: for a continuous `f : ℝ → ℂ` such that `f` and its Fourier
transform are `O(|t|^(-b))` at infinity for some `b > 1`, `∑ f(n) = ∑ f̂(n)` over `n ∈ ℤ`.

Source: https://mathoverflow.net/questions/196186
-/

namespace OMA.S_mo_196186

open scoped FourierTransform

theorem main : ∀ (f : ℝ → ℂ), Continuous f → ∀ b : ℝ, 1 < b →
    Asymptotics.IsBigO (Filter.cocompact ℝ) f (fun t : ℝ => |t| ^ (-b)) →
    Asymptotics.IsBigO (Filter.cocompact ℝ) (𝓕 f) (fun t : ℝ => |t| ^ (-b)) →
    ∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n := by
  sorry

end OMA.S_mo_196186
