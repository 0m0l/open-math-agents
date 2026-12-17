import Mathlib

/-!
# Questions about dense injective curves in the plane

Source: https://mathoverflow.net/questions/485305
Credit: ＠StanislavHronek94
Problem by Daniel Asimov (MathOverflow; CC BY-SA 4.0).

The question: *Fix a choice of r ∈ {0, 1, ..., ∞, } and consider Cr functions f : ℝ → ℝ2 that
are both injective and dense. ... call such functions "COD" functions. Suppose f, g : ℝ → ℝ2
are each COD. Questions: • Are the image complements, im(f)c = ℝ2 - f(ℝ) and
im(g)c = ℝ2 - g(ℝ), necessarily homeomorphic? ... The answers may of course depend on the degree
r of differentiability.* This file states the affirmative answer to the first question for
`r = 0`.

Conventions: ℝ² is `EuclideanSpace ℝ (Fin 2)`. *Dense* means dense image (`DenseRange f`).
Only the first of the three questions is stated (the second and third are asked only *if so*).
The source fixes one `r` and says the answer may depend on it; this file is the case `r = 0`,
where `C⁰` means continuous. That case is the strongest one: every `Cʳ` COD function is `C⁰`, so a
yes for `r = 0` gives a yes for every `r`. A no for `r = 0` says nothing about `r ≥ 1`, which
would be a separate statement. *Homeomorphic* means there is a homeomorphism between the two
complements with the subspace topologies (`(Set.range f)ᶜ ≃ₜ (Set.range g)ᶜ`).
-/

namespace OMA.S_mo_485305

theorem main : ∀ f g : ℝ → EuclideanSpace ℝ (Fin 2),
    Continuous f → Function.Injective f → DenseRange f →
    Continuous g → Function.Injective g → DenseRange g →
    Nonempty (↥(Set.range f)ᶜ ≃ₜ ↥(Set.range g)ᶜ) := by
  sorry

end OMA.S_mo_485305
