import Mathlib
/-!
Source: https://mathoverflow.net/questions/462696
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Poincaré construction for a scalar automorphy factor on any domain, including Hermitian domains. Assume a coset reindexing equivalence, the transformed summand law and pointwise summability. The sum transforms with the prescribed weight and is nonzero under a strict tail bound at one point. No convergence or cuspidality theorem is claimed.
-/

namespace OMA.S_mo_462696
theorem main :
    ∀ (X G I : Type) (act : G → X → X) (J : G → X → ℂ)
      (σ : G → I ≃ I) (a : I → X → ℂ) (x₀ : X) (i₀ : I),
    (∀ x, Summable (fun i => a i x)) →
    (∀ g x i, a i (act g x) = J g x * a (σ g i) x) →
    ‖(∑' i, a i x₀) - a i₀ x₀‖ < ‖a i₀ x₀‖ →
    let P := fun x => ∑' i, a i x
    (∀ g x, P (act g x) = J g x * P x) ∧ P x₀ ≠ 0 := by
  sorry
end OMA.S_mo_462696
