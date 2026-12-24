import Mathlib
/-!
Source: https://mathoverflow.net/questions/307628
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Local one-dimensional model of the duality. For the length n thickening at a smooth point, coefficients indexed by Fin n represent the quotient by t^n, also the cokernel computing Ext¹ via the two-term free resolution. The coefficient of t^(n-1) in a product is the residue pairing. Prove it represents every linear functional uniquely. The resolution and representation-theoretic equivalence are not formalized.
-/

namespace OMA.S_mo_307628
theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (L : (Fin n → K) →ₗ[K] K),
    ∃! a : Fin n → K, ∀ b : Fin n → K, L b = ∑ i, b i * a i.rev := by
  sorry
end OMA.S_mo_307628
