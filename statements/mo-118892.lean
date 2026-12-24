import Mathlib
/-!
Source: https://mathoverflow.net/questions/118892
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Descent of the transfer identity for a finite split central factor. Lift the stable orbital integral and every weighted ordinary orbital integral to a product with the same finite nonempty central fibre. Prove equivalence of the two identities by summing and cancelling the fibre volume. This isolates the split counting-measure case only. It does not construct a simply connected cover or reverse endoscopy.
-/

namespace OMA.S_mo_118892
theorem main :
    ∀ (Z I : Type) [Fintype Z] [Nonempty Z] [Fintype I]
      (S : ℂ) (Δ O : I → ℂ),
    ((∑ _z : Z, S) = ∑ i, Δ i * ∑ _z : Z, O i) ↔
      S = ∑ i, Δ i * O i := by
  sorry
end OMA.S_mo_118892
