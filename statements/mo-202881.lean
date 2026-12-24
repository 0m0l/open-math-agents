import Mathlib

/-!
Source: https://mathoverflow.net/questions/202881
Credit: @Kay0k1

Classification of the invertible twist defect sector for the split two-idempotent algebra over a field: every algebra automorphism is identity or exchange. This treats algebra automorphisms, not all defects or full TQFTs.
-/

namespace OMA.S_mo_202881

theorem main :
  ∀ (K : Type) [Field K] (e : (K × K) ≃ₐ[K] (K × K)),
    (∀ x, e x = x) ∨ (∀ x, e x = Prod.swap x) := by
  sorry

end OMA.S_mo_202881
