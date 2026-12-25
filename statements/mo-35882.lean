import Mathlib

/-!
Source: https://mathoverflow.net/questions/35882
Credit: @Kay0k1

Three-strand braid sector: replace the first crossing by the resolved triple crossing aba and retain b. The braid relation becomes conjugation swapping generators. The two substitutions are inverse on solution pairs in every group; no planar closure calculus asserted.
-/

namespace OMA.S_mo_35882

theorem main :
  ∀ (G : Type) [Group G], Nonempty
    ({p : G × G // p.1*p.2*p.1 = p.2*p.1*p.2} ≃
     {p : G × G // p.1*p.2*p.1⁻¹ = p.2⁻¹*p.1*p.2⁻¹}) := by
  sorry

end OMA.S_mo_35882
