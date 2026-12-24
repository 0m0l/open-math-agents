import Mathlib

/-!
Source: https://mathoverflow.net/questions/99717
Credit: @Kay0k1

First blow-up of a rational normal quintic on the affine curve chart. In transverse coordinates a,b,c,d (subtract powers of the first coordinate), the first projective direction chart represents incidence data by five free parameters. No global gluing or higher centers.
-/

namespace OMA.S_mo_99717

theorem main :
  ∀ K : Type, [Field K] →
    Nonempty ((K × K × K × K × K) ≃
      {p : (K × K × K × K × K) × (K × K × K) //
       p.1.2.2.1 = p.1.2.1 * p.2.1 ∧ p.1.2.2.2.1 = p.1.2.1 * p.2.2.1 ∧
       p.1.2.2.2.2 = p.1.2.1 * p.2.2.2}) := by
  sorry

end OMA.S_mo_99717
