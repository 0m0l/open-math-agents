import Mathlib

/-!
Source: https://mathoverflow.net/questions/248759
Credit: @Kay0k1

Central involution only: for minus identity on 24 real dimensions, twelve rotation planes have odd weights. The Pontryagin weight sum vanishes modulo four, hence its half vanishes modulo two. Arithmetic of the cyclic restriction formula only, not global Co0 cohomology.
-/

namespace OMA.S_mo_248759

theorem main :
  ∀ w : Fin 12 → ℤ, (∀ i, w i % 2 = 1) →
    (∑ i, (w i)^2) % 4 = 0 ∧ ((∑ i, (w i)^2) / 2) % 2 = 0 := by
  sorry

end OMA.S_mo_248759
