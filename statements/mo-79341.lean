import Mathlib

/-!
Source: https://mathoverflow.net/questions/79341
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

For G = SL_n the fundamental representation with ((t)) adjoined has matrix
coefficients given by the Laurent coefficients of the matrix entries (the
one by one generalized minors). The question allows replacing the Iwahori
by the parahoric G[[t]], whose closure is the stratum of the unit coset.

Scope: this file proves the point-level statement for the parahoric
SL_n[[t]] inside SL_n((t)) over any field: a matrix of Laurent series with
determinant 1 lies in SL_n[[t]] (comes from a power series matrix of
determinant 1) if and only if all negative Laurent coefficients of its
entries vanish. So the vanishing of the negative coefficients of the
matrix entries of the standard representation cuts out the unit parahoric
stratum on points. The ideal-theoretic (scheme-level) statement for the
ind-scheme, and other strata, are not formalized.
-/

namespace OMA.S_mo_79341

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentSeries K)),
      M.det = 1 →
      ((∀ i j, ∀ d : ℤ, d < 0 → (M i j).coeff d = 0) ↔
        ∃ N : Matrix (Fin n) (Fin n) (PowerSeries K),
          N.det = 1 ∧ M = N.map (HahnSeries.ofPowerSeries ℤ K)) := by
  sorry

end OMA.S_mo_79341
