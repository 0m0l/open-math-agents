import Mathlib

/-!
Source: https://mathoverflow.net/questions/134460
Credit: @Kay0k1

Nodal normalization model with finite point torsion. Given the normalization cohomology dimensions and evaluation rank, derive the exact point length from n, genus sum, component and node counts. The normalization sequence is input, not constructed.
-/

namespace OMA.S_mo_134460

theorem main :
  ∀ (components nodes genera points rank h0 h1 : ℕ) (n : ℤ),
    h0 + rank = components + points → h1 + rank = nodes + genera →
    ((h0 : ℤ) - h1 = n ↔ (points : ℤ) = n + nodes + genera - components) := by
  sorry

end OMA.S_mo_134460
