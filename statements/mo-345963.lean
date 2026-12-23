import Mathlib

/-!
# The Möbius function as eigenvalues
Source: https://mathoverflow.net/questions/345963

The question asks if the signed iterated logarithms of eigenvalues of the specified
coprimality matrix converge to the real parts of the Möbius terms as the number of
exponentials and logarithms tends to infinity. The conjectured convergence fails for
matrix size two and s = -2. No selection of an eigenvalue at each height can give
the first predicted limit, 1, so this counterexample is independent of ordering.
The mechanism: at s = -2 the second row's base value Re(2^(-s)) = 4 exceeds the first row's
value 1, so the tower in the second row dominates every eigenvalue. The post states the
claim for every complex s; its numerical examples use s = 1 and s = 1/2 + i.
The matrix uses the positive row and column indices corresponding to Fin N.
The post has no answer. The later suggestion about Fourier transforms is separate
from the proposed eigenvalue convergence.
-/

namespace OMA.S_mo_345963

open Filter
open scoped Topology

noncomputable def coprimeMatrix (N m : ℕ) (s : ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    if Nat.Coprime (i.val + 1) (j.val + 1) then
      (Real.exp^[m]) (1 / ((i.val + 1 : ℕ) : ℂ) ^ s).re
    else 0

theorem main :
    ¬ ∃ eigenvalue : ℕ → ℝ,
      (∀ m, Module.End.HasEigenvalue ((coprimeMatrix 2 m (-2)).toLin') (eigenvalue m)) ∧
      Tendsto (fun m => Real.sign (eigenvalue m) *
        (Real.log^[m]) |eigenvalue m|) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_345963
