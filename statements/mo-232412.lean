import Mathlib

/-!
# Connectedness of Centralizers in Unitary Groups

Source: https://mathoverflow.net/questions/232412

In the unitary group `U(n) = Matrix.unitaryGroup (Fin n) ℂ`, every element is semisimple
(unitarily diagonalizable). The question asks whether the centralizer of any element `u ∈ U(n)`
in `U(n)` is connected.
-/

namespace OMA.S_mo_232412

theorem main :
    ∀ (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ),
      IsConnected (Subgroup.centralizer ({u} : Set (Matrix.unitaryGroup (Fin n) ℂ)) :
        Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
  sorry

end OMA.S_mo_232412
