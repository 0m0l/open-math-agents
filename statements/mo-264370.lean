import Mathlib

/-!
# The orthogonal groups of `I` and of the split form `[[0, I], [I, 0]]` are conjugate

Source: https://mathoverflow.net/questions/264370, the answer and the comments on it. The asker
found two definitions of orthosymplectic supergroups; on the orthogonal side one uses the
identity form and the other the split form `[[0, I_m], [I_m, 0]]`. The answer says that both are
standard and that the choice of non-degenerate bilinear form "doesn't matter", and its comment
adds that the coordinate rings as written differ but "it doesn't matter".

Stated here, for the even orthogonal part over `ℂ` and every `m`: with `J` the split form on
`ℂ^(m+m)`, there is an invertible complex matrix `P` with `Pᵀ J P = 1` (the two forms are
congruent), and conjugation by `P` carries the orthogonal group of `J` onto the orthogonal group
of the identity form: `gᵀ J g = J` exactly when `(P⁻¹ g P)ᵀ (P⁻¹ g P) = 1`.

Credit: @yhay81

Not stated here: the odd variant `diag(J, 1)`, the symplectic and odd (super) parts of the
orthosymplectic supergroups, and the comparison of their coordinate superalgebras.
-/

namespace OMA.S_mo_264370

open Matrix

/-- The split symmetric form `[[0, I_m], [I_m, 0]]` on `ℂ^(m+m)`. -/
def splitForm (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := fromBlocks 0 1 1 0

theorem main :
    ∀ m : ℕ, ∃ P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ,
      IsUnit P ∧ Pᵀ * splitForm m * P = 1 ∧
      ∀ g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ,
        gᵀ * splitForm m * g = splitForm m ↔ (P⁻¹ * g * P)ᵀ * (P⁻¹ * g * P) = 1 := by
  sorry

end OMA.S_mo_264370
