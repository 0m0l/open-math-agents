import OMAStatements.S_mo_328145

-- Credit: @bigdegenenergy

namespace OMA.R_mo_328145_R1

open Matrix
open OMA.S_mo_328145 (SpringerFiber IsUnipotent)

/-- The case of two upper unitriangular matrices in dimension two. -/
def H1 : Prop :=
  ∀ (g h : GeneralLinearGroup (Fin 2) ℂ),
    (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1] →
    (h : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1] →
    Nonempty (SpringerFiber 2 h ≃ₜ SpringerFiber 2 g) → IsConj h g

/-- The rest of dimension two, where at least one matrix is not upper unitriangular. -/
def H2 : Prop :=
  ∀ (g h : GeneralLinearGroup (Fin 2) ℂ), IsUnipotent g → IsUnipotent h →
    ((g : Matrix (Fin 2) (Fin 2) ℂ) ≠ !![1, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1] ∨
     (h : Matrix (Fin 2) (Fin 2) ℂ) ≠ !![1, (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1]) →
    Nonempty (SpringerFiber 2 h ≃ₜ SpringerFiber 2 g) → IsConj h g

/-- All dimensions other than two. -/
def H3 : Prop :=
  ∀ (n : ℕ), n ≠ 2 → ∀ (g h : GeneralLinearGroup (Fin n) ℂ),
    IsUnipotent g → IsUnipotent h →
    Nonempty (SpringerFiber n h ≃ₜ SpringerFiber n g) → IsConj h g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_328145.main := by
  classical
  intro twoUpper twoOther other n g h hg hh e
  by_cases hn : n = 2
  · subst n
    by_cases ag : (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1]
    · by_cases ah : (h : Matrix (Fin 2) (Fin 2) ℂ) =
          !![1, (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1; 0, 1]
      · exact twoUpper g h ag ah e
      · exact twoOther g h hg hh (Or.inr ah) e
    · exact twoOther g h hg hh (Or.inl ag) e
  · exact other n hn g h hg hh e

end OMA.R_mo_328145_R1
