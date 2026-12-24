import OMAStatements.S_mo_499248
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_499248

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499248.main) := by
  intro h
  letI : Nontrivial (GlobalSectionsO_neg1 ℚ) := h ℚ inferInstance
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (GlobalSectionsO_neg1 ℚ)
  have zeroPair (s : GlobalSectionsO_neg1 ℚ) :
      s.val = (0, 0) := by
    apply Prod.ext
    · apply Polynomial.ext
      intro i
      have hi : ¬ (i : ℤ) ≤ -1 := by omega
      simpa [hi] using s.property (i : ℤ)
    · apply Polynomial.ext
      intro i
      have hi : ¬ 0 ≤ (-1 - (i : ℤ)) := by omega
      have hj : -1 - (i : ℤ) ≤ -1 := by omega
      have hk : (-1 - (-1 - (i : ℤ))).toNat = i := by omega
      have he := s.property (-1 - (i : ℤ))
      rw [if_neg hi, if_pos hj, hk] at he
      simpa using he.symm
  exact hxy (Subtype.ext ((zeroPair x).trans (zeroPair y).symm))
