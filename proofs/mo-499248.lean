import OMAStatements.S_mo_499248
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Rat.Defs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499248.main) := by
  intro hmain
  have hnt : Nontrivial (OMA.S_mo_499248.GlobalSectionsO_neg1 ℚ) :=
    hmain ℚ inferInstance
  rcases hnt with ⟨s₁, s₂, hne⟩
  have hzero : ∀ s : OMA.S_mo_499248.GlobalSectionsO_neg1 ℚ, s.1 = (0, 0) := by
    intro s
    apply Prod.ext
    · ext m
      have h := s.2 (m : ℤ)
      have hpos : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have hnotneg : ¬ ((m : ℤ) ≤ -1) := by omega
      simp only [hpos, hnotneg, ↓reduceIte, Int.toNat_natCast] at h
      exact h
    · ext m
      have h := s.2 (-1 - (m : ℤ))
      have hnotpos : ¬ ((0 : ℤ) ≤ -1 - (m : ℤ)) := by omega
      have hneg : -1 - (m : ℤ) ≤ -1 := by omega
      simp only [hnotpos, hneg, ↓reduceIte] at h
      have hidx : (-1 - (-1 - (m : ℤ))).toNat = m := by omega
      rw [hidx] at h
      exact h.symm
  apply hne
  apply Subtype.ext
  rw [hzero s₁, hzero s₂]
