import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V G ω d hω _ _ h0
  subst h0
  have hempty : IsEmpty V := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨v⟩ := hne
    have hcl : G.IsClique ({v} : Finset V) := by
      simp [SimpleGraph.isClique_iff]
    have h1 : (({v} : Finset V).card : ℕ∞) ≤ G.ecliqueNum :=
      le_iSup₂_of_le ({v} : Finset V) hcl le_rfl
    rw [hω] at h1
    simp at h1
  exact ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {a} => isEmptyElim a)⟩
