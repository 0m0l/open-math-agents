import OMAStatements.S_mo_187009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187009.main := by
  intro α _ S P ε σ hPS hε hσmem hσinv hσneg
  have hsumP : ∑ a ∈ P, ε a = 0 := by
    have hbij : ∑ a ∈ P, ε (σ a) = ∑ a ∈ P, ε a := by
      refine Finset.sum_bij (fun a _ => σ a) hσmem ?_ ?_ (fun _ _ => rfl)
      · intro a₁ ha₁ a₂ ha₂ h
        have := congrArg σ h
        rwa [hσinv a₁ ha₁, hσinv a₂ ha₂] at this
      · intro b hb
        exact ⟨σ b, hσmem b hb, hσinv b hb⟩
    have hneg : ∑ a ∈ P, ε (σ a) = -(∑ a ∈ P, ε a) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hσneg
    linarith
  have hsplit : ∑ a ∈ S, ε a = ∑ a ∈ S \ P, ε a := by
    rw [← Finset.sum_sdiff hPS, hsumP, add_zero]
  rw [hsplit]
  calc
    |∑ a ∈ S \ P, ε a|
      ≤ ∑ a ∈ S \ P, |ε a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _a ∈ S \ P, (1 : ℤ) :=
        Finset.sum_congr rfl (fun a ha => hε a (Finset.sdiff_subset ha))
    _ = ((S \ P).card : ℤ) := by simp
