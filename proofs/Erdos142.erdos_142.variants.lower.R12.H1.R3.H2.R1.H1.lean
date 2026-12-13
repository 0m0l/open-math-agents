import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R1

open Erdos142

theorem OMA.e142_R12H1R3H2R1H1_card_le_maxCard {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R1.H1 := by
  intro k N q f hf
  have hfib : ∀ j : Fin q, ((Finset.Icc 1 N).filter (fun x => f x = j)).card ≤ r k N := by
    intro j
    apply OMA.e142_R12H1R3H2R1H1_card_le_maxCard (Finset.filter_subset _ _)
    have hco : (((Finset.Icc 1 N).filter (fun x => f x = j) : Finset ℕ) : Set ℕ) =
        {x | x ∈ Set.Icc 1 N ∧ f x = j} := by
      ext x
      simp
    rw [hco]
    exact hf j
  calc N = (Finset.Icc 1 N).card := by simp
    _ = ∑ j : Fin q, ((Finset.Icc 1 N).filter (fun x => f x = j)).card :=
        Finset.card_eq_sum_card_fiberwise (by intro x _; simp)
    _ ≤ ∑ _j : Fin q, r k N := Finset.sum_le_sum (fun j _ => hfib j)
    _ = q * r k N := by simp
