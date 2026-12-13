import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R1
open Finset

namespace OMA.S142pig

theorem pig (N q : ℕ) (c : ℕ → Fin q) : ∃ t : Fin q,
    N ≤ q * ((Icc 1 N).filter (fun x => c x = t)).card := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact (c 0).elim0
  · by_contra hcon
    have hcon' : ∀ t : Fin q, q * ((Icc 1 N).filter (fun x => c x = t)).card < N :=
      fun t => lt_of_not_ge (fun h => hcon ⟨t, h⟩)
    have hsum : ∑ t : Fin q, ((Icc 1 N).filter (fun x => c x = t)).card = N := by
      have h := card_eq_sum_card_fiberwise (f := c) (s := Icc 1 N)
        (t := univ) (fun x _ => by simp)
      rw [← h]
      simp
    have hlt : ∑ t : Fin q, q * ((Icc 1 N).filter (fun x => c x = t)).card
        < ∑ _t : Fin q, N :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun t _ => hcon' t)
    rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt
    exact lt_irrefl _ hlt

end OMA.S142pig

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R1.H1 := by
  intro N r _ c
  obtain ⟨t, ht⟩ := OMA.S142pig.pig N r c
  exact ⟨t, by rw [mul_comm]; exact ht⟩
