import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1
import Mathlib

/-! Kelly-type degree recovery.  Deleting `v` leaves `e(G) - deg v` edges; summing over the deck
gives `(n - 2) e(G)`, so hypomorphic graphs on `n ≥ 3` vertices have equally many edges, and
then `deg_H (σ v) = deg_G v` for the hypomorphism `σ`. -/

namespace DeckDegRecon

open SimpleGraph

theorem key {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (v : U) : (G.induce {v}ᶜ).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
  have h : G.degree v ≤ G.edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  omega

theorem deg_ncard {U : Type} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] (v : U) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

end DeckDegRecon

open SimpleGraph in
theorem OMA.solution :
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1.H1 := by
  intro U _ G H hn hhyp y
  classical
  obtain ⟨σ, hiso⟩ := hhyp
  have hA : ∀ v, (G.induce {v}ᶜ).edgeFinset.card = (H.induce {σ v}ᶜ).edgeFinset.card := by
    intro v
    obtain ⟨f⟩ := hiso v
    exact Iso.card_edgeFinset_eq f
  have sumG : ∑ v, (G.induce {v}ᶜ).edgeFinset.card + 2 * G.edgeFinset.card
      = Fintype.card U * G.edgeFinset.card := by
    have h := Finset.sum_congr rfl (fun v (_ : v ∈ (Finset.univ : Finset U)) => DeckDegRecon.key G v)
    rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at h
    exact h
  have sumH : ∑ v, (H.induce {σ v}ᶜ).edgeFinset.card + 2 * H.edgeFinset.card
      = Fintype.card U * H.edgeFinset.card := by
    have h := Finset.sum_congr rfl
      (fun v (_ : v ∈ (Finset.univ : Finset U)) => DeckDegRecon.key H (σ v))
    have hsum : ∑ v, H.degree (σ v) = ∑ w, H.degree w := Equiv.sum_comp σ (fun w => H.degree w)
    rw [Finset.sum_add_distrib, hsum,
      sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    exact h
  have hS : ∑ v, (G.induce {v}ᶜ).edgeFinset.card = ∑ v, (H.induce {σ v}ᶜ).edgeFinset.card :=
    Finset.sum_congr rfl fun v _ => hA v
  have hE : G.edgeFinset.card = H.edgeFinset.card := by
    rw [hS] at sumG
    generalize ∑ v, (H.induce {σ v}ᶜ).edgeFinset.card = S at sumG sumH
    generalize G.edgeFinset.card = eG at sumG ⊢
    generalize H.edgeFinset.card = eH at sumH ⊢
    generalize Fintype.card U = n at sumG sumH hn
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  refine ⟨σ.symm y, ?_⟩
  have kG := DeckDegRecon.key G (σ.symm y)
  have kH := DeckDegRecon.key H (σ (σ.symm y))
  have hAz := hA (σ.symm y)
  rw [Equiv.apply_symm_apply] at kH hAz
  rw [DeckDegRecon.deg_ncard, DeckDegRecon.deg_ncard]
  omega
