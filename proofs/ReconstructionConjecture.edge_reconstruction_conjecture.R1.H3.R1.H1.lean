import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1
import Mathlib

open SimpleGraph in
theorem OMA.solution :
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1.H1 := by
  intro U _ G H hn ⟨σ, hiso⟩ y
  classical
  have key (K : SimpleGraph U) (v : U) :
      (K.induce {v}ᶜ).edgeFinset.card + K.degree v = K.edgeFinset.card := by
    rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
      Nat.sub_add_cancel]
    rw [← card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (K.incidenceFinset_subset v)
  have sumK (K : SimpleGraph U) :
      ∑ v, (K.induce {v}ᶜ).edgeFinset.card + 2 * K.edgeFinset.card =
        Fintype.card U * K.edgeFinset.card := by
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => key K v
    rwa [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at h
  have hA (v : U) : (G.induce {v}ᶜ).edgeFinset.card = (H.induce {σ v}ᶜ).edgeFinset.card :=
    (hiso v).some.card_edgeFinset_eq
  have hS : ∑ v, (G.induce {v}ᶜ).edgeFinset.card = ∑ w, (H.induce {w}ᶜ).edgeFinset.card :=
    (Finset.sum_congr rfl fun v _ => hA v).trans
      (Equiv.sum_comp σ fun w => (H.induce {w}ᶜ).edgeFinset.card)
  have dnc (K : SimpleGraph U) (v : U) : (K.neighborSet v).ncard = K.degree v := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  refine ⟨σ.symm y, ?_⟩
  have hAy := hA (σ.symm y)
  rw [Equiv.apply_symm_apply] at hAy
  rw [dnc, dnc]
  nlinarith [sumK G, sumK H, key G (σ.symm y), key H y]
