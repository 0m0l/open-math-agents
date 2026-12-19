import OMAStatements.S_oeis_a138159
import Mathlib

open OMA.S_oeis_a138159 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a138159.main := by
  intro n p
  refine ⟨?_, fun i => ?_⟩
  · rw [occ321, card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.2.1) (t := univ) (by simp)]
    refine sum_congr rfl fun j _ => ?_
    rw [L, R, ← card_product]
    refine card_bij' (fun t _ => (t.1, t.2.2)) (fun x _ => (x.1, j, x.2)) ?_ ?_ ?_ (by simp)
    · rintro ⟨a, b, c⟩ h; simp at h ⊢; rw [← h.2]; tauto
    · rintro ⟨a, c⟩ h; simp at h ⊢; tauto
    · rintro ⟨a, b, c⟩ h; simp at h ⊢; exact h.2.symm
  · have e1 : (univ.filter (· < i)).card = i := by rw [← Fin.card_Iio]; congr 1; ext; simp
    have e2 : (univ.filter (fun j => p j < p i)).card = p i := by
      rw [← Fin.card_Iio, ← card_map p.toEmbedding]; congr 1; ext; simp [mem_map_equiv]
    have h1 := card_filter_add_card_filter_not (s := univ.filter (· < i)) (fun j => p j < p i)
    have h2 := card_filter_add_card_filter_not (s := univ.filter (fun j => p j < p i)) (· < i)
    rw [filter_filter, filter_filter, e1] at h1
    rw [filter_filter, filter_filter, e2] at h2
    rw [show univ.filter (fun j => p j < p i ∧ j < i) = univ.filter (fun j => j < i ∧ p j < p i) by ext; simp [and_comm],
      show univ.filter (fun j => p j < p i ∧ ¬j < i) = (univ.filter fun j => i < j ∧ p j < p i) by
        ext j; simp; exact ⟨fun h => ⟨lt_of_le_of_ne h.2 (by rintro rfl; exact lt_irrefl _ h.1), h.1⟩, fun h => ⟨h.2, h.1.le⟩⟩] at h2
    rw [show univ.filter (fun j => j < i ∧ ¬p j < p i) = (univ.filter fun j => j < i ∧ p i < p j) by
        ext j; simp; exact fun h => ⟨fun h' => lt_of_le_of_ne h' fun e => h.ne (p.injective e.symm), fun h' => h'.le⟩] at h1
    rw [L, R]
    omega
