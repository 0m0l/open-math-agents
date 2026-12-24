import OMAStatements.S_mo_224787
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_224787.main := by
  intro n m f hn hm hint
  let i0 : Fin n := ⟨0, by omega⟩
  have hsne : (f i0).Nonempty := (hint i0 ⟨1, by omega⟩ (fun h => by simpa [i0] using congrArg Fin.val h)).mono inter_subset_left
  have hdc : ∑ c ∈ f i0, (univ.filter fun i => c ∈ f i).card = ∑ i, (f i0 ∩ f i).card := by
    simp only [card_filter]; rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [← card_filter, filter_mem_eq_inter]
  have hlow : n - 1 + (f i0).card ≤ ∑ i, (f i0 ∩ f i).card := by
    have h1 : ∑ i : Fin n, (1 + if i = i0 then (f i0).card - 1 else 0) ≤ ∑ i, (f i0 ∩ f i).card :=
      sum_le_sum fun i _ => by
        by_cases hi : i = i0
        · subst hi; rw [if_pos rfl, inter_self]; have := card_pos.2 hsne; omega
        · rw [if_neg hi]; exact card_pos.2 (hint i0 i (Ne.symm hi))
    simp [sum_add_distrib] at h1; have := card_pos.2 hsne; omega
  obtain ⟨c, hc, hck⟩ : ∃ c ∈ f i0, n - 1 + (f i0).card ≤ (f i0).card * (univ.filter fun i => c ∈ f i).card := by
    by_contra! hc; have hlt := sum_lt_sum_of_nonempty hsne hc
    rw [← mul_sum, sum_const, smul_eq_mul, hdc] at hlt
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hk := hm i0
  have hd : 1 ≤ (univ.filter fun i => c ∈ f i).card := card_pos.2 ⟨i0, mem_filter.2 ⟨mem_univ _, hc⟩⟩
  refine ⟨c, ?_⟩
  nlinarith [Nat.sub_add_cancel hk, Nat.mul_le_mul_left (m - (f i0).card) hd]
