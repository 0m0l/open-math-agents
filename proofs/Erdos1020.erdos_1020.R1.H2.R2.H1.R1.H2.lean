import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1
import Mathlib

/-!
The target set `{i | i < r}` has `r` elements (its values form `range r`), so a bijection from
`B` onto it extends to a permutation of `Fin n` (`Equiv.extendSubtype`).
-/

namespace OMA.P_Erdos1020_R1_H2_R2_H1_R1_H2

theorem test_H2 : ∀ (n r : ℕ), r ≤ n → ∀ B : Finset (Fin n), B.card = r →
    ∃ e : Equiv.Perm (Fin n),
      B.map e.toEmbedding = Finset.univ.filter (fun i : Fin n => i.val < r) := by
  intro n r hr B hB
  have hT : (Finset.univ.filter fun i : Fin n => i.val < r).card = r := by
    rw [← Finset.card_map Fin.valEmbedding]
    have hmap : (Finset.univ.filter fun i : Fin n => i.val < r).map Fin.valEmbedding =
        Finset.range r := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hk
        exact ⟨⟨k, by omega⟩, hk, rfl⟩
    rw [hmap, Finset.card_range]
  set T := Finset.univ.filter fun i : Fin n => i.val < r with hTdef
  have hc : Fintype.card B = Fintype.card T := by
    simp only [Fintype.card_coe, hB, hT]
  let e0 := Fintype.equivOfCardEq hc
  refine ⟨e0.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    simp only [Equiv.toEmbedding_apply]
    rw [Equiv.extendSubtype_apply_of_mem e0 x hx]
    exact (e0 ⟨x, hx⟩).2
  · rw [Finset.card_map, hB, hT]

end OMA.P_Erdos1020_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H1_R1.H2 :=
  OMA.P_Erdos1020_R1_H2_R2_H1_R1_H2.test_H2
