import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1
import Mathlib
open Finset

theorem OMA.e875_sums (B : Finset ℕ) : ∀ r : ℕ, r ≤ B.card →
    r * (B.card - r) + 1 ≤ ((B.powersetCard r).image (fun T => ∑ x ∈ T, x)).card := by
  classical
  induction B using induction_on_max with
  | empty =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    simp
  | insert M s hM ih =>
    intro r hr
    have hMs : M ∉ s := fun h => lt_irrefl _ (hM M h)
    rw [card_insert_of_notMem hMs] at hr ⊢
    by_cases hrs : r ≤ s.card
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrs
      have ih' := ih r hrs
      obtain ⟨T', hT', hmax⟩ := exists_max_image (s.powersetCard r)
        (fun T => ∑ x ∈ T, x) (powersetCard_nonempty.mpr hrs)
      rw [mem_powersetCard] at hT'
      have hle : ∀ t ∈ T', t ≤ ∑ x ∈ T', x := fun t ht =>
        single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) ht
      have hJ : (T'.image (fun t => (∑ x ∈ T', x) - t + M)).card = r := by
        rw [card_image_of_injOn, hT'.2]
        intro a ha b hb hab
        have h1 := hle a ha
        have h2 := hle b hb
        have hab' : (∑ x ∈ T', x) - a + M = (∑ x ∈ T', x) - b + M := hab
        omega
      have hdisj : Disjoint ((s.powersetCard r).image (fun T => ∑ x ∈ T, x))
          (T'.image (fun t => (∑ x ∈ T', x) - t + M)) := by
        rw [disjoint_left]
        intro v hv hv'
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
        obtain ⟨t, ht, he⟩ := mem_image.mp hv'
        have h1 : ∑ x ∈ T, x ≤ ∑ x ∈ T', x := hmax T hT
        have h2 := hle t ht
        have h3 := hM t (hT'.1 ht)
        have he' : (∑ x ∈ T', x) - t + M = ∑ x ∈ T, x := he
        omega
      have hsub : ((s.powersetCard r).image (fun T => ∑ x ∈ T, x)) ∪
          (T'.image (fun t => (∑ x ∈ T', x) - t + M)) ⊆
          ((insert M s).powersetCard r).image (fun T => ∑ x ∈ T, x) := by
        intro v hv
        rcases mem_union.mp hv with hv | hv
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
          rw [mem_powersetCard] at hT
          exact mem_image.mpr ⟨T, mem_powersetCard.mpr
            ⟨hT.1.trans (subset_insert _ _), hT.2⟩, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
          have hMe : M ∉ T'.erase t := fun h => hMs (hT'.1 (mem_of_mem_erase h))
          refine mem_image.mpr ⟨insert M (T'.erase t), mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · exact insert_subset_insert _ ((erase_subset _ _).trans hT'.1)
          · rw [card_insert_of_notMem hMe, card_erase_of_mem ht, hT'.2]
            have : 0 < T'.card := card_pos.mpr ⟨t, ht⟩
            omega
          · show ∑ x ∈ insert M (T'.erase t), x = (∑ x ∈ T', x) - t + M
            rw [sum_insert hMe]
            have h5 : ∑ x ∈ T'.erase t, x + t = ∑ x ∈ T', x :=
              sum_erase_add T' (fun x => x) ht
            omega
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hJ] at hc
      have e1 : s.card + 1 - r = d + 1 := by omega
      have e2 : s.card - r = d := by omega
      rw [e1]
      rw [e2] at ih'
      have : r * (d + 1) = r * d + r := by ring
      omega
    · have hr' : r = s.card + 1 := by omega
      have hne : ((insert M s).powersetCard r).Nonempty :=
        powersetCard_nonempty.mpr (by rw [card_insert_of_notMem hMs]; omega)
      have := card_pos.mpr (hne.image (fun T => ∑ x ∈ T, x))
      rw [hr'] at this ⊢
      simp only [Nat.sub_self, Nat.mul_zero]
      omega

theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H2 := by
  intro B r hr
  exact OMA.e875_sums B r hr

