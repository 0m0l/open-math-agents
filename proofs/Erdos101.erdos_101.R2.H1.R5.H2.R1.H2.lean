import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1
import Mathlib
open Finset

/-! A maximal packing with disjoint supports and distinct colors: its supports cover every
configuration whose color is new, and its colors form the set C. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1.H2 := by
  intro I V D support color s k hs hk
  classical
  let valid : Finset (Finset I) := D.powerset.filter (fun R =>
    (R : Set I).Pairwise (fun i j => Disjoint (support i) (support j)) ∧ (R : Set I).InjOn color)
  have hne : valid.Nonempty := ⟨∅, by simp [valid]⟩
  obtain ⟨R, hRv, hRmax⟩ := exists_max_image valid card hne
  simp only [valid, mem_filter, mem_powerset] at hRv
  obtain ⟨hRD, hRpw, hRinj⟩ := hRv
  have hRk : R.card ≤ k := hk R hRD hRpw hRinj
  refine ⟨R.biUnion support, ?_, R.image color, card_image_le.trans hRk, ?_⟩
  · calc (R.biUnion support).card ≤ ∑ i ∈ R, (support i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ R, s := sum_le_sum (fun i hi => hs i (hRD hi))
      _ = R.card * s := by simp
      _ ≤ s * k := by rw [mul_comm]; exact Nat.mul_le_mul_left s hRk
  · intro i hi hdis
    by_contra hc
    have hiR : i ∉ R := fun h => hc (mem_image_of_mem color h)
    have hv : insert i R ∈ valid := by
      simp only [valid, mem_filter, mem_powerset]
      refine ⟨insert_subset hi hRD, ?_, ?_⟩
      · rw [coe_insert]
        refine hRpw.insert ?_
        intro j hj _
        have hd : Disjoint (support i) (support j) :=
          disjoint_of_subset_right (subset_biUnion_of_mem support hj) hdis
        exact ⟨hd, hd.symm⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using hiR)]
        refine ⟨hRinj, ?_⟩
        rintro ⟨j, hj, hji⟩
        exact hc (mem_image.mpr ⟨j, hj, hji⟩)
    have hle := hRmax _ hv
    rw [card_insert_of_notMem hiR] at hle
    omega
