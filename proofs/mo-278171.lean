import OMAStatements.S_mo_278171
import Mathlib

open Set
open OMA.S_mo_278171 (HasConvexWeights)

namespace OMA

private theorem hasConvexWeights_iff_mem_convexHull {n : ℕ} (p : Fin n → ℝ × ℝ)
    (s : Set (Fin n)) (q : ℝ × ℝ) :
    HasConvexWeights p s q ↔ q ∈ convexHull ℝ (p '' s) := by
  classical
  constructor
  · rintro ⟨w, hn, hz, hs, rfl⟩
    have hsum : ∑ i ∈ Finset.univ with i ∈ s, w i = ∑ i, w i :=
      Finset.sum_filter_of_ne fun i _ hi => by
        by_contra his
        exact hi (hz i his)
    have hpoint : ∑ i ∈ Finset.univ with i ∈ s, w i • p i = ∑ i, w i • p i :=
      Finset.sum_filter_of_ne fun i _ hi => by
        by_contra his
        exact hi (by simp [hz i his])
    rw [← hpoint]
    exact (convex_convexHull ℝ (p '' s)).sum_mem (fun i _ => hn i) (hsum.trans hs)
      (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem p (Finset.mem_filter.mp hi).2))
  · intro hq
    let f : s → ℝ × ℝ := fun i => p i
    have hr : range f = p '' s := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [← hr, convexHull_range_eq_exists_affineCombination] at hq
    obtain ⟨t, w, hn, hs, hq⟩ := hq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hq
    let e : s ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    let W : Fin n → ℝ := fun i =>
      if hi : i ∈ s then if (⟨i, hi⟩ : s) ∈ t then w ⟨i, hi⟩ else 0 else 0
    have hsum {M : Type} [AddCommMonoid M] (g : Fin n → ℝ → M)
        (hg : ∀ i, g i 0 = 0) : ∑ i, g i (W i) = ∑ i ∈ t, g i (w i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (t.map e))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, hi⟩ ht
        simp [e, W, hi, ht]
      · intro i _ hi
        have hWi : W i = 0 := by
          by_cases his : i ∈ s
          · have ht : (⟨i, his⟩ : s) ∉ t := fun ht =>
              hi (Finset.mem_map.mpr ⟨⟨i, his⟩, ht, rfl⟩)
            simp [W, his, ht]
          · simp [W, his]
        rw [hWi, hg]
    refine ⟨W, ?_, fun i hi => by simp [W, hi], ?_, ?_⟩
    · intro i
      simp only [W]
      split_ifs with hi ht
      · exact hn _ ht
      all_goals exact le_rfl
    · exact (hsum (fun _ x => x) (fun _ => rfl)).trans hs
    · exact (hsum (fun i x => x • p i) (fun _ => zero_smul _ _)).trans hq

private theorem zero_mem_interior_iff_square {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) :
    (0 : ℝ × ℝ) ∈ interior C ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ), (u, v) ∈ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, hball⟩
    refine ⟨δ / 2, by positivity, ?_⟩
    have hside : ({-(δ / 2), δ / 2} : Set ℝ) ⊆ Ioo (-δ) δ := by
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    intro u hu v hv
    apply hball
    change (u, v) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ
    rw [← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨hside hu, hside hv⟩
  · rintro ⟨ε, hε, hcorners⟩
    have hsquare : convexHull ℝ (({-ε, ε} : Set ℝ) ×ˢ {-ε, ε}) ⊆ C :=
      convexHull_min (fun z hz => hcorners z.1 hz.1 z.2 hz.2) hC
    rw [convexHull_prod, convexHull_pair, segment_eq_Icc (by linarith : -ε ≤ ε)] at hsquare
    refine ⟨ε, hε, ?_⟩
    change Metric.ball ((0 : ℝ), (0 : ℝ)) ε ⊆ C
    rw [← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add]
    exact (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hsquare

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_278171.main := by
  intro n r θ p
  have hind : ConvexIndependent ℝ p ↔ ∀ i, p i ∉ convexHull ℝ (p '' (univ \ {i})) := by
    rw [convexIndependent_iff_notMem_convexHull_sdiff]
    refine ⟨fun h i => h i univ, fun h i s hi => h i ?_⟩
    have hsubset : s \ {i} ⊆ univ \ {i} := fun _ hx => ⟨mem_univ _, hx.2⟩
    exact convexHull_mono (image_mono hsubset) hi
  simpa only [hasConvexWeights_iff_mem_convexHull, image_univ] using
    and_congr hind (zero_mem_interior_iff_square (convex_convexHull ℝ (range p)))
