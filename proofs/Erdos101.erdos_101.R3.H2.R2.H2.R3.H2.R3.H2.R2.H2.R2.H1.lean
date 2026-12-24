import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R2

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H2.R2.H1

Parallel-pencil four-point line bounds for slopes `1` and `-1`. A four-point line through two distinct
points `x ≠ y` with `x 1 - s * x 0 = y 1 - s * y 0` is exactly the level set
`{r | r 1 - s * r 0 = x 1 - s * x 0}` (`K`), so two such lines sharing a point coincide.
Double counting point-line incidences (`Finset.card_mul_le_card_mul'`: every line carries at
least four points of `V`, every point lies on at most one line) gives `4 * |G_s| ≤ |V|`.
-/

section

open EuclideanGeometry Finset Classical

private lemma K (s : ℝ) {S L} {x y : ℝ²} (hL : L ∈ linesWithPointsFor 4 S) (hx : x ∈ L)
    (hy : y ∈ L) (h : x ≠ y) (e : x 1 - s * x 0 = y 1 - s * y 0) (r : ℝ²) :
    r ∈ L ↔ r 1 - s * r 0 = x 1 - s * x 0 := by
  rcases hL.1 with ⟨a, -, b, -, -, rfl⟩
  have : y 0 - x 0 ≠ 0 := sub_ne_zero.2 fun h0 => h (by ext i; fin_cases i <;> simp [h0] at e ⊢; linarith)
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy h, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨?_, fun hr => ⟨(r 0 - x 0) / (y 0 - x 0), ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply]
    linear_combination -t * e
  · have ht := div_mul_cancel₀ (r 0 - x 0) this
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply]
    · linear_combination ht
    · linear_combination s * ht - (r 0 - x 0) / (y 0 - x 0) * e - hr

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R2.H1 := by
  intro V G hG
  constructor <;>
  · rw [mul_comm, ← mul_one #V]
    refine card_mul_le_card_mul' (· ∈ ·) (fun L hL => ?_) fun r _ => card_le_one.2 fun L₁ h₁ L₂ h₂ => ?_
    · rw [← (hG L (mem_filter.1 hL).1).2, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard fun x hx => by simp_all
    · rw [mem_bipartiteAbove, mem_filter] at h₁ h₂
      obtain ⟨⟨hL₁, p₁, -, q₁, -, hp₁, hq₁, hpq₁, hs₁⟩, hr₁⟩ := h₁
      obtain ⟨⟨hL₂, p₂, -, q₂, -, hp₂, hq₂, hpq₂, hs₂⟩, hr₂⟩ := h₂
      ext z
      simp only [K _ (hG _ hL₁) hp₁ hq₁ hpq₁ hs₁, K _ (hG _ hL₂) hp₂ hq₂ hpq₂ hs₂] at hr₁ hr₂ ⊢
      rw [← hr₁, hr₂]

end
