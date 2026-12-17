import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1

-- Credit: @longvvy
/-! The line count follows SecantSweep in Erdos101.erdos_101.R12.H2.R1.H3.R2.H1.
For the cut itself we use convexity separately in each open half-plane. -/

open EuclideanGeometry
open scoped Classical

private abbrev Quad := ℝ² × ℝ² × ℝ² × ℝ²

private lemma area_zero {a d x y z : ℝ²}
    (hx : x ∈ line[ℝ, a, d]) (hy : y ∈ line[ℝ, a, d]) (hz : z ∈ line[ℝ, a, d]) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0 := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

private lemma endpoint_below (g : ℝ² →ₗ[ℝ] ℝ) (v : ℝ) {a b d : ℝ²} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hb : b = (1 - s) • a + s • d) (lt : g b < v) :
    g a < v ∨ g d < v := by
  by_contra! h
  rw [hb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at lt
  linarith only [lt, mul_le_mul_of_nonneg_left h.1 (sub_pos.mpr hs').le,
    mul_le_mul_of_nonneg_left h.2 hs.le]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1.H2 := by
  intro S Q sec χ five ordered unique f t
  let L (q : Quad) := line[ℝ, q.1, q.2.2.2]
  let F (q : Quad) : Finset ℝ² := {q.1, q.2.1, q.2.2.1, q.2.2.2}
  have frame (q : Quad) (hq : q ∈ Q) :
      F q ⊆ S.filter (fun p => p ∈ L q) ∧ (F q).card = 4 := by
    obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, s, u, _, _, _, es, eu⟩ :=
      ordered q hq
    refine ⟨?_, by simp [F, hab, hac, had, hbc, hbd, hcd]⟩
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
    · exact Finset.mem_filter.mpr ⟨hb, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨s, by rw [AffineMap.lineMap_apply_module, es]⟩⟩
    · exact Finset.mem_filter.mpr ⟨hc, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨u, by rw [AffineMap.lineMap_apply_module, eu]⟩⟩
    · exact Finset.mem_filter.mpr ⟨hd, right_mem_affineSpan_pair ..⟩
  -- A middle point and an endpoint below the cut determine the supporting line.
  have below (q : Quad) (hq : q ∈ Q) (g : ℝ² →ₗ[ℝ] ℝ) (v : ℝ)
      (low : g q.2.1 < v ∨ g q.2.2.1 < v) : L q ∈ sec (S.filter (fun p => g p < v)) := by
    obtain ⟨_, _, _, _, hab, hac, _, _, hbd, hcd, s, u, hs, hsu, hu, es, eu⟩ := ordered q hq
    have pair {x y : ℝ²} (hx : x ∈ F q) (hy : y ∈ F q) (ne : x ≠ y)
        (lx : g x < v) (ly : g y < v) : L q ∈ sec (S.filter (fun p => g p < v)) := by
      obtain ⟨xs, xl⟩ := Finset.mem_filter.mp ((frame q hq).1 hx)
      obtain ⟨ys, yl⟩ := Finset.mem_filter.mp ((frame q hq).1 hy)
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨xs, lx⟩, Finset.mem_filter.mpr ⟨ys, ly⟩, ne⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne xl yl ne⟩
    rcases low with lb | lc
    · rcases endpoint_below g v hs (hsu.trans hu) es lb with la | ld
      · exact pair (by simp [F]) (by simp [F]) hab la lb
      · exact pair (by simp [F]) (by simp [F]) hbd lb ld
    · rcases endpoint_below g v (hs.trans hsu) hu eu lc with la | ld
      · exact pair (by simp [F]) (by simp [F]) hac la lc
      · exact pair (by simp [F]) (by simp [F]) hcd lc ld
  apply Finset.card_le_card_of_injOn L
  · intro q hq
    obtain ⟨mem, lo, hi⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_inter.mpr ⟨below q mem f t (min_lt_iff.mp lo), ?_⟩
    have neg : (-f) q.2.1 < -t ∨ (-f) q.2.2.1 < -t := by
      simpa using (lt_max_iff.mp hi)
    simpa using below q mem (-f) (-t) neg
  · intro q hq r hr same
    have mq := (Finset.mem_filter.mp hq).1
    have mr := (Finset.mem_filter.mp hr).1
    obtain ⟨sq, cq⟩ := frame q mq
    obtain ⟨sr, cr⟩ := frame r mr
    rw [← same] at sr
    have sub := Finset.union_subset sq sr
    apply unique q mq r mr
    change 2 ≤ (F q ∩ F r).card
    have count := Finset.card_union_add_card_inter (F q) (F r)
    by_contra! small
    obtain ⟨G, hG, size⟩ := Finset.exists_subset_card_eq (show 5 ≤ (F q ∪ F r).card by omega)
    have onLine := hG.trans sub
    apply five G (onLine.trans (Finset.filter_subset ..)) size
    intro x hx y hy z hz
    exact area_zero (Finset.mem_filter.mp (onLine hx)).2 (Finset.mem_filter.mp (onLine hy)).2
      (Finset.mem_filter.mp (onLine hz)).2
