import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1_H2_R1
import Mathlib.Combinatorics.Pigeonhole

-- Step Erdos89.erdos_89.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos89.erdos_89.R3.H2.R1.H2.R1
-- Credit: @rongou
-- H2 := ∀ (P : Finset ℝ²) (o : ℝ²) (r : ℝ),     (P.filter fun p => dist p o = r).card ≤ 2 * distinctDistances P + 1

open EuclideanGeometry

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08249460d8b382f9e872efe81d7c7f1977299fb7/reductions/Erdos1082.erdos_1082.parts.i.R1.lean#L52-L66 (via LTS Wiki)
private lemma circle_pigeonhole (B : Finset ℝ²) (D : Finset ℝ) (c p : ℝ²) (r : ℝ)
    (hpc : c ≠ p) (hc : ∀ x ∈ B, dist x c = r) (hmap : ∀ x ∈ B, dist x p ∈ D) :
    B.card ≤ 2 * D.card := by
  classical
  by_contra! h
  obtain ⟨d, _, hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap (by
    simpa [Nat.mul_comm] using h : D.card * 2 < B.card)
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hd
  obtain ⟨hx,hxd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hyd⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz,hzd⟩ := Finset.mem_filter.mp hz
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (finrank_euclideanSpace_fin (n := 2)) hpc hxy
      (hc x hx) (hc y hy) (hc z hz) hxd hyd hzd with h | h
  · exact hxz h.symm
  · exact hyz h.symm

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R1.H2 := by
  classical
  intro P o r
  let S := P.filter fun x => dist x o = r
  change S.card ≤ 2 * distinctDistances P + 1
  by_cases h : ∃ a ∈ S, o ≠ a
  · obtain ⟨a, ha, hoa⟩ := h
    rw [← Finset.card_erase_add_one ha]
    refine Nat.add_le_add_right (circle_pigeonhole (S.erase a) (distanceSet P) o a r hoa ?_ ?_) 1
    · intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    · intro x hx
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_image.mpr ⟨(x, a), Finset.mem_offDiag.mpr
        ⟨(Finset.mem_filter.mp hxS).1, (Finset.mem_filter.mp ha).1, hne⟩, rfl⟩
  · have hs : S ⊆ {o} := by
      intro x hx
      exact Finset.mem_singleton.mpr (Classical.byContradiction fun hxo => h ⟨x, hx, Ne.symm hxo⟩)
    have hle := Finset.card_le_card hs
    rw [Finset.card_singleton] at hle
    omega
