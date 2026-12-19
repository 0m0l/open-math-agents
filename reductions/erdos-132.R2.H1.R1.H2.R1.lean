import OMAReductions.R_erdos_132_R2_H1_R1

namespace OMA.R_erdos_132_R2_H1_R1_H2_R1
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open OMA.R_erdos_132_R2 (pairMultiplicity_le_of_upper_rank multiplicity_pos dist_pos_of_mem_image)

lemma two_rare (A : Finset (EuclideanSpace ℝ (Fin 2))) {d e : ℝ} (hd : d ∈ (A.offDiag.image (fun p => dist p.1 p.2)))
    (he : e ∈ (A.offDiag.image (fun p => dist p.1 p.2))) (hlt : d < e) (hsmall : pairMultiplicity A d ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  classical
  let D := ((A.offDiag.image (fun p => dist p.1 p.2))).max' ⟨e,he⟩
  have hD : D ∈ (A.offDiag.image (fun p => dist p.1 p.2)) := Finset.max'_mem _ _
  have hle (s) (hs : s ∈ (A.offDiag.image (fun p => dist p.1 p.2))) : s ≤ D := Finset.le_max' _ s hs
  have hneq : d ≠ D := ne_of_lt (hlt.trans_le (hle e he))
  have hfiltered : (((A.offDiag.image (fun p => dist p.1 p.2))).filter (fun s => D < s)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs,gt⟩ := Finset.mem_filter.mp hs
    exact (not_lt_of_ge (hle s hs)) gt
  have bound := pairMultiplicity_le_of_upper_rank A (dist_pos_of_mem_image hD) (m := 0)
    (show (((A.offDiag.image (fun p => dist p.1 p.2))).filter (fun s => D < s)).card ≤ 0 by simp [hfiltered])
  have hd' : d ∈ rareDistances A := Finset.mem_filter.mpr ⟨hd,multiplicity_pos hd,hsmall⟩
  have hD' : D ∈ rareDistances A := Finset.mem_filter.mpr ⟨hD,multiplicity_pos hD,by simpa using bound⟩
  exact Finset.one_lt_card.mpr ⟨d,hd',D,hD',hneq⟩

/-- A distance whose every edge touches one of two nonadjacent centers has at most n pairs. -/
def H1 : Prop := ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
  u ∈ A → v ∈ A → u ≠ v → dist u v ≠ d → 0 < d →
  d ∉ ((A \ {u,v}).offDiag.image (fun p => dist p.1 p.2)) → pairMultiplicity A d ≤ A.card

/-- In the residual configurations, every nonmaximal distance survives every deletion of two
centers at a different distance. Find a rare nonmaximal distance in this remaining class. -/
def H2 : Prop := ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 5 ≤ A.card → ((A.offDiag.image (fun p => dist p.1 p.2))).card ≤ A.card / 2 →
    2 * A.card < 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card →
    (∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), ∀ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e → ∀ u ∈ A, ∀ v ∈ A,
      u ≠ v → dist u v ≠ d → d ∈ ((A \ {u,v}).offDiag.image (fun p => dist p.1 p.2))) →
    ∃ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), (∃ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e) ∧ pairMultiplicity A d ≤ A.card

theorem main : H1 → H2 → OMA.R_erdos_132_R2_H1_R1.H2 := by
  classical
  intro hcover hres A hn hnum hlayers
  by_cases h : ∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), ∀ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e → ∀ u ∈ A, ∀ v ∈ A,
      u ≠ v → dist u v ≠ d → d ∈ ((A \ {u,v}).offDiag.image (fun p => dist p.1 p.2))
  · obtain ⟨d,hd,⟨e,he,hlt⟩,hs⟩ := hres A hn hnum hlayers h
    exact two_rare A hd he hlt hs
  · push_neg at h
    obtain ⟨d,hd,e,he,hlt,u,hu,v,hv,huv,hdiff,hab⟩ := h
    exact two_rare A hd he hlt (hcover A d u v hu hv huv hdiff (dist_pos_of_mem_image hd) hab)

end OMA.R_erdos_132_R2_H1_R1_H2_R1
