import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1


open Finset

private theorem ap_bound {k : ℕ} {S : Finset ℕ} {M : ℕ} (h : S ⊆ Icc 1 M)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k M := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,h,by simpa using hf,rfl⟩
  refine ⟨(Icc (1:ℕ) M).card, ?_⟩
  rintro n ⟨T,ht,_,rfl⟩
  exact Finset.card_le_card ht

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1.H1 := by
  intro k M b _hk
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S,hs,hfree,rfl⟩
  let f (j z : ℕ) := j*M + z
  let W (j : ℕ) := (Icc 1 M).filter fun z => f j z ∈ S
  have bound (j : ℕ) : (W j).card ≤ Erdos142.r k M := by
    refine ap_bound (filter_subset _ _) ?_
    rintro U hU ⟨a,d,hcard,hset⟩
    have hfree' : (S : Set ℕ).IsAPOfLengthFree k := by simpa using hfree
    apply hfree' ((f j) '' U)
    · rintro _ ⟨z,hz,rfl⟩
      exact (mem_filter.mp (hU hz)).2
    refine ⟨f j a,d,?_,?_⟩
    · rw [← ENat.card_congr (Equiv.Set.image (f j) U (fun x y h => Nat.add_left_cancel h))]
      exact hcard
    rw [hset]
    ext z
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,add_assoc _ _ _⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,(add_assoc _ _ _).symm⟩
  let J := range b
  have covers : S ⊆ J.biUnion (fun j => (W j).image (f j)) := by
    intro x hx
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp (hs hx)
    have hm : 1 ≤ M := by
      by_contra! h
      have hz : M = 0 := by omega
      rw [hz, zero_mul] at hxN
      omega
    have he : f ((x-1)/M) ((x-1)%M+1) = x := by
      unfold f
      rw [← add_assoc, Nat.div_add_mod']
      omega
    have hlt : (x-1) / M < b := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; omega)
    apply mem_biUnion.mpr
    refine ⟨(x-1)/M,mem_range.mpr (by omega),mem_image.mpr ⟨(x-1)%M + 1,?_,he⟩⟩
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.succ_pos _,Nat.mod_lt _ hm⟩,by rw [he]; exact hx⟩
  have cnt : S.card ≤ b * Erdos142.r k M := by
    refine (card_le_card covers).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ J, Erdos142.r k M :=
        sum_le_sum (fun j _ => card_image_le.trans (bound j))
      _ = _ := by simp [J]
  exact cnt
