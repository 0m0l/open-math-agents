import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1


open Finset

private theorem ap_bound {S : Finset ℕ} {M : ℕ} (h : S ⊆ Icc 1 M)
    (hf : (S : Set ℕ).IsAPOfLengthFree 4) : S.card ≤ Erdos142.r 4 M := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,h,by simpa using hf,rfl⟩
  refine ⟨(Icc (1:ℕ) M).card, ?_⟩
  rintro n ⟨T,ht,_,rfl⟩
  exact Finset.card_le_card ht


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1.H1 := by
  intro N q _ _ hsize c
  by_contra hn
  let S (u : Fin q) := (Icc 1 N).filter (fun z => c (z - 1) = u)
  have bound (u : Fin q) : (S u).card ≤ Erdos142.r 4 N := by
    refine ap_bound (filter_subset _ _) ?_
    rintro U hU ⟨a,d,hcard,hset⟩
    by_cases hd : d = 0
    · rw [← hcard]
      apply (ENat.card_le_one_iff_subsingleton _).mpr
      have uniq (z : U) : z.val = a := by
        rcases z with ⟨z,hz⟩
        change z = a
        rw [hset] at hz
        obtain ⟨i,_,hi⟩ := hz
        simpa [hd] using hi.symm
      exact ⟨fun x y => Subtype.ext ((uniq x).trans (uniq y).symm)⟩
    have mem (i : ℕ) (hi : i < 4) : a + i*d ∈ S u := by
      apply hU
      rw [hset]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have ha : a ∈ S u := by simpa using mem 0 (by decide)
    have hpos := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hlast := (mem_Icc.mp (mem_filter.mp (mem 3 (by decide))).1).2
    exfalso
    refine hn ⟨a - 1, d, Nat.pos_of_ne_zero hd, by omega, ?_⟩
    intro i hi
    rw [show a - 1 + i*d = a + i*d - 1 by omega]
    exact (mem_filter.mp (mem i hi)).2.trans (mem_filter.mp ha).2.symm
  have cov : Icc 1 N ⊆ univ.biUnion S := by
    intro z hz
    exact mem_biUnion.mpr ⟨c (z-1), mem_univ _, mem_filter.mpr ⟨hz,rfl⟩⟩
  apply not_le.mpr hsize
  calc
    N = (Icc 1 N).card := by simp [Nat.card_Icc]
    _ ≤ _ := (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _u : Fin q, Erdos142.r 4 N := sum_le_sum (fun u _ => bound u)
    _ = _ := by simp
