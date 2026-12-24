import OMAStatements.S_arxiv_1805_12297

open OMA.S_arxiv_1805_12297

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297.main := by
  intro K _ _ n k d hkd hdn w U _
  refine ⟨fun hsch i hi => ?_, fun hanti hrel i hi => ?_⟩
  · have hsplit : Finset.range d = Finset.range k ∪ Finset.Ico k d := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hcard : rankCount w i d ≤ rankCount w i k + (d - k) := by
      unfold rankCount
      rw [hsplit, Finset.filter_union]
      calc
        ((Finset.range k).filter (fun a => permutationValue w a < i) ∪
            (Finset.Ico k d).filter (fun a => permutationValue w a < i)).card
          ≤ ((Finset.range k).filter (fun a => permutationValue w a < i)).card +
              ((Finset.Ico k d).filter (fun a => permutationValue w a < i)).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.range k).filter (fun a => permutationValue w a < i)).card +
              (Finset.Ico k d).card := by
            gcongr
            exact Finset.filter_subset (fun a => permutationValue w a < i) (Finset.Ico k d)
        _ = ((Finset.range k).filter (fun a => permutationValue w a < i)).card + (d - k) := by
            rw [Nat.card_Ico]
    exact le_trans (Nat.sub_le_of_le_add hcard) (hsch i hi)
  · by_cases hpos : 0 < rankCount w i k
    · unfold rankCount at hpos
      obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, Finset.mem_range] at ha_mem
      have ha_lt : a < k := ha_mem.1
      have ha_val : permutationValue w a < i := ha_mem.2
      have hsplit : Finset.range d = Finset.range k ∪ Finset.Ico k d := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint ((Finset.range k).filter (fun a => permutationValue w a < i))
          ((Finset.Ico k d).filter (fun a => permutationValue w a < i)) := by
        refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
        rw [Finset.mem_filter, Finset.mem_range] at hx1
        rw [Finset.mem_filter, Finset.mem_Ico] at hx2
        omega
      have hfilt : (Finset.Ico k d).filter (fun b => permutationValue w b < i) = Finset.Ico k d := by
        rw [Finset.filter_eq_self]
        intro b hb
        rw [Finset.mem_Ico] at hb
        have hlt : permutationValue w b < permutationValue w a :=
          hanti (Set.mem_Iio.mpr (lt_of_lt_of_le ha_lt hkd)) (Set.mem_Iio.mpr hb.2)
            (lt_of_lt_of_le ha_lt hb.1)
        exact lt_trans hlt ha_val
      have heq : rankCount w i d = rankCount w i k + (d - k) := by
        unfold rankCount
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hfilt, Nat.card_Ico]
      have hsub : rankCount w i k = rankCount w i d - (d - k) := by omega
      rw [hsub]
      exact hrel i hi
    · have hzero : rankCount w i k = 0 := by omega
      rw [hzero]
      exact Nat.zero_le _
