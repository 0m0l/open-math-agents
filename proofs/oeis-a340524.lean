import OMAStatements.S_oeis_a340524

/-! Count the parts of each size and take the first difference of the totals. -/
-- Credit: @STARDUSTLC666
-- The fixed-part counting and removal-of-one arguments are adapted from our A340426 proof.

namespace PartitionPartCount

open Finset Nat.Partition OMA.S_oeis_a340524

private def partitions (n : ℕ) := Fintype.card n.Partition
private def occurrences (n d : ℕ) := ∑ p : n.Partition, p.parts.count d
private def residuals (n d : ℕ) :=
  ∑ j ∈ range n, if d ∣ n-j then partitions j else 0

private lemma erase_one {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    occurrences n d = occurrences (n-d) d + partitions (n-d) := by
  classical
  let e := partitionWithPartEquiv (n := n) hd hn
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun p : n.Partition => d ∈ p.parts) (fun p => p.parts.count d)
  rw [sum_eq_zero fun (p : {p : n.Partition // d ∉ p.parts}) _ => Multiset.count_eq_zero.mpr p.2,
    add_zero] at split
  rw [occurrences, ← split, ← e.symm.sum_comp]
  simp [e, occurrences, partitions, sum_add_distrib]

private lemma residual_step (m d : ℕ) (hd : 0 < d) :
    residuals (m+d) d = residuals m d + partitions m := by
  classical
  unfold residuals
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [show m+d-j = (m-j)+d by omega]
    simp
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
    · simp
    · intro j hj hj0
      have hjd := mem_range.mp hj
      have no : ¬ d ∣ d-j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp [show m+d-(m+j) = d-j by omega, no]

private lemma count_parts (n d : ℕ) (hd : 0 < d) : occurrences n d = residuals n d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : d ≤ n
    · rw [erase_one hd hn, ih (n-d) (by omega)]
      simpa [Nat.sub_add_cancel hn] using (residual_step (n-d) d hd).symm
    · rw [occurrences, residuals, sum_eq_zero fun p _ => Multiset.count_eq_zero.mpr
        fun h => hn (le_of_mem_parts h), sum_eq_zero fun j hj => ?_]
      have h := mem_range.mp hj
      simp [Nat.not_dvd_of_pos_of_lt (show 0 < n-j by omega) (show n-j < d by omega)]

-- At residual size j, each divisor of n-j contributes one copy of each partition of j.
private lemma total (n : ℕ) :
    A006128 n = ∑ j ∈ range n, (n-j).divisors.card * partitions j := by
  classical
  calc
    A006128 n = ∑ p : n.Partition, ∑ d ∈ Icc 1 n, p.parts.count d :=
      sum_congr rfl fun p _ => (Multiset.sum_count_eq_card
        fun d hd => mem_Icc.mpr ⟨p.parts_pos hd, le_of_mem_parts hd⟩).symm
    _ = ∑ d ∈ Icc 1 n, occurrences n d := sum_comm
    _ = ∑ d ∈ Icc 1 n, ∑ j ∈ range n, if d ∣ n-j then partitions j else 0 :=
      sum_congr rfl fun d hd => count_parts n d (mem_Icc.mp hd).1
    _ = ∑ j ∈ range n, ∑ d ∈ Icc 1 n, if d ∣ n-j then partitions j else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      have h := mem_range.mp hj
      rw [← sum_filter, show (Icc 1 n).filter (· ∣ n-j) = (n-j).divisors by
        ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        exact ⟨fun hu => ⟨hu.2, by omega⟩, fun hu => ⟨⟨Nat.pos_of_dvd_of_pos hu.1 (by omega),
          (Nat.le_of_dvd (by omega) hu.1).trans (by omega)⟩, hu.1⟩⟩]
      simp

-- The partitions containing a one are counted by deleting that one.
private lemma no_ones (j : ℕ) : partitions (j+1) = A002865 (j+1) + partitions j := by
  classical
  let e := partitionWithPartEquiv (n := j+1) (a := 1) (by omega) (by omega)
  have hc : (univ.filter fun p : (j+1).Partition => 1 ∈ p.parts).card = partitions j := by
    rw [← Fintype.card_subtype]
    simpa [partitions] using Fintype.card_congr e
  have h := univ.card_filter_add_card_filter_not (fun p : (j+1).Partition => 1 ∈ p.parts)
  rw [hc] at h
  simpa [A002865, partitions, add_comm] using h.symm

end PartitionPartCount

open Finset PartitionPartCount OMA.S_oeis_a340524

theorem OMA.solution : type_of% @OMA.S_oeis_a340524.main := by
  rintro (_ | m) hn
  · omega
  have base : A002865 0 = partitions 0 := by simp [A002865, partitions]
  have h : ∑ k ∈ Icc 1 (m+1), T (m+1) k = ∑ j ∈ range (m+1), (m+1-j).divisors.card * A002865 j := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    exact sum_congr (by simp) fun j hj => by simp [T, show m+1-(1+j)+1 = m+1-j by grind]
  rw [h, A138137, total, total, sum_range_succ' (fun j => (m+1-j).divisors.card * partitions j),
    sum_range_succ']
  simp [no_ones, base, Nat.mul_add, sum_add_distrib]
  omega
