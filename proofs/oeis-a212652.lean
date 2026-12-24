import OMAStatements.S_oeis_a212652

open OMA.S_oeis_a212652 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a212652.main := fun n hn => by
  have isum (k m : ℕ) (h : k ≤ m) : (∑ j ∈ Icc (k + 1) m, j) = tri m - tri k := by
    rw [← Ico_add_one_right_eq_Icc]
    have ht := sum_range_add_sum_Ico (fun j : ℕ => j) (Nat.succ_le_succ h)
    change tri k + (∑ j ∈ Ico (k + 1) (m + 1), j) = tri m at ht; omega
  have ri (m : ℕ) : n ∈ rawRow m ↔ admissible n m := by
    unfold rawRow admissible; rw [mem_image]; constructor
    · rintro ⟨c, hc, hv⟩; have := mem_Icc.mp hc; exact ⟨by omega, m - c, Nat.sub_le _ _, hv.symm⟩
    · rintro ⟨_, k, hk, he⟩; have := lt_of_le_of_ne hk (by rintro rfl; simp at he; omega)
      exact ⟨m - k, mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩, by simpa only [Nat.sub_sub_self hk] using he.symm⟩
  have li (m : ℕ) : m ∈ largestParts n ↔ admissible n m := by
    constructor
    · rintro ⟨l, hl, hlm, hs⟩; have he := isum (l - 1) m (by omega); rw [show l - 1 + 1 = l by omega] at he
      exact ⟨by omega, l - 1, by omega, hs.symm.trans he⟩
    · rintro ⟨_, k, hk, he⟩; have := lt_of_le_of_ne hk (by rintro rfl; simp at he; omega)
      exact ⟨k + 1, by omega, by omega, (isum k m hk).trans he.symm⟩
  have ha : admissible n (a n) := Nat.sInf_mem (s := {m | admissible n m}) ⟨n, by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; refine ⟨by omega, k, by omega, ?_⟩
    simp only [tri, sum_range_succ]; omega⟩
  have mn m (hm : admissible n m) : a n ≤ m := Nat.sInf_le (s := {m | admissible n m}) hm
  refine ⟨?_, (li _).mpr ha, fun m hm => mn m ((li m).mp hm)⟩
  rw [freshRow, mem_sdiff, mem_biUnion]
  exact ⟨(ri _).mpr ha, fun ⟨r, hr, hraw⟩ => (not_lt_of_ge (mn r ((ri r).mp hraw))) (mem_range.mp hr)⟩
