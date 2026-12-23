import OMAReductions.R_oeis_a373633_R1

-- Step oeis-a373633.R1.H2: hypothesis H2 of reduction oeis-a373633.R1
-- Credit: @ehsanmok
-- Gap witnesses m found by a kernel-checked search over a short candidate list.

open OMA.S_oeis_a373633 Finset

theorem OMA.solution : OMA.R_oeis_a373633_R1.H2 := by
  have h : ∀ k < 479, ∃ m ∈ [2, 4, 8, 16, 32, 64, 128, 256, 512, 211, 435, 883, 993],
      m ≤ 1486748 - polygonal k ∧
      (∑ d ∈ (range (m + 1)).filter (· ∣ 1486748 - polygonal k), d) < m := by decide +kernel
  exact fun k hk => (h k hk).imp fun _ => And.right
