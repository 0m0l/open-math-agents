import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1.H1 := by
  intro s t A ht hA
  let count := fun n : ℕ => (s.filter (fun k => n ∈ A k)).card
  obtain ⟨n, hn, hmax⟩ := exists_max_image t count ht
  refine ⟨n, hn, ?_⟩
  calc
    ∑ k ∈ s, (A k).card = ∑ k ∈ s, ∑ m ∈ t, if m ∈ A k then 1 else 0 := by
      apply sum_congr rfl
      intro k hk
      have he : t.filter (fun m => m ∈ A k) = A k := by
        ext m
        exact mem_filter.trans ⟨And.right, fun hm => ⟨hA k hk hm, hm⟩⟩
      rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one]
    _ = ∑ m ∈ t, count m := by
      rw [sum_comm]
      simp [count, ← sum_filter]
    _ ≤ ∑ _m ∈ t, count n := sum_le_sum hmax
    _ = t.card * count n := by rw [sum_const, smul_eq_mul]
