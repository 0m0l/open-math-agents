import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1

-- Step opg-strange-series.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction opg-strange-series.R1.H2.R1.H1.R1.H2.R1
-- Credit: @ryanchard

namespace OMA.Sol_opg_H1
open OMA.S_opg_strange_series

theorem step {a b c k : ℕ} (h : f a = b) (h2 : f^[k] b = c) : f^[k+1] a = c := by
  rw [Function.iterate_succ_apply, h, h2]

theorem traj327 (q : ℕ) : f^[18] (1024 * q + 327) = 6561 * q + 2105 := by
  have e0 : f (1024 * q + 327) = 3072 * q + 982 := by unfold f; split_ifs <;> omega
  have e1 : f (3072 * q + 982) = 1536 * q + 491 := by unfold f; split_ifs <;> omega
  have e2 : f (1536 * q + 491) = 4608 * q + 1474 := by unfold f; split_ifs <;> omega
  have e3 : f (4608 * q + 1474) = 2304 * q + 737 := by unfold f; split_ifs <;> omega
  have e4 : f (2304 * q + 737) = 6912 * q + 2212 := by unfold f; split_ifs <;> omega
  have e5 : f (6912 * q + 2212) = 3456 * q + 1106 := by unfold f; split_ifs <;> omega
  have e6 : f (3456 * q + 1106) = 1728 * q + 553 := by unfold f; split_ifs <;> omega
  have e7 : f (1728 * q + 553) = 5184 * q + 1660 := by unfold f; split_ifs <;> omega
  have e8 : f (5184 * q + 1660) = 2592 * q + 830 := by unfold f; split_ifs <;> omega
  have e9 : f (2592 * q + 830) = 1296 * q + 415 := by unfold f; split_ifs <;> omega
  have e10 : f (1296 * q + 415) = 3888 * q + 1246 := by unfold f; split_ifs <;> omega
  have e11 : f (3888 * q + 1246) = 1944 * q + 623 := by unfold f; split_ifs <;> omega
  have e12 : f (1944 * q + 623) = 5832 * q + 1870 := by unfold f; split_ifs <;> omega
  have e13 : f (5832 * q + 1870) = 2916 * q + 935 := by unfold f; split_ifs <;> omega
  have e14 : f (2916 * q + 935) = 8748 * q + 2806 := by unfold f; split_ifs <;> omega
  have e15 : f (8748 * q + 2806) = 4374 * q + 1403 := by unfold f; split_ifs <;> omega
  have e16 : f (4374 * q + 1403) = 13122 * q + 4210 := by unfold f; split_ifs <;> omega
  have e17 : f (13122 * q + 4210) = 6561 * q + 2105 := by unfold f; split_ifs <;> omega
  exact step e0 (step e1 (step e2 (step e3 (step e4 (step e5 (step e6 (step e7 (step e8 (step e9 (step e10 (step e11 (step e12 (step e13 (step e14 (step e15 (step e16 (step e17 (rfl))))))))))))))))))

theorem traj359 (q : ℕ) : f^[18] (1024 * q + 359) = 6561 * q + 2308 := by
  have e0 : f (1024 * q + 359) = 3072 * q + 1078 := by unfold f; split_ifs <;> omega
  have e1 : f (3072 * q + 1078) = 1536 * q + 539 := by unfold f; split_ifs <;> omega
  have e2 : f (1536 * q + 539) = 4608 * q + 1618 := by unfold f; split_ifs <;> omega
  have e3 : f (4608 * q + 1618) = 2304 * q + 809 := by unfold f; split_ifs <;> omega
  have e4 : f (2304 * q + 809) = 6912 * q + 2428 := by unfold f; split_ifs <;> omega
  have e5 : f (6912 * q + 2428) = 3456 * q + 1214 := by unfold f; split_ifs <;> omega
  have e6 : f (3456 * q + 1214) = 1728 * q + 607 := by unfold f; split_ifs <;> omega
  have e7 : f (1728 * q + 607) = 5184 * q + 1822 := by unfold f; split_ifs <;> omega
  have e8 : f (5184 * q + 1822) = 2592 * q + 911 := by unfold f; split_ifs <;> omega
  have e9 : f (2592 * q + 911) = 7776 * q + 2734 := by unfold f; split_ifs <;> omega
  have e10 : f (7776 * q + 2734) = 3888 * q + 1367 := by unfold f; split_ifs <;> omega
  have e11 : f (3888 * q + 1367) = 11664 * q + 4102 := by unfold f; split_ifs <;> omega
  have e12 : f (11664 * q + 4102) = 5832 * q + 2051 := by unfold f; split_ifs <;> omega
  have e13 : f (5832 * q + 2051) = 17496 * q + 6154 := by unfold f; split_ifs <;> omega
  have e14 : f (17496 * q + 6154) = 8748 * q + 3077 := by unfold f; split_ifs <;> omega
  have e15 : f (8748 * q + 3077) = 26244 * q + 9232 := by unfold f; split_ifs <;> omega
  have e16 : f (26244 * q + 9232) = 13122 * q + 4616 := by unfold f; split_ifs <;> omega
  have e17 : f (13122 * q + 4616) = 6561 * q + 2308 := by unfold f; split_ifs <;> omega
  exact step e0 (step e1 (step e2 (step e3 (step e4 (step e5 (step e6 (step e7 (step e8 (step e9 (step e10 (step e11 (step e12 (step e13 (step e14 (step e15 (step e16 (step e17 (rfl))))))))))))))))))

theorem traj487 (q : ℕ) : f^[17] (1024 * q + 487) = 2187 * q + 1043 := by
  have e0 : f (1024 * q + 487) = 3072 * q + 1462 := by unfold f; split_ifs <;> omega
  have e1 : f (3072 * q + 1462) = 1536 * q + 731 := by unfold f; split_ifs <;> omega
  have e2 : f (1536 * q + 731) = 4608 * q + 2194 := by unfold f; split_ifs <;> omega
  have e3 : f (4608 * q + 2194) = 2304 * q + 1097 := by unfold f; split_ifs <;> omega
  have e4 : f (2304 * q + 1097) = 6912 * q + 3292 := by unfold f; split_ifs <;> omega
  have e5 : f (6912 * q + 3292) = 3456 * q + 1646 := by unfold f; split_ifs <;> omega
  have e6 : f (3456 * q + 1646) = 1728 * q + 823 := by unfold f; split_ifs <;> omega
  have e7 : f (1728 * q + 823) = 5184 * q + 2470 := by unfold f; split_ifs <;> omega
  have e8 : f (5184 * q + 2470) = 2592 * q + 1235 := by unfold f; split_ifs <;> omega
  have e9 : f (2592 * q + 1235) = 7776 * q + 3706 := by unfold f; split_ifs <;> omega
  have e10 : f (7776 * q + 3706) = 3888 * q + 1853 := by unfold f; split_ifs <;> omega
  have e11 : f (3888 * q + 1853) = 11664 * q + 5560 := by unfold f; split_ifs <;> omega
  have e12 : f (11664 * q + 5560) = 5832 * q + 2780 := by unfold f; split_ifs <;> omega
  have e13 : f (5832 * q + 2780) = 2916 * q + 1390 := by unfold f; split_ifs <;> omega
  have e14 : f (2916 * q + 1390) = 1458 * q + 695 := by unfold f; split_ifs <;> omega
  have e15 : f (1458 * q + 695) = 4374 * q + 2086 := by unfold f; split_ifs <;> omega
  have e16 : f (4374 * q + 2086) = 2187 * q + 1043 := by unfold f; split_ifs <;> omega
  exact step e0 (step e1 (step e2 (step e3 (step e4 (step e5 (step e6 (step e7 (step e8 (step e9 (step e10 (step e11 (step e12 (step e13 (step e14 (step e15 (step e16 (rfl)))))))))))))))))

end OMA.Sol_opg_H1

open OMA.S_opg_strange_series in
theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨hA, hB, hC⟩ n _ _ hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hn : n = 1024 * (n / 1024) + n % 1024 := (Nat.div_add_mod n 1024).symm
  rcases hmem with h | h | h <;> rw [h] at hn <;> rw [hn]
  · obtain ⟨k, hk⟩ := hA (n / 1024)
    exact ⟨k + 18, by rw [Function.iterate_add_apply, OMA.Sol_opg_H1.traj327]; exact hk⟩
  · obtain ⟨k, hk⟩ := hB (n / 1024)
    exact ⟨k + 18, by rw [Function.iterate_add_apply, OMA.Sol_opg_H1.traj359]; exact hk⟩
  · obtain ⟨k, hk⟩ := hC (n / 1024)
    exact ⟨k + 17, by rw [Function.iterate_add_apply, OMA.Sol_opg_H1.traj487]; exact hk⟩
