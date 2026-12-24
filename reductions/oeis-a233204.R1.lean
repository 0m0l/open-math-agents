import OMAStatements.S_oeis_a233204

-- Reduction oeis-a233204.R1
-- Credit: @kimihiro64

namespace OMA.R_oeis_a233204_R1

private theorem countSkip (a k : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+k → ¬ i.Prime) :
    Nat.count Nat.Prime (a+k) = Nat.count Nat.Prime a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ]
    have hlast : ¬ (a+k).Prime := h _ (by omega) (by omega)
    rw [if_neg hlast, add_zero]
    exact ih (fun i ha hb => h i ha (by omega))

private theorem countNext {p q : ℕ} (hpq : p < q) (hp : p.Prime)
    (h : ∀ i : ℕ, p < i → i < q → ¬ i.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  let k := q-(p+1)
  have he : p+1+k = q := by dsimp [k]; omega
  have hskip := countSkip (p+1) k (fun i ha hb => h i (by omega) (by omega))
  rw [he, Nat.count_succ] at hskip
  simpa only [if_pos hp] using hskip

private theorem c1 : Nat.count Nat.Prime 2 = 0 := by decide

private theorem p1 : (2 : ℕ).Prime := by norm_num
private theorem p2 : (3 : ℕ).Prime := by norm_num
private theorem c2 : Nat.count Nat.Prime 3 = 1 := by
  have hg : ∀ j : ℕ, 2 < j → j < 3 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c1] using (countNext (p := 2) (q := 3) (by decide) p1 hg)
private theorem p3 : (5 : ℕ).Prime := by norm_num
private theorem c3 : Nat.count Nat.Prime 5 = 2 := by
  have hg : ∀ j : ℕ, 3 < j → j < 5 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c2] using (countNext (p := 3) (q := 5) (by decide) p2 hg)
private theorem p4 : (7 : ℕ).Prime := by norm_num
private theorem c4 : Nat.count Nat.Prime 7 = 3 := by
  have hg : ∀ j : ℕ, 5 < j → j < 7 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c3] using (countNext (p := 5) (q := 7) (by decide) p3 hg)
private theorem p5 : (11 : ℕ).Prime := by norm_num
private theorem c5 : Nat.count Nat.Prime 11 = 4 := by
  have hg : ∀ j : ℕ, 7 < j → j < 11 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c4] using (countNext (p := 7) (q := 11) (by decide) p4 hg)
private theorem p6 : (13 : ℕ).Prime := by norm_num
private theorem c6 : Nat.count Nat.Prime 13 = 5 := by
  have hg : ∀ j : ℕ, 11 < j → j < 13 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c5] using (countNext (p := 11) (q := 13) (by decide) p5 hg)
private theorem p7 : (17 : ℕ).Prime := by norm_num
private theorem c7 : Nat.count Nat.Prime 17 = 6 := by
  have hg : ∀ j : ℕ, 13 < j → j < 17 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c6] using (countNext (p := 13) (q := 17) (by decide) p6 hg)
private theorem p8 : (19 : ℕ).Prime := by norm_num
private theorem c8 : Nat.count Nat.Prime 19 = 7 := by
  have hg : ∀ j : ℕ, 17 < j → j < 19 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c7] using (countNext (p := 17) (q := 19) (by decide) p7 hg)
private theorem p9 : (23 : ℕ).Prime := by norm_num
private theorem c9 : Nat.count Nat.Prime 23 = 8 := by
  have hg : ∀ j : ℕ, 19 < j → j < 23 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c8] using (countNext (p := 19) (q := 23) (by decide) p8 hg)
private theorem p10 : (29 : ℕ).Prime := by norm_num
private theorem c10 : Nat.count Nat.Prime 29 = 9 := by
  have hg : ∀ j : ℕ, 23 < j → j < 29 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c9] using (countNext (p := 23) (q := 29) (by decide) p9 hg)
private theorem p11 : (31 : ℕ).Prime := by norm_num
private theorem c11 : Nat.count Nat.Prime 31 = 10 := by
  have hg : ∀ j : ℕ, 29 < j → j < 31 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c10] using (countNext (p := 29) (q := 31) (by decide) p10 hg)
private theorem p12 : (37 : ℕ).Prime := by norm_num
private theorem c12 : Nat.count Nat.Prime 37 = 11 := by
  have hg : ∀ j : ℕ, 31 < j → j < 37 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c11] using (countNext (p := 31) (q := 37) (by decide) p11 hg)
private theorem p13 : (41 : ℕ).Prime := by norm_num
private theorem c13 : Nat.count Nat.Prime 41 = 12 := by
  have hg : ∀ j : ℕ, 37 < j → j < 41 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c12] using (countNext (p := 37) (q := 41) (by decide) p12 hg)
private theorem p14 : (43 : ℕ).Prime := by norm_num
private theorem c14 : Nat.count Nat.Prime 43 = 13 := by
  have hg : ∀ j : ℕ, 41 < j → j < 43 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c13] using (countNext (p := 41) (q := 43) (by decide) p13 hg)
private theorem p15 : (47 : ℕ).Prime := by norm_num
private theorem c15 : Nat.count Nat.Prime 47 = 14 := by
  have hg : ∀ j : ℕ, 43 < j → j < 47 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c14] using (countNext (p := 43) (q := 47) (by decide) p14 hg)
private theorem p16 : (53 : ℕ).Prime := by norm_num
private theorem c16 : Nat.count Nat.Prime 53 = 15 := by
  have hg : ∀ j : ℕ, 47 < j → j < 53 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c15] using (countNext (p := 47) (q := 53) (by decide) p15 hg)
private theorem p17 : (59 : ℕ).Prime := by norm_num
private theorem c17 : Nat.count Nat.Prime 59 = 16 := by
  have hg : ∀ j : ℕ, 53 < j → j < 59 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c16] using (countNext (p := 53) (q := 59) (by decide) p16 hg)
private theorem p18 : (61 : ℕ).Prime := by norm_num
private theorem c18 : Nat.count Nat.Prime 61 = 17 := by
  have hg : ∀ j : ℕ, 59 < j → j < 61 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c17] using (countNext (p := 59) (q := 61) (by decide) p17 hg)
private theorem p19 : (67 : ℕ).Prime := by norm_num
private theorem c19 : Nat.count Nat.Prime 67 = 18 := by
  have hg : ∀ j : ℕ, 61 < j → j < 67 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c18] using (countNext (p := 61) (q := 67) (by decide) p18 hg)
private theorem p20 : (71 : ℕ).Prime := by norm_num
private theorem c20 : Nat.count Nat.Prime 71 = 19 := by
  have hg : ∀ j : ℕ, 67 < j → j < 71 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c19] using (countNext (p := 67) (q := 71) (by decide) p19 hg)
private theorem p21 : (73 : ℕ).Prime := by norm_num
private theorem c21 : Nat.count Nat.Prime 73 = 20 := by
  have hg : ∀ j : ℕ, 71 < j → j < 73 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c20] using (countNext (p := 71) (q := 73) (by decide) p20 hg)
private theorem p22 : (79 : ℕ).Prime := by norm_num
private theorem c22 : Nat.count Nat.Prime 79 = 21 := by
  have hg : ∀ j : ℕ, 73 < j → j < 79 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c21] using (countNext (p := 73) (q := 79) (by decide) p21 hg)
private theorem p23 : (83 : ℕ).Prime := by norm_num
private theorem c23 : Nat.count Nat.Prime 83 = 22 := by
  have hg : ∀ j : ℕ, 79 < j → j < 83 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c22] using (countNext (p := 79) (q := 83) (by decide) p22 hg)
private theorem p24 : (89 : ℕ).Prime := by norm_num
private theorem c24 : Nat.count Nat.Prime 89 = 23 := by
  have hg : ∀ j : ℕ, 83 < j → j < 89 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c23] using (countNext (p := 83) (q := 89) (by decide) p23 hg)
private theorem p25 : (97 : ℕ).Prime := by norm_num
private theorem c25 : Nat.count Nat.Prime 97 = 24 := by
  have hg : ∀ j : ℕ, 89 < j → j < 97 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c24] using (countNext (p := 89) (q := 97) (by decide) p24 hg)
private theorem p26 : (101 : ℕ).Prime := by norm_num
private theorem c26 : Nat.count Nat.Prime 101 = 25 := by
  have hg : ∀ j : ℕ, 97 < j → j < 101 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c25] using (countNext (p := 97) (q := 101) (by decide) p25 hg)
private theorem p27 : (103 : ℕ).Prime := by norm_num
private theorem c27 : Nat.count Nat.Prime 103 = 26 := by
  have hg : ∀ j : ℕ, 101 < j → j < 103 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c26] using (countNext (p := 101) (q := 103) (by decide) p26 hg)
private theorem p28 : (107 : ℕ).Prime := by norm_num
private theorem c28 : Nat.count Nat.Prime 107 = 27 := by
  have hg : ∀ j : ℕ, 103 < j → j < 107 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c27] using (countNext (p := 103) (q := 107) (by decide) p27 hg)
private theorem p29 : (109 : ℕ).Prime := by norm_num
private theorem c29 : Nat.count Nat.Prime 109 = 28 := by
  have hg : ∀ j : ℕ, 107 < j → j < 109 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c28] using (countNext (p := 107) (q := 109) (by decide) p28 hg)
private theorem p30 : (113 : ℕ).Prime := by norm_num
private theorem c30 : Nat.count Nat.Prime 113 = 29 := by
  have hg : ∀ j : ℕ, 109 < j → j < 113 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c29] using (countNext (p := 109) (q := 113) (by decide) p29 hg)
private theorem p31 : (127 : ℕ).Prime := by norm_num
private theorem c31 : Nat.count Nat.Prime 127 = 30 := by
  have hg : ∀ j : ℕ, 113 < j → j < 127 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c30] using (countNext (p := 113) (q := 127) (by decide) p30 hg)
private theorem p32 : (131 : ℕ).Prime := by norm_num
private theorem c32 : Nat.count Nat.Prime 131 = 31 := by
  have hg : ∀ j : ℕ, 127 < j → j < 131 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c31] using (countNext (p := 127) (q := 131) (by decide) p31 hg)
private theorem p33 : (137 : ℕ).Prime := by norm_num
private theorem c33 : Nat.count Nat.Prime 137 = 32 := by
  have hg : ∀ j : ℕ, 131 < j → j < 137 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c32] using (countNext (p := 131) (q := 137) (by decide) p32 hg)
private theorem p34 : (139 : ℕ).Prime := by norm_num
private theorem c34 : Nat.count Nat.Prime 139 = 33 := by
  have hg : ∀ j : ℕ, 137 < j → j < 139 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c33] using (countNext (p := 137) (q := 139) (by decide) p33 hg)
private theorem p35 : (149 : ℕ).Prime := by norm_num
private theorem c35 : Nat.count Nat.Prime 149 = 34 := by
  have hg : ∀ j : ℕ, 139 < j → j < 149 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c34] using (countNext (p := 139) (q := 149) (by decide) p34 hg)
private theorem p36 : (151 : ℕ).Prime := by norm_num
private theorem c36 : Nat.count Nat.Prime 151 = 35 := by
  have hg : ∀ j : ℕ, 149 < j → j < 151 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c35] using (countNext (p := 149) (q := 151) (by decide) p35 hg)
private theorem p37 : (157 : ℕ).Prime := by norm_num
private theorem c37 : Nat.count Nat.Prime 157 = 36 := by
  have hg : ∀ j : ℕ, 151 < j → j < 157 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c36] using (countNext (p := 151) (q := 157) (by decide) p36 hg)
private theorem p38 : (163 : ℕ).Prime := by norm_num
private theorem c38 : Nat.count Nat.Prime 163 = 37 := by
  have hg : ∀ j : ℕ, 157 < j → j < 163 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c37] using (countNext (p := 157) (q := 163) (by decide) p37 hg)
private theorem p39 : (167 : ℕ).Prime := by norm_num
private theorem c39 : Nat.count Nat.Prime 167 = 38 := by
  have hg : ∀ j : ℕ, 163 < j → j < 167 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c38] using (countNext (p := 163) (q := 167) (by decide) p38 hg)
private theorem p40 : (173 : ℕ).Prime := by norm_num
private theorem c40 : Nat.count Nat.Prime 173 = 39 := by
  have hg : ∀ j : ℕ, 167 < j → j < 173 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c39] using (countNext (p := 167) (q := 173) (by decide) p39 hg)
private theorem p41 : (179 : ℕ).Prime := by norm_num
private theorem c41 : Nat.count Nat.Prime 179 = 40 := by
  have hg : ∀ j : ℕ, 173 < j → j < 179 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c40] using (countNext (p := 173) (q := 179) (by decide) p40 hg)
private theorem p42 : (181 : ℕ).Prime := by norm_num
private theorem c42 : Nat.count Nat.Prime 181 = 41 := by
  have hg : ∀ j : ℕ, 179 < j → j < 181 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c41] using (countNext (p := 179) (q := 181) (by decide) p41 hg)
private theorem p43 : (191 : ℕ).Prime := by norm_num
private theorem c43 : Nat.count Nat.Prime 191 = 42 := by
  have hg : ∀ j : ℕ, 181 < j → j < 191 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c42] using (countNext (p := 181) (q := 191) (by decide) p42 hg)
private theorem p44 : (193 : ℕ).Prime := by norm_num
private theorem c44 : Nat.count Nat.Prime 193 = 43 := by
  have hg : ∀ j : ℕ, 191 < j → j < 193 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c43] using (countNext (p := 191) (q := 193) (by decide) p43 hg)
private theorem p45 : (197 : ℕ).Prime := by norm_num
private theorem c45 : Nat.count Nat.Prime 197 = 44 := by
  have hg : ∀ j : ℕ, 193 < j → j < 197 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c44] using (countNext (p := 193) (q := 197) (by decide) p44 hg)
private theorem p46 : (199 : ℕ).Prime := by norm_num
private theorem c46 : Nat.count Nat.Prime 199 = 45 := by
  have hg : ∀ j : ℕ, 197 < j → j < 199 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c45] using (countNext (p := 197) (q := 199) (by decide) p45 hg)
private theorem p47 : (211 : ℕ).Prime := by norm_num
private theorem c47 : Nat.count Nat.Prime 211 = 46 := by
  have hg : ∀ j : ℕ, 199 < j → j < 211 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c46] using (countNext (p := 199) (q := 211) (by decide) p46 hg)
private theorem p48 : (223 : ℕ).Prime := by norm_num
private theorem c48 : Nat.count Nat.Prime 223 = 47 := by
  have hg : ∀ j : ℕ, 211 < j → j < 223 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c47] using (countNext (p := 211) (q := 223) (by decide) p47 hg)
private theorem p49 : (227 : ℕ).Prime := by norm_num
private theorem c49 : Nat.count Nat.Prime 227 = 48 := by
  have hg : ∀ j : ℕ, 223 < j → j < 227 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c48] using (countNext (p := 223) (q := 227) (by decide) p48 hg)
private theorem p50 : (229 : ℕ).Prime := by norm_num
private theorem c50 : Nat.count Nat.Prime 229 = 49 := by
  have hg : ∀ j : ℕ, 227 < j → j < 229 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c49] using (countNext (p := 227) (q := 229) (by decide) p49 hg)
private theorem p51 : (233 : ℕ).Prime := by norm_num
private theorem c51 : Nat.count Nat.Prime 233 = 50 := by
  have hg : ∀ j : ℕ, 229 < j → j < 233 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c50] using (countNext (p := 229) (q := 233) (by decide) p50 hg)
private theorem p52 : (239 : ℕ).Prime := by norm_num
private theorem c52 : Nat.count Nat.Prime 239 = 51 := by
  have hg : ∀ j : ℕ, 233 < j → j < 239 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c51] using (countNext (p := 233) (q := 239) (by decide) p51 hg)
private theorem p53 : (241 : ℕ).Prime := by norm_num
private theorem c53 : Nat.count Nat.Prime 241 = 52 := by
  have hg : ∀ j : ℕ, 239 < j → j < 241 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c52] using (countNext (p := 239) (q := 241) (by decide) p52 hg)
private theorem p54 : (251 : ℕ).Prime := by norm_num
private theorem c54 : Nat.count Nat.Prime 251 = 53 := by
  have hg : ∀ j : ℕ, 241 < j → j < 251 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c53] using (countNext (p := 241) (q := 251) (by decide) p53 hg)
private theorem p55 : (257 : ℕ).Prime := by norm_num
private theorem c55 : Nat.count Nat.Prime 257 = 54 := by
  have hg : ∀ j : ℕ, 251 < j → j < 257 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c54] using (countNext (p := 251) (q := 257) (by decide) p54 hg)
private theorem p56 : (263 : ℕ).Prime := by norm_num
private theorem c56 : Nat.count Nat.Prime 263 = 55 := by
  have hg : ∀ j : ℕ, 257 < j → j < 263 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c55] using (countNext (p := 257) (q := 263) (by decide) p55 hg)
private theorem p57 : (269 : ℕ).Prime := by norm_num
private theorem c57 : Nat.count Nat.Prime 269 = 56 := by
  have hg : ∀ j : ℕ, 263 < j → j < 269 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c56] using (countNext (p := 263) (q := 269) (by decide) p56 hg)
private theorem p58 : (271 : ℕ).Prime := by norm_num
private theorem c58 : Nat.count Nat.Prime 271 = 57 := by
  have hg : ∀ j : ℕ, 269 < j → j < 271 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c57] using (countNext (p := 269) (q := 271) (by decide) p57 hg)
private theorem p59 : (277 : ℕ).Prime := by norm_num
private theorem c59 : Nat.count Nat.Prime 277 = 58 := by
  have hg : ∀ j : ℕ, 271 < j → j < 277 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c58] using (countNext (p := 271) (q := 277) (by decide) p58 hg)
private theorem p60 : (281 : ℕ).Prime := by norm_num
private theorem c60 : Nat.count Nat.Prime 281 = 59 := by
  have hg : ∀ j : ℕ, 277 < j → j < 281 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c59] using (countNext (p := 277) (q := 281) (by decide) p59 hg)
private theorem p61 : (283 : ℕ).Prime := by norm_num
private theorem c61 : Nat.count Nat.Prime 283 = 60 := by
  have hg : ∀ j : ℕ, 281 < j → j < 283 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c60] using (countNext (p := 281) (q := 283) (by decide) p60 hg)
private theorem p62 : (293 : ℕ).Prime := by norm_num
private theorem c62 : Nat.count Nat.Prime 293 = 61 := by
  have hg : ∀ j : ℕ, 283 < j → j < 293 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c61] using (countNext (p := 283) (q := 293) (by decide) p61 hg)
private theorem p63 : (307 : ℕ).Prime := by norm_num
private theorem c63 : Nat.count Nat.Prime 307 = 62 := by
  have hg : ∀ j : ℕ, 293 < j → j < 307 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c62] using (countNext (p := 293) (q := 307) (by decide) p62 hg)
private theorem p64 : (311 : ℕ).Prime := by norm_num
private theorem c64 : Nat.count Nat.Prime 311 = 63 := by
  have hg : ∀ j : ℕ, 307 < j → j < 311 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c63] using (countNext (p := 307) (q := 311) (by decide) p63 hg)
private theorem p65 : (313 : ℕ).Prime := by norm_num
private theorem c65 : Nat.count Nat.Prime 313 = 64 := by
  have hg : ∀ j : ℕ, 311 < j → j < 313 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c64] using (countNext (p := 311) (q := 313) (by decide) p64 hg)
private theorem p66 : (317 : ℕ).Prime := by norm_num
private theorem c66 : Nat.count Nat.Prime 317 = 65 := by
  have hg : ∀ j : ℕ, 313 < j → j < 317 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c65] using (countNext (p := 313) (q := 317) (by decide) p65 hg)
private theorem p67 : (331 : ℕ).Prime := by norm_num
private theorem c67 : Nat.count Nat.Prime 331 = 66 := by
  have hg : ∀ j : ℕ, 317 < j → j < 331 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c66] using (countNext (p := 317) (q := 331) (by decide) p66 hg)
private theorem p68 : (337 : ℕ).Prime := by norm_num
private theorem c68 : Nat.count Nat.Prime 337 = 67 := by
  have hg : ∀ j : ℕ, 331 < j → j < 337 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c67] using (countNext (p := 331) (q := 337) (by decide) p67 hg)
private theorem p69 : (347 : ℕ).Prime := by norm_num
private theorem c69 : Nat.count Nat.Prime 347 = 68 := by
  have hg : ∀ j : ℕ, 337 < j → j < 347 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c68] using (countNext (p := 337) (q := 347) (by decide) p68 hg)
private theorem p70 : (349 : ℕ).Prime := by norm_num
private theorem c70 : Nat.count Nat.Prime 349 = 69 := by
  have hg : ∀ j : ℕ, 347 < j → j < 349 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c69] using (countNext (p := 347) (q := 349) (by decide) p69 hg)
private theorem p71 : (353 : ℕ).Prime := by norm_num
private theorem c71 : Nat.count Nat.Prime 353 = 70 := by
  have hg : ∀ j : ℕ, 349 < j → j < 353 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c70] using (countNext (p := 349) (q := 353) (by decide) p70 hg)
private theorem p72 : (359 : ℕ).Prime := by norm_num
private theorem c72 : Nat.count Nat.Prime 359 = 71 := by
  have hg : ∀ j : ℕ, 353 < j → j < 359 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c71] using (countNext (p := 353) (q := 359) (by decide) p71 hg)
private theorem p73 : (367 : ℕ).Prime := by norm_num
private theorem c73 : Nat.count Nat.Prime 367 = 72 := by
  have hg : ∀ j : ℕ, 359 < j → j < 367 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c72] using (countNext (p := 359) (q := 367) (by decide) p72 hg)
private theorem p74 : (373 : ℕ).Prime := by norm_num
private theorem c74 : Nat.count Nat.Prime 373 = 73 := by
  have hg : ∀ j : ℕ, 367 < j → j < 373 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c73] using (countNext (p := 367) (q := 373) (by decide) p73 hg)
private theorem p75 : (379 : ℕ).Prime := by norm_num
private theorem c75 : Nat.count Nat.Prime 379 = 74 := by
  have hg : ∀ j : ℕ, 373 < j → j < 379 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c74] using (countNext (p := 373) (q := 379) (by decide) p74 hg)
private theorem p76 : (383 : ℕ).Prime := by norm_num
private theorem c76 : Nat.count Nat.Prime 383 = 75 := by
  have hg : ∀ j : ℕ, 379 < j → j < 383 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c75] using (countNext (p := 379) (q := 383) (by decide) p75 hg)
private theorem p77 : (389 : ℕ).Prime := by norm_num
private theorem c77 : Nat.count Nat.Prime 389 = 76 := by
  have hg : ∀ j : ℕ, 383 < j → j < 389 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c76] using (countNext (p := 383) (q := 389) (by decide) p76 hg)
private theorem p78 : (397 : ℕ).Prime := by norm_num
private theorem c78 : Nat.count Nat.Prime 397 = 77 := by
  have hg : ∀ j : ℕ, 389 < j → j < 397 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c77] using (countNext (p := 389) (q := 397) (by decide) p77 hg)
private theorem p79 : (401 : ℕ).Prime := by norm_num
private theorem c79 : Nat.count Nat.Prime 401 = 78 := by
  have hg : ∀ j : ℕ, 397 < j → j < 401 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c78] using (countNext (p := 397) (q := 401) (by decide) p78 hg)
private theorem p80 : (409 : ℕ).Prime := by norm_num
private theorem c80 : Nat.count Nat.Prime 409 = 79 := by
  have hg : ∀ j : ℕ, 401 < j → j < 409 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c79] using (countNext (p := 401) (q := 409) (by decide) p79 hg)
private theorem p81 : (419 : ℕ).Prime := by norm_num
private theorem c81 : Nat.count Nat.Prime 419 = 80 := by
  have hg : ∀ j : ℕ, 409 < j → j < 419 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c80] using (countNext (p := 409) (q := 419) (by decide) p80 hg)
private theorem p82 : (421 : ℕ).Prime := by norm_num
private theorem c82 : Nat.count Nat.Prime 421 = 81 := by
  have hg : ∀ j : ℕ, 419 < j → j < 421 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c81] using (countNext (p := 419) (q := 421) (by decide) p81 hg)
private theorem p83 : (431 : ℕ).Prime := by norm_num
private theorem c83 : Nat.count Nat.Prime 431 = 82 := by
  have hg : ∀ j : ℕ, 421 < j → j < 431 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c82] using (countNext (p := 421) (q := 431) (by decide) p82 hg)
private theorem p84 : (433 : ℕ).Prime := by norm_num
private theorem c84 : Nat.count Nat.Prime 433 = 83 := by
  have hg : ∀ j : ℕ, 431 < j → j < 433 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c83] using (countNext (p := 431) (q := 433) (by decide) p83 hg)
private theorem p85 : (439 : ℕ).Prime := by norm_num
private theorem c85 : Nat.count Nat.Prime 439 = 84 := by
  have hg : ∀ j : ℕ, 433 < j → j < 439 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c84] using (countNext (p := 433) (q := 439) (by decide) p84 hg)
private theorem p86 : (443 : ℕ).Prime := by norm_num
private theorem c86 : Nat.count Nat.Prime 443 = 85 := by
  have hg : ∀ j : ℕ, 439 < j → j < 443 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c85] using (countNext (p := 439) (q := 443) (by decide) p85 hg)
private theorem p87 : (449 : ℕ).Prime := by norm_num
private theorem c87 : Nat.count Nat.Prime 449 = 86 := by
  have hg : ∀ j : ℕ, 443 < j → j < 449 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c86] using (countNext (p := 443) (q := 449) (by decide) p86 hg)
private theorem p88 : (457 : ℕ).Prime := by norm_num
private theorem c88 : Nat.count Nat.Prime 457 = 87 := by
  have hg : ∀ j : ℕ, 449 < j → j < 457 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c87] using (countNext (p := 449) (q := 457) (by decide) p87 hg)
private theorem p89 : (461 : ℕ).Prime := by norm_num
private theorem c89 : Nat.count Nat.Prime 461 = 88 := by
  have hg : ∀ j : ℕ, 457 < j → j < 461 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c88] using (countNext (p := 457) (q := 461) (by decide) p88 hg)
private theorem p90 : (463 : ℕ).Prime := by norm_num
private theorem c90 : Nat.count Nat.Prime 463 = 89 := by
  have hg : ∀ j : ℕ, 461 < j → j < 463 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c89] using (countNext (p := 461) (q := 463) (by decide) p89 hg)
private theorem p91 : (467 : ℕ).Prime := by norm_num
private theorem c91 : Nat.count Nat.Prime 467 = 90 := by
  have hg : ∀ j : ℕ, 463 < j → j < 467 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c90] using (countNext (p := 463) (q := 467) (by decide) p90 hg)
private theorem p92 : (479 : ℕ).Prime := by norm_num
private theorem c92 : Nat.count Nat.Prime 479 = 91 := by
  have hg : ∀ j : ℕ, 467 < j → j < 479 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c91] using (countNext (p := 467) (q := 479) (by decide) p91 hg)
private theorem p93 : (487 : ℕ).Prime := by norm_num
private theorem c93 : Nat.count Nat.Prime 487 = 92 := by
  have hg : ∀ j : ℕ, 479 < j → j < 487 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c92] using (countNext (p := 479) (q := 487) (by decide) p92 hg)
private theorem p94 : (491 : ℕ).Prime := by norm_num
private theorem c94 : Nat.count Nat.Prime 491 = 93 := by
  have hg : ∀ j : ℕ, 487 < j → j < 491 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c93] using (countNext (p := 487) (q := 491) (by decide) p93 hg)
private theorem p95 : (499 : ℕ).Prime := by norm_num
private theorem c95 : Nat.count Nat.Prime 499 = 94 := by
  have hg : ∀ j : ℕ, 491 < j → j < 499 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c94] using (countNext (p := 491) (q := 499) (by decide) p94 hg)
private theorem p96 : (503 : ℕ).Prime := by norm_num
private theorem c96 : Nat.count Nat.Prime 503 = 95 := by
  have hg : ∀ j : ℕ, 499 < j → j < 503 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c95] using (countNext (p := 499) (q := 503) (by decide) p95 hg)
private theorem p97 : (509 : ℕ).Prime := by norm_num
private theorem c97 : Nat.count Nat.Prime 509 = 96 := by
  have hg : ∀ j : ℕ, 503 < j → j < 509 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c96] using (countNext (p := 503) (q := 509) (by decide) p96 hg)
private theorem p98 : (521 : ℕ).Prime := by norm_num
private theorem c98 : Nat.count Nat.Prime 521 = 97 := by
  have hg : ∀ j : ℕ, 509 < j → j < 521 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c97] using (countNext (p := 509) (q := 521) (by decide) p97 hg)
private theorem p99 : (523 : ℕ).Prime := by norm_num
private theorem c99 : Nat.count Nat.Prime 523 = 98 := by
  have hg : ∀ j : ℕ, 521 < j → j < 523 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c98] using (countNext (p := 521) (q := 523) (by decide) p98 hg)
private theorem p100 : (541 : ℕ).Prime := by norm_num
private theorem c100 : Nat.count Nat.Prime 541 = 99 := by
  have hg : ∀ j : ℕ, 523 < j → j < 541 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c99] using (countNext (p := 523) (q := 541) (by decide) p99 hg)
private theorem p101 : (547 : ℕ).Prime := by norm_num
private theorem c101 : Nat.count Nat.Prime 547 = 100 := by
  have hg : ∀ j : ℕ, 541 < j → j < 547 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c100] using (countNext (p := 541) (q := 547) (by decide) p100 hg)
private theorem p102 : (557 : ℕ).Prime := by norm_num
private theorem c102 : Nat.count Nat.Prime 557 = 101 := by
  have hg : ∀ j : ℕ, 547 < j → j < 557 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c101] using (countNext (p := 547) (q := 557) (by decide) p101 hg)
private theorem p103 : (563 : ℕ).Prime := by norm_num
private theorem c103 : Nat.count Nat.Prime 563 = 102 := by
  have hg : ∀ j : ℕ, 557 < j → j < 563 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c102] using (countNext (p := 557) (q := 563) (by decide) p102 hg)
private theorem p104 : (569 : ℕ).Prime := by norm_num
private theorem c104 : Nat.count Nat.Prime 569 = 103 := by
  have hg : ∀ j : ℕ, 563 < j → j < 569 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c103] using (countNext (p := 563) (q := 569) (by decide) p103 hg)
private theorem p105 : (571 : ℕ).Prime := by norm_num
private theorem c105 : Nat.count Nat.Prime 571 = 104 := by
  have hg : ∀ j : ℕ, 569 < j → j < 571 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c104] using (countNext (p := 569) (q := 571) (by decide) p104 hg)
private theorem p106 : (577 : ℕ).Prime := by norm_num
private theorem c106 : Nat.count Nat.Prime 577 = 105 := by
  have hg : ∀ j : ℕ, 571 < j → j < 577 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c105] using (countNext (p := 571) (q := 577) (by decide) p105 hg)
private theorem p107 : (587 : ℕ).Prime := by norm_num
private theorem c107 : Nat.count Nat.Prime 587 = 106 := by
  have hg : ∀ j : ℕ, 577 < j → j < 587 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c106] using (countNext (p := 577) (q := 587) (by decide) p106 hg)
private theorem p108 : (593 : ℕ).Prime := by norm_num
private theorem c108 : Nat.count Nat.Prime 593 = 107 := by
  have hg : ∀ j : ℕ, 587 < j → j < 593 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c107] using (countNext (p := 587) (q := 593) (by decide) p107 hg)
private theorem p109 : (599 : ℕ).Prime := by norm_num
private theorem c109 : Nat.count Nat.Prime 599 = 108 := by
  have hg : ∀ j : ℕ, 593 < j → j < 599 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c108] using (countNext (p := 593) (q := 599) (by decide) p108 hg)
private theorem p110 : (601 : ℕ).Prime := by norm_num
private theorem c110 : Nat.count Nat.Prime 601 = 109 := by
  have hg : ∀ j : ℕ, 599 < j → j < 601 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c109] using (countNext (p := 599) (q := 601) (by decide) p109 hg)
private theorem p111 : (607 : ℕ).Prime := by norm_num
private theorem c111 : Nat.count Nat.Prime 607 = 110 := by
  have hg : ∀ j : ℕ, 601 < j → j < 607 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c110] using (countNext (p := 601) (q := 607) (by decide) p110 hg)
private theorem p112 : (613 : ℕ).Prime := by norm_num
private theorem c112 : Nat.count Nat.Prime 613 = 111 := by
  have hg : ∀ j : ℕ, 607 < j → j < 613 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c111] using (countNext (p := 607) (q := 613) (by decide) p111 hg)
private theorem p113 : (617 : ℕ).Prime := by norm_num
private theorem c113 : Nat.count Nat.Prime 617 = 112 := by
  have hg : ∀ j : ℕ, 613 < j → j < 617 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c112] using (countNext (p := 613) (q := 617) (by decide) p112 hg)
private theorem p114 : (619 : ℕ).Prime := by norm_num
private theorem c114 : Nat.count Nat.Prime 619 = 113 := by
  have hg : ∀ j : ℕ, 617 < j → j < 619 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c113] using (countNext (p := 617) (q := 619) (by decide) p113 hg)
private theorem p115 : (631 : ℕ).Prime := by norm_num
private theorem c115 : Nat.count Nat.Prime 631 = 114 := by
  have hg : ∀ j : ℕ, 619 < j → j < 631 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c114] using (countNext (p := 619) (q := 631) (by decide) p114 hg)
private theorem p116 : (641 : ℕ).Prime := by norm_num
private theorem c116 : Nat.count Nat.Prime 641 = 115 := by
  have hg : ∀ j : ℕ, 631 < j → j < 641 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c115] using (countNext (p := 631) (q := 641) (by decide) p115 hg)
private theorem p117 : (643 : ℕ).Prime := by norm_num
private theorem c117 : Nat.count Nat.Prime 643 = 116 := by
  have hg : ∀ j : ℕ, 641 < j → j < 643 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c116] using (countNext (p := 641) (q := 643) (by decide) p116 hg)
private theorem p118 : (647 : ℕ).Prime := by norm_num
private theorem c118 : Nat.count Nat.Prime 647 = 117 := by
  have hg : ∀ j : ℕ, 643 < j → j < 647 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c117] using (countNext (p := 643) (q := 647) (by decide) p117 hg)
private theorem p119 : (653 : ℕ).Prime := by norm_num
private theorem c119 : Nat.count Nat.Prime 653 = 118 := by
  have hg : ∀ j : ℕ, 647 < j → j < 653 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c118] using (countNext (p := 647) (q := 653) (by decide) p118 hg)
private theorem p120 : (659 : ℕ).Prime := by norm_num
private theorem c120 : Nat.count Nat.Prime 659 = 119 := by
  have hg : ∀ j : ℕ, 653 < j → j < 659 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c119] using (countNext (p := 653) (q := 659) (by decide) p119 hg)
private theorem p121 : (661 : ℕ).Prime := by norm_num
private theorem c121 : Nat.count Nat.Prime 661 = 120 := by
  have hg : ∀ j : ℕ, 659 < j → j < 661 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c120] using (countNext (p := 659) (q := 661) (by decide) p120 hg)
private theorem p122 : (673 : ℕ).Prime := by norm_num
private theorem c122 : Nat.count Nat.Prime 673 = 121 := by
  have hg : ∀ j : ℕ, 661 < j → j < 673 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c121] using (countNext (p := 661) (q := 673) (by decide) p121 hg)
private theorem p123 : (677 : ℕ).Prime := by norm_num
private theorem c123 : Nat.count Nat.Prime 677 = 122 := by
  have hg : ∀ j : ℕ, 673 < j → j < 677 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c122] using (countNext (p := 673) (q := 677) (by decide) p122 hg)
private theorem p124 : (683 : ℕ).Prime := by norm_num
private theorem c124 : Nat.count Nat.Prime 683 = 123 := by
  have hg : ∀ j : ℕ, 677 < j → j < 683 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c123] using (countNext (p := 677) (q := 683) (by decide) p123 hg)
private theorem p125 : (691 : ℕ).Prime := by norm_num
private theorem c125 : Nat.count Nat.Prime 691 = 124 := by
  have hg : ∀ j : ℕ, 683 < j → j < 691 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c124] using (countNext (p := 683) (q := 691) (by decide) p124 hg)
private theorem idx3 : Nat.nth Nat.Prime 2 = 5 := by
  simpa only [c3] using (Nat.nth_count p3)
private theorem idx4 : Nat.nth Nat.Prime 3 = 7 := by
  simpa only [c4] using (Nat.nth_count p4)
private theorem idx6 : Nat.nth Nat.Prime 5 = 13 := by
  simpa only [c6] using (Nat.nth_count p6)
private theorem idx7 : Nat.nth Nat.Prime 6 = 17 := by
  simpa only [c7] using (Nat.nth_count p7)
private theorem idx8 : Nat.nth Nat.Prime 7 = 19 := by
  simpa only [c8] using (Nat.nth_count p8)
private theorem idx10 : Nat.nth Nat.Prime 9 = 29 := by
  simpa only [c10] using (Nat.nth_count p10)
private theorem idx11 : Nat.nth Nat.Prime 10 = 31 := by
  simpa only [c11] using (Nat.nth_count p11)
private theorem idx12 : Nat.nth Nat.Prime 11 = 37 := by
  simpa only [c12] using (Nat.nth_count p12)
private theorem idx14 : Nat.nth Nat.Prime 13 = 43 := by
  simpa only [c14] using (Nat.nth_count p14)
private theorem idx15 : Nat.nth Nat.Prime 14 = 47 := by
  simpa only [c15] using (Nat.nth_count p15)
private theorem idx16 : Nat.nth Nat.Prime 15 = 53 := by
  simpa only [c16] using (Nat.nth_count p16)
private theorem idx17 : Nat.nth Nat.Prime 16 = 59 := by
  simpa only [c17] using (Nat.nth_count p17)
private theorem idx19 : Nat.nth Nat.Prime 18 = 67 := by
  simpa only [c19] using (Nat.nth_count p19)
private theorem idx20 : Nat.nth Nat.Prime 19 = 71 := by
  simpa only [c20] using (Nat.nth_count p20)
private theorem idx21 : Nat.nth Nat.Prime 20 = 73 := by
  simpa only [c21] using (Nat.nth_count p21)
private theorem idx22 : Nat.nth Nat.Prime 21 = 79 := by
  simpa only [c22] using (Nat.nth_count p22)
private theorem idx24 : Nat.nth Nat.Prime 23 = 89 := by
  simpa only [c24] using (Nat.nth_count p24)
private theorem idx25 : Nat.nth Nat.Prime 24 = 97 := by
  simpa only [c25] using (Nat.nth_count p25)
private theorem idx26 : Nat.nth Nat.Prime 25 = 101 := by
  simpa only [c26] using (Nat.nth_count p26)
private theorem idx28 : Nat.nth Nat.Prime 27 = 107 := by
  simpa only [c28] using (Nat.nth_count p28)
private theorem idx30 : Nat.nth Nat.Prime 29 = 113 := by
  simpa only [c30] using (Nat.nth_count p30)
private theorem idx31 : Nat.nth Nat.Prime 30 = 127 := by
  simpa only [c31] using (Nat.nth_count p31)
private theorem idx32 : Nat.nth Nat.Prime 31 = 131 := by
  simpa only [c32] using (Nat.nth_count p32)
private theorem idx33 : Nat.nth Nat.Prime 32 = 137 := by
  simpa only [c33] using (Nat.nth_count p33)
private theorem idx34 : Nat.nth Nat.Prime 33 = 139 := by
  simpa only [c34] using (Nat.nth_count p34)
private theorem idx35 : Nat.nth Nat.Prime 34 = 149 := by
  simpa only [c35] using (Nat.nth_count p35)
private theorem idx37 : Nat.nth Nat.Prime 36 = 157 := by
  simpa only [c37] using (Nat.nth_count p37)
private theorem idx39 : Nat.nth Nat.Prime 38 = 167 := by
  simpa only [c39] using (Nat.nth_count p39)
private theorem idx40 : Nat.nth Nat.Prime 39 = 173 := by
  simpa only [c40] using (Nat.nth_count p40)
private theorem idx41 : Nat.nth Nat.Prime 40 = 179 := by
  simpa only [c41] using (Nat.nth_count p41)
private theorem idx42 : Nat.nth Nat.Prime 41 = 181 := by
  simpa only [c42] using (Nat.nth_count p42)
private theorem idx44 : Nat.nth Nat.Prime 43 = 193 := by
  simpa only [c44] using (Nat.nth_count p44)
private theorem idx45 : Nat.nth Nat.Prime 44 = 197 := by
  simpa only [c45] using (Nat.nth_count p45)
private theorem idx46 : Nat.nth Nat.Prime 45 = 199 := by
  simpa only [c46] using (Nat.nth_count p46)
private theorem idx48 : Nat.nth Nat.Prime 47 = 223 := by
  simpa only [c48] using (Nat.nth_count p48)
private theorem idx49 : Nat.nth Nat.Prime 48 = 227 := by
  simpa only [c49] using (Nat.nth_count p49)
private theorem idx50 : Nat.nth Nat.Prime 49 = 229 := by
  simpa only [c50] using (Nat.nth_count p50)
private theorem idx51 : Nat.nth Nat.Prime 50 = 233 := by
  simpa only [c51] using (Nat.nth_count p51)
private theorem idx53 : Nat.nth Nat.Prime 52 = 241 := by
  simpa only [c53] using (Nat.nth_count p53)
private theorem idx55 : Nat.nth Nat.Prime 54 = 257 := by
  simpa only [c55] using (Nat.nth_count p55)
private theorem idx56 : Nat.nth Nat.Prime 55 = 263 := by
  simpa only [c56] using (Nat.nth_count p56)
private theorem idx57 : Nat.nth Nat.Prime 56 = 269 := by
  simpa only [c57] using (Nat.nth_count p57)
private theorem idx59 : Nat.nth Nat.Prime 58 = 277 := by
  simpa only [c59] using (Nat.nth_count p59)
private theorem idx60 : Nat.nth Nat.Prime 59 = 281 := by
  simpa only [c60] using (Nat.nth_count p60)
private theorem idx61 : Nat.nth Nat.Prime 60 = 283 := by
  simpa only [c61] using (Nat.nth_count p61)
private theorem idx62 : Nat.nth Nat.Prime 61 = 293 := by
  simpa only [c62] using (Nat.nth_count p62)
private theorem idx63 : Nat.nth Nat.Prime 62 = 307 := by
  simpa only [c63] using (Nat.nth_count p63)
private theorem idx67 : Nat.nth Nat.Prime 66 = 331 := by
  simpa only [c67] using (Nat.nth_count p67)
private theorem idx68 : Nat.nth Nat.Prime 67 = 337 := by
  simpa only [c68] using (Nat.nth_count p68)
private theorem idx70 : Nat.nth Nat.Prime 69 = 349 := by
  simpa only [c70] using (Nat.nth_count p70)
private theorem idx71 : Nat.nth Nat.Prime 70 = 353 := by
  simpa only [c71] using (Nat.nth_count p71)
private theorem idx72 : Nat.nth Nat.Prime 71 = 359 := by
  simpa only [c72] using (Nat.nth_count p72)
private theorem idx73 : Nat.nth Nat.Prime 72 = 367 := by
  simpa only [c73] using (Nat.nth_count p73)
private theorem idx74 : Nat.nth Nat.Prime 73 = 373 := by
  simpa only [c74] using (Nat.nth_count p74)
private theorem idx75 : Nat.nth Nat.Prime 74 = 379 := by
  simpa only [c75] using (Nat.nth_count p75)
private theorem idx76 : Nat.nth Nat.Prime 75 = 383 := by
  simpa only [c76] using (Nat.nth_count p76)
private theorem idx77 : Nat.nth Nat.Prime 76 = 389 := by
  simpa only [c77] using (Nat.nth_count p77)
private theorem idx78 : Nat.nth Nat.Prime 77 = 397 := by
  simpa only [c78] using (Nat.nth_count p78)
private theorem idx80 : Nat.nth Nat.Prime 79 = 409 := by
  simpa only [c80] using (Nat.nth_count p80)
private theorem idx82 : Nat.nth Nat.Prime 81 = 421 := by
  simpa only [c82] using (Nat.nth_count p82)
private theorem idx85 : Nat.nth Nat.Prime 84 = 439 := by
  simpa only [c85] using (Nat.nth_count p85)
private theorem idx86 : Nat.nth Nat.Prime 85 = 443 := by
  simpa only [c86] using (Nat.nth_count p86)
private theorem idx88 : Nat.nth Nat.Prime 87 = 457 := by
  simpa only [c88] using (Nat.nth_count p88)
private theorem idx90 : Nat.nth Nat.Prime 89 = 463 := by
  simpa only [c90] using (Nat.nth_count p90)
private theorem idx91 : Nat.nth Nat.Prime 90 = 467 := by
  simpa only [c91] using (Nat.nth_count p91)
private theorem idx93 : Nat.nth Nat.Prime 92 = 487 := by
  simpa only [c93] using (Nat.nth_count p93)
private theorem idx96 : Nat.nth Nat.Prime 95 = 503 := by
  simpa only [c96] using (Nat.nth_count p96)
private theorem idx97 : Nat.nth Nat.Prime 96 = 509 := by
  simpa only [c97] using (Nat.nth_count p97)
private theorem idx99 : Nat.nth Nat.Prime 98 = 523 := by
  simpa only [c99] using (Nat.nth_count p99)
private theorem idx101 : Nat.nth Nat.Prime 100 = 547 := by
  simpa only [c101] using (Nat.nth_count p101)
private theorem idx102 : Nat.nth Nat.Prime 101 = 557 := by
  simpa only [c102] using (Nat.nth_count p102)
private theorem idx103 : Nat.nth Nat.Prime 102 = 563 := by
  simpa only [c103] using (Nat.nth_count p103)
private theorem idx105 : Nat.nth Nat.Prime 104 = 571 := by
  simpa only [c105] using (Nat.nth_count p105)
private theorem idx106 : Nat.nth Nat.Prime 105 = 577 := by
  simpa only [c106] using (Nat.nth_count p106)
private theorem idx107 : Nat.nth Nat.Prime 106 = 587 := by
  simpa only [c107] using (Nat.nth_count p107)
private theorem idx109 : Nat.nth Nat.Prime 108 = 599 := by
  simpa only [c109] using (Nat.nth_count p109)
private theorem idx111 : Nat.nth Nat.Prime 110 = 607 := by
  simpa only [c111] using (Nat.nth_count p111)
private theorem idx112 : Nat.nth Nat.Prime 111 = 613 := by
  simpa only [c112] using (Nat.nth_count p112)
private theorem idx113 : Nat.nth Nat.Prime 112 = 617 := by
  simpa only [c113] using (Nat.nth_count p113)
private theorem idx117 : Nat.nth Nat.Prime 116 = 643 := by
  simpa only [c117] using (Nat.nth_count p117)
private theorem idx118 : Nat.nth Nat.Prime 117 = 647 := by
  simpa only [c118] using (Nat.nth_count p118)
private theorem idx119 : Nat.nth Nat.Prime 118 = 653 := by
  simpa only [c119] using (Nat.nth_count p119)
private theorem idx120 : Nat.nth Nat.Prime 119 = 659 := by
  simpa only [c120] using (Nat.nth_count p120)
private theorem idx121 : Nat.nth Nat.Prime 120 = 661 := by
  simpa only [c121] using (Nat.nth_count p121)
private theorem idx123 : Nat.nth Nat.Prime 122 = 677 := by
  simpa only [c123] using (Nat.nth_count p123)
private theorem idx125 : Nat.nth Nat.Prime 124 = 691 := by
  simpa only [c125] using (Nat.nth_count p125)
private theorem witness4 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 4 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 3, by decide, by decide, rfl, ?_⟩
  rw [show 3-1 = 2 by decide, idx3]
  change Nat.Prime 13
  norm_num
private theorem witness5 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 5 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 4, by decide, by decide, rfl, ?_⟩
  rw [show 4-1 = 3 by decide, idx4]
  change Nat.Prime 17
  norm_num
private theorem witness6 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 6 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 4, by decide, by decide, rfl, ?_⟩
  rw [show 4-1 = 3 by decide, idx4]
  change Nat.Prime 31
  norm_num
private theorem witness7 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 7 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 6, by decide, by decide, rfl, ?_⟩
  rw [show 6-1 = 5 by decide, idx6]
  change Nat.Prime 29
  norm_num
private theorem witness8 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 8 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 7, by decide, by decide, rfl, ?_⟩
  rw [show 7-1 = 6 by decide, idx7]
  change Nat.Prime 37
  norm_num
private theorem witness9 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 9 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 8, by decide, by decide, rfl, ?_⟩
  rw [show 8-1 = 7 by decide, idx8]
  change Nat.Prime 41
  norm_num
private theorem witness10 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 10 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 8, by decide, by decide, rfl, ?_⟩
  rw [show 8-1 = 7 by decide, idx8]
  change Nat.Prime 79
  norm_num
private theorem witness11 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 11 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 10, by decide, by decide, rfl, ?_⟩
  rw [show 10-1 = 9 by decide, idx10]
  change Nat.Prime 61
  norm_num
private theorem witness12 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 12 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 8, by decide, by decide, rfl, ?_⟩
  rw [show 8-1 = 7 by decide, idx8]
  change Nat.Prime 307
  norm_num
private theorem witness13 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 13 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 11, by decide, by decide, rfl, ?_⟩
  rw [show 11-1 = 10 by decide, idx11]
  change Nat.Prime 127
  norm_num
private theorem witness14 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 14 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 12, by decide, by decide, rfl, ?_⟩
  rw [show 12-1 = 11 by decide, idx12]
  change Nat.Prime 151
  norm_num
private theorem witness15 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 15 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 14, by decide, by decide, rfl, ?_⟩
  rw [show 14-1 = 13 by decide, idx14]
  change Nat.Prime 89
  norm_num
private theorem witness16 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 16 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 15, by decide, by decide, rfl, ?_⟩
  rw [show 15-1 = 14 by decide, idx15]
  change Nat.Prime 97
  norm_num
private theorem witness17 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 17 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 16, by decide, by decide, rfl, ?_⟩
  rw [show 16-1 = 15 by decide, idx16]
  change Nat.Prime 109
  norm_num
private theorem witness18 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 18 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 15, by decide, by decide, rfl, ?_⟩
  rw [show 15-1 = 14 by decide, idx15]
  change Nat.Prime 379
  norm_num
private theorem witness19 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 19 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 17, by decide, by decide, rfl, ?_⟩
  rw [show 17-1 = 16 by decide, idx17]
  change Nat.Prime 239
  norm_num
private theorem witness20 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 20 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 19, by decide, by decide, rfl, ?_⟩
  rw [show 19-1 = 18 by decide, idx19]
  change Nat.Prime 137
  norm_num
private theorem witness21 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 21 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 19, by decide, by decide, rfl, ?_⟩
  rw [show 19-1 = 18 by decide, idx19]
  change Nat.Prime 271
  norm_num
private theorem witness22 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 22 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 21, by decide, by decide, rfl, ?_⟩
  rw [show 21-1 = 20 by decide, idx21]
  change Nat.Prime 149
  norm_num
private theorem witness23 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 23 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 20, by decide, by decide, rfl, ?_⟩
  rw [show 20-1 = 19 by decide, idx20]
  change Nat.Prime 571
  norm_num
private theorem witness24 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 24 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 21, by decide, by decide, rfl, ?_⟩
  rw [show 21-1 = 20 by decide, idx21]
  change Nat.Prime 587
  norm_num
private theorem witness25 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 25 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 24, by decide, by decide, rfl, ?_⟩
  rw [show 24-1 = 23 by decide, idx24]
  change Nat.Prime 181
  norm_num
private theorem witness26 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 26 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 25, by decide, by decide, rfl, ?_⟩
  rw [show 25-1 = 24 by decide, idx25]
  change Nat.Prime 197
  norm_num
private theorem witness27 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 27 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨5, 22, by decide, by decide, rfl, ?_⟩
  rw [show 22-1 = 21 by decide, idx22]
  change Nat.Prime 2531
  norm_num
private theorem witness28 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 28 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 24, by decide, by decide, rfl, ?_⟩
  rw [show 24-1 = 23 by decide, idx24]
  change Nat.Prime 1427
  norm_num
private theorem witness29 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 29 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 26, by decide, by decide, rfl, ?_⟩
  rw [show 26-1 = 25 by decide, idx26]
  change Nat.Prime 811
  norm_num
private theorem witness30 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 30 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 28, by decide, by decide, rfl, ?_⟩
  rw [show 28-1 = 27 by decide, idx28]
  change Nat.Prime 431
  norm_num
private theorem witness31 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 31 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 30, by decide, by decide, rfl, ?_⟩
  rw [show 30-1 = 29 by decide, idx30]
  change Nat.Prime 229
  norm_num
private theorem witness32 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 32 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 31, by decide, by decide, rfl, ?_⟩
  rw [show 31-1 = 30 by decide, idx31]
  change Nat.Prime 257
  norm_num
private theorem witness33 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 33 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 30, by decide, by decide, rfl, ?_⟩
  rw [show 30-1 = 29 by decide, idx30]
  change Nat.Prime 907
  norm_num
private theorem witness34 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 34 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 33, by decide, by decide, rfl, ?_⟩
  rw [show 33-1 = 32 by decide, idx33]
  change Nat.Prime 277
  norm_num
private theorem witness35 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 35 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 34, by decide, by decide, rfl, ?_⟩
  rw [show 34-1 = 33 by decide, idx34]
  change Nat.Prime 281
  norm_num
private theorem witness36 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 36 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 32, by decide, by decide, rfl, ?_⟩
  rw [show 32-1 = 31 by decide, idx32]
  change Nat.Prime 2099
  norm_num
private theorem witness37 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 37 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 35, by decide, by decide, rfl, ?_⟩
  rw [show 35-1 = 34 by decide, idx35]
  change Nat.Prime 599
  norm_num
private theorem witness38 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 38 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 37, by decide, by decide, rfl, ?_⟩
  rw [show 37-1 = 36 by decide, idx37]
  change Nat.Prime 317
  norm_num
private theorem witness39 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 39 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 37, by decide, by decide, rfl, ?_⟩
  rw [show 37-1 = 36 by decide, idx37]
  change Nat.Prime 631
  norm_num
private theorem witness40 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 40 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 39, by decide, by decide, rfl, ?_⟩
  rw [show 39-1 = 38 by decide, idx39]
  change Nat.Prime 337
  norm_num
private theorem witness41 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 41 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 40, by decide, by decide, rfl, ?_⟩
  rw [show 40-1 = 39 by decide, idx40]
  change Nat.Prime 349
  norm_num
private theorem witness42 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 42 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨12, 30, by decide, by decide, rfl, ?_⟩
  rw [show 30-1 = 29 by decide, idx30]
  change Nat.Prime 462851
  norm_num
private theorem witness43 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 43 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 41, by decide, by decide, rfl, ?_⟩
  rw [show 41-1 = 40 by decide, idx41]
  change Nat.Prime 719
  norm_num
private theorem witness44 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 44 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 42, by decide, by decide, rfl, ?_⟩
  rw [show 42-1 = 41 by decide, idx42]
  change Nat.Prime 727
  norm_num
private theorem witness45 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 45 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 44, by decide, by decide, rfl, ?_⟩
  rw [show 44-1 = 43 by decide, idx44]
  change Nat.Prime 389
  norm_num
private theorem witness46 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 46 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 45, by decide, by decide, rfl, ?_⟩
  rw [show 45-1 = 44 by decide, idx45]
  change Nat.Prime 397
  norm_num
private theorem witness47 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 47 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 46, by decide, by decide, rfl, ?_⟩
  rw [show 46-1 = 45 by decide, idx46]
  change Nat.Prime 401
  norm_num
private theorem witness48 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 48 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 45, by decide, by decide, rfl, ?_⟩
  rw [show 45-1 = 44 by decide, idx45]
  change Nat.Prime 1579
  norm_num
private theorem witness49 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 49 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 48, by decide, by decide, rfl, ?_⟩
  rw [show 48-1 = 47 by decide, idx48]
  change Nat.Prime 449
  norm_num
private theorem witness50 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 50 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 49, by decide, by decide, rfl, ?_⟩
  rw [show 49-1 = 48 by decide, idx49]
  change Nat.Prime 457
  norm_num
private theorem witness51 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 51 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 50, by decide, by decide, rfl, ?_⟩
  rw [show 50-1 = 49 by decide, idx50]
  change Nat.Prime 461
  norm_num
private theorem witness52 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 52 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 50, by decide, by decide, rfl, ?_⟩
  rw [show 50-1 = 49 by decide, idx50]
  change Nat.Prime 919
  norm_num
private theorem witness53 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 53 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨13, 40, by decide, by decide, rfl, ?_⟩
  rw [show 40-1 = 39 by decide, idx40]
  change Nat.Prime 1417219
  norm_num
private theorem witness54 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 54 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 51, by decide, by decide, rfl, ?_⟩
  rw [show 51-1 = 50 by decide, idx51]
  change Nat.Prime 1867
  norm_num
private theorem witness55 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 55 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 53, by decide, by decide, rfl, ?_⟩
  rw [show 53-1 = 52 by decide, idx53]
  change Nat.Prime 967
  norm_num
private theorem witness56 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 56 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 53, by decide, by decide, rfl, ?_⟩
  rw [show 53-1 = 52 by decide, idx53]
  change Nat.Prime 1931
  norm_num
private theorem witness57 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 57 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 55, by decide, by decide, rfl, ?_⟩
  rw [show 55-1 = 54 by decide, idx55]
  change Nat.Prime 1031
  norm_num
private theorem witness58 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 58 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 57, by decide, by decide, rfl, ?_⟩
  rw [show 57-1 = 56 by decide, idx57]
  change Nat.Prime 541
  norm_num
private theorem witness59 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 59 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨6, 53, by decide, by decide, rfl, ?_⟩
  rw [show 53-1 = 52 by decide, idx53]
  change Nat.Prime 15427
  norm_num
private theorem witness60 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 60 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 59, by decide, by decide, rfl, ?_⟩
  rw [show 59-1 = 58 by decide, idx59]
  change Nat.Prime 557
  norm_num
private theorem witness61 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 61 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨5, 56, by decide, by decide, rfl, ?_⟩
  rw [show 56-1 = 55 by decide, idx56]
  change Nat.Prime 8419
  norm_num
private theorem witness62 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 62 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 61, by decide, by decide, rfl, ?_⟩
  rw [show 61-1 = 60 by decide, idx61]
  change Nat.Prime 569
  norm_num
private theorem witness63 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 63 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 60, by decide, by decide, rfl, ?_⟩
  rw [show 60-1 = 59 by decide, idx60]
  change Nat.Prime 2251
  norm_num
private theorem witness64 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 64 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 63, by decide, by decide, rfl, ?_⟩
  rw [show 63-1 = 62 by decide, idx63]
  change Nat.Prime 617
  norm_num
private theorem witness65 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 65 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 63, by decide, by decide, rfl, ?_⟩
  rw [show 63-1 = 62 by decide, idx63]
  change Nat.Prime 1231
  norm_num
private theorem witness66 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 66 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 63, by decide, by decide, rfl, ?_⟩
  rw [show 63-1 = 62 by decide, idx63]
  change Nat.Prime 2459
  norm_num
private theorem witness67 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 67 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨10, 57, by decide, by decide, rfl, ?_⟩
  rw [show 57-1 = 56 by decide, idx57]
  change Nat.Prime 275459
  norm_num
private theorem witness68 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 68 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨13, 55, by decide, by decide, rfl, ?_⟩
  rw [show 55-1 = 54 by decide, idx55]
  change Nat.Prime 2105347
  norm_num
private theorem witness69 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 69 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 68, by decide, by decide, rfl, ?_⟩
  rw [show 68-1 = 67 by decide, idx68]
  change Nat.Prime 677
  norm_num
private theorem witness70 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 70 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨8, 62, by decide, by decide, rfl, ?_⟩
  rw [show 62-1 = 61 by decide, idx62]
  change Nat.Prime 75011
  norm_num
private theorem witness71 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 71 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 70, by decide, by decide, rfl, ?_⟩
  rw [show 70-1 = 69 by decide, idx70]
  change Nat.Prime 701
  norm_num
private theorem witness72 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 72 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 71, by decide, by decide, rfl, ?_⟩
  rw [show 71-1 = 70 by decide, idx71]
  change Nat.Prime 709
  norm_num
private theorem witness73 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 73 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨6, 67, by decide, by decide, rfl, ?_⟩
  rw [show 67-1 = 66 by decide, idx67]
  change Nat.Prime 21187
  norm_num
private theorem witness74 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 74 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 72, by decide, by decide, rfl, ?_⟩
  rw [show 72-1 = 71 by decide, idx72]
  change Nat.Prime 1439
  norm_num
private theorem witness75 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 75 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 73, by decide, by decide, rfl, ?_⟩
  rw [show 73-1 = 72 by decide, idx73]
  change Nat.Prime 1471
  norm_num
private theorem witness76 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 76 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 75, by decide, by decide, rfl, ?_⟩
  rw [show 75-1 = 74 by decide, idx75]
  change Nat.Prime 761
  norm_num
private theorem witness77 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 77 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 76, by decide, by decide, rfl, ?_⟩
  rw [show 76-1 = 75 by decide, idx76]
  change Nat.Prime 769
  norm_num
private theorem witness78 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 78 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨11, 67, by decide, by decide, rfl, ?_⟩
  rw [show 67-1 = 66 by decide, idx67]
  change Nat.Prime 677891
  norm_num
private theorem witness79 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 79 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 78, by decide, by decide, rfl, ?_⟩
  rw [show 78-1 = 77 by decide, idx78]
  change Nat.Prime 797
  norm_num
private theorem witness80 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 80 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 76, by decide, by decide, rfl, ?_⟩
  rw [show 76-1 = 75 by decide, idx76]
  change Nat.Prime 6131
  norm_num
private theorem witness81 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 81 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 80, by decide, by decide, rfl, ?_⟩
  rw [show 80-1 = 79 by decide, idx80]
  change Nat.Prime 821
  norm_num
private theorem witness82 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 82 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨5, 77, by decide, by decide, rfl, ?_⟩
  rw [show 77-1 = 76 by decide, idx77]
  change Nat.Prime 12451
  norm_num
private theorem witness83 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 83 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨9, 74, by decide, by decide, rfl, ?_⟩
  rw [show 74-1 = 73 by decide, idx74]
  change Nat.Prime 190979
  norm_num
private theorem witness84 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 84 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 80, by decide, by decide, rfl, ?_⟩
  rw [show 80-1 = 79 by decide, idx80]
  change Nat.Prime 6547
  norm_num
private theorem witness85 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 85 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 82, by decide, by decide, rfl, ?_⟩
  rw [show 82-1 = 81 by decide, idx82]
  change Nat.Prime 3371
  norm_num
private theorem witness86 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 86 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 85, by decide, by decide, rfl, ?_⟩
  rw [show 85-1 = 84 by decide, idx85]
  change Nat.Prime 881
  norm_num
private theorem witness87 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 87 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 85, by decide, by decide, rfl, ?_⟩
  rw [show 85-1 = 84 by decide, idx85]
  change Nat.Prime 1759
  norm_num
private theorem witness88 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 88 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨6, 82, by decide, by decide, rfl, ?_⟩
  rw [show 82-1 = 81 by decide, idx82]
  change Nat.Prime 26947
  norm_num
private theorem witness89 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 89 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 86, by decide, by decide, rfl, ?_⟩
  rw [show 86-1 = 85 by decide, idx86]
  change Nat.Prime 3547
  norm_num
private theorem witness90 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 90 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 88, by decide, by decide, rfl, ?_⟩
  rw [show 88-1 = 87 by decide, idx88]
  change Nat.Prime 1831
  norm_num
private theorem witness91 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 91 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 90, by decide, by decide, rfl, ?_⟩
  rw [show 90-1 = 89 by decide, idx90]
  change Nat.Prime 929
  norm_num
private theorem witness92 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 92 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 91, by decide, by decide, rfl, ?_⟩
  rw [show 91-1 = 90 by decide, idx91]
  change Nat.Prime 937
  norm_num
private theorem witness93 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 93 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 91, by decide, by decide, rfl, ?_⟩
  rw [show 91-1 = 90 by decide, idx91]
  change Nat.Prime 1871
  norm_num
private theorem witness94 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 94 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 93, by decide, by decide, rfl, ?_⟩
  rw [show 93-1 = 92 by decide, idx93]
  change Nat.Prime 977
  norm_num
private theorem witness95 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 95 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 93, by decide, by decide, rfl, ?_⟩
  rw [show 93-1 = 92 by decide, idx93]
  change Nat.Prime 1951
  norm_num
private theorem witness96 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 96 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨5, 91, by decide, by decide, rfl, ?_⟩
  rw [show 91-1 = 90 by decide, idx91]
  change Nat.Prime 14947
  norm_num
private theorem witness97 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 97 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 96, by decide, by decide, rfl, ?_⟩
  rw [show 96-1 = 95 by decide, idx96]
  change Nat.Prime 1009
  norm_num
private theorem witness98 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 98 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 97, by decide, by decide, rfl, ?_⟩
  rw [show 97-1 = 96 by decide, idx97]
  change Nat.Prime 1021
  norm_num
private theorem witness99 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 99 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 97, by decide, by decide, rfl, ?_⟩
  rw [show 97-1 = 96 by decide, idx97]
  change Nat.Prime 2039
  norm_num
private theorem witness100 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 100 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 99, by decide, by decide, rfl, ?_⟩
  rw [show 99-1 = 98 by decide, idx99]
  change Nat.Prime 1049
  norm_num
private theorem witness101 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 101 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 97, by decide, by decide, rfl, ?_⟩
  rw [show 97-1 = 96 by decide, idx97]
  change Nat.Prime 8147
  norm_num
private theorem witness102 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 102 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 101, by decide, by decide, rfl, ?_⟩
  rw [show 101-1 = 100 by decide, idx101]
  change Nat.Prime 1097
  norm_num
private theorem witness103 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 103 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 102, by decide, by decide, rfl, ?_⟩
  rw [show 102-1 = 101 by decide, idx102]
  change Nat.Prime 1117
  norm_num
private theorem witness104 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 104 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 103, by decide, by decide, rfl, ?_⟩
  rw [show 103-1 = 102 by decide, idx103]
  change Nat.Prime 1129
  norm_num
private theorem witness105 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 105 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨8, 97, by decide, by decide, rfl, ?_⟩
  rw [show 97-1 = 96 by decide, idx97]
  change Nat.Prime 130307
  norm_num
private theorem witness106 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 106 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 103, by decide, by decide, rfl, ?_⟩
  rw [show 103-1 = 102 by decide, idx103]
  change Nat.Prime 4507
  norm_num
private theorem witness107 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 107 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 105, by decide, by decide, rfl, ?_⟩
  rw [show 105-1 = 104 by decide, idx105]
  change Nat.Prime 2287
  norm_num
private theorem witness108 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 108 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 106, by decide, by decide, rfl, ?_⟩
  rw [show 106-1 = 105 by decide, idx106]
  change Nat.Prime 2311
  norm_num
private theorem witness109 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 109 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 107, by decide, by decide, rfl, ?_⟩
  rw [show 107-1 = 106 by decide, idx107]
  change Nat.Prime 2351
  norm_num
private theorem witness110 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 110 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 109, by decide, by decide, rfl, ?_⟩
  rw [show 109-1 = 108 by decide, idx109]
  change Nat.Prime 1201
  norm_num
private theorem witness111 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 111 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 109, by decide, by decide, rfl, ?_⟩
  rw [show 109-1 = 108 by decide, idx109]
  change Nat.Prime 2399
  norm_num
private theorem witness112 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 112 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 111, by decide, by decide, rfl, ?_⟩
  rw [show 111-1 = 110 by decide, idx111]
  change Nat.Prime 1217
  norm_num
private theorem witness113 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 113 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 112, by decide, by decide, rfl, ?_⟩
  rw [show 112-1 = 111 by decide, idx112]
  change Nat.Prime 1229
  norm_num
private theorem witness114 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 114 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 113, by decide, by decide, rfl, ?_⟩
  rw [show 113-1 = 112 by decide, idx113]
  change Nat.Prime 1237
  norm_num
private theorem witness115 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 115 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨10, 105, by decide, by decide, rfl, ?_⟩
  rw [show 105-1 = 104 by decide, idx105]
  change Nat.Prime 584707
  norm_num
private theorem witness116 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 116 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨4, 112, by decide, by decide, rfl, ?_⟩
  rw [show 112-1 = 111 by decide, idx112]
  change Nat.Prime 9811
  norm_num
private theorem witness117 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 117 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨6, 111, by decide, by decide, rfl, ?_⟩
  rw [show 111-1 = 110 by decide, idx111]
  change Nat.Prime 38851
  norm_num
private theorem witness118 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 118 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 117, by decide, by decide, rfl, ?_⟩
  rw [show 117-1 = 116 by decide, idx117]
  change Nat.Prime 1289
  norm_num
private theorem witness119 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 119 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 118, by decide, by decide, rfl, ?_⟩
  rw [show 118-1 = 117 by decide, idx118]
  change Nat.Prime 1297
  norm_num
private theorem witness120 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 120 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 118, by decide, by decide, rfl, ?_⟩
  rw [show 118-1 = 117 by decide, idx118]
  change Nat.Prime 2591
  norm_num
private theorem witness121 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 121 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨1, 120, by decide, by decide, rfl, ?_⟩
  rw [show 120-1 = 119 by decide, idx120]
  change Nat.Prime 1321
  norm_num
private theorem witness122 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 122 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 119, by decide, by decide, rfl, ?_⟩
  rw [show 119-1 = 118 by decide, idx119]
  change Nat.Prime 5227
  norm_num
private theorem witness123 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 123 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 121, by decide, by decide, rfl, ?_⟩
  rw [show 121-1 = 120 by decide, idx121]
  change Nat.Prime 2647
  norm_num
private theorem witness124 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 124 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨5, 119, by decide, by decide, rfl, ?_⟩
  rw [show 119-1 = 118 by decide, idx119]
  change Nat.Prime 20899
  norm_num
private theorem witness125 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 125 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 123, by decide, by decide, rfl, ?_⟩
  rw [show 123-1 = 122 by decide, idx123]
  change Nat.Prime 2711
  norm_num
private theorem witness126 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 126 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 123, by decide, by decide, rfl, ?_⟩
  rw [show 123-1 = 122 by decide, idx123]
  change Nat.Prime 5419
  norm_num
private theorem witness127 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 127 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨2, 125, by decide, by decide, rfl, ?_⟩
  rw [show 125-1 = 124 by decide, idx125]
  change Nat.Prime 2767
  norm_num
private theorem witness128 : ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = 128 ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  refine ⟨3, 125, by decide, by decide, rfl, ?_⟩
  rw [show 125-1 = 124 by decide, idx125]
  change Nat.Prime 5531
  norm_num

set_option maxHeartbeats 2000000 in
/-- Every input from 4 through 128 has an exact prime-index witness. -/
theorem checkedThrough128 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 128) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = n ∧
      (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime := by
  interval_cases n
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50
  · exact witness51
  · exact witness52
  · exact witness53
  · exact witness54
  · exact witness55
  · exact witness56
  · exact witness57
  · exact witness58
  · exact witness59
  · exact witness60
  · exact witness61
  · exact witness62
  · exact witness63
  · exact witness64
  · exact witness65
  · exact witness66
  · exact witness67
  · exact witness68
  · exact witness69
  · exact witness70
  · exact witness71
  · exact witness72
  · exact witness73
  · exact witness74
  · exact witness75
  · exact witness76
  · exact witness77
  · exact witness78
  · exact witness79
  · exact witness80
  · exact witness81
  · exact witness82
  · exact witness83
  · exact witness84
  · exact witness85
  · exact witness86
  · exact witness87
  · exact witness88
  · exact witness89
  · exact witness90
  · exact witness91
  · exact witness92
  · exact witness93
  · exact witness94
  · exact witness95
  · exact witness96
  · exact witness97
  · exact witness98
  · exact witness99
  · exact witness100
  · exact witness101
  · exact witness102
  · exact witness103
  · exact witness104
  · exact witness105
  · exact witness106
  · exact witness107
  · exact witness108
  · exact witness109
  · exact witness110
  · exact witness111
  · exact witness112
  · exact witness113
  · exact witness114
  · exact witness115
  · exact witness116
  · exact witness117
  · exact witness118
  · exact witness119
  · exact witness120
  · exact witness121
  · exact witness122
  · exact witness123
  · exact witness124
  · exact witness125
  · exact witness126
  · exact witness127
  · exact witness128

/-- Remaining even inputs above the checked interval. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → n % 2 = 0 →
  ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = n ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime

/-- Remaining odd inputs above the checked interval. -/
def H2 : Prop := ∀ n : ℕ, 128 < n → n % 2 = 1 →
  ∃ k m : ℕ, 0 < k ∧ k < m ∧ k+m = n ∧
    (2^k * Nat.nth Nat.Prime (m-1) + 3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233204.main := by
  intro h1 h2 n hn
  rcases le_or_gt n 128 with hs | hl
  · exact checkedThrough128 n (by omega) hs
  · rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · exact h1 n hl he
    · exact h2 n hl ho

end OMA.R_oeis_a233204_R1
