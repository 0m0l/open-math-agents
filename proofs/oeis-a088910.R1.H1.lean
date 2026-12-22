import OMAReductions.R_oeis_a088910_R1

open OMA.S_oeis_a088910

private lemma rep1 (n p : ℕ) (e : ℤ) (hp : p.Prime) (he : e = 1 ∨ e = -1)
    (hsum : e * (p : ℤ) ^ 2 = (n : ℤ)) : ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k := by
  refine ⟨1, by omega, by omega, ![p], ?_, ?_, ![e], ?_, ?_⟩
  · intro i j _; fin_cases i; fin_cases j; rfl
  · intro i; fin_cases i; exact hp
  · intro i; fin_cases i; exact he
  · simpa using hsum

private lemma rep2 (n p0 p1 : ℕ) (e0 e1 : ℤ) (hinj : p0 ≠ p1)
    (hp0 : p0.Prime) (hp1 : p1.Prime)
    (he0 : e0 = 1 ∨ e0 = -1) (he1 : e1 = 1 ∨ e1 = -1)
    (hsum : e0 * (p0 : ℤ) ^ 2 + e1 * (p1 : ℤ) ^ 2 = (n : ℤ)) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k := by
  refine ⟨2, by omega, by omega, ![p0, p1], ?_, ?_, ![e0, e1], ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_two] using hsum

private lemma rep3 (n p0 p1 p2 : ℕ) (e0 e1 e2 : ℤ)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (he0 : e0 = 1 ∨ e0 = -1) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hsum : e0 * (p0 : ℤ) ^ 2 + e1 * (p1 : ℤ) ^ 2 + e2 * (p2 : ℤ) ^ 2 = (n : ℤ)) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k := by
  refine ⟨3, by omega, by omega, ![p0, p1, p2], ?_, ?_, ![e0, e1, e2], ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_three, add_assoc] using hsum

private lemma rep4 (n p0 p1 p2 p3 : ℕ) (e0 e1 e2 e3 : ℤ)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (he0 : e0 = 1 ∨ e0 = -1) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1)
    (hsum : e0 * (p0 : ℤ) ^ 2 + e1 * (p1 : ℤ) ^ 2 + e2 * (p2 : ℤ) ^ 2 + e3 * (p3 : ℤ) ^ 2 = (n : ℤ)) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k := by
  refine ⟨4, by omega, by omega, ![p0, p1, p2, p3], ?_, ?_, ![e0, e1, e2, e3], ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_four, add_assoc] using hsum

private lemma rep5 (n p0 p1 p2 p3 p4 : ℕ) (e0 e1 e2 e3 e4 : ℤ)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (he0 : e0 = 1 ∨ e0 = -1) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1) (he4 : e4 = 1 ∨ e4 = -1)
    (hsum : e0 * (p0 : ℤ) ^ 2 + e1 * (p1 : ℤ) ^ 2 + e2 * (p2 : ℤ) ^ 2 + e3 * (p3 : ℤ) ^ 2 + e4 * (p4 : ℤ) ^ 2 = (n : ℤ)) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k := by
  refine ⟨5, by omega, by omega, ![p0, p1, p2, p3, p4], ?_, ?_, ![e0, e1, e2, e3, e4], ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_five, add_assoc] using hsum

theorem OMA.solution : OMA.R_oeis_a088910_R1.H1 := by
  intro n hle
  match n, hle with
  | 0, _ => exact rep4 0 7 11 17 19 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 1, _ => exact rep3 1 7 11 13 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 2, _ => exact rep4 2 5 7 17 19 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 3, _ => exact rep4 3 2 7 11 13 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 4, _ => exact rep1 4 2 1 (by norm_num) (Or.inl rfl) (by norm_num)
  | 5, _ => exact rep2 5 2 3 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 6, _ => exact rep5 6 2 3 7 11 13 (-1 : ℤ) 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 7, _ => exact rep5 7 3 5 7 17 19 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 8, _ => exact rep4 8 3 7 11 13 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 9, _ => exact rep1 9 3 1 (by norm_num) (Or.inl rfl) (by norm_num)
  | 10, _ => exact rep4 10 3 7 11 13 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 11, _ => exact rep4 11 2 3 5 7 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 12, _ => exact rep3 12 2 3 5 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 13, _ => exact rep2 13 2 3 1 1 (by decide) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 14, _ => exact rep4 14 3 5 11 13 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 15, _ => exact rep3 15 3 5 7 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 16, _ => exact rep2 16 3 5 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 17, _ => exact rep5 17 3 5 7 11 13 (-1 : ℤ) 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 18, _ => exact rep5 18 2 3 5 11 13 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 19, _ => exact rep4 19 2 3 5 7 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 20, _ => exact rep3 20 2 3 5 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 21, _ => exact rep2 21 2 5 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 22, _ => exact rep4 22 5 11 19 23 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 23, _ => exact rep3 23 5 11 13 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 24, _ => exact rep2 24 5 7 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 25, _ => exact rep1 25 5 1 (by norm_num) (Or.inl rfl) (by norm_num)
  | 26, _ => exact rep4 26 5 7 11 13 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 27, _ => exact rep4 27 2 5 11 13 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 28, _ => exact rep3 28 2 5 7 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 29, _ => exact rep2 29 2 5 1 1 (by decide) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 30, _ => exact rep3 30 2 3 5 (-1 : ℤ) 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 31, _ => exact rep5 31 3 5 11 19 23 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 32, _ => exact rep4 32 3 5 11 13 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 33, _ => exact rep3 33 3 5 7 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 34, _ => exact rep2 34 3 5 1 1 (by decide) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 35, _ => exact rep4 35 2 3 11 13 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 36, _ => exact rep3 36 2 3 7 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 37, _ => exact rep4 37 2 3 5 7 1 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 38, _ => exact rep3 38 2 3 5 1 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 39, _ => exact rep3 39 3 11 13 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 40, _ => exact rep2 40 3 7 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 41, _ => exact rep5 41 3 7 11 13 17 (-1 : ℤ) 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 42, _ => exact rep5 42 2 3 5 7 11 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 43, _ => exact rep4 43 2 3 11 13 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 44, _ => exact rep3 44 2 3 7 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 45, _ => exact rep2 45 2 7 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 46, _ => exact rep4 46 5 7 13 17 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 47, _ => exact rep3 47 5 7 11 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 48, _ => exact rep2 48 11 13 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 49, _ => exact rep1 49 7 1 (by norm_num) (Or.inl rfl) (by norm_num)
  | 50, _ => exact rep4 50 7 11 13 17 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 51, _ => exact rep4 51 2 5 7 11 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 52, _ => exact rep3 52 2 11 13 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 53, _ => exact rep2 53 2 7 1 1 (by decide) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 54, _ => exact rep3 54 2 3 7 (-1 : ℤ) 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 55, _ => exact rep5 55 3 5 7 13 17 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 56, _ => exact rep4 56 3 5 7 11 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 57, _ => exact rep3 57 3 11 13 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 58, _ => exact rep2 58 3 7 1 1 (by decide) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 59, _ => exact rep4 59 2 3 7 11 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 60, _ => exact rep5 60 2 3 5 7 11 1 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 61, _ => exact rep4 61 2 3 5 7 (-1 : ℤ) (-1 : ℤ) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 62, _ => exact rep3 62 2 3 7 1 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 63, _ => exact rep3 63 3 7 11 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 64, _ => exact rep4 64 3 5 11 13 (-1 : ℤ) 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 65, _ => exact rep3 65 3 5 7 (-1 : ℤ) 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 66, _ => exact rep5 66 2 3 7 13 17 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 67, _ => exact rep4 67 2 3 7 11 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 68, _ => exact rep3 68 2 7 11 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 69, _ => exact rep4 69 2 3 5 7 1 (-1 : ℤ) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 70, _ => exact rep3 70 2 5 7 (-1 : ℤ) 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 71, _ => exact rep3 71 7 13 17 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 72, _ => exact rep2 72 7 11 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 73, _ => exact rep3 73 5 11 13 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 74, _ => exact rep2 74 5 7 1 1 (by decide) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 75, _ => exact rep4 75 2 7 13 17 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 76, _ => exact rep3 76 2 7 11 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 77, _ => exact rep4 77 2 3 7 11 (-1 : ℤ) 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 78, _ => exact rep3 78 2 5 7 1 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 79, _ => exact rep4 79 2 3 5 7 (-1 : ℤ) 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 80, _ => exact rep4 80 3 7 13 17 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 81, _ => exact rep3 81 3 7 11 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 82, _ => exact rep4 82 3 5 11 13 1 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 83, _ => exact rep3 83 3 5 7 1 1 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  | 84, _ => exact rep5 84 2 3 5 7 11 (-1 : ℤ) (-1 : ℤ) 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 85, _ => exact rep4 85 2 3 7 11 1 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 86, _ => exact rep4 86 3 5 7 13 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 87, _ => exact rep3 87 3 5 11 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 88, _ => exact rep4 88 3 5 7 11 (-1 : ℤ) 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 89, _ => exact rep5 89 3 7 11 17 19 (-1 : ℤ) 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 90, _ => exact rep5 90 2 3 5 7 13 1 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 91, _ => exact rep4 91 2 3 5 11 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 92, _ => exact rep3 92 2 5 11 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 93, _ => exact rep4 93 2 5 7 11 (-1 : ℤ) 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 94, _ => exact rep4 94 5 7 11 17 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 95, _ => exact rep3 95 5 7 13 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 96, _ => exact rep2 96 5 11 (-1 : ℤ) 1 (by decide) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 97, _ => exact rep3 97 5 7 11 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 98, _ => exact rep4 98 7 11 17 19 1 1 1 (-1 : ℤ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  | 99, _ => exact rep4 99 2 5 7 13 1 (-1 : ℤ) (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | 100, _ => exact rep3 100 2 5 11 1 (-1 : ℤ) 1 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  | n + 101, h => omega
