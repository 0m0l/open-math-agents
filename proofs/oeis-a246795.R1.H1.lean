import OMAReductions.R_oeis_a246795_R1

namespace OMA.R_oeis_a246795_R1.AuxH1

open OMA.S_oeis_a246795

theorem nth_step {k a b : ℕ} (ha : Nat.nth Nat.Prime k = a) (hb : b.Prime) (hab : a < b)
    (hgap : ∀ q, a < q → q < b → ¬ q.Prime) : Nat.nth Nat.Prime (k+1) = b := by
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime b) = b := Nat.nth_count hb
  apply le_antisymm
  · have hk : k < Nat.count Nat.Prime b := by
      by_contra h
      have h' : Nat.count Nat.Prime b ≤ k := by omega
      have := hsm.monotone h'
      rw [hc, ha] at this
      omega
    calc Nat.nth Nat.Prime (k+1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime b) := hsm.monotone hk
      _ = b := hc
  · by_contra h
    have h' : Nat.nth Nat.Prime (k+1) < b := Nat.lt_of_not_le h
    have h1 : a < Nat.nth Nat.Prime (k+1) := by rw [← ha]; exact hsm (Nat.lt_succ_self k)
    exact hgap _ h1 h' (Nat.prime_nth_prime _)

theorem nthPrime_step {k a b : ℕ} (hk : 1 ≤ k) (ha : nthPrime k = a) (hb : b.Prime) (hab : a < b)
    (hgap : ∀ q, a < q → q < b → ¬ q.Prime) : nthPrime (k+1) = b := by
  unfold nthPrime at ha ⊢
  rw [show k + 1 - 1 = (k-1) + 1 by omega]
  exact nth_step ha hb hab hgap

theorem rpow_pow (p j : ℕ) (hj : 1 ≤ j) :
    ((p:ℝ)^(1 + 1/((j:ℕ):ℝ)))^j = ((p^(j+1) : ℕ) : ℝ) := by
  have hj' : ((j:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have he : (1 + 1/((j:ℕ):ℝ)) * ((j:ℕ):ℝ) = ((j+1 : ℕ) : ℝ) := by
    rw [one_div, add_mul, inv_mul_cancel₀ hj', one_mul, Nat.cast_add, Nat.cast_one]
  rw [he, Real.rpow_natCast, Nat.cast_pow]

theorem rpow_lt' (p j x : ℕ) (hj : 1 ≤ j) (h : x^j < p^(j+1)) :
    (x:ℝ) < (p:ℝ)^(1 + 1/((j:ℕ):ℝ)) := by
  have hj0 : j ≠ 0 := by omega
  have hr : (0:ℝ) ≤ (p:ℝ)^(1 + 1/((j:ℕ):ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) hr hj0, rpow_pow p j hj]
  exact_mod_cast h

theorem rpow_le' (p j x : ℕ) (hj : 1 ≤ j) (h : p^(j+1) ≤ x^j) :
    (p:ℝ)^(1 + 1/((j:ℕ):ℝ)) ≤ (x:ℝ) := by
  have hj0 : j ≠ 0 := by omega
  have hr : (0:ℝ) ≤ (p:ℝ)^(1 + 1/((j:ℕ):ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← pow_le_pow_iff_left₀ hr (Nat.cast_nonneg _) hj0, rpow_pow p j hj]
  exact_mod_cast h

end OMA.R_oeis_a246795_R1.AuxH1

theorem OMA.solution : OMA.R_oeis_a246795_R1.H1 := by
  open OMA.S_oeis_a246795 A246795Crossing OMA.R_oeis_a246795_R1.AuxH1 in
  intro N hrec hnot hle
  have p1 : nthPrime 1 = 2 := by unfold nthPrime; exact Nat.nth_prime_zero_eq_two
  have p2 : nthPrime 2 = 3 := nthPrime_step (k:=1) (by norm_num) p1 (by norm_num) (by norm_num) (by intro q h1 h2; omega)
  have p3 : nthPrime 3 = 5 := nthPrime_step (k:=2) (by norm_num) p2 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p4 : nthPrime 4 = 7 := nthPrime_step (k:=3) (by norm_num) p3 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p5 : nthPrime 5 = 11 := nthPrime_step (k:=4) (by norm_num) p4 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p6 : nthPrime 6 = 13 := nthPrime_step (k:=5) (by norm_num) p5 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p7 : nthPrime 7 = 17 := nthPrime_step (k:=6) (by norm_num) p6 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p8 : nthPrime 8 = 19 := nthPrime_step (k:=7) (by norm_num) p7 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p9 : nthPrime 9 = 23 := nthPrime_step (k:=8) (by norm_num) p8 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p10 : nthPrime 10 = 29 := nthPrime_step (k:=9) (by norm_num) p9 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p11 : nthPrime 11 = 31 := nthPrime_step (k:=10) (by norm_num) p10 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p12 : nthPrime 12 = 37 := nthPrime_step (k:=11) (by norm_num) p11 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p13 : nthPrime 13 = 41 := nthPrime_step (k:=12) (by norm_num) p12 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p14 : nthPrime 14 = 43 := nthPrime_step (k:=13) (by norm_num) p13 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p15 : nthPrime 15 = 47 := nthPrime_step (k:=14) (by norm_num) p14 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p16 : nthPrime 16 = 53 := nthPrime_step (k:=15) (by norm_num) p15 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p17 : nthPrime 17 = 59 := nthPrime_step (k:=16) (by norm_num) p16 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p18 : nthPrime 18 = 61 := nthPrime_step (k:=17) (by norm_num) p17 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p19 : nthPrime 19 = 67 := nthPrime_step (k:=18) (by norm_num) p18 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p20 : nthPrime 20 = 71 := nthPrime_step (k:=19) (by norm_num) p19 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p21 : nthPrime 21 = 73 := nthPrime_step (k:=20) (by norm_num) p20 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p22 : nthPrime 22 = 79 := nthPrime_step (k:=21) (by norm_num) p21 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p23 : nthPrime 23 = 83 := nthPrime_step (k:=22) (by norm_num) p22 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p24 : nthPrime 24 = 89 := nthPrime_step (k:=23) (by norm_num) p23 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p25 : nthPrime 25 = 97 := nthPrime_step (k:=24) (by norm_num) p24 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p26 : nthPrime 26 = 101 := nthPrime_step (k:=25) (by norm_num) p25 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p27 : nthPrime 27 = 103 := nthPrime_step (k:=26) (by norm_num) p26 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p28 : nthPrime 28 = 107 := nthPrime_step (k:=27) (by norm_num) p27 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p29 : nthPrime 29 = 109 := nthPrime_step (k:=28) (by norm_num) p28 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p30 : nthPrime 30 = 113 := nthPrime_step (k:=29) (by norm_num) p29 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p31 : nthPrime 31 = 127 := nthPrime_step (k:=30) (by norm_num) p30 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p32 : nthPrime 32 = 131 := nthPrime_step (k:=31) (by norm_num) p31 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p33 : nthPrime 33 = 137 := nthPrime_step (k:=32) (by norm_num) p32 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p34 : nthPrime 34 = 139 := nthPrime_step (k:=33) (by norm_num) p33 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p35 : nthPrime 35 = 149 := nthPrime_step (k:=34) (by norm_num) p34 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p36 : nthPrime 36 = 151 := nthPrime_step (k:=35) (by norm_num) p35 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p37 : nthPrime 37 = 157 := nthPrime_step (k:=36) (by norm_num) p36 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p38 : nthPrime 38 = 163 := nthPrime_step (k:=37) (by norm_num) p37 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p39 : nthPrime 39 = 167 := nthPrime_step (k:=38) (by norm_num) p38 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p40 : nthPrime 40 = 173 := nthPrime_step (k:=39) (by norm_num) p39 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p41 : nthPrime 41 = 179 := nthPrime_step (k:=40) (by norm_num) p40 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p42 : nthPrime 42 = 181 := nthPrime_step (k:=41) (by norm_num) p41 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p43 : nthPrime 43 = 191 := nthPrime_step (k:=42) (by norm_num) p42 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p44 : nthPrime 44 = 193 := nthPrime_step (k:=43) (by norm_num) p43 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p45 : nthPrime 45 = 197 := nthPrime_step (k:=44) (by norm_num) p44 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p46 : nthPrime 46 = 199 := nthPrime_step (k:=45) (by norm_num) p45 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have p47 : nthPrime 47 = 211 := nthPrime_step (k:=46) (by norm_num) p46 (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num)
  have hN : N ≤ 46 := by
    by_contra h
    have : nthPrime 47 ≤ nthPrime N := by
      unfold nthPrime
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    omega
  have h1 := hrec.1
  by_cases e30 : N = 30
  · subst e30
    have hw := (count_window_iff (j:=28) (N:=30) (by norm_num) (by norm_num)).2
      ⟨by rw [p30, p28]; exact rpow_lt' 107 28 113 (by norm_num) (by norm_num),
       by rw [show nthPrime (30+1) = 127 from p31, p28]; exact rpow_le' 107 28 127 (by norm_num) (by norm_num)⟩
    exact ⟨2, by norm_num, by norm_num, by simpa using hw⟩
  by_cases e24 : N = 24
  · subst e24
    have hw := (count_window_iff (j:=22) (N:=24) (by norm_num) (by norm_num)).2
      ⟨by rw [p24, p22]; exact rpow_lt' 79 22 89 (by norm_num) (by norm_num),
       by rw [show nthPrime (24+1) = 97 from p25, p22]; exact rpow_le' 79 22 97 (by norm_num) (by norm_num)⟩
    exact ⟨2, by norm_num, by norm_num, by simpa using hw⟩
  by_cases e9 : N = 9
  · subst e9
    have hw := (count_window_iff (j:=8) (N:=9) (by norm_num) (by norm_num)).2
      ⟨by rw [p9, p8]; exact rpow_lt' 19 8 23 (by norm_num) (by norm_num),
       by rw [show nthPrime (9+1) = 29 from p10, p8]; exact rpow_le' 19 8 29 (by norm_num) (by norm_num)⟩
    exact ⟨1, le_rfl, by norm_num, by simpa using hw⟩
  by_cases e4 : N = 4
  · subst e4
    have hw := (count_window_iff (j:=3) (N:=4) (by norm_num) (by norm_num)).2
      ⟨by rw [p4, p3]; exact rpow_lt' 5 3 7 (by norm_num) (by norm_num),
       by rw [show nthPrime (4+1) = 11 from p5, p3]; exact rpow_le' 5 3 11 (by norm_num) (by norm_num)⟩
    exact ⟨1, le_rfl, by norm_num, by simpa using hw⟩
  by_cases e2 : N = 2
  · subst e2
    have hw := (count_window_iff (j:=1) (N:=2) (le_refl 1) (by norm_num)).2
      ⟨by rw [p2, p1]; exact rpow_lt' 2 1 3 le_rfl (by norm_num),
       by rw [show nthPrime (2+1) = 5 from p3, p1]; exact rpow_le' 2 1 5 le_rfl (by norm_num)⟩
    exact ⟨1, le_rfl, by norm_num, by simpa using hw⟩
  exfalso
  rcases (show 30 < N ∨ N < 30 by omega) with h | hlt30
  · have h' := hrec.2 30 (by norm_num) h
    interval_cases N <;> norm_num [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47] at h' <;> omega
  rcases (show 24 < N ∨ N < 24 by omega) with h | hlt24
  · have h' := hrec.2 24 (by norm_num) h
    interval_cases N <;> norm_num [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] at h' <;> omega
  rcases (show 9 < N ∨ N < 9 by omega) with h | hlt9
  · have h' := hrec.2 9 (by norm_num) h
    interval_cases N <;> norm_num [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24] at h' <;> omega
  rcases (show 4 < N ∨ N < 4 by omega) with h | hlt4
  · have h' := hrec.2 4 (by norm_num) h
    interval_cases N <;> norm_num [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at h' <;> omega
  have h3 : N = 3 := by omega
  subst h3
  have h' := hrec.2 2 (by norm_num) (by norm_num)
  norm_num [p1, p2, p3, p4] at h'
