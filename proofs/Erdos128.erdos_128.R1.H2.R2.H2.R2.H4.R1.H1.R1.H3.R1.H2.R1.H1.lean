import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1

/-! Sparse half-weight vectors for the six-block configurations of orders 12 to 20. -/

open scoped BigOperators

set_option maxHeartbeats 2000000 in
/-- Six weight patterns suffice after ordering the two residual classes by size. -/
theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n a b s m hn hN ha hab hA hB hs0 hs1 hs4 hs5 hs hcD hCD hc hd
    hdiag hsym hrow4 hrow5 he
  -- Keep one variable for each unordered pair of the first four classes.
  let mass (A B C D : ℕ) (w : Fin 6 → ℚ) : ℚ :=
    A * w 0 + B * w 1 + C * w 2 + D * w 3 + w 4 + w 5
  let cost (A B x01 x02 x03 x12 x13 x23 : ℕ) (w : Fin 6 → ℚ) : ℚ :=
    x01 * w 0 * w 1 + x02 * w 0 * w 2 + x03 * w 0 * w 3 +
    x12 * w 1 * w 2 + x13 * w 1 * w 3 + x23 * w 2 * w 3 +
    A * w 0 * w 5 + B * w 1 * w 4 + w 4 * w 5
  have findWeight (N A B C D x01 x02 x03 x12 x13 x23 : ℕ)
      (hNlo : 12 ≤ N) (hNhi : N < 21)
      (hAlo : 41 * N < 250 * (A + 1)) (hAB : A ≤ B)
      (hBhi : 1000 * (B + 1) < 312 * N)
      (hsum : A + B + C + D + 2 = N)
      (hCDlo : N ≤ 2 * (C + D)) (hCDhi : 9 * (C + D) < 5 * N)
      (hC : 8 * C < 3 * N) (hD : 8 * D < 3 * N)
      (hedges : x01 + x02 + x03 + x12 + x13 + x23 + (A + B + 1) ≤ N ^ 2 / 8) :
      ∃ w : Fin 6 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
        ((N / 2 : ℕ) : ℚ) ≤ mass A B C D w ∧
        50 * cost A B x01 x02 x03 x12 x13 x23 w ≤ (N : ℚ) ^ 2 := by
    clear * - mass cost hNlo hNhi hAlo hAB hBhi hsum hCDlo hCDhi hC hD hedges
    wlog horder : C ≤ D generalizing C D x02 x03 x12 x13
    · have hex : ∃ w : Fin 6 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
          ((N / 2 : ℕ) : ℚ) ≤ mass A B D C w ∧
          50 * cost A B x01 x03 x02 x13 x12 x23 w ≤ (N : ℚ) ^ 2 := by
        apply this <;> first | assumption | omega
      obtain ⟨w, hw, hm, he⟩ := hex
      refine ⟨![w 0, w 1, w 3, w 2, w 4, w 5], ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp <;> apply hw
      · simp [mass] at hm ⊢
        linear_combination hm
      · simp [cost] at he ⊢
        linear_combination he
    -- The size bounds leave 26 tuples when the residual classes are ordered.
    have sizeCases :
        (N = 12 ∧ A = 2 ∧ B = 2 ∧ C = 2) ∨
        (N = 12 ∧ A = 2 ∧ B = 2 ∧ C = 3) ∨
        (N = 13 ∧ A = 2 ∧ B = 2 ∧ C = 3) ∨
        (N = 14 ∧ A = 2 ∧ B = 3 ∧ C = 2) ∨
        (N = 14 ∧ A = 2 ∧ B = 3 ∧ C = 3) ∨
        (N = 15 ∧ A = 2 ∧ B = 3 ∧ C = 3) ∨
        (N = 15 ∧ A = 2 ∧ B = 3 ∧ C = 4) ∨
        (N = 16 ∧ A = 3 ∧ B = 3 ∧ C = 3) ∨
        (N = 16 ∧ A = 3 ∧ B = 3 ∧ C = 4) ∨
        (N = 17 ∧ A = 2 ∧ B = 4 ∧ C = 3) ∨
        (N = 17 ∧ A = 2 ∧ B = 4 ∧ C = 4) ∨
        (N = 17 ∧ A = 3 ∧ B = 3 ∧ C = 3) ∨
        (N = 17 ∧ A = 3 ∧ B = 3 ∧ C = 4) ∨
        (N = 18 ∧ A = 3 ∧ B = 4 ∧ C = 3) ∨
        (N = 18 ∧ A = 3 ∧ B = 4 ∧ C = 4) ∨
        (N = 19 ∧ A = 3 ∧ B = 4 ∧ C = 3) ∨
        (N = 19 ∧ A = 3 ∧ B = 4 ∧ C = 4) ∨
        (N = 19 ∧ A = 3 ∧ B = 4 ∧ C = 5) ∨
        (N = 20 ∧ A = 3 ∧ B = 4 ∧ C = 4) ∨
        (N = 20 ∧ A = 3 ∧ B = 4 ∧ C = 5) ∨
        (N = 20 ∧ A = 3 ∧ B = 5 ∧ C = 3) ∨
        (N = 20 ∧ A = 3 ∧ B = 5 ∧ C = 4) ∨
        (N = 20 ∧ A = 3 ∧ B = 5 ∧ C = 5) ∨
        (N = 20 ∧ A = 4 ∧ B = 4 ∧ C = 3) ∨
        (N = 20 ∧ A = 4 ∧ B = 4 ∧ C = 4) ∨
        (N = 20 ∧ A = 4 ∧ B = 4 ∧ C = 5) := by
      clear * - hNlo hNhi hAlo hAB hBhi hsum hCDlo hCDhi hC hD horder
      have hAmin : 1 ≤ A := by omega
      have hAmax : A ≤ 5 := by omega
      interval_cases N <;> interval_cases A <;> simp <;> omega
    have hDval : D = N - (A + B + C + 2) := by omega
    subst D
    have htotal : (x01 : ℚ) + x02 + x03 + x12 + x13 + x23 ≤
        ((N ^ 2 / 8 - (A + B + 1) : ℕ) : ℚ) := by
      exact_mod_cast (show x01 + x02 + x03 + x12 + x13 + x23 ≤
        N ^ 2 / 8 - (A + B + 1) by omega)
    by_contra! hnone
    have reject (w : Fin 6 → ℚ)
        (hw : (0 ≤ w 0 ∧ w 0 ≤ 1) ∧ (0 ≤ w 1 ∧ w 1 ≤ 1) ∧
              (0 ≤ w 2 ∧ w 2 ≤ 1) ∧ (0 ≤ w 3 ∧ w 3 ≤ 1) ∧
              (0 ≤ w 4 ∧ w 4 ≤ 1) ∧ (0 ≤ w 5 ∧ w 5 ≤ 1))
        (hm : ((N / 2 : ℕ) : ℚ) ≤ mass A B C (N - (A + B + C + 2)) w) :
        (N : ℚ) ^ 2 < 50 * cost A B x01 x02 x03 x12 x13 x23 w :=
      hnone w (by intro i; fin_cases i <;> tauto) hm
    -- In each size case, fill one coordinate up to the required mass.
    -- A cut whose weights or mass are invalid yields a trivial implication.
    let half : ℚ := ((N / 2 : ℕ) : ℚ)
    let D : ℕ := N - (A + B + C + 2)
    have cut1 := reject ![0, 0, (half - D - 2) / C, 1, 1, 1]
    have cut2 := reject ![(half - D - 1) / A, 0, 0, 1, 1, 0]
    have cut3 := reject ![0, (half - D - 1) / B, 0, 1, 0, 1]
    have cut4 := reject ![0, (half - C - 1) / B, 1, 0, 0, 1]
    have cut5 := reject ![1, (half - A - C - 1) / B, 1, 0, 1, 0]
    have cut6 := reject ![1, (half - A - D - 1) / B, 0, 1, 1, 0]
    have hx01 : 0 ≤ (x01 : ℚ) := by positivity
    have hx02 : 0 ≤ (x02 : ℚ) := by positivity
    have hx03 : 0 ≤ (x03 : ℚ) := by positivity
    have hx12 : 0 ≤ (x12 : ℚ) := by positivity
    have hx13 : 0 ≤ (x13 : ℚ) := by positivity
    have hx23 : 0 ≤ (x23 : ℚ) := by positivity
    simp only [mass, cost, Matrix.cons_val] at cut1 cut2 cut3 cut4 cut5 cut6
    rcases sizeCases with h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
    all_goals
      clear * - cut1 cut2 cut3 cut4 cut5 cut6 htotal hx01 hx02 hx03 hx12 hx13 hx23
      norm_num [half, D] at cut1 <;> norm_num [half, D] at cut2 <;>
        norm_num [half, D] at cut3 <;> norm_num [half, D] at cut4 <;>
        norm_num [half, D] at cut5 <;> norm_num [half, D] at cut6 <;>
        norm_num at htotal <;> linarith
  obtain ⟨e, heq, _, he8, _⟩ := he
  have hsizes : s 0 + s 1 + s 2 + s 3 + 2 = n := by
    simpa [Fin.sum_univ_six, hs4, hs5, Nat.add_assoc] using hs
  have hm40 : m 4 0 = 0 := by rw [hrow4, if_neg (by decide)]
  have hm41 : m 4 1 = s 1 := by simp [hrow4]
  have hm42 : m 4 2 = 0 := by rw [hrow4, if_neg (by decide)]
  have hm43 : m 4 3 = 0 := by rw [hrow4, if_neg (by decide)]
  have hm45 : m 4 5 = 1 := by simp [hrow4, hs5]
  have hm50 : m 5 0 = s 0 := by simp [hrow5]
  have hm51 : m 5 1 = 0 := by rw [hrow5, if_neg (by decide)]
  have hm52 : m 5 2 = 0 := by rw [hrow5, if_neg (by decide)]
  have hm53 : m 5 3 = 0 := by rw [hrow5, if_neg (by decide)]
  have hm54 : m 5 4 = 1 := by simp [hrow5, hs4]
  have upperSum :
      (∑ i, ∑ j, m i j) =
        2 * (m 0 1 + m 0 2 + m 0 3 + m 1 2 + m 1 3 + m 2 3 + (s 0 + s 1 + 1)) := by
    simp only [Fin.sum_univ_six, hdiag, hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0,
      hsym 3 1, hsym 3 2, hsym 0 4, hsym 1 4, hsym 2 4, hsym 3 4, hsym 0 5,
      hsym 1 5, hsym 2 5, hsym 3 5, hm40, hm41, hm42, hm43, hm45, hm50, hm51,
      hm52, hm53, hm54]
    ring
  obtain ⟨w, hw, hmw, hew⟩ :=
    findWeight n (s 0) (s 1) (s 2) (s 3) (m 0 1) (m 0 2) (m 0 3)
      (m 1 2) (m 1 3) (m 2 3) hn hN (by omega) (by omega) (by omega)
      hsizes hcD hCD hc hd (by rw [upperSum] at heq; omega)
  refine ⟨w, hw, ?_, ?_⟩
  · simpa [Fin.sum_univ_six, hs4, hs5, mass, add_assoc] using hmw
  · simp only [Fin.sum_univ_six, hdiag, hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0,
      hsym 3 1, hsym 3 2, hsym 0 4, hsym 1 4, hsym 2 4, hsym 3 4, hsym 0 5,
      hsym 1 5, hsym 2 5, hsym 3 5, hm40, hm41, hm42, hm43, hm45, hm50, hm51,
      hm52, hm53, hm54, Nat.cast_zero, Nat.cast_one]
    dsimp only [cost] at hew
    linear_combination hew
