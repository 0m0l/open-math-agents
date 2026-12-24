import OMAReductions.R_oeis_a241535_R1_H2_R1_H2_R1_H2_R1

namespace OMA_A241535_H1_Aux

private def isPrimeB (p : ℕ) : Bool :=
  Nat.beq p 29 || (Nat.beq p 23 || (Nat.beq p 19 || (Nat.beq p 31 || (Nat.beq p 17 || (Nat.beq p 13 || (Nat.beq p 11 || (Nat.beq p 5 || (Nat.beq p 7 || (Nat.beq p 37 || (Nat.beq p 41 || (Nat.beq p 43 || (Nat.beq p 47))))))))))))

private theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [Nat.eq_of_beq_eq_true h]; norm_num)

private def checkTuple (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  isPrimeB w.1 && (isPrimeB w.2.1 && (isPrimeB w.2.2.1 && (isPrimeB w.2.2.2 &&
  Nat.beq n (w.1 * w.2.1 + w.2.2.1 * w.2.2.2))))

private theorem checkTuple_sound (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ)
    (h : checkTuple n w = true) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧
               OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  unfold checkTuple at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, heq⟩
  exact ⟨w.1 * w.2.1, w.2.2.1 * w.2.2.2,
    ⟨w.1, w.2.1, isPrimeB_sound w.1 h1, isPrimeB_sound w.2.1 h2, rfl⟩,
    ⟨w.2.2.1, w.2.2.2, isPrimeB_sound w.2.2.1 h3, isPrimeB_sound w.2.2.2 h4, rfl⟩,
    Nat.eq_of_beq_eq_true heq⟩

private def checkFrom : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => checkTuple n w && checkFrom (n + 2) ws

private theorem checkFrom_sound :
    ∀ (start : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)),
      checkFrom start ws = true →
      ∀ k : ℕ, k < ws.length →
        ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧
                   OMA.S_oeis_a241535.IsSemiprime b ∧
                   start + 2 * k = a + b
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | start, w :: ws, h, k, hk => by
    unfold checkFrom at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero =>
      have hw := checkTuple_sound start w h.1
      rw [Nat.mul_zero, Nat.add_zero]
      exact hw
    | succ k' =>
      have hk' : k' < ws.length := Nat.lt_of_succ_lt_succ hk
      have ih := checkFrom_sound (start + 2) ws h.2 k' hk'
      have heq : start + 2 * (k' + 1) = start + 2 + 2 * k' := by omega
      rw [heq]
      exact ih

private def w0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13,17,19,29), (13,19,17,31), (13,19,23,23), (5,13,23,31), (11,23,17,31),
  (11,23,23,23), (5,31,17,37), (7,17,23,29), (11,11,23,29), (7,11,23,31),
  (13,23,17,29), (13,31,17,23), (5,13,17,43), (19,19,19,23), (7,19,23,29),
  (7,47,11,43), (11,23,19,29), (7,31,19,31), (5,19,23,31), (11,13,23,29),
  (5,29,23,29), (13,29,19,23), (17,19,17,29), (17,17,23,23), (7,41,13,41),
  (5,31,23,29), (11,11,19,37), (13,23,17,31), (13,23,23,23), (7,19,17,41)
]

private def w1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (7,17,23,31), (11,11,23,31), (13,13,23,29), (11,19,17,37), (17,17,19,29),
  (11,23,19,31), (11,37,19,23), (7,19,23,31), (11,29,23,23), (13,23,19,29),
  (17,19,23,23), (11,17,23,29), (11,13,23,31), (5,29,23,31), (7,43,13,43),
  (7,47,13,41), (7,23,19,37), (5,5,29,29), (5,31,23,31), (7,29,23,29),
  (13,13,19,37), (19,23,19,23), (5,7,29,29), (17,17,19,31), (11,37,11,43),
  (13,13,23,31), (17,23,17,29), (5,7,23,37), (13,17,23,29), (19,19,23,23)
]

private def w2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (11,31,19,29), (5,23,19,41), (5,11,29,29), (5,37,23,31), (11,17,23,31),
  (5,41,17,41), (13,29,17,31), (5,13,29,29), (11,29,19,31), (13,29,13,41),
  (19,19,19,29), (13,19,23,29), (7,29,23,31), (7,11,29,29), (17,23,23,23),
  (11,19,23,31), (5,5,29,31), (5,17,29,29), (13,29,19,29), (17,29,19,23),
  (7,13,29,29), (5,7,29,31), (5,19,29,29), (11,11,19,43), (7,23,19,41),
  (17,23,19,29), (13,19,17,41), (5,19,23,37), (7,7,29,31), (19,19,19,31)
]

private def w3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (17,19,17,37), (5,11,29,31), (5,23,29,29), (11,37,19,29), (7,17,29,29),
  (11,11,29,29), (5,13,29,31), (19,23,23,23), (5,5,23,41), (7,17,23,37),
  (11,11,23,37), (7,19,29,29), (7,11,29,31), (5,7,23,41), (17,23,19,31),
  (7,29,19,41), (11,13,29,29), (5,29,29,29), (19,23,19,29), (17,19,23,29),
  (13,31,19,31), (5,19,29,31), (5,7,31,31), (5,11,23,41), (13,17,19,41),
  (7,23,29,29), (11,17,19,43), (5,31,23,37), (11,31,23,29), (13,13,29,29)
]

private def w4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (13,23,23,31), (5,23,29,31), (5,11,31,31), (7,17,29,31), (11,11,29,31),
  (17,29,23,23), (5,7,23,43), (5,13,31,31), (11,17,29,29), (13,23,17,43),
  (7,19,29,31), (7,13,23,41), (17,19,23,31), (7,11,31,31), (11,41,19,31),
  (11,13,29,31), (7,29,29,29), (5,17,31,31), (5,31,19,47), (11,19,29,29),
  (7,13,31,31), (5,31,29,31), (5,19,31,31), (23,23,23,23), (7,23,29,31),
  (13,17,29,29), (19,19,19,37), (17,37,19,23), (13,13,29,31), (13,31,23,29)
]

private theorem len0 : w0.length = 30 := by rfl
private theorem ok0 : checkFrom 772 w0 = true := by rfl
private theorem len1 : w1.length = 30 := by rfl
private theorem ok1 : checkFrom 832 w1 = true := by rfl
private theorem len2 : w2.length = 30 := by rfl
private theorem ok2 : checkFrom 892 w2 = true := by rfl
private theorem len3 : w3.length = 30 := by rfl
private theorem ok3 : checkFrom 952 w3 = true := by rfl
private theorem len4 : w4.length = 30 := by rfl
private theorem ok4 : checkFrom 1012 w4 = true := by rfl

end OMA_A241535_H1_Aux

theorem OMA.solution : OMA.R_oeis_a241535_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hN he
  rcases he with ⟨m, hm⟩
  set k := m - 386
  have hnk : 772 + 2 * k = n := by omega
  have hklt : k < 150 := by omega
  rw [← hnk]
  by_cases h0 : k < 30
  · exact OMA_A241535_H1_Aux.checkFrom_sound 772 OMA_A241535_H1_Aux.w0
      OMA_A241535_H1_Aux.ok0 k (Nat.lt_of_lt_of_eq h0 OMA_A241535_H1_Aux.len0.symm)
  · by_cases h1 : k < 60
    · have hr := OMA_A241535_H1_Aux.checkFrom_sound 832 OMA_A241535_H1_Aux.w1
        OMA_A241535_H1_Aux.ok1 (k - 30) (Nat.lt_of_lt_of_eq (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h0) h1) OMA_A241535_H1_Aux.len1.symm)
      have heq : 772 + 2 * k = 832 + 2 * (k - 30) := by omega
      rw [heq]; exact hr
    · by_cases h2 : k < 90
      · have hr := OMA_A241535_H1_Aux.checkFrom_sound 892 OMA_A241535_H1_Aux.w2
          OMA_A241535_H1_Aux.ok2 (k - 60) (Nat.lt_of_lt_of_eq (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2) OMA_A241535_H1_Aux.len2.symm)
        have heq : 772 + 2 * k = 892 + 2 * (k - 60) := by omega
        rw [heq]; exact hr
      · by_cases h3 : k < 120
        · have hr := OMA_A241535_H1_Aux.checkFrom_sound 952 OMA_A241535_H1_Aux.w3
            OMA_A241535_H1_Aux.ok3 (k - 90) (Nat.lt_of_lt_of_eq (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) h3) OMA_A241535_H1_Aux.len3.symm)
          have heq : 772 + 2 * k = 952 + 2 * (k - 90) := by omega
          rw [heq]; exact hr
        · have hr := OMA_A241535_H1_Aux.checkFrom_sound 1012 OMA_A241535_H1_Aux.w4
            OMA_A241535_H1_Aux.ok4 (k - 120) (Nat.lt_of_lt_of_eq (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) hklt) OMA_A241535_H1_Aux.len4.symm)
          have heq : 772 + 2 * k = 1012 + 2 * (k - 120) := by omega
          rw [heq]; exact hr
