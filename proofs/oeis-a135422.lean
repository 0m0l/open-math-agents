import OMAStatements.S_oeis_a135422

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OEIS_A135422_Proof

open OMA.S_oeis_a135422 Topology
open Real Finset

/-! ### Part 1: Recurrence and initial values of `a` -/

lemma q2 (n : ℕ) : (seq n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seq, ih]

lemma q24 {n k : ℕ} (hk : k < n) :
    (seq n)[k]'(by rw [q2]; exact hk) = a (k + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k < n
    · have h1 : (seq (n + 1))[k]'(by rw [q2]; omega) =
          (seq n)[k]'(by rw [q2]; exact hkn) := by
        simp only [seq]
        rw [List.getElem_append_left (by rw [q2]; exact hkn)]
      rw [h1, ih hkn]
    · have hkeq : k = n := by omega
      subst hkeq
      simp only [a, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ (by rw [q2]; omega)]

lemma q32!_eq {n k : ℕ} (hk : k < n) : (seq n)[k]! = a (k + 1) := by
  have hlen : k < (seq n).length := by rw [q2]; exact hk
  rw [getElem!_pos (seq n) k hlen]
  exact q24 hk

lemma q18 : a 1 = 1 := by decide

lemma q13 {n : ℕ} (hn : 2 ≤ n) :
    a n = ∑ k ∈ Ico 1 n, (a k) ^ Nat.fib (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  have h1 : a (m + 1) = ∑ k ∈ range m, ((seq m)[k]!) ^ Nat.fib (m - k) := by
    simp only [a, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by rw [q2]; omega)]
    simp only [seq, hm, ↓reduceIte]
    rw [List.getElem_append_right (by rw [q2])]
    simp [q2]
  rw [h1, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro k hk
  have hkm : k < m := mem_range.mp hk
  rw [q32!_eq hkm]
  have hsub : m + 1 - (1 + k) = m - k := by omega
  rw [hsub, Nat.add_comm 1 k]

private lemma q1 :
    Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧
    Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 ∧ Nat.fib 8 = 21 ∧
    Nat.fib 9 = 34 ∧ Nat.fib 10 = 55 := by decide

lemma a_2 : a 2 = 1 := by
  rw [q13 (by omega)]; simp [q18]

lemma a_3 : a 3 = 2 := by
  rw [q13 (by omega)]; simp [sum_Ico_succ_top, q18, a_2]

lemma a_4 : a 4 = 4 := by
  rw [q13 (by omega)]; simp [sum_Ico_succ_top, q18, a_2, a_3, q1]

lemma a_5 : a 5 = 8 := by
  rw [q13 (by omega)]; simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, q1]

lemma a_6 : a 6 = 18 := by
  rw [q13 (by omega)]; simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, a_5, q1]

lemma a_7 : a 7 = 52 := by
  rw [q13 (by omega)]; simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, a_5, a_6, q1]

lemma a_8 : a 8 = 232 := by
  rw [q13 (by omega)]
  simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, a_5, a_6, a_7, q1]

lemma a_9 : a 9 = 2402 := by
  rw [q13 (by omega)]
  simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, a_5, a_6, a_7, a_8, q1]

lemma q42 : a 10 = 117668 := by
  rw [q13 (by omega)]
  simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, q1]

lemma q43 : a 11 = 88187304 := by
  rw [q13 (by omega)]
  simp [sum_Ico_succ_top, q18, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, q42, q1]

/-! ### Part 2: Fibonacci inequalities and dominance of `4 ^ F(n - 4)` -/

lemma q4 {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simpa [Nat.add_sub_cancel] using Nat.fib_add_two

lemma q38 {n : ℕ} (hn : 6 ≤ n) :
    Nat.fib (n - 3) + Nat.fib (n - 6) = 2 * Nat.fib (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 3 = m + 3 by omega, show m + 6 - 6 = m by omega,
      show m + 6 - 4 = m + 2 by omega]
  have h1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  omega

lemma q37 {n : ℕ} (hn : 8 ≤ n) :
    3 * Nat.fib (n - 5) + Nat.fib (n - 8) = 2 * Nat.fib (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 5 = m + 3 by omega, show m + 8 - 8 = m by omega,
      show m + 8 - 4 = m + 4 by omega]
  have h1 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have h2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h3 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  omega

lemma q36 {n : ℕ} (hn : 9 ≤ n) :
    5 * Nat.fib (n - 6) + Nat.fib (n - 9) = 2 * Nat.fib (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [show m + 9 - 6 = m + 3 by omega, show m + 9 - 9 = m by omega,
      show m + 9 - 4 = m + 5 by omega]
  have h1 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have h2 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have h3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h4 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  omega

lemma q30 {p q : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) :
    (Nat.fib p + 1) * Nat.fib q + Nat.fib (p + q - 5) ≤ Nat.fib (p + q) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hstep : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
      have := q4 (n := p + 1) (by omega)
      simpa [show p + 1 - 2 = p - 1 by omega, show p + 1 - 1 = p by omega] using this
    rw [hstep, q1.1, mul_one, show p + 1 - 5 = p - 4 by omega]
    have hneed : 1 + Nat.fib (p - 4) ≤ Nat.fib (p - 1) := by
      by_cases hp4 : p ≤ 4
      · interval_cases p <;> decide
      · have hs := q4 (n := p - 1) (by omega)
        rw [show p - 1 - 2 = p - 3 by omega, show p - 1 - 1 = p - 2 by omega] at hs
        have h1 : 1 ≤ Nat.fib (p - 3) := by
          have := Nat.fib_mono (show 1 ≤ p - 3 by omega); simpa using this
        have h2 : Nat.fib (p - 4) ≤ Nat.fib (p - 2) := Nat.fib_mono (by omega)
        omega
    omega
  · have hq2 : 2 ≤ q := by omega
    by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
      rw [show 3 + (r + 2) - 5 = r by omega, show 3 + (r + 2) = r + 5 by omega, q1.2.2.1]
      have h1 : Nat.fib (r + 5) = Nat.fib (r + 3) + Nat.fib (r + 4) := Nat.fib_add_two
      have h2 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
      have h3 : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
      have h4 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
      have hm : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
      omega
    · have hp4 : 4 ≤ p := by omega
      have hadd1 : Nat.fib (p + q) = Nat.fib p * Nat.fib (q - 1) + Nat.fib (p + 1) * Nat.fib q := by
        have h := Nat.fib_add p (q - 1)
        simpa [show p + (q - 1) + 1 = p + q by omega, show q - 1 + 1 = q by omega] using h
      have hadd2 : Nat.fib (p + q - 5) =
          Nat.fib (p - 4) * Nat.fib (q - 2) + Nat.fib (p - 3) * Nat.fib (q - 1) := by
        have h := Nat.fib_add (p - 4) (q - 2)
        simpa [show p - 4 + (q - 2) + 1 = p + q - 5 by omega,
               show p - 4 + 1 = p - 3 by omega,
               show q - 2 + 1 = q - 1 by omega] using h
      have hp_step : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
        have := q4 (n := p + 1) (by omega)
        simpa [show p + 1 - 2 = p - 1 by omega, show p + 1 - 1 = p by omega] using this
      have hm1 : Nat.fib (p - 3) ≤ Nat.fib p := Nat.fib_mono (by omega)
      have hm2 : Nat.fib (q - 2) ≤ Nat.fib q := Nat.fib_mono (by omega)
      have hm3 : Nat.fib (p - 4) + 1 ≤ Nat.fib (p - 1) := by
        have hs := q4 (n := p - 1) (by omega)
        rw [show p - 1 - 2 = p - 3 by omega, show p - 1 - 1 = p - 2 by omega] at hs
        have ha : Nat.fib (p - 4) ≤ Nat.fib (p - 3) := Nat.fib_mono (by omega)
        have hb : 1 ≤ Nat.fib (p - 2) := by
          have := Nat.fib_mono (show 1 ≤ p - 2 by omega); simpa using this
        omega
      rw [hadd1, hadd2, hp_step]
      have hmul1 : Nat.fib (p - 4) * Nat.fib (q - 2) + Nat.fib q ≤ Nat.fib (p - 1) * Nat.fib q := by
        calc Nat.fib (p - 4) * Nat.fib (q - 2) + Nat.fib q
            ≤ Nat.fib (p - 4) * Nat.fib q + Nat.fib q := by gcongr
          _ = (Nat.fib (p - 4) + 1) * Nat.fib q := by ring
          _ ≤ Nat.fib (p - 1) * Nat.fib q := by gcongr
      have hmul2 : Nat.fib (p - 3) * Nat.fib (q - 1) ≤ Nat.fib p * Nat.fib (q - 1) := by gcongr
      nlinarith

lemma q35 {m : ℕ} (hm : 5 ≤ m) : m ≤ Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h6 : m ≤ 6
    · interval_cases m <;> decide
    · have hs := q4 (n := m) (by omega)
      have h1 := ih (m - 1) (by omega) (by omega)
      have h2 : 1 ≤ Nat.fib (m - 2) := by
        have := Nat.fib_mono (show 1 ≤ m - 2 by omega); simpa using this
      omega

lemma q9 {m : ℕ} (hm : 3 ≤ m) :
    m + 9 ≤ 3 * 2 ^ Nat.fib m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    by_cases hk3 : k = 3
    · subst hk3; decide
    · have hstep : Nat.fib k + 1 ≤ Nat.fib (k + 1) := by
        have hs := q4 (n := k + 1) (by omega)
        rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega] at hs
        have h1 : 1 ≤ Nat.fib (k - 1) := by
          have := Nat.fib_mono (show 1 ≤ k - 1 by omega); simpa using this
        omega
      have hpow : 2 * 2 ^ Nat.fib k ≤ 2 ^ Nat.fib (k + 1) := by
        calc 2 * 2 ^ Nat.fib k = 2 ^ (Nat.fib k + 1) := by ring
          _ ≤ 2 ^ Nat.fib (k + 1) := Nat.pow_le_pow_right (by omega) hstep
      omega

lemma q23 {n k : ℕ} (hn : 9 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) (hk4 : k ≠ 4)
    (hIH : ∀ j, 7 ≤ j → j < n → a j ≤ 4 ^ (Nat.fib (j - 4) + 1)) :
    (a k) ^ Nat.fib (n - k) * 2 ^ Nat.fib (n - 9) ≤ 4 ^ Nat.fib (n - 4) := by
  have h4eq : 4 ^ Nat.fib (n - 4) = 2 ^ (2 * Nat.fib (n - 4)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  by_cases hk2 : k ≤ 2
  · have hak : a k = 1 := by interval_cases k; exact q18; exact a_2
    rw [hak, one_pow, one_mul, h4eq]
    exact Nat.pow_le_pow_right (by omega) (by
      have := Nat.fib_mono (show n - 9 ≤ n - 4 by omega); omega)
  · by_cases hk3 : k = 3
    · subst hk3
      rw [a_3, h4eq, ← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have hid := q38 (by omega : 6 ≤ n)
      have hm := Nat.fib_mono (show n - 9 ≤ n - 6 by omega)
      omega
    · by_cases hk5 : k = 5
      · subst hk5
        rw [a_5, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, h4eq]
        apply Nat.pow_le_pow_right (by omega)
        have hid := q37 (by omega : 8 ≤ n)
        have hm := Nat.fib_mono (show n - 9 ≤ n - 8 by omega)
        omega
      · by_cases hk6 : k = 6
        · subst hk6
          rw [a_6, h4eq]
          calc 18 ^ Nat.fib (n - 6) * 2 ^ Nat.fib (n - 9)
              ≤ (2 ^ 5) ^ Nat.fib (n - 6) * 2 ^ Nat.fib (n - 9) := by gcongr; norm_num
            _ = 2 ^ (5 * Nat.fib (n - 6) + Nat.fib (n - 9)) := by rw [← pow_mul, ← pow_add]
            _ = 2 ^ (2 * Nat.fib (n - 4)) := by rw [q36 hn]
        · have hk7 : 7 ≤ k := by omega
          have hbound := hIH k hk7 hkn
          have hfib := q30 (p := k - 4) (q := n - k) (by omega) (by omega)
          rw [show k - 4 + (n - k) = n - 4 by omega, show n - 4 - 5 = n - 9 by omega] at hfib
          calc (a k) ^ Nat.fib (n - k) * 2 ^ Nat.fib (n - 9)
              ≤ (4 ^ (Nat.fib (k - 4) + 1)) ^ Nat.fib (n - k) * 4 ^ Nat.fib (n - 9) := by
                gcongr; norm_num
            _ = 4 ^ ((Nat.fib (k - 4) + 1) * Nat.fib (n - k) + Nat.fib (n - 9)) := by
                rw [← pow_mul, ← pow_add]
            _ ≤ 4 ^ Nat.fib (n - 4) := Nat.pow_le_pow_right (by omega) hfib

lemma q19 {n : ℕ} (hn : 7 ≤ n) :
    a n ≤ 4 ^ (Nat.fib (n - 4) + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h11 : n ≤ 11
    · interval_cases n
      · rw [a_7]; norm_num [q1]
      · rw [a_8]; norm_num [q1]
      · rw [a_9]; norm_num [q1]
      · rw [q42]; norm_num [q1]
      · rw [q43]; norm_num [q1]
    · have hn12 : 12 ≤ n := by omega
      have hrec := q13 (by omega : 2 ≤ n)
      have hmem : (4 : ℕ) ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, by omega⟩
      have hsplit : a n = 4 ^ Nat.fib (n - 4) +
          ∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k) := by
        rw [hrec, ← add_sum_erase _ _ hmem, a_4]
      have hsum_mul :
          (∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k)) * 2 ^ Nat.fib (n - 9) ≤
            n * 4 ^ Nat.fib (n - 4) := by
        rw [sum_mul]
        calc ∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k) * 2 ^ Nat.fib (n - 9)
            ≤ ∑ _k ∈ (Ico 1 n).erase 4, 4 ^ Nat.fib (n - 4) := by
              apply sum_le_sum
              intro k hk
              have hk' := mem_erase.mp hk
              have hkI := mem_Ico.mp hk'.2
              exact q23 (by omega) hkI.1 hkI.2 hk'.1 (fun j hj1 hj2 => ih j hj2 hj1)
          _ = ((Ico 1 n).erase 4).card * 4 ^ Nat.fib (n - 4) := by
              rw [sum_const, smul_eq_mul]
          _ ≤ n * 4 ^ Nat.fib (n - 4) := by
              gcongr
              calc ((Ico 1 n).erase 4).card ≤ (Ico 1 n).card :=
                    card_erase_le
                _ = n - 1 := Nat.card_Ico 1 n
                _ ≤ n := Nat.sub_le n 1
      have h3 := q9 (m := n - 9) (by omega)
      have hn_le : n ≤ 3 * 2 ^ Nat.fib (n - 9) := by omega
      have hsum_le :
          ∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k) ≤ 3 * 4 ^ Nat.fib (n - 4) := by
        have hpos : 0 < 2 ^ Nat.fib (n - 9) := by positivity
        have hmul : (∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k)) * 2 ^ Nat.fib (n - 9) ≤
            (3 * 4 ^ Nat.fib (n - 4)) * 2 ^ Nat.fib (n - 9) := by
          calc (∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k)) * 2 ^ Nat.fib (n - 9)
              ≤ n * 4 ^ Nat.fib (n - 4) := hsum_mul
            _ ≤ (3 * 2 ^ Nat.fib (n - 9)) * 4 ^ Nat.fib (n - 4) := by gcongr
            _ = (3 * 4 ^ Nat.fib (n - 4)) * 2 ^ Nat.fib (n - 9) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
      rw [hsplit, pow_succ]
      omega

lemma q10 {n : ℕ} (hn : 5 ≤ n) : 4 ^ Nat.fib (n - 4) ≤ a n := by
  rw [q13 (by omega)]
  have hmem : (4 : ℕ) ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, by omega⟩
  simpa [a_4] using single_le_sum (f := fun k => (a k) ^ Nat.fib (n - k))
    (fun _ _ => Nat.zero_le _) hmem

lemma q17 {n : ℕ} (hn : 9 ≤ n) :
    (a n - 4 ^ Nat.fib (n - 4)) * 2 ^ Nat.fib (n - 9) ≤ n * 4 ^ Nat.fib (n - 4) := by
  have hrec := q13 (by omega : 2 ≤ n)
  have hmem : (4 : ℕ) ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, by omega⟩
  have hsplit : a n = 4 ^ Nat.fib (n - 4) +
      ∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k) := by
    rw [hrec, ← add_sum_erase _ _ hmem, a_4]
  rw [hsplit, Nat.add_sub_cancel_left, sum_mul]
  calc ∑ k ∈ (Ico 1 n).erase 4, (a k) ^ Nat.fib (n - k) * 2 ^ Nat.fib (n - 9)
      ≤ ∑ _k ∈ (Ico 1 n).erase 4, 4 ^ Nat.fib (n - 4) := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_erase.mp hk
        have hkI := mem_Ico.mp hk'.2
        exact q23 hn hkI.1 hkI.2 hk'.1 (fun j hj _ => q19 hj)
    _ = ((Ico 1 n).erase 4).card * 4 ^ Nat.fib (n - 4) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ n * 4 ^ Nat.fib (n - 4) := by
        gcongr
        calc ((Ico 1 n).erase 4).card ≤ (Ico 1 n).card := card_erase_le
          _ = n - 1 := Nat.card_Ico 1 n
          _ ≤ n := Nat.sub_le n 1

lemma q29 {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := by gcongr
      _ = 2 ^ (k + 1) := by ring

open Filter

lemma q14 :
    Tendsto (fun n : ℕ => (a n : ℝ) / (4 : ℝ) ^ Nat.fib (n - 4)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (1 : ℝ) + (512 : ℝ) / (n : ℝ)) atTop (nhds 1) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (512 : ℝ)))
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have hle : (4 : ℝ) ^ Nat.fib (n - 4) ≤ (a n : ℝ) := by
      exact_mod_cast q10 hn
    rw [le_div_iff₀ (by positivity)]
    linarith
  · filter_upwards [eventually_ge_atTop 14] with n hn
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ Nat.fib (n - 4) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.fib (n - 9) := by positivity
    have hle_a : 4 ^ Nat.fib (n - 4) ≤ a n := q10 (by omega)
    have hsub := q17 (by omega : 9 ≤ n)
    have hsubR : ((a n : ℝ) - (4 : ℝ) ^ Nat.fib (n - 4)) * (2 : ℝ) ^ Nat.fib (n - 9) ≤
        (n : ℝ) * (4 : ℝ) ^ Nat.fib (n - 4) := by
      have hcast : ((a n - 4 ^ Nat.fib (n - 4) : ℕ) : ℝ) = (a n : ℝ) - (4 : ℝ) ^ Nat.fib (n - 4) := by
        rw [Nat.cast_sub hle_a]; push_cast; rfl
      rw [← hcast]
      exact_mod_cast hsub
    have hfib_ge : n - 9 ≤ Nat.fib (n - 9) := q35 (by omega)
    have hsq : n ^ 2 ≤ 2 ^ n := q29 (by omega)
    have hpow_ge : (n : ℝ) ^ 2 ≤ (512 : ℝ) * (2 : ℝ) ^ Nat.fib (n - 9) := by
      have hnat : n ^ 2 ≤ 512 * 2 ^ Nat.fib (n - 9) := by
        calc n ^ 2 ≤ 2 ^ n := hsq
          _ = 2 ^ 9 * 2 ^ (n - 9) := by rw [← pow_add, show 9 + (n - 9) = n by omega]
          _ = 512 * 2 ^ (n - 9) := by norm_num
          _ ≤ 512 * 2 ^ Nat.fib (n - 9) := by gcongr; norm_num
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv1 : (a n : ℝ) / (4 : ℝ) ^ Nat.fib (n - 4) - 1 ≤ (n : ℝ) / (2 : ℝ) ^ Nat.fib (n - 9) := by
      rw [div_sub_one h4pos.ne', div_le_div_iff₀ h4pos h2pos]
      exact hsubR
    have hdiv2 : (n : ℝ) / (2 : ℝ) ^ Nat.fib (n - 9) ≤ 512 / (n : ℝ) := by
      rw [div_le_div_iff₀ h2pos hn_pos]
      nlinarith
    linarith

/-! ### Part 3: Binet's formula and exact asymptotic of `φ ^ (φ ^ (n - c))` -/

noncomputable def phi : ℝ := (1 + √  5) / 2
noncomputable def psi : ℝ := (1 - √  5) / 2
noncomputable def q3 : ℝ := 2 * log 2 / (log phi * √  5)
noncomputable def c_val : ℝ := 4 - log q3 / log phi

lemma q12 : 0 < √  5 := sqrt_pos.mpr (by norm_num)

lemma q25 : 1 < phi := by
  have h : 1 < √  5 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  unfold phi; linarith

lemma q21 : 0 < phi := by linarith [q25]

lemma q5 : 0 < log phi := log_pos q25

lemma q22 : 0 < q3 := by
  unfold q3
  have h2 : 0 < log 2 := log_pos (by norm_num)
  exact div_pos (by linarith) (mul_pos q5 q12)

lemma q40 : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : √  5 ^ 2 = 5 := sq_sqrt (by norm_num)
  nlinarith

lemma q39 : psi ^ 2 = psi + 1 := by
  unfold psi
  have h5 : √  5 ^ 2 = 5 := sq_sqrt (by norm_num)
  nlinarith

lemma q28 : |psi| < 1 := by
  have h1 : 1 < √  5 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : √  5 < 3 := by rw [sqrt_lt' (by norm_num)]; norm_num
  unfold psi
  rw [abs_lt]
  constructor <;> linarith

lemma q41 (m : ℕ) : (Nat.fib m : ℝ) = (phi ^ m - psi ^ m) / √  5 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, pow_one, phi, psi]
      have h5 : √  5 ≠ 0 := q12.ne'
      field_simp
      ring
    | k + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add, ih k (by omega), ih (k + 1) (by omega)]
      have h5 : √  5 ≠ 0 := q12.ne'
      have hphi : phi ^ (k + 2) = phi ^ k + phi ^ (k + 1) := by
        calc phi ^ (k + 2) = phi ^ k * phi ^ 2 := by ring
          _ = phi ^ k * (phi + 1) := by rw [q40]
          _ = phi ^ k + phi ^ (k + 1) := by ring
      have hpsi : psi ^ (k + 2) = psi ^ k + psi ^ (k + 1) := by
        calc psi ^ (k + 2) = psi ^ k * psi ^ 2 := by ring
          _ = psi ^ k * (psi + 1) := by rw [q39]
          _ = psi ^ k + psi ^ (k + 1) := by ring
      rw [hphi, hpsi]
      ring

lemma q15 {n : ℕ} (hn : 4 ≤ n) :
    phi ^ ((n : ℝ) - c_val) * log phi = log 4 * (phi ^ (n - 4) / √  5) := by
  have hsub : (n : ℝ) - c_val = ((n - 4 : ℕ) : ℝ) + log q3 / log phi := by
    unfold c_val
    have : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub hn]; norm_num
    linarith
  rw [hsub, rpow_add q21, rpow_natCast]
  have hrpow : phi ^ (log q3 / log phi) = q3 := by
    rw [rpow_def_of_pos q21]
    have hne : log phi ≠ 0 := q5.ne'
    rw [mul_div_cancel₀ _ hne, exp_log q22]
  rw [hrpow]
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; ring
  unfold q3
  have hne : log phi ≠ 0 := q5.ne'
  rw [hlog4]
  field_simp

lemma q11 :
    Tendsto (fun n : ℕ => phi ^ (phi ^ ((n : ℝ) - c_val)) / (4 : ℝ) ^ Nat.fib (n - 4))
      atTop (nhds 1) := by
  have hpsi_zero : Tendsto (fun n : ℕ => psi ^ (n - 4)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one q28).comp
      (tendsto_sub_atTop_nat 4)
  have hexp : Tendsto (fun n : ℕ => exp (log 4 * (psi ^ (n - 4) / √  5)))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => log 4 * (psi ^ (n - 4) / √  5)) atTop (nhds 0) := by
      simpa using (hpsi_zero.div_const (√  5)).const_mul (log 4)
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp h0
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have h1 : phi ^ (phi ^ ((n : ℝ) - c_val)) =
      exp (log 4 * (phi ^ (n - 4) / √  5)) := by
    rw [rpow_def_of_pos q21, mul_comm, q15 hn]
  have h2 : (4 : ℝ) ^ Nat.fib (n - 4) = exp (log 4 * (Nat.fib (n - 4) : ℝ)) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]
  rw [h1, h2, ← exp_sub, q41 (n - 4)]
  congr 1
  ring

lemma tendsto_main_ratio :
    Tendsto (fun n : ℕ => phi ^ (phi ^ ((n : ℝ) - c_val)) / (a n : ℝ)) atTop (nhds 1) := by
  have hdiv : Tendsto (fun n : ℕ =>
      (phi ^ (phi ^ ((n : ℝ) - c_val)) / (4 : ℝ) ^ Nat.fib (n - 4)) /
      ((a n : ℝ) / (4 : ℝ) ^ Nat.fib (n - 4))) atTop (nhds (1 / 1)) :=
    q11.div q14 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  have h4ne : (4 : ℝ) ^ Nat.fib (n - 4) ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ h4ne]

/-! ### Part 4: High-precision numerical bound `|c_val - 3.47348961175710091| < 1e-17` -/

lemma q34 (t : ℝ) (N : ℕ) :
    (1 - t ^ 2) * ∑ k ∈ range N, t ^ (2 * k) = 1 - t ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma q6 (N : ℕ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt
      (fun x : ℝ => log ((1 + x) / (1 - x)) -
        2 * ∑ k ∈ range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd_log : HasDerivAt (fun x => log ((1 + x) / (1 - x)))
      (2 / (1 - t ^ 2)) t := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hq0 := ha.fun_div hb h1m.ne'
    have hq_val : (1 * (1 - t) - (1 + t) * -1) / (1 - t) ^ 2 = 2 / (1 - t) ^ 2 := by ring
    rw [hq_val] at hq0
    have hcomp := hq0.log (div_pos h1p h1m).ne'
    have hcomp_val : 2 / (1 - t) ^ 2 / ((1 + t) / (1 - t)) = 2 / (1 - t ^ 2) := by
      field_simp [h1p.ne', h1m.ne', h1t2]; ring
    rw [hcomp_val] at hcomp
    exact hcomp
  have hd_sum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ range N, t ^ (2 * k)) t := by
    have hterm : ∀ k ∈ range N,
        HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (t ^ (2 * k)) t := by
      intro k _
      have hp := (hasDerivAt_pow (2 * k + 1) t).div_const (2 * (k : ℝ) + 1)
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hval : ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k + 1 - 1) / (2 * (k : ℝ) + 1) = t ^ (2 * k) := by
        rw [Nat.add_sub_cancel]; push_cast; field_simp
      rw [hval] at hp
      exact hp
    exact HasDerivAt.fun_sum hterm
  have hsub := hd_log.fun_sub (hd_sum.const_mul 2)
  have hval : 2 / (1 - t ^ 2) - 2 * ∑ k ∈ range N, t ^ (2 * k) =
      2 * t ^ (2 * N) / (1 - t ^ 2) := by
    have hg := q34 t N
    field_simp [h1t2]
    linarith
  rw [hval] at hsub
  exact hsub

lemma q8 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    2 * ∑ k ∈ range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤
      log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun x => log ((1 + x) / (1 - x)) -
    2 * ∑ k ∈ range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hf_deriv : ∀ x ∈ Set.Icc 0 u, HasDerivAt f (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    exact q6 N (t := x) (by linarith [hx.1]) (by linarith [hx.2])
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      have hx0 : 0 ≤ x := hxI.1
      rw [(hf_deriv x hxI).deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hxI.1, hxI.2]
      exact div_nonneg (by positivity) hden.le
  have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

lemma q7 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    log ((1 + u) / (1 - u)) ≤
      2 * ∑ k ∈ range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) +
        2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2)) := by
  let f : ℝ → ℝ := fun x => log ((1 + x) / (1 - x)) -
    2 * ∑ k ∈ range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) -
    2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2))
  have hf_deriv : ∀ x ∈ Set.Icc 0 u,
      HasDerivAt f (2 * x ^ (2 * N) / (1 - x ^ 2) - 2 * x ^ (2 * N) / (1 - u ^ 2)) x := by
    intro x hx
    have h1 := q6 N (t := x) (by linarith [hx.1]) (by linarith [hx.2])
    have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - u ^ 2)))
        (2 * x ^ (2 * N) / (1 - u ^ 2)) x := by
      have hp := ((hasDerivAt_pow (2 * N + 1) x).const_mul 2).div_const
        ((2 * (N : ℝ) + 1) * (1 - u ^ 2))
      have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith
      have hval : 2 * (((2 * N + 1 : ℕ) : ℝ) * x ^ (2 * N + 1 - 1)) /
          ((2 * (N : ℝ) + 1) * (1 - u ^ 2)) = 2 * x ^ (2 * N) / (1 - u ^ 2) := by
        rw [Nat.add_sub_cancel]; push_cast; field_simp
      rw [hval] at hp
      exact hp
    exact h1.fun_sub h2
  have hanti : AntitoneOn f (Set.Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      have hx0 : 0 ≤ x := hxI.1
      rw [(hf_deriv x hxI).deriv]
      have hd1 : 0 < 1 - x ^ 2 := by nlinarith [hxI.1, hxI.2]
      have hd2 : 0 < 1 - u ^ 2 := by nlinarith
      have hle : 1 - u ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hxI.1, hxI.2]
      have hdiv : 2 * x ^ (2 * N) / (1 - x ^ 2) ≤ 2 * x ^ (2 * N) / (1 - u ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hd2 hle
      linarith
  have hle := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

lemma q20 :
    (22360679774997896964 : ℝ) / 10 ^ 19 ≤ √  5 ∧
    √  5 ≤ (22360679774997896965 : ℝ) / 10 ^ 19 := by
  constructor
  · rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [sqrt_le_left (by norm_num)]; norm_num

lemma q33 :
    (6931471805599453094 : ℝ) / 10 ^ 19 ≤ log 2 ∧
    log 2 ≤ (6931471805599453095 : ℝ) / 10 ^ 19 := by
  have heq : (2 : ℝ) = (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) := by norm_num
  rw [heq]
  constructor
  · have h := q8 (u := 1 / 3) (by norm_num) (by norm_num) 19
    refine le_trans ?_ h
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  · have h := q7 (u := 1 / 3) (by norm_num) (by norm_num) 19
    refine le_trans h ?_
    simp only [sum_range_succ, sum_range_zero]
    norm_num

lemma q27 :
    (4700036292457355536 : ℝ) / 10 ^ 19 ≤ log (8 / 5) ∧
    log (8 / 5) ≤ (4700036292457355537 : ℝ) / 10 ^ 19 := by
  have heq : (8 / 5 : ℝ) = (1 + (3 / 13 : ℝ)) / (1 - (3 / 13 : ℝ)) := by norm_num
  rw [heq]
  constructor
  · have h := q8 (u := 3 / 13) (by norm_num) (by norm_num) 15
    refine le_trans ?_ h
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  · have h := q7 (u := 3 / 13) (by norm_num) (by norm_num) 15
    refine le_trans h ?_
    simp only [sum_range_succ, sum_range_zero]
    norm_num

lemma q16 :
    (4812118250596034472 : ℝ) / 10 ^ 19 ≤ log phi ∧
    log phi ≤ (4812118250596034476 : ℝ) / 10 ^ 19 := by
  have hs := q20
  have h85 := q27
  have hsplit : log phi = log (8 / 5) + log (5 * phi / 8) := by
    have hphi := q21
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1; ring
  rw [hsplit]
  have hy_lo : (1 + (56040392403998462 : ℝ) / 10 ^ 19) /
      (1 - (56040392403998462 : ℝ) / 10 ^ 19) ≤ 5 * phi / 8 := by
    unfold phi; linarith [hs.1]
  have hy_hi : 5 * phi / 8 ≤ (1 + (56040392403998463 : ℝ) / 10 ^ 19) /
      (1 - (56040392403998463 : ℝ) / 10 ^ 19) := by
    unfold phi; linarith [hs.2]
  have hlny_lo : (112081958138678936 : ℝ) / 10 ^ 19 ≤ log (5 * phi / 8) := by
    have h1 := q8 (u := (56040392403998462 : ℝ) / 10 ^ 19) (by norm_num) (by norm_num) 4
    have h2 : log ((1 + (56040392403998462 : ℝ) / 10 ^ 19) /
        (1 - (56040392403998462 : ℝ) / 10 ^ 19)) ≤ log (5 * phi / 8) :=
      log_le_log (by norm_num) hy_lo
    have h3 : (112081958138678936 : ℝ) / 10 ^ 19 ≤
        2 * ∑ k ∈ range 4,
          ((56040392403998462 : ℝ) / 10 ^ 19) ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    linarith
  have hlny_hi : log (5 * phi / 8) ≤ (112081958138678939 : ℝ) / 10 ^ 19 := by
    have h1 := q7 (u := (56040392403998463 : ℝ) / 10 ^ 19) (by norm_num) (by norm_num) 4
    have h2 : log (5 * phi / 8) ≤ log ((1 + (56040392403998463 : ℝ) / 10 ^ 19) /
        (1 - (56040392403998463 : ℝ) / 10 ^ 19)) :=
      log_le_log (by have := q21; positivity) hy_hi
    have h3 : 2 * ∑ k ∈ range 4,
          ((56040392403998463 : ℝ) / 10 ^ 19) ^ (2 * k + 1) / (2 * k + 1 : ℝ) +
          2 * ((56040392403998463 : ℝ) / 10 ^ 19) ^ (2 * 4 + 1) /
            ((2 * 4 + 1 : ℝ) * (1 - ((56040392403998463 : ℝ) / 10 ^ 19) ^ 2)) ≤
        (112081958138678939 : ℝ) / 10 ^ 19 := by
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    linarith
  constructor <;> linarith

lemma q26 :
    (2513144282809060776 : ℝ) / 10 ^ 19 ≤ log (9 / 7) ∧
    log (9 / 7) ≤ (2513144282809060777 : ℝ) / 10 ^ 19 := by
  have heq : (9 / 7 : ℝ) = (1 + (1 / 8 : ℝ)) / (1 - (1 / 8 : ℝ)) := by norm_num
  rw [heq]
  constructor
  · have h := q8 (u := 1 / 8) (by norm_num) (by norm_num) 10
    refine le_trans ?_ h
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  · have h := q7 (u := 1 / 8) (by norm_num) (by norm_num) 10
    refine le_trans h ?_
    simp only [sum_range_succ, sum_range_zero]
    norm_num

lemma q31 :
    (2533630248392058463 : ℝ) / 10 ^ 19 ≤ log q3 ∧
    log q3 ≤ (2533630248392058477 : ℝ) / 10 ^ 19 := by
  have hs := q20
  have h2 := q33
  have hp := q16
  have h97 := q26
  have hz_lo : 2 * ((6931471805599453094 : ℝ) / 10 ^ 19) /
      (((4812118250596034476 : ℝ) / 10 ^ 19) * ((22360679774997896965 : ℝ) / 10 ^ 19)) ≤ q3 := by
    unfold q3
    apply div_le_div₀ (by positivity) (by linarith [h2.1])
      (mul_pos q5 q12)
    exact mul_le_mul hp.2 hs.2 q12.le (by norm_num)
  have hz_hi : q3 ≤ 2 * ((6931471805599453095 : ℝ) / 10 ^ 19) /
      (((4812118250596034472 : ℝ) / 10 ^ 19) * ((22360679774997896964 : ℝ) / 10 ^ 19)) := by
    unfold q3
    apply div_le_div₀ (by positivity) (by linarith [h2.2]) (by positivity)
    exact mul_le_mul hp.1 hs.1 (by norm_num) q5.le
  have hsplit : log q3 = log (9 / 7) + log (7 * q3 / 9) := by
    have hz := q22
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1; ring
  rw [hsplit]
  have hw_lo : (1 + (10242979209232339 : ℝ) / 10 ^ 19) /
      (1 - (10242979209232339 : ℝ) / 10 ^ 19) ≤ 7 * q3 / 9 := by
    have hnum : (1 + (10242979209232339 : ℝ) / 10 ^ 19) /
        (1 - (10242979209232339 : ℝ) / 10 ^ 19) ≤
        7 * (2 * ((6931471805599453094 : ℝ) / 10 ^ 19) /
          (((4812118250596034476 : ℝ) / 10 ^ 19) * ((22360679774997896965 : ℝ) / 10 ^ 19))) / 9 := by
      norm_num
    linarith
  have hw_hi : 7 * q3 / 9 ≤ (1 + (10242979209232345 : ℝ) / 10 ^ 19) /
      (1 - (10242979209232345 : ℝ) / 10 ^ 19) := by
    have hnum : 7 * (2 * ((6931471805599453095 : ℝ) / 10 ^ 19) /
          (((4812118250596034472 : ℝ) / 10 ^ 19) * ((22360679774997896964 : ℝ) / 10 ^ 19))) / 9 ≤
        (1 + (10242979209232345 : ℝ) / 10 ^ 19) /
          (1 - (10242979209232345 : ℝ) / 10 ^ 19) := by
      norm_num
    linarith
  have hlnw_lo : (20485965582997687 : ℝ) / 10 ^ 19 ≤ log (7 * q3 / 9) := by
    have h1 := q8 (u := (10242979209232339 : ℝ) / 10 ^ 19) (by norm_num) (by norm_num) 3
    have h2' : log ((1 + (10242979209232339 : ℝ) / 10 ^ 19) /
        (1 - (10242979209232339 : ℝ) / 10 ^ 19)) ≤ log (7 * q3 / 9) :=
      log_le_log (by norm_num) hw_lo
    have h3 : (20485965582997687 : ℝ) / 10 ^ 19 ≤
        2 * ∑ k ∈ range 3,
          ((10242979209232339 : ℝ) / 10 ^ 19) ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    linarith
  have hlnw_hi : log (7 * q3 / 9) ≤ (20485965582997700 : ℝ) / 10 ^ 19 := by
    have h1 := q7 (u := (10242979209232345 : ℝ) / 10 ^ 19) (by norm_num) (by norm_num) 3
    have h2' : log (7 * q3 / 9) ≤ log ((1 + (10242979209232345 : ℝ) / 10 ^ 19) /
        (1 - (10242979209232345 : ℝ) / 10 ^ 19)) :=
      log_le_log (by have := q22; positivity) hw_hi
    have h3 : 2 * ∑ k ∈ range 3,
          ((10242979209232345 : ℝ) / 10 ^ 19) ^ (2 * k + 1) / (2 * k + 1 : ℝ) +
          2 * ((10242979209232345 : ℝ) / 10 ^ 19) ^ (2 * 3 + 1) /
            ((2 * 3 + 1 : ℝ) * (1 - ((10242979209232345 : ℝ) / 10 ^ 19) ^ 2)) ≤
        (20485965582997700 : ℝ) / 10 ^ 19 := by
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    linarith
  constructor <;> linarith

lemma c_val_approx : |c_val - 3.47348961175710091| < 1e-17 := by
  have hp := q16
  have hz := q31
  have hq_lo : ((2533630248392058463 : ℝ) / 10 ^ 19) / ((4812118250596034476 : ℝ) / 10 ^ 19) ≤
      log q3 / log phi := by
    apply div_le_div₀ (by linarith [hz.1]) hz.1 q5 hp.2
  have hq_hi : log q3 / log phi ≤
      ((2533630248392058477 : ℝ) / 10 ^ 19) / ((4812118250596034472 : ℝ) / 10 ^ 19) := by
    apply div_le_div₀ (by norm_num) hz.2 (by norm_num) hp.1
  unfold c_val
  rw [abs_lt]
  constructor
  · have : (3.47348961175710091 : ℝ) - 1e-17 <
        4 - ((2533630248392058477 : ℝ) / 10 ^ 19) / ((4812118250596034472 : ℝ) / 10 ^ 19) := by
      norm_num
    linarith
  · have : 4 - ((2533630248392058463 : ℝ) / 10 ^ 19) / ((4812118250596034476 : ℝ) / 10 ^ 19) <
        (3.47348961175710091 : ℝ) + 1e-17 := by
      norm_num
    linarith

end OEIS_A135422_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a135422.main :=
  ⟨OEIS_A135422_Proof.c_val, OEIS_A135422_Proof.c_val_approx,
    OEIS_A135422_Proof.tendsto_main_ratio⟩
