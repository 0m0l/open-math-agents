import OMAStatements.S_oeis_a342348

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma digits_le_three_iff_pow {b : ℕ} (hb : 1 < b) (m : ℕ) :
    (∀ d ∈ Nat.digits b m, d ≤ 3) ↔ ∀ k : ℕ, (m / b ^ k) % b ≤ 3 := by
  constructor
  · intro hdig k
    induction k generalizing m with
    | zero =>
      rw [pow_zero, Nat.div_one]
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp
      · rw [Nat.digits_def' hb hm_pos] at hdig
        exact hdig (m % b) (List.mem_cons_self)
    | succ k ih =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp
      · rw [Nat.digits_def' hb hm_pos] at hdig
        exact ih (m / b) (fun d hd => hdig d (List.mem_cons_of_mem _ hd))
  · induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hpow d hd
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · rw [Nat.digits_zero] at hd
        cases hd
      · rw [Nat.digits_def' hb hm_pos] at hd
        rcases List.mem_cons.mp hd with rfl | htail
        · simpa using hpow 0
        · have hlt : m / b < m := Nat.div_lt_self hm_pos hb
          refine ih (m / b) hlt (fun k => ?_) d htail
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          exact hpow (k + 1)

private lemma smallDigits_iff_five_to_n {n : ℕ} (hn4 : 4 ≤ n) (m : ℕ) :
    OMA.S_oeis_a342348.SmallDigits n m ↔
      ∀ b : ℕ, 5 ≤ b → b ≤ n → ∀ k : ℕ, (m / b ^ k) % b ≤ 3 := by
  unfold OMA.S_oeis_a342348.SmallDigits
  constructor
  · intro h b hb5 hbn
    exact (digits_le_three_iff_pow (by omega) m).mp (h b (by omega) hbn)
  · intro h b hb2 hbn
    by_cases hb4 : b ≤ 4
    · intro d hd
      have hlt : d < b := Nat.digits_lt_base (by omega) hd
      omega
    · exact (digits_le_three_iff_pow (by omega) m).mpr (h b (by omega) hbn)

private lemma smallDigits_nine_8281 :
    OMA.S_oeis_a342348.SmallDigits 9 8281 := by
  rw [smallDigits_iff_five_to_n (by omega)]
  intro b hb5 hb9 k
  by_cases hk7 : 7 ≤ k
  · have hpow_gt : 8281 < b ^ k := by
      have h5k : 5 ^ 7 ≤ b ^ k :=
        le_trans (Nat.pow_le_pow_left hb5 7) (Nat.pow_le_pow_right (by omega) hk7)
      norm_num at h5k
      omega
    rw [Nat.div_eq_of_lt hpow_gt]
    simp
  · rcases (show b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private def check5to9 (m : ℕ) : Bool :=
  (List.range 4).all fun k =>
    decide ((m / 5 ^ k) % 5 ≤ 3 ∧ (m / 6 ^ k) % 6 ≤ 3 ∧
      (m / 7 ^ k) % 7 ≤ 3 ∧ (m / 8 ^ k) % 8 ≤ 3 ∧ (m / 9 ^ k) % 9 ≤ 3)

private lemma no_survivor_base10_4digit :
    ∀ d₃ ∈ List.range 4, ∀ d₂ ∈ List.range 4, ∀ d₁ ∈ List.range 4, ∀ d₀ ∈ List.range 4,
      3 < 1000 * d₃ + 100 * d₂ + 10 * d₁ + d₀ →
        check5to9 (1000 * d₃ + 100 * d₂ + 10 * d₁ + d₀) = false := by
  decide

private lemma not_smallDigits_ten_lt_10000 {m : ℕ} (hm3 : 3 < m) (hmlt : m < 10000) :
    ¬ OMA.S_oeis_a342348.SmallDigits 10 m := by
  rw [smallDigits_iff_five_to_n (by omega)]
  intro h
  set d₀ := m % 10
  set d₁ := (m / 10) % 10
  set d₂ := (m / 100) % 10
  set d₃ := (m / 1000) % 10
  have hd₀ : d₀ ≤ 3 := by simpa [d₀] using h 10 (by omega) (by omega) 0
  have hd₁ : d₁ ≤ 3 := by simpa [d₁] using h 10 (by omega) (by omega) 1
  have hd₂ : d₂ ≤ 3 := by
    have := h 10 (by omega) (by omega) 2
    simpa [d₂] using this
  have hd₃ : d₃ ≤ 3 := by
    have := h 10 (by omega) (by omega) 3
    simpa [d₃] using this
  have hm_eq : m = 1000 * d₃ + 100 * d₂ + 10 * d₁ + d₀ := by omega
  have hfalse := no_survivor_base10_4digit
    d₃ (List.mem_range.mpr (by omega))
    d₂ (List.mem_range.mpr (by omega))
    d₁ (List.mem_range.mpr (by omega))
    d₀ (List.mem_range.mpr (by omega))
    (by omega)
  rw [← hm_eq] at hfalse
  have htrue : check5to9 m = true := by
    simp only [check5to9, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro k _
    exact ⟨h 5 (by omega) (by omega) k, h 6 (by omega) (by omega) k,
      h 7 (by omega) (by omega) k, h 8 (by omega) (by omega) k,
      h 9 (by omega) (by omega) k⟩
  rw [htrue] at hfalse
  cases hfalse

private lemma main_from_hyps
    (h1 : ∀ m : ℕ, 10000 ≤ m → m % 2 = 0 →
      ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3)
    (h2 : ∀ m : ℕ, 10000 ≤ m → m % 2 = 1 →
      ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3) :
    type_of% @OMA.S_oeis_a342348.main := by
  have _h8281 := smallDigits_nine_8281
  rintro ⟨m, hm3, hsd⟩
  by_cases hlt : m < 10000
  · exact not_smallDigits_ten_lt_10000 hm3 hlt hsd
  · rw [smallDigits_iff_five_to_n (by omega)] at hsd
    by_cases hev : m % 2 = 0
    · exact h1 m (by omega) hev hsd
    · exact h2 m (by omega) (by omega) hsd

namespace OMA.R_oeis_a342348_R1

/-- Non-existence of even m ≥ 10000 whose quotient digits (m / b^k) % b are at most 3 in all
bases 5 ≤ b ≤ 10. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000 ≤ m → m % 2 = 0 →
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

/-- Non-existence of odd m ≥ 10000 whose quotient digits (m / b^k) % b are at most 3 in all
bases 5 ≤ b ≤ 10. -/
def H2 : Prop :=
  ∀ m : ℕ, 10000 ≤ m → m % 2 = 1 →
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342348.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a342348.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro m hm _ hpow
    exact hmain ⟨m, by omega, (smallDigits_iff_five_to_n (by omega) m).mpr hpow⟩
  · intro m hm _ hpow
    exact hmain ⟨m, by omega, (smallDigits_iff_five_to_n (by omega) m).mpr hpow⟩

end OMA.R_oeis_a342348_R1
