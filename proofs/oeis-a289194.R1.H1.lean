import OMAReductions.R_oeis_a289194_R1

open OMA.S_oeis_a289194

def OMA.aux_nioB (x : ℕ) : Bool :=
  (List.range 10).all fun i =>
    !x.testBit i || x.testBit (i + 1) || (decide (0 < i) && x.testBit (i - 1))

theorem OMA.aux_nioB_iff (x : ℕ) (hx : x < 1024) : OMA.aux_nioB x = true ↔ NoIsolatedOne x := by
  unfold OMA.aux_nioB NoIsolatedOne
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    rcases Nat.lt_or_ge i 10 with h10 | h10
    · have := h i (List.mem_range.mpr h10)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with (h1 | h1) | h1
      · rw [h1] at hi; exact absurd hi (by simp)
      · exact Or.inl h1
      · exact Or.inr h1
    · have hlt : x < 2 ^ i := lt_of_lt_of_le hx (by
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h10)
      rw [Nat.testBit_lt_two_pow hlt] at hi
      exact absurd hi (by simp)
  · intro h i _
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
    by_cases hb : x.testBit i = true
    · rcases h i hb with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
    · exact Or.inl (Or.inl (by simpa using hb))

def OMA.aux_f (k : ℕ) : ℕ := ([1, 3, 2, 6, 4, 7, 8, 12, 5, 11] : List ℕ).getD k 0

theorem OMA.aux_f_pos : ∀ n : ℕ, n < 9 → 0 < OMA.aux_f (n + 1) := by decide

theorem OMA.aux_f_new : ∀ n : ℕ, n < 9 → ∀ k : ℕ, k ≤ n → OMA.aux_f k ≠ OMA.aux_f (n + 1) := by decide

theorem OMA.aux_f_ok : ∀ n : ℕ, n < 9 → OMA.aux_f n * OMA.aux_f (n + 1) < 1024 ∧ OMA.aux_nioB (OMA.aux_f n * OMA.aux_f (n + 1)) = true := by
  decide

theorem OMA.aux_f_small : ∀ n : ℕ, n < 9 → ∀ m : ℕ, m < OMA.aux_f (n + 1) → 0 < m →
    OMA.aux_f n * m < 1024 ∧ (OMA.aux_nioB (OMA.aux_f n * m) = true → ∃ k : ℕ, k ≤ n ∧ OMA.aux_f k = m) := by
  decide

theorem OMA.aux_vals (a : ℕ → ℕ) (ha : IsSeq a) : ∀ n : ℕ, n ≤ 9 → ∀ k : ℕ, k ≤ n → a k = OMA.aux_f k := by
  obtain ⟨h0, hs⟩ := ha
  intro n
  induction n with
  | zero =>
    intro _ k hk
    have : k = 0 := by omega
    rw [this, h0]; rfl
  | succ n ih =>
    intro hn k hk
    have hprev := ih (by omega)
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact hprev k (by omega)
    · have hk' : k = n + 1 := by omega
      rw [hk']
      have hn9 : n < 9 := by omega
      have han : a n = OMA.aux_f n := hprev n le_rfl
      obtain ⟨hmem, hlow⟩ := hs n
      have hv : OMA.aux_f (n + 1) ∈ {m : ℕ | 0 < m ∧ (∀ k ≤ n, a k ≠ m) ∧ NoIsolatedOne (a n * m)} := by
        refine ⟨OMA.aux_f_pos n hn9, fun j hj => ?_, ?_⟩
        · rw [hprev j hj]; exact OMA.aux_f_new n hn9 j hj
        · rw [han]
          exact (OMA.aux_nioB_iff _ (OMA.aux_f_ok n hn9).1).mp (OMA.aux_f_ok n hn9).2
      have hle : a (n + 1) ≤ OMA.aux_f (n + 1) := hlow hv
      by_contra hne
      have hlt : a (n + 1) < OMA.aux_f (n + 1) := lt_of_le_of_ne hle hne
      obtain ⟨hpos, hfresh, hnio⟩ := hmem
      obtain ⟨hb, hex⟩ := OMA.aux_f_small n hn9 (a (n + 1)) hlt hpos
      rw [han] at hnio
      obtain ⟨j, hj, hjm⟩ := hex ((OMA.aux_nioB_iff _ hb).mpr hnio)
      exact hfresh j hj (by rw [hprev j hj]; exact hjm)

theorem OMA.aux_main : ∀ a : ℕ → ℕ, IsSeq a →
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 4 ∧
    a 5 = 7 ∧ a 6 = 8 ∧ a 7 = 12 ∧ a 8 = 5 ∧ a 9 = 11 := by
  intro a ha
  have h := OMA.aux_vals a ha 9 le_rfl
  exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num),
    h 8 (by norm_num), h 9 (by norm_num)⟩

theorem OMA.solution : OMA.R_oeis_a289194_R1.H1 := OMA.aux_main
