import OMAStatements.S_arxiv_2301_11369
import Mathlib

open OMA.S_arxiv_2301_11369 in
lemma OMA.P2301.sub_eigen (q : ℕ) (l1 l2 : ℂ) (f g : ℕ → ℕ → ℂ)
    (hf : IsEigen q l1 l2 f) (hg : IsEigen q l1 l2 g) :
    IsEigen q l1 l2 (fun a b => f a b - g a b) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  refine ⟨?_, fun d hd => ?_, fun d hd => ?_, fun d1 d2 h1 h2 => ?_, ?_, fun d hd => ?_,
    fun d hd => ?_, fun d1 d2 h1 h2 => ?_⟩
  · linear_combination f1 - g1
  · linear_combination f2 d hd - g2 d hd
  · linear_combination f3 d hd - g3 d hd
  · linear_combination f4 d1 d2 h1 h2 - g4 d1 d2 h1 h2
  · linear_combination f5 - g5
  · linear_combination f6 d hd - g6 d hd
  · linear_combination f7 d hd - g7 d hd
  · linear_combination f8 d1 d2 h1 h2 - g8 d1 d2 h1 h2

open OMA.S_arxiv_2301_11369 in
lemma OMA.P2301.zero (q : ℕ) (hq : 1 < q) (l1 l2 : ℂ) (h : ℕ → ℕ → ℂ)
    (he : IsEigen q l1 l2 h) (h0 : h 0 0 = 0) :
    ∀ n a b, a ≤ b → a + b = n → h a b = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := he
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq2 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hqq : (q : ℂ) ^ 2 + q ≠ 0 := by
    have : (0 : ℝ) < (q : ℝ) ^ 2 + q := by positivity
    intro hc
    have := congrArg Complex.re hc
    simp at this
    norm_cast at this
    have : 0 < q ^ 2 + q := by positivity
    omega
  have hqqq : (q : ℂ) ^ 2 + q + 1 ≠ 0 := by
    intro hc
    have : ((q ^ 2 + q + 1 : ℕ) : ℂ) = 0 := by push_cast; exact hc
    have : q ^ 2 + q + 1 = 0 := by exact_mod_cast this
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- vertices with a ≥ 1 at sum n
    have stepA : ∀ a b, 1 ≤ a → a ≤ b → a + b = n → h a b = 0 := by
      intro a b ha hab hn
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rcases Nat.eq_zero_or_pos a' with ha' | ha'
      · subst ha'
        rcases Nat.eq_zero_or_pos b' with hb' | hb'
        · subst hb'
          have := e1; rw [h0, mul_zero] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hqqq
        · have := e2 b' hb'
          rw [ih b' (by omega) 0 b' (by omega) (by omega),
            ih (b' - 1) (by omega) 0 (b' - 1) (by omega) (by omega)] at this
          simp only [mul_zero, add_zero] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hqq
      · rcases Nat.lt_or_ge a' b' with hlt | hge
        · have := e4 a' b' ha' hlt
          rw [ih (a' + b') (by omega) a' b' (by omega) rfl,
            ih (a' + (b' - 1)) (by omega) a' (b' - 1) (by omega) rfl,
            ih (a' - 1 + b') (by omega) (a' - 1) b' (by omega) rfl] at this
          simp only [mul_zero, add_zero] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hq2
        · have hab' : a' = b' := by omega
          subst hab'
          have := e3 a' ha'
          rw [ih (a' + a') (by omega) a' a' le_rfl rfl,
            ih (a' - 1 + a') (by omega) (a' - 1) a' (by omega) rfl] at this
          simp only [mul_zero, add_zero] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hq2
    intro a b hab hn
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rcases Nat.lt_or_ge b 2 with hb | hb
      · interval_cases b
        · exact h0
        · have := e5; rw [h0, mul_zero] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hqqq
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have := e6 c (by omega)
        rw [ih c (by omega) 0 c (by omega) (by omega),
          stepA 1 c le_rfl (by omega) (by omega)] at this
        simp only [mul_zero, add_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hq2
    · exact stepA a b ha hab hn

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_11369.main := by
  intro q hq l1 l2 f g hf hg h0 a b hab
  have := OMA.P2301.zero q hq l1 l2 _ (OMA.P2301.sub_eigen q l1 l2 f g hf hg)
    (by simp [h0]) (a + b) a b hab rfl
  exact sub_eq_zero.mp this
