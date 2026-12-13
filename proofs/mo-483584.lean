import OMAStatements.S_mo_483584
import Mathlib

namespace OMA.W233c

open OMA.S_mo_483584

theorem tree_two (a b : ℕ) (h : tree a b) : 2 ≤ a ^ 2 + b ^ 2 := by
  rcases h with ⟨_, hp | ⟨_, hp, _⟩⟩
  · exact hp.two_le
  · have := hp.two_le
    nlinarith

theorem fin_check (N : ℕ) (u k M : ℤ) (hN : N ≤ 121)
    (H : ∀ a : ℕ, a < 11 → ∀ b : ℕ, b < 11 → a ^ 2 + b ^ 2 < N → (u * a - k * b) ^ 2 < M →
      ¬ tree a b)
    (a b : ℕ) (h1 : a ^ 2 + b ^ 2 < N) (h2 : (u * a - k * b) ^ 2 < M) : ¬ tree a b := by
  have ha : a < 11 := by nlinarith
  have hb : b < 11 := by nlinarith
  exact H a ha b hb h1 h2

theorem c9 : ∀ a : ℕ, a < 11 → ∀ b : ℕ, b < 11 → a ^ 2 + b ^ 2 < 9 →
    ((0 : ℤ) * a - 1 * b) ^ 2 < 1 → ¬ tree a b := by
  intro a ha b hb h1 h2
  revert h1 h2
  interval_cases a <;> interval_cases b <;> norm_num [tree]

theorem c17 : ∀ a : ℕ, a < 11 → ∀ b : ℕ, b < 11 → a ^ 2 + b ^ 2 < 17 →
    ((1 : ℤ) * a - 5 * b) ^ 2 < 9 → ¬ tree a b := by
  intro a ha b hb h1 h2
  revert h1 h2
  interval_cases a <;> interval_cases b <;> norm_num [tree]

theorem c37 : ∀ a : ℕ, a < 11 → ∀ b : ℕ, b < 11 → a ^ 2 + b ^ 2 < 37 →
    ((1 : ℤ) * a - 7 * b) ^ 2 < 9 → ¬ tree a b := by
  intro a ha b hb h1 h2
  revert h1 h2
  interval_cases a <;> interval_cases b <;> norm_num [tree]

theorem c101 : ∀ a : ℕ, a < 11 → ∀ b : ℕ, b < 11 → a ^ 2 + b ^ 2 < 101 →
    ((1 : ℤ) * a - 9 * b) ^ 2 < 9 → ¬ tree a b := by
  intro a ha b hb h1 h2
  revert h1 h2
  interval_cases a <;> interval_cases b <;> norm_num [tree]

theorem c_inf (a b : ℕ) (h : ((1 : ℤ) * a - 3 * b) ^ 2 < 1) : ¬ tree a b := by
  have h0 : (a : ℤ) - 3 * b = 0 := by
    rcases lt_trichotomy ((a : ℤ) - 3 * b) 0 with h1 | h1 | h1
    · nlinarith
    · exact h1
    · nlinarith
  have hab : a = 3 * b := by omega
  subst hab
  rintro ⟨_, hp | ⟨hb, hp, _⟩⟩
  · have hd : 2 ∣ (3 * b) ^ 2 + b ^ 2 := ⟨5 * b ^ 2, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h2 | h2
    · omega
    · have : (3 * b) ^ 2 + b ^ 2 = 10 * b ^ 2 := by ring
      omega
  · subst hb
    exact Nat.not_prime_zero hp

theorem wit (R r t : ℝ) (a b : ℕ) (c : ℝ) (htree : tree a b)
    (hn : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) ≤ R ^ 2) (hc : c ≤ r ^ 2)
    (hq : ((a : ℝ) * t - b) ^ 2 ≤ c * (1 + t ^ 2)) :
    ∃ a b : ℕ, tree a b ∧ (a:ℝ)^2+(b:ℝ)^2 ≤ R^2 ∧ ((a:ℝ)*t-b)^2 ≤ r^2*(1+t^2) := by
  refine ⟨a, b, htree, by push_cast at hn; exact hn, hq.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end OMA.W233c

open OMA.S_mo_483584 OMA.W233c in
theorem OMA.solution : type_of% @OMA.S_mo_483584.main := by
  intro R r hR hr
  constructor
  · intro hb
    obtain ⟨a, b, ht, hn, _⟩ := hb 0 le_rfl zero_le_one
    have h2 : (2 : ℝ) ≤ R ^ 2 := by
      have h := tree_two a b ht
      have h' : (2 : ℝ) ≤ ((a ^ 2 + b ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    refine ⟨h2, ?_⟩
    by_contra hlt
    push Not at hlt
    unfold criticalSq at hlt
    split_ifs at hlt with h9 h17 h37 h101
    · obtain ⟨a, b, ht, hn, hd⟩ := hb 0 le_rfl zero_le_one
      refine fin_check 9 0 1 1 (by norm_num) c9 a b ?_ ?_ ht
      · have : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) < 9 := by push_cast; linarith
        exact_mod_cast this
      · have : ((((0 : ℤ) * a - 1 * b) ^ 2 : ℤ) : ℝ) < 1 := by
          push_cast
          nlinarith
        exact_mod_cast this
    · obtain ⟨a, b, ht, hn, hd⟩ := hb (1 / 5) (by norm_num) (by norm_num)
      refine fin_check 17 1 5 9 (by norm_num) c17 a b ?_ ?_ ht
      · have : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) < 17 := by push_cast; linarith
        exact_mod_cast this
      · have : ((((1 : ℤ) * a - 5 * b) ^ 2 : ℤ) : ℝ) < 9 := by
          push_cast
          have e : ((1 : ℝ) * a - 5 * b) ^ 2 = 25 * ((a : ℝ) * (1 / 5) - b) ^ 2 := by ring
          rw [e]
          norm_num at hd
          nlinarith
        exact_mod_cast this
    · obtain ⟨a, b, ht, hn, hd⟩ := hb (1 / 7) (by norm_num) (by norm_num)
      refine fin_check 37 1 7 9 (by norm_num) c37 a b ?_ ?_ ht
      · have : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) < 37 := by push_cast; linarith
        exact_mod_cast this
      · have : ((((1 : ℤ) * a - 7 * b) ^ 2 : ℤ) : ℝ) < 9 := by
          push_cast
          have e : ((1 : ℝ) * a - 7 * b) ^ 2 = 49 * ((a : ℝ) * (1 / 7) - b) ^ 2 := by ring
          rw [e]
          norm_num at hd
          nlinarith
        exact_mod_cast this
    · obtain ⟨a, b, ht, hn, hd⟩ := hb (1 / 9) (by norm_num) (by norm_num)
      refine fin_check 101 1 9 9 (by norm_num) c101 a b ?_ ?_ ht
      · have : ((a ^ 2 + b ^ 2 : ℕ) : ℝ) < 101 := by push_cast; linarith
        exact_mod_cast this
      · have : ((((1 : ℤ) * a - 9 * b) ^ 2 : ℤ) : ℝ) < 9 := by
          push_cast
          have e : ((1 : ℝ) * a - 9 * b) ^ 2 = 81 * ((a : ℝ) * (1 / 9) - b) ^ 2 := by ring
          rw [e]
          norm_num at hd
          nlinarith
        exact_mod_cast this
    · obtain ⟨a, b, ht, hn, hd⟩ := hb (1 / 3) (by norm_num) (by norm_num)
      refine c_inf a b ?_ ht
      have : ((((1 : ℤ) * a - 3 * b) ^ 2 : ℤ) : ℝ) < 1 := by
        push_cast
        have e : ((1 : ℝ) * a - 3 * b) ^ 2 = 9 * ((a : ℝ) * (1 / 3) - b) ^ 2 := by ring
        rw [e]
        norm_num at hd
        nlinarith
      exact_mod_cast this
  · rintro ⟨h2, hc⟩ t ht0 ht1
    unfold criticalSq at hc
    split_ifs at hc with h9 h17 h37 h101
    · exact wit R r t 1 1 1 (by norm_num [tree]) (by norm_num; linarith) hc (by push_cast; nlinarith)
    · rcases le_or_gt t (1 / 5) with h1 | h1
      · exact wit R r t 3 0 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg ht0 (sub_nonneg.2 h1)])
      rcases le_or_gt t (1 / 2) with h3 | h3
      · exact wit R r t 2 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h3)])
      · exact wit R r t 1 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 ht1)])
    · rcases le_or_gt t (1 / 7) with h1 | h1
      · exact wit R r t 3 0 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg ht0 (sub_nonneg.2 h1)])
      rcases le_or_gt t (3 / 10) with h3 | h3
      · exact wit R r t 4 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h3)])
      rcases le_or_gt t (3 / 5) with h5 | h5
      · exact wit R r t 2 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 h5)])
      · exact wit R r t 1 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 ht1)])
    · rcases le_or_gt t (1 / 9) with h1 | h1
      · exact wit R r t 3 0 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg ht0 (sub_nonneg.2 h1)])
      rcases le_or_gt t (1 / 5) with h3 | h3
      · exact wit R r t 6 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h3)])
      rcases le_or_gt t (1 / 3) with h5 | h5
      · exact wit R r t 4 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 h5)])
      rcases le_or_gt t (7 / 10) with h7 | h7
      · exact wit R r t 2 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h7)])
      · exact wit R r t 1 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h7.le) (sub_nonneg.2 ht1)])
    · rcases le_or_gt t (1 / 10) with h1 | h1
      · exact wit R r t 3 0 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg ht0 (sub_nonneg.2 h1)])
      rcases le_or_gt t (1 / 8) with h3 | h3
      · exact wit R r t 10 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h3)])
      rcases le_or_gt t (1 / 5) with h5 | h5
      · exact wit R r t 6 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 h5)])
      rcases le_or_gt t (1 / 3) with h7 | h7
      · exact wit R r t 4 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h7)])
      rcases le_or_gt t (2 / 3) with h9' | h9'
      · exact wit R r t 2 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h7.le) (sub_nonneg.2 h9')])
      · exact wit R r t 1 1 _ (by norm_num [tree]) (by norm_num; linarith) hc
          (by push_cast; nlinarith [mul_nonneg (sub_nonneg.2 h9'.le) (sub_nonneg.2 ht1)])
