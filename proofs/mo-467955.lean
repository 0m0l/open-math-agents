import OMAStatements.S_mo_467955

-- With C = 100. By induction on k: if |Y| < (100/99)^k then k members cover Y, since one member
-- removes at least |Y|/100 elements of Y. Finally n < 2^(log₂ n + 1) ≤ (100/99)^(100 (log₂ n + 1))
-- because (100/99)^100 ≥ 1 + 100/99 ≥ 2 (Bernoulli).

namespace OMA.P_mo_467955

open Finset

theorem cover {X : Type} [DecidableEq X] (𝓕 : Finset (Finset X))
    (h : ∀ Y : Finset X, ∃ F ∈ 𝓕, Y.card ≤ 100 * (F ∩ Y).card) (k : ℕ) :
    ∀ Y : Finset X, (Y.card : ℝ) < (100 / 99 : ℝ) ^ k →
      ∃ T ⊆ 𝓕, T.card ≤ k ∧ ∀ y ∈ Y, ∃ F ∈ T, y ∈ F := by
  induction k with
  | zero =>
    intro Y hY
    have : Y.card = 0 := by
      have : (Y.card : ℝ) < 1 := by simpa using hY
      exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
    rw [card_eq_zero] at this
    subst this
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    intro Y hY
    obtain ⟨F, hF, hFY⟩ := h Y
    have hcard : ((Y \ F).card : ℝ) < (100 / 99 : ℝ) ^ k := by
      have e : (Y \ F).card + (F ∩ Y).card = Y.card := by
        rw [inter_comm, ← card_sdiff_add_card_inter Y F]
      have e' : ((Y \ F).card : ℝ) + (F ∩ Y).card = Y.card := by exact_mod_cast e
      have h1 : (Y.card : ℝ) ≤ 100 * (F ∩ Y).card := by exact_mod_cast hFY
      have h2 : ((Y \ F).card : ℝ) ≤ 99 / 100 * Y.card := by linarith
      have h3 : (100 / 99 : ℝ) ^ (k + 1) = (100 / 99) ^ k * (100 / 99) := pow_succ _ _
      have h4 : (0 : ℝ) < (100 / 99) ^ k := by positivity
      nlinarith
    obtain ⟨T, hT, hTk, hTc⟩ := ih (Y \ F) hcard
    refine ⟨insert F T, insert_subset hF hT, ?_, ?_⟩
    · calc (insert F T).card ≤ T.card + 1 := card_insert_le _ _
        _ ≤ k + 1 := by omega
    · intro y hy
      by_cases hyF : y ∈ F
      · exact ⟨F, mem_insert_self _ _, hyF⟩
      · obtain ⟨G, hG, hyG⟩ := hTc y (mem_sdiff.2 ⟨hy, hyF⟩)
        exact ⟨G, mem_insert_of_mem hG, hyG⟩

theorem growth (L : ℕ) : (2 : ℝ) ^ L ≤ (100 / 99 : ℝ) ^ (100 * L) := by
  have h : (2 : ℝ) ≤ (100 / 99 : ℝ) ^ 100 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 99 by norm_num) 100
    have e : (1 + 1 / 99 : ℝ) = 100 / 99 := by norm_num
    rw [e] at this
    linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h L

end OMA.P_mo_467955

open OMA.P_mo_467955 in
theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨100, fun X _ _ 𝓕 h => ?_⟩
  set n := Fintype.card X
  have hn : (n : ℝ) < (100 / 99 : ℝ) ^ (100 * (Nat.log 2 n + 1)) := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h1
    exact h2.trans_le (growth _)
  obtain ⟨T, hT, hTk, hTc⟩ := cover 𝓕 h _ Finset.univ (by rw [Finset.card_univ]; exact hn)
  exact ⟨T, hT, fun x => hTc x (Finset.mem_univ x), hTk⟩
