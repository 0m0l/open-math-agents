import OMAReductions.R_oeis_a059958_R1
import Mathlib

open OMA.S_oeis_a059958

lemma sinf_eq (P : ℕ → Prop) (N : ℕ) (h : P N) (hn : ∀ m < N, ¬ P m) : sInf {m | P m} = N := by
  apply le_antisymm (Nat.sInf_le h)
  by_contra hlt
  push_neg at hlt
  exact hn _ hlt (Nat.sInf_mem ⟨N, h⟩)

lemma ha (n N : ℕ) (h1 : 1 ≤ N ∧ n ≤ (N * (N + 1)).primeFactors.card)
    (h2 : ∀ m < N, ¬ (1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card)) : a n = N := by
  unfold a; exact sinf_eq _ N h1 h2

lemma hb (n N : ℕ) (h1 : 2 ≤ N ∧ N.primeFactors.card + (N - 1).primeFactors.card = n)
    (h2 : ∀ m < N, ¬ (2 ≤ m ∧ m.primeFactors.card + (m - 1).primeFactors.card = n)) : base n = N := by
  unfold base; exact sinf_eq _ N h1 h2

theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n h0 h7
  interval_cases n
  · rw [ha 1 1 (by decide +kernel) (by decide +kernel), hb 1 2 (by decide +kernel) (by decide +kernel)]
  · rw [ha 2 2 (by decide +kernel) (by decide +kernel), hb 2 3 (by decide +kernel) (by decide +kernel)]
  · rw [ha 3 5 (by decide +kernel) (by decide +kernel), hb 3 6 (by decide +kernel) (by decide +kernel)]
  · rw [ha 4 14 (by decide +kernel) (by decide +kernel), hb 4 15 (by decide +kernel) (by decide +kernel)]
  · rw [ha 5 65 (by decide +kernel) (by decide +kernel), hb 5 66 (by decide +kernel) (by decide +kernel)]
  · rw [ha 6 209 (by decide +kernel) (by decide +kernel), hb 6 210 (by decide +kernel) (by decide +kernel)]
  · rw [ha 7 714 (by decide +kernel) (by decide +kernel), hb 7 715 (by decide +kernel) (by decide +kernel)]
