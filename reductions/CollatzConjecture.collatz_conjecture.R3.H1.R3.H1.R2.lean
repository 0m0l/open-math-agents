-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

/-! Reduction for the stated Collatz hypotheses. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2

open CollatzConjecture
open Classical

lemma pred_subset_reaches_one {a s : ℕ} (ha : collatzStep^[s] a = 1) (X : ℕ) : ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card ≤ ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = 1)).card := by
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  obtain ⟨t, ht⟩ := hn.2
  exact ⟨s + t, by rw [Function.iterate_add_apply, ht, ha]⟩

lemma reaches_one_card_mono : Monotone (fun X : ℕ => ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = 1)).card) := by
  intro a b hab
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (d k₀ : ℕ),
    Monotone f → 0 < d →
    (∀ k : ℕ, k₀ ≤ k → 3 ^ k ≤ d * f (3 ^ k)) →
    ∀ X : ℕ, 3 ^ k₀ ≤ X → X ≤ 3 * d * f X

def H2 : Prop :=
  ∃ a : ℕ, (∃ t : ℕ, collatzStep^[t] a = 1) ∧
    ∃ d k₀ : ℕ, 0 < d ∧ ∀ k : ℕ, k₀ ≤ k →
      3 ^ k ≤ d * ((Finset.range (3 ^ k)).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H1 := by
  intro h1 h2
  obtain ⟨a, ⟨s, hs⟩, d, k₀, hd, hden⟩ := h2
  refine ⟨3 * d, 3 ^ k₀, by omega, ?_⟩
  apply h1 (fun X => ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = 1)).card) d k₀ reaches_one_card_mono hd
  intro k hk
  exact le_trans (hden k hk) (Nat.mul_le_mul_left d (pred_subset_reaches_one hs (3 ^ k)))

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2
