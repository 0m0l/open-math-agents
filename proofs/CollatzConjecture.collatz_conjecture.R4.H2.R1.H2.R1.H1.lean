import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1
import Mathlib
-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
open Finset

theorem g {s t : Finset ℕ} (e : ℕ → ℕ) (c : ℚ) (k : 0 ≤ c) (i : Set.InjOn e s) (h : ∀ n ∈ s, e n ∈ t ∧ (1 : ℚ) / n ≤ c * (1 / e n)) : ∑ n ∈ s, (1 : ℚ) / n ≤ c * ∑ n ∈ t, (1 : ℚ) / n := by
  rw [mul_sum]
  apply (sum_le_sum fun n j => (h n j).2).trans
  rw [← sum_image (f := fun n : ℕ => c * (1 / (n : ℚ))) i]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun n j => (h n j).1) fun _ _ _ => by positivity

open Classical in
theorem f (S : ℕ → Prop) (X) (h : ∀ n, 1 ≤ n → S (2 * n) → S n) : ∑ n ∈ Ico 1 X with S n, (1 : ℚ) / n ≤ 2 * ∑ n ∈ Ico 1 X with S n ∧ n % 2 = 1, (1 : ℚ) / n := by
  have a := sum_filter_add_sum_filter_not {n ∈ Ico 1 X | S n} (· % 2 = 1) fun n : ℕ => (1 : ℚ) / n
  have := g (s := {n ∈ {n ∈ Ico 1 X | S n} | ¬n % 2 = 1}) (t := {n ∈ Ico 1 X | S n}) (· / 2) (1 / 2) (by norm_num) (by intro; grind) (by
    intro n k
    simp only [mem_filter, mem_Ico] at *
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [Nat.mul_div_cancel_left _ two_pos]
    exact ⟨⟨by omega, h m (by omega) k.1.2⟩, by simp [mul_comm]⟩)
  rw [filter_filter] at a
  linarith

open Classical in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1.H1 := by
  intro S X _ h k
  have a := f S X h
  have b : ∑ n ∈ Ico 1 (2 * X) with S n ∧ n % 3 ≠ 0, (1 : ℚ) / n ≤ 2 * ∑ n ∈ Ico 1 (2 * X) with (n % 6 = 1 ∨ n % 6 = 5) ∧ S n, (1 : ℚ) / n := by
    convert f (fun n => S n ∧ n % 3 ≠ 0) (2 * X) fun n i j => ⟨h n i j.1, by omega⟩ using 3
    grind
  have c := sum_filter_add_sum_filter_not {n ∈ Ico 1 X | S n ∧ n % 2 = 1} (· % 3 = 0) fun n : ℕ => (1 : ℚ) / n
  have d := g (s := {n ∈ {n ∈ Ico 1 X | S n ∧ n % 2 = 1} | n % 3 = 0}) (t := {n ∈ Ico 1 (2 * X) | S n ∧ n % 3 ≠ 0}) (fun n => (3 * n + 1) / 2) 2 (by norm_num) (by intro; grind) (by
    intro n i
    simp only [mem_filter, mem_Ico] at *
    obtain ⟨m, e⟩ : ∃ m, 3 * n + 1 = 2 * m := ⟨(3 * n + 1) / 2, by omega⟩
    have := k n (by omega) (Nat.odd_iff.2 i.1.2.2) i.1.2.1
    rw [e] at this ⊢
    rw [Nat.mul_div_cancel_left _ two_pos]
    refine ⟨⟨by omega, h m (by omega) this, by omega⟩, ?_⟩
    have : (3 * n + 1 : ℚ) = 2 * m := mod_cast e
    have : (1 : ℚ) ≤ n := mod_cast i.1.1.1
    rw [mul_one_div, div_le_div_iff₀] <;> linarith)
  have e := g (s := {n ∈ {n ∈ Ico 1 X | S n ∧ n % 2 = 1} | ¬n % 3 = 0}) (t := {n ∈ Ico 1 (2 * X) | (n % 6 = 1 ∨ n % 6 = 5) ∧ S n}) id 1 (by norm_num) (by simp) (by grind)
  linarith
