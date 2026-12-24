import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2
import Mathlib

/-!
  Threshold split for H1 of arxiv-2511.19744.R2.H2.R1.H2.R2 at B = 1092.
  For every B ≤ 1092, p = 1093 > B is generated in four steps:
  ∅ → 3, {3} → 7 and 13, {3, 7, 13} → 1093 (since 1093 - 1 = 4 * 3 * 7 * 13).
  The leftover is every B > 1092.
-/

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1

private def sc (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 → ∀ F : Finset ℕ,
    (∀ q ∈ F, q ∈ S) → p - 1 ∣ 4 * (∏ q ∈ F, q) → p ∈ S

private def gen (p : ℕ) : Prop := ∀ S : Set ℕ, sc S → p ∈ S

private lemma gen_1093 : gen 1093 := by
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) ∅ (by simp) (by norm_num)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) ⟨6, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  refine hS 1093 (by norm_num) ⟨546, by norm_num⟩ (by norm_num) {3, 7, 13} ?_ ?_
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · decide

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 1092 → ∃ p : ℕ, B < p ∧ gen p

def H2 : Prop :=
  ∀ B : ℕ, 1092 < B → ∃ p : ℕ, B < p ∧ gen p

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨1093, by omega, gen_1093⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 1092 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1
