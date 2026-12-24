-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

/-! Reduction for the stated Collatz hypotheses. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2

open CollatzConjecture
open Classical
open scoped BigOperators

lemma reaches_one_iff_of_coalesce {x y s t : ℕ} (h : collatzStep^[s] x = collatzStep^[t] y) : (∃ u : ℕ, collatzStep^[u] x = 1) ↔ (∃ u : ℕ, collatzStep^[u] y = 1) := by
  constructor
  · rintro ⟨u, hu⟩
    have hx := OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_after_iterate s ⟨u, hu⟩
    exact OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_before_iterate (i := t) rfl (h ▸ hx)
  · rintro ⟨u, hu⟩
    have hy := OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_after_iterate t ⟨u, hu⟩
    exact OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_before_iterate (i := s) rfl (h.symm ▸ hy)

lemma collatzStep_zero : collatzStep 0 = 0 := by
  have he : Even 0 := ⟨0, rfl⟩
  simp [collatzStep, he]

lemma not_reaches_one_zero : ¬ ∃ t : ℕ, collatzStep^[t] 0 = 1 := by
  rintro ⟨t, ht⟩
  have hz : collatzStep^[t] 0 = 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rw [ih ht, collatzStep_zero]
  rw [hz] at ht
  omega

lemma mod16_split (n : ℕ) : n % 16 ∈ ([1, 2, 6, 9, 10, 11, 14] : List ℕ) ∨ n % 16 ∈ ([0, 3, 4, 5, 7, 8, 12, 13, 15] : List ℕ) := by
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 16 <;> simp

def H1 : Prop :=
  ∀ n : ℕ, n % 16 ∈ ([1, 2, 6, 9, 10, 11, 14] : List ℕ) →
    ∃ s t : ℕ, s ≤ 6 ∧ t ≤ 5 ∧ collatzStep^[s] n = collatzStep^[t] (3 * n + 2)

def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.range N,
      if 1 ≤ n ∧
         n % 16 ∈ ([0, 3, 4, 5, 7, 8, 12, 13, 15] : List ℕ) ∧
         ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
         ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
           (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun N => ?_⟩
  have heq :
      (∑ n ∈ Finset.range N,
        if ((∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
            ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0) =
      ∑ n ∈ Finset.range N,
        if 1 ≤ n ∧ n % 16 ∈ ([0, 3, 4, 5, 7, 8, 12, 13, 15] : List ℕ) ∧
           ((∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
           ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : ((∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔ (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
    · have hnpos : 1 ≤ n := by
        by_contra hnot
        have hn0 : n = 0 := by omega
        subst n
        exact False.elim (not_reaches_one_zero ((hn.1).mpr ⟨0, rfl⟩))
      have hres : n % 16 ∈ ([0, 3, 4, 5, 7, 8, 12, 13, 15] : List ℕ) := by
        rcases mod16_split n with hbad | hgood
        · have hco := h1 n hbad
          obtain ⟨s, t, _, _, hs⟩ := hco
          have hiff := reaches_one_iff_of_coalesce hs
          exact False.elim (hn.2 hiff)
        · exact hgood
      rw [if_pos hn, if_pos ⟨hnpos, hres, hn.1, hn.2⟩]
    · rw [if_neg hn, if_neg (by rintro ⟨_, _, hiff, hnot⟩; exact hn ⟨hiff, hnot⟩)]
  rw [heq]
  exact hC N

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2
