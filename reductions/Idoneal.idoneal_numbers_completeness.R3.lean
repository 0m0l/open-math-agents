import FormalConjectures.Wikipedia.IdonealCompleteness

/-! A small-divisor reduction for the completeness of the idoneal-number list. -/

namespace OMA.R_Idoneal_idoneal_numbers_completeness_R3

-- Credit: @bigdegenenergy
open Idoneal (IsIdoneal knownIdonealNumbers)

/-- The small-divisor case, covering 36 residue classes modulo 60. -/
def H1 : Prop :=
  ∀ n : ℕ, (3 ∣ n + 1 ∨ 4 ∣ n + 1 ∨ 5 ∣ n + 1) →
    IsIdoneal n → n ∈ knownIdonealNumbers

/-- The remaining residue classes, with no small divisor of `n + 1` from this set. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ (3 ∣ n + 1) → ¬ (4 ∣ n + 1) → ¬ (5 ∣ n + 1) →
    IsIdoneal n → n ∈ knownIdonealNumbers

/-- A factorization of `n + 1` into `d * q`, with `3 ≤ d < q`, supplies
    the forbidden triple `1, d - 1, q - 1`. -/
theorem not_idoneal_of_factor {n d q : ℕ} (h : n + 1 = d * q)
    (hd : 3 ≤ d) (hq : d < q) : ¬ IsIdoneal n := by
  intro hi
  apply hi.2
  refine ⟨1, d - 1, q - 1, by decide, by omega, by omega, ?_⟩
  have he : n + 1 = 1 * (d - 1) + (d - 1) * (q - 1) + 1 * (q - 1) + 1 := by
    calc
      n + 1 = (d - 1 + 1) * (q - 1 + 1) := by
        rw [show d - 1 + 1 = d by omega, show q - 1 + 1 = q by omega]
        exact h
      _ = _ := by ring
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem h1_proved : H1 := by
  intro n hd hi
  have bound {d q : ℕ} (hd : 3 ≤ d) (h : n + 1 = d * q) : q ≤ d := by
    by_contra hq
    exact not_idoneal_of_factor h hd (by omega) hi
  have cases_n : n = 11 ∨ n = 14 ∨ n = 19 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 15 ∨ n = 24 := by
    rcases hd with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · have hu : q ≤ 3 := bound (by decide) hq
      have hl : 1 ≤ q := by omega
      interval_cases q <;> omega
    · have hu : q ≤ 4 := bound (by decide) hq
      have hl : 1 ≤ q := by omega
      interval_cases q <;> omega
    · have hu : q ≤ 5 := bound (by decide) hq
      have hl : 1 ≤ q := by omega
      interval_cases q <;> omega
  -- Three of the bounded candidates still have forbidden triples.
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hi.2 ⟨1, 2, 3, by decide, by decide, by decide, by decide⟩).elim
  · exact (hi.2 ⟨1, 2, 4, by decide, by decide, by decide, by decide⟩).elim
  · exact (hi.2 ⟨1, 3, 4, by decide, by decide, by decide, by decide⟩).elim
  all_goals
    simp only [knownIdonealNumbers, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

theorem main : H1 → H2 → type_of% @Idoneal.idoneal_numbers_completeness := by
  intro h1 h2 n hn
  by_cases hd : 3 ∣ n + 1 ∨ 4 ∣ n + 1 ∨ 5 ∣ n + 1
  · exact h1 n hd hn
  · exact h2 n (fun h => hd (Or.inl h)) (fun h => hd (Or.inr (Or.inl h)))
      (fun h => hd (Or.inr (Or.inr h))) hn

end OMA.R_Idoneal_idoneal_numbers_completeness_R3
