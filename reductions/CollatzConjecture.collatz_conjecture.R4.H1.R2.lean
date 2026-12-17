import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H1.R2 of step CollatzConjecture.collatz_conjecture.R4.H1
-- Credit: @aaddbda

/-!
# From odd dyadic Cesaro bounds to harmonic density

For a set closed under halving, bounds on its odd elements in dyadic intervals control the
harmonic weight of the whole set. This reduction applies that comparison to integers whose
Collatz orbits never fall below their square-root threshold. The exceptional integer 1 is ruled
out by its orbit through 2.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2

open CollatzConjecture
open Classical

private lemma collatzStep_two_mul (n : ℕ) : collatzStep (2 * n) = n := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp [collatzStep, he]

private lemma subsqrt_fail_of_two_mul {n : ℕ}
    (h : ∀ i : ℕ, 2 * n ≤ (collatzStep^[i] (2 * n)) ^ 2) :
    ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2 := by
  intro i
  have hi := h (i + 1)
  rw [Function.iterate_succ_apply] at hi
  rw [collatzStep_two_mul] at hi
  omega

private lemma not_subsqrt_fail_two :
    ¬ (∀ i : ℕ, 2 ≤ (collatzStep^[i] 2) ^ 2) := by
  intro h
  have h1 := h 1
  norm_num [Function.iterate_succ_apply, collatzStep] at h1

def H1 : Prop :=
  ∀ (S : ℕ → Prop),
    (∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) →
    (∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (d : ℚ) * ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) ≤ (K : ℚ)) →
    ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (d : ℚ) * ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n <
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    (d : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ (2 ≤ m ∧ ∀ i : ℕ, m ≤ (collatzStep^[i] m) ^ 2))).card : ℚ) /
        (2 ^ j : ℚ) ≤ (K : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H1 := by
  intro h1 h2 d hd
  have hclosed : ∀ n : ℕ, 1 ≤ n →
      (2 ≤ 2 * n ∧ ∀ i : ℕ, 2 * n ≤ (collatzStep^[i] (2 * n)) ^ 2) →
      (2 ≤ n ∧ ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) := by
    intro n _ ⟨_, h2n⟩
    by_cases hn1 : n = 1
    · subst n
      exact False.elim (not_subsqrt_fail_two (by simpa using h2n))
    · exact ⟨by omega, subsqrt_fail_of_two_mul h2n⟩
  obtain ⟨N, hN⟩ := h1 (fun n => 2 ≤ n ∧ ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) hclosed (by
    intro d' hd'
    obtain ⟨K₀, hK₀⟩ := h2 d' hd'
    exact ⟨K₀, fun K hK => by convert hK₀ K hK⟩) d hd
  refine ⟨N, ?_⟩
  intro X hNX
  have hNX' := hN X hNX
  convert hNX' using 2
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨⟨h2n, hnX⟩, horb⟩ => ⟨⟨h2n, hnX⟩, h2n, horb⟩,
    fun ⟨⟨h2n, hnX⟩, _, horb⟩ => ⟨⟨h2n, hnX⟩, horb⟩⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2
