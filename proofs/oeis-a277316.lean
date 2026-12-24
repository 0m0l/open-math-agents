import OMAStatements.S_oeis_a277316
open Nat

open OMA.S_oeis_a277316

theorem OMA.solution : type_of% @OMA.S_oeis_a277316.main := by
  classical
  intro hu
  have h (i : ℕ) : goodIndex (nth Nat.Prime i) :=
    hu _ (nth_mem_of_infinite infinite_setOfPred_prime i)
  constructor
  · intro i
    exact ⟨_, h i, rfl⟩
  · refine ⟨fun i => count goodIndex (nth Nat.Prime i), ?_, ?_⟩
    · intro i j hij
      exact count_strict_mono (h i) (nth_strictMono infinite_setOfPred_prime hij)
    · intro i
      simp only [primeTerms, irredTerms, nth_count (h i)]
