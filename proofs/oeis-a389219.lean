import OMAStatements.S_oeis_a389219
import Mathlib

open OMA.S_oeis_a389219 in
theorem OMA.split_a389219 (n : ℕ) (P : ℕ → Prop) :
    divisorSum n P + divisorSum n (fun d => ¬ P d) = ∑ d ∈ n.divisors, d := by
  classical
  unfold divisorSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : P d <;> simp [h]

open OMA.S_oeis_a389219 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389219.main := by
  intro H n ⟨he, hs⟩
  refine ⟨he, ?_⟩
  have h1 := H n he
  unfold a388986 at h1
  have s1 := OMA.split_a389219 n (unitary n)
  have s2 := OMA.split_a389219 n Squarefree
  omega
