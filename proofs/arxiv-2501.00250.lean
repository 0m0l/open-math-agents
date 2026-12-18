import OMAStatements.S_arxiv_2501_00250
import Mathlib.Tactic

open OMA.S_arxiv_2501_00250

namespace OMA.P_arxiv_2501_00250

lemma rat_id (a : ℤ) (n : ℕ) (hn : (n : ℚ) ≠ 0) :
    (((a * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1)
      - 6 * ∑ i ∈ Finset.range n, (i : ℤ) * (a * i / n)
      - 3 * ∑ i ∈ Finset.range n, (a * i % n)) : ℤ) : ℚ) = 6 * (n : ℚ) * dedekind a n := by
  have hS2 : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((i : ℚ)) ^ 2 = ((N : ℚ) - 1) * N * (2 * N - 1) / 6 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hS1 : ∀ N : ℕ, ∑ i ∈ Finset.range N, (i : ℚ) = (N : ℚ) * (N - 1) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hr : ∀ i : ℕ, (((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ)
      = a * i - n * (((a * i / n : ℤ)) : ℚ) := by
    intro i
    rw [Int.emod_def]
    push_cast
    ring
  unfold dedekind
  have key : ∑ i ∈ Finset.range n, ((i : ℚ) / n - 1 / 2) *
      ((((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) / n - 1 / 2)
      = ∑ i ∈ Finset.range n, ((a : ℚ) / n ^ 2 * (i : ℚ) ^ 2
        - 1 / n * ((i : ℚ) * ((a * i / n : ℤ) : ℚ)) - 1 / (2 * n) * (i : ℚ)
        - 1 / (2 * n) * (((a * (i : ℤ)) % (n : ℤ) : ℤ) : ℚ) + 1 / 4) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hr i]
    field_simp
    ring
  rw [key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS2, hS1]
  push_cast
  field_simp
  ring

end OMA.P_arxiv_2501_00250

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00250.main := by
  intro k a
  dsimp only
  intro _
  refine ⟨_, OMA.P_arxiv_2501_00250.rat_id a (2 * k + 1) (by positivity), ?_⟩
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h6 : (6 : ZMod 3) = 0 := by decide
  push_cast
  simp only [h3, h6, zero_mul, sub_zero]
  generalize (a : ZMod 3) = x
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h
  · rw [if_neg (by omega), ← ZMod.natCast_mod k 3, h]
    revert x
    decide
  · rw [if_pos (by omega), ← ZMod.natCast_mod k 3, h]
    revert x
    decide
  · rw [if_neg (by omega), ← ZMod.natCast_mod k 3, h]
    revert x
    decide
