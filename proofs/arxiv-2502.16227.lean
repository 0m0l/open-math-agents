import OMAStatements.S_arxiv_2502_16227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hE b
  set yc : ZMod n → ℂ := fun j => (y j : ℂ) with hyc
  have h1 : ∑ j, yc j * ZMod.dft b j = ∑ k, b k * ZMod.dft yc k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm k j]; ring
  have h2 : ∀ k, b k * ZMod.dft yc k = ZMod.dft yc k := by
    intro k
    by_cases hk : k ∈ E
    · rw [hE k hk, mul_zero]
    · simp [b, hk]
  have h3 : ZMod.dft (ZMod.dft yc) 0 = ∑ k, ZMod.dft yc k := by
    simp [ZMod.dft_apply]
  have h4 := congrFun (ZMod.dft_dft yc) 0
  show (n : ℂ) * yc 0 = ∑ j, yc j * ZMod.dft b j
  rw [h1, Finset.sum_congr rfl fun k _ => h2 k, ← h3, h4]
  simp
