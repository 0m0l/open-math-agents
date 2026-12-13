import OMAStatements.S_arxiv_2607_01219
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.SuccPred

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hEven hp _ hperiod j hj w χ f
  have hw (m : ℤ) (hm : P ≤ m) : w (m + Δ) = w m := by
    dsimp only [w]
    rw [hperiod m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
      hEven.neg_one_zpow, mul_one]
  let S (k : ℤ) := ∑ m ∈ Finset.Ico L k, w m
  have hsucc (k : ℤ) (hk : L ≤ k) : S (k + 1) = S k + w k :=
    (Finset.sum_Ico_add_eq_sum_Ico_add_one hk w).symm
  let A := ∑ m ∈ Finset.Ico P (P + Δ), w m
  -- The change in the partial sum over one period is constant on the tail.
  have hchange (k : ℤ) (hk : P ≤ k) : S (k + Δ) = S k + A := by
    induction k, hk using Int.leInduction with
    | base =>
      dsimp only [S, A]
      rw [← Finset.Ico_union_Ico_eq_Ico hLP (show P ≤ P + Δ by omega),
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive L P (P + Δ))]
    | succ k hk ih =>
      rw [show k + 1 + Δ = k + Δ + 1 by omega, hsucc (k + Δ) (by omega),
        hsucc k (hLP.trans hk), hw k hk, ih, add_right_comm (S k) A (w k)]
  have hcast : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hmean : (Δ : ℚ) * χ = A := by
    change (Δ : ℚ) * (A / (Δ : ℚ)) = A
    rw [mul_comm, div_mul_cancel₀ _ hcast]
  change (j : ℚ) * χ - S (j + p + 1) = ((j + Δ : ℤ) : ℚ) * χ - S (j + Δ + p + 1)
  rw [Int.cast_add, add_mul, hmean, show j + Δ + p + 1 = j + p + 1 + Δ by omega,
    hchange (j + p + 1) (by omega), add_sub_add_right_eq_sub]
