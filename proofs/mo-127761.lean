import OMAStatements.S_mo_127761
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.WilkinsonProof

private theorem sum_cutoff (n a : ℕ) (ha : a ≤ n) :
    (∑ k : Fin n, if k.val < a then (2 : ℝ) ^ k.val else 0) = (2 : ℝ) ^ a - 1 := by
  induction n generalizing a with
  | zero =>
    have h : a = 0 := by omega
    subst a
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ k : Fin n, if k.val < a then (2 : ℝ) ^ k.val else 0) +
      (if n < a then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ a - 1
    by_cases h : a ≤ n
    · rw [ih a h, if_neg (Nat.not_lt_of_ge h), add_zero]
    · have he : a = n + 1 := by omega
      subst a
      rw [if_pos (Nat.lt_succ_self n)]
      have hs : (∑ k : Fin n, if k.val < n + 1 then (2 : ℝ) ^ k.val else 0) =
          ∑ k : Fin n, if k.val < n then (2 : ℝ) ^ k.val else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.lt_succ_of_lt k.isLt), if_pos k.isLt]
      rw [hs, ih n le_rfl, pow_succ]
      ring

end OMA.WilkinsonProof

open OMA.S_mo_127761

theorem OMA.solution : type_of% @OMA.S_mo_127761.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold wilkinsonMatrix
    split
    · simp
    · split <;> norm_num
  · intro i
    simp [wilkinsonL]
  · intro i j hij
    have hne : i ≠ j := by
      intro h
      subst j
      exact (Nat.lt_irrefl _) hij
    simp [wilkinsonL, hne, Nat.not_lt_of_ge hij.le]
  · intro i j hji
    have hi := i.isLt
    have hj : j.val ≠ n - 1 := by omega
    have hne : i ≠ j := by
      intro h
      subst j
      exact (Nat.lt_irrefl _) hji
    simp [wilkinsonU, hj, hne]
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val = n - 1
    · have hsum : (∑ k : Fin n, wilkinsonL n i k * wilkinsonU n k j) =
          (∑ k : Fin n, if k = i then (2 : ℝ) ^ i.val else 0) -
            (∑ k : Fin n, if k.val < i.val then (2 : ℝ) ^ k.val else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          simp [wilkinsonL, wilkinsonU, hj]
        · by_cases hki : k.val < i.val <;>
            simp [wilkinsonL, wilkinsonU, hj, hk, Ne.symm hk, hki]
      rw [hsum, OMA.WilkinsonProof.sum_cutoff n i.val i.isLt.le]
      simp [wilkinsonMatrix, hj]
    · rw [Finset.sum_eq_single j]
      · simp [wilkinsonU, wilkinsonMatrix, wilkinsonL, hj]
      · intro k _ hkj
        simp [wilkinsonU, hj, hkj]
      · simp
  · simp [wilkinsonU]
