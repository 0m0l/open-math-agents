import OMAStatements.S_arxiv_1805_02126
import Mathlib

namespace OMA.P_arxiv_1805_02126

open OMA.S_arxiv_1805_02126

lemma choose_sum_le (m : ℕ) (S : Finset ℕ) : ∑ k ∈ S, m.choose k ≤ 2 ^ m := by
  classical
  calc ∑ k ∈ S, m.choose k = ∑ k ∈ S.filter (fun k => k ≤ m), m.choose k := by
        refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
        by_contra h
        exact hx (Nat.choose_eq_zero_of_lt (by omega))
    _ ≤ ∑ k ∈ Finset.range (m + 1), m.choose k := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        simp only [Finset.mem_filter] at hx
        simp only [Finset.mem_range]
        omega
    _ = 2 ^ m := Nat.sum_range_choose m

lemma choose_sum_insert_le {n : ℕ} (m : ℕ) (s : Finset (Fin n)) (g : Fin n → ℕ)
    (hg : Set.InjOn g s) (a b : ℕ) (hab : a ≠ b)
    (ha : ∀ i ∈ s, g i ≠ a) (hb : ∀ i ∈ s, g i ≠ b) :
    ∑ i ∈ s, m.choose (g i) + m.choose a + m.choose b ≤ 2 ^ m := by
  classical
  have h := choose_sum_le m (insert a (insert b (s.image g)))
  have hbn : b ∉ s.image g := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun i hi => hb i hi
  have han : a ∉ insert b (s.image g) := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hab, fun i hi => ha i hi⟩
  rw [Finset.sum_insert han, Finset.sum_insert hbn, Finset.sum_image hg] at h
  omega

lemma off_diag_bound (N : ℕ) (i j : Fin (N / 2 - 2)) (hij : i ≠ j) :
    |M N i j| ≤ (((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℕ) : ℝ)
      + (((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℕ) : ℝ) := by
  have hne : ¬ (2 * (i.val + 1) = 2 * (j.val + 1)) := by
    intro h
    exact hij (Fin.ext (by omega))
  simp only [M, Matrix.of_apply, hne, if_false, add_zero]
  have h1 : (0 : ℝ) ≤ (((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma diag_eq (N : ℕ) (j : Fin (N / 2 - 2)) :
    |M N j j| = (2 : ℝ) ^ (2 * (j.val + 1) + 1) - 2
      + (((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℕ) : ℝ) := by
  simp only [M, Matrix.of_apply, if_true, Nat.choose_self, Nat.cast_one]
  have h8 : 8 ≤ 2 ^ (2 * (j.val + 1) + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 3 ≤ 2 * (j.val + 1) + 1 by omega)
    simpa using this
  have h8' : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.val + 1) + 1) := by exact_mod_cast h8
  have hc : (0 : ℝ) ≤ (((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  rw [abs_of_neg (by linarith)]
  ring

lemma col_dom (N : ℕ) (hN : Even N) (h6 : 6 ≤ N) (j : Fin (N / 2 - 2)) :
    ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j| := by
  obtain ⟨k, hk⟩ := hN
  set J := j.val + 1 with hJ
  have hjlt := j.isLt
  -- first family of indices
  have hA := choose_sum_insert_le (2 * J) (Finset.univ.erase j) (fun i => 2 * (i.val + 1))
    (by
      intro x _ y _ hxy
      exact Fin.ext (by simp only at hxy; omega))
    0 (2 * J) (by omega)
    (by intro i _; omega)
    (by
      intro i hi h
      exact (Finset.mem_erase.mp hi).1 (Fin.ext (by omega)))
  have hB := choose_sum_insert_le (2 * J) (Finset.univ.erase j)
    (fun i => N - 2 - 2 * (i.val + 1))
    (by
      intro x _ y _ hxy
      have hx := x.isLt
      have hy := y.isLt
      exact Fin.ext (by simp only at hxy; omega))
    0 (N - 2 - 2 * J) (by omega)
    (by intro i _; have := i.isLt; omega)
    (by
      intro i hi h
      have := i.isLt
      exact (Finset.mem_erase.mp hi).1 (Fin.ext (by omega)))
  simp only [Nat.choose_zero_right, Nat.choose_self] at hA hB
  have hA' : ((∑ i ∈ Finset.univ.erase j, (2 * J).choose (2 * (i.val + 1)) : ℕ) : ℝ) + 2
      ≤ (2 : ℝ) ^ (2 * J) := by
    have : (∑ i ∈ Finset.univ.erase j, (2 * J).choose (2 * (i.val + 1))) + 2 ≤ 2 ^ (2 * J) := by omega
    exact_mod_cast this
  have hB' : ((∑ i ∈ Finset.univ.erase j, (2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℕ) : ℝ)
      + 1 + (((2 * J).choose (N - 2 - 2 * J) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * J) := by
    exact_mod_cast hB
  have hsum : ∑ i ∈ Finset.univ.erase j, |M N i j| ≤
      ((∑ i ∈ Finset.univ.erase j, (2 * J).choose (2 * (i.val + 1)) : ℕ) : ℝ)
      + ((∑ i ∈ Finset.univ.erase j, (2 * J).choose (N - 2 - 2 * (i.val + 1)) : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    exact off_diag_bound N i j (Finset.mem_erase.mp hi).1
  rw [diag_eq N j, ← hJ]
  have hpow : (2 : ℝ) ^ (2 * J + 1) = 2 * (2 : ℝ) ^ (2 * J) := by ring
  rw [hpow]
  have hc : (0 : ℝ) ≤ (((2 * J).choose (N - 2 - 2 * J) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem solution_main : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N hN h6
  refine ⟨fun j => col_dom N hN h6 j, ?_⟩
  apply det_ne_zero_of_sum_col_lt_diag
  intro k
  simp only [Real.norm_eq_abs]
  exact col_dom N hN h6 k

end OMA.P_arxiv_1805_02126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main :=
  OMA.P_arxiv_1805_02126.solution_main
