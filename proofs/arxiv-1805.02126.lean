import OMAStatements.S_arxiv_1805_02126
import Mathlib

lemma oma_choose_sum_bound {n : ℕ} (m : ℕ) (f : Fin n → ℕ) (hf : Function.Injective f)
    (h2 : ∀ i, 2 ≤ f i) : ∑ i, m.choose (f i) + 1 + m ≤ 2 ^ m := by
  have h0 : (0 : ℕ) ∉ insert 1 (Finset.univ.image f) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by omega, fun i hi => ?_⟩
    have := h2 i
    omega
  have h1 : (1 : ℕ) ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have := h2 i
    omega
  have hsum : ∑ k ∈ insert 0 (insert 1 (Finset.univ.image f)), m.choose k
      = ∑ i, m.choose (f i) + 1 + m := by
    rw [Finset.sum_insert h0, Finset.sum_insert h1,
      Finset.sum_image (fun a _ b _ h => hf h), Nat.choose_zero_right, Nat.choose_one_right]
    omega
  have hle : ∑ k ∈ insert 0 (insert 1 (Finset.univ.image f)), m.choose k
      ≤ ∑ k ∈ Finset.range (m + 1), m.choose k := by
    apply Finset.sum_le_sum_of_ne_zero
    intro k _ hk
    rw [Finset.mem_range]
    by_contra h
    exact hk (Nat.choose_eq_zero_of_lt (by omega))
  rw [hsum, Nat.sum_range_choose] at hle
  exact hle

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N hN h6
  obtain ⟨r, hr⟩ := hN
  have key : ∀ j : Fin (N / 2 - 2),
      ∑ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M N i j|
        < |OMA.S_arxiv_1805_02126.M N j j| := by
    intro j
    set m := 2 * (j.val + 1) with hm
    have hS1 := oma_choose_sum_bound m (fun i : Fin (N / 2 - 2) => 2 * (i.val + 1))
      (fun a b h => by
        apply Fin.ext
        simp only at h
        omega)
      (fun i => by omega)
    have hS2 := oma_choose_sum_bound m (fun i : Fin (N / 2 - 2) => N - 2 - 2 * (i.val + 1))
      (fun a b h => by
        apply Fin.ext
        have ha := a.isLt
        have hb := b.isLt
        simp only at h
        omega)
      (fun i => by
        have := i.isLt
        omega)
    have hR1 : (∑ i : Fin (N / 2 - 2), (m.choose (2 * (i.val + 1)) : ℝ)) + 1 + (m : ℝ)
        ≤ (2 : ℝ) ^ m := by
      exact_mod_cast hS1
    have hR2 : (∑ i : Fin (N / 2 - 2), (m.choose (N - 2 - 2 * (i.val + 1)) : ℝ)) + 1 + (m : ℝ)
        ≤ (2 : ℝ) ^ m := by
      exact_mod_cast hS2
    have hoff : ∀ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M N i j|
        ≤ (m.choose (2 * (i.val + 1)) : ℝ) + (m.choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne : ¬ (2 * (i.val + 1) = 2 * (j.val + 1)) := by
        intro h
        exact hij (Fin.ext (by omega))
      have heq : OMA.S_arxiv_1805_02126.M N i j
          = (m.choose (2 * (i.val + 1)) : ℝ) - (m.choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
        unfold OMA.S_arxiv_1805_02126.M
        rw [Matrix.of_apply, if_neg hne, add_zero]
      rw [heq, abs_le]
      have a : (0 : ℝ) ≤ (m.choose (2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
      have b : (0 : ℝ) ≤ (m.choose (N - 2 - 2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    have hsum : ∑ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M N i j|
        ≤ ∑ i : Fin (N / 2 - 2), (m.choose (2 * (i.val + 1)) : ℝ)
          + ∑ i : Fin (N / 2 - 2), (m.choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hoff) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun i _ _ => by positivity)
    have hdiag : OMA.S_arxiv_1805_02126.M N j j
        = (m.choose m : ℝ) - (m.choose (N - 2 - m) : ℝ) + (1 - (2 : ℝ) ^ (m + 1)) := by
      unfold OMA.S_arxiv_1805_02126.M
      rw [Matrix.of_apply, if_pos rfl]
    rw [Nat.choose_self, Nat.cast_one] at hdiag
    have habs := neg_le_abs (OMA.S_arxiv_1805_02126.M N j j)
    have hc : (0 : ℝ) ≤ (m.choose (N - 2 - m) : ℝ) := Nat.cast_nonneg _
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (show 0 < m by omega)
    have hp : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    linarith only [hsum, hR1, hR2, habs, hdiag, hc, hmpos, hp]
  refine ⟨key, ?_⟩
  apply det_ne_zero_of_sum_col_lt_diag
  intro k
  simpa only [Real.norm_eq_abs] using key k
