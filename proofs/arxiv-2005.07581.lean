import OMAStatements.S_arxiv_2005_07581
import Mathlib

namespace OMA.P_arxiv_2005_07581

lemma Icc_succ_top (m n : ℤ) (h : m ≤ n + 1) :
    Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
  have := Finset.insert_Icc_sub_one_right_eq_Icc h
  simpa using this.symm

lemma Icc_pred_bot (m n : ℤ) (h : m - 1 ≤ n) :
    Finset.Icc (m - 1) n = insert (m - 1) (Finset.Icc m n) := by
  have := Finset.insert_Icc_add_one_left_eq_Icc h
  simpa using this.symm

lemma dec_aux (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (hB : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (hdec : ∀ k, L ≤ k → k + 1 ≤ R → a (k + 1) ≤ a k)
    (m : ℤ) (hm : L ≤ m) : ∀ j : ℕ, m + j ≤ R →
      ‖∑ k ∈ Finset.Icc m (m + j), (a k : ℂ) * b k
        - (a (m + j) : ℂ) * ∑ k ∈ Finset.Icc m (m + j), b k‖ ≤ C * (a m - a (m + j)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : m + (j : ℤ) ≤ R := by push_cast at hj; omega
    have ih := ih hj'
    set n : ℤ := m + j with hn
    have e : m + ((j + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
    rw [e]
    have hnotmem : n + 1 ∉ Finset.Icc m n := by simp
    rw [Icc_succ_top m n (by omega), Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    have key : (a (n + 1) : ℂ) * b (n + 1) + ∑ k ∈ Finset.Icc m n, (a k : ℂ) * b k
        - (a (n + 1) : ℂ) * (b (n + 1) + ∑ k ∈ Finset.Icc m n, b k)
        = (∑ k ∈ Finset.Icc m n, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Finset.Icc m n, b k)
          + ((a n - a (n + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc m n, b k := by
      push_cast; ring
    rw [key]
    have hd : 0 ≤ a n - a (n + 1) := by
      have := hdec n (by omega) (by push_cast at hj; omega); linarith
    have hBn := hB m n hm (by omega) hj'
    calc _ ≤ ‖∑ k ∈ Finset.Icc m n, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Finset.Icc m n, b k‖
          + ‖((a n - a (n + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc m n, b k‖ := norm_add_le _ _
      _ ≤ C * (a m - a n) + (a n - a (n + 1)) * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left hBn hd
      _ = C * (a m - a (n + 1)) := by ring

lemma inc_aux (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (hB : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (hinc : ∀ k, L ≤ k → k + 1 ≤ R → a k ≤ a (k + 1))
    (n : ℤ) (hn : n ≤ R) : ∀ j : ℕ, L ≤ n - j →
      ‖∑ k ∈ Finset.Icc (n - j) n, (a k : ℂ) * b k
        - (a (n - j) : ℂ) * ∑ k ∈ Finset.Icc (n - j) n, b k‖ ≤ C * (a n - a (n - j)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : L ≤ n - (j : ℤ) := by push_cast at hj; omega
    have ih := ih hj'
    set m : ℤ := n - j with hm
    have e : n - ((j + 1 : ℕ) : ℤ) = m - 1 := by push_cast; ring
    rw [e]
    have hnotmem : m - 1 ∉ Finset.Icc m n := by simp
    rw [Icc_pred_bot m n (by omega), Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    have key : (a (m - 1) : ℂ) * b (m - 1) + ∑ k ∈ Finset.Icc m n, (a k : ℂ) * b k
        - (a (m - 1) : ℂ) * (b (m - 1) + ∑ k ∈ Finset.Icc m n, b k)
        = (∑ k ∈ Finset.Icc m n, (a k : ℂ) * b k - (a m : ℂ) * ∑ k ∈ Finset.Icc m n, b k)
          + ((a m - a (m - 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc m n, b k := by
      push_cast; ring
    rw [key]
    have hd : 0 ≤ a m - a (m - 1) := by
      have := hinc (m - 1) (by omega) (by omega)
      simp only [sub_add_cancel] at this
      linarith
    have hBn := hB m n hj' (by omega) hn
    calc _ ≤ ‖∑ k ∈ Finset.Icc m n, (a k : ℂ) * b k - (a m : ℂ) * ∑ k ∈ Finset.Icc m n, b k‖
          + ‖((a m - a (m - 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc m n, b k‖ := norm_add_le _ _
      _ ≤ C * (a n - a m) + (a m - a (m - 1)) * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left hBn hd
      _ = C * (a n - a (m - 1)) := by ring

theorem solution_main : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha hB
  refine ⟨?_, ?_⟩
  · intro hdec K1 K2 h1 h12 h2
    obtain ⟨j, hj⟩ : ∃ j : ℕ, K2 = K1 + j := ⟨(K2 - K1).toNat, by omega⟩
    have hX := dec_aux a b C L R hB hdec K1 h1 j (by omega)
    rw [← hj] at hX
    have hBn := hB K1 K2 h1 h12 h2
    have ha2 := ha K2 (by omega) h2
    have split : ∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k
        = (∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k - (a K2 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k)
          + (a K2 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k := by ring
    rw [split]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * (a K1 - a K2) + a K2 * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha2]
          exact mul_le_mul_of_nonneg_left hBn ha2
      _ = C * a K1 := by ring
  · intro hinc K1 K2 h1 h12 h2
    obtain ⟨j, hj⟩ : ∃ j : ℕ, K1 = K2 - j := ⟨(K2 - K1).toNat, by omega⟩
    have hX := inc_aux a b C L R hB hinc K2 h2 j (by omega)
    rw [← hj] at hX
    have hBn := hB K1 K2 h1 h12 h2
    have ha1 := ha K1 h1 (by omega)
    have split : ∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k
        = (∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k - (a K1 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k)
          + (a K1 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k := by ring
    rw [split]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * (a K2 - a K1) + a K1 * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha1]
          exact mul_le_mul_of_nonneg_left hBn ha1
      _ = C * a K2 := by ring

end OMA.P_arxiv_2005_07581

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main :=
  OMA.P_arxiv_2005_07581.solution_main
