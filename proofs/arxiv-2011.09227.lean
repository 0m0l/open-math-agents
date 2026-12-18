import OMAStatements.S_arxiv_2011_09227
import Mathlib

open OMA.S_arxiv_2011_09227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk hkn x
  have dot_alpha : ∀ (a b : Fin n) (v : Fin n → ℝ), ∑ i, v i * alpha a b i = v b - v a := by
    intro a b v
    simp [alpha, mul_sub, Finset.sum_sub_distrib]
  have sum_alpha : ∀ (a b : Fin n), ∑ i, alpha a b i = 0 := by
    intro a b
    have := dot_alpha a b (fun _ => 1)
    simpa using this
  have dot_beta : ∀ (v : Fin n → ℝ), ∑ i, v i * beta k i
      = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
    intro v
    simp [beta, Finset.sum_filter]
  have card_beta : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
    have h1 : ∑ i : Fin n, (if i.val < k then (1:ℕ) else 0) = k := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1:ℕ) else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have : (Finset.range n).filter (fun x => x < k) = Finset.range k := by
        ext x; simp; omega
      simp [this]
    rw [Finset.card_filter]; exact h1
  have sum_beta : ∑ i, beta k (n := n) i = k := by
    have := dot_beta (fun _ => 1)
    simp only [one_mul] at this
    rw [this]; simp [card_beta]
  have hk0 : (k:ℝ) ≠ 0 := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                             linarith
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hne : a ≠ b := by intro h; rw [h] at hab; omega
    have haa : ip k (alpha a b) (alpha a b) = 2 := by
      unfold ip; rw [dot_alpha, sum_alpha]; simp [alpha, hne, hne.symm]; norm_num
    funext j
    unfold OMA.S_arxiv_2011_09227.refl; rw [haa]; unfold ip; rw [dot_alpha, sum_alpha]
    simp only [mul_zero, add_zero]
    by_cases hja : j = a
    · subst hja; simp [alpha, hne, Equiv.swap_apply_left]
    · by_cases hjb : j = b
      · rw [hjb]; simp [alpha, hne, hne.symm, Equiv.swap_apply_right]
      · simp [alpha, hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
  · have hbb : ip k (beta k (n := n)) (beta k) = 2 := by
      unfold ip; rw [dot_beta, sum_beta]
      simp [beta, Finset.filter_filter, card_beta]
      field_simp; ring
    have hsplit : ∑ i, (x i : ℝ) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ)
        + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i; simp
    funext j
    unfold OMA.S_arxiv_2011_09227.refl; rw [hbb]; unfold ip; rw [dot_beta, sum_beta]
    by_cases hj : j.val < k
    · simp only [beta, hj, if_true]
      rw [hsplit]
      field_simp
      ring
    · simp [beta, hj]
