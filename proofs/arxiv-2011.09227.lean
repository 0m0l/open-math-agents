import OMAStatements.S_arxiv_2011_09227

open OMA.S_arxiv_2011_09227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk hkn x
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hne : a ≠ b := by intro h; rw [h] at hab; omega
    have s1 : ∑ i, alpha a b i = 0 := by
      simp [alpha, Finset.sum_sub_distrib]
    have s2 : ∑ i, (x i : ℝ) * alpha a b i = x b - x a := by
      simp [alpha, mul_sub, Finset.sum_sub_distrib]
    have s3 : ∑ i, alpha a b i * alpha a b i = 2 := by
      simp only [alpha]
      have : ∀ i, ((if i = b then (1:ℝ) else 0) - (if i = a then 1 else 0)) *
          ((if i = b then 1 else 0) - (if i = a then 1 else 0))
          = (if i = b then 1 else 0) + (if i = a then 1 else 0) := by
        intro i
        by_cases h1 : i = b
        · subst h1; simp [hne.symm]
        · by_cases h2 : i = a <;> simp [h1, h2, hne]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, ip, s1, s2, s3, mul_zero, add_zero]
    simp only [alpha]
    by_cases h1 : j = b
    · subst h1; simp [hne.symm, Equiv.swap_apply_right]
    · by_cases h2 : j = a
      · subst h2; simp [hne, Equiv.swap_apply_left]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
  · set S := ∑ i, (x i : ℝ)
    set A := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ)
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) = S - A := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)
        (fun i => (x i : ℝ))
      simp only [not_lt] at this
      linarith
    have s1 : ∑ i, beta k (n := n) i = k := by
      simp only [beta]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Fin.card_filter_val_lt]
      norm_cast; omega
    have s2 : ∑ i, (x i : ℝ) * beta k i = A := by
      simp only [beta, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
    have s3 : ∑ i, beta k (n := n) i * beta k i = k := by
      rw [← s1]; congr 1; funext i; simp only [beta]; split_ifs <;> norm_num
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, ip]
    rw [s1, s2, s3, hsplit]
    have e : (k : ℝ) + (2 - k) / k ^ 2 * k * k = 2 := by field_simp; ring
    rw [e]
    simp only [beta]
    split_ifs
    · field_simp; ring
    · ring
