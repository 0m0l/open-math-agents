import OMAStatements.S_arxiv_1804_00679

open scoped BigOperators
open OMA.S_arxiv_1804_00679

private theorem sum8 (f : Fin 8 → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ] <;> ring

private theorem balNonneg (x m : ℤ) : 0 ≤ (x - m) * (x - m - 1) := by
  by_cases h : x ≤ m
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem balSum (x : Fin 8 → ℤ) (m : ℤ) :
    (∑ i, (x i - m) * (x i - m - 1)) =
      (∑ i, x i ^ 2) - (2*m+1)*(∑ i, x i) + 8*m*(m+1) := by
  simp only [sum8]
  ring

private theorem twoRange (x : Fin 8 → ℤ) (m : ℤ)
    (h : (∑ i, (x i - m) * (x i - m - 1)) = 0) :
    ∀ i, m ≤ x i ∧ x i ≤ m+1 := by
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => balNonneg (x j) m)).mp h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hz with hz | hz <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00679.main := by
  intro d a
  constructor
  · rintro ⟨hq, hs⟩
    let x := a ∘ Tuple.sort a
    have hm : Monotone x := Tuple.monotone_sort a
    have hsum : (∑ i, x i) = 3*d-1 := by
      change (∑ i, a (Tuple.sort a i)) = _
      rw [Equiv.sum_comp (Tuple.sort a) a]
      omega
    have hsq : (∑ i, x i ^ 2) = d^2+1 := by
      change (∑ i, a (Tuple.sort a i) ^ 2) = _
      rw [Equiv.sum_comp (Tuple.sort a) (fun i => a i ^ 2)]
      linarith
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    norm_num at hc
    rw [hsum, hsq] at hc
    have hdlo : -1 ≤ d := by
      by_contra! h
      nlinarith [sq_nonneg (d+2)]
    have hdhi : d ≤ 7 := by
      by_contra! h
      nlinarith [sq_nonneg (d-8)]
    have hn (m : ℤ) : 0 ≤ ∑ i, (x i - m) * (x i - m - 1) :=
      Finset.sum_nonneg (fun i _ => balNonneg (x i) m)
    have hm0 := hm (show (0 : Fin 8) ≤ 1 by decide)
    have hm1 := hm (show (1 : Fin 8) ≤ 2 by decide)
    have hm2 := hm (show (2 : Fin 8) ≤ 3 by decide)
    have hm3 := hm (show (3 : Fin 8) ≤ 4 by decide)
    have hm4 := hm (show (4 : Fin 8) ≤ 5 by decide)
    have hm5 := hm (show (5 : Fin 8) ≤ 6 by decide)
    have hm6 := hm (show (6 : Fin 8) ≤ 7 by decide)
    refine ⟨Tuple.sort a, ?_⟩
    interval_cases d
    · have h := hn (-1)
      rw [balSum, hsq, hsum] at h
      norm_num at h
    · refine Or.inl ⟨rfl, ?_⟩
      change x = _
      have hr := twoRange x (-1) (by rw [balSum, hsq, hsum]; norm_num)
      rw [sum8] at hsum
      norm_num at hsum
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      have h5 := hr 5
      have h6 := hr 6
      have h7 := hr 7
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      change x = _
      have hr := twoRange x (0) (by rw [balSum, hsq, hsum]; norm_num)
      rw [sum8] at hsum
      norm_num at hsum
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      have h5 := hr 5
      have h6 := hr 6
      have h7 := hr 7
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      change x = _
      have hr := twoRange x (0) (by rw [balSum, hsq, hsum]; norm_num)
      rw [sum8] at hsum
      norm_num at hsum
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      have h5 := hr 5
      have h6 := hr 6
      have h7 := hr 7
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      change x = _
      rw [sum8] at hsum hsq
      norm_num at hsum hsq
      have hd : (x 0-1)^2 + (x 1-1)^2 + (x 2-1)^2 + (x 3-1)^2 +
          (x 4-1)^2 + (x 5-1)^2 + (x 6-1)^2 + (x 7-1)^2 = 2 := by
        nlinarith only [hsum, hsq]
      have hn0 := sq_nonneg (x 0-1)
      have hn1 := sq_nonneg (x 1-1)
      have hn2 := sq_nonneg (x 2-1)
      have hn3 := sq_nonneg (x 3-1)
      have hn4 := sq_nonneg (x 4-1)
      have hn5 := sq_nonneg (x 5-1)
      have hn6 := sq_nonneg (x 6-1)
      have hn7 := sq_nonneg (x 7-1)
      have hfirst : x 0 < 1 := by
        by_contra! h
        have he0 : x 0 = 1 := by omega
        have he1 : x 1 = 1 := by omega
        have he2 : x 2 = 1 := by omega
        have he3 : x 3 = 1 := by omega
        have he4 : x 4 = 1 := by omega
        have he5 : x 5 = 1 := by omega
        have he6 : x 6 = 1 := by omega
        have he7 : x 7 = 1 := by omega
        rw [he0, he1, he2, he3, he4, he5, he6, he7] at hsq
        norm_num at hsq
      have hlast : 1 < x 7 := by
        by_contra! h
        have he0 : x 0 = 1 := by omega
        have he1 : x 1 = 1 := by omega
        have he2 : x 2 = 1 := by omega
        have he3 : x 3 = 1 := by omega
        have he4 : x 4 = 1 := by omega
        have he5 : x 5 = 1 := by omega
        have he6 : x 6 = 1 := by omega
        have he7 : x 7 = 1 := by omega
        rw [he0, he1, he2, he3, he4, he5, he6, he7] at hsq
        norm_num at hsq
      have he0 : x 0 = 0 := by
        by_contra h
        have : x 0 ≤ -1 := by omega
        nlinarith only [hd, this, sq_nonneg (x 0+1), hn1, hn2, hn3, hn4, hn5, hn6, hn7]
      have he7 : x 7 = 2 := by
        by_contra h
        have : 3 ≤ x 7 := by omega
        nlinarith only [hd, this, sq_nonneg (x 7-3), hn0, hn1, hn2, hn3, hn4, hn5, hn6]
      rw [he0, he7] at hd
      norm_num at hd
      have he1 : x 1 = 1 := by
        have hzz : (x 1-1)^2 = 0 := by linarith only [hd, hn1, hn2, hn3, hn4, hn5, hn6]
        have hh := eq_zero_of_pow_eq_zero hzz
        omega
      have he2 : x 2 = 1 := by
        have hzz : (x 2-1)^2 = 0 := by linarith only [hd, hn1, hn2, hn3, hn4, hn5, hn6]
        have hh := eq_zero_of_pow_eq_zero hzz
        omega
      have he3 : x 3 = 1 := by
        have hzz : (x 3-1)^2 = 0 := by linarith only [hd, hn1, hn2, hn3, hn4, hn5, hn6]
        have hh := eq_zero_of_pow_eq_zero hzz
        omega
      have he4 : x 4 = 1 := by
        have hzz : (x 4-1)^2 = 0 := by linarith only [hd, hn1, hn2, hn3, hn4, hn5, hn6]
        have hh := eq_zero_of_pow_eq_zero hzz
        omega
      have he5 : x 5 = 1 := by
        have hzz : (x 5-1)^2 = 0 := by linarith only [hd, hn1, hn2, hn3, hn4, hn5, hn6]
        have hh := eq_zero_of_pow_eq_zero hzz
        omega
      have he6 : x 6 = 1 := by
        have hzz : (x 6-1)^2 = 0 := by linarith only [hd, hn1, hn2, hn3, hn4, hn5, hn6]
        have hh := eq_zero_of_pow_eq_zero hzz
        omega
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
      change x = _
      have hr := twoRange x (1) (by rw [balSum, hsq, hsum]; norm_num)
      rw [sum8] at hsum
      norm_num at hsum
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      have h5 := hr 5
      have h6 := hr 6
      have h7 := hr 7
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))))
      change x = _
      have hr := twoRange x (1) (by rw [balSum, hsq, hsum]; norm_num)
      rw [sum8] at hsum
      norm_num at hsum
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      have h5 := hr 5
      have h6 := hr 6
      have h7 := hr 7
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, ?_⟩))))))
      change x = _
      have hr := twoRange x (2) (by rw [balSum, hsq, hsum]; norm_num)
      rw [sum8] at hsum
      norm_num at hsum
      have h0 := hr 0
      have h1 := hr 1
      have h2 := hr 2
      have h3 := hr 3
      have h4 := hr 4
      have h5 := hr 5
      have h6 := hr 6
      have h7 := hr 7
      funext i
      fin_cases i <;> norm_num <;>
        (first | change x 0 = _ | change x 1 = _ | change x 2 = _ | change x 3 = _ | change x 4 = _ | change x 5 = _ | change x 6 = _ | change x 7 = _) <;> omega
    · have h := hn 2
      rw [balSum, hsq, hsum] at h
      norm_num at h
  · rintro ⟨σ, h⟩
    have hsum : (∑ i, (a ∘ σ) i) = ∑ i, a i := Equiv.sum_comp σ a
    have hsq : (∑ i, ((a ∘ σ) i)^2) = ∑ i, a i^2 :=
      Equiv.sum_comp σ (fun i => a i^2)
    rw [← hsq, ← hsum]
    rcases h with h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, he⟩ <;>
      rw [he] <;> norm_num [Fin.sum_univ_succ]
