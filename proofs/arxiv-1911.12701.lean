import OMAStatements.S_arxiv_1911_12701
import Mathlib

open OMA.S_arxiv_1911_12701

private lemma coeff_polySum (n : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i).coeff k =
      if k ≤ n then f k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (Polynomial.C (f i) * Polynomial.X ^ i).coeff k = if i = k then f k else 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma coeff_mul_top (n : ℕ) (f g : ℕ → ℚ) :
    ((∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i) *
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (g i) * Polynomial.X ^ i)).coeff (2 * n) =
      f n * g n := by
  let P := ∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i
  let Q := ∑ i ∈ Finset.range (n + 1), Polynomial.C (g i) * Polynomial.X ^ i
  change (P * Q).coeff (2 * n) = f n * g n
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
  rw [Finset.sum_eq_single n]
  · simp [P, Q, show 2 * n ≤ n + n by omega, show 2 * n - n = n by omega]
  · intro i hi hne
    simp only [P, Q, coeff_polySum]
    have hlt : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i ≤ n
    · have h2 : ¬ (2 * n - i ≤ n) := by omega
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma coeff_mul_sub1 (n : ℕ) (hn : 1 ≤ n) (f g : ℕ → ℚ) :
    ((∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i) *
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (g i) * Polynomial.X ^ i)).coeff (2 * n - 1) =
      f n * g (n - 1) + f (n - 1) * g n := by
  let P := ∑ i ∈ Finset.range (n + 1), Polynomial.C (f i) * Polynomial.X ^ i
  let Q := ∑ i ∈ Finset.range (n + 1), Polynomial.C (g i) * Polynomial.X ^ i
  change (P * Q).coeff (2 * n - 1) = f n * g (n - 1) + f (n - 1) * g n
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
  have hmem_n : n ∈ Finset.range (2 * n - 1 + 1) := Finset.mem_range.mpr (by omega)
  have hmem_n1 : n - 1 ∈ Finset.range (2 * n - 1 + 1) := Finset.mem_range.mpr (by omega)
  have hne : n ≠ n - 1 := by omega
  have hsub : ({n, n - 1} : Finset ℕ) ⊆ Finset.range (2 * n - 1 + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    simp only [P, Q, coeff_polySum]
    have hsub1 : 2 * n - 1 - n = n - 1 := by omega
    have hsub2 : 2 * n - 1 - (n - 1) = n := by omega
    rw [hsub1, hsub2]
    simp [show n - 1 ≤ n by omega]
  · intro i hi hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hle : i ≤ 2 * n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [P, Q, coeff_polySum]
    by_cases h1 : i ≤ n
    · have h2 : ¬ (2 * n - 1 - i ≤ n) := by omega
      simp [h1, h2]
    · simp [h1]

private lemma choose_identities (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let cA : ℚ := ((n + m).choose n : ℚ)
    let cA1 : ℚ := ((n + m).choose (n - 1) : ℚ)
    let cB : ℚ := ((n + m - 1).choose n : ℚ)
    let cB1 : ℚ := ((n + m - 1).choose (n - 1) : ℚ)
    let cC : ℚ := ((n + m + 1).choose n : ℚ)
    let cC1 : ℚ := ((n + m + 1).choose (n - 1) : ℚ)
    let α : ℚ := ((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)
    α * cB * cC = ((m : ℚ) / ((m : ℚ) + 1)) * cA ^ 2 ∧
    α * cB * cC1 = ((m : ℚ) / ((m : ℚ) + 2)) * cA * cA1 ∧
    α * cB1 * cC = cA * cA1 := by
  have hf_n : (n.factorial : ℚ) ≠ 0 := by positivity
  have hf_m : (m.factorial : ℚ) ≠ 0 := by positivity
  have hf_n1 : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
  have hf_m1 : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
  have hf_nm : ((n + m).factorial : ℚ) ≠ 0 := by positivity
  have hf_nm1 : ((n + m - 1).factorial : ℚ) ≠ 0 := by positivity
  have hn_pos : (n : ℚ) ≠ 0 := by positivity
  have hm_pos : (m : ℚ) ≠ 0 := by positivity
  have hnm1_pos : (n : ℚ) + (m : ℚ) ≠ 0 := by positivity
  have hnm2_pos : (n : ℚ) + (m : ℚ) + 1 ≠ 0 := by positivity
  have hm1_pos : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2_pos : (m : ℚ) + 2 ≠ 0 := by positivity
  have hcA : ((n + m).choose n : ℚ) = ((n + m).factorial : ℚ) / ((n.factorial : ℚ) * (m.factorial : ℚ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + m by omega)
    rw [Nat.add_sub_cancel_left] at h
    have hq : ((n + m).choose n : ℚ) * (n.factorial : ℚ) * (m.factorial : ℚ) = ((n + m).factorial : ℚ) := by
      exact_mod_cast h
    field_simp [hf_n, hf_m]; linarith
  have hcA1 : ((n + m).choose (n - 1) : ℚ) =
      ((n + m).factorial : ℚ) / (((n - 1).factorial : ℚ) * ((m + 1).factorial : ℚ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ n + m by omega)
    rw [show n + m - (n - 1) = m + 1 by omega] at h
    have hq : ((n + m).choose (n - 1) : ℚ) * ((n - 1).factorial : ℚ) * ((m + 1).factorial : ℚ) =
        ((n + m).factorial : ℚ) := by exact_mod_cast h
    have hfm1 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf_n1, hfm1]; linarith
  have hcB : ((n + m - 1).choose n : ℚ) =
      ((n + m - 1).factorial : ℚ) / ((n.factorial : ℚ) * ((m - 1).factorial : ℚ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + m - 1 by omega)
    rw [show n + m - 1 - n = m - 1 by omega] at h
    have hq : ((n + m - 1).choose n : ℚ) * (n.factorial : ℚ) * ((m - 1).factorial : ℚ) =
        ((n + m - 1).factorial : ℚ) := by exact_mod_cast h
    field_simp [hf_n, hf_m1]; linarith
  have hcB1 : ((n + m - 1).choose (n - 1) : ℚ) =
      ((n + m - 1).factorial : ℚ) / (((n - 1).factorial : ℚ) * (m.factorial : ℚ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ n + m - 1 by omega)
    rw [show n + m - 1 - (n - 1) = m by omega] at h
    have hq : ((n + m - 1).choose (n - 1) : ℚ) * ((n - 1).factorial : ℚ) * (m.factorial : ℚ) =
        ((n + m - 1).factorial : ℚ) := by exact_mod_cast h
    field_simp [hf_n1, hf_m]; linarith
  have hcC : ((n + m + 1).choose n : ℚ) =
      ((n + m + 1).factorial : ℚ) / ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + m + 1 by omega)
    rw [show n + m + 1 - n = m + 1 by omega] at h
    have hq : ((n + m + 1).choose n : ℚ) * (n.factorial : ℚ) * ((m + 1).factorial : ℚ) =
        ((n + m + 1).factorial : ℚ) := by exact_mod_cast h
    have hfm1 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf_n, hfm1]; linarith
  have hcC1 : ((n + m + 1).choose (n - 1) : ℚ) =
      ((n + m + 1).factorial : ℚ) / (((n - 1).factorial : ℚ) * ((m + 2).factorial : ℚ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ n + m + 1 by omega)
    rw [show n + m + 1 - (n - 1) = m + 2 by omega] at h
    have hq : ((n + m + 1).choose (n - 1) : ℚ) * ((n - 1).factorial : ℚ) * ((m + 2).factorial : ℚ) =
        ((n + m + 1).factorial : ℚ) := by exact_mod_cast h
    have hfm2 : ((m + 2).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf_n1, hfm2]; linarith
  have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    have h : n.factorial = n * (n - 1).factorial := by
      rw [← Nat.mul_factorial_pred (by omega)]
    exact_mod_cast h
  have hfac_m : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
    have h : m.factorial = m * (m - 1).factorial := by
      rw [← Nat.mul_factorial_pred (by omega)]
    exact_mod_cast h
  have hfac_m1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_m2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * (((m : ℚ) + 1) * (m.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfac_nm : ((n + m).factorial : ℚ) = ((n : ℚ) + (m : ℚ)) * ((n + m - 1).factorial : ℚ) := by
    have h : (n + m).factorial = (n + m) * (n + m - 1).factorial := by
      rw [← Nat.mul_factorial_pred (by omega)]
    exact_mod_cast h
  have hfac_nm1 : ((n + m + 1).factorial : ℚ) =
      ((n : ℚ) + (m : ℚ) + 1) * (((n : ℚ) + (m : ℚ)) * ((n + m - 1).factorial : ℚ)) := by
    rw [Nat.factorial_succ]; push_cast; rw [hfac_nm]
  dsimp only
  rw [hcA, hcA1, hcB, hcB1, hcC, hcC1, hfac_n, hfac_m1, hfac_m2, hfac_nm, hfac_nm1, hfac_m]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hf_n1, hf_m1, hf_nm1, hn_pos, hm_pos, hnm1_pos, hnm2_pos, hm1_pos]
  · field_simp [hf_n1, hf_m1, hf_nm1, hn_pos, hm_pos, hnm1_pos, hnm2_pos, hm1_pos, hm2_pos]
  · field_simp [hf_n1, hf_m1, hf_nm1, hn_pos, hm_pos, hnm1_pos, hnm2_pos, hm1_pos]

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12701.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m LH _ _
    have hle : (a0Poly n m LH).natDegree ≤ n := by
      unfold a0Poly
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le n, fun i hi =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
    refine ⟨hle, fun hne => ?_⟩
    apply le_antisymm hle
    refine Polynomial.le_natDegree_of_ne_zero ?_
    unfold a0Poly
    rw [coeff_polySum, if_pos (le_refl n)]
    have hc : (((n + m).choose n : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show n ≤ n + m by omega)).ne'
    exact mul_ne_zero hc hne
  · intro n m LH KXH KHt HtK hn hm hLH
    dsimp only
    rcases choose_identities n m hn hm with ⟨hid0, hid1, hid2⟩
    have hcA_ne : ((n + m).choose n : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show n ≤ n + m by omega)).ne'
    have hcoeff_top_df : (dfNumPoly n m LH KXH KHt HtK).coeff (2 * n) =
        (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
          (((n + m - 1).choose n : ℚ) * KXH n) * (((n + m + 1).choose n : ℚ) * KHt n) +
        (((n + m).choose n : ℚ) * HtK n) * (((n + m).choose n : ℚ) * LH n) := by
      unfold dfNumPoly a0Poly
      rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, coeff_mul_top, coeff_mul_top]
      ring
    have hcoeff_sub1_df : (dfNumPoly n m LH KXH KHt HtK).coeff (2 * n - 1) =
        (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
          ((((n + m - 1).choose n : ℚ) * KXH n) * (((n + m + 1).choose (n - 1) : ℚ) * KHt (n - 1)) +
           (((n + m - 1).choose (n - 1) : ℚ) * KXH (n - 1)) * (((n + m + 1).choose n : ℚ) * KHt n)) +
        ((((n + m).choose n : ℚ) * HtK n) * (((n + m).choose (n - 1) : ℚ) * LH (n - 1)) +
         (((n + m).choose (n - 1) : ℚ) * HtK (n - 1)) * (((n + m).choose n : ℚ) * LH n)) := by
      unfold dfNumPoly a0Poly
      rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        coeff_mul_sub1 n hn, coeff_mul_sub1 n hn]
    have hsub_top : ((Polynomial.C (W0 n m (LH n) (KXH n) (KHt n) (HtK n)) * Polynomial.X ^ n +
        Polynomial.C (W1 n m (LH n) (LH (n - 1)) (KXH n) (KXH (n - 1))
          (KHt n) (KHt (n - 1)) (HtK (n - 1))) * Polynomial.X ^ (n - 1)) *
        a0Poly n m LH).coeff (2 * n) =
        W0 n m (LH n) (KXH n) (KHt n) (HtK n) * (((n + m).choose n : ℚ) * LH n) := by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        mul_assoc, Polynomial.coeff_C_mul]
      have h1 : (Polynomial.X ^ n * a0Poly n m LH).coeff (2 * n) =
          (a0Poly n m LH).coeff n := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show n ≤ 2 * n by omega, show 2 * n - n = n by omega]
      have h2 : (Polynomial.X ^ (n - 1) * a0Poly n m LH).coeff (2 * n) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        have hle : n - 1 ≤ 2 * n := by omega
        simp only [if_pos hle]
        unfold a0Poly
        rw [coeff_polySum, if_neg (by omega)]
      rw [h1, h2, mul_zero, add_zero]
      unfold a0Poly
      rw [coeff_polySum, if_pos (le_refl n)]
    have hsub_sub1 : ((Polynomial.C (W0 n m (LH n) (KXH n) (KHt n) (HtK n)) * Polynomial.X ^ n +
        Polynomial.C (W1 n m (LH n) (LH (n - 1)) (KXH n) (KXH (n - 1))
          (KHt n) (KHt (n - 1)) (HtK (n - 1))) * Polynomial.X ^ (n - 1)) *
        a0Poly n m LH).coeff (2 * n - 1) =
        W0 n m (LH n) (KXH n) (KHt n) (HtK n) * (((n + m).choose (n - 1) : ℚ) * LH (n - 1)) +
        W1 n m (LH n) (LH (n - 1)) (KXH n) (KXH (n - 1))
          (KHt n) (KHt (n - 1)) (HtK (n - 1)) * (((n + m).choose n : ℚ) * LH n) := by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        mul_assoc, Polynomial.coeff_C_mul]
      have h1 : (Polynomial.X ^ n * a0Poly n m LH).coeff (2 * n - 1) =
          (a0Poly n m LH).coeff (n - 1) := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show n ≤ 2 * n - 1 by omega, show 2 * n - 1 - n = n - 1 by omega]
      have h2 : (Polynomial.X ^ (n - 1) * a0Poly n m LH).coeff (2 * n - 1) =
          (a0Poly n m LH).coeff n := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show n - 1 ≤ 2 * n - 1 by omega, show 2 * n - 1 - (n - 1) = n by omega]
      rw [h1, h2]
      unfold a0Poly
      rw [coeff_polySum, if_pos (by omega), coeff_polySum, if_pos (le_refl n)]
    constructor
    · rw [Polynomial.coeff_sub, hcoeff_top_df, hsub_top]
      unfold W0
      have : (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
            (((n + m - 1).choose n : ℚ) * KXH n) * (((n + m + 1).choose n : ℚ) * KHt n) =
          (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
            ((n + m - 1).choose n : ℚ) * ((n + m + 1).choose n : ℚ) * (KXH n * KHt n) := by ring
      rw [this, hid0]
      field_simp [hLH]
      ring
    · rw [Polynomial.coeff_sub, hcoeff_sub1_df, hsub_sub1]
      unfold W0 W1
      have t1 : (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
            (((n + m - 1).choose n : ℚ) * KXH n * (((n + m + 1).choose (n - 1) : ℚ) * KHt (n - 1))) =
          (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
            ((n + m - 1).choose n : ℚ) * ((n + m + 1).choose (n - 1) : ℚ) *
            (KXH n * KHt (n - 1)) := by ring
      have t2 : (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
            (((n + m - 1).choose (n - 1) : ℚ) * KXH (n - 1) * (((n + m + 1).choose n : ℚ) * KHt n)) =
          (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) *
            ((n + m - 1).choose (n - 1) : ℚ) * ((n + m + 1).choose n : ℚ) *
            (KXH (n - 1) * KHt n) := by ring
      rw [mul_add, t1, t2, hid1, hid2]
      field_simp [hLH]
      ring
  · intro n m Ln Hbm KXbHbm1 Htbm1 HtmKb hLn
    unfold W0 dfFiber
    have hdiv : (Ln * KXbHbm1) / (Ln * Hbm) = KXbHbm1 / Hbm := mul_div_mul_left _ _ hLn
    rw [hdiv]; ring
  · intro n m Ln Hbm KXbHbm1 Htbm1 HtmKb hLn hDF
    have hfac : W0 n m (Ln * Hbm) (Ln * KXbHbm1) (Ln * Htbm1) (Ln * HtmKb) =
        ((n + m).choose n : ℚ) * Ln * dfFiber m Hbm KXbHbm1 Htbm1 HtmKb := by
      unfold W0 dfFiber
      rw [mul_div_mul_left _ _ hLn.ne']; ring
    rw [hfac]
    have hc : (0 : ℚ) < ((n + m).choose n : ℚ) := by
      exact_mod_cast Nat.choose_pos (show n ≤ n + m by omega)
    positivity
  · intro n m Ln Hbm Htbm1 HtmKb hLn hHbm
    unfold W0
    rw [div_self (mul_ne_zero hLn hHbm), one_mul]
    ring
