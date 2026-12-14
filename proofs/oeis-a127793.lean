import OMAStatements.S_oeis_a127793
import Mathlib.Tactic

namespace OMA.P_oeis_a127793

open OMA.S_oeis_a127793

/-- Exact integer inverse triangle `T(n, k)` defined by strong recursion on `n`:
`T(n, n) = ⌊(n+2)/2⌋`, `T(n, k) = -∑_{j = (n+1)/2}^{n-1} T(j, k)` for `1 ≤ k < n`, else `0`. -/
private def invT : ℕ → ℕ → ℤ
  | n, k =>
    if 1 ≤ k ∧ k ≤ n then
      if n = k then (((n + 2) / 2 : ℕ) : ℤ)
      else - ∑ j ∈ Finset.Icc ((n + 1) / 2) (n - 1),
        if _h : j < n then invT j k else 0
    else 0
termination_by n _ => n

private lemma invT_eq_zero_of_lt {n k : ℕ} (h : n < k) : invT n k = 0 := by
  rw [invT, if_neg (by omega)]

private lemma invT_diag {n : ℕ} (hn : 1 ≤ n) : invT n n = (((n + 2) / 2 : ℕ) : ℤ) := by
  rw [invT, if_pos ⟨hn, le_rfl⟩, if_pos rfl]

private lemma invT_off_diag {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    invT n k = - ∑ j ∈ Finset.Icc ((n + 1) / 2) (n - 1), invT j k := by
  rw [invT, if_pos ⟨hk, hkn.le⟩, if_neg (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [dif_pos (by omega)]

private lemma filter_tMat_support (n : ℕ) (hn : 1 ≤ n) :
    (Finset.Icc 1 n).filter (fun k => 1 ≤ k ∧ k ≤ n ∧ n ≤ 2 * k) =
      Finset.Icc ((n + 1) / 2) n := by
  ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

private lemma card_Icc_half (n : ℕ) (hn : 1 ≤ n) :
    (Finset.Icc ((n + 1) / 2) n).card = (n + 2) / 2 := by
  rw [Nat.card_Icc]; omega

private lemma tMat_row_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, tMat n k = 1 := by
  unfold tMat
  rw [← Finset.sum_filter, filter_tMat_support n hn, Finset.sum_const, card_Icc_half n hn, nsmul_eq_mul]
  have hnz : (((n + 2) / 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma sum_Icc_half_invT (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc ((n + 1) / 2) n, invT j k =
      if n = k then (((n + 2) / 2 : ℕ) : ℤ) else 0 := by
  have hmem : n ∈ Finset.Icc ((n + 1) / 2) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have herase : (Finset.Icc ((n + 1) / 2) n).erase n = Finset.Icc ((n + 1) / 2) (n - 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ hmem, herase]
  by_cases hnk : n = k
  · subst hnk
    rw [if_pos rfl, invT_diag hn]
    have hzero : ∑ j ∈ Finset.Icc ((n + 1) / 2) (n - 1), invT j n = 0 := by
      apply Finset.sum_eq_zero
      intro j hj; rw [Finset.mem_Icc] at hj
      exact invT_eq_zero_of_lt (by omega)
    rw [hzero, add_zero]
  · rw [if_neg hnk]
    by_cases hkn : k < n
    · rw [invT_off_diag hk hkn]; ring
    · have hlt : n < k := by omega
      rw [invT_eq_zero_of_lt hlt, zero_add]
      apply Finset.sum_eq_zero
      intro j hj; rw [Finset.mem_Icc] at hj
      exact invT_eq_zero_of_lt (by omega)

private lemma tMat_mul_invT (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 n, tMat n j * (invT j k : ℚ) = if n = k then 1 else 0 := by
  have h1 : ∑ j ∈ Finset.Icc 1 n, tMat n j * (invT j k : ℚ) =
      ∑ j ∈ Finset.Icc ((n + 1) / 2) n, (1 / (((n + 2) / 2 : ℕ) : ℚ)) * (invT j k : ℚ) := by
    have hite : ∑ j ∈ Finset.Icc 1 n, tMat n j * (invT j k : ℚ) =
        ∑ j ∈ Finset.Icc 1 n, if 1 ≤ j ∧ j ≤ n ∧ n ≤ 2 * j then
          (1 / (((n + 2) / 2 : ℕ) : ℚ)) * (invT j k : ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro j _
      unfold tMat; split_ifs <;> ring
    rw [hite, ← Finset.sum_filter, filter_tMat_support n hn]
  rw [h1, ← Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.Icc ((n + 1) / 2) n, (invT j k : ℚ)) =
      ((if n = k then (((n + 2) / 2 : ℕ) : ℤ) else 0 : ℤ) : ℚ) := by
    exact_mod_cast sum_Icc_half_invT n k hn hk
  rw [hsum]
  have hnz : (((n + 2) / 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hnk : n = k
  · rw [if_pos hnk, if_pos hnk, Int.cast_natCast, one_div_mul_cancel hnz]
  · rw [if_neg hnk, if_neg hnk, Int.cast_zero, mul_zero]

private lemma invT_mul_tMat (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 n, (invT n j : ℚ) * tMat j k = if n = k then 1 else 0 := by
  -- Left inverse equals right inverse for finite lower triangular matrices on [1..N]
  set N := max n k
  have hN1 : 1 ≤ N := le_trans hn (le_max_left n k)
  -- Define A(i,j) = tMat i j, B(i,j) = invT i j on Icc 1 N; both are lower triangular and A * B = I
  -- Prove by strong induction on (n - k) or directly: since B is lower triangular, for fixed k,
  -- let v(i) = ∑_{j=1}^i B(i,j) * A(j,k) - δ_{i,k}. Then (A * v)(m) = ∑_{i=1}^m A(m,i) * v(i) = 0!
  have hv_zero : ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ Finset.Icc 1 m, (invT m j : ℚ) * tMat j k) - (if m = k then 1 else 0) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1
      -- Compute ∑_{i=1}^m tMat m i * ((∑_{j=1}^i invT i j * tMat j k) - δ_{i,k})
      have hAv : ∑ i ∈ Finset.Icc 1 m, tMat m i *
          ((∑ j ∈ Finset.Icc 1 i, (invT i j : ℚ) * tMat j k) - (if i = k then 1 else 0)) = 0 := by
        have hsplit : ∑ i ∈ Finset.Icc 1 m, tMat m i *
            ((∑ j ∈ Finset.Icc 1 i, (invT i j : ℚ) * tMat j k) - (if i = k then 1 else 0)) =
            (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, tMat m i * ((invT i j : ℚ) * tMat j k)) -
            ∑ i ∈ Finset.Icc 1 m, tMat m i * (if i = k then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mem_Icc] at hi
          rw [mul_sub, Finset.mul_sum]
          congr 1
          apply Finset.sum_subset
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j hj hnot; rw [Finset.mem_Icc] at hj hnot
            rw [invT_eq_zero_of_lt (by omega)]; simp
        rw [hsplit, Finset.sum_comm]
        have hswap : ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, tMat m i * ((invT i j : ℚ) * tMat j k) =
            ∑ j ∈ Finset.Icc 1 m, (if m = j then 1 else 0) * tMat j k := by
          apply Finset.sum_congr rfl; intro j hj
          rw [Finset.mem_Icc] at hj
          have hmul : ∑ i ∈ Finset.Icc 1 m, tMat m i * ((invT i j : ℚ) * tMat j k) =
              (∑ i ∈ Finset.Icc 1 m, tMat m i * (invT i j : ℚ)) * tMat j k := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
          rw [hmul, tMat_mul_invT m j hm1 hj.1]
        rw [hswap]
        have hL : ∑ j ∈ Finset.Icc 1 m, (if m = j then (1 : ℚ) else 0) * tMat j k = tMat m k := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro j _ hne; rw [if_neg (Ne.symm hne), zero_mul]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩) hnot
        have hR : ∑ i ∈ Finset.Icc 1 m, tMat m i * (if i = k then (1 : ℚ) else 0) = tMat m k := by
          by_cases hkm : k ≤ m
          · rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hne; rw [if_neg hne, mul_zero]
            · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk, hkm⟩) hnot
          · have h0 : tMat m k = 0 := by unfold tMat; rw [if_neg (by omega)]
            rw [h0]
            apply Finset.sum_eq_zero; intro i hi
            rw [Finset.mem_Icc] at hi; rw [if_neg (by omega), mul_zero]
        rw [hL, hR, sub_self]
      have hmem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem] at hAv
      have hrest : ∑ i ∈ (Finset.Icc 1 m).erase m, tMat m i *
          ((∑ j ∈ Finset.Icc 1 i, (invT i j : ℚ) * tMat j k) - (if i = k then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rw [Finset.mem_erase, Finset.mem_Icc] at hi
        rw [ih i (by omega) hi.2.1, mul_zero]
      rw [hrest, add_zero] at hAv
      have hdiag : tMat m m ≠ 0 := by
        unfold tMat; rw [if_pos ⟨hm1, le_rfl, by omega⟩]
        have hnz : (((m + 2) / 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        positivity
      exact (mul_eq_zero.mp hAv).resolve_left hdiag
  linarith [hv_zero n hn]

private lemma invT_row_sum : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, invT n k = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hsum : ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc ((n + 1) / 2) n, invT j k =
        (((n + 2) / 2 : ℕ) : ℤ) := by
      have h1 : ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc ((n + 1) / 2) n, invT j k =
          ∑ k ∈ Finset.Icc 1 n, if n = k then (((n + 2) / 2 : ℕ) : ℤ) else 0 := by
        apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_Icc] at hk
        exact sum_Icc_half_invT n k hn hk.1
      rw [h1, Finset.sum_eq_single n]
      · simp
      · intro k _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot
    rw [Finset.sum_comm] at hsum
    have hmem : n ∈ Finset.Icc ((n + 1) / 2) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have herase : (Finset.Icc ((n + 1) / 2) n).erase n = Finset.Icc ((n + 1) / 2) (n - 1) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmem, herase] at hsum
    have hprev : ∑ j ∈ Finset.Icc ((n + 1) / 2) (n - 1), ∑ k ∈ Finset.Icc 1 n, invT j k =
        (((Finset.Icc ((n + 1) / 2) (n - 1)).card : ℕ) : ℤ) := by
      have h1 : ∀ j ∈ Finset.Icc ((n + 1) / 2) (n - 1), ∑ k ∈ Finset.Icc 1 n, invT j k = 1 := by
        intro j hj; rw [Finset.mem_Icc] at hj
        have hsub : ∑ k ∈ Finset.Icc 1 n, invT j k = ∑ k ∈ Finset.Icc 1 j, invT j k := by
          symm
          apply Finset.sum_subset
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro k hk hnot; rw [Finset.mem_Icc] at hk hnot
            exact invT_eq_zero_of_lt (by omega)
        rw [hsub]
        exact ih j (by omega) (by omega)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hprev, Nat.card_Icc] at hsum
    omega

private lemma prove_main :
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, tMat n k = 1) ∧
    ∃ T : ℕ → ℕ → ℤ,
      (∀ n k : ℕ, n < k → T n k = 0) ∧
      (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        ∑ j ∈ Finset.Icc 1 n, tMat n j * (T j k : ℚ) = if n = k then 1 else 0) ∧
      (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        ∑ j ∈ Finset.Icc 1 n, (T n j : ℚ) * tMat j k = if n = k then 1 else 0) ∧
      (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, T n k = 1) := by
  exact ⟨tMat_row_sum, invT, fun n k h => invT_eq_zero_of_lt h, tMat_mul_invT, invT_mul_tMat, invT_row_sum⟩

end OMA.P_oeis_a127793

theorem OMA.solution : type_of% @OMA.S_oeis_a127793.main :=
  OMA.P_oeis_a127793.prove_main
