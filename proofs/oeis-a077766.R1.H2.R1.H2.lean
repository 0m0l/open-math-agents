import OMAReductions.R_oeis_a077766_R1_H2_R1

/-!
# oeis-a077766.R1.H2.R1.H2

Between `n²` and `(n+1)²` there is no square, and for each exponent `k ≥ 3` there is at most one
`k`-th power (consecutive `k`-th powers above `n²` differ by more than `2n`). A non-prime `m` with
`Λ(m) ≠ 0` is a prime power `p^k` with `k ≥ 3`, so `Λ(m) = log p ≤ (2/3) log (n+1)`, and the
exponents are distinct and at most `log₂ ((n+1)²)`. Since `log 2 > 2/3`, the total stays below
`2 (log (n+1))²`.
-/

namespace OMA.A077766Proof

/-- Bernoulli-type lower bound `(p+1)^(k+1) ≥ p^(k+1) + (k+1) p^k`. -/
theorem succ_pow_ge (p k : ℕ) : p ^ (k + 1) + (k + 1) * p ^ k ≤ (p + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (p ^ (k + 1) + (k + 1) * p ^ k) * (p + 1)
        = p ^ (k + 1 + 1) + (k + 1 + 1) * p ^ (k + 1) + (k + 1) * p ^ k := by ring
    calc p ^ (k + 1 + 1) + (k + 1 + 1) * p ^ (k + 1)
        ≤ (p ^ (k + 1) + (k + 1) * p ^ k) * (p + 1) := by rw [e]; exact Nat.le_add_right _ _
      _ ≤ (p + 1) ^ (k + 1) * (p + 1) := Nat.mul_le_mul_right _ ih
      _ = (p + 1) ^ (k + 1 + 1) := (pow_succ _ _).symm

/-- Two `(j+1)`-th powers (`j ≥ 1`) strictly between `n²` and `(n+1)²` coincide. -/
theorem pow_unique {n p q j : ℕ} (hj : 1 ≤ j)
    (hp1 : n ^ 2 < p ^ (j + 1)) (hp2 : p ^ (j + 1) < (n + 1) ^ 2)
    (hq1 : n ^ 2 < q ^ (j + 1)) (hq2 : q ^ (j + 1) < (n + 1) ^ 2) : p = q := by
  have key : ∀ a b : ℕ, a < b → n ^ 2 < a ^ (j + 1) → b ^ (j + 1) < (n + 1) ^ 2 → False := by
    intro a b hab ha hb
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        rw [zero_pow (Nat.succ_ne_zero j)] at ha
        exact absurd ha (Nat.not_lt_zero _)
      · exact h
    have h1 : a ^ (j + 1) + (j + 1) * a ^ j ≤ b ^ (j + 1) :=
      le_trans (succ_pow_ge a j) (Nat.pow_le_pow_left hab _)
    have h2 : a ^ (j + 1) ≤ (a ^ j) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right ha0 (by omega)
    have h3 : n < a ^ j := by
      by_contra h
      push_neg at h
      have h' := Nat.pow_le_pow_left h 2
      exact absurd (lt_of_lt_of_le ha h2) (not_lt.mpr h')
    have h4 : 2 * (n + 1) ≤ (j + 1) * a ^ j := Nat.mul_le_mul (by omega) h3
    have h5 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [h5] at hb
    linarith
  rcases lt_trichotomy p q with h | h | h
  · exact (key p q h hp1 hq2).elim
  · exact h
  · exact (key q p h hq1 hp2).elim

/-- A non-prime prime power strictly between consecutive squares has exponent at least `3`. -/
theorem exp_ge_three {n p k : ℕ} (hp : p.Prime) (h1 : n ^ 2 < p ^ k) (h2 : p ^ k < (n + 1) ^ 2)
    (hnp : ¬ (p ^ k).Prime) (hpp : IsPrimePow (p ^ k)) : 3 ≤ k := by
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · rw [pow_zero] at hpp
      exact absurd hpp not_isPrimePow_one
    · rw [pow_one] at hnp
      exact absurd hp hnp
    · exfalso
      have a : n < p := by
        by_contra h
        push_neg at h
        exact absurd h1 (not_lt.mpr (Nat.pow_le_pow_left h 2))
      have b : p < n + 1 := by
        by_contra h
        push_neg at h
        exact absurd h2 (not_lt.mpr (Nat.pow_le_pow_left h 2))
      omega
  · exact hk

theorem general (n : ℕ) (hn : 500 < n) (S : Finset ℕ)
    (hS : ∀ m ∈ S, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ ¬ m.Prime) :
    ∑ m ∈ S, ArithmeticFunction.vonMangoldt m < 2 * (Real.log ((n : ℝ) + 1)) ^ 2 := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  -- the exponent bound `K`
  have hKL : ((Nat.log 2 ((n + 1) ^ 2) : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log ((n : ℝ) + 1) := by
    have h1 : 2 ^ Nat.log 2 ((n + 1) ^ 2) ≤ (n + 1) ^ 2 := Nat.pow_log_le_self 2 (by positivity)
    have h2 : (2 : ℝ) ^ Nat.log 2 ((n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hK23 : ((Nat.log 2 ((n + 1) ^ 2) : ℕ) : ℝ) * (2 / 3) < 2 * Real.log ((n : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 ((n + 1) ^ 2)) with h | h
    · rw [h]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · have hpos : (0 : ℝ) < ((Nat.log 2 ((n + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h
      have := mul_lt_mul_of_pos_left hl2 hpos
      linarith
  -- each surviving term is at most `(2/3) log (n+1)`
  have hterm : ∀ m ∈ S.filter IsPrimePow,
      ArithmeticFunction.vonMangoldt m ≤ (2 / 3) * Real.log ((n : ℝ) + 1) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    obtain ⟨h1, h2, hnp⟩ := hS m hm'.1
    have hpp := hm'.2
    rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
    have hpk : m.minFac ^ m.factorization m.minFac = m := hpp.minFac_pow_factorization_eq
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hk3 : 3 ≤ m.factorization m.minFac :=
      exp_ge_three hp (by rw [hpk]; exact h1) (by rw [hpk]; exact h2) (by rw [hpk]; exact hnp)
        (by rw [hpk]; exact hpp)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlogm : Real.log (m : ℝ) < 2 * Real.log ((n : ℝ) + 1) := by
      have hlt : (m : ℝ) < ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h2
      have h := Real.log_lt_log hm0 hlt
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have heq : Real.log (m : ℝ)
        = (m.factorization m.minFac : ℝ) * Real.log (m.minFac : ℝ) := by
      calc Real.log (m : ℝ)
          = Real.log ((m.minFac : ℝ) ^ m.factorization m.minFac) := by
            rw [← Nat.cast_pow, hpk]
        _ = (m.factorization m.minFac : ℝ) * Real.log (m.minFac : ℝ) := Real.log_pow _ _
    have hlogp : 0 ≤ Real.log (m.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hk3' : (3 : ℝ) ≤ (m.factorization m.minFac : ℝ) := by exact_mod_cast hk3
    nlinarith [mul_nonneg (sub_nonneg.mpr hk3') hlogp]
  -- the exponents are distinct and lie in `[3, K]`
  have hinj : Set.InjOn (fun m : ℕ => m.factorization m.minFac) ↑(S.filter IsPrimePow) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have hab' : a.factorization a.minFac = b.factorization b.minFac := hab
    obtain ⟨a1, a2, anp⟩ := hS a ha'.1
    obtain ⟨b1, b2, bnp⟩ := hS b hb'.1
    have hpa : a.minFac ^ a.factorization a.minFac = a := ha'.2.minFac_pow_factorization_eq
    have hpb : b.minFac ^ b.factorization b.minFac = b := hb'.2.minFac_pow_factorization_eq
    have hpa' : a.minFac.Prime := Nat.minFac_prime (by omega)
    have k3 : 3 ≤ a.factorization a.minFac :=
      exp_ge_three hpa' (by rw [hpa]; exact a1) (by rw [hpa]; exact a2) (by rw [hpa]; exact anp)
        (by rw [hpa]; exact ha'.2)
    obtain ⟨j, hj⟩ : ∃ j, a.factorization a.minFac = j + 1 :=
      ⟨a.factorization a.minFac - 1, by omega⟩
    have e : a.minFac = b.minFac := by
      apply pow_unique (n := n) (j := j) (by omega)
      · rw [← hj, hpa]; exact a1
      · rw [← hj, hpa]; exact a2
      · rw [← hj, hab', hpb]; exact b1
      · rw [← hj, hab', hpb]; exact b2
    calc a = a.minFac ^ a.factorization a.minFac := hpa.symm
      _ = b.minFac ^ b.factorization b.minFac := by rw [hab', e]
      _ = b := hpb
  have himg : (S.filter IsPrimePow).image (fun m : ℕ => m.factorization m.minFac)
      ⊆ Finset.Icc 3 (Nat.log 2 ((n + 1) ^ 2)) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨m, hm, rfl⟩ := hk
    have hm' := Finset.mem_filter.mp hm
    obtain ⟨h1, h2, hnp⟩ := hS m hm'.1
    have hpk : m.minFac ^ m.factorization m.minFac = m := hm'.2.minFac_pow_factorization_eq
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · exact exp_ge_three hp (by rw [hpk]; exact h1) (by rw [hpk]; exact h2)
        (by rw [hpk]; exact hnp) (by rw [hpk]; exact hm'.2)
    · apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ (m.factorization m.minFac)
          ≤ m.minFac ^ (m.factorization m.minFac) := Nat.pow_le_pow_left hp.two_le _
        _ = m := hpk
        _ ≤ (n + 1) ^ 2 := h2.le
  have hcard : (S.filter IsPrimePow).card ≤ Nat.log 2 ((n + 1) ^ 2) := by
    calc (S.filter IsPrimePow).card
        = ((S.filter IsPrimePow).image (fun m : ℕ => m.factorization m.minFac)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 3 (Nat.log 2 ((n + 1) ^ 2))).card := Finset.card_le_card himg
      _ = Nat.log 2 ((n + 1) ^ 2) + 1 - 3 := Nat.card_Icc _ _
      _ ≤ Nat.log 2 ((n + 1) ^ 2) := by omega
  -- assemble
  have hsum : ∑ m ∈ S, ArithmeticFunction.vonMangoldt m
      = ∑ m ∈ S.filter IsPrimePow, ArithmeticFunction.vonMangoldt m :=
    (Finset.sum_filter_of_ne (fun m _ hm =>
      not_not.mp (fun h => hm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)))).symm
  rw [hsum]
  have hle := Finset.sum_le_card_nsmul (S.filter IsPrimePow)
    (fun m => ArithmeticFunction.vonMangoldt m) ((2 / 3) * Real.log ((n : ℝ) + 1)) hterm
  rw [nsmul_eq_mul] at hle
  have hc : ((S.filter IsPrimePow).card : ℝ) ≤ ((Nat.log 2 ((n + 1) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hA := mul_le_mul_of_nonneg_right hc
    (by positivity : (0 : ℝ) ≤ (2 / 3) * Real.log ((n : ℝ) + 1))
  have hB := mul_lt_mul_of_pos_right hK23 hL0
  nlinarith

end OMA.A077766Proof

theorem OMA.solution : OMA.R_oeis_a077766_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a077766_R1_H2_R1.H2
  intro n hn
  exact OMA.A077766Proof.general n hn _ (fun m hm => by
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩)
