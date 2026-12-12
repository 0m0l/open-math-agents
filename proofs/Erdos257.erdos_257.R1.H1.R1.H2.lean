import OMAReductions.R_Erdos257_erdos_257_R1_H1_R1

/-! First moment of the weighted divisor counts. -/

open Finset

private def D (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ((Nat.divisors (j + 1)).card : ℝ)

private lemma divSub (j N : ℕ) (h : j < N) :
    Nat.divisors (j+1) ⊆ (Icc 1 N).filter (fun d => d ∣ j+1) := by
  intro d hd
  have e := (Nat.mem_divisors.mp hd).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (by omega) e).trans h⟩, e⟩

private lemma stepD (N : ℕ) : D (N+1) ≤ D N + N + 1 := by
  have h := card_le_card (divSub N (N+1) (by omega))
  have k := h.trans (card_filter_le _ _)
  simp only [Nat.card_Icc] at k
  have b : (Nat.divisors (N+1)).card ≤ N+1 := by omega
  unfold D
  rw [sum_range_succ, add_assoc]
  gcongr
  exact_mod_cast b

private lemma harmonicD (N : ℕ) : D N ≤ N * (1 + Real.log N) := by
  calc
    D N ≤ ∑ j ∈ range N, ∑ d ∈ Icc 1 N, if d ∣ j+1 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (card_le_card (divSub j N (mem_range.mp hj)))
    _ ≤ (N : ℝ) * (harmonic N : ℝ) := by
      rw [sum_comm, harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
      apply sum_le_sum
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples,
        Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv]
      exact Nat.cast_div_le
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)

private lemma tailD (K N : ℕ) :
    ∑ i ∈ range K, D (N+i) / 2^(i+1) ≤ D N + N + 2 := by
  induction K generalizing N with
  | zero =>
    simp only [range_zero, sum_empty]
    unfold D
    positivity
  | succ K ih =>
    rw [sum_range_succ', Nat.add_zero, pow_one]
    have e : (∑ i ∈ range K, D (N+(i+1)) / 2^(i+1+1)) =
        (∑ i ∈ range K, D (N+1+i) / 2^(i+1)) / 2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [show N+(i+1) = N+1+i by omega, pow_succ _ (i+1), div_div]
    rw [e]
    have h := ih (N+1)
    push_cast at h
    linarith [stepD N]

private lemma initialD (X : ℕ) (hx : 0 < X) :
    D (2*X) + ↑(2*X : ℕ) + 2 ≤ 8 * (X : ℝ) * (↑(Nat.log 2 X) + 1) := by
  have h := harmonicD (2*X)
  by_cases e : X = 1
  · subst X
    norm_num at h ⊢
    linarith [Real.log_two_lt_d9]
  have hk : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2 ≤ X by omega))
  have hk' : (1 : ℝ) ≤ Nat.log 2 X := by exact_mod_cast hk
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (X : ℝ) < 2 ^ (Nat.log 2 X + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hl := Real.log_le_log (by positivity) hp.le
  rw [Real.log_pow] at hl
  push_cast at hl h ⊢
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  have hb : Real.log 2 + Real.log X ≤ (Nat.log 2 X : ℝ) + 2 := by
    nlinarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) X)]

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R1_H1_R1.H2 := by
  intro A X L hx hl
  let f (n i : ℕ) : ℝ :=
    ((A ∩ ↑(Nat.divisors (n + L + i + 1))).ncard : ℝ) / 2 ^ (i+1)
  have pos (n i : ℕ) : 0 ≤ f n i := by unfold f; positivity
  have bound (i : ℕ) : ∑ n ∈ range X, f n i ≤ D (2*X+i) / 2^(i+1) := by
    unfold f
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    let g (j : ℕ) := ((Nat.divisors (j+1)).card : ℝ)
    calc
      _ ≤ ∑ n ∈ range X, g (L+i+n) := by
        apply sum_le_sum
        intro n _
        unfold g
        rw [show L+i+n = n+L+i by omega]
        apply Nat.cast_le.mpr
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard Set.inter_subset_right (Finset.finite_toSet _)
      _ ≤ ∑ j ∈ range (L+i+X), g j := by
        rw [sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg fun j _ => by unfold g; positivity)
      _ ≤ D (2*X+i) := sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega)) (fun j _ _ => by unfold g; positivity)
  have hs : Summable (fun i => ∑ n ∈ range X, f n i) :=
    summable_of_sum_range_le (fun i => sum_nonneg fun n _ => pos n i)
      (fun K => (sum_le_sum fun i _ => bound i).trans (tailD K (2*X)))
  have ht (n : ℕ) (hn : n ∈ range X) : Summable (f n) :=
    hs.of_nonneg_of_le (pos n) (fun i => single_le_sum (f := fun m => f m i)
      (fun m _ => pos m i) hn)
  change (∑ n ∈ range X, ∑' i, f n i) ≤ _
  rw [← Summable.tsum_finsetSum ht]
  exact hs.tsum_le_of_sum_range_le fun K =>
    ((sum_le_sum fun i _ => bound i).trans (tailD K (2*X))).trans (initialD X hx)
