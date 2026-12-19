import OMAStatements.S_mo_356587

open OMA.S_mo_356587

namespace OMA.P_mo_356587

/-! ### Section 1: Basic properties of wfExpect and discrete maximum principle -/

lemma wfExpect_add (N k : ℕ) (f g : ℕ → ℝ) :
    wfExpect N k (fun i => f i + g i) = wfExpect N k f + wfExpect N k g := by
  induction k generalizing f g with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect]
    have h : (fun (i : ℕ) => ((i : ℝ) / N) * (f i + g i) + (1 - (i : ℝ) / N) * (f (i + 1) + g (i + 1))) =
        (fun (i : ℕ) => (((i : ℝ) / N) * f i + (1 - (i : ℝ) / N) * f (i + 1)) +
                  (((i : ℝ) / N) * g i + (1 - (i : ℝ) / N) * g (i + 1))) := by
      ext i; ring
    rw [h, ih]

lemma wfExpect_const_mul (N k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    wfExpect N k (fun i => c * f i) = c * wfExpect N k f := by
  induction k generalizing f with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect]
    have h : (fun (i : ℕ) => ((i : ℝ) / N) * (c * f i) + (1 - (i : ℝ) / N) * (c * f (i + 1))) =
        (fun (i : ℕ) => c * (((i : ℝ) / N) * f i + (1 - (i : ℝ) / N) * f (i + 1))) := by
      ext i; ring
    rw [h, ih]

lemma wfExpect_sub (N k : ℕ) (f g : ℕ → ℝ) :
    wfExpect N k (fun i => f i - g i) = wfExpect N k f - wfExpect N k g := by
  have h : (fun i => f i - g i) = (fun i => f i + (-1 : ℝ) * g i) := by ext i; ring
  rw [h, wfExpect_add, wfExpect_const_mul]
  ring

lemma wfExpect_const (N k : ℕ) (c : ℝ) :
    wfExpect N k (fun _ => c) = c := by
  induction k with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect]
    have h : (fun i : ℕ => ((i : ℝ) / N) * c + (1 - (i : ℝ) / N) * c) = (fun _ => c) := by
      ext i; ring
    rw [h, ih]

lemma wfExpect_congr_le (N k : ℕ) (f g : ℕ → ℝ) (h : ∀ i, i ≤ k → f i = g i) :
    wfExpect N k f = wfExpect N k g := by
  induction k generalizing f g with
  | zero =>
    simp only [wfExpect]
    exact h 0 (le_refl 0)
  | succ k ih =>
    simp only [wfExpect]
    apply ih
    intro i hi
    rw [h i (Nat.le_succ_of_le hi), h (i + 1) (Nat.succ_le_succ hi)]

lemma wfExpect_congr_pos (N k : ℕ) (hk : 1 ≤ k) (f g : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ k → f i = g i) :
    wfExpect N k f = wfExpect N k g := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [wfExpect, Nat.cast_zero, zero_div, zero_mul, sub_zero, one_mul, zero_add]
      exact h 1 (le_refl 1) (le_refl 1)
    | succ k =>
      simp only [wfExpect]
      apply wfExpect_congr_pos N (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      intro i hi1 hik
      rw [h i hi1 (Nat.le_succ_of_le hik), h (i + 1) (by omega) (Nat.succ_le_succ hik)]

lemma wfExpect_mono_le (N k : ℕ) (hkN : k ≤ N) (f g : ℕ → ℝ) (h : ∀ i, i ≤ k → f i ≤ g i) :
    wfExpect N k f ≤ wfExpect N k g := by
  induction k generalizing f g with
  | zero =>
    simp only [wfExpect]
    exact h 0 (le_refl 0)
  | succ k ih =>
    simp only [wfExpect]
    apply ih (Nat.le_of_succ_le hkN)
    intro i hi
    have hNpos : (0 : ℝ) < N := by
      have : 0 < N := lt_of_lt_of_le (Nat.succ_pos k) hkN
      exact Nat.cast_pos.mpr this
    have hiN : (i : ℝ) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast (le_trans hi (Nat.le_of_succ_le hkN))
    have h0 : 0 ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg i) (le_of_lt hNpos)
    have h1 : 0 ≤ 1 - (i : ℝ) / N := sub_nonneg.mpr hiN
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h i (Nat.le_succ_of_le hi)) h0)
      (mul_le_mul_of_nonneg_left (h (i + 1) (Nat.succ_le_succ hi)) h1)

lemma wfExpect_mono_pos (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (f g : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ k → f i ≤ g i) :
    wfExpect N k f ≤ wfExpect N k g := by
  let f' : ℕ → ℝ := fun i => if 1 ≤ i then f i else 0
  let g' : ℕ → ℝ := fun i => if 1 ≤ i then g i else 0
  rw [wfExpect_congr_pos N k hk1 f f' (fun i hi1 _ => by simp [f', hi1])]
  rw [wfExpect_congr_pos N k hk1 g g' (fun i hi1 _ => by simp [g', hi1])]
  apply wfExpect_mono_le N k hkN
  intro i hi
  by_cases h1 : 1 ≤ i
  · simp [f', g', h1, h i h1 hi]
  · simp [f', g', h1]

lemma wfExpect_nonneg_pos (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (f : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ f i) :
    0 ≤ wfExpect N k f := by
  have h0 := wfExpect_mono_pos N k hk1 hkN (fun _ => 0) f h
  rwa [wfExpect_const] at h0

lemma wfExpect_abs_le (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (f : ℕ → ℝ) :
    |wfExpect N k f| ≤ wfExpect N k (fun i => |f i|) := by
  rw [abs_le]
  constructor
  · have h1 := wfExpect_mono_pos N k hk1 hkN (fun i => -|f i|) f (fun i _ _ => neg_abs_le (f i))
    have h2 : wfExpect N k (fun i => -|f i|) = -wfExpect N k (fun i => |f i|) := by
      have : (fun i => -|f i|) = (fun i => (-1 : ℝ) * |f i|) := by ext i; ring
      rw [this, wfExpect_const_mul]; ring
    linarith
  · exact wfExpect_mono_pos N k hk1 hkN f (fun i => |f i|) (fun i _ _ => le_abs_self (f i))

lemma wfExpect_eq_k (N k : ℕ) :
    wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) =
      ∏ j ∈ Finset.range k, (1 - (j : ℝ) / N) := by
  induction k with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect, Finset.prod_range_succ]
    have hcongr : wfExpect N k
        (fun i => ((i : ℝ) / N) * (if i = k + 1 then (1 : ℝ) else 0) +
                  (1 - (i : ℝ) / N) * (if i + 1 = k + 1 then 1 else 0)) =
        wfExpect N k (fun i => (1 - (k : ℝ) / N) * (if i = k then 1 else 0)) := by
      apply wfExpect_congr_le N k
      intro i hi
      have hne : i ≠ k + 1 := by omega
      simp only [hne, ite_false, mul_zero, zero_add]
      by_cases hik : i = k
      · subst hik; simp
      · have hne2 : i + 1 ≠ k + 1 := by omega
        simp [hik, hne2]
    rw [hcongr, wfExpect_const_mul, ih, mul_comm]

lemma self_prob_lt_one (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) < 1 := by
  rw [wfExpect_eq_k]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hle : ∏ j ∈ Finset.range k, (1 - (j : ℝ) / N) ≤ 1 - (1 : ℝ) / N := by
    have hmem : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ hmem]
    have h1nonneg : 0 ≤ 1 - (1 : ℝ) / N := by
      rw [sub_nonneg, div_le_one hNpos]
      exact_mod_cast (by omega : 1 ≤ N)
    have hprod_le : ∏ x ∈ (Finset.range k).erase 1, (1 - (x : ℝ) / N) ≤ 1 := by
      apply Finset.prod_le_one
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
        rw [sub_nonneg, div_le_one hNpos]
        exact_mod_cast (by omega : j ≤ N)
      · intro j _
        linarith [div_nonneg (Nat.cast_nonneg j) (le_of_lt hNpos)]
    nlinarith
  have hpos : (0 : ℝ) < 1 / N := div_pos one_pos hNpos
  linarith

noncomputable def L (N : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  wfExpect N k f - f k

lemma L_add (N : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    L N (fun i => f i + g i) k = L N f k + L N g k := by
  simp only [L, wfExpect_add]; ring

lemma L_sub (N : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    L N (fun i => f i - g i) k = L N f k - L N g k := by
  simp only [L, wfExpect_sub]; ring

lemma L_const_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    L N (fun i => c * f i) k = c * L N f k := by
  simp only [L, wfExpect_const_mul]; ring

lemma mrcaTime_one (N : ℕ) : mrcaTime N 1 = 0 := by
  rw [mrcaTime]; simp

lemma L_mrcaTime (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    L N (mrcaTime N) k = -1 := by
  simp only [L]
  have hp : 1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) ≠ 0 := by
    linarith [self_prob_lt_one N k hk2 hkN]
  have hdef : mrcaTime N k =
      (1 + wfExpect N k (fun i => if _ : i < k then mrcaTime N i else 0)) /
      (1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0)) := by
    conv_lhs => rw [mrcaTime]
    have hnot : ¬ k ≤ 1 := by omega
    simp [hnot]
  have hsplit : wfExpect N k (mrcaTime N) =
      wfExpect N k (fun i => if _ : i < k then mrcaTime N i else 0) +
      mrcaTime N k * wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by
    rw [← wfExpect_const_mul, ← wfExpect_add]
    apply wfExpect_congr_pos N k (by omega)
    intro i _ hik
    by_cases hlt : i < k
    · have hne : i ≠ k := by omega
      simp [hlt, hne]
    · have heq : i = k := by omega
      subst heq; simp
  rw [hsplit]
  have hmul : mrcaTime N k * (1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0)) =
      1 + wfExpect N k (fun i => if _ : i < k then mrcaTime N i else 0) := by
    rw [hdef, div_mul_cancel₀ _ hp]
  linarith

lemma le_of_L_nonneg (N : ℕ) (h : ℕ → ℝ) (h1 : h 1 ≤ 0)
    (hL : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ L N h k) :
    ∀ k, 1 ≤ k → k ≤ N → h k ≤ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hkN
    by_cases hk2 : 2 ≤ k
    · have hLk := hL k hk2 hkN
      simp only [L] at hLk
      have hsplit : wfExpect N k h =
          wfExpect N k (fun i => if i < k then h i else 0) +
          h k * wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by
        rw [← wfExpect_const_mul, ← wfExpect_add]
        apply wfExpect_congr_pos N k hk1
        intro i _ hik
        by_cases hlt : i < k
        · have hne : i ≠ k := by omega
          simp [hlt, hne]
        · have heq : i = k := by omega
          subst heq; simp
      have hlt_le : wfExpect N k (fun i => if i < k then h i else 0) ≤ 0 := by
        have hle := wfExpect_mono_pos N k hk1 hkN
          (fun i => if i < k then h i else 0) (fun _ => 0) (by
            intro i hi1 hik
            by_cases hlt : i < k
            · simp only [hlt, ite_true]
              exact ih i hlt hi1 (le_trans hik hkN)
            · simp [hlt])
        rwa [wfExpect_const] at hle
      have hp : 0 < 1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0) := by
        linarith [self_prob_lt_one N k hk2 hkN]
      have hprod : h k * (1 - wfExpect N k (fun i => if i = k then (1 : ℝ) else 0)) ≤ 0 := by
        linarith
      nlinarith
    · have heq : k = 1 := by omega
      subst heq; exact h1

/-! ### Section 2: Exact moments, variance, falling factorials, and Bonferroni bounds -/

lemma bonf_ge_one (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1t
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)]

lemma bonf_le_two (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (1 - t) ^ k ≤ 1 - (k : ℝ) * t + (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul : (1 - t) ^ k * (1 - t) ≤
        (1 - (k : ℝ) * t + (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2) * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1t
    have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => simp
      | succ k => push_cast; rw [add_sub_cancel_right]; positivity
    have hrem : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 3 := by positivity
    nlinarith

lemma wfExpect_sub_N (N k : ℕ) (hN : 1 ≤ N) :
    wfExpect N k (fun i => (N : ℝ) - i) = (N : ℝ) * (1 - 1 / (N : ℝ)) ^ k := by
  induction k with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect, pow_succ]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : (fun i : ℕ => ((i : ℝ) / N) * ((N : ℝ) - i) +
        (1 - (i : ℝ) / N) * ((N : ℝ) - (i + 1 : ℕ))) =
        (fun i : ℕ => (1 - 1 / (N : ℝ)) * ((N : ℝ) - i)) := by
      ext i
      push_cast
      field_simp [hN0]
      ring
    rw [hstep, wfExpect_const_mul, ih]
    ring

noncomputable def mu (N k : ℕ) : ℝ := wfExpect N k (fun i => (i : ℝ))

lemma mu_eq (N k : ℕ) (hN : 1 ≤ N) :
    mu N k = (N : ℝ) * (1 - (1 - 1 / (N : ℝ)) ^ k) := by
  have h : (fun i : ℕ => (i : ℝ)) = (fun i : ℕ => (N : ℝ) - ((N : ℝ) - i)) := by ext i; ring
  simp only [mu]
  rw [h, wfExpect_sub, wfExpect_const, wfExpect_sub_N N k hN]
  ring

lemma exp_neg_le_one_sub_half (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg hx0 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, inv_le_comm₀ hpos (by linarith)]
  rw [← one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - x / 2)]
  -- Need 1 ≤ exp x * (1 - x/2)
  have h2 : 1 ≤ (1 - x / 2) * (1 + x + x ^ 2 / 2) := by
    have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
    nlinarith
  have h3 : (1 - x / 2) * (1 + x + x ^ 2 / 2) ≤ (1 - x / 2) * Real.exp x :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

lemma mu_ge_half_k (N k : ℕ) (hN : 1 ≤ N) (hkN : k ≤ N) :
    (k : ℝ) / 2 ≤ mu N k := by
  rw [mu_eq N k hN]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / (N : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (N : ℝ)))
    linarith
  have h1nonneg : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]
    exact_mod_cast hN
  have hpow : (1 - 1 / (N : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) / N) := by
    calc (1 - 1 / (N : ℝ)) ^ k
        ≤ (Real.exp (-(1 / (N : ℝ)))) ^ k := pow_le_pow_left₀ h1nonneg h1 k
      _ = Real.exp (-(k : ℝ) / N) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hkn0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) (le_of_lt hNpos)
  have hkn1 : (k : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hkN
  have hexp : Real.exp (-(k : ℝ) / N) ≤ 1 - ((k : ℝ) / N) / 2 := by
    have := exp_neg_le_one_sub_half ((k : ℝ) / N) hkn0 hkn1
    rwa [← neg_div] at this
  have hsub : ((k : ℝ) / N) / 2 ≤ 1 - (1 - 1 / (N : ℝ)) ^ k := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hNpos)
  have hsimp : (N : ℝ) * (((k : ℝ) / N) / 2) = (k : ℝ) / 2 := by
    field_simp [ne_of_gt hNpos]
  linarith

lemma mu_le_k (N k : ℕ) (hkN : k ≤ N) : mu N k ≤ k := by
  simp only [mu]
  have h := wfExpect_mono_le N k hkN (fun i => (i : ℝ)) (fun _ => (k : ℝ))
    (fun i hi => Nat.cast_le.mpr hi)
  rwa [wfExpect_const] at h

lemma wfExpect_fall_N_two (N k : ℕ) (hN : 1 ≤ N) :
    wfExpect N k (fun i => ((N : ℝ) - i) * ((N : ℝ) - i - 1)) =
      (N : ℝ) * ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k := by
  induction k with
  | zero => simp [wfExpect]
  | succ k ih =>
    simp only [wfExpect, pow_succ]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : (fun i : ℕ => ((i : ℝ) / N) * (((N : ℝ) - i) * ((N : ℝ) - i - 1)) +
        (1 - (i : ℝ) / N) * (((N : ℝ) - (i + 1 : ℕ)) * ((N : ℝ) - (i + 1 : ℕ) - 1))) =
        (fun i : ℕ => (1 - 2 / (N : ℝ)) * (((N : ℝ) - i) * ((N : ℝ) - i - 1))) := by
      ext i
      push_cast
      field_simp [hN0]
      ring
    rw [hstep, wfExpect_const_mul, ih]
    ring

noncomputable def var (N k : ℕ) : ℝ :=
  wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 2)

lemma var_eq (N k : ℕ) (hN : 1 ≤ N) :
    var N k = (N : ℝ) * ((N : ℝ) - 1) * (1 - 2 / (N : ℝ)) ^ k +
      (N : ℝ) * (1 - 1 / (N : ℝ)) ^ k - (N : ℝ) ^ 2 * (1 - 1 / (N : ℝ)) ^ (2 * k) := by
  have h1 : (fun i : ℕ => ((i : ℝ) - mu N k) ^ 2) =
      (fun i : ℕ => (((N : ℝ) - i) * ((N : ℝ) - i - 1) + ((N : ℝ) - i)) +
        (-2 * ((N : ℝ) - mu N k)) * ((N : ℝ) - i) + ((N : ℝ) - mu N k) ^ 2) := by
    ext i; ring
  simp only [var]
  rw [h1, wfExpect_add, wfExpect_add, wfExpect_add, wfExpect_const_mul, wfExpect_const,
    wfExpect_fall_N_two N k hN, wfExpect_sub_N N k hN, mu_eq N k hN]
  have hpow : (1 - 1 / (N : ℝ)) ^ (2 * k) = ((1 - 1 / (N : ℝ)) ^ k) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  ring

lemma var_term1_hi (N k : ℕ) (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hsum_j : ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2) :
    ∑ j ∈ Finset.range k, (1 - 1 / (N : ℝ)) ^ j * (1 - 2 / (N : ℝ)) ^ (k - 1 - j) ≤
      (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have ht1 : 0 ≤ 1 / (N : ℝ) ∧ 1 / (N : ℝ) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one hNpos]; exact_mod_cast (by omega : 1 ≤ N)
  have ht2 : 0 ≤ 2 / (N : ℝ) ∧ 2 / (N : ℝ) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one hNpos]; exact_mod_cast hN
  have hb0 : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.mpr ht1.2
  have hstep : ∀ j ∈ Finset.range k,
      (1 - 1 / (N : ℝ)) ^ j * (1 - 2 / (N : ℝ)) ^ (k - 1 - j) ≤
        1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N + 4 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    intro j hj
    have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
    have hb_hi := bonf_le_two (1 / (N : ℝ)) ht1.1 ht1.2 j
    have ha_hi := bonf_le_two (2 / (N : ℝ)) ht2.1 ht2.2 (k - 1 - j)
    set α : ℝ := (j : ℝ) / N
    set β : ℝ := 2 * ((k - 1 - j : ℕ) : ℝ) / N
    have hα0 : 0 ≤ α := by positivity
    have hβ0 : 0 ≤ β := by positivity
    have hb_hi' : (1 - 1 / (N : ℝ)) ^ j ≤ 1 - α + α ^ 2 / 2 := by
      have hle : (j : ℝ) * ((j : ℝ) - 1) / 2 * (1 / (N : ℝ)) ^ 2 ≤ α ^ 2 / 2 := by
        simp only [α]
        have : (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hsq : (0 : ℝ) ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
        nlinarith [show α ^ 2 / 2 = (j : ℝ) ^ 2 / 2 * (1 / (N : ℝ)) ^ 2 by simp only [α]; ring]
      have hαeq : (j : ℝ) * (1 / (N : ℝ)) = α := by simp only [α]; ring
      linarith
    have ha_hi' : (1 - 2 / (N : ℝ)) ^ (k - 1 - j) ≤ 1 - β + β ^ 2 / 2 := by
      have hle : ((k - 1 - j : ℕ) : ℝ) * (((k - 1 - j : ℕ) : ℝ) - 1) / 2 * (2 / (N : ℝ)) ^ 2 ≤ β ^ 2 / 2 := by
        have : ((k - 1 - j : ℕ) : ℝ) * (((k - 1 - j : ℕ) : ℝ) - 1) ≤ ((k - 1 - j : ℕ) : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1 - j)]
        have hsq : (0 : ℝ) ≤ (2 / (N : ℝ)) ^ 2 := sq_nonneg _
        nlinarith [show β ^ 2 / 2 = ((k - 1 - j : ℕ) : ℝ) ^ 2 / 2 * (2 / (N : ℝ)) ^ 2 by simp only [β]; ring]
      have hβeq : ((k - 1 - j : ℕ) : ℝ) * (2 / (N : ℝ)) = β := by simp only [β]; ring
      linarith
    have hmul : (1 - 1 / (N : ℝ)) ^ j * (1 - 2 / (N : ℝ)) ^ (k - 1 - j) ≤
        (1 - α + α ^ 2 / 2) * (1 - β + β ^ 2 / 2) := by
      have h1pos : 0 ≤ 1 - β + β ^ 2 / 2 := by nlinarith [sq_nonneg (β - 1)]
      calc (1 - 1 / (N : ℝ)) ^ j * (1 - 2 / (N : ℝ)) ^ (k - 1 - j)
          ≤ (1 - 1 / (N : ℝ)) ^ j * (1 - β + β ^ 2 / 2) := mul_le_mul_of_nonneg_left ha_hi' (pow_nonneg hb0 j)
        _ ≤ (1 - α + α ^ 2 / 2) * (1 - β + β ^ 2 / 2) := mul_le_mul_of_nonneg_right hb_hi' h1pos
    have hcast_sub : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub hjk, Nat.cast_sub hk1, Nat.cast_one]
    have hsum_ab : α + β = (2 * ((k : ℝ) - 1) - (j : ℝ)) / N := by
      simp only [α, β, hcast_sub]; ring
    have hαβ_le : α + β ≤ 2 * (k : ℝ) / N := by
      rw [hsum_ab]
      apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hα1 : α ≤ 1 := by
      simp only [α]; rw [div_le_one hNpos]; exact_mod_cast (by omega : j ≤ N)
    have hβ2 : β ≤ 2 := by
      simp only [β]
      have : ((k - 1 - j : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : k - 1 - j ≤ N)
      have := div_le_div_of_nonneg_right (by linarith : 2 * ((k - 1 - j : ℕ) : ℝ) ≤ 2 * N) (le_of_lt hNpos)
      rwa [mul_div_cancel_right₀ _ hN0] at this
    have hpoly : (1 - α + α ^ 2 / 2) * (1 - β + β ^ 2 / 2) ≤ 1 - α - β + (α + β) ^ 2 := by
      have h1 : α ^ 2 * β ^ 2 / 4 ≤ α * β * (α + β) / 2 := by
        have hab2 : α * β ≤ 2 * (α + β) := by nlinarith
        have hmul2 := mul_le_mul_of_nonneg_left hab2 (mul_nonneg hα0 hβ0)
        linarith
      nlinarith [sq_nonneg α, sq_nonneg β, mul_nonneg hα0 hβ0]
    have hsq_le : (α + β) ^ 2 ≤ 4 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have h0 : 0 ≤ α + β := add_nonneg hα0 hβ0
      have := sq_le_sq' (by linarith) hαβ_le
      linarith [show (2 * (k : ℝ) / N) ^ 2 = 4 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 by ring]
    linarith
  have hsum := Finset.sum_le_sum hstep
  have heval : ∑ j ∈ Finset.range k,
      (1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N + 4 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) =
      (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
    have hsplit : ∀ j : ℕ, 1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N + 4 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 =
        (1 - 2 * ((k : ℝ) - 1) / N + 4 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) + (1 / (N : ℝ)) * (j : ℝ) := by
      intro j; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_j]
    field_simp [hN0]; ring
  linarith

lemma var_bounds (N k : ℕ) (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) * ((k : ℝ) - 1) / (2 * N) - 2 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ var N k ∧
    var N k ≤ (k : ℝ) * ((k : ℝ) - 1) / (2 * N) + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have ht1 : 0 ≤ 1 / (N : ℝ) ∧ 1 / (N : ℝ) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one hNpos]; exact_mod_cast (by omega : 1 ≤ N)
  have ht2 : 0 ≤ 2 / (N : ℝ) ∧ 2 / (N : ℝ) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one hNpos]; exact_mod_cast hN
  set a : ℝ := 1 - 2 / (N : ℝ)
  set b : ℝ := 1 - 1 / (N : ℝ)
  set c : ℝ := b ^ 2
  have ha0 : 0 ≤ a := sub_nonneg.mpr ht2.2
  have hb0 : 0 ≤ b := sub_nonneg.mpr ht1.2
  have hab : a ≤ b := by
    simp only [a, b]
    linarith [div_pos one_pos hNpos, show 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) by ring]
  have hac : a ≤ c := by
    simp only [a, b, c]
    have : 0 ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [show 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) by ring]
  have hc1 : c ≤ 1 := by
    simp only [c, b]
    have : b ≤ 1 := by linarith [ht1.1]
    nlinarith
  have hca : c - a = 1 / (N : ℝ) ^ 2 := by
    simp only [a, b, c]; field_simp [hN0]; ring
  have hba : b - a = 1 / (N : ℝ) := by
    simp only [a, b]; ring
  have hvar_rewrite : var N k =
      (N : ℝ) * (b ^ k - a ^ k) - (N : ℝ) ^ 2 * (c ^ k - a ^ k) := by
    rw [var_eq N k (by omega)]
    have hc_pow : c ^ k = b ^ (2 * k) := by simp only [c, ← pow_mul]
    rw [hc_pow]
    ring
  -- Term 2: N^2 * (c^k - a^k) = sum_{j < k} c^j * a^{k-1-j}
  have hterm2_eq : (N : ℝ) ^ 2 * (c ^ k - a ^ k) =
      ∑ j ∈ Finset.range k, c ^ j * a ^ (k - 1 - j) := by
    have hgeom := geom_sum₂_mul c a k
    have h1 : c ^ k - a ^ k = (1 / (N : ℝ) ^ 2) * ∑ j ∈ Finset.range k, c ^ j * a ^ (k - 1 - j) := by
      rw [← hca, mul_comm]; exact hgeom.symm
    rw [h1]; field_simp [hN0]
  have hterm2_lo : (k : ℝ) * a ^ (k - 1) ≤ (N : ℝ) ^ 2 * (c ^ k - a ^ k) := by
    rw [hterm2_eq]
    calc (k : ℝ) * a ^ (k - 1)
        = ∑ _j ∈ Finset.range k, a ^ (k - 1) := by simp
      _ ≤ ∑ j ∈ Finset.range k, c ^ j * a ^ (k - 1 - j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
          have hpow : a ^ j ≤ c ^ j := pow_le_pow_left₀ ha0 hac j
          calc a ^ (k - 1) = a ^ j * a ^ (k - 1 - j) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ c ^ j * a ^ (k - 1 - j) :=
                mul_le_mul_of_nonneg_right hpow (pow_nonneg ha0 _)
  have hterm2_hi : (N : ℝ) ^ 2 * (c ^ k - a ^ k) ≤ (k : ℝ) * c ^ (k - 1) := by
    rw [hterm2_eq]
    calc ∑ j ∈ Finset.range k, c ^ j * a ^ (k - 1 - j)
        ≤ ∑ _j ∈ Finset.range k, c ^ (k - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
          have hpow : a ^ (k - 1 - j) ≤ c ^ (k - 1 - j) := pow_le_pow_left₀ ha0 hac _
          calc c ^ j * a ^ (k - 1 - j) ≤ c ^ j * c ^ (k - 1 - j) :=
                mul_le_mul_of_nonneg_left hpow (pow_nonneg (le_trans ha0 hac) _)
            _ = c ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      _ = (k : ℝ) * c ^ (k - 1) := by simp
  -- Term 1: N * (b^k - a^k) = sum_{j < k} b^j * a^{k-1-j}
  have hterm1_eq : (N : ℝ) * (b ^ k - a ^ k) =
      ∑ j ∈ Finset.range k, b ^ j * a ^ (k - 1 - j) := by
    have hgeom := geom_sum₂_mul b a k
    have h1 : b ^ k - a ^ k = (1 / (N : ℝ)) * ∑ j ∈ Finset.range k, b ^ j * a ^ (k - 1 - j) := by
      rw [← hba, mul_comm]; exact hgeom.symm
    rw [h1]; field_simp [hN0]
  -- Sum of j over range k is k*(k-1)/2
  have hsum_j : ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat := Finset.sum_range_id k
    have hcast : (∑ j ∈ Finset.range k, (j : ℝ)) = ((k * (k - 1) / 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, hnat]
    rw [hcast]
    have heven : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
    have hdiv : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div heven (by norm_num)]
      norm_num
    rw [hdiv, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]
  -- Lower bound on Term 1
  have hterm1_lo : (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) ≤ (N : ℝ) * (b ^ k - a ^ k) := by
    rw [hterm1_eq]
    have hstep : ∀ j ∈ Finset.range k,
        1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N ≤ b ^ j * a ^ (k - 1 - j) := by
      intro j hj
      have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
      have hb_lo := bonf_ge_one (1 / (N : ℝ)) ht1.1 ht1.2 j
      have ha_lo := bonf_ge_one (2 / (N : ℝ)) ht2.1 ht2.2 (k - 1 - j)
      have h1 : 0 ≤ 1 - (j : ℝ) * (1 / (N : ℝ)) := by
        have : (j : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast (by omega : j ≤ N)
        linarith [show (j : ℝ) * (1 / (N : ℝ)) = (j : ℝ) / N by ring]
      have h2 : 0 ≤ a ^ (k - 1 - j) := pow_nonneg ha0 _
      have hmul : (1 - (j : ℝ) * (1 / (N : ℝ))) * (1 - ((k - 1 - j : ℕ) : ℝ) * (2 / (N : ℝ))) ≤
          b ^ j * a ^ (k - 1 - j) := by
        calc (1 - (j : ℝ) * (1 / (N : ℝ))) * (1 - ((k - 1 - j : ℕ) : ℝ) * (2 / (N : ℝ)))
            ≤ (1 - (j : ℝ) * (1 / (N : ℝ))) * a ^ (k - 1 - j) :=
              mul_le_mul_of_nonneg_left ha_lo h1
          _ ≤ b ^ j * a ^ (k - 1 - j) :=
              mul_le_mul_of_nonneg_right hb_lo h2
      have hcast_sub : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub hjk, Nat.cast_sub hk1, Nat.cast_one]
      rw [hcast_sub] at hmul
      have hprod_nonneg : 0 ≤ ((j : ℝ) * (1 / (N : ℝ))) * (((k : ℝ) - 1 - (j : ℝ)) * (2 / (N : ℝ))) := by
        have : (0 : ℝ) ≤ (k : ℝ) - 1 - (j : ℝ) := by
          rw [← hcast_sub]; exact Nat.cast_nonneg _
        positivity
      have hexp : 1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N +
          ((j : ℝ) * (1 / (N : ℝ))) * (((k : ℝ) - 1 - (j : ℝ)) * (2 / (N : ℝ))) =
          (1 - (j : ℝ) * (1 / (N : ℝ))) * (1 - ((k : ℝ) - 1 - (j : ℝ)) * (2 / (N : ℝ))) := by
        field_simp [hN0]; ring
      linarith
    have hsum := Finset.sum_le_sum hstep
    have heval : ∑ j ∈ Finset.range k, (1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N) =
        (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) := by
      have hsplit : ∀ j : ℕ, 1 - (2 * ((k : ℝ) - 1) - (j : ℝ)) / N =
          (1 - 2 * ((k : ℝ) - 1) / N) + (1 / (N : ℝ)) * (j : ℝ) := by
        intro j; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_j]
      field_simp [hN0]; ring
    linarith
  -- Upper bound on Term 1
  have hterm1_hi : (N : ℝ) * (b ^ k - a ^ k) ≤
      (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
    rw [hterm1_eq]
    exact var_term1_hi N k hN hk1 hkN hsum_j
  -- Bounds on k * a^(k-1) and k * c^(k-1)
  have ha_k : (k : ℝ) * (1 - 2 * ((k : ℝ) - 1) / N) ≤ (k : ℝ) * a ^ (k - 1) := by
    have h1 := bonf_ge_one (2 / (N : ℝ)) ht2.1 ht2.2 (k - 1)
    rw [Nat.cast_sub hk1, Nat.cast_one] at h1
    have h2 : 1 - 2 * ((k : ℝ) - 1) / N ≤ a ^ (k - 1) := by
      simpa only [a, show ((k : ℝ) - 1) * (2 / (N : ℝ)) = 2 * ((k : ℝ) - 1) / N by ring] using h1
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  have hc_k : (k : ℝ) * c ^ (k - 1) ≤
      (k : ℝ) * (1 - 2 * ((k : ℝ) - 1) / N + 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    have hpow : c ^ (k - 1) = b ^ (2 * (k - 1)) := by simp only [c, ← pow_mul]
    rw [hpow]
    have h1 := bonf_le_two (1 / (N : ℝ)) ht1.1 ht1.2 (2 * (k - 1))
    have hcast : ((2 * (k - 1) : ℕ) : ℝ) = 2 * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_ofNat]
    rw [hcast] at h1
    have h2 : 2 * ((k : ℝ) - 1) * (2 * ((k : ℝ) - 1) - 1) / 2 * (1 / (N : ℝ)) ^ 2 ≤
        2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 2 * ((k : ℝ) - 1) * (2 * ((k : ℝ) - 1) - 1) / 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      have hsq : (0 : ℝ) ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
      nlinarith [show 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 2 * (k : ℝ) ^ 2 * (1 / (N : ℝ)) ^ 2 by ring]
    have h3 : b ^ (2 * (k - 1)) ≤ 1 - 2 * ((k : ℝ) - 1) / N + 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have heq : 2 * ((k : ℝ) - 1) * (1 / (N : ℝ)) = 2 * ((k : ℝ) - 1) / N := by ring
      linarith
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  rw [hvar_rewrite]
  constructor
  · have hlo1 : (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
        (k : ℝ) * (1 - 2 * ((k : ℝ) - 1) / N + 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) =
        (k : ℝ) * ((k : ℝ) - 1) / (2 * N) - 2 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
      field_simp [hN0]; ring
    linarith
  · have hhi1 : (k : ℝ) - 3 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 -
        (k : ℝ) * (1 - 2 * ((k : ℝ) - 1) / N) =
        (k : ℝ) * ((k : ℝ) - 1) / (2 * N) + 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
      field_simp [hN0]; ring
    linarith

/-- Falling factorial x * (x - 1) * ... * (x - m + 1). -/
def fall (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => fall x m * (x - (m : ℝ))

lemma fall_add_one (x : ℝ) (m : ℕ) :
    fall (x + 1) (m + 1) = fall x (m + 1) + ((m + 1 : ℕ) : ℝ) * fall x m := by
  induction m with
  | zero => simp [fall]
  | succ m ih =>
    simp only [fall] at ih ⊢
    push_cast at ih ⊢
    rw [ih]
    ring

lemma fall_nat_nonneg (d m : ℕ) : 0 ≤ fall (d : ℝ) m := by
  induction m with
  | zero => simp [fall]
  | succ m ih =>
    simp only [fall]
    by_cases h : m ≤ d
    · exact mul_nonneg ih (sub_nonneg.mpr (Nat.cast_le.mpr h))
    · have hzero : fall (d : ℝ) m = 0 := by
        have hdm : d < m := by omega
        clear ih h
        induction m with
        | zero => omega
        | succ m ih2 =>
          simp only [fall]
          by_cases h' : d = m
          · subst h'; simp
          · rw [ih2 (by omega), zero_mul]
      rw [hzero, zero_mul]

lemma wfExpect_fall_step (N k m : ℕ) :
    wfExpect N (k + 1) (fun i => fall (((k + 1 : ℕ) : ℝ) - i) (m + 1)) =
      wfExpect N k (fun i => fall ((k : ℝ) - i) (m + 1)) +
      (((m + 1 : ℕ) : ℝ) / N) * wfExpect N k (fun i => (i : ℝ) * fall ((k : ℝ) - i) m) := by
  simp only [wfExpect]
  have hfn : (fun i : ℕ => ((i : ℝ) / N) * fall (((k + 1 : ℕ) : ℝ) - i) (m + 1) +
      (1 - (i : ℝ) / N) * fall (((k + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) (m + 1)) =
      (fun i : ℕ => fall ((k : ℝ) - i) (m + 1) +
        (((m + 1 : ℕ) : ℝ) / N) * ((i : ℝ) * fall ((k : ℝ) - i) m)) := by
    ext i
    have h1 : (((k + 1 : ℕ) : ℝ) - i) = ((k : ℝ) - i) + 1 := by push_cast; ring
    have h2 : (((k + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) = (k : ℝ) - i := by push_cast; ring
    rw [h1, h2, fall_add_one]
    ring
  rw [hfn, wfExpect_add, wfExpect_const_mul]

lemma wfExpect_fall_le (N k m : ℕ) (hN : 1 ≤ N) (hkN : k ≤ N) :
    wfExpect N k (fun i => fall ((k : ℝ) - i) m) ≤ ((k : ℝ) ^ 2 / (2 * N)) ^ m := by
  induction m generalizing k with
  | zero =>
    simp [fall, wfExpect_const]
  | succ m ihm =>
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    induction k with
    | zero =>
      simp only [wfExpect, Nat.cast_zero, sub_zero, fall]
      have h0 : fall (0 : ℝ) m * (0 - (m : ℝ)) = 0 := by
        cases m with
        | zero => simp [fall]
        | succ m =>
          have : fall (0 : ℝ) (m + 1) = 0 := by
            clear ihm
            induction m with
            | zero => simp [fall]
            | succ m ih => rw [fall, ih, zero_mul]
          rw [this, zero_mul]
      rw [h0]
      positivity
    | succ k ihk =>
      have hstep : wfExpect N k (fun i => (i : ℝ) * fall ((k : ℝ) - i) m) ≤
          (k : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m := by
        have h1 : wfExpect N k (fun i => (i : ℝ) * fall ((k : ℝ) - i) m) ≤
            wfExpect N k (fun i => (k : ℝ) * fall ((k : ℝ) - i) m) := by
          apply wfExpect_mono_le N k (Nat.le_of_succ_le hkN)
          intro i hi
          have hnn : 0 ≤ fall ((k : ℝ) - i) m := by
            have hsub : (k : ℝ) - i = ((k - i : ℕ) : ℝ) := (Nat.cast_sub hi).symm
            rw [hsub]; exact fall_nat_nonneg (k - i) m
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hnn
        rw [wfExpect_const_mul] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (ihm k (Nat.le_of_succ_le hkN)) (Nat.cast_nonneg k))
      have hrec : wfExpect N (k + 1) (fun i => fall (((k + 1 : ℕ) : ℝ) - i) (m + 1)) ≤
          wfExpect N k (fun i => fall ((k : ℝ) - i) (m + 1)) +
          (((m + 1 : ℕ) : ℝ) / N) * ((k : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m) := by
        rw [wfExpect_fall_step]
        linarith [mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / N)]
      have hterm : (((m + 1 : ℕ) : ℝ) / N) * ((k : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m) ≤
          (((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N)) ^ (m + 1) - ((k : ℝ) ^ 2 / (2 * N)) ^ (m + 1) := by
        have hpow_diff : ((2 * (m + 1) : ℕ) : ℝ) * (k : ℝ) ^ (2 * m + 1) ≤
            ((k + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) - (k : ℝ) ^ (2 * (m + 1)) := by
          have hbin := add_pow (k : ℝ) 1 (2 * (m + 1))
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast, hbin]
          simp only [one_pow, mul_one]
          have hsub : ({2 * m + 1, 2 * (m + 1)} : Finset ℕ) ⊆ Finset.range (2 * (m + 1) + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle : ∑ x ∈ ({2 * m + 1, 2 * (m + 1)} : Finset ℕ),
              (k : ℝ) ^ x * ((2 * (m + 1)).choose x : ℝ) ≤
              ∑ x ∈ Finset.range (2 * (m + 1) + 1),
              (k : ℝ) ^ x * ((2 * (m + 1)).choose x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          have hne : 2 * m + 1 ≠ 2 * (m + 1) := by omega
          rw [Finset.sum_pair hne] at hle
          have hch : (2 * (m + 1)).choose (2 * m + 1) = 2 * (m + 1) := by
            have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [this, Nat.choose_symm_add]; simp
          simp only [Nat.choose_self, Nat.cast_one, mul_one, hch] at hle
          linarith
        have hden : (0 : ℝ) < (2 * (N : ℝ)) ^ (m + 1) := by positivity
        have hdiv := div_le_div_of_nonneg_right hpow_diff (le_of_lt hden)
        have hlhs : ((2 * (m + 1) : ℕ) : ℝ) * (k : ℝ) ^ (2 * m + 1) / (2 * (N : ℝ)) ^ (m + 1) =
            (((m + 1 : ℕ) : ℝ) / N) * ((k : ℝ) * ((k : ℝ) ^ 2 / (2 * N)) ^ m) := by
          rw [div_pow, ← pow_mul, pow_succ (2 * (N : ℝ)) m, pow_succ (k : ℝ) (2 * m)]
          push_cast
          field_simp [ne_of_gt hNpos]
        have hrhs : (((k + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) - (k : ℝ) ^ (2 * (m + 1))) / (2 * (N : ℝ)) ^ (m + 1) =
            (((k + 1 : ℕ) : ℝ) ^ 2 / (2 * N)) ^ (m + 1) - ((k : ℝ) ^ 2 / (2 * N)) ^ (m + 1) := by
          rw [sub_div, div_pow, div_pow, ← pow_mul, ← pow_mul]
        linarith
      linarith [ihk (Nat.le_of_succ_le hkN)]

lemma E_d1_bounds (N k : ℕ) (hN : 1 ≤ N) (hkN : k ≤ N) :
    (k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) ≤
      wfExpect N k (fun i => (k : ℝ) - i) ∧
    wfExpect N k (fun i => (k : ℝ) - i) ≤
      (k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  -- Step 1: E[d_k] ≤ k*(k-1)/(2*N)
  have h_ub0 : ∀ j, j ≤ N → wfExpect N j (fun i => (j : ℝ) - i) ≤ (j : ℝ) * ((j : ℝ) - 1) / (2 * N) := by
    intro j hjN
    induction j with
    | zero => simp [wfExpect]
    | succ j ih =>
      have hstep := wfExpect_fall_step N j 0
      simp only [fall, Nat.cast_zero, sub_zero, one_mul, mul_one, zero_add, Nat.cast_one] at hstep
      rw [hstep]
      have hmu : wfExpect N j (fun i => (i : ℝ)) ≤ j := mu_le_k N j (Nat.le_of_succ_le hjN)
      have hmul : (1 / (N : ℝ)) * wfExpect N j (fun i => (i : ℝ)) ≤ (j : ℝ) / N := by
        have := mul_le_mul_of_nonneg_left hmu (by positivity : (0 : ℝ) ≤ 1 / N)
        linarith [show (1 / (N : ℝ)) * (j : ℝ) = (j : ℝ) / N by ring]
      have ih' := ih (Nat.le_of_succ_le hjN)
      have halg : (j : ℝ) * ((j : ℝ) - 1) / (2 * N) + (j : ℝ) / N =
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) / (2 * N) := by
        push_cast; field_simp [hN0]; ring
      linarith
  -- Step 2: E[d_k] ≥ k*(k-1)/(2*N) - k*(k-1)*(k-2)/(6*N^2)
  have h_lb : ∀ j, j ≤ N →
      (j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
      (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2) ≤
      wfExpect N j (fun i => (j : ℝ) - i) := by
    intro j hjN
    induction j with
    | zero => simp [wfExpect]
    | succ j ih =>
      have hstep := wfExpect_fall_step N j 0
      simp only [fall, Nat.cast_zero, sub_zero, one_mul, mul_one, zero_add, Nat.cast_one] at hstep
      rw [hstep]
      have hmu_eq : wfExpect N j (fun i => (i : ℝ)) =
          (j : ℝ) - wfExpect N j (fun i => (j : ℝ) - i) := by
        have : (fun i : ℕ => (j : ℝ) - i) = (fun i : ℕ => (j : ℝ) - (i : ℝ)) := rfl
        rw [this, wfExpect_sub, wfExpect_const]; ring
      have hmu_ge : (j : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / (2 * N) ≤
          wfExpect N j (fun i => (i : ℝ)) := by
        linarith [h_ub0 j (Nat.le_of_succ_le hjN)]
      have hmul : (1 / (N : ℝ)) * ((j : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / (2 * N)) ≤
          (1 / (N : ℝ)) * wfExpect N j (fun i => (i : ℝ)) :=
        mul_le_mul_of_nonneg_left hmu_ge (by positivity)
      have ih' := ih (Nat.le_of_succ_le hjN)
      have halg : (j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
          (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
          (1 / (N : ℝ)) * ((j : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / (2 * N)) =
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) / (2 * N) -
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2) / (6 * (N : ℝ) ^ 2) := by
        push_cast; field_simp [hN0]; ring
      linarith
  -- Step 3: E[d_k] ≤ k*(k-1)/(2*N) - k*(k-1)*(k-2)/(6*N^2) + k*(k-1)*(k-2)*(k-3)/(24*N^3)
  have h_ub : ∀ j, j ≤ N →
      wfExpect N j (fun i => (j : ℝ) - i) ≤
      (j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
      (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
      (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) * ((j : ℝ) - 3) / (24 * (N : ℝ) ^ 3) := by
    intro j hjN
    induction j with
    | zero => simp [wfExpect]
    | succ j ih =>
      have hstep := wfExpect_fall_step N j 0
      simp only [fall, Nat.cast_zero, sub_zero, one_mul, mul_one, zero_add, Nat.cast_one] at hstep
      rw [hstep]
      have hmu_eq : wfExpect N j (fun i => (i : ℝ)) =
          (j : ℝ) - wfExpect N j (fun i => (j : ℝ) - i) := by
        rw [wfExpect_sub, wfExpect_const]; ring
      have hmu_le : wfExpect N j (fun i => (i : ℝ)) ≤
          (j : ℝ) - ((j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
            (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) := by
        linarith [h_lb j (Nat.le_of_succ_le hjN)]
      have hmul : (1 / (N : ℝ)) * wfExpect N j (fun i => (i : ℝ)) ≤
          (1 / (N : ℝ)) * ((j : ℝ) - ((j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
            (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hmu_le (by positivity)
      have ih' := ih (Nat.le_of_succ_le hjN)
      have halg : (j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
          (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
          (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) * ((j : ℝ) - 3) / (24 * (N : ℝ) ^ 3) +
          (1 / (N : ℝ)) * ((j : ℝ) - ((j : ℝ) * ((j : ℝ) - 1) / (2 * N) -
            (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) / (6 * (N : ℝ) ^ 2))) =
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) / (2 * N) -
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2) * (((j + 1 : ℕ) : ℝ) - 3) / (24 * (N : ℝ) ^ 3) := by
        push_cast; field_simp [hN0]; ring
      linarith
  exact ⟨h_lb k hkN, h_ub k hkN⟩

lemma E_d2_bounds (N k : ℕ) (hN : 1 ≤ N) (hkN : k ≤ N) :
    (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (3 * (k : ℝ) - 5) / (12 * (N : ℝ) ^ 2) -
      (k : ℝ) ^ 5 / (N : ℝ) ^ 3 ≤
      wfExpect N k (fun i => fall ((k : ℝ) - i) 2) ∧
    wfExpect N k (fun i => fall ((k : ℝ) - i) 2) ≤
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (3 * (k : ℝ) - 5) / (12 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  induction k with
  | zero => simp [wfExpect, fall]
  | succ k ih =>
    have hstep := wfExpect_fall_step N k 1
    have hrewrite : wfExpect N k (fun i => (i : ℝ) * fall ((k : ℝ) - i) 1) =
        ((k : ℝ) - 1) * wfExpect N k (fun i => (k : ℝ) - i) -
        wfExpect N k (fun i => fall ((k : ℝ) - i) 2) := by
      have hfn : (fun i : ℕ => (i : ℝ) * fall ((k : ℝ) - i) 1) =
          (fun i : ℕ => ((k : ℝ) - 1) * ((k : ℝ) - i) - fall ((k : ℝ) - i) 2) := by
        ext i; simp [fall]; ring
      rw [hfn, wfExpect_sub, wfExpect_const_mul]
    rw [hstep, hrewrite]
    have hd1 := E_d1_bounds N k hN (Nat.le_of_succ_le hkN)
    have hd2_le := wfExpect_fall_le N k 2 hN (Nat.le_of_succ_le hkN)
    have hd2_nn : 0 ≤ wfExpect N k (fun i => fall ((k : ℝ) - i) 2) := by
      have h := wfExpect_mono_le N k (Nat.le_of_succ_le hkN) (fun _ => 0)
        (fun i => fall ((k : ℝ) - i) 2) (fun i hi => by
          have hsub : (k : ℝ) - i = ((k - i : ℕ) : ℝ) := (Nat.cast_sub hi).symm
          rw [hsub]; exact fall_nat_nonneg (k - i) 2)
      rwa [wfExpect_const] at h
    have hd1_le0 : wfExpect N k (fun i => (k : ℝ) - i) ≤ (k : ℝ) * ((k : ℝ) - 1) / (2 * N) := by
      have h3 : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3) ≤
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) := by
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k =>
            cases k with
            | zero => simp
            | succ k =>
              have hkN' : ((k + 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_succ_le hkN)
              have hnn : 0 ≤ ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2) := by
                have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                have h1 : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) - 1 := by push_cast; linarith
                have h2 : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) - 2 := by push_cast; linarith
                positivity
              have hle : (((k + 3 : ℕ) : ℝ) - 3) / (4 * N) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              have := mul_le_mul_of_nonneg_left hle (div_nonneg hnn (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ) ^ 2))
              linarith [show ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2) /
                (6 * (N : ℝ) ^ 2) * ((((k + 3 : ℕ) : ℝ) - 3) / (4 * N)) =
                ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 1 + 2 : ℕ) : ℝ) - 2) *
                (((k + 3 : ℕ) : ℝ) - 3) / (24 * (N : ℝ) ^ 3) by push_cast; ring]
      linarith [hd1.2]
    have ih' := ih (Nat.le_of_succ_le hkN)
    have halg : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (3 * (k : ℝ) - 5) / (12 * (N : ℝ) ^ 2) +
        (2 / (N : ℝ)) * (((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) / (2 * N))) =
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) *
        (3 * ((k + 1 : ℕ) : ℝ) - 5) / (12 * (N : ℝ) ^ 2) := by
      push_cast; field_simp [hN0]; ring
    constructor
    · -- Lower bound
      have hterm_lo : ((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) -
          ((k : ℝ) ^ 2 / (2 * N)) ^ 2 ≤
          ((k : ℝ) - 1) * wfExpect N k (fun i => (k : ℝ) - i) -
          wfExpect N k (fun i => fall ((k : ℝ) - i) 2) := by
        cases k with
        | zero => simp [wfExpect, fall]
        | succ k =>
          have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith [mul_le_mul_of_nonneg_left hd1.1 hk1]
      have hmul := mul_le_mul_of_nonneg_left hterm_lo (by positivity : (0 : ℝ) ≤ (((1 + 1 : ℕ) : ℝ) / N))
      have hcast2 : (((1 + 1 : ℕ) : ℝ) / N) = 2 / (N : ℝ) := by norm_num
      rw [hcast2] at hmul ⊢
      have herr : (2 / (N : ℝ)) * (((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) +
          ((k : ℝ) ^ 2 / (2 * N)) ^ 2) ≤ ((k + 1 : ℕ) : ℝ) ^ 5 / (N : ℝ) ^ 3 - (k : ℝ) ^ 5 / (N : ℝ) ^ 3 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hpoly : (k : ℝ) * ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 2) / 3 + (k : ℝ) ^ 4 / 2 ≤
            ((k + 1 : ℕ) : ℝ) ^ 5 - (k : ℝ) ^ 5 := by
          cases k with
          | zero => norm_num
          | succ k =>
            have hdiff : ((k + 1 + 1 : ℕ) : ℝ) ^ 5 - ((k + 1 : ℕ) : ℝ) ^ 5 -
                (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ^ 2 * (((k + 1 : ℕ) : ℝ) - 2) / 3 +
                  ((k + 1 : ℕ) : ℝ) ^ 4 / 2) =
                25 / 6 * (k : ℝ) ^ 4 + 28 * (k : ℝ) ^ 3 + 202 / 3 * (k : ℝ) ^ 2 + 73 * (k : ℝ) + 61 / 2 := by
              push_cast; ring
            have hpos : 0 ≤ 25 / 6 * (k : ℝ) ^ 4 + 28 * (k : ℝ) ^ 3 + 202 / 3 * (k : ℝ) ^ 2 + 73 * (k : ℝ) + 61 / 2 := by
              positivity
            linarith
        have hdiv := div_le_div_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)
        have hrew1 : ((k : ℝ) * ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 2) / 3 + (k : ℝ) ^ 4 / 2) / (N : ℝ) ^ 3 =
            (2 / (N : ℝ)) * (((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) +
            ((k : ℝ) ^ 2 / (2 * N)) ^ 2) := by
          field_simp [hN0]; ring
        rw [hrew1, sub_div] at hdiv
        exact hdiv
      linarith [ih'.1]
    · -- Upper bound
      have hterm_hi : ((k : ℝ) - 1) * wfExpect N k (fun i => (k : ℝ) - i) -
          wfExpect N k (fun i => fall ((k : ℝ) - i) 2) ≤
          ((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) / (2 * N)) := by
        cases k with
        | zero => simp [wfExpect, fall]
        | succ k =>
          have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith [mul_le_mul_of_nonneg_left hd1_le0 hk1]
      have hcast2 : (((1 + 1 : ℕ) : ℝ) / N) = 2 / (N : ℝ) := by norm_num
      rw [hcast2]
      have hmul := mul_le_mul_of_nonneg_left hterm_hi (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))
      linarith [ih'.2]

/-! ### Section 3: Sub-Gaussian MGF bound and concentration -/

lemma exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, div_one, Nat.cast_ofNat] at h
  have habs := (abs_le.mp h).2
  norm_num at habs
  nlinarith [sq_nonneg x]

lemma bernoulli_mgf_le (p l : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : |l| ≤ 1) :
    p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-l * p) ≤ Real.exp (l ^ 2 * p) := by
  have h1 : |l * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
    nlinarith [abs_nonneg l]
  have h2 : |-l * p| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg l]
  have he1 := exp_le_quad (l * (1 - p)) h1
  have he2 := exp_le_quad (-l * p) h2
  have hsum : p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-l * p) ≤
      p * (1 + l * (1 - p) + (l * (1 - p)) ^ 2) + (1 - p) * (1 + (-l * p) + (-l * p) ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left he1 hp0)
      (mul_le_mul_of_nonneg_left he2 (sub_nonneg.mpr hp1))
  have halg : p * (1 + l * (1 - p) + (l * (1 - p)) ^ 2) +
      (1 - p) * (1 + (-l * p) + (-l * p) ^ 2) = 1 + l ^ 2 * p * (1 - p) := by ring
  have hle : 1 + l ^ 2 * p * (1 - p) ≤ 1 + l ^ 2 * p := by
    nlinarith [sq_nonneg l, sq_nonneg p]
  have hexp : 1 + l ^ 2 * p ≤ Real.exp (l ^ 2 * p) := by
    linarith [Real.add_one_le_exp (l ^ 2 * p)]
  linarith

lemma wfExpect_mgf_le (N k : ℕ) (hN : 1 ≤ N) (hkN : k ≤ N) (l : ℝ) (hl : |l| ≤ 1) :
    wfExpect N k (fun i => Real.exp (l * (mu N k - i))) ≤
      Real.exp (l ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  induction k generalizing l with
  | zero =>
    simp [wfExpect, mu]
  | succ k ih =>
    have hmu_step : mu N (k + 1) = (1 - 1 / (N : ℝ)) * mu N k + 1 := by
      rw [mu_eq N (k + 1) hN, mu_eq N k hN, pow_succ]
      field_simp [hN0]; ring
    simp only [wfExpect]
    set l' : ℝ := l * (1 - 1 / (N : ℝ))
    have h1N0 : 0 ≤ 1 - 1 / (N : ℝ) := by
      rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast hN
    have h1N1 : 1 - 1 / (N : ℝ) ≤ 1 := by linarith [div_pos one_pos hNpos]
    have hl' : |l'| ≤ 1 := by
      simp only [l', abs_mul, abs_of_nonneg h1N0]
      nlinarith [abs_nonneg l]
    have hpt : ∀ i, i ≤ k →
        ((i : ℝ) / N) * Real.exp (l * (mu N (k + 1) - i)) +
        (1 - (i : ℝ) / N) * Real.exp (l * (mu N (k + 1) - (i + 1 : ℕ))) ≤
        Real.exp (l ^ 2 * (k : ℝ) / N) * Real.exp (l' * (mu N k - i)) := by
      intro i hi
      have harg1 : l * (mu N (k + 1) - i) = l' * (mu N k - i) + l * (1 - (i : ℝ) / N) := by
        rw [hmu_step]; simp only [l']; ring
      have harg2 : l * (mu N (k + 1) - (i + 1 : ℕ)) = l' * (mu N k - i) + (-l * ((i : ℝ) / N)) := by
        rw [hmu_step]; simp only [l']; push_cast; ring
      rw [harg1, harg2, Real.exp_add, Real.exp_add]
      have hfac : ((i : ℝ) / N) * (Real.exp (l' * (mu N k - i)) * Real.exp (l * (1 - (i : ℝ) / N))) +
          (1 - (i : ℝ) / N) * (Real.exp (l' * (mu N k - i)) * Real.exp (-l * ((i : ℝ) / N))) =
          (((i : ℝ) / N) * Real.exp (l * (1 - (i : ℝ) / N)) +
           (1 - (i : ℝ) / N) * Real.exp (-l * ((i : ℝ) / N))) * Real.exp (l' * (mu N k - i)) := by
        ring
      rw [hfac]
      have hp0 : 0 ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg i) (le_of_lt hNpos)
      have hp1 : (i : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast (le_trans hi (Nat.le_of_succ_le hkN))
      have hb := bernoulli_mgf_le ((i : ℝ) / N) l hp0 hp1 hl
      have hmono : Real.exp (l ^ 2 * ((i : ℝ) / N)) ≤ Real.exp (l ^ 2 * (k : ℝ) / N) := by
        apply Real.exp_le_exp.mpr
        have hik : (i : ℝ) ≤ k := Nat.cast_le.mpr hi
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hik (le_of_lt hNpos)) (sq_nonneg l)
        linarith [show l ^ 2 * ((k : ℝ) / N) = l ^ 2 * (k : ℝ) / N by ring]
      exact mul_le_mul_of_nonneg_right (le_trans hb hmono) (le_of_lt (Real.exp_pos _))
    have hstep := wfExpect_mono_le N k (Nat.le_of_succ_le hkN) _ _ hpt
    rw [wfExpect_const_mul] at hstep
    have hih := ih (Nat.le_of_succ_le hkN) l' hl'
    have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt (Real.exp_pos (l ^ 2 * (k : ℝ) / N)))
    have hl'2 : l' ^ 2 ≤ l ^ 2 := by
      simp only [l', mul_pow]
      have hsq : (1 - 1 / (N : ℝ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg l]
    have hprod : Real.exp (l ^ 2 * (k : ℝ) / N) * Real.exp (l' ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N)) ≤
        Real.exp (l ^ 2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * N)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / (2 * N) := by
        cases k with
        | zero => simp
        | succ k => push_cast; rw [add_sub_cancel_right]; positivity
      have hle1 : l' ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) ≤
          l ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) := by
        have := mul_le_mul_of_nonneg_right hl'2 hkk
        linarith [show l' ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / (2 * N)) =
            l' ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) by ring,
          show l ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / (2 * N)) =
            l ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) by ring]
      have halg : l ^ 2 * (k : ℝ) / N + l ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) =
          l ^ 2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * N) := by
        push_cast; field_simp [hN0]; ring
      linarith
    exact le_trans hstep (le_trans hmul hprod)

lemma tail_prob_le (N k : ℕ) (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    wfExpect N k (fun i => if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-(k : ℝ) / 32) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      (if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-(mu N k / 8)) * Real.exp ((1 / 4 : ℝ) * (mu N k - i)) := by
    intro i _ _
    by_cases h : (i : ℝ) ≤ mu N k / 2
    · simp only [h, ite_true]
      rw [← Real.exp_add]
      have harg : 0 ≤ -(mu N k / 8) + (1 / 4 : ℝ) * (mu N k - i) := by linarith
      exact Real.one_le_exp harg
    · simp only [h, ite_false]
      positivity
  have h1 := wfExpect_mono_pos N k hk1 hkN _ _ hpt
  rw [wfExpect_const_mul] at h1
  have hmgf := wfExpect_mgf_le N k hN hkN (1 / 4) (by norm_num)
  have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _)))
  rw [← Real.exp_add] at h2
  apply le_trans h2
  apply Real.exp_le_exp.mpr
  have hmu := mu_ge_half_k N k hN hkN
  have hkn : (k : ℝ) * ((k : ℝ) - 1) / N ≤ k := by
    have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
    have : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) * N := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_iff₀ hNpos]; linarith
  have h16 : (1 / 4 : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) =
      (1 / 32 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) / N) := by ring
  linarith

lemma third_central_moment_le (N k : ℕ) (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hbig : (N : ℝ) < (k : ℝ) ^ 2) :
    wfExpect N k (fun i => |(i : ℝ) - mu N k| ^ 3) ≤
      24 * (k : ℝ) ^ 3 / ((N : ℝ) * Real.sqrt N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set l : ℝ := Real.sqrt N / k
  have hlpos : 0 < l := div_pos hsqpos hkpos
  have hl1 : l ≤ 1 := by
    simp only [l, div_le_one hkpos]
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (le_of_lt hNpos)
    nlinarith [sq_nonneg (Real.sqrt N - k)]
  have hl_abs : |l| ≤ 1 := by rw [abs_of_pos hlpos]; exact hl1
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      |(i : ℝ) - mu N k| ^ 3 ≤
      (6 / l ^ 3) * (Real.exp (l * (mu N k - i)) + Real.exp (-l * (mu N k - i))) := by
    intro i _ _
    set z : ℝ := l * |mu N k - i|
    have hz0 : 0 ≤ z := by positivity
    have hexp_z : z ^ 3 / 6 ≤ Real.exp z := by
      have h := Real.sum_le_exp_of_nonneg hz0 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have h0 : 0 ≤ 1 + z + z ^ 2 / 2 := by positivity
      linarith
    have hmax : Real.exp z ≤ Real.exp (l * (mu N k - i)) + Real.exp (-l * (mu N k - i)) := by
      by_cases hsign : 0 ≤ mu N k - i
      · simp only [z, abs_of_nonneg hsign]
        linarith [Real.exp_pos (-l * (mu N k - i))]
      · simp only [z, abs_of_neg (lt_of_not_ge hsign)]
        have : l * -(mu N k - i) = -l * (mu N k - i) := by ring
        rw [this]
        linarith [Real.exp_pos (l * (mu N k - i))]
    have hz3 : z ^ 3 = l ^ 3 * |(i : ℝ) - mu N k| ^ 3 := by
      simp only [z, mul_pow, abs_sub_comm]
    have hle : l ^ 3 * |(i : ℝ) - mu N k| ^ 3 ≤
        6 * (Real.exp (l * (mu N k - i)) + Real.exp (-l * (mu N k - i))) := by
      linarith
    have hl3pos : 0 < l ^ 3 := pow_pos hlpos 3
    calc |(i : ℝ) - mu N k| ^ 3
        = (1 / l ^ 3) * (l ^ 3 * |(i : ℝ) - mu N k| ^ 3) := by field_simp [ne_of_gt hl3pos]
      _ ≤ (1 / l ^ 3) * (6 * (Real.exp (l * (mu N k - i)) + Real.exp (-l * (mu N k - i)))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (6 / l ^ 3) * (Real.exp (l * (mu N k - i)) + Real.exp (-l * (mu N k - i))) := by ring
  have h1 := wfExpect_mono_pos N k hk1 hkN _ _ hpt
  rw [wfExpect_const_mul, wfExpect_add] at h1
  have hmgf1 := wfExpect_mgf_le N k hN hkN l hl_abs
  have hmgf2 := wfExpect_mgf_le N k hN hkN (-l) (by rwa [abs_neg])
  have hl2 : l ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) ≤ 1 / 2 := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (le_of_lt hNpos)
    have hl2eq : l ^ 2 = (N : ℝ) / (k : ℝ) ^ 2 := by simp only [l, div_pow, hsq]
    rw [hl2eq]
    have : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hrew : (N : ℝ) / (k : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N) =
        ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (k : ℝ) ^ 2) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hkpos]
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := exp_le_quad (1 / 2 : ℝ) (by norm_num)
    linarith
  have hmgf_bound : Real.exp (l ^ 2 * (k : ℝ) * ((k : ℝ) - 1) / (2 * N)) ≤ 2 :=
    le_trans (Real.exp_le_exp.mpr hl2) hexp_half
  have hmgf2' : wfExpect N k (fun i => Real.exp (-l * (mu N k - i))) ≤ 2 := by
    have : (-l) ^ 2 = l ^ 2 := neg_sq l
    rw [this] at hmgf2
    exact le_trans hmgf2 hmgf_bound
  have hmgf1' : wfExpect N k (fun i => Real.exp (l * (mu N k - i))) ≤ 2 :=
    le_trans hmgf1 hmgf_bound
  have hfinal : wfExpect N k (fun i => |(i : ℝ) - mu N k| ^ 3) ≤ (6 / l ^ 3) * 4 := by
    have := mul_le_mul_of_nonneg_left (add_le_add hmgf1' hmgf2') (by positivity : (0 : ℝ) ≤ 6 / l ^ 3)
    linarith
  have hsimp : (6 / l ^ 3) * 4 = 24 * (k : ℝ) ^ 3 / ((N : ℝ) * Real.sqrt N) := by
    have hsq : Real.sqrt N ^ 3 = (N : ℝ) * Real.sqrt N := by
      rw [pow_succ, Real.sq_sqrt (le_of_lt hNpos)]
    simp only [l, div_pow, hsq]
    field_simp [ne_of_gt hNpos, ne_of_gt hsqpos]
    ring
  linarith

/-! ### Section 4: Generator bound for fN -/

noncomputable def fN (N k : ℕ) : ℝ :=
  if k = 0 then 0 else 2 * (N : ℝ) * (1 - 1 / (k : ℝ)) - Real.log k / 3

lemma fN_one (N : ℕ) : fN N 1 = 0 := by
  simp [fN]

lemma fN_sub (N i k : ℕ) (hi : 1 ≤ i) (hk : 1 ≤ k) :
    fN N i - fN N k =
      -2 * (N : ℝ) * (1 / (i : ℝ) - 1 / (k : ℝ)) - Real.log ((i : ℝ) / (k : ℝ)) / 3 := by
  have hi0 : i ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  simp only [fN, hi0, hk0, ite_false]
  rw [Real.log_div (Nat.cast_ne_zero.mpr hi0) (Nat.cast_ne_zero.mpr hk0)]
  ring

lemma L_fN_eq (N k : ℕ) (hk1 : 1 ≤ k) :
    L N (fN N) k =
      -2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) -
      wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) / 3 := by
  simp only [L]
  have h1 : wfExpect N k (fN N) - fN N k = wfExpect N k (fun i => fN N i - fN N k) := by
    rw [wfExpect_sub, wfExpect_const]
  rw [h1]
  have h2 := wfExpect_congr_pos N k hk1 (fun i => fN N i - fN N k)
    (fun i => (-2 * (N : ℝ)) * (1 / (i : ℝ) - 1 / (k : ℝ)) -
      (1 / 3 : ℝ) * Real.log ((i : ℝ) / (k : ℝ)))
    (fun i hi1 _ => by rw [fN_sub N i k hi1 hk1]; ring)
  rw [h2, wfExpect_sub, wfExpect_const_mul, wfExpect_const_mul]
  ring

lemma exp_tail_poly4 (k : ℝ) (hk : 0 ≤ k) :
    k ^ 4 * Real.exp (-k / 32) ≤ 26000000 := by
  have hpos : 0 < Real.exp (k / 32) := Real.exp_pos _
  have hge : (k / 32) ^ 4 / 24 ≤ Real.exp (k / 32) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ k / 32) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have h0 : 0 ≤ 1 + k / 32 + (k / 32) ^ 2 / 2 + (k / 32) ^ 3 / 6 := by positivity
    linarith
  have hmul : k ^ 4 * Real.exp (-k / 32) = k ^ 4 / Real.exp (k / 32) := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  rw [hmul, div_le_iff₀ hpos]
  have hconst : k ^ 4 ≤ 26000000 * ((k / 32) ^ 4 / 24) := by
    have : 26000000 * ((k / 32) ^ 4 / 24) = (26000000 / (32 ^ 4 * 24) : ℝ) * k ^ 4 := by ring
    rw [this]
    have hgt : (1 : ℝ) ≤ 26000000 / (32 ^ 4 * 24) := by norm_num
    nlinarith [pow_nonneg hk 4]
  exact le_trans hconst (mul_le_mul_of_nonneg_left hge (by norm_num))

lemma L_fN_k2 (N : ℕ) (hN : 2 ≤ N) :
    |L N (fN N) 2 + 1| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hwf : wfExpect N 2 (fN N) = (1 / (N : ℝ)) * fN N 1 + (1 - 1 / (N : ℝ)) * fN N 2 := by
    simp [wfExpect]
  simp only [L]
  rw [hwf, fN_one, mul_zero, zero_add]
  have hf2 : fN N 2 = (N : ℝ) - Real.log 2 / 3 := by
    simp [fN]; ring
  have heq : (1 - 1 / (N : ℝ)) * fN N 2 - fN N 2 + 1 = Real.log 2 / (3 * N) := by
    rw [hf2]; field_simp [hN0]; ring
  rw [heq]
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) hNpos]
  nlinarith

set_option maxHeartbeats 400000 in
lemma L_fN_regimeA_inv (N k : ℕ) (hN : 16 ≤ N) (hk3 : 3 ≤ k) (hsmall : (k : ℝ) ^ 2 ≤ N) :
    1 + ((k : ℝ) - 1) / (6 * N) - 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤
      2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ∧
    2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤
      1 + ((k : ℝ) - 1) / (6 * N) + 11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 50 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkN : k ≤ N := by
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    exact_mod_cast (le_trans hk2 hsmall)
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    linarith
  have hk2pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    linarith
  -- Exact decomposition of 1/i - 1/k
  have hdecomp : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
      (1 / ((k : ℝ) * ((k : ℝ) - 1))) * wfExpect N k (fun i => (k : ℝ) - i) +
      (1 / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) * wfExpect N k (fun i => fall ((k : ℝ) - i) 2) +
      (1 / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) * wfExpect N k (fun i => fall ((k : ℝ) - i) 3 / (i : ℝ)) := by
    rw [← wfExpect_const_mul, ← wfExpect_const_mul, ← wfExpect_const_mul,
      ← wfExpect_add, ← wfExpect_add]
    apply wfExpect_congr_pos N k (by omega)
    intro i hi1 _
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    simp only [fall]
    field_simp [ne_of_gt hipos, ne_of_gt hkpos, ne_of_gt hk1pos, ne_of_gt hk2pos]
    ring
  -- Term 1: 2*N/(k*(k-1)) * E[d_1]
  have hd1 := E_d1_bounds N k (by omega) hkN
  set T1 : ℝ := (2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) * wfExpect N k (fun i => (k : ℝ) - i)
  have hT1_lo : 1 - ((k : ℝ) - 2) / (3 * N) ≤ T1 := by
    simp only [T1]
    have hmul := mul_le_mul_of_nonneg_left hd1.1 (by positivity : 0 ≤ 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))
    have halg : 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) *
        ((k : ℝ) * ((k : ℝ) - 1) / (2 * N) - (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) =
        1 - ((k : ℝ) - 2) / (3 * N) := by
      field_simp [hN0, ne_of_gt hkpos, ne_of_gt hk1pos]; ring
    linarith
  have hT1_hi : T1 ≤ 1 - ((k : ℝ) - 2) / (3 * N) + (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
    simp only [T1]
    have hmul := mul_le_mul_of_nonneg_left hd1.2 (by positivity : 0 ≤ 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))
    have halg : 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) *
        ((k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
         (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
         (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3)) =
        1 - ((k : ℝ) - 2) / (3 * N) + ((k : ℝ) - 2) * ((k : ℝ) - 3) / (12 * (N : ℝ) ^ 2) := by
      field_simp [hN0, ne_of_gt hkpos, ne_of_gt hk1pos]; ring
    have hle : ((k : ℝ) - 2) * ((k : ℝ) - 3) / (12 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      nlinarith
    linarith
  -- Term 2: 2*N/(k*(k-1)*(k-2)) * E[d_2]
  have hd2 := E_d2_bounds N k (by omega) hkN
  set T2 : ℝ := (2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) *
    wfExpect N k (fun i => fall ((k : ℝ) - i) 2)
  have hT2_hi : T2 ≤ (3 * (k : ℝ) - 5) / (6 * N) := by
    simp only [T2]
    have hmul := mul_le_mul_of_nonneg_left hd2.2
      (by positivity : 0 ≤ 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))
    have halg : 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (3 * (k : ℝ) - 5) / (12 * (N : ℝ) ^ 2)) =
        (3 * (k : ℝ) - 5) / (6 * N) := by
      field_simp [hN0, ne_of_gt hkpos, ne_of_gt hk1pos, ne_of_gt hk2pos]; ring
    linarith
  have hT2_lo : (3 * (k : ℝ) - 5) / (6 * N) - 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ T2 := by
    simp only [T2]
    have hmul := mul_le_mul_of_nonneg_left hd2.1
      (by positivity : 0 ≤ 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))
    have halg : 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (3 * (k : ℝ) - 5) / (12 * (N : ℝ) ^ 2) -
         (k : ℝ) ^ 5 / (N : ℝ) ^ 3) =
        (3 * (k : ℝ) - 5) / (6 * N) - 2 * (k : ℝ) ^ 5 / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (N : ℝ) ^ 2) := by
      field_simp [hN0, ne_of_gt hkpos, ne_of_gt hk1pos, ne_of_gt hk2pos]; ring
    have hden_ge : (1 / 5 : ℝ) * (k : ℝ) ^ 3 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      nlinarith [sq_nonneg ((k : ℝ) - 3)]
    have herr : 2 * (k : ℝ) ^ 5 / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (N : ℝ) ^ 2) ≤
        10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul2 := mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ 10 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2)
      linarith
    linarith
  -- Term 3: 2*N/(k*(k-1)*(k-2)) * E[fall d 3 / i]
  set T3 : ℝ := (2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) *
    wfExpect N k (fun i => fall ((k : ℝ) - i) 3 / (i : ℝ))
  have hT3_nn : 0 ≤ T3 := by
    simp only [T3]
    apply mul_nonneg (by positivity)
    apply wfExpect_nonneg_pos N k (by omega) hkN
    intro i hi1 hik
    have hsub : (k : ℝ) - i = ((k - i : ℕ) : ℝ) := (Nat.cast_sub hik).symm
    rw [hsub]
    exact div_nonneg (fall_nat_nonneg (k - i) 3) (Nat.cast_nonneg i)
  have hT3_hi : T3 ≤ 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 50 / (N : ℝ) := by
    by_cases hk5 : 5 ≤ k
    · -- For k ≥ 5: fall d 3 / i ≤ (4/k) * fall d 3 + (20/(3*k)) * fall d 4
      have hpt : ∀ i, 1 ≤ i → i ≤ k →
          fall ((k : ℝ) - i) 3 / (i : ℝ) ≤
          (4 / (k : ℝ)) * fall ((k : ℝ) - i) 3 + (20 / (3 * (k : ℝ))) * fall ((k : ℝ) - i) 4 := by
        intro i hi1 hik
        have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
        have hsub : (k : ℝ) - i = ((k - i : ℕ) : ℝ) := (Nat.cast_sub hik).symm
        have hf3_nn : 0 ≤ fall ((k : ℝ) - i) 3 := by rw [hsub]; exact fall_nat_nonneg (k - i) 3
        have hf4_nn : 0 ≤ fall ((k : ℝ) - i) 4 := by rw [hsub]; exact fall_nat_nonneg (k - i) 4
        by_cases hi_big : (k : ℝ) / 4 ≤ i
        · have hinv : 1 / (i : ℝ) ≤ 4 / (k : ℝ) := by
            rw [div_le_div_iff₀ hipos hkpos]; linarith
          have h1 : fall ((k : ℝ) - i) 3 / (i : ℝ) ≤ (4 / (k : ℝ)) * fall ((k : ℝ) - i) 3 := by
            rw [div_eq_mul_inv, mul_comm, ← one_div]
            exact mul_le_mul_of_nonneg_right hinv hf3_nn
          have h2 : 0 ≤ (20 / (3 * (k : ℝ))) * fall ((k : ℝ) - i) 4 := by positivity
          linarith
        · have hi_lt : (i : ℝ) < (k : ℝ) / 4 := lt_of_not_ge hi_big
          have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
          have hd3 : (3 / 20 : ℝ) * k ≤ ((k : ℝ) - i) - 3 := by linarith
          have h1 : 1 ≤ (20 / (3 * (k : ℝ))) * (((k : ℝ) - i) - 3) := by
            have := mul_le_mul_of_nonneg_left hd3 (by positivity : (0 : ℝ) ≤ 20 / (3 * (k : ℝ)))
            have hsimp : (20 / (3 * (k : ℝ))) * ((3 / 20 : ℝ) * k) = 1 := by
              field_simp [ne_of_gt hkpos]
            linarith
          have hinv : 1 / (i : ℝ) ≤ 1 := by
            rw [div_le_one hipos]; exact_mod_cast hi1
          have hf4_eq : fall ((k : ℝ) - i) 4 = fall ((k : ℝ) - i) 3 * (((k : ℝ) - i) - 3) := by
            simp [fall]
          have hbound : fall ((k : ℝ) - i) 3 / (i : ℝ) ≤ (20 / (3 * (k : ℝ))) * fall ((k : ℝ) - i) 4 := by
            rw [hf4_eq]
            have : fall ((k : ℝ) - i) 3 / (i : ℝ) ≤ fall ((k : ℝ) - i) 3 := by
              rw [div_le_iff₀ hipos]
              have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
              nlinarith
            have hmul := mul_le_mul_of_nonneg_right h1 hf3_nn
            linarith [show (20 / (3 * (k : ℝ))) * (fall ((k : ℝ) - i) 3 * ((k : ℝ) - i - 3)) =
              (20 / (3 * (k : ℝ))) * ((k : ℝ) - i - 3) * fall ((k : ℝ) - i) 3 by ring]
          have hpos1 : 0 ≤ (4 / (k : ℝ)) * fall ((k : ℝ) - i) 3 := by positivity
          linarith
      have hE := wfExpect_mono_pos N k (by omega) hkN _ _ hpt
      rw [wfExpect_add, wfExpect_const_mul, wfExpect_const_mul] at hE
      have hf3 := wfExpect_fall_le N k 3 (by omega) hkN
      have hf4 := wfExpect_fall_le N k 4 (by omega) hkN
      have hE_le : wfExpect N k (fun i => fall ((k : ℝ) - i) 3 / (i : ℝ)) ≤
          (4 / (k : ℝ)) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 +
          (20 / (3 * (k : ℝ))) * ((k : ℝ) ^ 2 / (2 * N)) ^ 4 := by
        linarith [mul_le_mul_of_nonneg_left hf3 (by positivity : (0 : ℝ) ≤ 4 / (k : ℝ)),
          mul_le_mul_of_nonneg_left hf4 (by positivity : (0 : ℝ) ≤ 20 / (3 * (k : ℝ)))]
      have hden_ge : (1 / 3 : ℝ) * (k : ℝ) ^ 3 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
        nlinarith [sq_nonneg ((k : ℝ) - 5)]
      have hfac : 2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) ≤ 6 * (N : ℝ) / (k : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hE_nn : 0 ≤ wfExpect N k (fun i => fall ((k : ℝ) - i) 3 / (i : ℝ)) := by
        apply wfExpect_nonneg_pos N k (by omega) hkN
        intro i hi1 hik
        have hsub : (k : ℝ) - i = ((k - i : ℕ) : ℝ) := (Nat.cast_sub hik).symm
        rw [hsub]; exact div_nonneg (fall_nat_nonneg (k - i) 3) (Nat.cast_nonneg i)
      have hT3_1 : T3 ≤ (6 * (N : ℝ) / (k : ℝ) ^ 3) *
          ((4 / (k : ℝ)) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 +
           (20 / (3 * (k : ℝ))) * ((k : ℝ) ^ 2 / (2 * N)) ^ 4) := by
        simp only [T3]
        exact le_trans (mul_le_mul_of_nonneg_right hfac hE_nn)
          (mul_le_mul_of_nonneg_left hE_le (by positivity))
      have halg : (6 * (N : ℝ) / (k : ℝ) ^ 3) *
          ((4 / (k : ℝ)) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 +
           (20 / (3 * (k : ℝ))) * ((k : ℝ) ^ 2 / (2 * N)) ^ 4) =
          3 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + (5 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ)) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
        field_simp [hN0, ne_of_gt hkpos]; ring
      have hk2N : (k : ℝ) ^ 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact hsmall
      have hterm2 : (5 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ)) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) ≤
          (5 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
        have : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
        nlinarith
      have h50 : 0 ≤ 50 / (N : ℝ) := by positivity
      have hk2nn : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
      linarith [show 3 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 3 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring,
        show 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 10 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
    · -- k = 3 or k = 4: use 1/i ≤ 1
      have hpt : ∀ i, 1 ≤ i → i ≤ k →
          fall ((k : ℝ) - i) 3 / (i : ℝ) ≤ fall ((k : ℝ) - i) 3 := by
        intro i hi1 hik
        have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
        have hsub : (k : ℝ) - i = ((k - i : ℕ) : ℝ) := (Nat.cast_sub hik).symm
        have hf3_nn : 0 ≤ fall ((k : ℝ) - i) 3 := by rw [hsub]; exact fall_nat_nonneg (k - i) 3
        rw [div_le_iff₀ hipos]
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        nlinarith
      have hE := le_trans (wfExpect_mono_pos N k (by omega) hkN _ _ hpt)
        (wfExpect_fall_le N k 3 (by omega) hkN)
      have hT3_le : T3 ≤ (2 * (N : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2))) * ((k : ℝ) ^ 2 / (2 * N)) ^ 3 :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      have hk4 : k = 3 ∨ k = 4 := by omega
      rcases hk4 with rfl | rfl
      · have halg : (2 * (N : ℝ) / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 2))) *
            (((3 : ℕ) : ℝ) ^ 2 / (2 * N)) ^ 3 = 243 / (8 * (N : ℝ) ^ 2) := by
          push_cast; field_simp [hN0]; ring
        have h1 : 243 / (8 * (N : ℝ) ^ 2) ≤ 50 / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNpos]
          have : (16 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        have hnn : 0 ≤ 10 * ((3 : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
        linarith
      · have halg : (2 * (N : ℝ) / (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) * (((4 : ℕ) : ℝ) - 2))) *
            (((4 : ℕ) : ℝ) ^ 2 / (2 * N)) ^ 3 = 128 / (3 * (N : ℝ) ^ 2) := by
          push_cast; field_simp [hN0]; ring
        have h1 : 128 / (3 * (N : ℝ) ^ 2) ≤ 50 / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNpos]
          have : (16 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        have hnn : 0 ≤ 10 * ((4 : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
        linarith
  -- Combine T1 + T2 + T3 = 2*N * E[1/X_k - 1/k]
  have hsum_eq : 2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) = T1 + T2 + T3 := by
    rw [hdecomp]; simp only [T1, T2, T3]; ring
  have hcancel : -(((k : ℝ) - 2) / (3 * N)) + (3 * (k : ℝ) - 5) / (6 * N) = ((k : ℝ) - 1) / (6 * N) := by
    field_simp [hN0]; ring
  have hinv_lo : 1 + ((k : ℝ) - 1) / (6 * N) - 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤
      2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by
    rw [hsum_eq]; linarith
  have hinv_hi : 2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤
      1 + ((k : ℝ) - 1) / (6 * N) + 11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 50 / (N : ℝ) := by
    rw [hsum_eq]
    have : (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
      linarith [show (k : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) = (1 / 12 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
    linarith [show 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 10 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring,
      show 11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 11 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
  exact ⟨hinv_lo, hinv_hi⟩

lemma L_fN_regimeA (N k : ℕ) (hN : 16 ≤ N) (hk3 : 3 ≤ k) (hsmall : (k : ℝ) ^ 2 ≤ N) :
    |L N (fN N) k + 1| ≤ 40 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 100 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkN : k ≤ N := by
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    exact_mod_cast (le_trans hk2 hsmall)
  have hd1 := E_d1_bounds N k (by omega) hkN
  have hinv := L_fN_regimeA_inv N k hN hk3 hsmall
  have hinv_lo := hinv.1
  have hinv_hi := hinv.2
  -- Log term: d/k ≤ -log(i/k) ≤ k*(1/i - 1/k)
  have hlog_lo : wfExpect N k (fun i => ((k : ℝ) - i) / (k : ℝ)) ≤
      wfExpect N k (fun i => -Real.log ((i : ℝ) / (k : ℝ))) := by
    apply wfExpect_mono_pos N k (by omega) hkN
    intro i hi1 _
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hipos hkpos)
    have heq : ((k : ℝ) - i) / (k : ℝ) = 1 - (i : ℝ) / (k : ℝ) := by field_simp [ne_of_gt hkpos]
    linarith
  have hlog_hi : wfExpect N k (fun i => -Real.log ((i : ℝ) / (k : ℝ))) ≤
      (k : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by
    rw [← wfExpect_const_mul]
    apply wfExpect_mono_pos N k (by omega) hkN
    intro i hi1 _
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos hipos)
    have hneg : -Real.log ((i : ℝ) / (k : ℝ)) = Real.log ((k : ℝ) / (i : ℝ)) := by
      rw [Real.log_div (ne_of_gt hipos) (ne_of_gt hkpos),
        Real.log_div (ne_of_gt hkpos) (ne_of_gt hipos)]; ring
    have heq : (k : ℝ) / (i : ℝ) - 1 = (k : ℝ) * (1 / (i : ℝ) - 1 / (k : ℝ)) := by
      field_simp [ne_of_gt hipos, ne_of_gt hkpos]
    linarith
  have hneg_log : wfExpect N k (fun i => -Real.log ((i : ℝ) / (k : ℝ))) =
      -wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) := by
    have : (fun (i : ℕ) => -Real.log ((i : ℝ) / (k : ℝ))) =
        (fun (i : ℕ) => (-1 : ℝ) * Real.log ((i : ℝ) / (k : ℝ))) := by
      ext i; ring
    rw [this, wfExpect_const_mul]; ring
  -- Lower bound on -E[log(i/k)] / 3
  have hlog3_lo : ((k : ℝ) - 1) / (6 * N) - (k : ℝ) ^ 2 / (18 * (N : ℝ) ^ 2) ≤
      -wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) / 3 := by
    rw [← hneg_log]
    have hdiv : wfExpect N k (fun i => ((k : ℝ) - i) / (k : ℝ)) =
        (1 / (k : ℝ)) * wfExpect N k (fun i => (k : ℝ) - i) := by
      rw [← wfExpect_const_mul]; congr 1; ext i; ring
    rw [hdiv] at hlog_lo
    have h1 := mul_le_mul_of_nonneg_left hd1.1 (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    have halg : (1 / (k : ℝ)) * ((k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) =
        ((k : ℝ) - 1) / (2 * N) - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) := by
      field_simp [hN0, ne_of_gt hkpos]
    have hle : ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      nlinarith
    linarith [show ((k : ℝ) - 1) / (2 * N) / 3 = ((k : ℝ) - 1) / (6 * N) by ring,
      show (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) / 3 = (k : ℝ) ^ 2 / (18 * (N : ℝ) ^ 2) by ring]
  -- Upper bound on -E[log(i/k)] / 3
  have hlog3_hi : -wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) / 3 ≤
      ((k : ℝ) - 1) / (6 * N) + 25 / (N : ℝ) + 12 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    rw [← hneg_log]
    have hfac : (k : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) / 3 =
        ((k : ℝ) / (6 * N)) * (2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ))) := by
      field_simp [hN0]; ring
    have h1 : -wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) / 3 ≤
        ((k : ℝ) / (6 * N)) * (1 + ((k : ℝ) - 1) / (6 * N) + 11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 50 / (N : ℝ)) := by
      rw [← hneg_log]
      have := mul_le_mul_of_nonneg_left hinv_hi (by positivity : (0 : ℝ) ≤ (k : ℝ) / (6 * N))
      linarith
    have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
    have hkn1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact hkN'
    have hterm1 : ((k : ℝ) / (6 * N)) * (((k : ℝ) - 1) / (6 * N)) ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have : ((k : ℝ) / (6 * N)) * (((k : ℝ) - 1) / (6 * N)) =
          ((k : ℝ) * ((k : ℝ) - 1)) / (36 * (N : ℝ) ^ 2) := by ring
      rw [this]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (N : ℝ)]
    have hterm2 : ((k : ℝ) / (6 * N)) * (11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) ≤ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have : ((k : ℝ) / (6 * N)) * (11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) =
          (11 / 6 : ℝ) * ((k : ℝ) / N) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
      rw [this]
      have : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
      nlinarith [show 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 2 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
    have hterm3 : ((k : ℝ) / (6 * N)) * (50 / (N : ℝ)) ≤ 9 / (N : ℝ) := by
      have : ((k : ℝ) / (6 * N)) * (50 / (N : ℝ)) = (25 / 3 : ℝ) * ((k : ℝ) / N) * (1 / (N : ℝ)) := by ring
      rw [this]
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      nlinarith [show 9 / (N : ℝ) = 9 * (1 / (N : ℝ)) by ring]
    have hterm0 : (k : ℝ) / (6 * N) = ((k : ℝ) - 1) / (6 * N) + 1 / (6 * N) := by
      field_simp [hN0]; ring
    have h16 : 1 / (6 * (N : ℝ)) + 9 / (N : ℝ) ≤ 25 / (N : ℝ) := by
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith [show 1 / (6 * (N : ℝ)) = (1 / 6 : ℝ) * (1 / (N : ℝ)) by ring,
        show 9 / (N : ℝ) = 9 * (1 / (N : ℝ)) by ring,
        show 25 / (N : ℝ) = 25 * (1 / (N : ℝ)) by ring]
    have hk2nn : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
    linarith [hneg_log,
      show 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 2 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring,
      show 12 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 12 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
  rw [L_fN_eq N k (by omega)]
  rw [abs_le]
  have hk2nn : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
  have hNnn : 0 ≤ 1 / (N : ℝ) := by positivity
  have he1 : (k : ℝ) ^ 2 / (18 * (N : ℝ) ^ 2) = (1 / 18 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have he2 : 10 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 10 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have he3 : 11 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 11 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have he4 : 12 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 12 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have he5 : 40 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 40 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have he6 : 25 / (N : ℝ) = 25 * (1 / (N : ℝ)) := by ring
  have he7 : 50 / (N : ℝ) = 50 * (1 / (N : ℝ)) := by ring
  have he8 : 100 / (N : ℝ) = 100 * (1 / (N : ℝ)) := by ring
  constructor <;> linarith

lemma L_fN_regimeB2 (N k : ℕ) (hN : 16 ≤ N) (hbig : (N : ℝ) / 4 ≤ k) (hkN : k ≤ N) :
    |L N (fN N) k + 1| ≤ 400 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by
      have : (16 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact_mod_cast this
  have hmu := mu_ge_half_k N k (by omega) hkN
  have hmupos : 0 < mu N k := by linarith
  have htail := tail_prob_le N k (by omega) hk1 hkN
  -- Bound 2*N * E[1/i - 1/k]
  have hinv_nn : 0 ≤ wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by
    apply wfExpect_nonneg_pos N k hk1 hkN
    intro i hi1 hik
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    have : 1 / (k : ℝ) ≤ 1 / (i : ℝ) := one_div_le_one_div_of_le hipos (Nat.cast_le.mpr hik)
    linarith
  have hinv_hi : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤
      2 / mu N k + Real.exp (-(k : ℝ) / 32) := by
    have hpt : ∀ i, 1 ≤ i → i ≤ k →
        1 / (i : ℝ) - 1 / (k : ℝ) ≤
        2 / mu N k + (if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) := by
      intro i hi1 _
      have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
      have h1k : 0 ≤ 1 / (k : ℝ) := by positivity
      by_cases h : (i : ℝ) ≤ mu N k / 2
      · simp only [h, ite_true]
        have h1 : 1 / (i : ℝ) ≤ 1 := by rw [div_le_one hipos]; exact_mod_cast hi1
        have h2 : 0 ≤ 2 / mu N k := by positivity
        linarith
      · simp only [h, ite_false, add_zero]
        have hgt : mu N k / 2 < (i : ℝ) := lt_of_not_ge h
        have h1 : 1 / (i : ℝ) ≤ 2 / mu N k := by
          rw [div_le_div_iff₀ hipos hmupos]; linarith
        linarith
    have h1 := wfExpect_mono_pos N k hk1 hkN _ _ hpt
    rw [wfExpect_add, wfExpect_const] at h1
    linarith
  have hNexp : (N : ℝ) * Real.exp (-(k : ℝ) / 32) ≤ 128 := by
    have h1 : Real.exp (-(k : ℝ) / 32) ≤ Real.exp (-(N : ℝ) / 128) := by
      apply Real.exp_le_exp.mpr; linarith
    have h2 : (N : ℝ) / 128 ≤ Real.exp ((N : ℝ) / 128) := by
      linarith [Real.add_one_le_exp ((N : ℝ) / 128)]
    have h3 : (N : ℝ) * Real.exp (-(N : ℝ) / 128) ≤ 128 := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)) h3
  have h2Ninv : 2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) ≤ 290 := by
    have h1 : 2 * (N : ℝ) * (2 / mu N k) ≤ 32 := by
      have hmuN : (N : ℝ) / 8 ≤ mu N k := by linarith
      have : 2 * (N : ℝ) * (2 / mu N k) = 4 * (N : ℝ) / mu N k := by ring
      rw [this, div_le_iff₀ hmupos]; linarith
    have h2 := mul_le_mul_of_nonneg_left hinv_hi (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
    linarith
  -- Bound -E[log(i/k)] / 3
  have hlog_nn : 0 ≤ wfExpect N k (fun i => -Real.log ((i : ℝ) / (k : ℝ))) := by
    apply wfExpect_nonneg_pos N k hk1 hkN
    intro i hi1 hik
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    have hle1 : (i : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact Nat.cast_le.mpr hik
    linarith [Real.log_nonpos (le_of_lt (div_pos hipos hkpos)) hle1]
  have hlog_hi : wfExpect N k (fun i => -Real.log ((i : ℝ) / (k : ℝ))) ≤
      4 + (N : ℝ) * Real.exp (-(k : ℝ) / 32) := by
    have hpt : ∀ i, 1 ≤ i → i ≤ k →
        -Real.log ((i : ℝ) / (k : ℝ)) ≤
        4 + (N : ℝ) * (if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) := by
      intro i hi1 hik
      have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
      have hneg : -Real.log ((i : ℝ) / (k : ℝ)) = Real.log ((k : ℝ) / (i : ℝ)) := by
        rw [Real.log_div (ne_of_gt hipos) (ne_of_gt hkpos),
          Real.log_div (ne_of_gt hkpos) (ne_of_gt hipos)]; ring
      rw [hneg]
      by_cases h : (i : ℝ) ≤ mu N k / 2
      · simp only [h, ite_true, mul_one]
        have h1 : Real.log ((k : ℝ) / (i : ℝ)) ≤ (k : ℝ) / (i : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hkpos hipos)
        have h2 : (k : ℝ) / (i : ℝ) ≤ k := by
          rw [div_le_iff₀ hipos]
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
          nlinarith
        have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
        linarith
      · simp only [h, ite_false, mul_zero, add_zero]
        have hgt : mu N k / 2 < (i : ℝ) := lt_of_not_ge h
        have h1 : Real.log ((k : ℝ) / (i : ℝ)) ≤ (k : ℝ) / (i : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hkpos hipos)
        have h2 : (k : ℝ) / (i : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hipos]; linarith
        linarith
    have h1 := wfExpect_mono_pos N k hk1 hkN _ _ hpt
    rw [wfExpect_add, wfExpect_const, wfExpect_const_mul] at h1
    linarith [mul_le_mul_of_nonneg_left htail (le_of_lt hNpos)]
  have hneg_log : wfExpect N k (fun i => -Real.log ((i : ℝ) / (k : ℝ))) =
      -wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) := by
    have : (fun (i : ℕ) => -Real.log ((i : ℝ) / (k : ℝ))) =
        (fun (i : ℕ) => (-1 : ℝ) * Real.log ((i : ℝ) / (k : ℝ))) := by
      ext i; ring
    rw [this, wfExpect_const_mul]; ring
  rw [L_fN_eq N k hk1, abs_le]
  have h2Ninv_nn : 0 ≤ 2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) := by positivity
  constructor <;> linarith

lemma abs_log_one_add_sub_le (u : ℝ) (hu : -(1 / 2 : ℝ) < u) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hub : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1u
    linarith
  have hlb : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have h1 : -((1 + u)⁻¹ - 1) ≤ Real.log (1 + u) := by linarith
    have h2 : u - 2 * u ^ 2 ≤ -((1 + u)⁻¹ - 1) := by
      have heq : -((1 + u)⁻¹ - 1) = u / (1 + u) := by field_simp [ne_of_gt h1u]; ring
      rw [heq, le_div_iff₀ h1u]
      have hpos : 0 ≤ 1 + 2 * u := by linarith
      nlinarith [mul_nonneg (sq_nonneg u) hpos]
    linarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg u]

lemma L_fN_regimeB1_tail (N k : ℕ) (hN : 16 ≤ N) (hbig : (N : ℝ) < (k : ℝ) ^ 2) :
    (N : ℝ) * Real.exp (-(k : ℝ) / 32) ≤ 26000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpoly := exp_tail_poly4 (k : ℝ) (Nat.cast_nonneg k)
  have hN3 : (N : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := by
    have h1 : (N : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := by nlinarith
    have h2 : (N : ℝ) ^ 3 ≤ ((k : ℝ) ^ 2) ^ 3 := by nlinarith
    linarith [show ((k : ℝ) ^ 2) ^ 3 = (k : ℝ) ^ 6 by ring]
  rw [show 26000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) = 26000000 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 by ring]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
  have hexp_nn : 0 ≤ Real.exp (-(k : ℝ) / 32) := le_of_lt (Real.exp_pos _)
  have h1 : (N : ℝ) * Real.exp (-(k : ℝ) / 32) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 * Real.exp (-(k : ℝ) / 32) := by ring
  rw [h1]
  calc (N : ℝ) ^ 3 * Real.exp (-(k : ℝ) / 32)
      ≤ (k : ℝ) ^ 6 * Real.exp (-(k : ℝ) / 32) := mul_le_mul_of_nonneg_right hN3 hexp_nn
    _ = (k : ℝ) ^ 2 * ((k : ℝ) ^ 4 * Real.exp (-(k : ℝ) / 32)) := by ring
    _ ≤ (k : ℝ) ^ 2 * 26000000 := mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
    _ = 26000000 * (k : ℝ) ^ 2 := by ring

lemma L_fN_regimeB1_fluct_inv (N k : ℕ) (hN : 16 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hbig : (N : ℝ) < (k : ℝ) ^ 2) :
    |-2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) -
      (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k)| ≤
      1536 * (1 / (N : ℝ)) + 52000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hmu_ge := mu_ge_half_k N k (by omega) hkN
  have hmupos : 0 < mu N k := by linarith
  have hmu0 : mu N k ≠ 0 := ne_of_gt hmupos
  have htail := tail_prob_le N k (by omega) hk1 hkN
  have hN_tail := L_fN_regimeB1_tail N k hN hbig
  have hfluct_inv : -2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) -
      (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k) =
      (2 * (N : ℝ) / (mu N k) ^ 3) * wfExpect N k (fun i => ((i : ℝ) - mu N k) ^ 3 / (i : ℝ)) := by
    have hcongr : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) =
        wfExpect N k (fun i => -(1 / (mu N k) ^ 2) * ((i : ℝ) - mu N k) +
          (1 / (mu N k) ^ 3) * ((i : ℝ) - mu N k) ^ 2 -
          (1 / (mu N k) ^ 3) * (((i : ℝ) - mu N k) ^ 3 / (i : ℝ))) := by
      apply wfExpect_congr_pos N k hk1
      intro i hi1 _
      have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
      field_simp [ne_of_gt hipos, hmu0]; ring
    rw [hcongr, wfExpect_sub, wfExpect_add, wfExpect_const_mul, wfExpect_const_mul, wfExpect_const_mul]
    have hmean0 : wfExpect N k (fun i => (i : ℝ) - mu N k) = 0 := by
      rw [wfExpect_sub, wfExpect_const]; simp [mu]
    rw [hmean0]
    simp only [var]
    ring
  rw [hfluct_inv, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) / (mu N k) ^ 3)]
  have habs := wfExpect_abs_le N k hk1 hkN (fun i => ((i : ℝ) - mu N k) ^ 3 / (i : ℝ))
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      |((i : ℝ) - mu N k) ^ 3 / (i : ℝ)| ≤
      (2 / mu N k) * |(i : ℝ) - mu N k| ^ 3 +
      (mu N k) ^ 3 * (if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) := by
    intro i hi1 _
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    rw [abs_div, abs_pow, abs_of_pos hipos]
    by_cases h : (i : ℝ) ≤ mu N k / 2
    · simp only [h, ite_true, mul_one]
      have hdiff : |(i : ℝ) - mu N k| ≤ mu N k := by
        rw [abs_le]; constructor <;> linarith
      have h1 : |(i : ℝ) - mu N k| ^ 3 ≤ (mu N k) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hdiff 3
      have h2 : |(i : ℝ) - mu N k| ^ 3 / (i : ℝ) ≤ |(i : ℝ) - mu N k| ^ 3 := by
        rw [div_le_iff₀ hipos]
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        nlinarith [pow_nonneg (abs_nonneg ((i : ℝ) - mu N k)) 3]
      have hnn : 0 ≤ (2 / mu N k) * |(i : ℝ) - mu N k| ^ 3 := by positivity
      linarith
    · simp only [h, ite_false, mul_zero, add_zero]
      have hgt : mu N k / 2 < (i : ℝ) := lt_of_not_ge h
      have hinv : 1 / (i : ℝ) ≤ 2 / mu N k := by
        rw [div_le_div_iff₀ hipos hmupos]; linarith
      have := mul_le_mul_of_nonneg_right hinv (pow_nonneg (abs_nonneg ((i : ℝ) - mu N k)) 3)
      linarith [show (1 / (i : ℝ)) * |(i : ℝ) - mu N k| ^ 3 = |(i : ℝ) - mu N k| ^ 3 / (i : ℝ) by ring]
  have hE := le_trans habs (wfExpect_mono_pos N k hk1 hkN _ _ hpt)
  rw [wfExpect_add, wfExpect_const_mul, wfExpect_const_mul] at hE
  have hm3 := third_central_moment_le N k (by omega) hk1 hkN hbig
  have hmul := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * (N : ℝ) / (mu N k) ^ 3)
  have hterm1 : (2 * (N : ℝ) / (mu N k) ^ 3) * ((2 / mu N k) * (24 * (k : ℝ) ^ 3 / ((N : ℝ) * Real.sqrt N))) ≤
      1536 * (1 / (N : ℝ)) := by
    have hmu4 : (k : ℝ) ^ 4 / 16 ≤ (mu N k) ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2) hmu_ge 4
      linarith [show ((k : ℝ) / 2) ^ 4 = (k : ℝ) ^ 4 / 16 by ring]
    have hsimp : (2 * (N : ℝ) / (mu N k) ^ 3) * ((2 / mu N k) * (24 * (k : ℝ) ^ 3 / ((N : ℝ) * Real.sqrt N))) =
        96 * (k : ℝ) ^ 3 / ((mu N k) ^ 4 * Real.sqrt N) := by
      field_simp [hN0, hmu0, ne_of_gt (Real.sqrt_pos.mpr hNpos)]; ring
    rw [hsimp, show 1536 * (1 / (N : ℝ)) = 1536 / (N : ℝ) by ring]
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have hNsq : (N : ℝ) ≤ (k : ℝ) * Real.sqrt N := by
      have hsq2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (le_of_lt hNpos)
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have h1 : 96 * (k : ℝ) ^ 3 * (N : ℝ) ≤ 96 * (k : ℝ) ^ 4 * Real.sqrt N := by
      nlinarith [pow_nonneg (le_of_lt hkpos) 3]
    have h2 : 96 * (k : ℝ) ^ 4 * Real.sqrt N ≤ 1536 * ((mu N k) ^ 4 * Real.sqrt N) := by
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    linarith
  have hterm2 : (2 * (N : ℝ) / (mu N k) ^ 3) * ((mu N k) ^ 3 * Real.exp (-(k : ℝ) / 32)) ≤
      52000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    have hsimp : (2 * (N : ℝ) / (mu N k) ^ 3) * ((mu N k) ^ 3 * Real.exp (-(k : ℝ) / 32)) =
        2 * ((N : ℝ) * Real.exp (-(k : ℝ) / 32)) := by field_simp [hmu0]
    rw [hsimp]; linarith
  have hE2 : (2 / mu N k) * wfExpect N k (fun i => |(i : ℝ) - mu N k| ^ 3) +
      (mu N k) ^ 3 * wfExpect N k (fun i => if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) ≤
      (2 / mu N k) * (24 * (k : ℝ) ^ 3 / ((N : ℝ) * Real.sqrt N)) +
      (mu N k) ^ 3 * Real.exp (-(k : ℝ) / 32) :=
    add_le_add (mul_le_mul_of_nonneg_left hm3 (by positivity))
      (mul_le_mul_of_nonneg_left htail (by positivity))
  have hmul2 := mul_le_mul_of_nonneg_left hE2 (by positivity : 0 ≤ 2 * (N : ℝ) / (mu N k) ^ 3)
  linarith

lemma L_fN_regimeB1_fluct_log (N k : ℕ) (hN : 16 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hbig : (N : ℝ) < (k : ℝ) ^ 2) (hsmall : (k : ℝ) < (N : ℝ) / 4) :
    |wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k)) / 3| ≤
      6 * (1 / (N : ℝ)) + 26000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hmu_ge := mu_ge_half_k N k (by omega) hkN
  have hmu_le := mu_le_k N k hkN
  have hmupos : 0 < mu N k := by linarith
  have hmu0 : mu N k ≠ 0 := ne_of_gt hmupos
  have htail := tail_prob_le N k (by omega) hk1 hkN
  have hN_tail := L_fN_regimeB1_tail N k hN hbig
  have hvar := var_bounds N k (by omega) hk1 hkN
  have hvar_hi : var N k ≤ 2 * (k : ℝ) ^ 2 / (N : ℝ) := by
    have h1 : (k : ℝ) * ((k : ℝ) - 1) / (2 * N) ≤ (k : ℝ) ^ 2 / (2 * N) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have h2 : 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (le_of_lt hNpos)]
    have hk2N : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) := by positivity
    linarith [hvar.2,
      show (k : ℝ) ^ 2 / (2 * N) = (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ)) by ring,
      show 2 * (k : ℝ) ^ 2 / (N : ℝ) = 2 * ((k : ℝ) ^ 2 / (N : ℝ)) by ring]
  have hmean0 : wfExpect N k (fun i => ((i : ℝ) - mu N k) / mu N k) = 0 := by
    have : (fun i : ℕ => ((i : ℝ) - mu N k) / mu N k) = (fun i : ℕ => (1 / mu N k) * ((i : ℝ) - mu N k)) := by
      ext i; ring
    rw [this, wfExpect_const_mul, wfExpect_sub, wfExpect_const]; simp [mu]
  have hsub : wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k)) =
      wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k) - ((i : ℝ) - mu N k) / mu N k) := by
    rw [wfExpect_sub, hmean0, sub_zero]
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have habs := wfExpect_abs_le N k hk1 hkN
    (fun i => Real.log ((i : ℝ) / mu N k) - ((i : ℝ) - mu N k) / mu N k)
  have hpt : ∀ i, 1 ≤ i → i ≤ k →
      |Real.log ((i : ℝ) / mu N k) - ((i : ℝ) - mu N k) / mu N k| ≤
      (2 / (mu N k) ^ 2) * ((i : ℝ) - mu N k) ^ 2 +
      (N : ℝ) * (if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) := by
    intro i hi1 _
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    by_cases h : (i : ℝ) ≤ mu N k / 2
    · simp only [h, ite_true, mul_one]
      have hlog_abs : |Real.log ((i : ℝ) / mu N k)| ≤ mu N k := by
        have hle1 : (i : ℝ) / mu N k ≤ 1 := by rw [div_le_one hmupos]; linarith
        have hnonpos : Real.log ((i : ℝ) / mu N k) ≤ 0 :=
          Real.log_nonpos (le_of_lt (div_pos hipos hmupos)) hle1
        rw [abs_of_nonpos hnonpos]
        have hneg : -Real.log ((i : ℝ) / mu N k) = Real.log (mu N k / (i : ℝ)) := by
          rw [Real.log_div (ne_of_gt hipos) hmu0, Real.log_div hmu0 (ne_of_gt hipos)]; ring
        rw [hneg]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hmupos hipos)
        have h2 : mu N k / (i : ℝ) ≤ mu N k := by
          rw [div_le_iff₀ hipos]
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
          nlinarith
        linarith
      have hlin_abs : |((i : ℝ) - mu N k) / mu N k| ≤ 1 := by
        rw [abs_div, abs_of_pos hmupos, div_le_one hmupos, abs_le]
        constructor <;> linarith
      have htri := abs_sub (Real.log ((i : ℝ) / mu N k)) (((i : ℝ) - mu N k) / mu N k)
      have hnn : 0 ≤ (2 / (mu N k) ^ 2) * ((i : ℝ) - mu N k) ^ 2 := by positivity
      have hN2 : mu N k + 1 ≤ N := by
        have : (16 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      linarith
    · simp only [h, ite_false, mul_zero, add_zero]
      have hgt : mu N k / 2 < (i : ℝ) := lt_of_not_ge h
      set u : ℝ := ((i : ℝ) - mu N k) / mu N k
      have hu : -(1 / 2 : ℝ) < u := by
        simp only [u]; rw [lt_div_iff₀ hmupos]; linarith
      have h1u : 1 + u = (i : ℝ) / mu N k := by simp only [u]; field_simp [hmu0]; ring
      have hb := abs_log_one_add_sub_le u hu
      rw [h1u] at hb
      have hu2 : 2 * u ^ 2 = (2 / (mu N k) ^ 2) * ((i : ℝ) - mu N k) ^ 2 := by simp only [u]; ring
      linarith
  have hE := le_trans habs (wfExpect_mono_pos N k hk1 hkN _ _ hpt)
  rw [wfExpect_add, wfExpect_const_mul, wfExpect_const_mul] at hE
  have h1 : (2 / (mu N k) ^ 2) * var N k ≤ 16 * (1 / (N : ℝ)) := by
    have hmu2 : (k : ℝ) ^ 2 / 4 ≤ (mu N k) ^ 2 := by nlinarith
    have h1' : (2 / (mu N k) ^ 2) * var N k ≤ (2 / (mu N k) ^ 2) * (2 * (k : ℝ) ^ 2 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hvar_hi (by positivity)
    have h2' : (2 / (mu N k) ^ 2) * (2 * (k : ℝ) ^ 2 / (N : ℝ)) ≤ 16 * (1 / (N : ℝ)) := by
      have : (2 / (mu N k) ^ 2) * (2 * (k : ℝ) ^ 2 / (N : ℝ)) = 4 * (k : ℝ) ^ 2 / ((mu N k) ^ 2 * N) := by ring
      rw [this, show 16 * (1 / (N : ℝ)) = 16 / (N : ℝ) by ring, div_le_div_iff₀ (by positivity) hNpos]
      nlinarith
    linarith
  have h2 : (N : ℝ) * wfExpect N k (fun i => if (i : ℝ) ≤ mu N k / 2 then (1 : ℝ) else 0) ≤
      26000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left htail (le_of_lt hNpos)]
  simp only [var] at h1
  have hnn1 : 0 ≤ 1 / (N : ℝ) := by positivity
  have hnn2 : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
  linarith

lemma L_fN_regimeB1_var_term (N k : ℕ) (hN : 16 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hbig : (N : ℝ) < (k : ℝ) ^ 2) (hsmall : (k : ℝ) < (N : ℝ) / 4) :
    |-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k - (-1 / (k : ℝ))| ≤ 100 * (1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hmu_ge := mu_ge_half_k N k (by omega) hkN
  have hmu_le := mu_le_k N k hkN
  have hmupos : 0 < mu N k := by linarith
  have hmu0 : mu N k ≠ 0 := ne_of_gt hmupos
  have hNnn : 0 ≤ 1 / (N : ℝ) := by positivity
  set u : ℝ := 1 - mu N k / (k : ℝ)
  have hu0 : 0 ≤ u := by
    simp only [u]; rw [sub_nonneg, div_le_one hkpos]; exact hmu_le
  have h1u : 1 - u = mu N k / (k : ℝ) := by simp only [u]; ring
  have hu_le_k2N : u ≤ (k : ℝ) / (2 * N) := by
    have hd1 := E_d1_bounds N k (by omega) hkN
    have hu_eq : u = wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) := by
      simp only [u, mu]; rw [wfExpect_sub, wfExpect_const]; field_simp [hk0]
    rw [hu_eq]
    have h1 : wfExpect N k (fun i => (k : ℝ) - i) ≤ (k : ℝ) * (k : ℝ) / (2 * N) := by
      have hk4 : (4 : ℝ) < k := by
        have : (16 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith
      have h3 : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3) ≤
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
          have : 0 ≤ (k : ℝ) - 1 := by linarith
          have : 0 ≤ (k : ℝ) - 2 := by linarith
          positivity
        have hle : ((k : ℝ) - 3) * (6 * (N : ℝ) ^ 2) ≤ 24 * (N : ℝ) ^ 3 := by
          have : (k : ℝ) - 3 ≤ 4 * (N : ℝ) := by linarith
          nlinarith [sq_nonneg (N : ℝ)]
        have := mul_le_mul_of_nonneg_left hle hnn
        linarith [show (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (((k : ℝ) - 3) * (6 * (N : ℝ) ^ 2)) =
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * (6 * (N : ℝ) ^ 2) by ring,
          show (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (24 * (N : ℝ) ^ 3) =
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (24 * (N : ℝ) ^ 3) by ring]
      have h2 : (k : ℝ) * ((k : ℝ) - 1) / (2 * N) ≤ (k : ℝ) * (k : ℝ) / (2 * N) := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      linarith [hd1.2]
    have := div_le_div_of_nonneg_right h1 (le_of_lt hkpos)
    have hsimp : (k : ℝ) * (k : ℝ) / (2 * N) / (k : ℝ) = (k : ℝ) / (2 * N) := by field_simp [hN0, hk0]
    linarith
  have hu_18 : u ≤ 1 / 8 := by
    have : (k : ℝ) / (2 * N) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hvar := var_bounds N k (by omega) hk1 hkN
  have hvar_diff : |var N k - (k : ℝ) ^ 2 / (2 * N)| ≤ 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 + (k : ℝ) / (2 * N) := by
    rw [abs_le]
    have heq : (k : ℝ) * ((k : ℝ) - 1) / (2 * N) = (k : ℝ) ^ 2 / (2 * N) - (k : ℝ) / (2 * N) := by
      field_simp [hN0]
    have hk3nn : 0 ≤ (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by positivity
    have hknn : 0 ≤ (k : ℝ) / (2 * N) := by positivity
    constructor <;> linarith [hvar.1, hvar.2,
      show 2 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 = 2 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2) by ring,
      show 4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 = 4 * ((k : ℝ) ^ 3 / (N : ℝ) ^ 2) by ring]
  have hsplit : -(2 * (N : ℝ) / (mu N k) ^ 3) * var N k - (-1 / (k : ℝ)) =
      -(2 * (N : ℝ) / (mu N k) ^ 3) * (var N k - (k : ℝ) ^ 2 / (2 * N)) -
      ((k : ℝ) ^ 2 / (mu N k) ^ 3 - 1 / (k : ℝ)) := by
    field_simp [hN0, hmu0, hk0]; ring
  rw [hsplit]
  have htri := abs_sub (-(2 * (N : ℝ) / (mu N k) ^ 3) * (var N k - (k : ℝ) ^ 2 / (2 * N)))
    ((k : ℝ) ^ 2 / (mu N k) ^ 3 - 1 / (k : ℝ))
  have hmu3 : (k : ℝ) ^ 3 / 8 ≤ (mu N k) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2) hmu_ge 3
    linarith [show ((k : ℝ) / 2) ^ 3 = (k : ℝ) ^ 3 / 8 by ring]
  have hp1 : |-(2 * (N : ℝ) / (mu N k) ^ 3) * (var N k - (k : ℝ) ^ 2 / (2 * N))| ≤ 72 * (1 / (N : ℝ)) := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) / (mu N k) ^ 3)]
    have hfac : 2 * (N : ℝ) / (mu N k) ^ 3 ≤ 16 * (N : ℝ) / (k : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1 := le_trans (mul_le_mul_of_nonneg_right hfac (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hvar_diff (by positivity : 0 ≤ 16 * (N : ℝ) / (k : ℝ) ^ 3))
    have halg : (16 * (N : ℝ) / (k : ℝ) ^ 3) * (4 * (k : ℝ) ^ 3 / (N : ℝ) ^ 2 + (k : ℝ) / (2 * N)) =
        64 * (1 / (N : ℝ)) + 8 / (k : ℝ) ^ 2 := by
      field_simp [hN0, hk0]; ring
    have hk2_inv : 8 / (k : ℝ) ^ 2 ≤ 8 * (1 / (N : ℝ)) := by
      rw [show 8 * (1 / (N : ℝ)) = 8 / (N : ℝ) by ring, div_le_div_iff₀ (by positivity) hNpos]; linarith
    linarith
  have hp2 : |(k : ℝ) ^ 2 / (mu N k) ^ 3 - 1 / (k : ℝ)| ≤ 4 * (1 / (N : ℝ)) := by
    have hmu_eq_ku : mu N k = (k : ℝ) * (1 - u) := by rw [h1u]; field_simp [hk0]
    have h1u0 : 0 < 1 - u := by linarith
    have heq : (k : ℝ) ^ 2 / (mu N k) ^ 3 - 1 / (k : ℝ) =
        (1 / (k : ℝ)) * (u * (3 - 3 * u + u ^ 2) / (1 - u) ^ 3) := by
      rw [hmu_eq_ku]; field_simp [hk0, ne_of_gt h1u0]; ring
    rw [heq, abs_of_nonneg (by
      have : 0 ≤ 3 - 3 * u + u ^ 2 := by nlinarith
      positivity)]
    have hnum : 3 - 3 * u + u ^ 2 ≤ 3 := by nlinarith
    have hden : (1 / 2 : ℝ) ≤ (1 - u) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) (by linarith : (7 / 8 : ℝ) ≤ 1 - u) 3
      linarith [show (7 / 8 : ℝ) ^ 3 = 343 / 512 by norm_num]
    have hfrac : u * (3 - 3 * u + u ^ 2) / (1 - u) ^ 3 ≤ 6 * u := by
      rw [div_le_iff₀ (pow_pos h1u0 3)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 1 / (k : ℝ))
    have h6u : (1 / (k : ℝ)) * (6 * u) ≤ 3 * (1 / (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hu_le_k2N (by positivity : (0 : ℝ) ≤ 6 / (k : ℝ))
      have h1 : (6 / (k : ℝ)) * ((k : ℝ) / (2 * N)) = 3 * (1 / (N : ℝ)) := by field_simp [hN0, hk0]; ring
      linarith [show (1 / (k : ℝ)) * (6 * u) = (6 / (k : ℝ)) * u by ring]
    linarith
  linarith

set_option maxHeartbeats 400000 in
lemma L_fN_regimeB1_det (N k : ℕ) (hN : 16 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hbig : (N : ℝ) < (k : ℝ) ^ 2) (hsmall : (k : ℝ) < (N : ℝ) / 4) :
    |-2 * (N : ℝ) * (1 / mu N k - 1 / (k : ℝ)) - Real.log (mu N k / (k : ℝ)) / 3 -
      (2 * (N : ℝ) / (mu N k) ^ 3) * var N k + 1| ≤
      4 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) + 110 * (1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hmu_ge := mu_ge_half_k N k (by omega) hkN
  have hmu_le := mu_le_k N k hkN
  have hmupos : 0 < mu N k := by linarith
  have hmu0 : mu N k ≠ 0 := ne_of_gt hmupos
  have hk4 : (4 : ℝ) < k := by
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  set u : ℝ := 1 - mu N k / (k : ℝ)
  have hu_eq : u = wfExpect N k (fun i => (k : ℝ) - i) / (k : ℝ) := by
    simp only [u, mu]
    rw [wfExpect_sub, wfExpect_const]
    field_simp [hk0]
  have hd1 := E_d1_bounds N k (by omega) hkN
  have hu_lo : ((k : ℝ) - 1) / (2 * N) - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) ≤ u := by
    rw [hu_eq]
    have := div_le_div_of_nonneg_right hd1.1 (le_of_lt hkpos)
    have hsimp : ((k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) / (k : ℝ) =
        ((k : ℝ) - 1) / (2 * N) - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) := by
      field_simp [hN0, hk0]
    linarith
  have hu_hi : u ≤ ((k : ℝ) - 1) / (2 * N) - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
      (k : ℝ) ^ 3 / (24 * (N : ℝ) ^ 3) := by
    rw [hu_eq]
    have := div_le_div_of_nonneg_right hd1.2 (le_of_lt hkpos)
    have hsimp : ((k : ℝ) * ((k : ℝ) - 1) / (2 * N) -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3)) / (k : ℝ) =
        ((k : ℝ) - 1) / (2 * N) - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) +
        ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3) := by
      field_simp [hN0, hk0]
    have h3 : ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / (24 * (N : ℝ) ^ 3) ≤
        (k : ℝ) ^ 3 / (24 * (N : ℝ) ^ 3) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    linarith
  have hu0 : 0 ≤ u := by
    simp only [u]; rw [sub_nonneg, div_le_one hkpos]; exact hmu_le
  have hu_le_k2N : u ≤ (k : ℝ) / (2 * N) := by
    have h1 : (k : ℝ) ^ 3 / (24 * (N : ℝ) ^ 3) ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (1 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
      have h3 : (k : ℝ) ^ 3 * (6 * (N : ℝ) ^ 2) ≤ 6 * (k : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
        have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
        have hnn : 0 ≤ 6 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 := by positivity
        nlinarith
      have h4 : 6 * (k : ℝ) ^ 2 * (N : ℝ) ^ 3 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * (24 * (N : ℝ) ^ 3) := by
        nlinarith [pow_nonneg (le_of_lt hNpos) 3]
      linarith
    have h2 : ((k : ℝ) - 1) / (2 * N) ≤ (k : ℝ) / (2 * N) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    linarith
  have hu_18 : u ≤ 1 / 8 := by
    have : (k : ℝ) / (2 * N) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1u : 1 - u = mu N k / (k : ℝ) := by simp only [u]; ring
  have hk2nn : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
  have hNnn : 0 ≤ 1 / (N : ℝ) := by positivity
  have hu_diff : |u - (k : ℝ) / (2 * N)| ≤ (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) + 1 / (2 * N) := by
    rw [abs_le]
    have h1 : ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have h2 : ((k : ℝ) - 1) / (2 * N) = (k : ℝ) / (2 * N) - 1 / (2 * N) := by field_simp [hN0]
    have hnn : 0 ≤ (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) := by positivity
    have hnn2 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
    constructor <;> linarith
  have hdet_inv_eq : -2 * (N : ℝ) * (1 / mu N k - 1 / (k : ℝ)) =
      -(2 * (N : ℝ) / (k : ℝ)) * (u + u ^ 2 + u ^ 3 / (1 - u)) := by
    have hmu_eq_ku : mu N k = (k : ℝ) * (1 - u) := by rw [h1u]; field_simp [hk0]
    rw [hmu_eq_ku]
    have h1u0 : 1 - u ≠ 0 := by linarith
    field_simp [hk0, h1u0]; ring
  have hdet1 : |-(2 * (N : ℝ) / (k : ℝ)) * u - (-1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N))| ≤
      (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 2 * (1 / (N : ℝ)) := by
    have hlo : -(2 * (N : ℝ) / (k : ℝ)) * u ≥
        -(2 * (N : ℝ) / (k : ℝ)) * (((k : ℝ) - 1) / (2 * N) -
          ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2) + (k : ℝ) ^ 3 / (24 * (N : ℝ) ^ 3)) := by
      have := mul_le_mul_of_nonneg_left hu_hi (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) / (k : ℝ))
      linarith
    have hhi : -(2 * (N : ℝ) / (k : ℝ)) * u ≤
        -(2 * (N : ℝ) / (k : ℝ)) * (((k : ℝ) - 1) / (2 * N) -
          ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hu_lo (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) / (k : ℝ))
      linarith
    have halg1 : -(2 * (N : ℝ) / (k : ℝ)) * (((k : ℝ) - 1) / (2 * N) -
        ((k : ℝ) - 1) * ((k : ℝ) - 2) / (6 * (N : ℝ) ^ 2)) =
        -1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N) - 1 / (N : ℝ) + 2 / (3 * (k : ℝ) * N) := by
      field_simp [hN0, hk0]; ring
    have halg2 : (2 * (N : ℝ) / (k : ℝ)) * ((k : ℝ) ^ 3 / (24 * (N : ℝ) ^ 3)) =
        (1 / 12 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      field_simp [hN0, hk0]; ring
    have h23kN : 0 ≤ 2 / (3 * (k : ℝ) * N) ∧ 2 / (3 * (k : ℝ) * N) ≤ 1 / (N : ℝ) := by
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith
    rw [abs_le]
    constructor <;> linarith
  have hdet2 : |-(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N))| ≤
      (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 2 * (1 / (N : ℝ)) := by
    have hu_sum : |u + (k : ℝ) / (2 * N)| ≤ (k : ℝ) / (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      linarith [show (k : ℝ) / (2 * N) + (k : ℝ) / (2 * N) = (k : ℝ) / N by ring]
    have hsq : |u ^ 2 - ((k : ℝ) / (2 * N)) ^ 2| ≤
        ((k : ℝ) / (N : ℝ)) * ((k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) + 1 / (2 * N)) := by
      have : u ^ 2 - ((k : ℝ) / (2 * N)) ^ 2 = (u - (k : ℝ) / (2 * N)) * (u + (k : ℝ) / (2 * N)) := by ring
      rw [this, abs_mul]
      calc |u - (k : ℝ) / (2 * N)| * |u + (k : ℝ) / (2 * N)|
          ≤ ((k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) + 1 / (2 * N)) * ((k : ℝ) / (N : ℝ)) :=
            mul_le_mul hu_diff hu_sum (abs_nonneg _) (by positivity)
        _ = ((k : ℝ) / (N : ℝ)) * ((k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) + 1 / (2 * N)) := by ring
    have heq : -(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N)) =
        -(2 * (N : ℝ) / (k : ℝ)) * (u ^ 2 - ((k : ℝ) / (2 * N)) ^ 2) := by
      field_simp [hN0, hk0]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) / (k : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (N : ℝ) / (k : ℝ))
    have halg : (2 * (N : ℝ) / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) * ((k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) + 1 / (2 * N))) =
        (1 / 3 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) + 1 / (N : ℝ) := by
      field_simp [hN0, hk0]; ring
    linarith
  have hdet3 : |(2 * (N : ℝ) / (k : ℝ)) * (u ^ 3 / (1 - u))| ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    have h1u_ge : (7 / 8 : ℝ) ≤ 1 - u := by linarith
    rw [abs_of_nonneg (by positivity)]
    have hu3 : u ^ 3 ≤ ((k : ℝ) / (2 * N)) ^ 3 := pow_le_pow_left₀ hu0 hu_le_k2N 3
    have h1 : u ^ 3 / (1 - u) ≤ ((k : ℝ) / (2 * N)) ^ 3 / (7 / 8 : ℝ) :=
      div_le_div₀ (by positivity) hu3 (by norm_num) h1u_ge
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (N : ℝ) / (k : ℝ))
    have halg : (2 * (N : ℝ) / (k : ℝ)) * (((k : ℝ) / (2 * N)) ^ 3 / (7 / 8 : ℝ)) =
        (2 / 7 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      field_simp [hN0, hk0]; ring
    linarith
  have hdet_log : |-Real.log (mu N k / (k : ℝ)) / 3 - (k : ℝ) / (6 * N)| ≤
      (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 1 / (N : ℝ) := by
    have h1 : Real.log (mu N k / (k : ℝ)) = Real.log (1 + (-u)) := by rw [← h1u]; ring_nf
    rw [h1]
    have habs := abs_log_one_add_sub_le (-u) (by linarith)
    have hu2 : 2 * (-u) ^ 2 ≤ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      rw [neg_sq]
      have := pow_le_pow_left₀ hu0 hu_le_k2N 2
      linarith [show ((k : ℝ) / (2 * N)) ^ 2 = (1 / 4 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring]
    have hsplit : -Real.log (1 + -u) / 3 - (k : ℝ) / (6 * N) =
        -(Real.log (1 + -u) - (-u)) / 3 + (u - (k : ℝ) / (2 * N)) / 3 := by ring
    rw [hsplit]
    have htri := abs_add_le (-(Real.log (1 + -u) - (-u)) / 3) ((u - (k : ℝ) / (2 * N)) / 3)
    rw [abs_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    linarith [show (k : ℝ) ^ 2 / (6 * (N : ℝ) ^ 2) = (1 / 6 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring,
      show 1 / (2 * (N : ℝ)) = (1 / 2 : ℝ) * (1 / (N : ℝ)) by ring]
  have hvar_term := L_fN_regimeB1_var_term N k hN hk1 hkN hbig hsmall
  have hsplit : -2 * (N : ℝ) * (1 / mu N k - 1 / (k : ℝ)) - Real.log (mu N k / (k : ℝ)) / 3 -
      (2 * (N : ℝ) / (mu N k) ^ 3) * var N k + 1 =
      (-(2 * (N : ℝ) / (k : ℝ)) * u - (-1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N))) +
      (-(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N))) -
      (2 * (N : ℝ) / (k : ℝ)) * (u ^ 3 / (1 - u)) +
      (-Real.log (mu N k / (k : ℝ)) / 3 - (k : ℝ) / (6 * N)) +
      (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k - (-1 / (k : ℝ))) := by
    rw [hdet_inv_eq]; ring
  rw [hsplit]
  have h1 := abs_add_le
    ((-(2 * (N : ℝ) / (k : ℝ)) * u - (-1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N))) +
      (-(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N))) -
      (2 * (N : ℝ) / (k : ℝ)) * (u ^ 3 / (1 - u)) +
      (-Real.log (mu N k / (k : ℝ)) / 3 - (k : ℝ) / (6 * N)))
    (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k - (-1 / (k : ℝ)))
  have h2 := abs_add_le
    ((-(2 * (N : ℝ) / (k : ℝ)) * u - (-1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N))) +
      (-(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N))) -
      (2 * (N : ℝ) / (k : ℝ)) * (u ^ 3 / (1 - u)))
    (-Real.log (mu N k / (k : ℝ)) / 3 - (k : ℝ) / (6 * N))
  have h3 := abs_sub
    ((-(2 * (N : ℝ) / (k : ℝ)) * u - (-1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N))) +
      (-(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N))))
    ((2 * (N : ℝ) / (k : ℝ)) * (u ^ 3 / (1 - u)))
  have h4 := abs_add_le
    (-(2 * (N : ℝ) / (k : ℝ)) * u - (-1 + 1 / (k : ℝ) + (k : ℝ) / (3 * N)))
    (-(2 * (N : ℝ) / (k : ℝ)) * u ^ 2 - (-(k : ℝ) / (2 * N)))
  linarith

lemma L_fN_regimeB1 (N k : ℕ) (hN : 16 ≤ N) (hbig : (N : ℝ) < (k : ℝ) ^ 2)
    (hsmall : (k : ℝ) < (N : ℝ) / 4) :
    |L N (fN N) k + 1| ≤ 80000000 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 + 2000 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < k := by
    by_contra h
    have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := le_of_not_gt h
      have : k ≤ 0 := by exact_mod_cast this
      omega
    subst hk0; norm_num at hbig; linarith
  have hk1 : 1 ≤ k := Nat.cast_pos.mp hkpos
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hmu_ge := mu_ge_half_k N k (by omega) hkN
  have hmu0 : mu N k ≠ 0 := ne_of_gt (by linarith)
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have h1 := L_fN_regimeB1_fluct_inv N k hN hk1 hkN hbig
  have h2 := L_fN_regimeB1_fluct_log N k hN hk1 hkN hbig hsmall
  have h3 := L_fN_regimeB1_det N k hN hk1 hkN hbig hsmall
  have hsplit : L N (fN N) k + 1 =
      (-2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) -
        (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k)) -
      wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k)) / 3 +
      (-2 * (N : ℝ) * (1 / mu N k - 1 / (k : ℝ)) - Real.log (mu N k / (k : ℝ)) / 3 -
        (2 * (N : ℝ) / (mu N k) ^ 3) * var N k + 1) := by
    rw [L_fN_eq N k hk1]
    have hinv_split : wfExpect N k (fun i => 1 / (i : ℝ) - 1 / (k : ℝ)) =
        wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) + (1 / mu N k - 1 / (k : ℝ)) := by
      have : (fun i : ℕ => 1 / (i : ℝ) - 1 / (k : ℝ)) =
          (fun i : ℕ => (1 / (i : ℝ) - 1 / mu N k) + (1 / mu N k - 1 / (k : ℝ))) := by ext i; ring
      rw [this, wfExpect_add, wfExpect_const]
    have hlog_split : wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) =
        wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k)) + Real.log (mu N k / (k : ℝ)) := by
      have hcongr : wfExpect N k (fun i => Real.log ((i : ℝ) / (k : ℝ))) =
          wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k) + Real.log (mu N k / (k : ℝ))) := by
        apply wfExpect_congr_pos N k hk1
        intro i hi1 _
        have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
        rw [Real.log_div (ne_of_gt hipos) hk0, Real.log_div (ne_of_gt hipos) hmu0,
          Real.log_div hmu0 hk0]; ring
      rw [hcongr, wfExpect_add, wfExpect_const]
    rw [hinv_split, hlog_split]; ring
  rw [hsplit]
  have ht1 := abs_add_le
    ((-2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) -
      (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k)) -
      wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k)) / 3)
    (-2 * (N : ℝ) * (1 / mu N k - 1 / (k : ℝ)) - Real.log (mu N k / (k : ℝ)) / 3 -
      (2 * (N : ℝ) / (mu N k) ^ 3) * var N k + 1)
  have ht2 := abs_sub
    (-2 * (N : ℝ) * wfExpect N k (fun i => 1 / (i : ℝ) - 1 / mu N k) -
      (-(2 * (N : ℝ) / (mu N k) ^ 3) * var N k))
    (wfExpect N k (fun i => Real.log ((i : ℝ) / mu N k)) / 3)
  have hk2nn : 0 ≤ (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
  have hNnn : 0 ≤ 1 / (N : ℝ) := by positivity
  linarith [show 80000000 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 80000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) by ring,
    show 2000 / (N : ℝ) = 2000 * (1 / (N : ℝ)) by ring]

lemma L_fN_bound (N k : ℕ) (hN : 16 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    |L N (fN N) k + 1| ≤
      200000000 * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2) + 2000 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_sq : (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2) := by
    have : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)
    linarith [show 2 * ((k : ℝ) * ((k : ℝ) - 1)) / (N : ℝ) ^ 2 =
      2 * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2) by ring]
  have hkk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (sq_nonneg _)
  have hN_nn : 0 ≤ 1 / (N : ℝ) := by positivity
  have hN2000_nn : 0 ≤ 2000 / (N : ℝ) := by positivity
  have hN1 : 1 / (N : ℝ) ≤ 2000 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (le_of_lt hNpos)
  have hN100 : 100 / (N : ℝ) ≤ 2000 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (le_of_lt hNpos)
  have h40 : 40 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 40 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have h80 : 80000000 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 80000000 * ((k : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  by_cases heq2 : k = 2
  · subst heq2
    have h := L_fN_k2 N (by omega)
    linarith
  · have hk3 : 3 ≤ k := by omega
    by_cases hA : (k : ℝ) ^ 2 ≤ N
    · have h := L_fN_regimeA N k hN hk3 hA
      linarith
    · push_neg at hA
      by_cases hB1 : (k : ℝ) < (N : ℝ) / 4
      · have h := L_fN_regimeB1 N k hN hA hB1
        linarith
      · push_neg at hB1
        have h := L_fN_regimeB2 N k hN hB1 hkN
        have hkk_ge : (1 / 32 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have : (16 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
        linarith

/-! ### Section 5: Comparison with uN and main theorem -/

noncomputable def uN (N k : ℕ) : ℝ := ((k : ℝ) - 1) / (N : ℝ)

lemma uN_one (N : ℕ) : uN N 1 = 0 := by simp [uN]

lemma L_uN_le (N k : ℕ) (hN : 1 ≤ N) (hkN : k ≤ N) :
    L N (uN N) k ≤ -((k : ℝ) * ((k : ℝ) - 1) / (4 * (N : ℝ) ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hLu : L N (uN N) k = -(wfExpect N k (fun i => (k : ℝ) - i) / (N : ℝ)) := by
    simp only [L]
    have hu : uN N = fun (i : ℕ) => ((i : ℝ) - 1) / (N : ℝ) := rfl
    have h1 : wfExpect N k (fun i => ((i : ℝ) - 1) / (N : ℝ)) =
        (1 / (N : ℝ)) * (wfExpect N k (fun i => (i : ℝ)) - 1) := by
      have : (fun i : ℕ => ((i : ℝ) - 1) / (N : ℝ)) = (fun i : ℕ => (1 / (N : ℝ)) * ((i : ℝ) - 1)) := by
        ext i; ring
      rw [this, wfExpect_const_mul, wfExpect_sub, wfExpect_const]
    have h2 : wfExpect N k (fun i => (k : ℝ) - i) = (k : ℝ) - wfExpect N k (fun i => (i : ℝ)) := by
      rw [wfExpect_sub, wfExpect_const]
    rw [hu, h1, h2]
    field_simp [hN0]; ring
  rw [hLu]
  clear hLu
  -- Prove E[d_k] ≥ k*(k-1)/(4*N) by induction on k using mu_ge_half_k
  have hEd : (k : ℝ) * ((k : ℝ) - 1) / (4 * N) ≤ wfExpect N k (fun i => (k : ℝ) - i) := by
    induction k with
    | zero => simp [wfExpect]
    | succ k ih =>
      have hstep := wfExpect_fall_step N k 0
      simp only [fall, Nat.cast_zero, sub_zero, one_mul, mul_one, zero_add, Nat.cast_one] at hstep
      rw [hstep]
      have hmu := mu_ge_half_k N k hN (Nat.le_of_succ_le hkN)
      simp only [mu] at hmu
      have hmul : (k : ℝ) / (2 * N) ≤ (1 / (N : ℝ)) * wfExpect N k (fun i => (i : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hmu (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        linarith [show (1 / (N : ℝ)) * ((k : ℝ) / 2) = (k : ℝ) / (2 * N) by ring]
      have ih' := ih (Nat.le_of_succ_le hkN)
      have halg : (k : ℝ) * ((k : ℝ) - 1) / (4 * N) + (k : ℝ) / (2 * N) =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / (4 * N) := by
        push_cast; field_simp [hN0]; ring
      linarith
  have hdiv := div_le_div_of_nonneg_right hEd (le_of_lt hNpos)
  have hrew : (k : ℝ) * ((k : ℝ) - 1) / (4 * N) / (N : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) / (4 * (N : ℝ) ^ 2) := by
    field_simp [hN0]
  linarith

lemma mrcaTime_asymp_large (N : ℕ) (hN : 4001 ≤ N) :
    |mrcaTime N N - (2 * (N : ℝ) - Real.log N / 3)| ≤ 2000000000 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  set A : ℝ := 200000000
  set B : ℝ := 2000
  have hBN : B / (N : ℝ) ≤ 1 / 2 := by
    simp only [B]; rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (4001 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  -- Upper bound on mrcaTime N k
  have hub : (1 - B / (N : ℝ)) * mrcaTime N N ≤ fN N N + 4 * A * uN N N := by
    let h : ℕ → ℝ := fun k => (1 - B / (N : ℝ)) * mrcaTime N k - (fN N k + 4 * A * uN N k)
    have h1 : h 1 ≤ 0 := by simp [h, mrcaTime_one, fN_one, uN_one]
    have hL : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ L N h k := by
      intro k hk2 hkN
      have hL_eq : L N h k = (1 - B / (N : ℝ)) * L N (mrcaTime N) k -
          (L N (fN N) k + 4 * A * L N (uN N) k) := by
        simp only [h, L_sub, L_add, L_const_mul]
      rw [hL_eq, L_mrcaTime N k hk2 hkN]
      have hLf := (abs_le.mp (L_fN_bound N k (by omega) hk2 hkN)).2
      have hLu := L_uN_le N k (by omega) hkN
      have h4A : 4 * A * L N (uN N) k ≤ -(A * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hLu (by positivity : (0 : ℝ) ≤ 4 * A)
        linarith [show 4 * A * -((k : ℝ) * ((k : ℝ) - 1) / (4 * (N : ℝ) ^ 2)) =
          -(A * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2)) by ring]
      linarith
    have hNle := le_of_L_nonneg N h h1 hL N (by omega) (le_refl N)
    simp only [h] at hNle
    linarith
  -- Lower bound on mrcaTime N k
  have hlb : fN N N - 4 * A * uN N N ≤ (1 + B / (N : ℝ)) * mrcaTime N N := by
    let h : ℕ → ℝ := fun k => (fN N k - 4 * A * uN N k) - (1 + B / (N : ℝ)) * mrcaTime N k
    have h1 : h 1 ≤ 0 := by simp [h, mrcaTime_one, fN_one, uN_one]
    have hL : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ L N h k := by
      intro k hk2 hkN
      have hL_eq : L N h k = (L N (fN N) k - 4 * A * L N (uN N) k) -
          (1 + B / (N : ℝ)) * L N (mrcaTime N) k := by
        simp only [h, L_sub, L_const_mul]
      rw [hL_eq, L_mrcaTime N k hk2 hkN]
      have hLf := (abs_le.mp (L_fN_bound N k (by omega) hk2 hkN)).1
      have hLu := L_uN_le N k (by omega) hkN
      have h4A : 4 * A * L N (uN N) k ≤ -(A * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hLu (by positivity : (0 : ℝ) ≤ 4 * A)
        linarith [show 4 * A * -((k : ℝ) * ((k : ℝ) - 1) / (4 * (N : ℝ) ^ 2)) =
          -(A * ((k : ℝ) * ((k : ℝ) - 1) / (N : ℝ) ^ 2)) by ring]
      linarith
    have hNle := le_of_L_nonneg N h h1 hL N (by omega) (le_refl N)
    simp only [h] at hNle
    linarith
  -- Evaluate fN N N and uN N N
  have hfN_eq : fN N N = 2 * (N : ℝ) - Real.log N / 3 - 2 := by
    have hNne : N ≠ 0 := by omega
    simp only [fN, hNne, ite_false]
    field_simp [hN0]; ring
  have huN_le : uN N N ≤ 1 := by
    simp only [uN]; rw [div_le_one hNpos]; linarith
  have huN_nn : 0 ≤ uN N N := by
    simp only [uN]; apply div_nonneg _ (le_of_lt hNpos)
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hfN_le : fN N N ≤ 2 * (N : ℝ) := by
    rw [hfN_eq]
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hfN_nn : 0 ≤ fN N N := by
    rw [hfN_eq]
    have hlog : Real.log N ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hNpos
    have : (4001 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1mBN : (1 / 2 : ℝ) ≤ 1 - B / (N : ℝ) := by linarith
  have h1pBN : (1 : ℝ) ≤ 1 + B / (N : ℝ) := by
    have : 0 ≤ B / (N : ℝ) := by positivity
    linarith
  have hub2 : mrcaTime N N - fN N N ≤ 4 * B + 8 * A := by
    have h1 : (1 - B / (N : ℝ)) * (mrcaTime N N - fN N N) ≤ (B / (N : ℝ)) * fN N N + 4 * A * uN N N := by
      linarith
    have h2 : (B / (N : ℝ)) * fN N N ≤ 2 * B := by
      have := mul_le_mul_of_nonneg_left hfN_le (by positivity : 0 ≤ B / (N : ℝ))
      have heq : (B / (N : ℝ)) * (2 * (N : ℝ)) = 2 * B := by field_simp [hN0]
      linarith
    have h3 : 4 * A * uN N N ≤ 4 * A := by nlinarith
    have h4 : (1 - B / (N : ℝ)) * (mrcaTime N N - fN N N) ≤ 2 * B + 4 * A := by linarith
    by_cases hpos : 0 ≤ mrcaTime N N - fN N N
    · nlinarith
    · linarith
  have hlb2 : fN N N - mrcaTime N N ≤ 2 * B + 4 * A := by
    have h1 : (1 + B / (N : ℝ)) * (fN N N - mrcaTime N N) ≤ (B / (N : ℝ)) * fN N N + 4 * A * uN N N := by
      linarith
    have h2 : (B / (N : ℝ)) * fN N N ≤ 2 * B := by
      have := mul_le_mul_of_nonneg_left hfN_le (by positivity : 0 ≤ B / (N : ℝ))
      have heq : (B / (N : ℝ)) * (2 * (N : ℝ)) = 2 * B := by field_simp [hN0]
      linarith
    have h3 : 4 * A * uN N N ≤ 4 * A := by nlinarith
    have h4 : (1 + B / (N : ℝ)) * (fN N N - mrcaTime N N) ≤ 2 * B + 4 * A := by linarith
    by_cases hpos : 0 ≤ fN N N - mrcaTime N N
    · nlinarith
    · linarith
  rw [abs_le]
  constructor <;> linarith

end OMA.P_mo_356587

theorem OMA.solution : type_of% @OMA.S_mo_356587.main := by
  let S : Finset ℕ := Finset.range 4001
  let g : ℕ → ℝ := fun N => |mrcaTime N N - (2 * (N : ℝ) - Real.log N / 3)|
  let C0 : ℝ := S.sup' ⟨0, Finset.mem_range.mpr (by norm_num)⟩ g
  refine ⟨max C0 2000000000, ?_⟩
  intro N hN
  by_cases hbig : 4001 ≤ N
  · exact le_trans (OMA.P_mo_356587.mrcaTime_asymp_large N hbig) (le_max_right _ _)
  · have hmem : N ∈ S := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.le_sup' g hmem) (le_max_left _ _)
