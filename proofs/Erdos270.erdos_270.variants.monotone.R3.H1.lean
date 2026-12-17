import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R3

open Filter Erdos270

namespace OMA.P_Erdos270_erdos_270_variants_monotone_R3_H1

private noncomputable def termR (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

private def termQ (f : ℕ → ℕ) (n : ℕ) : ℚ :=
  (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℚ))⁻¹

private lemma termQ_cast (f : ℕ → ℕ) (n : ℕ) :
    ((termQ f n : ℚ) : ℝ) = termR f n := by
  simp [termQ, termR]

private lemma summable_termR {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Summable (termR f) := by
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ f (n + 1) :=
    (hf.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 2)
  have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev, eventually_ge_atTop 1] with n hfn hn1
  have hpos : (0 : ℝ) < ∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ) :=
    Finset.prod_pos fun i hi => by
      have := (Finset.mem_Icc.mp hi).1
      exact_mod_cast (by omega : 0 < i)
  rw [termR, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hsub : ({n + 2, n + 3} : Finset ℕ) ⊆ Finset.Icc (n + 2) (n + 1 + f (n + 1)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    rcases hi with rfl | rfl <;> omega
  have hprod_nat : (n + 2) * (n + 3) ≤
      ∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), i := by
    have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := fun i => i) hsub fun i hi _ => by
      have := (Finset.mem_Icc.mp hi).1; omega
    simpa [Finset.prod_pair (by omega : n + 2 ≠ n + 3)] using hle
  have hprod_ge : ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) ≤
      ∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul]
    exact_mod_cast hprod_nat
  have hsq : (n : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact inv_anti₀ hn2_pos (hsq.trans hprod_ge)

private lemma series_eq_add_finset_diff {f g : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    {N : ℕ} (heq : ∀ n, N ≤ n → f (n + 1) = g (n + 1)) :
    series f = series g +
      ∑ n ∈ Finset.range N, (termR f n - termR g n) := by
  have hsf : Summable (termR f) := summable_termR hf
  have hsg : Summable (termR g) := summable_termR hg
  have hdiff : ∑' n : ℕ, (termR f n - termR g n) =
      ∑ n ∈ Finset.range N, (termR f n - termR g n) := by
    refine tsum_eq_sum fun n hn => ?_
    have hge : N ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    simp [termR, heq n hge]
  have hsub : series f - series g = ∑' n : ℕ, (termR f n - termR g n) :=
    (hsf.tsum_sub hsg).symm
  linarith

private lemma prod_Icc_eq_ascFactorial (a k : ℕ) :
    ∏ i ∈ Finset.Icc (a + 1) (a + k), i = (a + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.prod_Icc_succ_top (by omega),
      ih, Nat.ascFactorial_succ, mul_comm]
    congr 1
    omega

private lemma factorial_dvd_prod_Icc (a k : ℕ) :
    k.factorial ∣ ∏ i ∈ Finset.Icc (a + 1) (a + k), i := by
  rw [prod_Icc_eq_ascFactorial]
  exact ⟨(a + k).choose k, Nat.ascFactorial_eq_factorial_mul_choose a k⟩

private lemma termQ_sub_pred {N k : ℕ} (hk : 3 ≤ k) :
    (∏ i ∈ Finset.Icc (N + 1) (N + (k - 1)), (i : ℚ))⁻¹ -
      (∏ i ∈ Finset.Icc (N + 1) (N + k), (i : ℚ))⁻¹ =
    (((∏ i ∈ Finset.Icc (N + 1) (N + (k - 2)), i) * (N + k) : ℕ) : ℚ)⁻¹ := by
  set P : ℕ := ∏ i ∈ Finset.Icc (N + 1) (N + (k - 2)), i
  have hPpos : 0 < P := Finset.prod_pos fun i hi => by
    have := (Finset.mem_Icc.mp hi).1; omega
  have h1 : ∏ i ∈ Finset.Icc (N + 1) (N + (k - 1)), i = P * (N + k - 1) := by
    rw [show N + (k - 1) = (N + (k - 2)) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega)]
    congr 1
    omega
  have h2 : ∏ i ∈ Finset.Icc (N + 1) (N + k), i = P * (N + k - 1) * (N + k) := by
    conv_lhs => rw [show N + k = (N + (k - 1)) + 1 by omega]
    rw [Finset.prod_Icc_succ_top (by omega), h1]
    congr 1
    omega
  have h1q : (∏ i ∈ Finset.Icc (N + 1) (N + (k - 1)), (i : ℚ)) =
      (P : ℚ) * ((N + k - 1 : ℕ) : ℚ) := by
    rw [← Nat.cast_prod, h1, Nat.cast_mul]
  have h2q : (∏ i ∈ Finset.Icc (N + 1) (N + k), (i : ℚ)) =
      (P : ℚ) * ((N + k - 1 : ℕ) : ℚ) * ((N + k : ℕ) : ℚ) := by
    rw [← Nat.cast_prod, h2, Nat.cast_mul, Nat.cast_mul]
  have hPne : (P : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have h1ne : ((N + k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : N + k - 1 ≠ 0)
  have h2ne : ((N + k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : N + k ≠ 0)
  rw [h1q, h2q]
  push_cast
  have hsub : ((N + k : ℕ) : ℚ) - 1 = ((N + k - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N + k), Nat.cast_one]
  field_simp [hPne, h1ne, h2ne]
  push_cast at hsub ⊢
  linarith

private lemma dvd_den_add_inv {q₀ : ℚ} {M D : ℕ} (hDpos : 0 < D)
    (hMD : M * q₀.den ∣ D) :
    M ∣ (q₀ + (D : ℚ)⁻¹).den := by
  obtain ⟨t, ht⟩ := hMD
  set q : ℚ := q₀ + (D : ℚ)⁻¹
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hq0_den_ne : (q₀.den : ℚ) ≠ 0 := by exact_mod_cast q₀.den_pos.ne'
  have hq_den_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hmulQ : (q.num : ℚ) * (D : ℚ) = (q.den : ℚ) * (q₀.num * ((M * t : ℕ) : ℚ) + 1) := by
    have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have h2 : q₀ = (q₀.num : ℚ) / (q₀.den : ℚ) := (Rat.num_div_den q₀).symm
    have hD_eq : (D : ℚ) = (q₀.den : ℚ) * ((M * t : ℕ) : ℚ) := by
      rw [ht]
      push_cast
      ring
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (q₀.num : ℚ) / (q₀.den : ℚ) + (D : ℚ)⁻¹ := by
      rw [← h1, ← h2]
    have hcalc : ((q₀.num : ℚ) / (q₀.den : ℚ) + (D : ℚ)⁻¹) * (D : ℚ) =
        q₀.num * ((M * t : ℕ) : ℚ) + 1 := by
      rw [add_mul, inv_mul_cancel₀ hDne, hD_eq]
      field_simp [hq0_den_ne]
    calc
      (q.num : ℚ) * (D : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (D : ℚ) * (q.den : ℚ) := by
        field_simp [hq_den_ne]
      _ = ((q₀.num : ℚ) / (q₀.den : ℚ) + (D : ℚ)⁻¹) * (D : ℚ) * (q.den : ℚ) := by rw [hq_eq]
      _ = (q₀.num * ((M * t : ℕ) : ℚ) + 1) * (q.den : ℚ) := by rw [hcalc]
      _ = (q.den : ℚ) * (q₀.num * ((M * t : ℕ) : ℚ) + 1) := by ring
  have hmulZ : q.num * (D : ℤ) = (q.den : ℤ) * (q₀.num * (M * t : ℤ) + 1) := by
    exact_mod_cast hmulQ
  have hcop : IsCoprime (M : ℤ) (q₀.num * (M * t : ℤ) + 1) := by
    refine ⟨-(q₀.num * (t : ℤ)), 1, ?_⟩
    ring
  have hMdvd : (M : ℤ) ∣ (q.den : ℤ) * (q₀.num * (M * t : ℤ) + 1) := by
    rw [← hmulZ]
    refine dvd_mul_of_dvd_right ?_ q.num
    exact_mod_cast (dvd_trans (dvd_mul_right M q₀.den) ⟨t, ht⟩)
  have hMdvd_den : (M : ℤ) ∣ (q.den : ℤ) := hcop.dvd_of_dvd_mul_right hMdvd
  exact Int.natCast_dvd_natCast.mp hMdvd_den

end OMA.P_Erdos270_erdos_270_variants_monotone_R3_H1

open OMA.P_Erdos270_erdos_270_variants_monotone_R3_H1

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R3.H1 := by
  classical
  intro g hg_mono hg_tend y hy M hM
  -- Step 1: Normalize f₀ so that f₀ 1 = 2 while agreeing with g eventually
  let f₀ : ℕ → ℕ := fun k => if k ≤ 1 then 2 else max 2 (g k)
  have hf₀_one : f₀ 1 = 2 := by simp [f₀]
  have hf₀_mono : Monotone f₀ := by
    intro a b hab
    dsimp [f₀]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact le_max_left 2 (g b)
    · omega
    · exact max_le_max_left 2 (hg_mono hab)
  have hf₀_tend : Tendsto f₀ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hg_tend
    filter_upwards [eventually_ge_atTop 2] with k hk
    dsimp [f₀]
    rw [if_neg (by omega)]
    exact le_max_right 2 (g k)
  obtain ⟨N₀, hN₀⟩ := (hg_tend.eventually (eventually_ge_atTop 2)).exists_forall_of_atTop
  have hf₀_eq : ∀ n, N₀ + 1 ≤ n → f₀ (n + 1) = g (n + 1) := by
    intro n hn
    dsimp [f₀]
    rw [if_neg (by omega), max_eq_right (hN₀ (n + 1) (by omega))]
  let q₀ : ℚ := y + ∑ n ∈ Finset.range (N₀ + 1), (termQ f₀ n - termQ g n)
  have hser₀ : series f₀ = (q₀ : ℝ) := by
    rw [series_eq_add_finset_diff hf₀_tend hg_tend hf₀_eq, hy]
    simp only [q₀, Rat.cast_add, Rat.cast_sum, Rat.cast_sub, termQ_cast]
  -- Step 2: Pick the least index N ≥ 2 with f₀ N ≥ M * q₀.den + 2
  set B : ℕ := M * q₀.den + 2
  have hex : ∃ n : ℕ, 2 ≤ n ∧ B ≤ f₀ n := by
    obtain ⟨K, hK⟩ := (hf₀_tend.eventually (eventually_ge_atTop B)).exists_forall_of_atTop
    exact ⟨max 2 K, le_max_left _ _, hK (max 2 K) (le_max_right _ _)⟩
  let N : ℕ := Nat.find hex
  have hN_spec : 2 ≤ N ∧ B ≤ f₀ N := Nat.find_spec hex
  have hN_ge2 : 2 ≤ N := hN_spec.1
  have hB_le : B ≤ f₀ N := hN_spec.2
  have hprev_lt : f₀ (N - 1) < f₀ N := by
    by_cases hN2 : N = 2
    · rw [hN2] at hB_le ⊢
      have h1 : f₀ (2 - 1) = 2 := hf₀_one
      have hB3 : 3 ≤ B := by
        have := Nat.mul_pos hM q₀.den_pos
        dsimp [B]; omega
      omega
    · have hmin := Nat.find_min hex (show N - 1 < N by omega)
      have hnot : ¬ B ≤ f₀ (N - 1) := fun h => hmin ⟨by omega, h⟩
      omega
  -- Step 3: Decrease f₀ at the single jump index N by 1
  let f : ℕ → ℕ := fun n => if n = N then f₀ N - 1 else f₀ n
  have hf_one : f 1 = 2 := by
    simp [f, show (1 : ℕ) ≠ N by omega, hf₀_one]
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp [f]
    split_ifs with ha hb hb
    · exact le_rfl
    · subst ha
      exact (Nat.sub_le _ _).trans (hf₀_mono hab)
    · subst hb
      have ha' : a ≤ N - 1 := by omega
      have := hf₀_mono ha'
      omega
    · exact hf₀_mono hab
  have hf_tend : Tendsto f atTop atTop := by
    refine hf₀_tend.congr' ?_
    filter_upwards [eventually_gt_atTop N] with n hn
    simp [f, ne_of_gt hn]
  have hf_eq : ∀ n, N ≤ n → f (n + 1) = f₀ (n + 1) := by
    intro n hn
    simp [f, show n + 1 ≠ N by omega]
  set k : ℕ := f₀ N
  have hk3 : 3 ≤ k := by
    have := Nat.mul_pos hM q₀.den_pos
    dsimp [k, B] at hB_le ⊢
    omega
  set P : ℕ := ∏ i ∈ Finset.Icc (N + 1) (N + (k - 2)), i
  set D : ℕ := P * (N + k)
  have hPpos : 0 < P := Finset.prod_pos fun i hi => by
    have := (Finset.mem_Icc.mp hi).1; omega
  have hDpos : 0 < D := Nat.mul_pos hPpos (by omega)
  have hMD : M * q₀.den ∣ D := by
    have h1 : M * q₀.den ∣ (k - 2).factorial :=
      Nat.dvd_factorial (Nat.mul_pos hM q₀.den_pos) (by dsimp [k, B] at hB_le ⊢; omega)
    have h2 : (k - 2).factorial ∣ P := factorial_dvd_prod_Icc N (k - 2)
    exact dvd_trans (dvd_trans h1 h2) (dvd_mul_right P (N + k))
  let q : ℚ := q₀ + (D : ℚ)⁻¹
  refine ⟨f, hf_mono, hf_tend, hf_one, q, ?_, dvd_den_add_inv hDpos hMD⟩
  rw [series_eq_add_finset_diff hf_tend hf₀_tend hf_eq, hser₀]
  have hsum : ∑ n ∈ Finset.range N, (termR f n - termR f₀ n) =
      termR f (N - 1) - termR f₀ (N - 1) := by
    refine Finset.sum_eq_single (N - 1) ?_ ?_
    · intro b hb hne
      have hbn : b + 1 ≠ N := by
        have := Finset.mem_range.mp hb
        omega
      simp [termR, f, hbn]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [hsum]
  have hdiffQ : termQ f (N - 1) - termQ f₀ (N - 1) = (D : ℚ)⁻¹ := by
    unfold termQ
    have hN1 : N - 1 + 1 = N := by omega
    have hN2 : N - 1 + 2 = N + 1 := by omega
    rw [hN1, hN2]
    have hfN : f N = k - 1 := by simp [f, k]
    rw [hfN]
    exact termQ_sub_pred hk3
  have hdiffR : termR f (N - 1) - termR f₀ (N - 1) = ((D : ℚ)⁻¹ : ℝ) := by
    rw [← termQ_cast, ← termQ_cast, ← Rat.cast_sub, hdiffQ]
    simp
  rw [hdiffR]
  simp [q]
