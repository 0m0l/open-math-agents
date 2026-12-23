import OMAStatements.S_mo_121416

open OMA.S_mo_121416

namespace Ex121416

noncomputable def a (j : ℕ) : ℝ := 4 ^ (j + 2)
noncomputable def s (j : ℕ) : ℝ := ((j : ℝ) + 1) / a j

lemma a_ge (j : ℕ) : (16 : ℝ) ≤ a j := by
  unfold a
  calc (16 : ℝ) = 4 ^ 2 := by norm_num
    _ ≤ 4 ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma a_pos (j : ℕ) : 0 < a j := by linarith [a_ge j]

lemma a_mul (j k : ℕ) (h : j < k) : 4 * a j ≤ a k := by
  unfold a
  calc 4 * (4 : ℝ) ^ (j + 2) = 4 ^ (j + 3) := by ring
    _ ≤ 4 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma s_nonneg (j : ℕ) : 0 ≤ s j := by
  unfold s
  have := a_pos j
  positivity

lemma summable_s : Summable s := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(1 / 4 : ℝ)‖ < 1 by norm_num)
  have h2 : Summable fun j : ℕ => (1 / 4 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h1.add h2).mul_left (1 / 16)
  refine h3.congr fun j => ?_
  unfold s a
  rw [pow_add]
  have h4 : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination 16 * h4

noncomputable def t (j : ℕ) (z : ℂ) : ℂ := z * (z - 2 * (a j : ℂ)) / ((a j : ℂ) ^ 2 - 1)

noncomputable def E (j : ℕ) (z : ℂ) : ℂ := (1 + t j z) ^ (j + 1)

noncomputable def F (z : ℂ) : ℂ := ∏' j, E j z

lemma norm_t_le (j : ℕ) (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) (hR : R ≤ a j) :
    ‖t j z‖ ≤ 6 * R / a j := by
  have ha := a_ge j
  have hc : ((a j : ℂ) ^ 2 - 1) = ((a j ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  have hpos : 0 < a j ^ 2 - 1 := by nlinarith
  unfold t
  rw [norm_div, hc, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_mul]
  have h2 : ‖z - 2 * (a j : ℂ)‖ ≤ 3 * a j := by
    calc ‖z - 2 * (a j : ℂ)‖ ≤ ‖z‖ + ‖2 * (a j : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + 2 * a j := by
        congr 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        simp
      _ ≤ 3 * a j := by linarith
  have h0 : 0 ≤ R := le_trans (norm_nonneg _) hz
  rw [div_le_div_iff₀ hpos (by linarith)]
  have h3 : ‖z‖ * ‖z - 2 * (a j : ℂ)‖ ≤ R * (3 * a j) :=
    mul_le_mul hz h2 (norm_nonneg _) h0
  have h4 := mul_le_mul_of_nonneg_right h3 (a_pos j).le
  nlinarith [mul_nonneg h0 (by nlinarith : 0 ≤ a j ^ 2 - 2)]

lemma pow_sub_one_norm (w : ℂ) (n : ℕ) : ‖(1 + w) ^ n - 1‖ ≤ (1 + ‖w‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 + w) ^ (n + 1) - 1 = (1 + w) * ((1 + w) ^ n - 1) + w := by ring
    rw [e]
    calc ‖(1 + w) * ((1 + w) ^ n - 1) + w‖
        ≤ ‖(1 + w) * ((1 + w) ^ n - 1)‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (1 + ‖w‖) * ((1 + ‖w‖) ^ n - 1) + ‖w‖ := by
        rw [norm_mul]
        have h1 : ‖1 + w‖ ≤ 1 + ‖w‖ := by
          calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
            _ = 1 + ‖w‖ := by simp
        have h2 : 0 ≤ ‖(1 + w) ^ n - 1‖ := norm_nonneg _
        have := mul_le_mul h1 ih h2 (by positivity)
        linarith
      _ = (1 + ‖w‖) ^ (n + 1) - 1 := by ring

lemma tendsto_s : Filter.Tendsto s Filter.atTop (nhds 0) := summable_s.tendsto_atTop_zero

lemma E_sub_one_bound (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ j in Filter.atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖E j z - 1‖ ≤ 12 * R * s j := by
  have hev : ∀ᶠ j in Filter.atTop, 6 * R * s j ≤ 1 := by
    have h := (tendsto_s.const_mul (6 * R))
    simp only [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
  filter_upwards [hev] with j hj z hz
  have ha := a_ge j
  have hsj : s j = ((j : ℝ) + 1) / a j := rfl
  have hRa : R ≤ a j := by
    have h1 : 6 * R * (((j : ℝ) + 1) / a j) ≤ 1 := by rw [← hsj]; exact hj
    rw [← mul_div_assoc, div_le_one (a_pos j)] at h1
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have ht := norm_t_le j z R hz hRa
  set x := ‖t j z‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hNx : ((j + 1 : ℕ) : ℝ) * x ≤ 6 * R * s j := by
    have : ((j + 1 : ℕ) : ℝ) * (6 * R / a j) = 6 * R * s j := by
      rw [hsj]; push_cast; ring
    calc ((j + 1 : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) * (6 * R / a j) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 6 * R * s j := this
  have hNx1 : ((j + 1 : ℕ) : ℝ) * x ≤ 1 := hNx.trans hj
  unfold E
  calc ‖(1 + t j z) ^ (j + 1) - 1‖ ≤ (1 + x) ^ (j + 1) - 1 := pow_sub_one_norm _ _
    _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) * x) - 1 := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h2 : (1 + x) ^ (j + 1) ≤ Real.exp x ^ (j + 1) :=
        pow_le_pow_left₀ (by linarith) h1 _
      rw [← Real.exp_nat_mul] at h2
      linarith
    _ ≤ 2 * (((j + 1 : ℕ) : ℝ) * x) := by
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * x := mul_nonneg (by positivity) hx0
      have h := Real.abs_exp_sub_one_le (x := ((j + 1 : ℕ) : ℝ) * x)
        (by rw [abs_of_nonneg hnn]; exact hNx1)
      rw [abs_of_nonneg hnn] at h
      exact (le_abs_self _).trans h
    _ ≤ 12 * R * s j := by linarith


lemma E_cont (j : ℕ) : Continuous (E j) := by
  unfold E t
  fun_prop

lemma E_diff (j : ℕ) : Differentiable ℂ (E j) := by
  unfold E t
  fun_prop

lemma summable_norm_E (z : ℂ) : Summable fun j => ‖E j z - 1‖ := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun j => 12 * ‖z‖ * s j)
    (summable_s.mul_left _) ?_
  filter_upwards [E_sub_one_bound ‖z‖ (norm_nonneg _)] with j hj
  rw [norm_norm]
  exact hj z le_rfl

lemma multipliable_E (z : ℂ) : Multipliable fun j => E j z := by
  have := multipliable_one_add_of_summable (f := fun j => E j z - 1) (summable_norm_E z)
  simpa using this

lemma hasProd_loc : HasProdLocallyUniformlyOn (fun j z => E j z) F Set.univ := by
  have key : HasProdLocallyUniformlyOn (fun n z => 1 + (E n z - 1))
      (fun z => ∏' i, (1 + (E i z - 1))) Set.univ := by
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    refine (summable_s.mul_left (12 * max R 0)).hasProdUniformlyOn_nat_one_add hK ?_
      (fun j => ((E_cont j).sub continuous_const).continuousOn)
    filter_upwards [E_sub_one_bound (max R 0) hR0] with j hj z hz
    have := hj z ((hR z hz).trans (le_max_left _ _))
    calc ‖E j z - 1‖ ≤ 12 * max R 0 * s j := this
      _ = 12 * max R 0 * s j := rfl
  have hF : F = fun z => ∏' i, E i z := rfl
  rw [hF]
  simpa using key

lemma F_diff : Differentiable ℂ F := by
  have h := hasProd_loc.tendstoLocallyUniformlyOn_finsetRange
  have h2 : DifferentiableOn ℂ F Set.univ :=
    h.differentiableOn (Filter.Eventually.of_forall fun n => by
      simpa [Finset.prod_fn] using
        (DifferentiableOn.finsetProd (u := Finset.range n) (f := fun j => E j)
          (s := Set.univ) fun j _ => (E_diff j).differentiableOn)) isOpen_univ
  exact differentiableOn_univ.1 h2

lemma F_tendsto (z : ℂ) :
    Filter.Tendsto (fun n => ∏ j ∈ Finset.range n, E j z) Filter.atTop (nhds (F z)) :=
  (multipliable_E z).hasProd.tendsto_prod_nat

lemma one_add_t_eq (j : ℕ) (z : ℂ) :
    1 + t j z = (1 - z / ((a j : ℂ) + 1)) * (1 - z / ((a j : ℂ) - 1)) := by
  have ha := a_ge j
  have h1 : (a j : ℂ) + 1 ≠ 0 := by
    have : (a j + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h2 : (a j : ℂ) - 1 ≠ 0 := by
    have : (a j - 1 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have h3 : (a j : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (a j ^ 2 - 1 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  unfold t
  field_simp
  ring

lemma norm_one_add_t_le (j : ℕ) (z : ℂ) : ‖1 + t j z‖ ≤ Real.exp (3 * ‖z‖ / a j) := by
  have ha := a_ge j
  rw [one_add_t_eq, norm_mul]
  have hb : ∀ c : ℝ, 1 ≤ c → ‖1 - z / (c : ℂ)‖ ≤ Real.exp (‖z‖ / c) := by
    intro c hc
    calc ‖1 - z / (c : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖z / (c : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ / c := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        simp
      _ ≤ Real.exp (‖z‖ / c) := by linarith [Real.add_one_le_exp (‖z‖ / c)]
  have e1 := hb (a j + 1) (by linarith)
  have e2 := hb (a j - 1) (by linarith)
  push_cast at e1 e2
  calc ‖1 - z / ((a j : ℂ) + 1)‖ * ‖1 - z / ((a j : ℂ) - 1)‖
      ≤ Real.exp (‖z‖ / (a j + 1)) * Real.exp (‖z‖ / (a j - 1)) :=
        mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (‖z‖ / (a j + 1) + ‖z‖ / (a j - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (3 * ‖z‖ / a j) := by
      apply Real.exp_le_exp.2
      have h1 : 0 < a j - 1 := by linarith
      have h2 : 0 < a j + 1 := by linarith
      have h3 : ‖z‖ / (a j + 1) + ‖z‖ / (a j - 1) = ‖z‖ * (2 * a j) / ((a j + 1) * (a j - 1)) := by
        field_simp
        ring
      rw [h3, div_le_div_iff₀ (by positivity) (a_pos j)]
      have := norm_nonneg z
      nlinarith [mul_nonneg this (by nlinarith : 0 ≤ a j ^ 2 - 3)]

lemma norm_E_le (j : ℕ) (z : ℂ) : ‖E j z‖ ≤ Real.exp (3 * ‖z‖ * s j) := by
  unfold E
  rw [norm_pow]
  calc ‖1 + t j z‖ ^ (j + 1) ≤ Real.exp (3 * ‖z‖ / a j) ^ (j + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_one_add_t_le j z) _
    _ = Real.exp (3 * ‖z‖ * s j) := by
      rw [← Real.exp_nat_mul]
      congr 1
      unfold s
      push_cast
      ring

noncomputable def T : ℝ := ∑' j, s j

lemma norm_F_le (z : ℂ) : ‖F z‖ ≤ Real.exp (3 * T * ‖z‖) := by
  have hlim := (F_tendsto z).norm
  refine le_of_tendsto' hlim fun n => ?_
  rw [norm_prod]
  calc ∏ j ∈ Finset.range n, ‖E j z‖ ≤ ∏ j ∈ Finset.range n, Real.exp (3 * ‖z‖ * s j) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_E_le j z
    _ = Real.exp (3 * ‖z‖ * ∑ j ∈ Finset.range n, s j) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (3 * T * ‖z‖) := by
        apply Real.exp_le_exp.2
        have h1 : ∑ j ∈ Finset.range n, s j ≤ T :=
          Summable.sum_le_tsum _ (fun j _ => s_nonneg j) summable_s
        nlinarith [norm_nonneg z]

noncomputable def rho (j : ℕ) (x : ℝ) : ℝ := ((a j - x) ^ 2 - 1) / (a j ^ 2 - 1)

lemma den_pos (j : ℕ) : 0 < a j ^ 2 - 1 := by
  have := a_ge j
  nlinarith

lemma E_ofReal (j : ℕ) (x : ℝ) : E j (x : ℂ) = (((rho j x) ^ (j + 1) : ℝ) : ℂ) := by
  have hne : (a j : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (a j ^ 2 - 1 : ℝ) ≠ 0 := (den_pos j).ne'
    exact_mod_cast this
  have h : 1 + t j (x : ℂ) = ((rho j x : ℝ) : ℂ) := by
    unfold t rho
    push_cast
    field_simp
    ring
  unfold E
  rw [h]
  push_cast
  rfl

lemma norm_E_real (j : ℕ) (x : ℝ) : ‖E j (x : ℂ)‖ = |rho j x| ^ (j + 1) := by
  rw [E_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_pow]

lemma diff_ge (j k : ℕ) (h : j ≠ k) : 3 / 4 * a j ≤ |a j - a k| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have := a_mul j k hlt
    have h2 := a_pos j
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have := a_mul k j hgt
    have h2 := a_pos k
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma diff_ge12 (j k : ℕ) (h : j ≠ k) : 12 ≤ |a j - a k| := by
  have := diff_ge j k h
  have := a_ge j
  linarith

lemma num_pos (j k : ℕ) (h : j ≠ k) (u : ℝ) (hu : |u| ≤ 1 / 2) :
    1 < (a j - (a k + u)) ^ 2 := by
  have h12 := diff_ge12 j k h
  have e : a j - (a k + u) = (a j - a k) - u := by ring
  have h1 : |a j - a k| - |u| ≤ |(a j - a k) - u| := abs_sub_abs_le_abs_sub _ _
  rw [e, ← sq_abs]
  nlinarith [abs_nonneg ((a j - a k) - u), abs_nonneg u]

lemma num_pos0 (j k : ℕ) (h : j ≠ k) : 1 < (a j - a k) ^ 2 := by
  have h12 := diff_ge12 j k h
  rw [← sq_abs]
  nlinarith

lemma rho_pos (j k : ℕ) (h : j ≠ k) (u : ℝ) (hu : |u| ≤ 1 / 2) : 0 < rho j (a k + u) := by
  unfold rho
  exact div_pos (by linarith [num_pos j k h u hu]) (den_pos j)

lemma rho_pos0 (j k : ℕ) (h : j ≠ k) : 0 < rho j (a k) := by
  unfold rho
  exact div_pos (by linarith [num_pos0 j k h]) (den_pos j)

lemma rho_ratio (j k : ℕ) (h : j ≠ k) (u : ℝ) (hu : |u| ≤ 1 / 2) :
    rho j (a k + u) ≤ rho j (a k) * (1 + 2 / |a j - a k|) := by
  have h12 := diff_ge12 j k h
  set D := a j - a k with hD
  set d := |D| with hd
  have hd0 : 0 < d := by linarith
  have e : a j - (a k + u) = D - u := by rw [hD]; ring
  have hDsq : D ^ 2 = d ^ 2 := (sq_abs D).symm
  have hDu : |D * u| ≤ d * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have hDu' : D * u ≤ d * (1 / 2) := (le_abs_self _).trans hDu
  have hDu'' : -(d * (1 / 2)) ≤ D * u := by
    have := neg_abs_le (D * u)
    linarith
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u]
  have key : (D - u) ^ 2 - 1 ≤ (D ^ 2 - 1) * (1 + 2 / d) := by
    have h1 : (D - u) ^ 2 - 1 ≤ (D ^ 2 - 1) + d + 1 / 4 := by nlinarith
    have h2 : d + 1 / 4 ≤ (D ^ 2 - 1) * (2 / d) := by
      rw [← mul_div_assoc, le_div_iff₀ hd0]
      rw [hDsq]
      nlinarith
    calc (D - u) ^ 2 - 1 ≤ (D ^ 2 - 1) + d + 1 / 4 := h1
      _ ≤ (D ^ 2 - 1) + (D ^ 2 - 1) * (2 / d) := by linarith
      _ = (D ^ 2 - 1) * (1 + 2 / d) := by ring
  unfold rho
  rw [e, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right key (den_pos j).le

lemma E_window_ne (j k : ℕ) (h : j ≠ k) (u : ℝ) (hu : |u| ≤ 1 / 2) :
    ‖E j ((a k + u : ℝ) : ℂ)‖ ≤ ‖E j ((a k : ℝ) : ℂ)‖ * Real.exp (8 / 3 * s j) := by
  rw [norm_E_real, norm_E_real, abs_of_pos (rho_pos j k h u hu), abs_of_pos (rho_pos0 j k h)]
  have hr := rho_ratio j k h u hu
  have hp := rho_pos0 j k h
  have h12 := diff_ge12 j k h
  have hdg := diff_ge j k h
  set d := |a j - a k| with hd
  have hd0 : 0 < d := by linarith
  have h1 : 0 ≤ rho j (a k + u) := (rho_pos j k h u hu).le
  have e1 : (1 + 2 / d) ≤ Real.exp (2 / d) := by linarith [Real.add_one_le_exp (2 / d)]
  have h2 : rho j (a k + u) ≤ rho j (a k) * Real.exp (2 / d) :=
    hr.trans (mul_le_mul_of_nonneg_left e1 hp.le)
  have h3 : rho j (a k + u) ^ (j + 1) ≤ (rho j (a k) * Real.exp (2 / d)) ^ (j + 1) :=
    pow_le_pow_left₀ h1 h2 _
  have h4 : 2 / d ≤ 8 / 3 / a j := by
    rw [div_le_div_iff₀ hd0 (a_pos j)]
    nlinarith [a_pos j]
  have h5 : Real.exp (2 / d) ^ (j + 1) ≤ Real.exp (8 / 3 * s j) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (8 / 3 * s j) = ((j + 1 : ℕ) : ℝ) * (8 / 3 / a j) := by
      unfold s
      push_cast
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc rho j (a k + u) ^ (j + 1) ≤ (rho j (a k) * Real.exp (2 / d)) ^ (j + 1) := h3
    _ = rho j (a k) ^ (j + 1) * Real.exp (2 / d) ^ (j + 1) := mul_pow _ _ _
    _ ≤ rho j (a k) ^ (j + 1) * Real.exp (8 / 3 * s j) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)

lemma E_window_eq (k : ℕ) (u : ℝ) (hu : |u| ≤ 1 / 2) :
    ‖E k ((a k + u : ℝ) : ℂ)‖ = (1 - u ^ 2) ^ (k + 1) * ‖E k ((a k : ℝ) : ℂ)‖ := by
  rw [norm_E_real, norm_E_real]
  have hden := den_pos k
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u]
  have e1 : rho k (a k + u) = (u ^ 2 - 1) / (a k ^ 2 - 1) := by
    unfold rho
    congr 1
    ring
  have e2 : rho k (a k) = (-1) / (a k ^ 2 - 1) := by
    unfold rho
    congr 1
    ring
  rw [e1, e2, abs_div, abs_div, abs_of_pos hden, abs_of_nonpos (by linarith),
    abs_neg, abs_one, div_pow, div_pow]
  have : -(u ^ 2 - 1) = 1 - u ^ 2 := by ring
  rw [this, one_pow]
  ring

lemma window_bound (k : ℕ) (u : ℝ) (hu : |u| ≤ 1 / 2) :
    ‖F ((a k + u : ℝ) : ℂ)‖ ≤
      ‖F ((a k : ℝ) : ℂ)‖ * ((1 - u ^ 2) ^ (k + 1) * Real.exp (8 / 3 * T)) := by
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u]
  have hx := (F_tendsto ((a k + u : ℝ) : ℂ)).norm
  have h0 := ((F_tendsto ((a k : ℝ) : ℂ)).norm).mul_const
    ((1 - u ^ 2) ^ (k + 1) * Real.exp (8 / 3 * T))
  refine le_of_tendsto_of_tendsto hx h0 ?_
  filter_upwards [Filter.eventually_gt_atTop k] with n hn
  rw [norm_prod, norm_prod]
  have hnn : 0 ≤ 1 - u ^ 2 := by linarith
  calc ∏ j ∈ Finset.range n, ‖E j ((a k + u : ℝ) : ℂ)‖
      ≤ ∏ j ∈ Finset.range n, (‖E j ((a k : ℝ) : ℂ)‖ *
          ((if j = k then (1 - u ^ 2) ^ (k + 1) else 1) * Real.exp (8 / 3 * s j))) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
        by_cases hj : j = k
        · subst hj
          rw [E_window_eq j u hu, if_pos rfl]
          have h1 : 1 ≤ Real.exp (8 / 3 * s j) := by
            apply Real.one_le_exp
            have := s_nonneg j
            positivity
          have h2 : 0 ≤ (1 - u ^ 2) ^ (j + 1) := pow_nonneg hnn _
          nlinarith [norm_nonneg (E j ((a j : ℝ) : ℂ)), mul_nonneg h2 (norm_nonneg (E j ((a j : ℝ) : ℂ)))]
        · rw [if_neg hj, one_mul]
          exact E_window_ne j k hj u hu
    _ = (∏ j ∈ Finset.range n, ‖E j ((a k : ℝ) : ℂ)‖) *
          ((1 - u ^ 2) ^ (k + 1) * ∏ j ∈ Finset.range n, Real.exp (8 / 3 * s j)) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_mul_distrib]
        rw [Finset.prod_ite_eq', if_pos (Finset.mem_range.2 hn)]
    _ ≤ (∏ j ∈ Finset.range n, ‖E j ((a k : ℝ) : ℂ)‖) *
          ((1 - u ^ 2) ^ (k + 1) * Real.exp (8 / 3 * T)) := by
        have h1 : ∏ j ∈ Finset.range n, Real.exp (8 / 3 * s j) ≤ Real.exp (8 / 3 * T) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
          apply Real.exp_le_exp.2
          have : ∑ j ∈ Finset.range n, s j ≤ T :=
            Summable.sum_le_tsum _ (fun j _ => s_nonneg j) summable_s
          linarith
        have h2 : 0 ≤ ∏ j ∈ Finset.range n, ‖E j ((a k : ℝ) : ℂ)‖ :=
          Finset.prod_nonneg fun _ _ => norm_nonneg _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hnn _)) h2

lemma rho_ne (j k : ℕ) : rho j (a k) ≠ 0 := by
  by_cases h : j = k
  · subst h
    unfold rho
    have : (a j - a j) ^ 2 - 1 = -1 := by ring
    rw [this]
    have := den_pos j
    exact div_ne_zero (by norm_num) this.ne'
  · exact (rho_pos0 j k h).ne'

lemma F_ne (k : ℕ) : F ((a k : ℝ) : ℂ) ≠ 0 := by
  have hF : F ((a k : ℝ) : ℂ) = ∏' j, (1 + (E j ((a k : ℝ) : ℂ) - 1)) := by
    simp [F]
  rw [hF]
  apply tprod_one_add_ne_zero_of_summable (f := fun j => E j ((a k : ℝ) : ℂ) - 1)
  · intro j
    simp only [add_sub_cancel]
    intro h0
    have h1 := norm_E_real j (a k)
    rw [h0, norm_zero] at h1
    have h2 : |rho j (a k)| ^ (j + 1) = 0 := h1.symm
    exact rho_ne j k (abs_eq_zero.1 ((pow_eq_zero_iff (Nat.succ_ne_zero j)).1 h2))
  · exact summable_norm_E _

lemma integral_bound (k : ℕ) :
    ∫ x in (a k - 1 / 2)..(a k + 1 / 2), ‖F (x : ℂ)‖ ≤
      ‖F ((a k : ℝ) : ℂ)‖ * Real.exp (8 / 3 * T) * Real.sqrt (Real.pi / ((k : ℝ) + 1)) := by
  set c := ‖F ((a k : ℝ) : ℂ)‖ * Real.exp (8 / 3 * T) with hc
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcont : Continuous fun x : ℝ => ‖F (x : ℂ)‖ :=
    (F_diff.continuous.comp Complex.continuous_ofReal).norm
  have hg : Continuous fun x : ℝ => c * Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) := by
    fun_prop
  have hmono : ∫ x in (a k - 1 / 2)..(a k + 1 / 2), ‖F (x : ℂ)‖ ≤
      ∫ x in (a k - 1 / 2)..(a k + 1 / 2), c * Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
    intro x hx
    have hu : |x - a k| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hw := window_bound k (x - a k) hu
    rw [add_sub_cancel] at hw
    refine hw.trans ?_
    have h1 : (1 - (x - a k) ^ 2) ^ (k + 1) ≤
        Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) := by
      have h2 : 1 - (x - a k) ^ 2 ≤ Real.exp (-(x - a k) ^ 2) := by
        linarith [Real.add_one_le_exp (-(x - a k) ^ 2)]
      have hnn : 0 ≤ 1 - (x - a k) ^ 2 := by
        nlinarith [abs_nonneg (x - a k), sq_abs (x - a k)]
      calc (1 - (x - a k) ^ 2) ^ (k + 1) ≤ Real.exp (-(x - a k) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ hnn h2 _
        _ = Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
    calc ‖F ((a k : ℝ) : ℂ)‖ * ((1 - (x - a k) ^ 2) ^ (k + 1) * Real.exp (8 / 3 * T))
        = (‖F ((a k : ℝ) : ℂ)‖ * Real.exp (8 / 3 * T)) * (1 - (x - a k) ^ 2) ^ (k + 1) := by
          ring
      _ ≤ c * Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hI : ∫ x in (a k - 1 / 2)..(a k + 1 / 2), Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2)
      ≤ Real.sqrt (Real.pi / ((k : ℝ) + 1)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hint : MeasureTheory.Integrable
        fun x : ℝ => Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) :=
      (integrable_exp_neg_mul_sq hN).comp_sub_right (a k)
    calc ∫ x in Set.Ioc (a k - 1 / 2) (a k + 1 / 2),
          Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2)
        ≤ ∫ x, Real.exp (-((k : ℝ) + 1) * (x - a k) ^ 2) :=
          MeasureTheory.setIntegral_le_integral hint
            (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      _ = ∫ x, Real.exp (-((k : ℝ) + 1) * x ^ 2) :=
          MeasureTheory.integral_sub_right_eq_self
            (fun x => Real.exp (-((k : ℝ) + 1) * x ^ 2)) (a k)
      _ = Real.sqrt (Real.pi / ((k : ℝ) + 1)) := integral_gaussian _
  have hc0 : 0 ≤ c := by positivity
  exact mul_le_mul_of_nonneg_left hI hc0

end Ex121416

theorem OMA.solution : type_of% @OMA.S_mo_121416.main := by
  refine ⟨Ex121416.F, Ex121416.F_diff, ⟨1, 3 * Ex121416.T, fun z => ?_⟩, ?_⟩
  · simpa using Ex121416.norm_F_le z
  · intro C
    set M := Real.exp (8 / 3 * Ex121416.T) with hM
    have hM0 : 0 < M := Real.exp_pos _
    set L := |C| * M + 1 with hL
    have hCM : 0 ≤ |C| * M := mul_nonneg (abs_nonneg C) hM0.le
    have hL1 : 1 ≤ L := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi * L ^ 2)
    refine ⟨Ex121416.a k, ?_⟩
    have hpos : 0 < ‖Ex121416.F ((Ex121416.a k : ℝ) : ℂ)‖ :=
      norm_pos_iff.2 (Ex121416.F_ne k)
    have hI := Ex121416.integral_bound k
    have hI0 : 0 ≤ ∫ x in (Ex121416.a k - 1 / 2)..(Ex121416.a k + 1 / 2),
        ‖Ex121416.F (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => norm_nonneg _
    have hN : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hs : Real.sqrt (Real.pi / ((k : ℝ) + 1)) < 1 / L := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ hN]
      have e : (1 / L) ^ 2 * ((k : ℝ) + 1) = ((k : ℝ) + 1) / L ^ 2 := by
        field_simp
      rw [e, lt_div_iff₀ (by positivity)]
      linarith
    have h1 : (|C| * M) * Real.sqrt (Real.pi / ((k : ℝ) + 1)) < 1 := by
      have h3 : (|C| * M) * Real.sqrt (Real.pi / ((k : ℝ) + 1)) ≤ (|C| * M) * (1 / L) :=
        mul_le_mul_of_nonneg_left hs.le hCM
      have h2 : (|C| * M) * (1 / L) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
      linarith
    calc C * ∫ x in (Ex121416.a k - 1 / 2)..(Ex121416.a k + 1 / 2), ‖Ex121416.F (x : ℂ)‖
        ≤ |C| * ∫ x in (Ex121416.a k - 1 / 2)..(Ex121416.a k + 1 / 2),
            ‖Ex121416.F (x : ℂ)‖ := mul_le_mul_of_nonneg_right (le_abs_self C) hI0
      _ ≤ |C| * (‖Ex121416.F ((Ex121416.a k : ℝ) : ℂ)‖ * M *
            Real.sqrt (Real.pi / ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hI (abs_nonneg C)
      _ = ‖Ex121416.F ((Ex121416.a k : ℝ) : ℂ)‖ *
            ((|C| * M) * Real.sqrt (Real.pi / ((k : ℝ) + 1))) := by ring
      _ < ‖Ex121416.F ((Ex121416.a k : ℝ) : ℂ)‖ := mul_lt_of_lt_one_right hpos h1
