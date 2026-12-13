import OMAReductions.R_oeis_a227578_R1

-- Step oeis-a227578.R1.H2
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open Filter Finset Complex
open scoped Topology

private theorem exp_quadratic (a : ℂ) :
    Tendsto (fun z : ℂ => (exp (z * a) - (1 + z * a)) / z ^ 2)
      (𝓝[≠] 0) (𝓝 (a ^ 2 / 2)) := by
  by_cases ha : a = 0
  · simp [ha]
  have ht := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  have hz : Tendsto (fun z : ℂ => z * a) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const a
  have h := ((ht.comp hz).mul_const (a ^ 2)).add_const (a ^ 2 / 2)
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hne
  change z ≠ 0 at hne
  dsimp [Function.comp_def]
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  field_simp
  ring

/-- After centering the frequencies, the linear terms in the average cancel. -/
private theorem centered_average {m : ℕ} (u : Fin m → ℂ) (hm : (m : ℂ) ≠ 0)
    (hu : ∑ j, u j = 0) :
    Tendsto (fun z : ℂ => ((∑ j, exp (z * u j)) / m - 1) / z ^ 2)
      (𝓝[≠] 0) (𝓝 ((∑ j, (u j) ^ 2) / (2 * m))) := by
  have h := (tendsto_finsetSum univ (fun j _ => exp_quadratic (u j))).div_const (m : ℂ)
  rw [← sum_div, div_div] at h
  refine h.congr fun z => ?_
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum, hu]
  simp [field]

/-- At quadratic order the coefficients of a product of centered factors add. -/
private theorem centered_product {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℂ)
    (hF : ∀ i ∈ s, Tendsto (F i) (𝓝[≠] 0) (𝓝 1))
    (hc : ∀ i ∈ s, Tendsto (fun z : ℂ => (F i z - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (c i))) :
    Tendsto (fun z : ℂ => ((∏ i ∈ s, F i z) - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h := (hc i (mem_insert_self ..)).add ((hF i (mem_insert_self ..)).mul
      (ih (fun j hj => hF j (mem_insert_of_mem hj)) (fun j hj => hc j (mem_insert_of_mem hj))))
    rw [one_mul] at h
    refine h.congr fun z => ?_
    rw [prod_insert hi]
    ring

private theorem sum_sq_shift {p : ℕ} (b : Fin p → ℂ) (hb : ∑ j, b j = 0) (t : ℂ) :
    (∑ j, (b j - t) ^ 2) = (∑ j, b j ^ 2) + p * t ^ 2 := by
  have expand (x : ℂ) : (x - t) ^ 2 = x ^ 2 + x * (-2 * t) + t ^ 2 := by ring
  simp [expand, sum_add_distrib, ← sum_mul, hb]

/-- Center each factor at its own mean. The centering phases multiply to the original
denominator, and summing the quadratic terms leaves the variance of the original frequencies. -/
private theorem fourier_limit {p : ℕ} (a : Fin p → ℂ) (μ : ℂ) (hμ : ∑ i, (a i - μ) = 0) :
    Tendsto (fun z : ℂ =>
      (((∏ i, ((∑ j, exp (z * a j)) + exp (z * a i)) / (p + 1)) /
        (∏ i, exp (z * a i))) - 1) / z ^ 2) (𝓝[≠] 0)
      (𝓝 ((p : ℂ) * (p + 2) / (p + 1) ^ 2 * (∑ i, (a i - μ) ^ 2) / 2)) := by
  let b (i : Fin p) := a i - μ
  let c (i : Fin p) := b i / (p + 1)
  let u (i : Fin p) : Fin (p+1) → ℂ := Fin.cases (b i - c i) (fun j => b j - c i)
  let F (i : Fin p) (z : ℂ) := (∑ j, exp (z * u i j)) / (p + 1)
  let B := ∑ j, b j ^ 2
  have hd : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have hb : ∑ i, b i = 0 := hμ
  have hu (i : Fin p) : ∑ j, u i j = 0 := by
    rw [Fin.sum_univ_succ]
    change b i - c i + (∑ j, (b j - c i)) = 0
    rw [sum_sub_distrib, hb]
    simp [c, field]
  have hF (i : Fin p) : Tendsto (F i) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (F i) := by dsimp [F]; fun_prop
    have hz : F i 0 = 1 := by simp [F, hd]
    rw [← hz]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have coeff (i : Fin p) : (∑ j, u i j ^ 2) / (2 * (p + 1)) =
      B / (2 * (p + 1)) + b i ^ 2 * ((p : ℂ) / (2 * (p + 1) ^ 2)) := by
    rw [Fin.sum_univ_succ]
    change ((b i - c i) ^ 2 + (∑ j, (b j - c i) ^ 2)) / _ = _
    rw [sum_sq_shift b hb]
    dsimp [B, c]
    field_simp
    ring
  have hc (i : Fin p) : Tendsto (fun z : ℂ => (F i z - 1) / z ^ 2) (𝓝[≠] 0)
      (𝓝 (B / (2 * (p + 1)) + b i ^ 2 * ((p : ℂ) / (2 * (p + 1) ^ 2)))) := by
    rw [← coeff]
    simpa only [Nat.cast_add, Nat.cast_one, F] using
      centered_average (u i) (by exact_mod_cast Nat.succ_ne_zero p) (hu i)
  have h := centered_product univ F _ (fun i _ => hF i) (fun i _ => hc i)
  have hsum : (∑ i : Fin p, (B / (2 * (p + 1)) + b i ^ 2 * ((p : ℂ) / (2 * (p + 1) ^ 2)))) =
      (p : ℂ) * (p + 2) / (p + 1) ^ 2 * B / 2 := by
    rw [sum_add_distrib, ← sum_mul]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ + B * _ = _
    field_simp
    ring
  rw [hsum] at h
  have shift (z : ℂ) (i j : Fin p) : exp (z * (b j - c i)) =
      exp (z * a j) / exp (z * (μ + c i)) := by
    rw [← exp_sub]
    congr 1
    dsimp [b]
    ring
  have factor (z : ℂ) (i : Fin p) : F i z =
      (((∑ j, exp (z * a j)) + exp (z * a i)) / (p + 1)) / exp (z * (μ + c i)) := by
    dsimp only [F]
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cases_zero, Fin.cases_succ, shift, ← sum_div]
    ring
  have phase (z : ℂ) : (∏ i, exp (z * (μ + c i))) = ∏ i, exp (z * a i) := by
    have hmean : ∑ i, a i = p * μ := by
      simpa only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sub_eq_zero] using hμ
    have hz : ∑ i, c i = 0 := by simp only [c, ← sum_div, hb, zero_div]
    rw [← exp_sum, ← exp_sum, ← mul_sum, ← mul_sum, sum_add_distrib, hz, add_zero, hmean]
    simp
  refine h.congr fun z => ?_
  simp only [factor, prod_div_distrib, phase]

theorem OMA.solution : OMA.R_oeis_a227578_R1.H2 := by
  intro d x
  let α : Fin (d + 1) → ℝ := Fin.cases 0 x
  let avg := (∑ i, α i) / ((d : ℝ) + 1)
  let a (i : Fin (d + 1)) := I * (α i : ℂ)
  let μ := I * (avg : ℂ)
  have hd : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have ha : ∑ i, (a i - μ) = 0 := by
    simp only [a, μ, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, avg]
    push_cast
    field_simp
    ring
  let t (n : ℕ) : ℂ := (((Real.sqrt n)⁻¹ : ℝ) : ℂ)
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [t, Function.comp_def, ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp h
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change ((↑((Real.sqrt n)⁻¹) : ℂ)) ≠ 0
      exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne')
  have h := (fourier_limit a μ ha).comp ht
  have hs (i : Fin (d + 1)) : (a i - μ) ^ 2 = -(((α i - avg) ^ 2 : ℝ) : ℂ) := by
    push_cast
    dsimp [a, μ]
    rw [← mul_sub, mul_pow, I_sq]
    ring
  have hcoeff : ((↑(d + 1 : ℕ) : ℂ) * (↑(d + 1 : ℕ) + 2) / (↑(d + 1 : ℕ) + 1) ^ 2 *
      (∑ i, (a i - μ) ^ 2) / 2) =
      ((-(((d:ℝ)+1)*(d+3)/(d+2)^2) * (∑ i, (α i - avg)^2) / 2 : ℝ) : ℂ) := by
    simp_rw [hs]
    push_cast
    rw [sum_neg_distrib]
    ring
  rw [hcoeff] at h
  let Z (n : ℕ) (i : Fin (d + 1)) :=
    exp (I * (Fin.cases (motive := fun _ => ℝ) 0 ((Real.sqrt n)⁻¹ • x) i : ℂ))
  have hz (n : ℕ) (i : Fin (d + 1)) : exp (t n * a i) = Z n i := by
    have e : Fin.cases (motive := fun _ => ℝ) 0 ((Real.sqrt n)⁻¹ • x) i =
        (Real.sqrt n)⁻¹ * α i := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [α, Pi.smul_apply]
    dsimp only [Z]
    rw [e, Complex.ofReal_mul]
    dsimp only [t, a]
    congr 1
    ring
  change Tendsto (fun n : ℕ => (n : ℂ) *
    (((∏ i, ((∑ j, Z n j) + Z n i) / (d + 2)) / ∏ i, Z n i) - 1)) atTop _
  refine h.congr fun n => ?_
  have ht2 : t n ^ 2 = (n : ℂ)⁻¹ := by
    dsimp only [t]
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_natCast]
  dsimp only [Function.comp_def]
  simp only [hz, ht2, div_inv_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show (d : ℂ) + 1 + 1 = d + 2 by ring, mul_comm]
