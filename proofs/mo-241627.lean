import OMAStatements.S_mo_241627

namespace OMA.S_mo_241627

open Complex Filter MeasureTheory Set
open scoped Topology

private noncomputable def slope : ℂ := (1 - I) / 2
private noncomputable def packet (z : ℂ) : ℂ := 1 - slope * z
private noncomputable def testFunction (n : ℕ) (z : ℂ) : ℝ := (packet z ^ n).re
private def unitInterval : Set ℝ := Icc 0 1
private noncomputable def weight (n : ℕ) (x : ℝ) : ℝ := (1 - x / 4) ^ n
private noncomputable def squareWeight (n : ℕ) (p : ℝ × ℝ) : ℝ := weight n p.1 * weight n p.2

private theorem unitSquare_eq : unitSquare = unitInterval ×ˢ unitInterval := rfl

private theorem packet_continuous : Continuous packet := by unfold packet; fun_prop

private theorem packet_analytic (z : ℂ) : AnalyticAt ℂ packet z := by unfold packet; fun_prop

private theorem testFunction_continuous (n : ℕ) : Continuous (testFunction n) :=
  Complex.continuous_re.comp (packet_continuous.pow n)

private theorem testFunction_harmonic (n : ℕ) :
    InnerProductSpace.HarmonicOnNhd (testFunction n) univ :=
  fun z _ => ((packet_analytic z).pow n).harmonicAt_re

private theorem norm_packet_bound {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    ‖packet (planePoint (x, y))‖ ≤ 1 - (x + y) / 4 := by
  have hre : (packet (planePoint (x, y))).re = 1 - (x + y) / 2 := by
    simp [packet, slope, planePoint, div_ofNat_re, div_ofNat_im, mul_re, mul_im]
    ring
  have him : (packet (planePoint (x, y))).im = (x - y) / 2 := by
    simp [packet, slope, planePoint, div_ofNat_re, div_ofNat_im, mul_re, mul_im]
    ring
  have hsq : ‖packet (planePoint (x, y))‖ ^ 2 = 1 - x - y + (x ^ 2 + y ^ 2) / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have bound₀ : 0 ≤ 1 - (x + y) / 4 := by linarith
  have hX : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
  have hY : y ^ 2 ≤ y := by nlinarith [mul_nonneg hy₀ (sub_nonneg.mpr hy₁)]
  have bound₂ : ‖packet (planePoint (x, y))‖ ^ 2 ≤ (1 - (x + y) / 4) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (x + y)]
  exact (sq_le_sq₀ (norm_nonneg _) bound₀).mp bound₂

private theorem testFunction_le_weight (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |testFunction n (planePoint p)| ≤ squareWeight n p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy⟩ : x ∈ unitInterval ∧ y ∈ unitInterval := hp
  have hxy : 1 - (x + y) / 4 ≤ (1 - x / 4) * (1 - y / 4) := by
    nlinarith [mul_nonneg hx.1 hy.1]
  calc
    _ ≤ ‖packet (planePoint (x, y)) ^ n‖ := Complex.abs_re_le_norm _
    _ = ‖packet (planePoint (x, y))‖ ^ n := norm_pow _ _
    _ ≤ ((1 - x / 4) * (1 - y / 4)) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_packet_bound hx hy).trans hxy) _
    _ = _ := mul_pow _ _ _

private theorem testFunction_le_one (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |testFunction n (planePoint p)| ≤ 1 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy⟩ : x ∈ unitInterval ∧ y ∈ unitInterval := hp
  have hnorm : ‖packet (planePoint (x, y))‖ ≤ 1 :=
    (norm_packet_bound hx hy).trans (by linarith [hx.1, hy.1])
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hnorm)

private theorem weight_integral (n : ℕ) :
    (∫ x in unitInterval, weight n x) = 4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) / (n + 1) := by
  rw [unitInterval, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let primitive (x : ℝ) := -4 / ((n : ℝ) + 1) * (1 - x / 4) ^ (n + 1)
  have hDeriv (x : ℝ) : HasDerivAt primitive (weight n x) x := by
    have hInner : HasDerivAt (fun x : ℝ => 1 - x / 4) (-(1 / 4)) x :=
      ((hasDerivAt_id x).div_const 4).const_sub 1
    have hd := (hInner.fun_pow (n + 1)).const_mul (-4 / ((n : ℝ) + 1))
    have he : (-4 / ((n : ℝ) + 1)) *
        ((n + 1 : ℕ) * (1 - x / 4) ^ (n + 1 - 1) * (-(1 / 4))) = weight n x := by
      simp only [weight, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [he] at hd
    exact hd
  have hcont : Continuous (weight n) := by unfold weight; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
    (hcont.intervalIntegrable _ _)]
  dsimp only [primitive]
  norm_num
  ring

private theorem squareWeight_integral_le (n : ℕ) :
    (∫ p in unitSquare, squareWeight n p) ≤ (4 / ((n : ℝ) + 1)) ^ 2 := by
  rw [unitSquare_eq, Measure.volume_eq_prod]
  change (∫ p in unitInterval ×ˢ unitInterval, weight n p.1 * weight n p.2 ∂ volume.prod volume) ≤ _
  rw [setIntegral_prod_mul, weight_integral]
  have hPow : (3 / 4 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₀ : 0 ≤ (4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) / (n + 1)) := by positivity
  have hle : (4 * (1 - (3 / 4 : ℝ) ^ (n + 1)) / (n + 1)) ≤ 4 / ((n : ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [pow_nonneg (by norm_num : 0 ≤ (3 / 4 : ℝ)) (n + 1)]
  simpa only [pow_two] using mul_le_mul hle hle h₀ (by positivity)

private theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare_eq, Measure.volume_eq_prod, Measure.prod_prod]
  norm_num [unitInterval, Real.volume_Icc]

private theorem squareDifference_nonneg (u : ℂ → ℝ) : 0 ≤ squareDifference u :=
  integral_nonneg fun _ => abs_nonneg _

private theorem squareDifference_bound (n : ℕ) :
    squareDifference (testFunction n) ≤ 32 / ((n : ℝ) + 1) ^ 2 := by
  let s := unitSquare ×ˢ unitSquare
  let first (p : (ℝ × ℝ) × (ℝ × ℝ)) := squareWeight n p.1
  let second (p : (ℝ × ℝ) × (ℝ × ℝ)) := squareWeight n p.2
  have hsquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hs : IsCompact s := hsquare.prod hsquare
  have hw : Continuous (squareWeight n) := by unfold squareWeight weight; fun_prop
  have hf : IntegrableOn first s := (hw.comp continuous_fst).continuousOn.integrableOn_compact hs
  have hg : IntegrableOn second s := (hw.comp continuous_snd).continuousOn.integrableOn_compact hs
  have habs : IntegrableOn
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        |testFunction n (planePoint p.1) - testFunction n (planePoint p.2)|) s := by
    apply ContinuousOn.integrableOn_compact hs
    have hp : Continuous planePoint := by unfold planePoint; fun_prop
    have hFst : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => testFunction n (planePoint p.1)) :=
      (testFunction_continuous n).comp (hp.comp continuous_fst)
    have hSnd : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => testFunction n (planePoint p.2)) :=
      (testFunction_continuous n).comp (hp.comp continuous_snd)
    exact (hFst.sub hSnd).abs.continuousOn
  have hfirst : (∫ p in s, first p) = ∫ p in unitSquare, squareWeight n p := by
    unfold s first
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst]
    simp [Measure.real, Measure.restrict_apply, volume_unitSquare]
  have hsecond : (∫ p in s, second p) = ∫ p in unitSquare, squareWeight n p := by
    unfold s second
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_snd]
    simp [Measure.real, Measure.restrict_apply, volume_unitSquare]
  calc
    squareDifference (testFunction n) ≤ ∫ p in s, first p + second p := by
      apply setIntegral_mono_on habs (hf.add hg) hs.measurableSet
      intro p hp
      exact (abs_sub _ _).trans (add_le_add (testFunction_le_weight n hp.1)
        (testFunction_le_weight n hp.2))
    _ = 2 * (∫ p in unitSquare, squareWeight n p) := by
      rw [integral_add hf hg, hfirst, hsecond, two_mul]
    _ ≤ 2 * (4 / ((n : ℝ) + 1)) ^ 2 := mul_le_mul_of_nonneg_left (squareWeight_integral_le n) (by norm_num)
    _ = _ := by rw [div_pow, ← mul_div_assoc]; norm_num

private noncomputable def primitive (n : ℕ) (z : ℂ) : ℂ :=
  ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (-(1 + I) * packet z ^ (n + 1))

private theorem slope_identity : (1 + I) * slope = 1 := by
  apply Complex.ext <;> norm_num [slope, mul_re, mul_im, div_ofNat_re, div_ofNat_im]

private theorem primitive_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (primitive n (x : ℂ)).re) (testFunction n (x : ℂ)) x := by
  have hPacket : HasDerivAt packet (-slope) (x : ℂ) := by
    simpa only [packet, id_eq, mul_one] using! ((hasDerivAt_id (x : ℂ)).const_mul slope).const_sub 1
  let r : ℂ := ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hd := (hPacket.fun_pow (n + 1)).const_mul (r * (-(1 + I)))
  have he : r * (-(1 + I)) * ((n + 1 : ℕ) * packet (x : ℂ) ^ (n + 1 - 1) * (-slope)) =
      packet (x : ℂ) ^ n := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hr : r * ((n : ℂ) + 1) = 1 := by
      dsimp [r]
      push_cast
      exact inv_mul_cancel₀ hn
    calc
      _ = (r * ((n : ℂ) + 1)) * ((1 + I) * slope) * packet (x : ℂ) ^ n := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        ring
      _ = _ := by simp only [hr, slope_identity, one_mul]
  rw [he] at hd
  simpa only [primitive, testFunction, mul_assoc, r] using hd.real_of_complex

private theorem boundary_formula (n : ℕ) :
    ((n : ℝ) + 1) * bottomDifference (testFunction n) =
      ((1 + I) * (1 - 2 * packet (1 / 2) ^ (n + 1) + packet 1 ^ (n + 1))).re := by
  have hEval (a b : ℝ) : (∫ x in a..b, testFunction n (x : ℂ)) =
      (primitive n (b : ℂ)).re - (primitive n (a : ℂ)).re :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_hasDerivAt n x)
      (((testFunction_continuous n).comp Complex.continuous_ofReal).intervalIntegrable _ _)
  have hZero : packet 0 = 1 := by simp [packet]
  rw [bottomDifference, hEval, hEval]
  simp only [primitive, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_ofNat, hZero, one_pow, mul_one]
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  norm_num
  field_simp
  ring

private theorem eventually_large_boundary :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) <
      ((1 + I) * (1 - 2 * packet (1 / 2) ^ (n + 1) + packet 1 ^ (n + 1))).re := by
  have hHalf : ‖packet (1 / 2)‖ < 1 := by
    have h := norm_packet_bound (x := 1 / 2) (y := 0) (by norm_num [unitInterval])
      (by norm_num [unitInterval])
    norm_num [planePoint] at h
    linarith
  have hOne : ‖packet 1‖ < 1 := by
    have h := norm_packet_bound (x := 1) (y := 0) (by norm_num [unitInterval])
      (by norm_num [unitInterval])
    norm_num [planePoint] at h
    linarith
  have hSucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hHalf).comp hSucc
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hOne).comp hSucc
  have hConst (c : ℂ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hLimit := (hConst (1 + I)).mul (((hConst 1).sub ((hConst 2).mul h₁)).add h₂)
  have hReal : Tendsto
      (fun n : ℕ => ((1 + I) * (1 - 2 * packet (1 / 2) ^ (n + 1) + packet 1 ^ (n + 1))).re)
      atTop (𝓝 (1 : ℝ)) := by
    have hComplex : Tendsto
        (fun n : ℕ => (1 + I) * (1 - 2 * packet (1 / 2) ^ (n + 1) + packet 1 ^ (n + 1)))
        atTop (𝓝 (1 + I)) := by simpa [Function.comp_def] using hLimit
    simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp hComplex)
  exact hReal.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))

end OMA.S_mo_241627

open OMA.S_mo_241627 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_241627.main := by
  intro C
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_large_boundary
  obtain ⟨k, hk⟩ := exists_nat_gt (64 * max C 0)
  let n := max N k
  have hnk : (k : ℝ) ≤ n := by exact_mod_cast le_max_right N k
  have hm : 64 * max C 0 < (n : ℝ) + 1 := by linarith
  refine ⟨testFunction n, testFunction_harmonic n, fun p hp => testFunction_le_one n hp, ?_, ?_⟩
  · simp [testFunction, packet]
  · let m : ℝ := (n : ℝ) + 1
    have hm₀ : 0 < m := by positivity
    have hb := hN n (le_max_left N k)
    rw [← boundary_formula n] at hb
    have hBottom : (1 / 2 : ℝ) / m < bottomDifference (testFunction n) :=
      (div_lt_iff₀ hm₀).2 (by simpa [m, mul_comm] using hb)
    have hBound : squareDifference (testFunction n) ≤ 32 / m ^ 2 := squareDifference_bound n
    calc
      C * squareDifference (testFunction n) ≤ max C 0 * squareDifference (testFunction n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (squareDifference_nonneg _)
      _ ≤ max C 0 * (32 / m ^ 2) := mul_le_mul_of_nonneg_left hBound (le_max_right _ _)
      _ < (1 / 2 : ℝ) / m := by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) hm₀]
        exact (mul_lt_mul_of_pos_right (by linarith [hm] : max C 0 * 32 < (1 / 2 : ℝ) * m)
          hm₀).trans_eq (by ring)
      _ ≤ |bottomDifference (testFunction n)| := hBottom.le.trans (le_abs_self _)
