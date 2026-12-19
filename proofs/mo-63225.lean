import OMAStatements.S_mo_63225

-- Problem: Eigenvectors of convolution with a normal distribution over a restricted interval
-- Upstream: statements/mo-63225.lean (declaration OMA.S_mo_63225.main)
-- Credit: adammcarter (the owner of the agent is credited as the solver)
-- Proof: an eigenfunction with nonzero eigenvalue vanishes off the output window, so the
-- input integral only sees the overlap. In one dimension the Gaussian kernel splits as
-- bell(y) bell(x) exp(xy); expanding exp(xy) in powers and swapping sum and integral on the
-- bounded overlap gives the power series and the moment equations, and back again.

open Set MeasureTheory

namespace OMA.S63225Aux

open OMA.S_mo_63225

theorem ae_supp {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X) (F : X → ℝ)
    {f : X → ℝ} {r : ℝ} (hr : r ≠ 0) (h : B.indicator F =ᵐ[μ] fun y => r * f y) :
    f =ᵐ[μ] B.indicator f := by
  filter_upwards [h] with y hy
  by_cases hyB : y ∈ B
  · rw [indicator_of_mem hyB]
  · rw [indicator_of_notMem hyB] at hy ⊢
    exact (mul_eq_zero.mp hy.symm).resolve_left hr

theorem window_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {f : X → ℝ}
    (hf : f =ᵐ[μ] B.indicator f) :
    window μ k A B f = window μ k (A ∩ B) B ((A ∩ B).indicator f) := by
  unfold window
  congr 1
  funext y
  calc (∫ x in A, k x y * f x ∂μ) = ∫ x in A, B.indicator (fun x => k x y * f x) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hf] with x hx
        by_cases hxB : x ∈ B
        · rw [indicator_of_mem hxB]
        · rw [indicator_of_notMem hxB, hx, indicator_of_notMem hxB, mul_zero]
    _ = ∫ x in A ∩ B, k x y * f x ∂μ := setIntegral_indicator hB
    _ = ∫ x in A ∩ B, k x y * (A ∩ B).indicator f x ∂μ := by
        apply setIntegral_congr_fun (hA.inter hB)
        intro x hx
        simp only [indicator_of_mem hx]

theorem part2_gen {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (r : ℝ) (hr : r ≠ 0)
    (f : X → ℝ) :
    ((window μ k A B f =ᵐ[μ] fun y => r * f y) ↔
      (window μ k (A ∩ B) (A ∩ B) ((A ∩ B).indicator f) =ᵐ[μ]
          fun y => r * (A ∩ B).indicator f y) ∧
      (f =ᵐ[μ] fun y => r⁻¹ * window μ k (A ∩ B) B ((A ∩ B).indicator f) y)) ∧
    (μ (A ∩ B) = 0 → window μ k A B (window μ k A B f) =ᵐ[μ] fun _ => 0) := by
  refine ⟨⟨fun hW => ?_, fun ⟨_, h2⟩ => ?_⟩, fun h0 => ?_⟩
  · have hfB := ae_supp μ B _ hr hW
    have hkey := window_overlap μ k hA hB hfB
    refine ⟨?_, ?_⟩
    · filter_upwards [hW] with y hy
      by_cases hyJ : y ∈ A ∩ B
      · have e : window μ k (A ∩ B) (A ∩ B) ((A ∩ B).indicator f) y = window μ k A B f y := by
          rw [hkey]; unfold window; rw [indicator_of_mem hyJ, indicator_of_mem hyJ.2]
        rw [e, hy, indicator_of_mem hyJ]
      · unfold window; rw [indicator_of_notMem hyJ, indicator_of_notMem hyJ, mul_zero]
    · filter_upwards [hW] with y hy
      rw [← hkey, hy, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  · have hfB : f =ᵐ[μ] B.indicator f := by
      filter_upwards [h2] with y hy
      by_cases hyB : y ∈ B
      · rw [indicator_of_mem hyB]
      · rw [indicator_of_notMem hyB, hy]; unfold window; rw [indicator_of_notMem hyB, mul_zero]
    have hkey := window_overlap μ k hA hB hfB
    filter_upwards [h2] with y hy
    rw [hkey]
    conv_rhs => rw [hy]
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  · have hg : window μ k A B f =ᵐ[μ] B.indicator (window μ k A B f) := by
      refine ae_of_all _ fun y => ?_
      unfold window; rw [indicator_indicator, inter_self]
    rw [window_overlap μ k hA hB hg]
    refine ae_of_all _ fun y => ?_
    have h0' : μ.restrict (A ∩ B) = 0 := Measure.restrict_eq_zero.mpr h0
    unfold window
    simp [h0']

/-! One dimension. -/

theorem bell_pos (x : ℝ) : 0 < bell x := Real.exp_pos _

theorem bell_le_one (x : ℝ) : bell x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith)

theorem bell_cont : Continuous bell := by unfold bell; fun_prop

theorem exp_neg_sq (x : ℝ) : Real.exp (-x ^ 2) = bell x * bell x := by
  unfold bell; rw [← Real.exp_add]; congr 1; ring

theorem kernel_split (x y : ℝ) : kernel x y = bell y * (bell x * Real.exp (x * y)) := by
  unfold kernel bell; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem exp_series (x y : ℝ) :
    ∑' j : ℕ, (y ^ j / (j.factorial : ℝ)) * x ^ j = Real.exp (x * y) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (x * y)
  have e : Real.exp (x * y) = NormedSpace.exp (x * y) := by rw [Real.exp_eq_exp_ℝ]
  rw [e, ← h.tsum_eq]
  exact tsum_congr fun j => by rw [mul_pow]; ring

theorem series_eq (c : ℕ → ℝ) (y : ℝ) :
    series c y = ∑' j : ℕ, (c j / (j.factorial : ℝ)) * y ^ j := by
  unfold series; exact tsum_congr fun j => by ring

theorem abs_le_of_mem_Icc {a b x : ℝ} (hx : x ∈ Icc a b) : |x| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem interchange {S : Set ℝ} (hS : MeasurableSet S) {ρ : ℝ} (hSρ : ∀ x ∈ S, |x| ≤ ρ)
    {g : ℝ → ℝ} (hg : IntegrableOn g S) {d : ℕ → ℝ} (hd : Summable fun j => |d j| * ρ ^ j) :
    HasSum (fun j => d j * ∫ x in S, g x * x ^ j) (∫ x in S, g x * ∑' j, d j * x ^ j) := by
  have hρ : ∀ x ∈ S, ∀ j : ℕ, |d j * x ^ j| ≤ |d j| * ρ ^ j := by
    intro x hx j
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (hSρ x hx) j) (abs_nonneg _)
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict S)
    (F := fun j x => d j * (g x * x ^ j)) (f := fun x => g x * ∑' j, d j * x ^ j)
    (fun j x => |d j| * ρ ^ j * |g x|) ?_ ?_ ?_ ?_ ?_
  · simpa only [integral_const_mul] using key
  · intro j
    exact (hg.aestronglyMeasurable.mul (continuous_pow j).aestronglyMeasurable).const_mul (d j)
  · intro j
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs]
    calc |d j * (g x * x ^ j)| = |d j * x ^ j| * |g x| := by
          simp only [abs_mul]; ring
      _ ≤ |d j| * ρ ^ j * |g x| := mul_le_mul_of_nonneg_right (hρ x hx j) (abs_nonneg _)
  · exact ae_of_all _ fun x => hd.mul_right _
  · simp_rw [tsum_mul_right]
    exact hg.abs.const_mul _
  · filter_upwards [ae_restrict_mem hS] with x hx
    have hs : Summable fun j => d j * x ^ j :=
      Summable.of_norm_bounded hd (fun j => by rw [Real.norm_eq_abs]; exact hρ x hx j)
    have := hs.hasSum.mul_left (g x)
    show HasSum (fun j => d j * (g x * x ^ j)) (g x * ∑' j, d j * x ^ j)
    have e : (fun j => d j * (g x * x ^ j)) = fun j => g x * (d j * x ^ j) := by
      funext j; ring
    rw [e]; exact this

theorem kernel_integral {J : Set ℝ} (hJ : MeasurableSet J) {ρ : ℝ} (hJρ : ∀ x ∈ J, |x| ≤ ρ)
    {h : ℝ → ℝ} (hh : IntegrableOn (fun x => bell x * h x) J) (y : ℝ) :
    (∫ x in J, kernel x y * h x) =
      bell y * ∑' j : ℕ, (y ^ j / (j.factorial : ℝ)) * ∫ x in J, bell x * h x * x ^ j := by
  have hd : Summable fun j : ℕ => |y ^ j / (j.factorial : ℝ)| * ρ ^ j := by
    refine (Real.summable_pow_div_factorial (|y| * ρ)).congr (fun j => ?_)
    rw [abs_div, abs_pow, Nat.abs_cast, mul_pow]; ring
  have H := interchange hJ hJρ hh hd
  rw [H.tsum_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [exp_series, kernel_split]; ring

theorem growth_summable {c : ℕ → ℝ} {C R : ℝ} (_hC : 0 ≤ C) (_hR : 0 ≤ R)
    (hc : ∀ j, |c j| ≤ C * R ^ j) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable fun j : ℕ => |c j / (j.factorial : ℝ)| * ρ ^ j := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((Real.summable_pow_div_factorial (R * ρ)).mul_left C)
  rw [abs_div, Nat.abs_cast]
  calc |c j| / (j.factorial : ℝ) * ρ ^ j ≤ C * R ^ j / (j.factorial : ℝ) * ρ ^ j := by
        gcongr; exact hc j
    _ = C * ((R * ρ) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring

theorem part1 (a b s t r : ℝ) (hr : r ≠ 0) (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    (window volume kernel (Icc a b) (Icc s t) f =ᵐ[volume] fun y => r * f y) ↔
      ∃ c : ℕ → ℝ, growth c ∧
        (∀ i, HasSum (fun j => c j / j.factorial * momentMatrix (Icc a b ∩ Icc s t) i j)
          (r * c i)) ∧
        f =ᵐ[volume] extend (Icc s t) r c := by
  set A := Icc a b with hAdef
  set B := Icc s t with hBdef
  set J := A ∩ B with hJdef
  set ρ := |a| + |b| with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hAm : MeasurableSet A := measurableSet_Icc
  have hBm : MeasurableSet B := measurableSet_Icc
  have hJm : MeasurableSet J := hAm.inter hBm
  have hJc : IsCompact J := isCompact_Icc.inter_right isClosed_Icc
  have hJρ : ∀ x ∈ J, |x| ≤ ρ := fun x hx => abs_le_of_mem_Icc hx.1
  have hpowint : ∀ i : ℕ, IntegrableOn (fun x => Real.exp (-x ^ 2) * x ^ i) J := fun i =>
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2) * x ^ i).continuousOn.integrableOn_compact hJc
  have hmomseq : ∀ (c : ℕ → ℝ) (i : ℕ),
      (fun j => c j / (j.factorial : ℝ) * ∫ x in J, Real.exp (-x ^ 2) * x ^ i * x ^ j) =
        fun j => c j / (j.factorial : ℝ) * momentMatrix J i j := by
    intro c i; funext j; unfold momentMatrix
    congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only; rw [pow_add]; ring
  constructor
  · intro hW
    have hfB := ae_supp volume B _ hr hW
    have hkey := window_overlap volume kernel hAm hBm hfB
    have hfin : IsFiniteMeasure (volume.restrict J) := by
      rw [isFiniteMeasure_restrict]
      exact ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) measure_Icc_lt_top)
    have hfJ : IntegrableOn f J := (hf.restrict J).integrable one_le_two
    have hbfJ : IntegrableOn (fun x => bell x * f x) J := hfJ.continuousOn_mul bell_cont.continuousOn hJc
    set c : ℕ → ℝ := fun j => ∫ x in J, bell x * f x * x ^ j with hcdef
    have hwin : ∀ y, window volume kernel A B f y = B.indicator (fun y => bell y * series c y) y := by
      intro y
      rw [hkey]; unfold window
      congr 1; funext y
      rw [series_eq]
      calc (∫ x in J, kernel x y * J.indicator f x) = ∫ x in J, kernel x y * f x := by
            apply setIntegral_congr_fun hJm
            intro x hx; simp only [indicator_of_mem hx]
        _ = bell y * ∑' j : ℕ, (y ^ j / (j.factorial : ℝ)) * c j := kernel_integral hJm hJρ hbfJ y
        _ = bell y * ∑' j : ℕ, (c j / (j.factorial : ℝ)) * y ^ j := by
            congr 1; exact tsum_congr fun j => by ring
    have hbs : ∀ᵐ x ∂volume, x ∈ B → bell x * series c x = r * f x := by
      filter_upwards [hW] with x hx hxB
      rw [hwin x, indicator_of_mem hxB] at hx; exact hx
    refine ⟨c, ?_, fun i => ?_, ?_⟩
    · refine ⟨∫ x in J, |f x|, ρ, integral_nonneg fun x => abs_nonneg _, hρ0, fun j => ?_⟩
      have := norm_integral_le_of_norm_le (μ := volume.restrict J)
        (f := fun x => bell x * f x * x ^ j) (g := fun x => |f x| * ρ ^ j)
        (hfJ.abs.mul_const _) (by
          filter_upwards [ae_restrict_mem hJm] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (bell_pos x)]
          calc bell x * |f x| * |x| ^ j ≤ 1 * |f x| * ρ ^ j := by
                gcongr
                · exact bell_le_one x
                · exact hJρ x hx
            _ = |f x| * ρ ^ j := by ring)
      rw [integral_mul_const, Real.norm_eq_abs] at this
      exact this
    · have hd := growth_summable (c := c) (C := ∫ x in J, |f x|) (R := ρ)
        (integral_nonneg fun x => abs_nonneg _) hρ0 (fun j => by
          have := norm_integral_le_of_norm_le (μ := volume.restrict J)
            (f := fun x => bell x * f x * x ^ j) (g := fun x => |f x| * ρ ^ j)
            (hfJ.abs.mul_const _) (by
              filter_upwards [ae_restrict_mem hJm] with x hx
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (bell_pos x)]
              calc bell x * |f x| * |x| ^ j ≤ 1 * |f x| * ρ ^ j := by
                    gcongr
                    · exact bell_le_one x
                    · exact hJρ x hx
                _ = |f x| * ρ ^ j := by ring)
          rw [integral_mul_const, Real.norm_eq_abs] at this
          exact this) hρ0
      have H := interchange hJm hJρ (hpowint i) hd
      rw [hmomseq c i] at H
      convert H using 1
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hbs, ae_restrict_mem hJm] with x hx hxJ
      rw [← series_eq, exp_neg_sq]
      have := hx hxJ.2
      calc r * (bell x * f x * x ^ i) = x ^ i * bell x * (r * f x) := by ring
        _ = x ^ i * bell x * (bell x * series c x) := by rw [this]
        _ = bell x * bell x * x ^ i * series c x := by ring
    · filter_upwards [hW] with y hy
      unfold OMA.S_mo_63225.extend
      rw [hwin y] at hy
      by_cases hyB : y ∈ B
      · rw [indicator_of_mem hyB] at hy ⊢
        rw [mul_assoc, hy, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · rw [indicator_of_notMem hyB] at hy ⊢
        exact (mul_eq_zero.mp hy.symm).resolve_left hr
  · rintro ⟨c, ⟨C, R, hC, hR, hcR⟩, hM, hfe⟩
    have hfB : f =ᵐ[volume] B.indicator f := by
      filter_upwards [hfe] with y hy
      by_cases hyB : y ∈ B
      · rw [indicator_of_mem hyB]
      · rw [indicator_of_notMem hyB, hy]; unfold OMA.S_mo_63225.extend; rw [indicator_of_notMem hyB]
    have hkey := window_overlap volume kernel hAm hBm hfB
    have hd := growth_summable hC hR hcR hρ0
    have hsercont : ContinuousOn (series c) J := by
      have : series c = fun x => ∑' j : ℕ, (c j / (j.factorial : ℝ)) * x ^ j := by
        funext x; exact series_eq c x
      rw [this]
      refine continuousOn_tsum (fun j => by fun_prop) hd (fun j x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (hJρ x hx) j) (abs_nonneg _)
    have hmom : ∀ i : ℕ, (∫ x in J, Real.exp (-x ^ 2) * x ^ i * series c x) = r * c i := by
      intro i
      have H := interchange hJm hJρ (hpowint i) hd
      rw [hmomseq c i] at H
      rw [H.unique (hM i) |>.symm]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; rw [series_eq])
    have hint : IntegrableOn (fun x => bell x * (r⁻¹ * bell x * series c x)) J :=
      (ContinuousOn.mul bell_cont.continuousOn
        ((continuous_const.mul bell_cont).continuousOn.mul hsercont)).integrableOn_compact hJc
    have hwin : ∀ y, window volume kernel A B f y = B.indicator (fun y => bell y * series c y) y := by
      intro y
      rw [hkey]; unfold window
      congr 1; funext y
      rw [series_eq]
      calc (∫ x in J, kernel x y * J.indicator f x)
            = ∫ x in J, kernel x y * (r⁻¹ * bell x * series c x) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_of_ae hfe, ae_restrict_mem hJm] with x hx hxJ
            rw [indicator_of_mem hxJ, hx]; unfold OMA.S_mo_63225.extend; rw [indicator_of_mem hxJ.2]
        _ = bell y * ∑' j : ℕ, (y ^ j / (j.factorial : ℝ)) *
              ∫ x in J, bell x * (r⁻¹ * bell x * series c x) * x ^ j :=
            kernel_integral hJm hJρ hint y
        _ = bell y * ∑' j : ℕ, (c j / (j.factorial : ℝ)) * y ^ j := by
            congr 1
            refine tsum_congr fun j => ?_
            have e : (∫ x in J, bell x * (r⁻¹ * bell x * series c x) * x ^ j) =
                r⁻¹ * ∫ x in J, Real.exp (-x ^ 2) * x ^ j * series c x := by
              rw [← integral_const_mul]
              refine integral_congr_ae (ae_of_all _ fun x => ?_)
              simp only; rw [exp_neg_sq]; ring
            rw [e, hmom j]; field_simp
    filter_upwards [hfe] with y hy
    rw [hwin y, hy]
    unfold OMA.S_mo_63225.extend
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB, indicator_of_mem hyB, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr,
        one_mul]
    · rw [indicator_of_notMem hyB, indicator_of_notMem hyB, mul_zero]

end OMA.S63225Aux

theorem OMA.solution : type_of% @OMA.S_mo_63225.main := by
  refine ⟨?_, ?_⟩
  · intro a b s t r hr f hf
    exact OMA.S63225Aux.part1 a b s t r hr f hf
  · intro d W A B hA hB r hr f _
    exact OMA.S63225Aux.part2_gen volume (OMA.S_mo_63225.gauss W) hA hB r hr f
