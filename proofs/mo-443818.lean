import OMAStatements.S_mo_443818

open OMA.S_mo_443818
open MeasureTheory Set Filter
open scoped Topology

private lemma stair_bound1 (x : ℝ) (hx : 0 < x) : |stair x - 2 * x| ≤ 4 := by
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  unfold stair
  rcases le_total 0 (((⌊x⌋ : ℤ) : ℝ) - 1) with h | h
  · rw [max_eq_right h]; rw [abs_le]; constructor <;> linarith
  · rw [max_eq_left h]; rw [abs_le]; constructor <;> linarith

private lemma stair_bound2 (x : ℝ) (hx : 0 < x) : |stair x - (2 * x - 2)| ≤ 2 := by
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  unfold stair
  rcases le_total 0 (((⌊x⌋ : ℤ) : ℝ) - 1) with h | h
  · rw [max_eq_right h]; rw [abs_le]; constructor <;> linarith
  · rw [max_eq_left h]; rw [abs_le]; constructor <;> linarith

private lemma stair_le (x : ℝ) (hx : 0 ≤ x) : stair x ≤ 2 * x := by
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  unfold stair
  have : max 0 (((⌊x⌋ : ℤ) : ℝ) - 1) ≤ x := max_le hx (by linarith)
  linarith

private lemma stair_nonneg (x : ℝ) : 0 ≤ stair x := by
  unfold stair; have := le_max_left (0:ℝ) (((⌊x⌋ : ℤ) : ℝ) - 1); linarith

private lemma stair_meas : Measurable stair := by
  unfold stair
  exact ((measurable_const.max ((measurable_from_top.comp Int.measurable_floor).sub_const 1)).const_mul 2)

private lemma pt_le (y : ℝ) (hy : 9 ≤ y) : |positiveTail y| ≤ Real.exp (-2*y) := by
  unfold positiveTail
  have hy0 : 0 ≤ y := by linarith
  have hs : 3 ≤ Real.sqrt y := (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith)
  have hss : 1 ≤ Real.sqrt (Real.sqrt y) := (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith)
  have hpi : 1 ≤ Real.sqrt Real.pi :=
    (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith [Real.pi_gt_three])
  have hden : 1 ≤ 2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt y) := by nlinarith
  have hnum : Real.exp (-(2/3)*y*Real.sqrt y) ≤ Real.exp (-2*y) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hs)])
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ Real.exp (-(2/3)*y*Real.sqrt y) := div_le_self (Real.exp_pos _).le hden
    _ ≤ _ := hnum

private lemma part1 : ∀ A : ℝ → ℝ, Measurable A → Asymptotics.IsEquivalent atTop A positiveTail →
    ∃ C > (0 : ℝ), ∃ L : ℝ, ∀ lam ≥ L, ∀ μ ≥ L,
      |literalNumerator A lam μ| ≤ C * Real.exp (-lam-μ) := by
  intro A _ hA
  obtain ⟨c, hc, hcw⟩ := hA.isBigO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcw.bound
  refine ⟨2 * c^2, by positivity, max N 9, ?_⟩
  intro lam hlam μ hμ
  have hA' : ∀ y ≥ max N 9, |A y| ≤ c * Real.exp (-2*y) := by
    intro y hy
    have h1 := hN y (le_trans (le_max_left _ _) hy)
    have h2 := pt_le y (le_trans (le_max_right _ _) hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    calc |A y| ≤ c * |positiveTail y| := h1
      _ ≤ c * Real.exp (-2*y) := by gcongr
  have hg : IntegrableOn (fun x => 2 * c^2 * Real.exp (-lam-μ) * Real.exp (-x)) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 (zero_lt_one' ℝ)).const_mul (2 * c^2 * Real.exp (-lam-μ))
    simp only [neg_mul, one_mul] at this
    exact this
  have hgi : ∫ x in Ioi (0:ℝ), 2 * c^2 * Real.exp (-lam-μ) * Real.exp (-x) = 2 * c^2 * Real.exp (-lam-μ) := by
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hpt : ∀ x ∈ Ioi (0:ℝ), ‖stair x * A (x+lam) * A (x+μ)‖ ≤ 2 * c^2 * Real.exp (-lam-μ) * Real.exp (-x) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hL : (9:ℝ) ≤ max N 9 := le_max_right _ _
    have ha := hA' (x+lam) (by linarith)
    have hb := hA' (x+μ) (by linarith)
    have hs := stair_le x hx0.le
    have hs0 := stair_nonneg x
    have hxe : x ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
    have hexp : Real.exp x * Real.exp (-2*(x+lam)) * Real.exp (-2*(x+μ)) ≤ Real.exp (-lam-μ) * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0]
    have hs2 : stair x ≤ 2 * Real.exp x := by linarith
    calc stair x * |A (x+lam)| * |A (x+μ)|
        ≤ (2 * Real.exp x) * (c * Real.exp (-2*(x+lam))) * (c * Real.exp (-2*(x+μ))) := by gcongr
      _ = 2 * c^2 * (Real.exp x * Real.exp (-2*(x+lam)) * Real.exp (-2*(x+μ))) := by ring
      _ ≤ 2 * c^2 * (Real.exp (-lam-μ) * Real.exp (-x)) := by gcongr
      _ = _ := by ring
  have := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  unfold literalNumerator
  rw [← hgi]
  simpa [Real.norm_eq_abs] using this

private lemma aux_abs (a b c : ℝ) (h : |a| ≤ c) : |(|a + b| - |b|)| ≤ c :=
  (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using h)

private lemma part2 (lam μ : ℝ) (u du v dv : ℝ → ℝ)
    (hu : Mode lam u du) (hv : Mode μ v dv) (hμ : 0 < μ) (hne : lam ≠ μ)
    (hz : u 0 = 0) (hd : dv 0 = 0)
    (hi : IntegrableOn (fun x => u x*v x) (Ioi 0))
    (hj : IntegrableOn (fun x => x*u x*v x) (Ioi 0))
    (hU : IntegrableOn (fun x => u x^2) (Ioi 0))
    (hV : IntegrableOn (fun x => v x^2) (Ioi 0))
    (nU : (∫ x in Ioi (0:ℝ), u x^2) = 1)
    (nV : (∫ x in Ioi (0:ℝ), v x^2) = 1) :
    mixedEstimate lam μ u v := by
  have hD : lam - μ ≠ 0 := sub_ne_zero.mpr hne
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hDa : 0 < |lam - μ| := abs_pos.mpr hD
  have hsm := stair_meas
  -- norm identities
  have hEu : (∫ x in Ioi (0:ℝ), u x^2) = du 0 ^ 2 := by
    have hderiv : ∀ x ∈ Ici (0:ℝ),
        HasDerivAt (fun x => du x * du x - (x - lam) * (u x * u x)) (-(u x ^ 2)) x := by
      intro x hx
      have h1 := hu.first x hx
      have h2 := hu.second x hx
      have := (h2.mul h2).sub (((hasDerivAt_id' x).sub_const lam).mul (h1.mul h1))
      exact this.congr_deriv (by (try simp only [Pi.mul_apply, Pi.sub_apply]); ring)
    have hlim : Tendsto (fun x => du x * du x - (x - lam) * (u x * u x)) atTop (𝓝 0) := by
      have := (hu.derivDecay.mul hu.derivDecay).sub
        ((hu.linearDecay.mul hu.decay).sub ((hu.decay.mul hu.decay).const_mul lam))
      convert this using 2 <;> first | ring | (funext y; ring)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hU.neg : IntegrableOn (fun x => -(u x^2)) (Ioi 0)) hlim
    rw [integral_neg] at this
    simp only [hz] at this
    linear_combination -this
  have hEv : (∫ x in Ioi (0:ℝ), v x^2) = μ * v 0 ^ 2 := by
    have hderiv : ∀ x ∈ Ici (0:ℝ),
        HasDerivAt (fun x => dv x * dv x - (x - μ) * (v x * v x)) (-(v x ^ 2)) x := by
      intro x hx
      have h1 := hv.first x hx
      have h2 := hv.second x hx
      have := (h2.mul h2).sub (((hasDerivAt_id' x).sub_const μ).mul (h1.mul h1))
      exact this.congr_deriv (by (try simp only [Pi.mul_apply, Pi.sub_apply]); ring)
    have hlim : Tendsto (fun x => dv x * dv x - (x - μ) * (v x * v x)) atTop (𝓝 0) := by
      have := (hv.derivDecay.mul hv.derivDecay).sub
        ((hv.linearDecay.mul hv.decay).sub ((hv.decay.mul hv.decay).const_mul μ))
      convert this using 2 <;> first | ring | (funext y; ring)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hV.neg : IntegrableOn (fun x => -(v x^2)) (Ioi 0)) hlim
    rw [integral_neg] at this
    simp only [hd] at this
    linear_combination -this
  have hW0sq : (du 0 * v 0) ^ 2 = 1 / μ := by
    have a : du 0 ^ 2 = 1 := by rw [← hEu, nU]
    have b : μ * v 0 ^ 2 = 1 := by rw [← hEv, nV]
    rw [mul_pow, a, one_mul, eq_div_iff hμ.ne']
    linear_combination b
  have hW0abs : |du 0 * v 0| = 1 / Real.sqrt μ := by
    rw [← Real.sqrt_sq_eq_abs, hW0sq, Real.sqrt_div' 1 hμ.le, Real.sqrt_one]
  have hI0 : (∫ x in Ioi (0:ℝ), u x * v x) = (du 0 * v 0) / (lam - μ) := by
    have hderiv : ∀ x ∈ Ici (0:ℝ),
        HasDerivAt (fun x => du x * v x - u x * dv x) (-(lam - μ) * (u x * v x)) x := by
      intro x hx
      have := ((hu.second x hx).mul (hv.first x hx)).sub ((hu.first x hx).mul (hv.second x hx))
      exact this.congr_deriv (by (try simp only [Pi.mul_apply, Pi.sub_apply]); ring)
    have hlim : Tendsto (fun x => du x * v x - u x * dv x) atTop (𝓝 0) := by
      have := (hu.derivDecay.mul hv.decay).sub (hu.decay.mul hv.derivDecay)
      convert this using 2 <;> first | ring | (funext y; ring)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hi.const_mul (-(lam - μ))) hlim
    rw [integral_const_mul] at this
    simp only [hz, hd] at this
    rw [eq_div_iff hD]
    linear_combination -this
  have hI1 : (∫ x in Ioi (0:ℝ), x * u x * v x) = 2 * (du 0 * v 0) / (lam - μ)^3 := by
    have hderiv : ∀ x ∈ Ici (0:ℝ),
        HasDerivAt (fun y => (2 * (du y * dv y) - 2 * ((y - (lam + μ) / 2) * (u y * v y))
          - 2 * (du y * v y - u y * dv y) / (lam - μ)
          - (lam - μ) * (y * (du y * v y - u y * dv y))) / (lam - μ) ^ 2) (x * u x * v x) x := by
      intro x hx
      have h1 := hu.first x hx
      have h2 := hu.second x hx
      have g1 := hv.first x hx
      have g2 := hv.second x hx
      have := (((((h2.mul g2).const_mul 2).sub
        ((((hasDerivAt_id' x).sub_const ((lam + μ) / 2)).mul (h1.mul g1)).const_mul 2)).sub
        ((((h2.mul g1).sub (h1.mul g2)).const_mul 2).div_const (lam - μ))).sub
        (((hasDerivAt_id' x).mul ((h2.mul g1).sub (h1.mul g2))).const_mul (lam - μ))).div_const
        ((lam - μ) ^ 2)
      exact this.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply]; field_simp; ring)
    have hlim : Tendsto (fun y => (2 * (du y * dv y) - 2 * ((y - (lam + μ) / 2) * (u y * v y))
          - 2 * (du y * v y - u y * dv y) / (lam - μ)
          - (lam - μ) * (y * (du y * v y - u y * dv y))) / (lam - μ) ^ 2) atTop (𝓝 0) := by
      have hT := hu.derivDecay.mul hv.derivDecay
      have hX := (hu.linearDecay.mul hv.decay).sub ((hu.decay.mul hv.decay).const_mul ((lam + μ) / 2))
      have hW := (hu.derivDecay.mul hv.decay).sub (hu.decay.mul hv.derivDecay)
      have hXW := (hu.linearDerivDecay.mul hv.decay).sub (hu.linearDecay.mul hv.derivDecay)
      have := ((((hT.const_mul 2).sub (hX.const_mul 2)).sub ((hW.const_mul 2).div_const (lam - μ))).sub
        (hXW.const_mul (lam - μ))).div_const ((lam - μ) ^ 2)
      convert this using 2 <;> first | ring | (funext y; ring)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hj hlim
    rw [this]
    simp only [hz, hd]
    field_simp
    ring
  have hS1 : IntegrableOn (fun x => (stair x - 2*x) * (u x * v x)) (Ioi 0) := by
    refine Integrable.mono' (hi.norm.const_mul 4) ?_ ?_
    · exact ((by fun_prop : Measurable fun x => stair x - 2 * x).aestronglyMeasurable).mul
        hi.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using stair_bound1 x hx) (norm_nonneg _)
  have hS2 : IntegrableOn (fun x => (stair x - (2*x-2)) * (u x * v x)) (Ioi 0) := by
    refine Integrable.mono' (hi.norm.const_mul 2) ?_ ?_
    · exact ((by fun_prop : Measurable fun x => stair x - (2 * x - 2)).aestronglyMeasurable).mul
        hi.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using stair_bound2 x hx) (norm_nonneg _)
  have hsplit1 : (∫ x in Ioi (0:ℝ), stair x * u x * v x)
      = (∫ x in Ioi (0:ℝ), (stair x - 2*x) * (u x * v x)) + 2 * (2 * (du 0 * v 0) / (lam - μ)^3) := by
    have e : (fun x => stair x * u x * v x)
        = fun x => (stair x - 2*x) * (u x * v x) + 2 * (x * u x * v x) := by
      funext x; ring
    rw [e, integral_add hS1 (hj.const_mul 2), integral_const_mul, hI1]
  have hsplit2 : (∫ x in Ioi (0:ℝ), stair x * u x * v x)
      = (∫ x in Ioi (0:ℝ), (stair x - (2*x-2)) * (u x * v x))
        + (2 * (2 * (du 0 * v 0) / (lam - μ)^3) - 2 * ((du 0 * v 0) / (lam - μ))) := by
    have e : (fun x => stair x * u x * v x)
        = fun x => (stair x - (2*x-2)) * (u x * v x) + (2 * (x * u x * v x) - 2 * (u x * v x)) := by
      funext x; ring
    have hsub : IntegrableOn (fun x => 2 * (x * u x * v x) - 2 * (u x * v x)) (Ioi 0) :=
      (hj.const_mul 2).sub (hi.const_mul 2)
    rw [e, integral_add hS2 hsub,
      integral_sub (hj.const_mul 2) (hi.const_mul 2), integral_const_mul, integral_const_mul, hI1, hI0]
  have hUV : IntegrableOn (fun x => u x ^ 2 + v x ^ 2) (Ioi 0) := hU.add hV
  have hUVi : (∫ x in Ioi (0:ℝ), (u x ^ 2 + v x ^ 2)) = 2 := by
    rw [integral_add hU hV, nU, nV]; norm_num
  have hamgm : ∀ x, |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
    intro x
    rw [abs_mul]
    nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
  have hB1 : |∫ x in Ioi (0:ℝ), (stair x - 2*x) * (u x * v x)| ≤ 4 := by
    have hb : ∀ x ∈ Ioi (0:ℝ), ‖(stair x - 2*x) * (u x * v x)‖ ≤ 2 * (u x ^ 2 + v x ^ 2) := by
      intro x hx
      have h1 := stair_bound1 x hx
      have h2 := hamgm x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |stair x - 2*x| * |u x * v x| ≤ 4 * ((u x ^ 2 + v x ^ 2) / 2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 2 * (u x ^ 2 + v x ^ 2) := by ring
    have := norm_integral_le_of_norm_le (hUV.const_mul 2) (ae_restrict_of_forall_mem measurableSet_Ioi hb)
    rw [integral_const_mul, hUVi, Real.norm_eq_abs] at this
    linarith
  have hB2 : |∫ x in Ioi (0:ℝ), (stair x - (2*x-2)) * (u x * v x)| ≤ 2 := by
    have hb : ∀ x ∈ Ioi (0:ℝ), ‖(stair x - (2*x-2)) * (u x * v x)‖ ≤ (u x ^ 2 + v x ^ 2) := by
      intro x hx
      have h1 := stair_bound2 x hx
      have h2 := hamgm x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |stair x - (2*x-2)| * |u x * v x| ≤ 2 * ((u x ^ 2 + v x ^ 2) / 2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = (u x ^ 2 + v x ^ 2) := by ring
    have := norm_integral_le_of_norm_le hUV (ae_restrict_of_forall_mem measurableSet_Ioi hb)
    rw [hUVi, Real.norm_eq_abs] at this
    linarith
  have hc1 : |2 * (2 * (du 0 * v 0) / (lam - μ)^3)| = 4 / (Real.sqrt μ * |lam - μ|^3) := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, hW0abs, abs_two]
    field_simp
    ring
  have hc2 : |2 * (2 * (du 0 * v 0) / (lam - μ)^3) - 2 * ((du 0 * v 0) / (lam - μ))|
      = |4 / (lam - μ)^2 - 2| / (Real.sqrt μ * |lam - μ|) := by
    rw [show 2 * (2 * (du 0 * v 0) / (lam - μ)^3) - 2 * ((du 0 * v 0) / (lam - μ))
        = (du 0 * v 0) * (4 / (lam - μ)^2 - 2) / (lam - μ) by field_simp; ring]
    rw [abs_div, abs_mul, hW0abs]
    ring
  unfold mixedEstimate entry
  constructor
  · rw [← hc1, hsplit1]; exact aux_abs _ _ _ hB1
  · rw [← hc2, hsplit2]; exact aux_abs _ _ _ hB2

theorem OMA.solution : type_of% @OMA.S_mo_443818.main := by
  exact ⟨part1, fun lam μ u du v dv hu hv hμ hne hz hd hi hj hU hV nU nV =>
    part2 lam μ u du v dv hu hv hμ hne hz hd hi hj hU hV nU nV⟩
