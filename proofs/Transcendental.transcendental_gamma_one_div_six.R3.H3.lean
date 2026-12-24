import OMAReductions.R_Transcendental_transcendental_gamma_one_div_six_R3

/-!
# Lerch's formula for `hurwitzZeta` at `s = 0`

We prove `HasDerivAt (hurwitzZeta (a : UnitAddCircle)) ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) 0`
for every `a ∈ Set.Ioc (0 : ℝ) 1` (and in particular for `a ∈ {1, 1 / 3, 2 / 3}`) via Bohr–Mollerup:

1. Extend `hurwitzZeta` to a non-periodic function `Z x s` on `x > 0` satisfying
   `Z (x + 1) s = Z x s - (x : ℂ) ^ (-s)` for all `s`, agreeing with `∑' n, (n + x) ^ (-s)` on `1 < re s`.
2. Deduce `Z x (conj s) = conj (Z x s)` for `s ≠ 1`, so `deriv (Z x) 0` is real, and
   `f x := (deriv (Z x) 0).re` satisfies `f (x + 1) = f x + Real.log x`.
3. Show `ConvexOn ℝ (Set.Ioi 0) f` by analytically continuing the convexity defect
   `a * Z x₁ s + b * Z x₂ s - Z (a * x₁ + b * x₂) s` as a uniformly convergent series on `-1/2 < re s < 2`.
4. Apply `Real.BohrMollerup.tendsto_logGammaSeq` and `tendsto_log_gamma` to get `f x - f 1 = log (Gamma x)`.
5. Differentiate the duplication identity `hurwitzZeta (1/2) s = (2 ^ s - 1) * hurwitzZeta 1 s` at `s = 0`
   to pin `f (1 / 2) = -log 2 / 2` and hence `f 1 = -log (2 * π) / 2`.
-/

open Complex Real Filter Topology Set HurwitzZeta

namespace LerchFormula

private noncomputable def shift (x : ℝ) : ℕ := ⌈x⌉₊ - 1

private lemma shift_of_mem_Ioc {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : shift x = 0 := by
  have hc : ⌈x⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast h1)) (Nat.ceil_pos.mpr h0)
  simp [shift, hc]

private lemma shift_add_one {x : ℝ} (hx : 0 < x) : shift (x + 1) = shift x + 1 := by
  have h1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have h2 : ⌈x + 1⌉₊ = ⌈x⌉₊ + 1 := Nat.ceil_add_one hx.le
  dsimp [shift]; omega

private lemma frac_mem_Ioc {x : ℝ} (hx : 0 < x) : 0 < x - shift x ∧ x - shift x ≤ 1 := by
  have h1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hlt : ((shift x : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by dsimp [shift]; omega)
  have hle : x ≤ ((⌈x⌉₊ : ℕ) : ℝ) := Nat.le_ceil x
  have hcast : ((⌈x⌉₊ : ℕ) : ℝ) = (shift x : ℝ) + 1 := by
    exact_mod_cast (show ⌈x⌉₊ = shift x + 1 by dsimp [shift]; omega)
  constructor <;> linarith

private noncomputable def Z (x : ℝ) (s : ℂ) : ℂ :=
  hurwitzZeta (x : UnitAddCircle) s -
    ∑ j ∈ Finset.range (shift x), (((x - shift x) + j : ℝ) : ℂ) ^ (-s)

private lemma Z_of_mem_Ioc {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (s : ℂ) :
    Z x s = hurwitzZeta (x : UnitAddCircle) s := by
  simp [Z, shift_of_mem_Ioc h0 h1]

private lemma Z_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    Z (x + 1) s = Z x s - (x : ℂ) ^ (-s) := by
  have hsh := shift_add_one hx
  have hper : ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add, show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1,
      add_zero]
  have hr : (x + 1) - (shift (x + 1) : ℝ) = x - (shift x : ℝ) := by
    rw [hsh]; push_cast; ring
  have hlast : (x - (shift x : ℝ)) + (shift x : ℝ) = x := by ring
  simp only [Z, hper]
  rw [hr, hsh, Finset.sum_range_succ, hlast]
  ring

private lemma hasDerivAt_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w)) (-((x : ℂ) ^ (-s) * (Real.log x : ℂ))) s := by
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd := ((hasDerivAt_id s).neg).const_cpow (Or.inl h0)
  have hval : (x : ℂ) ^ (-s) * Complex.log (x : ℂ) * (-1) = -((x : ℂ) ^ (-s) * (Real.log x : ℂ)) := by
    rw [← Complex.ofReal_log hx.le]; ring
  simpa only [Pi.neg_apply, id_eq, hval] using hd

private lemma differentiableAt_Z {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (Z x) s := by
  refine (differentiableAt_hurwitzZeta _ hs).sub ?_
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hpos : 0 < (x - shift x) + j := by linarith [(frac_mem_Ioc hx).1, Nat.cast_nonneg (α := ℝ) j]
  exact (hasDerivAt_ofReal_cpow_neg hpos s).differentiableAt

private lemma differentiable_Z_sub_Z {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) :
    Differentiable ℂ (fun s => Z x₁ s - Z x₂ s) := by
  intro s
  have hsub : (fun w => Z x₁ w - Z x₂ w) = fun w =>
      (hurwitzZeta (x₁ : UnitAddCircle) w - hurwitzZeta (x₂ : UnitAddCircle) w) -
        (∑ j ∈ Finset.range (shift x₁), (((x₁ - shift x₁) + j : ℝ) : ℂ) ^ (-w)) +
        (∑ j ∈ Finset.range (shift x₂), (((x₂ - shift x₂) + j : ℝ) : ℂ) ^ (-w)) := by
    ext w; simp [Z]; ring
  rw [hsub]
  refine (((differentiable_hurwitzZeta_sub_hurwitzZeta _ _ s).sub ?_).add ?_)
  · refine DifferentiableAt.fun_sum fun j _ => ?_
    have hpos : 0 < (x₁ - shift x₁) + j := by linarith [(frac_mem_Ioc h₁).1, Nat.cast_nonneg (α := ℝ) j]
    exact (hasDerivAt_ofReal_cpow_neg hpos s).differentiableAt
  · refine DifferentiableAt.fun_sum fun j _ => ?_
    have hpos : 0 < (x₂ - shift x₂) + j := by linarith [(frac_mem_Ioc h₂).1, Nat.cast_nonneg (α := ℝ) j]
    exact (hasDerivAt_ofReal_cpow_neg hpos s).differentiableAt

private lemma coe_unitAddCircle_add_nat (r : ℝ) (k : ℕ) :
    ((r + (k : ℕ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, QuotientAddGroup.mk_add,
      show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1, add_zero, ih]

private lemma hasSum_Z_of_one_lt_re {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n + x : ℝ) : ℂ) ^ (-s)) (Z x s) := by
  set k := shift x
  set r := x - k
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨(frac_mem_Ioc hx).1.le, (frac_mem_Ioc hx).2⟩
  have hcoe : (x : UnitAddCircle) = (r : UnitAddCircle) := by
    have hxrk : x = r + (k : ℕ) := by dsimp [r]; ring
    rw [hxrk, coe_unitAddCircle_add_nat]
  have hbase := hasSum_hurwitzZeta_of_one_lt_re hr hs
  have hbase' : HasSum (fun n : ℕ => ((r + n : ℝ) : ℂ) ^ (-s)) (hurwitzZeta (r : UnitAddCircle) s) := by
    refine hbase.congr_fun fun n => ?_
    rw [one_div, ← Complex.cpow_neg]
    congr 1; push_cast; ring
  have hshift := (hasSum_nat_add_iff' k (f := fun n : ℕ => ((r + n : ℝ) : ℂ) ^ (-s))).mpr hbase'
  rw [← hcoe] at hshift
  refine hshift.congr_fun fun n => ?_
  congr 1; dsimp [r]; push_cast; ring

private lemma hasDerivAt_conj_conj {g : ℂ → ℂ} {s g' : ℂ}
    (hg : HasDerivAt g g' (starRingEnd ℂ s)) :
    HasDerivAt (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ g') s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.conjCLE.continuous
  have ht0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    have h0 : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using hcont.tendsto (0 : ℂ)
    exact ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
  have h := (hcont.tendsto _).comp (hg.comp ht0)
  refine h.congr fun t => ?_
  simp [Function.comp_def, smul_eq_mul, map_inv₀, map_sub, map_add, map_mul]

private lemma isPreconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
  have hr : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hr 1).isPreconnected

private lemma conj_Z_conj {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    starRingEnd ℂ (Z x (starRingEnd ℂ s)) = Z x s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd1 : DifferentiableOn ℂ (Z x) {(1 : ℂ)}ᶜ :=
    fun w hw => (differentiableAt_Z hx hw).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun w => starRingEnd ℂ (Z x (starRingEnd ℂ w))) {(1 : ℂ)}ᶜ := by
    intro w hw
    have hw' : starRingEnd ℂ w ≠ 1 := fun h => hw (by simpa using congrArg (starRingEnd ℂ) h)
    exact (hasDerivAt_conj_conj (differentiableAt_Z hx hw').hasDerivAt).differentiableAt.differentiableWithinAt
  have ha1 : AnalyticOnNhd ℂ (Z x) {(1 : ℂ)}ᶜ := (analyticOnNhd_iff_differentiableOn hopen).mpr hd1
  have ha2 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (Z x (starRingEnd ℂ w))) {(1 : ℂ)}ᶜ :=
    (analyticOnNhd_iff_differentiableOn hopen).mpr hd2
  have heq_right : ∀ w : ℂ, 1 < w.re → starRingEnd ℂ (Z x (starRingEnd ℂ w)) = Z x w := by
    intro w hw
    have hw' : 1 < (starRingEnd ℂ w).re := by simpa using hw
    have h1 := (hasSum_Z_of_one_lt_re hx hw').map Complex.conjCLE.toLinearMap.toAddMonoidHom
      Complex.conjCLE.continuous
    have h2 := hasSum_Z_of_one_lt_re hx hw
    refine h1.unique (h2.congr_fun fun n => ?_)
    have hpos : (0 : ℝ) < n + x := by positivity
    have harg : ((n + x : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
    have hc := Complex.cpow_conj ((n + x : ℝ) : ℂ) (-(starRingEnd ℂ w)) harg
    simpa [Complex.conj_ofReal, map_neg] using hc.symm
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), starRingEnd ℂ (Z x (starRingEnd ℂ w)) = Z x w := by
    have hopen2 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem2 : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by norm_num
    have hev : ∀ᶠ w in 𝓝[≠] (2 : ℂ), 1 < w.re :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen2.mem_nhds hmem2)
    exact hev.frequently.mono heq_right
  exact (ha2.eqOn_of_preconnected_of_frequently_eq ha1 isPreconnected_compl_one (by norm_num) hfreq) hs

private lemma deriv_Z_zero_im {x : ℝ} (hx : 0 < x) : (deriv (Z x) 0).im = 0 := by
  have hd := (differentiableAt_Z hx (s := 0) (by norm_num)).hasDerivAt
  have hd' : HasDerivAt (fun w => starRingEnd ℂ (Z x (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv (Z x) 0)) 0 :=
    hasDerivAt_conj_conj (s := 0) (by rwa [map_zero])
  have hev : (fun w => starRingEnd ℂ (Z x (starRingEnd ℂ w))) =ᶠ[𝓝 (0 : ℂ)] Z x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ))]
      with w hw
    exact conj_Z_conj hx hw
  have heq : starRingEnd ℂ (deriv (Z x) 0) = deriv (Z x) 0 :=
    (hd'.congr_of_eventuallyEq hev.symm).unique hd
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

private noncomputable def f (x : ℝ) : ℝ := (deriv (Z x) 0).re

private lemma hasDerivAt_Z_zero {x : ℝ} (hx : 0 < x) : HasDerivAt (Z x) (f x : ℂ) 0 := by
  have hd := (differentiableAt_Z hx (s := 0) (by norm_num)).hasDerivAt
  have heq : deriv (Z x) 0 = (f x : ℂ) := by
    apply Complex.ext
    · simp [f]
    · simp [deriv_Z_zero_im hx]
  rwa [heq] at hd

private lemma f_add_one {x : ℝ} (hx : 0 < x) : f (x + 1) = f x + Real.log x := by
  have h1 : HasDerivAt (Z (x + 1)) ((f x : ℂ) - (-((x : ℂ) ^ (-(0 : ℂ)) * (Real.log x : ℂ)))) 0 := by
    have heq : Z (x + 1) = fun s => Z x s - (x : ℂ) ^ (-s) := funext (Z_add_one hx)
    rw [heq]
    exact (hasDerivAt_Z_zero hx).sub (hasDerivAt_ofReal_cpow_neg hx 0)
  have h2 := hasDerivAt_Z_zero (by linarith : 0 < x + 1)
  have hu := h2.unique h1
  have hre := congrArg Complex.re hu
  simp at hre
  exact hre

/- ### Second-order bound and convexity of `f` -/

private def stripV : Set ℂ := {s : ℂ | -(1 / 2 : ℝ) < s.re ∧ s.re < 2 ∧ |s.im| < 1}

private lemma isOpen_stripV : IsOpen stripV :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))

private lemma convex_stripV : Convex ℝ stripV := by
  intro s hs t ht a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | _ <;> nlinarith [hs.1, ht.1]
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | _ <;> nlinarith [hs.2.1, ht.2.1]
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |a * s.im + b * t.im| ≤ |a * s.im| + |b * t.im| := abs_add_le _ _
      _ = a * |s.im| + b * |t.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < 1 := by rcases ha.eq_or_lt with rfl | _ <;> nlinarith [hs.2.2, ht.2.2]

private lemma norm_exp_neg_mul_log {s : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-s * (Real.log t : ℂ))‖ = t ^ (-s.re) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos ht]
  congr 1
  simp [Complex.mul_re, mul_comm]

private lemma second_order_convex_bound {s : ℂ} (hs : s ∈ stripV)
    {y₁ y₂ a b : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (min y₁ y₂) (max y₁ y₂), 12 * t ^ (-s.re - 2) ≤ K) :
    ‖(a : ℂ) * (y₁ : ℂ) ^ (-s) + (b : ℂ) * (y₂ : ℂ) ^ (-s) -
        ((a * y₁ + b * y₂ : ℝ) : ℂ) ^ (-s)‖ ≤ K * (y₁ - y₂) ^ 2 := by
  let g (t : ℝ) : ℂ := Complex.exp (-s * (Real.log t : ℂ))
  let g' (t : ℝ) : ℂ := Complex.exp (-s * (Real.log t : ℂ)) * (-s * ((t⁻¹ : ℝ) : ℂ))
  let g'' (t : ℝ) : ℂ := Complex.exp (-s * (Real.log t : ℂ)) * (s * (s + 1) * (((t ^ 2)⁻¹ : ℝ) : ℂ))
  have hg_eq : ∀ t : ℝ, 0 < t → (t : ℂ) ^ (-s) = g t := fun t ht => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le]
    simp [g, mul_comm]
  have hdg : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := fun t ht => by
    have hlog : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log ht.ne').ofReal_comp
    have h1 := (hlog.const_mul (-s)).cexp
    convert h1 using 1
  have hdg' : ∀ t : ℝ, 0 < t → HasDerivAt g' (g'' t) t := fun t ht => by
    have hinv : HasDerivAt (fun u : ℝ => ((u⁻¹ : ℝ) : ℂ)) (((-(t ^ 2)⁻¹ : ℝ) : ℂ)) t :=
      (hasDerivAt_inv ht.ne').ofReal_comp
    have hval : g' t * (-s * ((t⁻¹ : ℝ) : ℂ)) + g t * (-s * ((-(t ^ 2)⁻¹ : ℝ) : ℂ)) = g'' t := by
      dsimp only [g, g', g'']; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    rw [← hval]
    exact (hdg t ht).mul (hinv.const_mul (-s))
  have hns : ‖s‖ ≤ 3 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    linarith [hs.2.2]
  have hns1 : ‖s + 1‖ ≤ 4 := (norm_add_le s 1).trans (by simp; linarith)
  let S := Icc (min y₁ y₂) (max y₁ y₂)
  have hSpos : ∀ t ∈ S, 0 < t := fun t ht => lt_of_lt_of_le (lt_min hy₁ hy₂) ht.1
  have hnorm_g'' : ∀ t ∈ S, ‖deriv g' t‖ ≤ K := fun t ht => by
    have htpos := hSpos t ht
    rw [(hdg' t htpos).deriv]
    have h1 : ‖g'' t‖ = ‖s‖ * ‖s + 1‖ * t ^ (-s.re - 2) := by
      simp only [g'', norm_mul, norm_exp_neg_mul_log htpos, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_pow, abs_of_pos htpos]
      rw [Real.rpow_sub htpos, Real.rpow_two, div_eq_mul_inv]; ring
    rw [h1]
    calc ‖s‖ * ‖s + 1‖ * t ^ (-s.re - 2)
        ≤ (3 * 4) * t ^ (-s.re - 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hns hns1 (norm_nonneg _) (by norm_num))
            (Real.rpow_nonneg htpos.le _)
      _ = 12 * t ^ (-s.re - 2) := by ring
      _ ≤ K := hbound t ht
  let y₀ := a * y₁ + b * y₂
  have hy₀S : y₀ ∈ S := ⟨by nlinarith [min_le_left y₁ y₂, min_le_right y₁ y₂],
    by nlinarith [le_max_left y₁ y₂, le_max_right y₁ y₂]⟩
  have hy₁S : y₁ ∈ S := ⟨min_le_left _ _, le_max_left _ _⟩
  have hy₂S : y₂ ∈ S := ⟨min_le_right _ _, le_max_right _ _⟩
  have hrem : ∀ y ∈ S, ‖g y - g y₀ - g' y₀ * ((y - y₀ : ℝ) : ℂ)‖ ≤ K * (y - y₀) ^ 2 := by
    intro y hy
    let h (t : ℝ) : ℂ := g t - g y₀ - g' y₀ * ((t - y₀ : ℝ) : ℂ)
    let T := Icc (min y y₀) (max y y₀)
    have hTS : T ⊆ S := Icc_subset_Icc (le_min hy.1 hy₀S.1) (max_le hy.2 hy₀S.2)
    have hdh : ∀ t ∈ T, HasDerivAt h (g' t - g' y₀) t := fun t ht => by
      have hlin : HasDerivAt (fun u : ℝ => ((u - y₀ : ℝ) : ℂ)) (1 : ℂ) t := by
        simpa using ((hasDerivAt_id t).sub_const y₀).ofReal_comp
      simpa only [h, mul_one] using
        ((hdg t (hSpos t (hTS ht))).sub_const (g y₀)).fun_sub (hlin.const_mul (g' y₀))
    have hdh_bound : ∀ t ∈ T, ‖deriv h t‖ ≤ K * |y - y₀| := fun t ht => by
      rw [(hdh t ht).deriv]
      have hmv := (convex_Icc (min y₁ y₂) (max y₁ y₂)).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (hdg' u (hSpos u hu)).differentiableAt) hnorm_g'' hy₀S (hTS ht)
      rw [Real.norm_eq_abs] at hmv
      have hdist : |t - y₀| ≤ |y - y₀| := by
        rcases le_total y y₀ with hle | hle
        · have ht1 : y ≤ t := by simpa [min_eq_left hle] using ht.1
          have ht2 : t ≤ y₀ := by simpa [max_eq_right hle] using ht.2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · have ht1 : y₀ ≤ t := by simpa [min_eq_right hle] using ht.1
          have ht2 : t ≤ y := by simpa [max_eq_left hle] using ht.2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      exact hmv.trans (mul_le_mul_of_nonneg_left hdist hK)
    have hmv2 := (convex_Icc (min y y₀) (max y y₀)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hdh t ht).differentiableAt) hdh_bound
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    have hy0_zero : h y₀ = 0 := by simp [h]
    rw [hy0_zero, sub_zero, Real.norm_eq_abs] at hmv2
    calc ‖h y‖ ≤ K * |y - y₀| * |y - y₀| := hmv2
      _ = K * (y - y₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hy₀pos : 0 < y₀ := hSpos y₀ hy₀S
  rw [hg_eq y₁ hy₁, hg_eq y₂ hy₂, hg_eq y₀ hy₀pos]
  have hdecomp : (a : ℂ) * g y₁ + (b : ℂ) * g y₂ - g y₀ =
      (a : ℂ) * (g y₁ - g y₀ - g' y₀ * ((y₁ - y₀ : ℝ) : ℂ)) +
      (b : ℂ) * (g y₂ - g y₀ - g' y₀ * ((y₂ - y₀ : ℝ) : ℂ)) := by
    have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have h2 : (a : ℂ) * (y₁ : ℂ) + (b : ℂ) * (y₂ : ℂ) = (y₀ : ℂ) := by dsimp [y₀]; push_cast; rfl
    push_cast
    linear_combination g y₀ * h1 + g' y₀ * (h2 - (y₀ : ℂ) * h1)
  rw [hdecomp]
  have h1 := hrem y₁ hy₁S
  have h2 := hrem y₂ hy₂S
  have he1 : y₁ - y₀ = b * (y₁ - y₂) := by dsimp [y₀]; linear_combination -y₁ * hab
  have he2 : y₂ - y₀ = -a * (y₁ - y₂) := by dsimp [y₀]; linear_combination -y₂ * hab
  calc ‖(a : ℂ) * (g y₁ - g y₀ - g' y₀ * ((y₁ - y₀ : ℝ) : ℂ)) +
        (b : ℂ) * (g y₂ - g y₀ - g' y₀ * ((y₂ - y₀ : ℝ) : ℂ))‖
      ≤ ‖(a : ℂ) * (g y₁ - g y₀ - g' y₀ * ((y₁ - y₀ : ℝ) : ℂ))‖ +
        ‖(b : ℂ) * (g y₂ - g y₀ - g' y₀ * ((y₂ - y₀ : ℝ) : ℂ))‖ := norm_add_le _ _
    _ = a * ‖g y₁ - g y₀ - g' y₀ * ((y₁ - y₀ : ℝ) : ℂ)‖ +
        b * ‖g y₂ - g y₀ - g' y₀ * ((y₂ - y₀ : ℝ) : ℂ)‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (K * (y₁ - y₀) ^ 2) + b * (K * (y₂ - y₀) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = a * b * K * (y₁ - y₂) ^ 2 := by rw [he1, he2]; linear_combination a * b * K * (y₁ - y₂) ^ 2 * hab
    _ ≤ 1 * K * (y₁ - y₂) ^ 2 := by
          have hab1 : a * b ≤ 1 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab1 hK) (sq_nonneg _)
    _ = K * (y₁ - y₂) ^ 2 := by ring

private lemma convexOn_rpow_neg {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ => y ^ (-t)) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi 0) ?_ ?_ ?_
  · intro y hy
    exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hy).ne')).differentiableAt.differentiableWithinAt
  · have hderiv : EqOn (deriv fun y : ℝ => y ^ (-t)) (fun y : ℝ => (-t) * y ^ (-t - 1)) (Ioi 0) := by
      intro y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hy).ne')).deriv
    refine (DifferentiableOn.congr (f := fun y : ℝ => (-t) * y ^ (-t - 1)) ?_ hderiv)
    intro y hy
    exact ((Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hy).ne')).const_mul (-t)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := mem_Ioi.mp hy
    have hderiv_ev : (deriv fun u : ℝ => u ^ (-t)) =ᶠ[𝓝 y] (fun u : ℝ => (-t) * u ^ (-t - 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
      exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).deriv
    have hd2 : deriv (deriv fun u : ℝ => u ^ (-t)) y = (-t) * ((-t - 1) * y ^ (-t - 1 - 1)) := by
      rw [hderiv_ev.deriv_eq]
      exact ((Real.hasDerivAt_rpow_const (Or.inl hypos.ne')).const_mul (-t)).deriv
    change 0 ≤ deriv (deriv fun u : ℝ => u ^ (-t)) y
    rw [hd2]
    have h1 : 0 ≤ (-t) * (-t - 1) := by nlinarith
    have h2 : 0 ≤ y ^ (-t - 1 - 1) := Real.rpow_nonneg hypos.le _
    nlinarith

private lemma convexOn_f : ConvexOn ℝ (Ioi (0 : ℝ)) f := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ioi 0, fun x₁ hx₁ x₂ hx₂ a b ha hb hab => ?_⟩
  rw [mem_Ioi] at hx₁ hx₂
  set x := a * x₁ + b * x₂
  have hx : 0 < x := by positivity
  let D (s : ℂ) : ℂ := (a : ℂ) * Z x₁ s + (b : ℂ) * Z x₂ s - Z x s
  let c (n : ℕ) (s : ℂ) : ℂ :=
    (a : ℂ) * ((n + x₁ : ℝ) : ℂ) ^ (-s) + (b : ℂ) * ((n + x₂ : ℝ) : ℂ) ^ (-s) -
      ((n + x : ℝ) : ℂ) ^ (-s)
  have hD_diff : Differentiable ℂ D := by
    have heq : D = fun s => (a : ℂ) * (Z x₁ s - Z x s) + (b : ℂ) * (Z x₂ s - Z x s) := by
      ext s; dsimp [D]
      have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination Z x s * h1
    rw [heq]
    exact ((differentiable_Z_sub_Z hx₁ hx).const_mul (a : ℂ)).add
      ((differentiable_Z_sub_Z hx₂ hx).const_mul (b : ℂ))
  set m := min x₁ x₂
  have hm : 0 < m := lt_min hx₁ hx₂
  let u (n : ℕ) : ℝ :=
    12 * (x₁ - x₂) ^ 2 * (if n = 0 then max 1 (m ^ (-4 : ℝ)) else (n : ℝ) ^ (-(3 / 2 : ℝ)))
  have hu_sum : Summable u := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have h1 : Summable (fun n : ℕ => if n = 0 then max 1 (m ^ (-4 : ℝ)) else (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine (summable_nat_add_iff 1).mp ?_
      simpa using (summable_nat_add_iff 1).mpr hp
    exact h1.mul_left _
  have hc_bound : ∀ n s, s ∈ stripV → ‖c n s‖ ≤ u n := by
    intro n s hs
    have hy₁ : 0 < (n : ℝ) + x₁ := by positivity
    have hy₂ : 0 < (n : ℝ) + x₂ := by positivity
    have hmid : a * ((n : ℝ) + x₁) + b * ((n : ℝ) + x₂) = (n : ℝ) + x := by
      dsimp [x]; linear_combination (n : ℝ) * hab
    have hdiff : ((n : ℝ) + x₁) - ((n : ℝ) + x₂) = x₁ - x₂ := by ring
    have hK_nn : 0 ≤ 12 * (if n = 0 then max 1 (m ^ (-4 : ℝ)) else (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      split_ifs <;> positivity
    have hres := second_order_convex_bound hs hy₁ hy₂ ha.le hb.le hab hK_nn (fun t ht => ?_)
    · rw [hmid, hdiff] at hres
      refine hres.trans_eq ?_
      dsimp only [u]; ring
    · have ht_lo : (n : ℝ) + m ≤ t := by
        have : min ((n : ℝ) + x₁) ((n : ℝ) + x₂) = (n : ℝ) + m := by
          dsimp [m]; rw [min_add_add_left]
        linarith [ht.1]
      have htpos : 0 < t := by linarith [ht_lo, hm, Nat.cast_nonneg (α := ℝ) n]
      have hexp_hi : -s.re - 2 ≤ -(3 / 2 : ℝ) := by linarith [hs.1]
      have hexp_lo : (-4 : ℝ) ≤ -s.re - 2 := by linarith [hs.2.1]
      split_ifs with hn0
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rcases le_total 1 t with ht1 | ht1
        · exact (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : -s.re - 2 ≤ 0)).trans
            (by simp)
        · have h1 : t ^ (-s.re - 2) ≤ t ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge htpos ht1 hexp_lo
          have h2 : t ^ (-4 : ℝ) ≤ m ^ (-4 : ℝ) := by
            have hmle : m ≤ t := by simpa [hn0] using ht_lo
            rw [Real.rpow_neg htpos.le, Real.rpow_neg hm.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hm 4) (Real.rpow_le_rpow hm.le hmle (by norm_num))
          exact (h1.trans h2).trans (le_max_right _ _)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hnt : (n : ℝ) ≤ t := by linarith
        have ht1 : (1 : ℝ) ≤ t := hn1.trans hnt
        calc t ^ (-s.re - 2) ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ht1 hexp_hi
          _ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg htpos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hnt (by norm_num))
  have hc_diff : ∀ n, DifferentiableOn ℂ (c n) stripV := fun n s _ => by
    have h1 := (hasDerivAt_ofReal_cpow_neg (by positivity : 0 < (n : ℝ) + x₁) s).differentiableAt
    have h2 := (hasDerivAt_ofReal_cpow_neg (by positivity : 0 < (n : ℝ) + x₂) s).differentiableAt
    have h3 := (hasDerivAt_ofReal_cpow_neg (by positivity : 0 < (n : ℝ) + x) s).differentiableAt
    exact (((h1.const_mul (a : ℂ)).add (h2.const_mul (b : ℂ))).sub h3).differentiableWithinAt
  have htsum_diff : DifferentiableOn ℂ (fun s => ∑' n, c n s) stripV :=
    differentiableOn_tsum_of_summable_norm hu_sum hc_diff isOpen_stripV hc_bound
  have hD_eq : ∀ s ∈ stripV, D s = ∑' n, c n s := by
    have haD : AnalyticOnNhd ℂ D stripV :=
      (analyticOnNhd_iff_differentiableOn isOpen_stripV).mpr hD_diff.differentiableOn
    have haS : AnalyticOnNhd ℂ (fun s => ∑' n, c n s) stripV :=
      (analyticOnNhd_iff_differentiableOn isOpen_stripV).mpr htsum_diff
    have h32 : ((3 / 2 : ℝ) : ℂ) ∈ stripV := by simp [stripV]; norm_num
    have hfreq : ∃ᶠ s in 𝓝[≠] ((3 / 2 : ℝ) : ℂ), D s = ∑' n, c n s := by
      have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : ((3 / 2 : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp; norm_num
      have hev : ∀ᶠ s in 𝓝[≠] ((3 / 2 : ℝ) : ℂ), 1 < s.re :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen.mem_nhds hmem)
      refine hev.frequently.mono fun s hs => ?_
      have hs1 := (hasSum_Z_of_one_lt_re hx₁ hs).mul_left (a : ℂ)
      have hs2 := (hasSum_Z_of_one_lt_re hx₂ hs).mul_left (b : ℂ)
      have hs3 := hasSum_Z_of_one_lt_re hx hs
      exact ((hs1.add hs2).sub hs3).tsum_eq.symm
    exact haD.eqOn_of_preconnected_of_frequently_eq haS convex_stripV.isPreconnected h32 hfreq
  have hD0 : D 0 = 0 := by
    rw [hD_eq 0 (by simp [stripV])]
    have hc0 : ∀ n, c n 0 = 0 := fun n => by
      simp only [c, neg_zero, Complex.cpow_zero, mul_one]
      have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination h1
    simp [hc0]
  have hD_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (D (t : ℂ)).re := by
    intro t ht
    have htV : (t : ℂ) ∈ stripV := by
      simp only [stripV, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [ht.1], by linarith [ht.2], by norm_num⟩
    rw [hD_eq (t : ℂ) htV]
    have hsum : Summable (fun n => c n (t : ℂ)) :=
      Summable.of_norm_bounded hu_sum fun n => hc_bound n (t : ℂ) htV
    have hre : (∑' n, c n (t : ℂ)).re = ∑' n, (c n (t : ℂ)).re :=
      (hsum.hasSum.map Complex.reCLM.toLinearMap.toAddMonoidHom Complex.reCLM.continuous).tsum_eq.symm
    rw [hre]
    refine tsum_nonneg fun n => ?_
    have hconv := (convexOn_rpow_neg ht.1).2 (by rw [mem_Ioi]; positivity : (n : ℝ) + x₁ ∈ Ioi 0)
      (by rw [mem_Ioi]; positivity : (n : ℝ) + x₂ ∈ Ioi 0) ha.le hb.le hab
    have hmid : a • ((n : ℝ) + x₁) + b • ((n : ℝ) + x₂) = (n : ℝ) + x := by
      simp only [smul_eq_mul]; dsimp [x]; linear_combination (n : ℝ) * hab
    rw [hmid] at hconv
    have hcr : (c n (t : ℂ)).re =
        a * ((n : ℝ) + x₁) ^ (-t) + b * ((n : ℝ) + x₂) ^ (-t) - ((n : ℝ) + x) ^ (-t) := by
      have hpow : ∀ y : ℝ, 0 < y → ((y : ℂ) ^ (-(t : ℂ))).re = y ^ (-t) := fun y hy => by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hy.le, Complex.ofReal_re]
      simp only [c, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hpow _ (by positivity : 0 < (n : ℝ) + x₁),
        hpow _ (by positivity : 0 < (n : ℝ) + x₂), hpow _ (by positivity : 0 < (n : ℝ) + x)]
    rw [hcr]
    simpa [smul_eq_mul] using sub_nonneg.mpr hconv
  have hslope : Tendsto (fun t : ℝ => (D (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv D 0).re) := by
    have h1 : HasDerivAt (fun t : ℝ => D (t : ℂ)) (deriv D 0) 0 :=
      (hD_diff 0).hasDerivAt.comp_ofReal
    have h := (Complex.continuous_re.continuousAt.tendsto).comp h1.tendsto_slope_zero_right
    refine h.congr fun t => ?_
    simp only [Function.comp_def, zero_add, Complex.ofReal_zero, hD0, sub_zero, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, div_eq_inv_mul]
  have hgev : 0 ≤ (deriv D 0).re := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact div_nonneg (hD_nonneg t ht) ht.1.le
  have hD_deriv_val : HasDerivAt D ((a : ℂ) * (f x₁ : ℂ) + (b : ℂ) * (f x₂ : ℂ) - (f x : ℂ)) 0 :=
    (((hasDerivAt_Z_zero hx₁).const_mul (a : ℂ)).add
      ((hasDerivAt_Z_zero hx₂).const_mul (b : ℂ))).sub (hasDerivAt_Z_zero hx)
  rw [hD_deriv_val.deriv] at hgev
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hgev
  simpa [smul_eq_mul] using sub_nonneg.mp hgev

private lemma f_sub_f_one {x : ℝ} (hx : 0 < x) : f x - f 1 = Real.log (Real.Gamma x) :=
  tendsto_nhds_unique
    (Real.BohrMollerup.tendsto_logGammaSeq convexOn_f (fun hy => f_add_one hy) hx)
    (Real.BohrMollerup.tendsto_log_gamma hx)

/- ### Duplication identity and normalization at `x = 1` -/

private lemma hurwitzZeta_half_eq {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s =
      ((2 : ℂ) ^ s - 1) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) s := by
  have hopen : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have ha1 : AnalyticOnNhd ℂ (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) {(1 : ℂ)}ᶜ :=
    (analyticOnNhd_iff_differentiableOn hopen).mpr fun w hw =>
      (differentiableAt_hurwitzZeta _ hw).differentiableWithinAt
  have ha2 : AnalyticOnNhd ℂ (fun w => ((2 : ℂ) ^ w - 1) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) w)
      {(1 : ℂ)}ᶜ := by
    refine (analyticOnNhd_iff_differentiableOn hopen).mpr fun w hw => ?_
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ z - 1) w :=
      ((differentiableAt_id.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).sub
        (differentiableAt_const _))
    exact (h2.mul (differentiableAt_hurwitzZeta _ hw)).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
      hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w =
        ((2 : ℂ) ^ w - 1) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) w := by
    have hopen2 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : ∀ᶠ w in 𝓝[≠] (2 : ℂ), 1 < w.re :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hopen2.mem_nhds (by norm_num : (2 : ℂ) ∈ {w : ℂ | 1 < w.re}))
    refine hev.frequently.mono fun w hw => ?_
    have h1 := hasSum_hurwitzZeta_of_one_lt_re (a := 1) (by norm_num) hw
    have hhalf := hasSum_hurwitzZeta_of_one_lt_re (a := 1 / 2) (by norm_num) hw
    have hhalf_s := hhalf.mul_left ((2 : ℂ) ^ (-w))
    have h1_s := h1.mul_left ((2 : ℂ) ^ (-w))
    have heven : HasSum (fun n : ℕ => 1 / ((2 * n + 1 : ℕ) : ℂ) ^ w)
        ((2 : ℂ) ^ (-w) * hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w) := by
      refine hhalf_s.congr_fun fun n => ?_
      rw [Complex.cpow_neg, inv_mul_eq_div, div_div, mul_comm _ ((2 : ℂ) ^ w),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        show (n : ℂ) + ((1 / 2 : ℝ) : ℂ) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ n + 1 / 2)]
      congr 2; push_cast; ring
    have hodd : HasSum (fun n : ℕ => 1 / ((2 * n + 2 : ℕ) : ℂ) ^ w)
        ((2 : ℂ) ^ (-w) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) w) := by
      refine h1_s.congr_fun fun n => ?_
      rw [Complex.cpow_neg, inv_mul_eq_div, div_div, mul_comm _ ((2 : ℂ) ^ w),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        show (n : ℂ) + ((1 : ℝ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ n + 1)]
      congr 2; push_cast; ring
    have hall : HasSum (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℂ) ^ w)
        (hurwitzZeta ((1 : ℝ) : UnitAddCircle) w) := by
      refine h1.congr_fun fun m => ?_
      push_cast; rfl
    have hsum_eq :
        (2 : ℂ) ^ (-w) * hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w +
          (2 : ℂ) ^ (-w) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) w =
        hurwitzZeta ((1 : ℝ) : UnitAddCircle) w := by
      have hsplit : HasSum (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℂ) ^ w)
          ((2 : ℂ) ^ (-w) * hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w +
            (2 : ℂ) ^ (-w) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) w) :=
        HasSum.even_add_odd (by simpa using heven) (by simpa [add_assoc] using hodd)
      exact hsplit.unique hall
    have h2w : (2 : ℂ) ^ w * (2 : ℂ) ^ (-w) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), add_neg_cancel, Complex.cpow_zero]
    linear_combination (2 : ℂ) ^ w * hsum_eq -
      (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w + hurwitzZeta ((1 : ℝ) : UnitAddCircle) w) * h2w
  exact (ha1.eqOn_of_preconnected_of_frequently_eq ha2 isPreconnected_compl_one (by norm_num) hfreq) hs

private lemma f_half : f (1 / 2) = -Real.log 2 / 2 := by
  have hev : hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) =ᶠ[𝓝 (0 : ℂ)]
      fun s => ((2 : ℂ) ^ s - 1) * hurwitzZeta ((1 : ℝ) : UnitAddCircle) s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ))]
      with s hs
    exact hurwitzZeta_half_eq hs
  have hd2 : HasDerivAt (fun s : ℂ => (2 : ℂ) ^ s - 1) ((Real.log 2 : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).sub_const 1
    have hval : (2 : ℂ) ^ (0 : ℂ) * Complex.log 2 * 1 = (Real.log 2 : ℂ) := by
      rw [Complex.cpow_zero, one_mul, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
    simpa only [id_eq, hval] using h
  have hd1 := (differentiableAt_hurwitzZeta ((1 : ℝ) : UnitAddCircle) (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  have hprod := (hd2.mul hd1).congr_of_eventuallyEq hev
  have hval0 : hurwitzZeta ((1 : ℝ) : UnitAddCircle) 0 = -1 / 2 := by
    rw [show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1, hurwitzZeta_zero,
      riemannZeta_zero]
  have hhalf_eq : Z (1 / 2) = hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) :=
    funext (Z_of_mem_Ioc (by norm_num) (by norm_num))
  have hdhalf := hasDerivAt_Z_zero (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hhalf_eq] at hdhalf
  have hu := hdhalf.unique hprod
  rw [hval0, Complex.cpow_zero, sub_self, zero_mul, add_zero] at hu
  have hre := congrArg Complex.re hu
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
    Complex.ofReal_im, Complex.div_ofNat_im, Complex.neg_im, Complex.one_im] at hre
  linarith

private lemma f_one : f 1 = -Real.log (2 * π) / 2 := by
  have h := f_sub_f_one (by norm_num : (0 : ℝ) < 1 / 2)
  rw [f_half, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le] at h
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  linarith

private lemma lerch_Ioc {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) :
    HasDerivAt (hurwitzZeta (a : UnitAddCircle))
      ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) 0 := by
  have hZ := hasDerivAt_Z_zero h0
  have heq : Z a = hurwitzZeta (a : UnitAddCircle) := funext (Z_of_mem_Ioc h0 h1)
  rw [heq] at hZ
  have hval : f a = Real.log (Real.Gamma a) - Real.log (2 * π) / 2 := by
    linarith [f_sub_f_one h0, f_one]
  rwa [hval] at hZ

end LerchFormula

theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_six_R3.H3 := by
  intro a ha
  rcases ha with rfl | rfl | rfl
  · exact LerchFormula.lerch_Ioc (by norm_num) (by norm_num)
  · exact LerchFormula.lerch_Ioc (by norm_num) (by norm_num)
  · exact LerchFormula.lerch_Ioc (by norm_num) (by norm_num)
