import OMAStatements.S_oeis_a276656
import Mathlib

/-!
# A276656 reduction R1: inverse-factorial asymptotic and two one-sided zero-density bounds

Target (OEIS A276656): the rounded and unrounded limits
  `(nthZetaImag n / (2*pi)) / a n -> 1`
and
  `(nthZetaImag n / (2*pi)) / invFactorial (exp n) -> 1`,
where `nthZetaImag n` enumerates the **distinct** positive imaginary parts of
nontrivial zeros of the Riemann zeta function.

Genuine split into three strictly weaker statements:

* `H1`: the classical inverse-factorial asymptotic
  `invFactorial (exp n) / (n / log n) -> 1`.
  This is a theorem of real analysis (Stirling's formula / Gamma monotonicity),
  not an open number-theoretic assumption; it is proved below as
  `invFactorial_exp_asymptotic` (a sorry-free lemma).
* `H2`: the lower one-sided distinct-ordinate bound
  `for all a < 1, eventually a * (n / log n) <= nthZetaImag n / (2*pi)`.
* `H3`: the upper one-sided distinct-ordinate bound
  `for all b > 1, eventually nthZetaImag n / (2*pi) <= b * (n / log n)`.

`H2` and `H3` are each strictly weaker than the full target; together with the
classical `H1` they give the target by a rounded/unrounded transfer argument.
The open number-theoretic content is exactly the distinct-ordinate Riemann-von
Mangoldt asymptotic (density one simple/unshared ordinates), left as `H2`, `H3`.

Source: https://oeis.org/A276656
Credit: @MBimrose
-/

open Filter Topology

namespace OMA.R_oeis_a276656_R1

open OMA.S_oeis_a276656

/-- Classical inverse-factorial asymptotic: `invFactorial (exp n) ~ n / log n`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
      invFactorial (Real.exp (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
    atTop (nhds 1)

/-- Lower one-sided distinct-ordinate bound: liminf of `nthZetaImag n/(2*pi)/(n/log n)` is at least 1. -/
def H2 : Prop :=
  ∀ a : ℝ, a < 1 → ∀ᶠ n : ℕ in atTop,
    a * ((n : ℝ) / Real.log (n : ℝ)) ≤ nthZetaImag n / (2 * Real.pi)

/-- Upper one-sided distinct-ordinate bound: limsup of `nthZetaImag n/(2*pi)/(n/log n)` is at most 1. -/
def H3 : Prop :=
  ∀ b : ℝ, 1 < b → ∀ᶠ n : ℕ in atTop,
    nthZetaImag n / (2 * Real.pi) ≤ b * ((n : ℝ) / Real.log (n : ℝ))

/-- The scale `n / log n` tends to `atTop`. -/
lemma nat_div_log_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt (n : ℝ)) atTop atTop :=
    hsqrt.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog_le : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) / (1 / 2 : ℝ) := by
    have h := Real.log_natCast_le_rpow_div n (show (0 : ℝ) < 1 / 2 by norm_num)
    simpa [Real.sqrt_eq_rpow] using h
  rw [le_div_iff₀ hlogpos]
  calc (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
      ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / (1 / 2 : ℝ)) := by
        gcongr
    _ = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        field_simp
    _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)

/-- Rounding is asymptotically neutral for any nonnegative sequence tending to `atTop`. -/
private lemma round_div_self_tendsto (z : ℕ → ℝ) (hz : Tendsto z atTop atTop) :
    Tendsto (fun n : ℕ => ((round (z n) : ℤ) : ℝ) / z n) atTop (nhds 1) := by
  have hzpos : ∀ᶠ n : ℕ in atTop, 0 < z n :=
    hz.eventually (eventually_gt_atTop (0 : ℝ))
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖((round (z n) : ℤ) : ℝ) / z n - 1‖ ≤ (1 / 2 : ℝ) / z n := by
    filter_upwards [hzpos] with n hzn
    have hround : |((round (z n) : ℤ) : ℝ) - z n| ≤ (1 / 2 : ℝ) := by
      rw [abs_sub_comm]
      exact abs_sub_round (z n)
    have hrew : ((round (z n) : ℤ) : ℝ) / z n - 1 =
        (((round (z n) : ℤ) : ℝ) - z n) / z n := by
      field_simp [ne_of_gt hzn]
    rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hzn]
    exact div_le_div_of_nonneg_right hround (le_of_lt hzn)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / z n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hz
  have hzero : Tendsto (fun n : ℕ =>
      ‖((round (z n) : ℤ) : ℝ) / z n - 1‖) atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero

/-- If `H1` holds then `invFactorial (exp n)` tends to `atTop`. -/
private lemma invFactorial_exp_atTop (h1 : H1) :
    Tendsto (fun n : ℕ => invFactorial (Real.exp (n : ℝ))) atTop atTop := by
  have hy : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop :=
    nat_div_log_atTop
  have hge : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        invFactorial (Real.exp (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      h1.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn hle
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hypos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (by exact_mod_cast (by omega : 0 < n)) hlogpos
    exact (le_div_iff₀ hypos).mp hle
  exact tendsto_atTop_mono' atTop hge
    (hy.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))

/-- `H2` and `H3` squeeze the distinct-ordinate ratio to `1`. -/
private lemma zero_ratio_tendsto_one (h2 : H2) (h3 : H3) :
    Tendsto (fun n : ℕ =>
        nthZetaImag n / (2 * Real.pi) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← Filter.eventually_atTop]
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    h2 (1 - ε / 2) (show (1 - ε / 2 : ℝ) < 1 by linarith [hε]),
    h3 (1 + ε / 2) (show (1 : ℝ) < 1 + ε / 2 by linarith [hε])] with n hn hlow hhigh
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hypos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < n)) hlogpos
  have hlow' : 1 - ε / 2 ≤
      (nthZetaImag n / (2 * Real.pi)) / ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hypos]
    exact hlow
  have hhigh' : (nthZetaImag n / (2 * Real.pi)) / ((n : ℝ) / Real.log (n : ℝ)) ≤
      1 + ε / 2 := by
    rw [div_le_iff₀ hypos]
    exact hhigh
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma gamma_le_one_on_Icc {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    Real.Gamma t ≤ 1 := by
  have hmem1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hmem2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h := Real.convexOn_Gamma.le_on_segment' (x := (1 : ℝ)) (y := (2 : ℝ))
    hmem1 hmem2 (a := 2 - t) (b := t - 1) (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul, mul_one] at h
  have ht : 2 - t + (t - 1) * 2 = t := by ring
  rw [ht, Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

/-- For `y > 1`, `Gamma` attains `y` at some `t ≥ 2`. -/
lemma exists_Gamma_eq_of_one_lt {y : ℝ} (hy : 1 < y) :
    ∃ t : ℝ, 2 ≤ t ∧ Real.Gamma t = y := by
  obtain ⟨N, hN⟩ := exists_nat_gt y
  let M : ℕ := max N 2
  have hMgeN : N ≤ M := le_max_left N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hyM : y < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hMgeN)
  have hMfac : (M : ℝ) ≤ (M.factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial M
  have hGammaM : Real.Gamma ((M : ℝ) + 1) = (M.factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial M
  have hcont : ContinuousOn Real.Gamma (Set.Icc (2 : ℝ) ((M : ℝ) + 1)) := by
    refine Real.differentiableOn_Gamma_Ioi.continuousOn.mono ?_
    intro x hx
    have hx1 : 2 ≤ x := hx.1
    exact show (0 : ℝ) < x by linarith
  have hmem : y ∈ Set.Icc (Real.Gamma 2) (Real.Gamma ((M : ℝ) + 1)) := by
    rw [Real.Gamma_two, hGammaM]
    exact ⟨hy.le, (le_of_lt (hyM.trans_le hMfac))⟩
  have hsub := intermediate_value_Icc (show (2 : ℝ) ≤ (M : ℝ) + 1 by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith) hcont hmem
  rcases hsub with ⟨t, ht, hty⟩
  exact ⟨t, ht.1, hty⟩

/-- If `Gamma t = y > 1` and `t ≥ 2`, then `invFactorial y = t - 1`. -/
lemma invFactorial_eq_sub_one {y t : ℝ} (hy : 1 < y) (ht2 : 2 ≤ t)
    (hty : Real.Gamma t = y) : invFactorial y = t - 1 := by
  set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ y ≤ Real.Gamma (x + 1)}
  have hx0S : t - 1 ∈ S := by
    refine ⟨by linarith, ?_⟩
    have h : (t - 1) + 1 = t := by ring
    rw [h, hty]
  have hlower : ∀ x ∈ S, t - 1 ≤ x := by
    intro x hx
    by_contra hle
    have hxlt : x < t - 1 := lt_of_not_ge hle
    have hxt : x + 1 < t := by linarith
    have hx0 : 0 ≤ x := hx.1
    by_cases hx1 : x ≤ 1
    · have hx1ge : 1 ≤ x + 1 := by linarith
      have hx1le : x + 1 ≤ 2 := by linarith
      have hGle : Real.Gamma (x + 1) ≤ 1 := gamma_le_one_on_Icc hx1ge hx1le
      have : y ≤ 1 := hx.2.trans hGle
      linarith
    · have hxgt : 1 < x := lt_of_not_ge hx1
      have hx1ge2 : 2 ≤ x + 1 := by linarith
      have hmono : Real.Gamma (x + 1) < Real.Gamma t :=
        Real.Gamma_strictMonoOn_Ici hx1ge2 ht2 hxt
      have : y ≤ Real.Gamma (x + 1) := hx.2
      linarith
  have hbdd : BddBelow S := ⟨t - 1, hlower⟩
  have hnon : S.Nonempty := ⟨t - 1, hx0S⟩
  unfold invFactorial
  exact le_antisymm (csInf_le hbdd hx0S) (le_csInf hnon hlower)

lemma one_le_invFactorial {y : ℝ} (hy : 1 < y) : 1 ≤ invFactorial y := by
  obtain ⟨t, ht2, hty⟩ := exists_Gamma_eq_of_one_lt hy
  rw [invFactorial_eq_sub_one hy ht2 hty]
  linarith

lemma Gamma_invFactorial_add_one {y : ℝ} (hy : 1 < y) :
    Real.Gamma (invFactorial y + 1) = y := by
  obtain ⟨t, ht2, hty⟩ := exists_Gamma_eq_of_one_lt hy
  rw [invFactorial_eq_sub_one hy ht2 hty]
  have h : (t - 1) + 1 = t := by ring
  rw [h, hty]

/-- Floor of the inverse factorial gives the surrounding factorial bounds. -/
lemma factorial_floor_bounds (n k : ℕ) (hn : 1 < Real.exp (n : ℝ))
    (hk : k = Nat.floor (invFactorial (Real.exp (n : ℝ)))) :
    (k.factorial : ℝ) ≤ Real.exp (n : ℝ) ∧
      Real.exp (n : ℝ) < ((k + 1).factorial : ℝ) := by
  have hx1 : 1 ≤ invFactorial (Real.exp (n : ℝ)) := one_le_invFactorial hn
  have hgamma : Real.Gamma (invFactorial (Real.exp (n : ℝ)) + 1) = Real.exp (n : ℝ) :=
    Gamma_invFactorial_add_one hn
  have hk_le : (k : ℝ) ≤ invFactorial (Real.exp (n : ℝ)) := by
    rw [hk]
    exact Nat.floor_le (by linarith)
  have hx_lt : invFactorial (Real.exp (n : ℝ)) < (k : ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hk_ge1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
    have : invFactorial (Real.exp (n : ℝ)) < 1 := by
      simpa [hk0] using hx_lt
    linarith
  have hk_ge1real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hk1_ge2 : 2 ≤ (k : ℝ) + 1 := by linarith
  have hx1_ge2 : 2 ≤ invFactorial (Real.exp (n : ℝ)) + 1 := by linarith
  constructor
  · have hmono : Real.Gamma ((k : ℝ) + 1) ≤ Real.Gamma (invFactorial (Real.exp (n : ℝ)) + 1) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn hk1_ge2 hx1_ge2 (by linarith)
    rw [Real.Gamma_nat_eq_factorial k] at hmono
    simpa [hgamma] using hmono
  · have hmono : Real.Gamma (invFactorial (Real.exp (n : ℝ)) + 1) <
        Real.Gamma ((k : ℝ) + 2) := by
      refine Real.Gamma_strictMonoOn_Ici hx1_ge2
        (show (k : ℝ) + 2 ∈ Set.Ici (2 : ℝ) from by
          simp only [Set.mem_Ici]; linarith) ?_
      linarith
    have hfac : Real.Gamma ((k : ℝ) + 2) = ((k + 1).factorial : ℝ) := by
      have hcast : ((k : ℝ) + 2) = ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast, Real.Gamma_nat_eq_factorial (k + 1)]
    rw [hgamma, hfac] at hmono
    exact hmono

lemma log_factorial_le_mul_log (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hle : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  calc
    Real.log (m.factorial : ℝ) ≤ Real.log ((m : ℝ) ^ m) := Real.log_le_log hfacpos hle
    _ = (m : ℝ) * Real.log (m : ℝ) := by rw [Real.log_pow]

lemma mul_log_sub_self_le_log_factorial (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (m.factorial : ℝ) := by
  have hne : m ≠ 0 := by omega
  have h := Stirling.le_log_factorial_stirling (n := m) hne
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
  nlinarith

lemma mul_log_monoOn :
    MonotoneOn (fun x : ℝ => x * Real.log x) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha1
  exact mul_le_mul hab hlog hloga hb0

lemma mul_log_sub_self_monoOn :
    MonotoneOn (fun x : ℝ => x * Real.log x - x) (Set.Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) ?_ ?_ ?_
  · have hsub : Set.Ici (1 : ℝ) ⊆ {0}ᶜ := by
      intro x hx
      simp only [Set.mem_Ici] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    exact (continuousOn_id.mul (Real.continuousOn_log.mono hsub)).sub continuousOn_id
  · rw [interior_Ici]
    intro x hx
    have hx1 : 1 < x := hx
    have hxpos : 0 < x := by linarith
    have hlog : DifferentiableAt ℝ Real.log x := Real.differentiableAt_log hxpos.ne'
    exact ((differentiableAt_id.mul hlog).sub differentiableAt_id).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hx
    have hxpos : 0 < x := by linarith
    have hdiff1 : DifferentiableAt ℝ (fun y : ℝ => y * Real.log y) x :=
      differentiableAt_id.mul (Real.differentiableAt_log hxpos.ne')
    have hdiff2 : DifferentiableAt ℝ (fun y : ℝ => y) x := differentiableAt_id
    have hderiv : deriv (fun y : ℝ => y * Real.log y - y) x = Real.log x := by
      rw [deriv_fun_sub hdiff1 hdiff2, Real.deriv_mul_log hxpos.ne']
      have hid : deriv (fun y : ℝ => y) x = 1 := by
        change deriv id x = 1
        exact deriv_id x
      rw [hid]
      ring
    rw [hderiv]
    exact Real.log_nonneg (by linarith)

lemma tendsto_log_log_div_log :
    Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := h0.comp Real.tendsto_log_atTop
  simpa [Function.comp_def] using h

lemma tendsto_mul_log_scaled_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      c * (x / Real.log x) * Real.log (c * (x / Real.log x)) / x)
      atTop (𝓝 c) := by
  have hLL := tendsto_log_log_div_log
  have hinvlog : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) := by
    have h := Real.tendsto_log_atTop.inv_tendsto_atTop
    exact h
  have hbase : Tendsto (fun x : ℝ =>
      c + (c * Real.log c) * (Real.log x)⁻¹ -
        c * (Real.log (Real.log x) / Real.log x))
      atTop (𝓝 c) := by
    have h1 : Tendsto (fun x : ℝ =>
        c + (c * Real.log c) * (Real.log x)⁻¹) atTop
        (𝓝 (c + (c * Real.log c) * 0)) := by
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul hinvlog)
    have hcst : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
    have h2 := h1.sub (hcst.mul hLL)
    simpa using h2
  refine Filter.Tendsto.congr' ?_ hbase
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx
  have hLne : Real.log x ≠ 0 := hLpos.ne'
  have hrpos : 0 < x / Real.log x := div_pos hxpos hLpos
  have hlog : Real.log (c * (x / Real.log x)) =
      Real.log c + Real.log x - Real.log (Real.log x) := by
    rw [Real.log_mul hc.ne' hrpos.ne', Real.log_div hxpos.ne' hLne]
    ring
  rw [hlog]
  field_simp [hLne]; ring

lemma tendsto_mul_log_sub_self_scaled_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ =>
      (c * (x / Real.log x) * Real.log (c * (x / Real.log x)) -
        c * (x / Real.log x)) / x)
      atTop (𝓝 c) := by
  have hscaled := tendsto_mul_log_scaled_div c hc
  have hinvlog : Tendsto (fun x : ℝ => c * (Real.log x)⁻¹) atTop (𝓝 0) := by
    have h := Real.tendsto_log_atTop.inv_tendsto_atTop
    have h' : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) := h
    simpa using tendsto_const_nhds.mul h'
  have hsub := hscaled.sub hinvlog
  refine Filter.Tendsto.congr' ?_ (by simpa using hsub)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx
  have hLne : Real.log x ≠ 0 := hLpos.ne'
  field_simp [hLne, hxpos.ne']

private theorem invFactorial_exp_asymptotic_aux :
    Tendsto (fun n : ℕ =>
      invFactorial (Real.exp (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds 1) := by
  let x : ℕ → ℝ := fun n => invFactorial (Real.exp (n : ℝ))
  let k : ℕ → ℕ := fun n => Nat.floor (x n)
  let r : ℕ → ℝ := fun n => (n : ℝ) / Real.log (n : ℝ)
  have hlogdiv_real : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogdiv_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlogdiv_real.comp tendsto_natCast_atTop_atTop
  have hinv_r : Tendsto (fun n : ℕ => (r n)⁻¹) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ hlogdiv_nat
    filter_upwards with n
    simp only [r, inv_div]
  have hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact div_pos hnpos (Real.log_pos hn1)
  have hbounds : ∀ᶠ n : ℕ in atTop,
      ((k n).factorial : ℝ) ≤ Real.exp (n : ℝ) ∧
        Real.exp (n : ℝ) < (((k n) + 1).factorial : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp1 : (1 : ℝ) < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr hnpos
    exact factorial_floor_bounds n (k n) hexp1 rfl
  have hx_bounds : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ) ≤ x n ∧ x n < (k n : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp1 : (1 : ℝ) < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr hnpos
    have hx1 : 1 ≤ x n := one_le_invFactorial hexp1
    constructor
    · simpa [k] using Nat.floor_le (a := x n) (by linarith)
    · simpa [k] using Nat.lt_floor_add_one (x n)
  have hk_ratio : Tendsto (fun n : ℕ => (k n : ℝ) / r n) atTop (𝓝 1) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      let c : ℝ := (max a 0 + 1) / 2
      have hac : a < c := by
        have hle : a ≤ max a 0 := le_max_left a 0
        dsimp [c]
        linarith
      have hcpos : 0 < c := by
        have h0 : (0 : ℝ) ≤ max a 0 := le_max_right a 0
        dsimp [c]
        linarith
      have hc1 : c < 1 := by
        have hmax : max a 0 < 1 := max_lt ha zero_lt_one
        dsimp [c]
        linarith
      have hlim_nat := (tendsto_mul_log_scaled_div c hcpos).comp tendsto_natCast_atTop_atTop
      have hlt1 : ∀ᶠ n : ℕ in atTop,
          c * r n * Real.log (c * r n) / (n : ℝ) < 1 :=
        (tendsto_order.mp hlim_nat).2 1 hc1
      have hinv_small : ∀ᶠ n : ℕ in atTop, (r n)⁻¹ < c - a := by
        have hca : 0 < c - a := by linarith
        exact (tendsto_order.mp hinv_r).2 (c - a) hca
      filter_upwards [hbounds, hlt1, hinv_small, hr_pos, eventually_ge_atTop (1 : ℕ)]
        with n hb hscaled hinv hpos hn1
      obtain ⟨hb_le, hb_lt⟩ := hb
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hexp1 : (1 : ℝ) < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr hnpos
      have hk1 : 1 ≤ k n := by
        by_contra hnot
        have hk0 : k n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hnot)
        have : Real.exp (n : ℝ) < 1 := by simpa [hk0] using hb_lt
        linarith
      have hgx_lt_n : c * r n * Real.log (c * r n) < (n : ℝ) := by
        have h := (div_lt_iff₀ hnpos).mp hscaled
        simpa using h
      have hlog_upper : (n : ℝ) < Real.log ((((k n) + 1).factorial : ℝ)) := by
        have hexp_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
        have hfacpos : 0 < ((((k n) + 1).factorial : ℝ)) := by
          exact_mod_cast Nat.factorial_pos ((k n) + 1)
        have h := Real.log_lt_log hexp_pos hb_lt
        simpa [Real.log_exp] using h
      have hgm_gt : (n : ℝ) <
          ((k n : ℝ) + 1) * Real.log ((k n : ℝ) + 1) := by
        have hle := log_factorial_le_mul_log ((k n) + 1) (by omega)
        have hcast : (((k n) + 1 : ℕ) : ℝ) = (k n : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hle
        exact lt_of_lt_of_le hlog_upper hle
      have hcr_lt_m : c * r n < (k n : ℝ) + 1 := by
        by_cases hcr1 : c * r n < 1
        · have hk1R : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
          linarith
        · have hcr_ge1 : 1 ≤ c * r n := le_of_not_gt hcr1
          have hm_ge1 : 1 ≤ (k n : ℝ) + 1 := by
            have hk1R : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
            linarith
          by_contra hnot
          have hle' : (k n : ℝ) + 1 ≤ c * r n := le_of_not_gt hnot
          have hmono := mul_log_monoOn hm_ge1 hcr_ge1 hle'
          linarith
      have hk_gt : c * r n - 1 < (k n : ℝ) := by linarith
      have hcalc : (c - (r n)⁻¹) * r n = c * r n - 1 := by
        field_simp [hpos.ne']
      have hdiv : c - (r n)⁻¹ < (k n : ℝ) / r n := by
        refine (lt_div_iff₀ hpos).mpr ?_
        rw [hcalc]
        exact hk_gt
      have ha_lt : a < c - (r n)⁻¹ := by linarith
      exact ha_lt.trans hdiv
    · intro b hb
      let c : ℝ := (1 + b) / 2
      have h1c : 1 < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hcpos : 0 < c := by linarith
      have hlim_nat :=
        (tendsto_mul_log_sub_self_scaled_div c hcpos).comp tendsto_natCast_atTop_atTop
      have hgt1 : ∀ᶠ n : ℕ in atTop,
          1 < (c * r n * Real.log (c * r n) - c * r n) / (n : ℝ) :=
        (tendsto_order.mp hlim_nat).1 1 h1c
      filter_upwards [hbounds, hgt1, hr_pos, eventually_ge_atTop (1 : ℕ)]
        with n hb hgt hpos hn1
      obtain ⟨hb_le, hb_lt⟩ := hb
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hexp1 : (1 : ℝ) < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr hnpos
      have hk1 : 1 ≤ k n := by
        by_contra hnot
        have hk0 : k n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hnot)
        have : Real.exp (n : ℝ) < 1 := by simpa [hk0] using hb_lt
        linarith
      have hFn : (n : ℝ) < c * r n * Real.log (c * r n) - c * r n := by
        have h := (lt_div_iff₀ hnpos).mp hgt
        simpa using h
      have hlog_lower : Real.log ((k n).factorial : ℝ) ≤ (n : ℝ) := by
        have hfacpos : 0 < ((k n).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k n)
        have h := Real.log_le_log hfacpos hb_le
        simpa [Real.log_exp] using h
      have hfk_le_n : (k n : ℝ) * Real.log (k n : ℝ) - (k n : ℝ) ≤ (n : ℝ) :=
        le_trans (mul_log_sub_self_le_log_factorial (k n) hk1) hlog_lower
      have hcr_pos : 0 < c * r n := mul_pos hcpos hpos
      have hcr_ge1 : 1 ≤ c * r n := by
        by_contra hnot
        have hlt' : c * r n < 1 := lt_of_not_ge hnot
        have hlogneg : Real.log (c * r n) < 0 := Real.log_neg hcr_pos hlt'
        have hmulneg : c * r n * Real.log (c * r n) < 0 :=
          mul_neg_of_pos_of_neg hcr_pos hlogneg
        linarith
      have hk_le_cr : (k n : ℝ) ≤ c * r n := by
        by_contra hnot
        have hcr_lt_k : c * r n < (k n : ℝ) := lt_of_not_ge hnot
        have hk1R : 1 ≤ (k n : ℝ) := by exact_mod_cast hk1
        have hmono := mul_log_sub_self_monoOn hcr_ge1 hk1R (le_of_lt hcr_lt_k)
        linarith
      have hdiv_le : (k n : ℝ) / r n ≤ c := (div_le_iff₀ hpos).mpr hk_le_cr
      exact lt_of_le_of_lt hdiv_le hcb
  have hrem : Tendsto (fun n : ℕ => (x n - (k n : ℝ)) / r n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv_r
    · filter_upwards [hx_bounds, hr_pos] with n hb hpos
      have hnonneg : 0 ≤ x n - (k n : ℝ) := by linarith [hb.1]
      exact div_nonneg hnonneg hpos.le
    · filter_upwards [hx_bounds, hr_pos] with n hb hpos
      have hdx_le : x n - (k n : ℝ) ≤ 1 := by linarith [hb.2]
      calc
        (x n - (k n : ℝ)) / r n = (x n - (k n : ℝ)) * (r n)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ 1 * (r n)⁻¹ := mul_le_mul_of_nonneg_right hdx_le (inv_nonneg.mpr hpos.le)
        _ = (r n)⁻¹ := one_mul _
  have hx_ratio : Tendsto (fun n : ℕ => x n / r n) atTop (𝓝 1) := by
    have hsum := hk_ratio.add hrem
    have hfun : (fun n : ℕ => (k n : ℝ) / r n + (x n - (k n : ℝ)) / r n) =
        fun n : ℕ => x n / r n := by
      funext n
      rw [← add_div]
      congr 1
      ring
    rw [hfun] at hsum
    simpa using hsum
  simpa [x, r] using hx_ratio


/-- The classical inverse-factorial asymptotic, proved here from Stirling/Gamma. -/
lemma invFactorial_exp_asymptotic : H1 := by
  simpa [H1] using invFactorial_exp_asymptotic_aux

/-- Main reduction: classical `H1` plus one-sided zero-density bounds `H2`, `H3` imply the target. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276656.main := by
  intro h1 h2 h3
  have hz_atTop : Tendsto (fun n : ℕ => invFactorial (Real.exp (n : ℝ))) atTop atTop :=
    invFactorial_exp_atTop h1
  have hxy : Tendsto (fun n : ℕ =>
      nthZetaImag n / (2 * Real.pi) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds 1) :=
    zero_ratio_tendsto_one h2 h3
  have hzr : Tendsto (fun n : ℕ =>
      ((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ) /
        invFactorial (Real.exp (n : ℝ))) atTop (nhds 1) :=
    round_div_self_tendsto _ hz_atTop
  -- Unrounded transfer: `(x/y)/(z/y) = x/z`.
  have hdiv : Tendsto ((fun n : ℕ =>
      nthZetaImag n / (2 * Real.pi) / ((n : ℝ) / Real.log (n : ℝ))) /
        (fun n : ℕ => invFactorial (Real.exp (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))))
      atTop (nhds 1) := by
    simpa only [div_self one_ne_zero] using hxy.div h1 one_ne_zero
  have hratio : Tendsto (fun n : ℕ =>
      (nthZetaImag n / (2 * Real.pi) / ((n : ℝ) / Real.log (n : ℝ))) /
        (invFactorial (Real.exp (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))))
      atTop (nhds 1) :=
    hdiv.congr' (Eventually.of_forall fun n => rfl)
  have heq : (fun n : ℕ =>
      (nthZetaImag n / (2 * Real.pi) / ((n : ℝ) / Real.log (n : ℝ))) /
        (invFactorial (Real.exp (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))))
      =ᶠ[atTop] fun n : ℕ =>
        nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      h1.eventually_ne (show (1 : ℝ) ≠ 0 by norm_num)] with n hn hne
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hypos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
      div_pos (by exact_mod_cast (by omega : 0 < n)) hlogpos
    have hyne : ((n : ℝ) / Real.log (n : ℝ)) ≠ 0 := ne_of_gt hypos
    have hzne : invFactorial (Real.exp (n : ℝ)) ≠ 0 := by
      intro hz0
      apply hne
      simp [hz0]
    field_simp [hyne, hzne]
  have hunrounded : Tendsto (fun n : ℕ =>
      nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp (n : ℝ)))
      atTop (nhds 1) := hratio.congr' heq
  -- Rounded transfer: `(x/z)/(r/z) = x/r`.
  have hdivr : Tendsto ((fun n : ℕ =>
      nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp (n : ℝ))) /
        (fun n : ℕ => ((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ) /
          invFactorial (Real.exp (n : ℝ)))) atTop (nhds 1) := by
    simpa only [div_self one_ne_zero] using hunrounded.div hzr one_ne_zero
  have hround_ratio : Tendsto (fun n : ℕ =>
      (nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp (n : ℝ))) /
        (((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ) /
          invFactorial (Real.exp (n : ℝ)))) atTop (nhds 1) :=
    hdivr.congr' (Eventually.of_forall fun n => rfl)
  have hzpos : ∀ᶠ n : ℕ in atTop, 0 < invFactorial (Real.exp (n : ℝ)) :=
    hz_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have heq_round : (fun n : ℕ =>
      (nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp (n : ℝ))) /
        (((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ) /
          invFactorial (Real.exp (n : ℝ))))
      =ᶠ[atTop] fun n : ℕ =>
        nthZetaImag n / (2 * Real.pi) /
          ((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ) := by
    filter_upwards [hzpos,
      hzr.eventually_ne (show (1 : ℝ) ≠ 0 by norm_num)] with n hzposn hne
    have hzne : invFactorial (Real.exp (n : ℝ)) ≠ 0 := ne_of_gt hzposn
    have hrne : ((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ) ≠ 0 := by
      intro hr0
      apply hne
      simp [hr0]
    field_simp [hzne, hrne]
  have hrounded : Tendsto (fun n : ℕ =>
      nthZetaImag n / (2 * Real.pi) /
        ((round (invFactorial (Real.exp (n : ℝ))) : ℤ) : ℝ)) atTop (nhds 1) :=
    hround_ratio.congr' heq_round
  exact ⟨by simpa [a] using hrounded, hunrounded⟩

end OMA.R_oeis_a276656_R1
