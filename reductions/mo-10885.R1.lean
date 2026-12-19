import OMAStatements.S_mo_10885
import Mathlib

/-! Separate the Laplace integral of the metric cone from the discrete
geometry of its unit slice. The threshold identity below also covers the
zero-dimensional edge space. -/
open OMA.S_mo_10885 MeasureTheory Set
open scoped Pointwise ENNReal
namespace OMA.R_mo_10885_R1

private theorem cone_meas (n : ℕ) : MeasurableSet (metricCone n) := by
  have cont (i j : Fin n) : Continuous (fun x : Edge n → ℝ => entry x i j) := by
    unfold entry; split <;> first | fun_prop | split <;> fun_prop
  change MeasurableSet ({x : Edge n → ℝ | ∀ e, 0 ≤ x e} ∩
    {x : Edge n → ℝ | ∀ i j k : Fin n, entry x i j ≤ entry x i k + entry x k j})
  simp only [Set.ofPred_forall]
  exact (MeasurableSet.iInter fun e => measurableSet_le measurable_const (measurable_pi_apply e)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
      measurableSet_le (cont i j).measurable ((cont i k).add (cont k j)).measurable)

private theorem scaled {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Edge n → ℝ) :
    r • x ∈ metricCone n ↔ x ∈ metricCone n := by
  have val (i j : Fin n) : entry (r • x) i j = r * entry x i j := by
    unfold entry; split <;> first | rfl | split <;> simp
  change ((∀ e, 0 ≤ r*x e) ∧ ∀ i j k, _) ↔ (∀ e, 0 ≤ x e) ∧ ∀ i j k, _
  simp only [val, ← mul_add, mul_le_mul_iff_right₀ hr, mul_nonneg_iff_of_pos_left hr]

private theorem slice_scale (n : ℕ) {s : ℝ} (hs : 0 < s) :
    {x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < s} = s • {x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < 1} := by
  ext x
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨s⁻¹ • x, ⟨(scaled (inv_pos.mpr hs) x).mpr hx, ?_⟩, smul_inv_smul₀ hs.ne' x⟩
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_lt_iff₀ hs, mul_one] using ht
  · rintro ⟨y, ⟨hy, ht⟩, rfl⟩
    refine ⟨(scaled hs y).mpr hy, ?_⟩
    change ∑ e, s*y e < s
    rw [← Finset.mul_sum]
    simpa using mul_lt_mul_of_pos_left ht hs

private theorem weight_integral (m : ℕ) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (t^m)) =
      ENNReal.ofReal (m.factorial : ℝ) := by
  have eqn := Real.Gamma_eq_integral (s := (m:ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at eqn
  simp only [add_sub_cancel_right, Real.rpow_natCast] at eqn
  rw [eqn]
  have hi := Real.GammaIntegral_convergent (s := (m:ℝ)+1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi]
  · exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)

private theorem analytic (n : ℕ) (r : ℝ) (hr : 0 < r) :
    exponentialIntegral n r = (edges n).factorial * (volume ({x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < 1})).toReal / r^(edges n) := by
  classical
  let μ := (volume : Measure (Edge n → ℝ)).restrict (metricCone n)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let mass (x : Edge n → ℝ) := ∑ e, x e
  let K (x : Edge n → ℝ) (t : ℝ) := (Ioi (r*mass x)).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) t
  have mMass : Measurable mass := by dsimp [mass]; fun_prop
  have mK : Measurable (Function.uncurry K) := by
    change Measurable (fun p : (Edge n → ℝ) × ℝ =>
      ite (r*mass p.1 < p.2) (ENNReal.ofReal (Real.exp (-p.2))) 0)
    apply Measurable.ite (measurableSet_lt (measurable_const.mul (mMass.comp measurable_fst)) measurable_snd)
    all_goals fun_prop
  have inner₁ : ∀ᵐ x ∂μ, (∫⁻ t, K x t ∂ν) = ENNReal.ofReal (Real.exp (-(r*mass x))) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Edge n → ℝ))) (cone_meas n)] with x hx
    have hx' : 0 ≤ mass x := Finset.sum_nonneg fun e _ => hx.1 e
    rw [show (∫⁻ t, K x t ∂ν) = ∫⁻ t in Ioi (r*mass x), ENNReal.ofReal (Real.exp (-t)) by
      simp only [K, ν, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (mul_nonneg hr.le hx'))]]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_neg_Ioi]
  have inner₂ : ∀ᵐ t ∂ν, (∫⁻ x, K x t ∂μ) =
      ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (t^(edges n)) *
      (ENNReal.ofReal (r^(edges n)))⁻¹ * volume ({x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < 1}) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    let S : Set (Edge n → ℝ) := {x | r*mass x < t}
    have mS : MeasurableSet S := measurableSet_lt (measurable_const.mul mMass) measurable_const
    have idS : S ∩ metricCone n = {x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < (t/r)} := by
      ext x; change (r*mass x < t ∧ _) ↔ _ ∧ mass x < t/r
      rw [lt_div_iff₀ hr, mul_comm (mass x) r, and_comm]
    have eqK : (fun x => K x t) = S.indicator (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
      funext x; by_cases h : r*mass x < t <;> simp [K,S,Set.indicator,h]
    rw [eqK, lintegral_indicator mS, lintegral_const, Measure.restrict_apply_univ,
      show μ S = volume ({x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < (t/r)}) by dsimp only [μ]; rw [Measure.restrict_apply mS, idS],
      slice_scale n (div_pos ht' hr), Measure.addHaar_smul_of_nonneg _ (div_pos ht' hr).le]
    simp only [Module.finrank_pi, edges]
    rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hr _), div_eq_mul_inv]
    ac_rfl
  unfold exponentialIntegral
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (by fun_prop)]
  change (∫⁻ x, ENNReal.ofReal (Real.exp (-r*mass x)) ∂μ).toReal = _
  simp only [neg_mul]
  rw [← lintegral_congr_ae inner₁, lintegral_lintegral_swap mK.aemeasurable, lintegral_congr_ae inner₂,
    lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
  change ((∫⁻ t in Ioi (0:ℝ), _) * _ * _).toReal = _
  rw [weight_integral]
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_pos hr _).le,
    div_eq_mul_inv, mul_assoc, mul_comm]

open Filter Polynomial Finset
open scoped Topology fwdDiff

private theorem normalized_limit (P : ℝ[X]) {m : ℕ} (h : P.natDegree ≤ m) :
    Tendsto (fun j : ℕ => P.eval (j:ℝ) / (j:ℝ)^m) atTop (𝓝 (P.coeff m)) := by
  have lower (i : ℕ) (hi : i ∈ range m) : Tendsto
      (fun j : ℕ => P.coeff i * ((j:ℝ)^i / (j:ℝ)^m)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (mem_range.mp hi)).comp
      tendsto_natCast_atTop_atTop).const_mul (P.coeff i)
  have all := (tendsto_finsetSum (range m) lower).add (tendsto_const_nhds (x := P.coeff m))
  simp only [sum_const_zero, zero_add] at all
  apply all.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hn : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_range_succ, add_div, Finset.sum_div]
  simp [mul_div_assoc, hn]

private theorem discrete_difference (P : ℝ[X]) {m : ℕ} (h : P.natDegree ≤ m) :
    (∑ j ∈ range (m+1), (-1:ℝ)^(m-j) * (m.choose j : ℝ) * P.eval (j:ℝ)) =
      m.factorial * P.coeff m := by
  have eqn := fwdDiff_iter_eq_sum_shift (h := (1:ℝ)) P.eval m 0
  rcases h.eq_or_lt with h | h
  · subst m
    rw [P.fwdDiff_iter_degree_eq_factorial] at eqn
    simp only [Pi.smul_apply, Pi.natCast_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add] at eqn
    rw [← Polynomial.leadingCoeff, mul_comm (P.natDegree.factorial : ℝ)]
    exact eqn.symm
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h] at eqn
    simpa [Polynomial.coeff_eq_zero_of_natDegree_lt h, zsmul_eq_mul] using eqn.symm

/-- Ehrhart polynomiality after the prescribed dilation clears the possible
vertex denominators. The degree bound is the dimension of the edge space. -/
def H1 : Prop := ∀ n : ℕ, ∃ P : ℝ[X], P.natDegree ≤ edges n ∧
  ∀ j : ℕ, P.eval (j:ℝ) = (latticeCount n (j*dilation n) : ℝ)

/-- Lattice-point density of the bounded slice at successively finer mesh.
The strict truncation in its volume and the closed counting cutoff must have
the same asymptotic density. -/
def H2 : Prop := ∀ n : ℕ, Tendsto
  (fun j : ℕ => (latticeCount n (j*dilation n) : ℝ) / (j:ℝ) ^ edges n)
  atTop (𝓝 ((dilation n : ℝ) ^ edges n * (volume ({x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < 1})).toReal))

theorem main : H1 → H2 → type_of% @OMA.S_mo_10885.main := by
  intro polynomial density n r hr
  obtain ⟨P, deg, values⟩ := polynomial n
  have lim := normalized_limit P deg
  simp_rw [values] at lim
  have lead := tendsto_nhds_unique lim (density n)
  have diff := discrete_difference P deg
  simp_rw [values, lead] at diff
  rw [analytic n r hr, diff, mul_pow]
  have hd : (dilation n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  field_simp
end OMA.R_mo_10885_R1
