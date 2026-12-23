import OMAStatements.S_mo_157826
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

-- Problem: mo-157826
-- Credit: @ywb10150011
-- Source: https://mathoverflow.net/questions/157826

/-!
# No weak solution for the backward sign

The diagonal inclusion and the initial datum are prescribed by the LTS
statement by @samuelmichelich (see also desk note 1978470).  We prove its
counterexample for the sign u' − Au = 0.  Testing one coordinate at a time
gives a continuous scalar Volterra equation.  The explicit value at a fixed
positive time grows at least linearly with the index, contradicting the
norm bound for each coordinate of a single square-summable vector.
-/

open OMA.S_mo_157826 MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace BackwardEvolution

private lemma coord_bound (n : ℕ) (x : ℝ) :
    ‖x / Real.sqrt ((n : ℝ) + 1)‖ ≤ ‖x‖ := by
  have h : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  rw [norm_div, Real.norm_eq_abs (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (norm_nonneg x) h

private lemma make_inclusion :
    ∃ j : Sequence →L[ℝ] Sequence,
      ∀ v : Sequence, ∀ n : ℕ, j v n = v n / Real.sqrt ((n : ℝ) + 1) := by
  let D (v : Sequence) : Sequence :=
    ⟨fun n => v n / Real.sqrt ((n : ℝ) + 1), (lp.memℓp v).mono' fun n => coord_bound n (v n)⟩
  let L : Sequence →ₗ[ℝ] Sequence :=
    { toFun := D
      map_add' := by
        intro v w
        apply lp.ext
        funext n
        exact add_div (v n) (w n) (Real.sqrt ((n : ℝ) + 1))
      map_smul' := by
        intro c v
        apply lp.ext
        funext n
        exact mul_div_assoc c (v n) (Real.sqrt ((n : ℝ) + 1)) }
  have hL : ∀ v, ‖L v‖ ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun n => coord_bound n (v n))
  exact ⟨L.mkContinuous 1 hL, fun _ _ => rfl⟩

variable {j : Sequence →L[ℝ] Sequence}
  (hj : ∀ (v : Sequence) (n : ℕ), j v n = v n / Real.sqrt ((n : ℝ) + 1))

include hj in
private lemma inclusion_injective : Function.Injective j := by
  intro v w h
  apply lp.ext
  funext n
  have hn := congrArg (fun z : Sequence => z n) h
  change j v n = j w n at hn
  rw [hj, hj] at hn
  exact (div_left_inj' (by positivity : Real.sqrt ((n : ℝ) + 1) ≠ 0)).mp hn

include hj in
private lemma on_single (n : ℕ) (x : ℝ) :
    j (lp.single 2 n (x * Real.sqrt ((n : ℝ) + 1))) = lp.single 2 n x := by
  apply lp.ext
  funext k
  rw [hj]
  by_cases h : k = n
  · subst k
    rw [lp.single_apply_self, lp.single_apply_self, mul_div_cancel_right₀ _ (by positivity)]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, zero_div]

include hj in
private lemma inclusion_dense : DenseRange j := by
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) v) ?_
  refine Eventually.of_forall fun s => ?_
  refine ⟨∑ n ∈ s, (lp.single 2 n (v n * Real.sqrt ((n : ℝ) + 1)) : Sequence), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => on_single hj n (v n)

/- The scaled initial datum is in the energy space since its squared
coordinates form a shifted p-series of exponent three. -/
include hj in
private lemma initial_datum :
    ∃ u₀ : Sequence, (∀ n : ℕ, u₀ n = (((n : ℝ) + 1) ^ 2)⁻¹) ∧ u₀ ∈ range j := by
  let b : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ 2)⁻¹ * Real.sqrt ((n : ℝ) + 1)
  have hb : Memℓp b 2 := by
    apply memℓp_gen
    have hp : Summable (fun n : ℕ => (((↑(n + 1) : ℝ) ^ 3)⁻¹)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))
    refine hp.congr fun n => ?_
    have hn : 0 < (n : ℝ) + 1 := by positivity
    norm_num [b, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow, Real.sq_sqrt hn.le]
    field_simp
  let w : Sequence := ⟨b, hb⟩
  refine ⟨j w, fun n => ?_, w, rfl⟩
  rw [hj]
  exact mul_div_cancel_right₀ _ (by positivity : Real.sqrt ((n : ℝ) + 1) ≠ 0)

/-- On the open interval an integrating factor has zero derivative.  Only
continuity is needed at the two endpoints. -/
private lemma scalar_mode {a : ℝ → ℝ} {T L c : ℝ} (hT : 0 < T)
    (hc : ContinuousOn a (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, a t = c + L * ∫ r in (0 : ℝ)..t, a r) :
    a T = c * Real.exp (L * T) := by
  have h0 : a 0 = c := by simpa using he 0 (left_mem_Icc.mpr hT.le)
  have hd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt a (L * a t) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hint : IntervalIntegrable a volume 0 t :=
      (hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hm : StronglyMeasurableAtFilter a (𝓝 t) volume :=
      ⟨_, hmem, hc.aestronglyMeasurable measurableSet_Icc⟩
    have hdint := intervalIntegral.integral_hasDerivAt_right hint hm (hc.continuousAt hmem)
    apply ((hdint.const_mul L).const_add c).congr_of_eventuallyEq
    exact eventually_of_mem hmem (fun x hx => he x hx)
  let g : ℝ → ℝ := fun t => a t * Real.exp (-(L * t))
  have gc : ContinuousOn g (Icc 0 T) :=
    hc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).continuousOn
  have gd : ∀ t ∈ Ioo 0 T, HasDerivAt g ((fun _ : ℝ => (0 : ℝ)) t) t := by
    intro t ht
    have de : HasDerivAt (fun r : ℝ => Real.exp (-(L * r)))
        (Real.exp (-(L * t)) * -(L * 1)) t := (((hasDerivAt_id' t).const_mul L).neg).exp
    exact ((hd t ht).mul de).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le gc gd
    (intervalIntegrable_const)
  have h1 : a T * Real.exp (-(L * T)) = c := by
    apply sub_eq_zero.mp
    simpa [g, h0] using h.symm
  rw [Real.exp_neg, ← div_eq_mul_inv] at h1
  exact (div_eq_iff (Real.exp_pos _).ne').mp h1

/-- A cubic lower bound that avoids any asymptotics for sequences. -/
private lemma mode_growth (L T : ℝ) (hL : 0 < L) (hT : 0 < T) :
    L * T ^ 3 / 27 ≤ (L ^ 2)⁻¹ * Real.exp (L * T) := by
  have e : L * T / 3 ≤ Real.exp (L * T / 3) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have e3 := pow_le_pow_left₀ (by positivity) e 3
  have h : Real.exp (L * T / 3) ^ 3 = Real.exp (L * T) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [h] at e3
  calc
    _ = (L ^ 2)⁻¹ * (L * T / 3) ^ 3 := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)

/-- Test with the preimage of the coordinate vector.  The restriction to
half the time interval makes (0,t] a subset of the domain of the a.e.
identity, even at the right endpoint of the shorter interval. -/
private lemma mode_identity {j : Sequence →L[ℝ] Sequence}
    (hcoord : ∀ (v : Sequence) (n : ℕ), j v n = v n / Real.sqrt ((n : ℝ) + 1))
    {u₀ : Sequence} (h0 : ∀ n : ℕ, u₀ n = (((n : ℝ) + 1) ^ 2)⁻¹)
    {T : ℝ} (hT : 0 < T) {U u : ℝ → Sequence} (hw : weakBackwardSolution T j u₀ U u)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T / 2)) :
    U t n = (((n : ℝ) + 1) ^ 2)⁻¹ + ((n : ℝ) + 1) * ∫ r in (0 : ℝ)..t, U r n := by
  have hlt : t < T := ht.2.trans_lt (half_lt_self hT)
  have he := hw.2.2.2 (lp.single 2 n (1 * Real.sqrt ((n : ℝ) + 1))) t ⟨ht.1, hlt.le⟩
  rw [on_single hcoord] at he
  simp only [lp.inner_single_right, Real.inner_apply, mul_one, one_mul, h0] at he
  rw [he, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun x : ℝ => (((n : ℝ) + 1) ^ 2)⁻¹ + x)
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have ha : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), U r = j (u r) := by
    have hs : Ioc 0 t ⊆ Ioo 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt hlt⟩
    exact ae_restrict_of_ae_restrict_of_subset hs hw.2.2.1
  filter_upwards [ha] with r hr
  rw [hr, hcoord]
  have hp : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  calc
    _ = Real.sqrt ((n : ℝ) + 1) ^ 2 * (u r n / Real.sqrt ((n : ℝ) + 1)) := by
      field_simp
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

private lemma no_solution {j : Sequence →L[ℝ] Sequence}
    (hcoord : ∀ (v : Sequence) (n : ℕ), j v n = v n / Real.sqrt ((n : ℝ) + 1))
    {u₀ : Sequence} (h0 : ∀ n : ℕ, u₀ n = (((n : ℝ) + 1) ^ 2)⁻¹)
    (T : ℝ) (hT : 0 < T) : ¬ ∃ U u : ℝ → Sequence, weakBackwardSolution T j u₀ U u := by
  rintro ⟨U, u, hw⟩
  have ht : 0 < T / 2 := half_pos hT
  obtain ⟨n, hn⟩ := exists_nat_gt (27 * ‖U (T / 2)‖ / (T / 2) ^ 3)
  have hc : ContinuousOn (fun t => U t n) (Icc 0 (T / 2)) :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp_continuousOn
      (hw.1.mono (Icc_subset_Icc_right (half_lt_self hT).le))
  have hex : U (T / 2) n = (((n : ℝ) + 1) ^ 2)⁻¹ * Real.exp (((n : ℝ) + 1) * (T / 2)) :=
    scalar_mode ht hc (mode_identity hcoord h0 hT hw n)
  have hupper : U (T / 2) n ≤ ‖U (T / 2)‖ :=
    (Real.le_norm_self _).trans (lp.norm_apply_le_norm (by norm_num) (U (T / 2)) n)
  rw [hex] at hupper
  have hle := (mode_growth ((n : ℝ) + 1) (T / 2) (by positivity) ht).trans hupper
  have hpow : 0 < (T / 2) ^ 3 := by positivity
  have hgt := (div_lt_iff₀ hpow).mp hn
  linarith only [hle, hgt, hpow]

end BackwardEvolution

open BackwardEvolution

theorem OMA.solution : type_of% @OMA.S_mo_157826.main := by
  obtain ⟨j, hj⟩ := make_inclusion
  obtain ⟨u₀, h0, hr⟩ := initial_datum hj
  exact ⟨j, u₀, inclusion_injective hj, inclusion_dense hj, hj, h0, hr, no_solution hj h0⟩
