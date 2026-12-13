import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2
import Mathlib

/-!
# A weighted first moment for the inverse ideal counts

The first input identifies the inverse by finite divisor sums and gives its
ordinary partial sum limit only to the right of two. The second concerns
only the cumulative coefficients. It asks for a weighted absolute first
moment at every exponent above the threshold, with no pointwise bound.

Partial summation puts the difference of two consecutive powers into the
kernel, gaining one power of the index. The first moment then controls the
series locally uniformly and kills the endpoint term in the initial region.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2

open Complex Filter Set NumberField
open scoped Topology NumberField

/-- The inverse coefficients and their partial sum identity far to the right. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    (IsTotallyReal K ∨ IsCMField K) →
    ∃ a : ℕ → ℂ, (∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisorsAntidiagonal,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2) =
          if n = 1 then 1 else 0) ∧
      ∀ z : ℂ, 2 < z.re →
        Tendsto (fun N : ℕ => dedekindZeta K z *
          ∑ i ∈ Finset.range (N + 1), ((i : ℂ) + 1) ^ (-z) * a (i + 1)) atTop (𝓝 1)

/-- Weighted mean cancellation for the finite divisor recurrence. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    (IsTotallyReal K ∨ IsCMField K) →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisorsAntidiagonal,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = d.1} : ℂ) * a d.2) =
          if n = 1 then 1 else 0) →
      ∀ σ : ℝ, 1 / 2 < σ →
        Summable (fun n : ℕ =>
          ‖∑ i ∈ Finset.range (n + 1), a (i + 1)‖ * ((n : ℝ) + 1) ^ (-σ - 1))

lemma kernel_bound (x : ℝ) (hx : 1 ≤ x) (z : ℂ) (σ : ℝ) (hp : 1 / 2 < σ)
    (hz : σ ≤ z.re) :
    ‖(x : ℂ) ^ (-z) - ((x : ℂ) + 1) ^ (-z)‖ ≤ ‖z‖ * x ^ (-σ - 1) := by
  let f := fun t : ℝ => (t : ℂ) ^ (-z)
  have hd (t : ℝ) (ht : t ∈ Icc x (x + 1)) :
      HasDerivAt f (-z * (t : ℂ) ^ (-z - 1) * 1) t :=
    ((hasDerivAt_id' (t : ℂ)).cpow_const (c := -z)
      (ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).comp_ofReal
  have hb (t : ℝ) (ht : t ∈ Icc x (x + 1)) :
      ‖deriv f t‖ ≤ ‖z‖ * x ^ (-σ - 1) := by
    rw [(hd t ht).deriv, mul_one, norm_mul, norm_neg,
      norm_cpow_eq_rpow_re_of_pos (by linarith [ht.1]), sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith))) (norm_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hb (convex_Icc x (x + 1))
    (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
  simpa [f] using h

lemma transform (M : ℕ → ℂ)
    (hM : ∀ σ : ℝ, 1 / 2 < σ → Summable (fun n : ℕ =>
      ‖M n‖ * ((n : ℝ) + 1) ^ (-σ - 1))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 1 / 2 < z.re} ∧
      ∀ z : ℂ, 1 / 2 < z.re →
        HasSum (fun n : ℕ =>
          (((n : ℂ) + 1) ^ (-z) - ((↑(n + 1) : ℂ) + 1) ^ (-z)) * M n) (F z) := by
  let T := fun (n : ℕ) (w : ℂ) =>
    (((n : ℂ) + 1) ^ (-w) - ((↑(n + 1) : ℂ) + 1) ^ (-w)) * M n
  have dT (n : ℕ) (w : ℂ) : DifferentiableAt ℂ (T n) w := by
    have hn (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show k + 1 ≠ 0 by omega)
    exact (((differentiableAt_id.neg).const_cpow (.inl (hn n))).sub
      ((differentiableAt_id.neg).const_cpow (.inl (hn (n + 1))))).mul_const _
  let F := fun w : ℂ => ∑' n, T n w
  suffices h : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ F z ∧ Summable (fun n => T n z) from
    ⟨F, fun z hz => (h z hz).1, fun z hz => (h z hz).2.hasSum⟩
  intro z hz
  obtain ⟨σ, hσ, hs⟩ := exists_between hz
  let B := ‖z‖ + 1
  let U := {w : ℂ | σ < w.re} ∩ {w : ℂ | ‖w‖ < B}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hu : z ∈ U := ⟨hs, by change ‖z‖ < ‖z‖ + 1; linarith⟩
  have b (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖T n w‖ ≤ B * (‖M n‖ * ((n : ℝ) + 1) ^ (-σ - 1)) := by
    have hk := kernel_bound (n + 1) (by simp) w σ hσ (le_of_lt hw.1)
    push_cast at hk
    dsimp only [T]
    rw [norm_mul]
    push_cast
    calc
      _ ≤ (‖w‖ * ((n : ℝ) + 1) ^ (-σ - 1)) * ‖M n‖ :=
        mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ = ‖w‖ * (‖M n‖ * ((n : ℝ) + 1) ^ (-σ - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hw.2) (by positivity)
  have summ := (hM σ hσ).mul_left B
  have diff : DifferentiableOn ℂ F U :=
    differentiableOn_tsum_of_summable_norm summ
      (fun n w _ => (dT n w).differentiableWithinAt) ho b
  exact ⟨diff.analyticOnNhd ho z hu, .of_norm_bounded summ (fun n => b n z hu)⟩

lemma initial_limit (a : ℕ → ℂ) (M : ℕ → ℂ)
    (hM : ∀ n, M n = ∑ i ∈ Finset.range (n + 1), a (i + 1))
    (hmean : Summable (fun n : ℕ => ‖M n‖ * ((n : ℝ) + 1) ^ (-(1 : ℝ) - 1)))
    (z : ℂ) (hz : 2 < z.re) (v : ℂ)
    (hv : HasSum (fun n : ℕ =>
      (((n : ℂ) + 1) ^ (-z) - ((↑(n + 1) : ℂ) + 1) ^ (-z)) * M n) v) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (N + 1),
      ((i : ℂ) + 1) ^ (-z) * a (i + 1)) atTop (𝓝 v) := by
  let f := fun n : ℕ => ((n : ℂ) + 1) ^ (-z)
  have endpoint : Tendsto (fun n => f n * M n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hmean.tendsto_atTop_zero
    dsimp only [f]
    rw [norm_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
  have sums := endpoint.add hv.tendsto_sum_nat
  rw [zero_add] at sums
  apply sums.congr'
  filter_upwards with N
  change f N * M N + ∑ i ∈ Finset.range N, (f i - f (i + 1)) * M i =
    ∑ i ∈ Finset.range (N + 1), f i * a (i + 1)
  have parts := Finset.sum_range_by_parts f (fun i => a (i + 1)) (N + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel, ← hM] at parts
  rw [parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [← neg_mul, neg_sub]

lemma propagate (Z F : ℂ → ℂ) (hZ : DifferentiableOn ℂ Z {1}ᶜ)
    (hF : AnalyticOnNhd ℂ F {z | 1 / 2 < z.re})
    (hid : ∀ z : ℂ, 2 < z.re → Z z * F z = 1) :
    ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → Z z ≠ 0 := by
  let U := {z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < z.im}
  let V := {z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | z.re < 1}
  have analytic (D : Set ℂ) (hD : D ⊆ {z : ℂ | 1 / 2 < z.re}) (hp : D ⊆ {1}ᶜ) :
      AnalyticOnNhd ℂ (fun z => Z z * F z) D :=
    ((hZ.analyticOnNhd isOpen_compl_singleton).mono hp).mul (hF.mono hD)
  have hu := analytic U inter_subset_left (by
    intro z hz
    have hi : 0 < z.im := hz.2
    rintro (rfl : z = 1)
    simp at hi)
  have hv := analytic V inter_subset_left (by
    intro z hz
    have hr : z.re < 1 := hz.2
    rintro (rfl : z = 1)
    simp at hr)
  have hU : Convex ℝ U := (convex_halfSpace_gt reLm.isLinear (1 / 2)).inter
    (convex_halfSpace_gt imLm.isLinear 0)
  have hV : Convex ℝ V := (convex_halfSpace_gt reLm.isLinear (1 / 2)).inter
    (convex_halfSpace_lt reLm.isLinear 1)
  have htop : EqOn (fun z => Z z * F z) (fun _ => (1 : ℂ)) U := by
    apply hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU.isPreconnected
      (show (⟨3, 1⟩ : ℂ) ∈ U by norm_num [U])
    have hh : ∀ᶠ z in 𝓝 (⟨3, 1⟩ : ℂ), 2 < z.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    exact hh.mono hid
  have hstrip : EqOn (fun z => Z z * F z) (fun _ => (1 : ℂ)) V := by
    apply hv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hV.isPreconnected
      (show (⟨3 / 4, 1⟩ : ℂ) ∈ V by norm_num [V])
    have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const continuous_im)
    filter_upwards [ho.mem_nhds (show (⟨3 / 4, 1⟩ : ℂ) ∈ U by norm_num [U])] with z hz
    exact htop hz
  intro z hlo hhi hz
  have hone : Z z * F z = 1 := hstrip (show z ∈ V from ⟨hlo, hhi⟩)
  simp [hz] at hone

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2.H1 := by
  intro inverse moment K _ _ _ hK Z hZ s hlo hhi
  obtain ⟨a, ha, hlim⟩ := inverse K hK
  let M := fun n : ℕ => ∑ i ∈ Finset.range (n + 1), a (i + 1)
  have hm := moment K hK a ha
  obtain ⟨F, hF, hsum⟩ := transform M hm
  have hid (z : ℂ) (hz : 2 < z.re) : Z z * F z = 1 := by
    have raw := initial_limit a M (fun _ => rfl) (hm 1 (by norm_num)) z hz (F z)
      (hsum z (by linarith))
    rw [hZ.2 z (by linarith)]
    exact tendsto_nhds_unique (raw.const_mul (dedekindZeta K z)) (hlim z hz)
  exact propagate Z F hZ.1 hF hid s hlo (by linarith)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H1_R2
