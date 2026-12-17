import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1
import Mathlib

/-!
# Cumulative coefficient inequalities on the critical line

For the completed function F and a point c on the critical line, set
G(z) = F(c+z) F(c-z). Reflection makes G(x) the squared modulus of F(c+x)
for real x. The second input tests only rational ordinates and asks for
nonnegative partial sums of the real parts of the series coefficients of G at zero.
Individual coefficients may have either sign.

If S(n) is the sum of the first n coefficients, subtract S(n) x^n from
the nth section and divide by 1-x. The increment is S(n+1) x^n.
This proves monotonicity in x on [0,1) after passage to the limit.
Continuity in the ordinate then extends the comparison to every height.
An off-axis zero would force a horizontal interval of zeros.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R3

open NumberField NumberField.InfinitePlace Complex Filter Finset
open scoped NumberField Topology

private noncomputable def sectionValue (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ((∑ k ∈ range n, a k * x ^ k) - (∑ k ∈ range n, a k) * x ^ n) / (1 - x)

private lemma step (a : ℕ → ℝ) (x : ℝ) (hx : x < 1) (n : ℕ) :
    sectionValue a x (n+1) = sectionValue a x n + (∑ k ∈ range (n+1), a k) * x^n := by
  simp only [sectionValue, sum_range_succ, pow_succ]
  field_simp [sub_ne_zero.mpr hx.ne']
  ring

private lemma compare (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ ∑ k ∈ range n, a k)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (n : ℕ) :
    sectionValue a x n ≤ sectionValue a y n := by
  induction n with
  | zero => simp [sectionValue]
  | succ n ih =>
    rw [step a x (hxy.trans_lt hy), step a y hy]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n) (ha _))

private lemma section_limit {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Tendsto (sectionValue (fun k => ((k.factorial : ℂ)⁻¹ * iteratedDeriv k G 0).re) x)
      atTop (𝓝 ((G x).re / (1 - x))) := by
  let a := fun k : ℕ => ((k.factorial : ℂ)⁻¹ * iteratedDeriv k G 0).re
  have series (r : ℝ) : HasSum (fun k => a k * r^k) (G r).re := by
    apply (Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hG 0 r)).congr_fun
    intro k
    simp only [sub_zero, smul_eq_mul]
    rw [mul_left_comm, ← Complex.ofReal_pow]
    simp only [a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have total : HasSum a (G 1).re := by simpa using series 1
  have tail := total.tendsto_sum_nat.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hx hx')
  have h := ((series x).tendsto_sum_nat.sub tail).div_const (1-x)
  rw [mul_zero, sub_zero] at h
  exact h

private noncomputable def center (t : ℝ) : ℂ := 1/2 + (t : ℂ) * I

private lemma horizontal {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hs : ∀ s : ℂ, F (1 - star s) = star (F s)) (t : ℝ)
    (ha : ∀ n : ℕ, 0 ≤ ∑ k ∈ range n, ((k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun z : ℂ => F (center t + z) * F (center t - z)) 0).re)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    ‖F (center t + x)‖^2 / (1-x) ≤ ‖F (center t + y)‖^2 / (1-y) := by
  let G := fun z : ℂ => F (center t + z) * F (center t - z)
  have hG : Differentiable ℂ G :=
    (hF.comp (differentiable_const _ |>.add differentiable_id)).mul
      (hF.comp (differentiable_const _ |>.sub differentiable_id))
  have real_axis (r : ℝ) : (G r).re = ‖F (center t + r)‖^2 := by
    have eq : center t - r = 1 - star (center t + (r : ℂ)) := by
      simp [center]
      ring
    unfold G
    rw [eq, hs, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← real_axis, ← real_axis]
  exact le_of_tendsto_of_tendsto (section_limit hG hx (hxy.trans_lt hy))
    (section_limit hG (hx.trans hxy) hy) (Eventually.of_forall (compare _ ha hx hxy hy))

private lemma interval_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {y : ℝ} (hy : 0 < y)
    (hz : ∀ x : ℝ, 0 < x → x ≤ y → F (c + x) = 0) : F 2 = 0 := by
  have ht : Tendsto (fun x : ℝ => c + (x : ℂ)) (𝓝[>] 0) (𝓝[≠] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ => c + (x : ℂ)) := by fun_prop
      simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    · filter_upwards [Ioc_mem_nhdsGT hy] with x hx
      simpa using hx.1.ne'
  have ha : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  have eq : F = fun _ => (0 : ℂ) := by
    apply ha.eq_of_frequently_eq analyticOnNhd_const (z₀ := c)
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT hy] with x hx
    exact hz x hx.1 hx.2
  exact congrFun eq 2

/-- Entire continuation, normalization at two and reflection. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  let E := fun s : ℂ =>
    s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F =ᶠ[𝓝 (2 : ℂ)] E ∧
    F 2 ≠ 0 ∧ ∀ s : ℂ, F (1 - star s) = star (F s)

/-- Finite inequalities involving derivatives only at critical-line centers. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  let E := fun s : ℂ =>
    s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
  ∀ F : ℂ → ℂ, Differentiable ℂ F → F =ᶠ[𝓝 (2 : ℂ)] E →
    ∀ t : ℚ, ∀ n : ℕ,
      let c : ℂ := 1/2 + (t : ℂ) * I
      let G := fun z : ℂ => F (c + z) * F (c - z)
      0 ≤ ∑ k ∈ range n, ((k.factorial : ℂ)⁻¹ * iteratedDeriv k G 0).re

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 K _ _
  obtain ⟨F, hF, hg, htwo, hs⟩ := h1 K
  refine ⟨F, hF, hg, ?_⟩
  intro z hlo hhi hz
  let y := z.re - 1/2
  have hy : 0 < y := sub_pos.mpr hlo
  have hy' : y < 1 := by dsimp [y]; linarith
  have he : center z.im + y = z := by
    apply Complex.ext <;> simp [center, y]
  apply htwo
  apply interval_zeros hF (c := center z.im) hy
  intro x hx hxy
  let B := fun (r t : ℝ) => ‖F (center t + r)‖^2 / (1-r)
  have hc (r : ℝ) : Continuous (B r) := by
    have hf := hF.continuous
    unfold B center
    fun_prop
  have hb : B x z.im ≤ B y z.im := by
    apply Rat.denseRange_cast.induction_on (p := fun t : ℝ => B x t ≤ B y t) z.im
      (isClosed_le (hc x) (hc y))
    intro q
    apply horizontal hF hs _ _ hx.le hxy hy'
    intro n
    simpa only [center, Complex.ofReal_ratCast] using h2 K F hF hg q n
  unfold B at hb
  rw [he, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hb
  by_contra hn
  exact (not_lt.mpr hb) (div_pos (pow_pos (norm_pos_iff.mpr hn) _)
    (sub_pos.mpr (hxy.trans_lt hy')))

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R3
