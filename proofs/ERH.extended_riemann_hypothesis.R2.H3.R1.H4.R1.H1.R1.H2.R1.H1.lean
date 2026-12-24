import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1

/-
# No zeros on the line of absolute convergence for regularized Dedekind zeta

Specialized from our https://lefttosolve.com/r/99510 and
https://lefttosolve.com/r/99427 for @zxcipo753's reduction #286148.
The sieve namespace in #285776 and in the present reduction agrees
term for term. The line estimate holds for all number fields and both
signs of the imaginary part, hence applies under both extra hypotheses.
We use the sieve at three heights. A zero away from the pole would force four powers of decay
against at most three powers of growth. At height zero the analytic class
number formula gives the required nonzero value. No continuation or
functional equation needs to be constructed, since Φ is given here.

The boundary estimates adapt our earlier https://lefttosolve.com/r/98966,
which builds on @Cameron-Lyons (receipt 13325) and @STARDUSTLC666
(commit 5d241c4861992db9de0211c38e55e5a5f52e3ab2), and Mathlib's
Nonvanishing.lean. Here the three sifted sums use the target reduction's
sieve identities directly.
-/
noncomputable section
namespace Edge341
open Complex Filter Set NumberField Asymptotics
open NumberField.InfinitePlace
open scoped NumberField Topology NNReal ENNReal Classical

-- Expose the target reduction's ideal weights and sift with their explicit formulas.
variable (K : Type) [Field K] [NumberField K]
abbrev ideals := Ideal (𝓞 K)
abbrev primeIdeals := {P : ideals K // Prime P}
def weight (s : ℂ) (I : ideals K) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)
def sift (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) : ℂ := by
  classical
  exact if ∀ p ∈ S, ¬p.val ∣ I then weight K s I else 0

theorem sum_eq_zeta {s : ℂ} (hs : 1 < s.re) : (∑' I, weight K s I) = dedekindZeta K s :=
  OMA.EulerSieveNonvanishing.sum_eq_zeta K hs

theorem sift_insert {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K)) (p : primeIdeals K)
    (hp : p ∉ S) :
    (∑' I, sift K s (insert p S) I) = (1 - weight K s p.val) * (∑' I, sift K s S I) :=
  OMA.EulerSieveNonvanishing.sift_insert K hs S p hp

theorem sift_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S : Finset (primeIdeals K) => ∑' I, sift K s S I) atTop (𝓝 1) :=
  OMA.EulerSieveNonvanishing.sift_limit K hs

end Edge341
end

/- The 3-4-1 inequality for a single Dedekind zeta Euler factor. -/

namespace Edge341
open Complex Filter Set NumberField Asymptotics
open scoped Topology NumberField Classical
noncomputable section

/-- The Taylor-series part adapts Mathlib's private
`DirichletCharacter.re_log_comb_nonneg'` in
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean` (Michael Stoll and David Loeffler,
copyright 2024 Michael Stoll, Apache 2.0). Each coefficient is a nonnegative
multiple of the square of one plus a cosine. -/
private lemma phase341 {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (a : ℂ)‖ ^ 3 * ‖1 - a * z‖ ^ 4 * ‖1 - a * z ^ 2‖ ≤ 1 := by
  have h₀ : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ha₀]
  have h₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have h₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have hlog : 0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      (-log (1 - a * z ^ 2)).re := by
    rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log h₀).mul_left 3).add
      ((hasSum_re <| hasSum_taylorSeries_neg_log h₁).mul_left 4) |>.add
      (hasSum_re <| hasSum_taylorSeries_neg_log h₂) |>.tsum_eq]
    refine tsum_nonneg fun k ↦ ?_
    simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
      sub_zero]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · simp only [← mul_div_assoc, ← add_div]
      refine div_nonneg ?_ k.cast_nonneg
      rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
      convert! (show 0 ≤ 2 * a ^ k * ((z ^ k).re + 1) ^ 2 by positivity) using 1
      ring
  have ne {w : ℂ} (hw : ‖w‖ < 1) : ‖1 - w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hw
    exact lt_irrefl _ hw
  rw [← Real.log_nonpos_iff (by positivity), Real.log_mul
      (mul_ne_zero (pow_ne_zero _ (ne h₀)) (pow_ne_zero _ (ne h₁))) (ne h₂),
    Real.log_mul (pow_ne_zero _ (ne h₀)) (pow_ne_zero _ (ne h₁)), Real.log_pow, Real.log_pow]
  simp only [neg_re, Complex.log_re] at hlog
  norm_num
  linarith

theorem factor341 (n : ℕ) (hn : 2 ≤ n) (x y : ℝ) (hx : 1 < x) :
    ‖1 - (n : ℂ) ^ (-(x : ℂ))‖ ^ 3 *
    ‖1 - (n : ℂ) ^ (-(x + I * y))‖ ^ 4 *
    ‖1 - (n : ℂ) ^ (-(x + 2 * I * y))‖ ≤ 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ha : (n : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow (mod_cast one_lt_two.trans_le hn) <| zero_lt_one.trans hx
  have hz : ‖(n : ℂ) ^ (-(I * y))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (mod_cast by omega)]
    simp
  have h := phase341 (by positivity) ha hz
  rw [ofReal_cpow n.cast_nonneg (-x), ofReal_natCast, ofReal_neg] at h
  rw [neg_add, cpow_add _ _ hn', neg_add, cpow_add _ _ hn',
    show -(2 * I * y) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul]
  exact h

end
end Edge341

/- Pass the three-four-one inequality from prime ideals to the zeta function. -/

noncomputable section
namespace Edge341

open Complex Filter Set NumberField Asymptotics
open scoped Topology NumberField Classical

theorem product341 (K : Type) [Field K] [NumberField K] (x y : ℝ) (hx : 1 < x)
    (factor341 : ∀ (n : ℕ), 2 ≤ n → ∀ x y : ℝ, 1 < x →
      ‖1 - (n : ℂ) ^ (-(x : ℂ))‖ ^ 3 *
      ‖1 - (n : ℂ) ^ (-(x + I * y))‖ ^ 4 *
      ‖1 - (n : ℂ) ^ (-(x + 2 * I * y))‖ ≤ 1) :
    1 ≤ ‖dedekindZeta K x‖ ^ 3 * ‖dedekindZeta K (x + I * y)‖ ^ 4 *
      ‖dedekindZeta K (x + 2 * I * y)‖ := by
  have h₀ : 1 < (x : ℂ).re := hx
  have h₁ : 1 < (x + I * y).re := by simpa using hx
  have h₂ : 1 < (x + 2 * I * y).re := by simpa using hx
  let Q (S : Finset (primeIdeals K)) :=
    ‖∑' J, sift K x S J‖ ^ 3 * ‖∑' J, sift K (x + I * y) S J‖ ^ 4 *
      ‖∑' J, sift K (x + 2 * I * y) S J‖
  have hs (S : Finset (primeIdeals K)) : Q S ≤ Q ∅ := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert p S hp ih =>
      have hzero : Ideal.absNorm p.val ≠ 0 := fun h =>
        p.property.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
      have hone : Ideal.absNorm p.val ≠ 1 := fun h =>
        p.property.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
      have hf : ‖1 - weight K x p.val‖ ^ 3 * ‖1 - weight K (x + I * y) p.val‖ ^ 4 *
          ‖1 - weight K (x + 2 * I * y) p.val‖ ≤ 1 :=
        factor341 _ (by omega) x y hx
      refine le_trans ?_ ih
      calc
        Q (insert p S) =
            (‖1 - weight K x p.val‖ ^ 3 * ‖1 - weight K (x + I * y) p.val‖ ^ 4 *
              ‖1 - weight K (x + 2 * I * y) p.val‖) * Q S := by
          unfold Q
          rw [sift_insert K h₀ S p hp, sift_insert K h₁ S p hp, sift_insert K h₂ S p hp,
            norm_mul, norm_mul, norm_mul, mul_pow, mul_pow]
          ac_rfl
        _ ≤ Q S := mul_le_of_le_one_left (by unfold Q; positivity) hf
  have ht : Tendsto Q atTop (𝓝 1) := by
    have h := (((sift_limit K h₀).norm.pow 3).mul
      ((sift_limit K h₁).norm.pow 4)).mul (sift_limit K h₂).norm
    simpa only [norm_one, one_pow, one_mul] using h
  have he (s : ℂ) (h : 1 < s.re) : (∑' J, sift K s ∅ J) = dedekindZeta K s := by
    simpa [sift] using sum_eq_zeta K h
  have h := le_of_tendsto ht (Eventually.of_forall hs)
  simpa only [Q, he _ h₀, he _ h₁, he _ h₂] using h

end Edge341
end

/- Nonvanishing at the pole by the analytic class number formula. -/

namespace Edge341
open Filter NumberField Complex
open scoped Topology

theorem pole341 (K : Type) [Field K] [NumberField K] (A F : ℂ → ℂ)
    (hd : Differentiable ℂ F)
    (ha : ∀ z : ℂ, 0 < z.re → ContinuousAt A z)
    (hn : ∀ z : ℂ, 0 < z.re → A z ≠ 0)
    (he : ∀ z : ℂ, 1 < z.re → F z = (z - 1) * A z * dedekindZeta K z) :
    F 1 ≠ 0 := by
  have h₁ : 0 < (1 : ℂ).re := by simp
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hF : Tendsto (fun t : ℝ => F t) (𝓝[>] 1) (𝓝 (F 1)) :=
    (hd.continuous.tendsto 1).comp ht
  have hlim : Tendsto (fun t : ℝ => F t) (𝓝[>] 1)
      (𝓝 (A 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (((ha 1 h₁).tendsto.comp ht).mul
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [he t (by simpa using (show (1 : ℝ) < t from ht'))]
    simp only [Function.comp_apply]
    ring
  rw [tendsto_nhds_unique hF hlim]
  exact mul_ne_zero (hn 1 h₁) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))

end Edge341

/- A boundary zero costs four powers of the distance, but a simple pole only three. -/
namespace Edge341
open Complex Filter Set NumberField Asymptotics
open scoped Topology NumberField Classical
noncomputable section

private theorem squeeze341 {t a b c p q r d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hq : b * q = t * d)
    (h : 1 ≤ p ^ 3 * q ^ 4 * r) :
    a ^ 3 * b ^ 4 * c ≤ t * (t * a * p) ^ 3 * d ^ 4 * (c * r) := by
  calc
    a ^ 3 * b ^ 4 * c ≤ a ^ 3 * b ^ 4 * c * (p ^ 3 * q ^ 4 * r) :=
      le_mul_of_one_le_right (by positivity) h
    _ = (a * p) ^ 3 * (b * q) ^ 4 * (c * r) := by ring
    _ = t * (t * a * p) ^ 3 * d ^ 4 * (c * r) := by rw [hq]; ring

theorem boundary341 (Z A F : ℂ → ℂ)
    (hd : Differentiable ℂ F)
    (ha : ∀ z : ℂ, 0 < z.re → ContinuousAt A z)
    (hn : ∀ z : ℂ, 0 < z.re → A z ≠ 0)
    (he : ∀ z : ℂ, 1 < z.re → F z = (z - 1) * A z * Z z)
    (hp : ∀ x y : ℝ, 1 < x → 1 ≤ ‖Z x‖ ^ 3 * ‖Z (x + I * y)‖ ^ 4 * ‖Z (x + 2 * I * y)‖)
    (y : ℝ) (hy : y ≠ 0) : F (1 + I * y) ≠ 0 := by
  intro hzero
  let b := I * (y : ℂ)
  let c := 2 * I * (y : ℂ)
  let W (z : ℂ) := (z - 1) * A z
  have hb : b.re = 0 := by simp [b]
  have hc : c.re = 0 := by simp [c]
  have h1 : 0 < (1 : ℂ).re := by simp
  have h2 : 0 < (1 + b).re := by simp [hb]
  have h3 : 0 < (1 + c).re := by simp [hc]
  have hW (z : ℂ) (hz : 0 < z.re) : ContinuousAt W z :=
    (continuousAt_id.sub continuousAt_const).mul (ha z hz)
  have hWpos (z : ℂ) (hz : z ≠ 0) (h : 0 < (1 + z).re) : 0 < ‖W (1 + z)‖ := by
    apply norm_pos_iff.mpr
    exact mul_ne_zero (by simpa using hz) (hn _ h)
  have pos : 0 < ‖A 1‖ ^ 3 * ‖W (1 + b)‖ ^ 4 * ‖W (1 + c)‖ := by
    have ha' := norm_pos_iff.mpr (hn _ h1)
    have hb' := hWpos b (by simp [b, hy]) h2
    have hc' := hWpos c (by simp [c, hy]) h3
    positivity
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hx' : Tendsto (fun x : ℝ => (x : ℂ) + b) (𝓝[>] 1) (𝓝[≠] (1 + b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx.add_const b, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x h
    change 1 < x at h
    simpa using h.ne'
  have hsl := (hasDerivAt_iff_tendsto_slope.mp (hd (1 + b)).hasDerivAt).comp hx'
  have hL := (((ha 1 h1).tendsto.comp hx).norm.pow 3).mul
      (((hW _ h2).tendsto.comp (hx.add_const b)).norm.pow 4)
  have hL' := hL.mul ((hW _ h3).tendsto.comp (hx.add_const c)).norm
  have hR := ((hx.sub_const 1).norm.mul
      (((hd _).continuousAt.tendsto.comp hx).norm.pow 3)).mul (hsl.norm.pow 4)
  have hR' := hR.mul ((hd _).continuousAt.tendsto.comp (hx.add_const c)).norm
  have hi : 0 < ‖(1 : ℂ) - 1‖ * ‖F 1‖ ^ 3 * ‖deriv F (1 + b)‖ ^ 4 * ‖F (1 + c)‖ := by
    apply lt_of_lt_of_le pos
    refine le_of_tendsto_of_tendsto hL' hR' ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    change 1 < x at h
    have hx0 : (x : ℂ) ≠ 1 := by simpa using h.ne'
    have hq : ‖W (x + b)‖ * ‖Z (x + b)‖ =
        ‖(x : ℂ) - 1‖ * ‖slope F (1 + b) (x + b)‖ := by
      rw [← norm_mul, ← he _ (by simp [hb, h] : 1 < ((x : ℂ) + b).re), ← norm_mul,
        slope_def_field, show F (1 + b) = 0 from hzero, sub_zero, add_sub_add_right_eq_sub,
        mul_div_cancel₀ _ (sub_ne_zero.mpr hx0)]
    change ‖A x‖ ^ 3 * ‖W (x + b)‖ ^ 4 * ‖W (x + c)‖ ≤
      ‖(x : ℂ) - 1‖ * ‖F x‖ ^ 3 * ‖slope F (1 + b) (x + b)‖ ^ 4 * ‖F (x + c)‖
    conv_rhs =>
      rw [he _ (by simpa using h : 1 < (x : ℂ).re),
        he _ (by simp [hc, h] : 1 < ((x : ℂ) + c).re), norm_mul, norm_mul, norm_mul]
    exact squeeze341 (norm_nonneg (A x)) (norm_nonneg (W (x + c))) hq (hp x y h)
  simp at hi

end
end Edge341

open Edge341 Complex Filter Set NumberField
open NumberField.InfinitePlace
open scoped Topology

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro K _ _ _conjugation Φ hd he z hz _upper
  have ha : ∀ w : ℂ, 0 < w.re → ContinuousAt (fun _ : ℂ => (1 : ℂ)) w :=
    fun _ _ => continuousAt_const
  have hn : ∀ w : ℂ, 0 < w.re → (1 : ℂ) ≠ 0 := fun _ _ => one_ne_zero
  have hΦ : ∀ w : ℂ, 1 < w.re → Φ w = (w - 1) * 1 * dedekindZeta K w := by
    simpa only [mul_one] using he
  have hz' : z = 1 + I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [hz']
  by_cases ht : z.im = 0
  · rw [ht, ofReal_zero, mul_zero, add_zero]
    exact pole341 K (fun _ => 1) Φ hd ha hn hΦ
  · exact boundary341 (dedekindZeta K) (fun _ => 1) Φ hd ha hn hΦ
      (fun x y hx => product341 K x y hx factor341) z.im ht
