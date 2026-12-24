import OMAStatements.S_mo_462221
import Mathlib

open MeasureTheory Real Filter Topology

namespace OMA_H_S

lemma taylor (t : ℝ) : exp t ≤ 1 + t + t^2/2 + |t|^3 * exp |t| := by
  have h1 : 1 ≤ exp |t| := Real.one_le_exp (abs_nonneg t)
  have h3 : 0 ≤ |t|^3 := by positivity
  rcases le_or_gt |t| 1 with h | h
  · have := Real.exp_bound h (n := 3) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at this
    have h2 := (abs_le.1 this).2
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  · have h4 : 1 ≤ |t|^3 := one_le_pow₀ h.le
    have h5 : exp t ≤ exp |t| := Real.exp_le_exp.2 (le_abs_self t)
    have h6 : exp |t| ≤ |t|^3 * exp |t| := le_mul_of_one_le_left (exp_pos _).le h4
    nlinarith [sq_nonneg (t+1)]

lemma rem (s q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    |q * (s/2)|^3 * exp |q * (s/2)| ≤ 6 * q^3 * (exp s + exp (-s)) := by
  set h := |s|/2 with hh
  have h0 : 0 ≤ h := by positivity
  have e : |q * (s/2)| = q * h := by
    rw [abs_mul, abs_of_nonneg hq, abs_div, abs_two]
  have h3 : h^3 ≤ 6 * exp h := by
    have := Real.pow_div_factorial_le_exp h h0 3
    simp [Nat.factorial] at this
    linarith
  have h4 : exp (q*h) ≤ exp h := Real.exp_le_exp.2 (mul_le_of_le_one_left h0 hq1)
  have h5 : exp h * exp h = exp |s| := by
    rw [← Real.exp_add]; congr 1; rw [hh]; ring
  have h6 : exp |s| ≤ exp s + exp (-s) := by
    rcases abs_cases s with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> linarith [exp_pos s, exp_pos (-s)]
  rw [e, mul_pow]
  calc q^3 * h^3 * exp (q*h) ≤ q^3 * (6 * exp h) * exp h := by gcongr
    _ = 6 * q^3 * (exp h * exp h) := by ring
    _ ≤ _ := by rw [h5]; gcongr

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_462221.main := by
  intro M E _ μ _ _ _ _ U k l L hk hl gap hi hz hs hp he S v hv hn F hC hFv
  have hFdef : ∀ x, F x = ‖x‖ ^ 2 / 2 - l / k * log (∫ p, exp (k * U x p) ∂μ) := fun x => rfl
  have hF0 : F 0 = 0 := by
    rw [hFdef]; simp
  have hcont : Continuous F := hC.continuous
  have hpos : ∀ x, 0 < ∫ p, exp (k * U x p) ∂μ := fun x => integral_exp_pos (he x)
  have hG : Continuous (fun x => log (∫ p, exp (k * U x p) ∂μ)) := by
    have : (fun x => log (∫ p, exp (k * U x p) ∂μ)) = fun x => (‖x‖^2/2 - F x) * (k/l) := by
      funext x
      rw [hFdef]
      field_simp
      ring
    rw [this]
    exact ((continuous_norm.pow 2 |>.div_const 2).sub hcont).mul continuous_const
  have hG0 : log (∫ p, exp (k * U (0:E) p) ∂μ) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, ‖y‖ ≤ δ → ∫ p, exp (k * U y p) ∂μ ≤ exp 1 := by
    have := Metric.continuousAt_iff.1 (hG.continuousAt (x := 0)) 1 one_pos
    obtain ⟨d, hd, h⟩ := this
    refine ⟨d/2, by linarith, fun y hy => ?_⟩
    have h2 := h (x := y) (by rw [dist_zero_right]; linarith)
    rw [hG0, Real.dist_0_eq_abs] at h2
    exact (Real.log_le_iff_le_exp (hpos y)).1 (le_of_lt (abs_lt.1 h2).2)
  have hL : 0 < L := lt_trans (mul_pos hk hl) gap
  set A : ℝ := (1 - k*l/L)/2 with hA
  have hApos : 0 < A := by
    have : k*l/L < 1 := (div_lt_one hL).2 gap
    rw [hA]; linarith
  set C : ℝ := 96 * exp 1 / δ^3 with hCd
  have hCpos : 0 < C := by rw [hCd]; positivity
  set B : ℝ := l/k * C with hB
  have hBpos : 0 < B := by rw [hB]; positivity
  set r : ℝ := min (min (1/2) (δ/2)) (A/(2*B)) with hr
  have hrpos : 0 < r := lt_min (lt_min (by norm_num) (by linarith)) (div_pos hApos (by linarith))
  have hr1 : r ≤ 1/2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : r ≤ δ/2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : B * r ≤ A/2 := by
    have : r ≤ A/(2*B) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  set a : ℝ := A * r^2 / 2 with ha
  have hapos : 0 < a := by rw [ha]; positivity
  have hsphere : ∀ x : E, ‖x‖ = r → a ≤ F x := by
    intro x hx
    set y : E := (δ/r) • x with hy
    have hyn : ‖y‖ = δ := by
      rw [hy, norm_smul, hx, Real.norm_of_nonneg (by positivity)]
      field_simp
    set q : ℝ := 2*r/δ with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by rw [hq, div_le_one hδ]; linarith
    have hxy : ∀ p, k * U x p = q * ((k * U y p)/2) := by
      intro p
      rw [hy, map_smul, Pi.smul_apply, smul_eq_mul, hq]
      field_simp
    have hneg : ∀ p, -(k * U y p) = k * U (-y) p := by
      intro p; rw [map_neg, Pi.neg_apply]; ring
    have hpt : ∀ p, exp (k * U x p) ≤ 1 + k * U x p + k^2/2 * (U x p)^2
        + 6 * q^3 * (exp (k * U y p) + exp (k * U (-y) p)) := by
      intro p
      have h1 := OMA_H_S.taylor (k * U x p)
      have h2 := OMA_H_S.rem (k * U y p) q hq0 hq1
      rw [← hxy p, hneg p] at h2
      have e : (k * U x p)^2/2 = k^2/2 * (U x p)^2 := by ring
      linarith
    have i1 : Integrable (fun p => 1 + k * U x p) μ := (integrable_const 1).add ((hi x).const_mul k)
    have i2 : Integrable (fun p => 1 + k * U x p + k^2/2 * (U x p)^2) μ := i1.add ((hs x).const_mul _)
    have i3 : Integrable (fun p => 6 * q^3 * (exp (k * U y p) + exp (k * U (-y) p))) μ :=
      ((he y).add (he (-y))).const_mul _
    have hint := integral_mono (he x) (i2.add i3) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add i2 i3, integral_add i1 ((hs x).const_mul _),
      integral_add (integrable_const 1) ((hi x).const_mul k), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add (he y) (he (-y)), hz x] at hint
    simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero] at hint
    have b1 := hball y hyn.le
    have b2 := hball (-y) (by rw [norm_neg]; exact hyn.le)
    have b3 : ∫ p, (U x p)^2 ∂μ ≤ r^2/L := by
      rw [le_div_iff₀ hL, mul_comm]
      have := hp x
      rwa [hx] at this
    have b4 : 6 * q^3 * ((∫ p, exp (k * U y p) ∂μ) + ∫ p, exp (k * U (-y) p) ∂μ) ≤ C * r^3 := by
      have : C * r^3 = 6 * q^3 * (exp 1 + exp 1) := by
        rw [hCd, hq]; field_simp; ring
      rw [this]
      gcongr
    have b5 : k^2/2 * ∫ p, (U x p)^2 ∂μ ≤ k^2/2 * (r^2/L) := by gcongr
    have hlog : log (∫ p, exp (k * U x p) ∂μ) ≤ k^2/2 * (r^2/L) + C * r^3 := by
      have := Real.log_le_sub_one_of_pos (hpos x)
      linarith
    have hm := mul_le_mul_of_nonneg_left hlog (div_pos hl hk).le
    have e : l/k * (k^2/2 * (r^2/L) + C * r^3) = k*l/L * r^2/2 + B * r^3 := by
      rw [hB]; field_simp
    have e2 : r^2/2 - k*l/L * r^2/2 = A * r^2 := by rw [hA]; ring
    have e3 : B * r^3 ≤ A/2 * r^2 := by
      have := mul_le_mul_of_nonneg_right hr3 (sq_nonneg r)
      nlinarith
    rw [hFdef, hx, ha]
    linarith
  have hrv : r < ‖v‖ := by linarith
  have hpass : a ≤ OMA.S_mo_462221.passLevel F S v := by
    unfold OMA.S_mo_462221.passLevel
    apply le_csInf
    · let γ : Path (0:E) v :=
        { toFun := fun t => (t:ℝ) • v
          continuous_toFun := continuous_subtype_val.smul continuous_const
          source' := by simp
          target' := by simp }
      exact ⟨_, γ, fun t => S.smul_mem _ hv, rfl⟩
    · rintro b ⟨γ, -, rfl⟩
      have hc : Continuous (fun t => ‖γ t‖) := γ.continuous.norm
      have : r ∈ Set.range (fun t => ‖γ t‖) := by
        apply intermediate_value_univ (0 : unitInterval) 1 hc
        simp only [γ.source, γ.target, norm_zero]
        exact ⟨hrpos.le, hrv.le⟩
      obtain ⟨t, ht⟩ := this
      exact le_trans (hsphere _ ht) (le_csSup (isCompact_range (hcont.comp γ.continuous)).bddAbove ⟨t, rfl⟩)
  refine ⟨hF0, r, a, hrpos, hapos, hsphere, hrv, hFv.le, hpass, ?_⟩
  intro w u hw h1 h2
  have e1 : F u = OMA.S_mo_462221.passLevel F S v :=
    tendsto_nhds_unique ((hcont.tendsto u).comp hw) h1
  have e2 : fderiv ℝ F u = 0 :=
    tendsto_nhds_unique (((hC.continuous_fderiv one_ne_zero).tendsto u).comp hw) h2
  refine ⟨fun h => ?_, e1, e2⟩
  rw [h, hF0] at e1
  linarith
