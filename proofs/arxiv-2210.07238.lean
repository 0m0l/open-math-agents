import OMAStatements.S_arxiv_2210_07238

/-!
# Proof of Zhi-Wei Sun's third-order harmonic series identity (arXiv:2210.07238)

We prove `OMA.S_arxiv_2210_07238.main` via parameterized Wilf-Zeilberger telescoping
and complex-analytic continuation on the vertical strip `|Re z| < 3/2`.
-/

noncomputable section

open Complex Real Finset Filter Topology
open scoped BigOperators

namespace OMA.S_arxiv_2210_07238.Proof

/-! ## Periodic holomorphic functions of polynomial growth -/

/-- The open vertical strip `{z : ℂ | |z.re| < 3/2}`. -/
def strip : Set ℂ := {z : ℂ | |z.re| < (3 : ℝ) / 2}

lemma isOpen_strip : IsOpen strip := by
  have hcont : Continuous (fun z : ℂ => |z.re|) := continuous_abs.comp Complex.continuous_re
  simpa [strip] using isOpen_lt hcont continuous_const

lemma mem_strip_iff (z : ℂ) : z ∈ strip ↔ |z.re| < (3 : ℝ) / 2 := Iff.rfl

/-- An entire function bounded by `C * (1 + ‖z‖) ^ n` is a polynomial. -/
lemma entire_poly_of_bound :
    ∀ (n : ℕ) (H : ℂ → ℂ), Differentiable ℂ H →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖H z‖ ≤ C * (1 + ‖z‖) ^ n) →
      ∃ P : Polynomial ℂ, ∀ z : ℂ, H z = P.eval z := by
  intro n
  induction n with
  | zero =>
    intro H hH ⟨C, _, hbound⟩
    have hbd : Bornology.IsBounded (Set.range H) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨C, ?_⟩
      rintro w ⟨z, rfl⟩
      simpa using hbound z
    refine ⟨Polynomial.C (H 0), fun z => ?_⟩
    simpa using hH.apply_eq_apply_of_bounded hbd z 0
  | succ n ih =>
    intro H hH ⟨C, hC, hbound⟩
    let H' : ℂ → ℂ := dslope H 0
    have hH' : Differentiable ℂ H' := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hH.differentiableOn
    have hcont : ContinuousOn H' (Metric.closedBall (0 : ℂ) 1) := hH'.continuous.continuousOn
    obtain ⟨B, hB⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn hcont
    let C' : ℝ := max (max B 0) (2 * C + ‖H 0‖)
    have hC' : 0 ≤ C' := le_trans (le_max_right _ _) (le_max_left _ _)
    have hbound' : ∀ z : ℂ, ‖H' z‖ ≤ C' * (1 + ‖z‖) ^ n := by
      intro z
      by_cases hz : ‖z‖ ≤ 1
      · have hzmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have h1 : ‖H' z‖ ≤ B := hB z hzmem
        have h2 : B ≤ C' := le_trans (le_max_left _ _) (le_max_left _ _)
        have hpow : 1 ≤ (1 + ‖z‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg z])
        calc ‖H' z‖ ≤ C' := h1.trans h2
          _ = C' * 1 := (mul_one C').symm
          _ ≤ C' * (1 + ‖z‖) ^ n := mul_le_mul_of_nonneg_left hpow hC'
      · have hz1 : 1 < ‖z‖ := lt_of_not_ge hz
        have hz0 : z ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hz1
          linarith
        have hslope : H' z = (H z - H 0) / z := by
          simp [H', dslope_of_ne _ hz0, slope_def_field]
        have hzpos : 0 < ‖z‖ := lt_trans zero_lt_one hz1
        have hnum : ‖H z - H 0‖ ≤ C * (1 + ‖z‖) ^ (n + 1) + ‖H 0‖ := by
          calc ‖H z - H 0‖ ≤ ‖H z‖ + ‖H 0‖ := norm_sub_le _ _
            _ ≤ C * (1 + ‖z‖) ^ (n + 1) + ‖H 0‖ := add_le_add_left (hbound z) _
        have hdiv : ‖H' z‖ ≤ (C * (1 + ‖z‖) ^ (n + 1) + ‖H 0‖) / ‖z‖ := by
          rw [hslope, norm_div]
          exact div_le_div_of_nonneg_right hnum hzpos.le
        have h1z : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
        have hpow_ge : 1 ≤ (1 + ‖z‖) ^ n := one_le_pow₀ (by linarith)
        have hsplit : (C * (1 + ‖z‖) ^ (n + 1) + ‖H 0‖) / ‖z‖ ≤ (2 * C + ‖H 0‖) * (1 + ‖z‖) ^ n := by
          rw [div_le_iff₀ hzpos]
          have ha : C * (1 + ‖z‖) ^ (n + 1) ≤ 2 * C * (1 + ‖z‖) ^ n * ‖z‖ := by
            rw [pow_succ]
            calc C * ((1 + ‖z‖) ^ n * (1 + ‖z‖))
                ≤ C * ((1 + ‖z‖) ^ n * (2 * ‖z‖)) := by
                  gcongr
              _ = 2 * C * (1 + ‖z‖) ^ n * ‖z‖ := by ring
          have hb : ‖H 0‖ ≤ ‖H 0‖ * (1 + ‖z‖) ^ n * ‖z‖ := by
            calc ‖H 0‖ = ‖H 0‖ * 1 * 1 := by ring
              _ ≤ ‖H 0‖ * (1 + ‖z‖) ^ n * ‖z‖ := by gcongr
          linarith
        calc ‖H' z‖ ≤ (2 * C + ‖H 0‖) * (1 + ‖z‖) ^ n := hdiv.trans hsplit
          _ ≤ C' * (1 + ‖z‖) ^ n := by
            gcongr
            exact le_max_right _ _
    obtain ⟨Q, hQ⟩ := ih H' hH' ⟨C', hC', hbound'⟩
    refine ⟨Polynomial.C (H 0) + Polynomial.X * Q, fun z => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    by_cases hz : z = 0
    · subst hz
      simp
    · have hslope : z * H' z = H z - H 0 := by
        simp [H', dslope_of_ne _ hz, slope_def_field, mul_div_cancel₀ _ hz]
      rw [← hQ z, hslope]
      ring

/-- A 2-periodic entire function with polynomial growth is constant. -/
lemma periodic_entire_eq_const (H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (hper : ∀ z : ℂ, H (z + 2) = H z)
    (hbound : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ z : ℂ, ‖H z‖ ≤ C * (1 + ‖z‖) ^ M) :
    ∀ z : ℂ, H z = H 0 := by
  obtain ⟨C, M, hC, hbd⟩ := hbound
  obtain ⟨P, hP⟩ := entire_poly_of_bound M H hH ⟨C, hC, hbd⟩
  let R : Polynomial ℂ := P - Polynomial.C (H 0)
  have hper_nat : ∀ k : ℕ, H (2 * (k : ℂ)) = H 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : (2 * ((k + 1 : ℕ) : ℂ)) = 2 * (k : ℂ) + 2 := by push_cast; ring
      rw [this, hper, ih]
  have hR_zero : R = 0 := by
    by_contra hne
    let S : Finset ℂ := (Finset.range (R.natDegree + 1)).image (fun k : ℕ => 2 * (k : ℂ))
    have hsub : S ⊆ R.roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      simp [R, ← hP, hper_nat k]
    have hinj : Function.Injective (fun k : ℕ => (2 : ℂ) * (k : ℂ)) := by
      intro a b hab
      have h1 : (a : ℂ) = b := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hab
      exact_mod_cast h1
    have hcard_S : S.card = R.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcard_roots : R.roots.toFinset.card ≤ R.natDegree :=
      (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
    have hle : R.natDegree + 1 ≤ R.natDegree := by
      rw [← hcard_S]
      exact (Finset.card_le_card hsub).trans hcard_roots
    omega
  intro z
  have hRz : R.eval z = 0 := by simp [hR_zero]
  simp only [R, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hRz
  rw [hP z, hRz]

/-- Periodize a function on the strip `{|Re z| < 3/2}` across `ℂ` by shifting by `2 * ⌊(Re z + 1)/2⌋`. -/
def periodize (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  H (z - 2 * ((⌊(z.re + 1) / 2⌋ : ℤ) : ℂ))

lemma periodize_add_two (H : ℂ → ℂ) (z : ℂ) : periodize H (z + 2) = periodize H z := by
  unfold periodize
  have hre : ((z + 2).re + 1) / 2 = (z.re + 1) / 2 + 1 := by simp; ring
  rw [hre, Int.floor_add_one]
  congr 1
  push_cast
  ring

lemma strip_periodic_eq_zero (H : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ H strip)
    (hper : ∀ z : ℂ, -(3 : ℝ) / 2 < z.re → z.re < -(1 : ℝ) / 2 → H (z + 2) = H z)
    (hbound : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖H z‖ ≤ C * (1 + |z.im|) ^ M)
    (h0 : H 0 = 0) :
    ∀ z ∈ strip, H z = 0 := by
  let G := periodize H
  have hG_per : ∀ z : ℂ, G (z + 2) = G z := periodize_add_two H
  have hG_diff : Differentiable ℂ G := by
    intro z₀
    set m₀ : ℤ := ⌊(z₀.re + 1) / 2⌋
    have hm₀_le : (m₀ : ℝ) ≤ (z₀.re + 1) / 2 := Int.floor_le _
    have hlt_m₀ : (z₀.re + 1) / 2 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hre_ge : -1 ≤ z₀.re - 2 * (m₀ : ℝ) := by linarith
    have hre_lt : z₀.re - 2 * (m₀ : ℝ) < 1 := by linarith
    by_cases hgt : -1 < z₀.re - 2 * (m₀ : ℝ)
    · -- Interior of `[-1, 1)`: `G` agrees with `w ↦ H (w - 2 * m₀)` near `z₀`.
      let δ : ℝ := min (z₀.re - 2 * (m₀ : ℝ) + 1) (1 - (z₀.re - 2 * (m₀ : ℝ)))
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hev : G =ᶠ[𝓝 z₀] fun w => H (w - 2 * (m₀ : ℂ)) := by
        filter_upwards [Metric.ball_mem_nhds z₀ hδ] with w hw
        have hre_w : |w.re - z₀.re| < δ := by
          have := Complex.abs_re_le_norm (w - z₀)
          rw [Complex.sub_re] at this
          exact lt_of_le_of_lt this (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)
        have h1 : -1 ≤ w.re - 2 * (m₀ : ℝ) := by
          have := (abs_lt.mp hre_w).1
          linarith [min_le_left (z₀.re - 2 * (m₀ : ℝ) + 1) (1 - (z₀.re - 2 * (m₀ : ℝ)))]
        have h2 : w.re - 2 * (m₀ : ℝ) < 1 := by
          have := (abs_lt.mp hre_w).2
          linarith [min_le_right (z₀.re - 2 * (m₀ : ℝ) + 1) (1 - (z₀.re - 2 * (m₀ : ℝ)))]
        have hfl : ⌊(w.re + 1) / 2⌋ = m₀ := by
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        simp [G, periodize, hfl]
      have hd : DifferentiableAt ℂ (fun w => H (w - 2 * (m₀ : ℂ))) z₀ := by
        refine (hdiff.differentiableAt (isOpen_strip.mem_nhds ?_)).comp z₀
          (differentiableAt_id.sub (differentiableAt_const _))
        rw [mem_strip_iff, Complex.sub_re]
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
          Complex.intCast_im, mul_zero, sub_zero]
        rw [abs_lt]
        constructor <;> linarith
      exact hd.congr_of_eventuallyEq hev
    · -- Boundary `z₀.re - 2 * m₀ = -1`: use `H (z + 2) = H z` on `(-3/2, -1/2)`.
      have heq : z₀.re - 2 * (m₀ : ℝ) = -1 := le_antisymm (not_lt.mp hgt) hre_ge
      have hev : G =ᶠ[𝓝 z₀] fun w => H (w - 2 * (m₀ : ℂ)) := by
        filter_upwards [Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
        have hre_w : |w.re - z₀.re| < 1 / 4 := by
          have := Complex.abs_re_le_norm (w - z₀)
          rw [Complex.sub_re] at this
          exact lt_of_le_of_lt this (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)
        have hlow : -(5 : ℝ) / 4 < w.re - 2 * (m₀ : ℝ) := by linarith [(abs_lt.mp hre_w).1]
        have hhigh : w.re - 2 * (m₀ : ℝ) < -(3 : ℝ) / 4 := by linarith [(abs_lt.mp hre_w).2]
        by_cases hw_ge : -1 ≤ w.re - 2 * (m₀ : ℝ)
        · have hfl : ⌊(w.re + 1) / 2⌋ = m₀ := by
            rw [Int.floor_eq_iff]
            constructor <;> linarith
          simp [G, periodize, hfl]
        · have hfl : ⌊(w.re + 1) / 2⌋ = m₀ - 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          have hre_shift : -(3 : ℝ) / 2 < (w - 2 * (m₀ : ℂ)).re ∧ (w - 2 * (m₀ : ℂ)).re < -(1 : ℝ) / 2 := by
            rw [Complex.sub_re]
            simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
              Complex.intCast_im, mul_zero, sub_zero]
            constructor <;> linarith
          have hper_w := hper (w - 2 * (m₀ : ℂ)) hre_shift.1 hre_shift.2
          have harg : w - 2 * ((m₀ - 1 : ℤ) : ℂ) = (w - 2 * (m₀ : ℂ)) + 2 := by
            push_cast
            ring
          simp only [G, periodize, hfl, harg, hper_w]
      have hd : DifferentiableAt ℂ (fun w => H (w - 2 * (m₀ : ℂ))) z₀ := by
        refine (hdiff.differentiableAt (isOpen_strip.mem_nhds ?_)).comp z₀
          (differentiableAt_id.sub (differentiableAt_const _))
        rw [mem_strip_iff, Complex.sub_re]
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
          Complex.intCast_im, mul_zero, sub_zero, heq]
        norm_num
      exact hd.congr_of_eventuallyEq hev
  obtain ⟨C, M, hC, hbd⟩ := hbound
  have hG_bd : ∀ z : ℂ, ‖G z‖ ≤ C * (1 + ‖z‖) ^ M := by
    intro z
    set m : ℤ := ⌊(z.re + 1) / 2⌋
    have hm1 : (m : ℝ) ≤ (z.re + 1) / 2 := Int.floor_le _
    have hm2 : (z.re + 1) / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hre : |(z - 2 * (m : ℂ)).re| ≤ 1 := by
      rw [Complex.sub_re]
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
        Complex.intCast_im, mul_zero, sub_zero]
      rw [abs_le]
      constructor <;> linarith
    have him : (z - 2 * (m : ℂ)).im = z.im := by
      rw [Complex.sub_im]
      simp
    have h1 : ‖G z‖ ≤ C * (1 + |z.im|) ^ M := by
      simpa [G, periodize, him] using hbd (z - 2 * (m : ℂ)) hre
    have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    calc ‖G z‖ ≤ C * (1 + |z.im|) ^ M := h1
      _ ≤ C * (1 + ‖z‖) ^ M := by gcongr
  have hG_const : ∀ z : ℂ, G z = G 0 :=
    periodic_entire_eq_const G hG_diff hG_per ⟨C, M, hC, hG_bd⟩
  have hG0 : G 0 = 0 := by
    have hfl0 : ⌊((0 : ℂ).re + 1) / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
    have harg0 : (0 : ℂ) - 2 * ((⌊((0 : ℂ).re + 1) / 2⌋ : ℤ) : ℂ) = 0 := by
      rw [hfl0]
      simp
    change H ((0 : ℂ) - 2 * ((⌊((0 : ℂ).re + 1) / 2⌋ : ℤ) : ℂ)) = 0
    rw [harg0]
    exact h0
  have hG_eq : ∀ z ∈ strip, G z = H z := by
    intro z hz
    rw [mem_strip_iff, abs_lt] at hz
    by_cases h1 : z.re < -1
    · have hfl : ⌊(z.re + 1) / 2⌋ = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have harg : z - 2 * ((-1 : ℤ) : ℂ) = z + 2 := by push_cast; ring
      simp only [G, periodize, hfl, harg]
      exact hper z (by linarith) (by linarith)
    · by_cases h2 : z.re < 1
      · have hfl : ⌊(z.re + 1) / 2⌋ = 0 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        simp [G, periodize, hfl]
      · have hfl : ⌊(z.re + 1) / 2⌋ = 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have harg : z - 2 * ((1 : ℤ) : ℂ) = z - 2 := by push_cast; ring
        simp only [G, periodize, hfl, harg]
        have hper_z := hper (z - 2) (by simp; linarith) (by simp; linarith)
        have hadd : z - 2 + 2 = z := by ring
        rw [hadd] at hper_z
        exact hper_z.symm
  intro z hz
  rw [← hG_eq z hz, hG_const z, hG0]

/-- Two continuous functions on an open set `s` that agree whenever `z.im ≠ 0` agree on all of `s`. -/
lemma eq_on_of_im_ne_zero (g₁ g₂ : ℂ → ℂ) {s : Set ℂ} (hs : IsOpen s)
    (hc₁ : ContinuousOn g₁ s) (hc₂ : ContinuousOn g₂ s)
    (heq : ∀ z ∈ s, z.im ≠ 0 → g₁ z = g₂ z) :
    ∀ z ∈ s, g₁ z = g₂ z := by
  intro z hz
  by_cases hzim : z.im ≠ 0
  · exact heq z hz hzim
  · push Not at hzim
    let seq : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have htend : Tendsto seq atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
      simpa [seq] using tendsto_const_nhds.add h1
    have hev_mem : ∀ᶠ n in atTop, seq n ∈ s := htend.eventually (hs.mem_nhds hz)
    have him_ne : ∀ n : ℕ, (seq n).im ≠ 0 := by
      intro n
      have him : (seq n).im = 1 / ((n : ℝ) + 1) := by
        simp only [seq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, hzim, zero_add]
      rw [him]
      positivity
    have hev_eq : ∀ᶠ n in atTop, g₁ (seq n) = g₂ (seq n) := by
      filter_upwards [hev_mem] with n hn
      exact heq (seq n) hn (him_ne n)
    have ht1 : Tendsto (fun n => g₁ (seq n)) atTop (𝓝 (g₁ z)) :=
      (hc₁.continuousAt (hs.mem_nhds hz)).tendsto.comp htend
    have ht2 : Tendsto (fun n => g₂ (seq n)) atTop (𝓝 (g₂ z)) :=
      (hc₂.continuousAt (hs.mem_nhds hz)).tendsto.comp htend
    exact tendsto_nhds_unique ht1 (ht2.congr' (hev_eq.mono fun _ h => h.symm))

/-! ## The regularized cotangent -/

/-- The removable-singularity quotient `sin(π z / 2) / z` extended to `π / 2` at `z = 0`. -/
def sinSlope (z : ℂ) : ℂ :=
  dslope (fun w => Complex.sin ((Real.pi : ℂ) * w / 2)) 0 z

/-- The holomorphic continuation of `2 z cot(π z / 2)` on the strip `|Re z| < 3/2`. -/
def zcot (z : ℂ) : ℂ :=
  2 * Complex.cos ((Real.pi : ℂ) * z / 2) / sinSlope z

lemma differentiable_sinSlope : Differentiable ℂ sinSlope := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_dslope Filter.univ_mem).2 ?_
  intro z _
  exact ((Complex.differentiable_sin.comp
    ((differentiable_id.const_mul _).div_const 2))).differentiableAt.differentiableWithinAt

lemma sinSlope_zero : sinSlope 0 = (Real.pi : ℂ) / 2 := by
  unfold sinSlope
  rw [dslope_same]
  have hd : HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w / 2))
      (Complex.cos ((Real.pi : ℂ) * 0 / 2) * ((Real.pi : ℂ) / 2)) 0 := by
    have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2
    exact (Complex.hasDerivAt_sin _).comp 0 hlin
  simpa using hd.deriv

lemma sinSlope_of_ne {z : ℂ} (hz : z ≠ 0) :
    sinSlope z = Complex.sin ((Real.pi : ℂ) * z / 2) / z := by
  simp [sinSlope, dslope_of_ne _ hz, slope_def_field]

lemma sin_pi_half_mul_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : z ∈ strip) :
    Complex.sin ((Real.pi : ℂ) * z / 2) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz_eq : z = 2 * (k : ℂ) := by
    have h1 : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (2 * (k : ℂ)) := by
      linear_combination 2 * hk
    exact mul_left_cancel₀ hpi h1
  have hre : z.re = 2 * (k : ℝ) := by
    rw [hz_eq]
    simp
  rw [mem_strip_iff, hre, abs_lt] at hz
  have hk0 : k = 0 := by
    have hlt : -(3 : ℝ) / 4 < (k : ℝ) := by linarith
    have hgt : (k : ℝ) < (3 : ℝ) / 4 := by linarith
    have hk_gt : -1 < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
    have hk_lt : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  apply hz0
  rw [hz_eq, hk0]
  simp

lemma sinSlope_ne_zero {z : ℂ} (hz : z ∈ strip) : sinSlope z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [sinSlope_zero]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  · rw [sinSlope_of_ne hz0]
    exact div_ne_zero (sin_pi_half_mul_ne_zero hz0 hz) hz0

lemma differentiableOn_zcot : DifferentiableOn ℂ zcot strip := by
  refine DifferentiableOn.div ?_ differentiable_sinSlope.differentiableOn
    (fun z hz => sinSlope_ne_zero hz)
  exact ((Complex.differentiable_cos.comp
    ((differentiable_id.const_mul _).div_const 2)).const_mul 2).differentiableOn

@[simp] lemma zcot_zero : zcot 0 = 4 / (Real.pi : ℂ) := by
  unfold zcot
  rw [sinSlope_zero]
  simp only [mul_zero, zero_div, Complex.cos_zero, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

@[simp] lemma zcot_one_half : zcot (1 / 2 : ℂ) = 1 := by
  have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  unfold zcot
  rw [sinSlope_of_ne hne]
  have harg : (Real.pi : ℂ) * (1 / 2 : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  field_simp

@[simp] lemma zcot_neg (z : ℂ) : zcot (-z) = zcot z := by
  by_cases hz : z = 0
  · subst hz; simp
  · unfold zcot
    rw [sinSlope_of_ne (neg_ne_zero.mpr hz), sinSlope_of_ne hz]
    have h1 : (Real.pi : ℂ) * (-z) / 2 = -((Real.pi : ℂ) * z / 2) := by ring
    rw [h1, Complex.cos_neg, Complex.sin_neg]
    field_simp [hz]

@[simp] lemma zcot_neg_one_half : zcot (-(1 / 2 : ℂ)) = 1 := by
  rw [zcot_neg, zcot_one_half]

@[simp] lemma zcot_one : zcot 1 = 0 := by
  have hne : (1 : ℂ) ≠ 0 := one_ne_zero
  unfold zcot
  rw [sinSlope_of_ne hne]
  have harg : (Real.pi : ℂ) * 1 / 2 = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_cos, Real.cos_pi_div_two]
  simp

@[simp] lemma zcot_neg_one : zcot (-1) = 0 := by
  rw [zcot_neg, zcot_one]

lemma zcot_eq_two_mul_cot {z : ℂ} (hz : z ≠ 0) :
    zcot z = 2 * z * (Complex.cos ((Real.pi : ℂ) * z / 2) / Complex.sin ((Real.pi : ℂ) * z / 2)) := by
  unfold zcot
  rw [sinSlope_of_ne hz]
  field_simp [hz]

lemma zcot_shift {z : ℂ} (hz0 : z ≠ 0) (hz2 : z + 2 ≠ 0) :
    zcot (z + 2) / (z + 2) = zcot z / z := by
  rw [zcot_eq_two_mul_cot hz0, zcot_eq_two_mul_cot hz2]
  have harg : (Real.pi : ℂ) * (z + 2) / 2 = (Real.pi : ℂ) * z / 2 + Real.pi := by ring
  rw [harg, Complex.cos_add_pi, Complex.sin_add_pi]
  field_simp [hz0, hz2]

lemma ne_zero_of_im_ne_zero {z : ℂ} (him : z.im ≠ 0) : z ≠ 0 := by
  intro h
  apply him
  rw [h, Complex.zero_im]

/-- On `{|z.im| ≥ 1}`, `‖cot (π z / 2)‖ ≤ 2` and hence `‖zcot z‖ ≤ 4 * ‖z‖`. -/
lemma norm_cot_le_two {z : ℂ} (him : 1 ≤ |z.im|) :
    ‖Complex.cos ((Real.pi : ℂ) * z / 2) / Complex.sin ((Real.pi : ℂ) * z / 2)‖ ≤ 2 := by
  set w : ℂ := (Real.pi : ℂ) * z / 2
  have hwim : Real.pi / 2 ≤ |w.im| := by
    have him_eq : w.im = (Real.pi / 2) * z.im := by
      simp [w, Complex.mul_im]
      ring
    rw [him_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    nlinarith [Real.pi_pos]
  have hexp_gt : (2 : ℝ) < Real.exp (Real.pi / 2) := by
    have h1 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact lt_of_le_of_lt h2 (Real.exp_lt_exp.mpr h1)
  have hcos : Complex.cos w = (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [Complex.cos]; ring
  have hsin : Complex.sin w = (Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin]; ring
  -- Use `‖exp (w * I)‖ = exp (-w.im)` and `‖exp (-w * I)‖ = exp (w.im)`.
  have hn1 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hn2 : ‖Complex.exp (-(w * Complex.I))‖ = Real.exp w.im := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hcos, hsin]
  have hratio_eq :
      ((Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2) /
        ((Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)) * Complex.I / 2) =
      (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) /
        ((Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)) * Complex.I) := by
    field_simp
  rw [hratio_eq, norm_div, norm_mul, Complex.norm_I, mul_one]
  have hnum : ‖Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))‖ ≤
      Real.exp (-w.im) + Real.exp w.im := by
    calc ‖Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))‖
        ≤ ‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖ := norm_add_le _ _
      _ = Real.exp (-w.im) + Real.exp w.im := by rw [hn1, hn2]
  have hden : |Real.exp w.im - Real.exp (-w.im)| ≤
      ‖Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)‖ := by
    rw [← hn2, ← hn1]
    exact abs_norm_sub_norm_le _ _
  have hpos_diff : (0 : ℝ) < |Real.exp w.im - Real.exp (-w.im)| := by
    rcases le_or_gt 0 w.im with hw | hw
    · have hw1 : Real.pi / 2 ≤ w.im := by rwa [abs_of_nonneg hw] at hwim
      have hexp : Real.exp (-w.im) < Real.exp w.im := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
      exact abs_pos.mpr (sub_ne_zero.mpr hexp.ne')
    · have hw1 : Real.pi / 2 ≤ -w.im := by rwa [abs_of_neg hw] at hwim
      have hexp : Real.exp w.im < Real.exp (-w.im) := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
      exact abs_pos.mpr (sub_ne_zero.mpr hexp.ne)
  have hbound_ratio : (Real.exp (-w.im) + Real.exp w.im) / |Real.exp w.im - Real.exp (-w.im)| ≤ 2 := by
    rw [div_le_iff₀ hpos_diff]
    rcases le_or_gt 0 w.im with hw | hw
    · have hw1 : Real.pi / 2 ≤ w.im := by rwa [abs_of_nonneg hw] at hwim
      have hexp1 : Real.exp (-w.im) ≤ Real.exp w.im := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hexp1)]
      have hexp_ge : 3 * Real.exp (-w.im) < Real.exp w.im := by
        have hmul : (4 : ℝ) < Real.exp (2 * w.im) := by
          have : Real.pi ≤ 2 * w.im := by linarith
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ < Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2) :=
              mul_lt_mul' hexp_gt.le hexp_gt (by positivity) (by positivity)
            _ = Real.exp Real.pi := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (2 * w.im) := Real.exp_le_exp.mpr this
        have hpos : 0 < Real.exp (-w.im) := Real.exp_pos _
        have heq : Real.exp w.im = Real.exp (2 * w.im) * Real.exp (-w.im) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
      linarith
    · have hw1 : Real.pi / 2 ≤ -w.im := by rwa [abs_of_neg hw] at hwim
      have hexp1 : Real.exp w.im ≤ Real.exp (-w.im) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hexp1)]
      have hexp_ge : 3 * Real.exp w.im < Real.exp (-w.im) := by
        have hmul : (4 : ℝ) < Real.exp (-2 * w.im) := by
          have : Real.pi ≤ -2 * w.im := by linarith
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ < Real.exp (Real.pi / 2) * Real.exp (Real.pi / 2) :=
              mul_lt_mul' hexp_gt.le hexp_gt (by positivity) (by positivity)
            _ = Real.exp Real.pi := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-2 * w.im) := Real.exp_le_exp.mpr this
        have hpos : 0 < Real.exp w.im := Real.exp_pos _
        have heq : Real.exp (-w.im) = Real.exp (-2 * w.im) * Real.exp w.im := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith
      linarith
  calc ‖Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))‖ /
        ‖Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)‖
      ≤ (Real.exp (-w.im) + Real.exp w.im) / |Real.exp w.im - Real.exp (-w.im)| :=
        div_le_div₀ (by positivity) hnum hpos_diff hden
    _ ≤ 2 := hbound_ratio

lemma norm_zcot_le_four_mul_norm {z : ℂ} (him : 1 ≤ |z.im|) : ‖zcot z‖ ≤ 4 * ‖z‖ := by
  have hz0 : z ≠ 0 := ne_zero_of_im_ne_zero (by intro h; rw [h, abs_zero] at him; linarith)
  rw [zcot_eq_two_mul_cot hz0, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hle := norm_cot_le_two him
  calc 2 * ‖z‖ * ‖Complex.cos ((Real.pi : ℂ) * z / 2) / Complex.sin ((Real.pi : ℂ) * z / 2)‖
      ≤ 2 * ‖z‖ * 2 := by gcongr
    _ = 4 * ‖z‖ := by ring

/-! ## Hypergeometric series on the strip -/

/-- The central binomial ratio `(1/2)_k / k! = C(2k, k) / 4^k`. -/
def centralRatio (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, ((j : ℂ) + 1 / 2) / ((j : ℂ) + 1)

/-- The `j`-th multiplicative factor in the parameterized series `W k z`. -/
def fac (j : ℕ) (z : ℂ) : ℂ :=
  (((j : ℂ) + 1 / 2) ^ 2 - z ^ 2) / ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)

/-- The `k`-th Pochhammer factor `W k z`. -/
def W (k : ℕ) (z : ℂ) : ℂ :=
  centralRatio k * ∏ j ∈ Finset.range k, fac j z

/-- The zeroth-order hypergeometric series `S0 z = ∑' k, (6k + 1) W k z`. -/
def S0 (z : ℂ) : ℂ :=
  ∑' k : ℕ, (6 * (k : ℂ) + 1) * W k z

/-- Pole-free form of `W k z * M k z`. -/
def WM (k : ℕ) (z : ℂ) : ℂ :=
  centralRatio k * ∑ j ∈ Finset.range k,
    (1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
        ∏ i ∈ (Finset.range k).erase j, fac i z +
     1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
        ∏ i ∈ Finset.range k, fac i z)

/-- The harmonic-perturbed series `f_tilde z = ∑' k, (6k + 1) WM k z`. -/
def f_tilde (z : ℂ) : ℂ :=
  ∑' k : ℕ, (6 * (k : ℂ) + 1) * WM k z

/-- The logarithmic-derivative sum `M k z` (defined away from `±(j + 1/2)` and `±(2j + 2)`). -/
def Msum (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k,
    (1 / (((j : ℂ) + 1 / 2) * (((j : ℂ) + 1 / 2) ^ 2 - z ^ 2)) +
     1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)))

/-- `L k z = -z^2 * Msum k z`. -/
def Lsum (k : ℕ) (z : ℂ) : ℂ := -z ^ 2 * Msum k z

@[simp] lemma W_zero (z : ℂ) : W 0 z = 1 := by simp [W, centralRatio]
@[simp] lemma WM_zero (z : ℂ) : WM 0 z = 0 := by simp [WM]
@[simp] lemma Msum_zero (z : ℂ) : Msum 0 z = 0 := by simp [Msum]
@[simp] lemma Lsum_zero (z : ℂ) : Lsum 0 z = 0 := by simp [Lsum]

lemma W_succ (k : ℕ) (z : ℂ) :
    W (k + 1) z = (((k : ℂ) + 1 / 2) / ((k : ℂ) + 1)) * fac k z * W k z := by
  simp only [W, centralRatio, Finset.prod_range_succ]
  ring

lemma W_neg (k : ℕ) (z : ℂ) : W k (-z) = W k z := by
  simp [W, fac]

lemma WM_neg (k : ℕ) (z : ℂ) : WM k (-z) = WM k z := by
  simp [WM, fac]

lemma S0_neg (z : ℂ) : S0 (-z) = S0 z := by
  simp [S0, W_neg]

lemma f_tilde_neg (z : ℂ) : f_tilde (-z) = f_tilde z := by
  simp [f_tilde, WM_neg]

lemma norm_centralRatio_le_one (k : ℕ) : ‖centralRatio k‖ ≤ 1 := by
  induction k with
  | zero => simp [centralRatio]
  | succ k ih =>
    rw [centralRatio, Finset.prod_range_succ, norm_mul]
    have hstep : ‖((k : ℂ) + 1 / 2) / ((k : ℂ) + 1)‖ ≤ 1 := by
      have h1 : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_div, h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      linarith
    exact mul_le_one₀ ih (norm_nonneg _) hstep

lemma norm_sub_sq_ge_of_re {c : ℝ} {z : ℂ} (_hc : |z.re| < c) :
    c ^ 2 - z.re ^ 2 ≤ ‖(c : ℂ) ^ 2 - z ^ 2‖ := by
  have hre : ((c : ℂ) ^ 2 - z ^ 2).re = c ^ 2 - z.re ^ 2 + z.im ^ 2 := by
    simp [sq, Complex.mul_re]
    ring
  have hpos : c ^ 2 - z.re ^ 2 ≤ ((c : ℂ) ^ 2 - z ^ 2).re := by
    rw [hre]
    linarith [sq_nonneg z.im]
  exact hpos.trans (Complex.re_le_norm _)

lemma den_ne_zero_of_im_ne_zero (c : ℝ) {z : ℂ} (_hc : 0 < c) (him : z.im ≠ 0) :
    (c : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  intro h
  have hsq : z ^ 2 = (c : ℂ) ^ 2 := sub_eq_zero.mp h |>.symm
  have h2im : (z ^ 2).im = 0 := by
    rw [hsq]
    simp [sq]
  have him_prod : 2 * z.re * z.im = 0 := by
    have : (z ^ 2).im = 2 * z.re * z.im := by simp [sq, Complex.mul_im]; ring
    linarith
  rcases mul_eq_zero.mp him_prod with hre | him0
  · have hzre : z.re = 0 := by linarith
    have h2re : (z ^ 2).re = -z.im ^ 2 := by simp [sq, Complex.mul_re, hzre]
    have hcre : ((c : ℂ) ^ 2).re = c ^ 2 := by simp [sq]
    have hneg : -z.im ^ 2 = c ^ 2 := by rw [← h2re, hsq, hcre]
    nlinarith [sq_pos_of_ne_zero him]
  · exact him him0

lemma norm_fac_den_ge_of_strip (j : ℕ) {z : ℂ} (hz : z ∈ strip) :
    (7 : ℝ) / 4 ≤ ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by
  have hre : |z.re| < (3 : ℝ) / 2 := hz
  have hcast : (2 * (j : ℂ) + 2) = (((2 * (j : ℝ) + 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hcast]
  have h1 := norm_sub_sq_ge_of_re (c := 2 * (j : ℝ) + 2) (z := z) (by linarith)
  have h2 : (7 : ℝ) / 4 ≤ (2 * (j : ℝ) + 2) ^ 2 - z.re ^ 2 := by
    have hzr : z.re ^ 2 < 9 / 4 := by nlinarith [abs_lt.mp hre]
    have hj : (4 : ℝ) ≤ (2 * (j : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    linarith
  exact h2.trans h1

lemma fac_den_ne_zero_of_strip (j : ℕ) {z : ℂ} (hz : z ∈ strip) :
    (2 * (j : ℂ) + 2) ^ 2 - z ^ 2 ≠ 0 := by
  intro h
  have hge := norm_fac_den_ge_of_strip j hz
  rw [h, norm_zero] at hge
  linarith

lemma norm_fac_le_one (j : ℕ) {z : ℂ} (hz : |z.re| ≤ 1) : ‖fac j z‖ ≤ 1 := by
  have hz_strip : z ∈ strip := by
    rw [mem_strip_iff]
    linarith
  have hden0 : (2 * (j : ℂ) + 2) ^ 2 - z ^ 2 ≠ 0 := fac_den_ne_zero_of_strip j hz_strip
  rw [fac, norm_div, div_le_one (norm_pos_iff.mpr hden0)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  set a : ℝ := (j : ℝ) + 1 / 2
  set b : ℝ := 2 * (j : ℝ) + 2
  have ha : ((j : ℂ) + 1 / 2) ^ 2 - z ^ 2 = ((a ^ 2 - z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) +
      ((-2 * z.re * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, sq, Complex.mul_re, Complex.mul_im] <;> ring
  have hb : (2 * (j : ℂ) + 2) ^ 2 - z ^ 2 = ((b ^ 2 - z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) +
      ((-2 * z.re * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [b, sq, Complex.mul_re, Complex.mul_im] <;> ring
  rw [ha, hb, Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  have hre2 : z.re ^ 2 ≤ 1 := by nlinarith [abs_le.mp hz]
  have ha_ge : (1 : ℝ) / 4 ≤ a ^ 2 := by
    have : (1 : ℝ) / 2 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have hb_gt : a < b := by dsimp [a, b]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha_pos : 0 ≤ a := by dsimp [a]; positivity
  have hb_ge : (2 : ℝ) ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsum : 0 ≤ b ^ 2 + a ^ 2 + 2 * z.im ^ 2 - 2 * z.re ^ 2 := by
    nlinarith [sq_nonneg z.im]
  have hdiff : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  nlinarith

lemma norm_fac_le_half {j : ℕ} {z : ℂ} (hzre : |z.re| ≤ 3 / 2) (hj : 2 * |z.im| + 2 ≤ (j : ℝ)) :
    ‖fac j z‖ ≤ 1 / 2 := by
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by linarith [abs_nonneg z.im]
  have hzim : z.im ^ 2 ≤ ((j : ℝ) / 2) ^ 2 := by
    have h1 : |z.im| ≤ (j : ℝ) / 2 := by linarith
    nlinarith [abs_nonneg z.im, sq_abs z.im]
  have hzre2 : z.re ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.mp hzre]
  have hnum : ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ ≤ ((j : ℝ) + 1 / 2) ^ 2 + 9 / 4 + ((j : ℝ) / 2) ^ 2 := by
    have h1 : ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ ≤ ‖((j : ℂ) + 1 / 2) ^ 2‖ + ‖z ^ 2‖ := norm_sub_le _ _
    have h2 : ‖((j : ℂ) + 1 / 2) ^ 2‖ = ((j : ℝ) + 1 / 2) ^ 2 := by
      have hc : ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_pow, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
      rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    linarith
  have hden_ge : (2 * (j : ℝ) + 2) ^ 2 - 9 / 4 ≤ ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by
    have hcast : (2 * (j : ℂ) + 2) = (((2 * (j : ℝ) + 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast]
    have hre_part : (2 * (j : ℝ) + 2) ^ 2 - z.re ^ 2 ≤
        ((((2 * (j : ℝ) + 2 : ℝ) : ℂ)) ^ 2 - z ^ 2).re := by
      simp [sq, Complex.mul_re]
      nlinarith [sq_nonneg z.im]
    exact (by linarith : (2 * (j : ℝ) + 2) ^ 2 - 9 / 4 ≤ (2 * (j : ℝ) + 2) ^ 2 - z.re ^ 2).trans
      (hre_part.trans (Complex.re_le_norm _))
  have hden_pos : 0 < ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by
    have : 0 < (2 * (j : ℝ) + 2) ^ 2 - 9 / 4 := by nlinarith
    linarith
  rw [fac, norm_div, div_le_iff₀ hden_pos]
  nlinarith

/-- Uniform tail bound for `W k z` and `WM k z` on `{|Re z| ≤ M < 3/2, |Im z| ≤ R}`. -/
lemma uniform_bound_W_WM {M R : ℝ} (hM : M < 3 / 2) (_hM0 : 0 ≤ M) (_hR0 : 0 ≤ R) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ (k : ℕ) (z : ℂ), |z.re| ≤ M → |z.im| ≤ R →
      ‖W k z‖ ≤ C * ((1 : ℝ) / 2) ^ k ∧ ‖WM k z‖ ≤ C * (k : ℝ) * ((1 : ℝ) / 2) ^ k := by
  let N : ℕ := Nat.ceil (2 * R + 2)
  let B : ℝ := max 1 (((N : ℝ) + 1) ^ 2 + 9 / 4 + R ^ 2)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hfac_all : ∀ (j : ℕ) (z : ℂ), j < N → |z.re| ≤ M → |z.im| ≤ R → ‖fac j z‖ ≤ B := by
    intro j z hj hzr hzi
    have hnum : ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ ≤ ((N : ℝ) + 1) ^ 2 + 9 / 4 + R ^ 2 := by
      have h1 : ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ ≤ ‖((j : ℂ) + 1 / 2) ^ 2‖ + ‖z ^ 2‖ := norm_sub_le _ _
      have h2 : ‖((j : ℂ) + 1 / 2) ^ 2‖ = ((j : ℝ) + 1 / 2) ^ 2 := by
        have hc : ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_pow, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
        rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hjN : (j : ℝ) + 1 / 2 ≤ (N : ℝ) + 1 := by
        have : (j : ℝ) ≤ N := Nat.cast_le.mpr hj.le
        linarith
      have hzr2 : z.re ^ 2 ≤ 9 / 4 := by
        have : |z.re| ≤ 3 / 2 := hzr.trans hM.le
        nlinarith [abs_le.mp this]
      have hzi2 : z.im ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hzi]
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) N]
    have hden : 1 ≤ ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by
      have hz_strip : z ∈ strip := lt_of_le_of_lt hzr hM
      linarith [norm_fac_den_ge_of_strip j hz_strip]
    rw [fac, norm_div]
    calc ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ / ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖
        ≤ ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden
      _ = ‖((j : ℂ) + 1 / 2) ^ 2 - z ^ 2‖ := div_one _
      _ ≤ B := hnum.trans (le_max_right _ _)
  have hfac_tail : ∀ (j : ℕ) (z : ℂ), N ≤ j → |z.re| ≤ M → |z.im| ≤ R → ‖fac j z‖ ≤ 1 / 2 := by
    intro j z hj hzr hzi
    apply norm_fac_le_half (hzr.trans hM.le)
    have hN : 2 * R + 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  let C₀ : ℝ := (2 * B) ^ N
  have hC₀ : 1 ≤ C₀ := one_le_pow₀ (by linarith)
  have hprod_bound : ∀ (S : Finset ℕ) (z : ℂ), |z.re| ≤ M → |z.im| ≤ R →
      ‖∏ i ∈ S, fac i z‖ ≤ C₀ * ((1 : ℝ) / 2) ^ S.card := by
    intro S z hzr hzi
    -- Split `S` into `i < N` and `N ≤ i`.
    let S₁ := S.filter (· < N)
    let S₂ := S.filter (N ≤ ·)
    have hpart : S = S₁ ∪ S₂ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      constructor
      · intro hi
        by_cases h : i < N
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, Nat.le_of_not_lt h⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp [S₁, S₂] at hi₁ hi₂
      omega
    rw [hpart, Finset.prod_union hdisj, Finset.card_union_of_disjoint hdisj, pow_add, norm_mul]
    have hp1 : ‖∏ i ∈ S₁, fac i z‖ ≤ B ^ S₁.card := by
      rw [norm_prod]
      calc ∏ i ∈ S₁, ‖fac i z‖ ≤ ∏ _i ∈ S₁, B := by
            apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            intro i hi
            exact hfac_all i z (Finset.mem_filter.mp hi).2 hzr hzi
        _ = B ^ S₁.card := Finset.prod_const _
    have hp2 : ‖∏ i ∈ S₂, fac i z‖ ≤ ((1 : ℝ) / 2) ^ S₂.card := by
      rw [norm_prod]
      calc ∏ i ∈ S₂, ‖fac i z‖ ≤ ∏ _i ∈ S₂, ((1 : ℝ) / 2) := by
            apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            intro i hi
            exact hfac_tail i z (Finset.mem_filter.mp hi).2 hzr hzi
        _ = ((1 : ℝ) / 2) ^ S₂.card := Finset.prod_const _
    have hS1_le : S₁.card ≤ N := by
      have hsub : S₁ ⊆ Finset.range N := fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      simpa using Finset.card_le_card hsub
    have hB_pow : B ^ S₁.card ≤ (2 * B) ^ N * ((1 : ℝ) / 2) ^ S₁.card := by
      have h2B : (2 * B) ^ S₁.card ≤ (2 * B) ^ N := pow_le_pow_right₀ (by linarith) hS1_le
      have heq : B ^ S₁.card = (2 * B) ^ S₁.card * ((1 : ℝ) / 2) ^ S₁.card := by
        rw [← mul_pow]; ring_nf
      rw [heq]
      gcongr
    calc ‖∏ i ∈ S₁, fac i z‖ * ‖∏ i ∈ S₂, fac i z‖
        ≤ B ^ S₁.card * ((1 : ℝ) / 2) ^ S₂.card := mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
      _ ≤ ((2 * B) ^ N * ((1 : ℝ) / 2) ^ S₁.card) * ((1 : ℝ) / 2) ^ S₂.card := by gcongr
      _ = C₀ * (((1 : ℝ) / 2) ^ S₁.card * ((1 : ℝ) / 2) ^ S₂.card) := by ring
  refine ⟨5 * C₀, by positivity, fun k z hzr hzi => ?_⟩
  constructor
  · rw [W, norm_mul]
    have hp := hprod_bound (Finset.range k) z hzr hzi
    rw [Finset.card_range] at hp
    calc ‖centralRatio k‖ * ‖∏ j ∈ Finset.range k, fac j z‖
        ≤ 1 * (C₀ * ((1 : ℝ) / 2) ^ k) := mul_le_mul (norm_centralRatio_le_one k) hp (norm_nonneg _) zero_le_one
      _ ≤ (5 * C₀) * ((1 : ℝ) / 2) ^ k := by
          have : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
          nlinarith
  · rw [WM, norm_mul]
    have hterm_bd : ∀ j ∈ Finset.range k,
        ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ (Finset.range k).erase j, fac i z +
         1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ Finset.range k, fac i z‖ ≤ 5 * C₀ * ((1 : ℝ) / 2) ^ k := by
      intro j hj
      have hz_strip : z ∈ strip := lt_of_le_of_lt hzr hM
      have hden_ge : 1 ≤ ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by
        linarith [norm_fac_den_ge_of_strip j hz_strip]
      have h12_ge : (1 : ℝ) / 2 ≤ ‖(j : ℂ) + 1 / 2‖ := by
        have hc : ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have h1_ge : (1 : ℝ) ≤ ‖(j : ℂ) + 1‖ := by
        have hc : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hc1 : ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ ≤ 2 := by
        rw [norm_div, norm_one, norm_mul]
        have hd : (1 : ℝ) / 2 ≤ ‖(j : ℂ) + 1 / 2‖ * ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hc2 : ‖1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ ≤ 1 / 2 := by
        rw [norm_div, norm_one, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hd : (2 : ℝ) ≤ 2 * ‖(j : ℂ) + 1‖ * ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hp_erase := hprod_bound ((Finset.range k).erase j) z hzr hzi
      cases k with
      | zero => simp at hj
      | succ k' =>
        have hcard_erase : ((Finset.range (k' + 1)).erase j).card = k' := by
          rw [Finset.card_erase_of_mem hj, Finset.card_range]
          omega
        rw [hcard_erase] at hp_erase
        have hp_full := hprod_bound (Finset.range (k' + 1)) z hzr hzi
        rw [Finset.card_range] at hp_full
        have hp_erase2 : ‖∏ i ∈ (Finset.range (k' + 1)).erase j, fac i z‖ ≤ 2 * C₀ * ((1 : ℝ) / 2) ^ (k' + 1) := by
          have : ((1 : ℝ) / 2) ^ k' = 2 * ((1 : ℝ) / 2) ^ (k' + 1) := by rw [pow_succ]; ring
          rw [this] at hp_erase
          linarith
        calc ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
                ∏ i ∈ (Finset.range (k' + 1)).erase j, fac i z +
             1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
                ∏ i ∈ Finset.range (k' + 1), fac i z‖
            ≤ ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ *
                ‖∏ i ∈ (Finset.range (k' + 1)).erase j, fac i z‖ +
              ‖1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ *
                ‖∏ i ∈ Finset.range (k' + 1), fac i z‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ 2 * (2 * C₀ * ((1 : ℝ) / 2) ^ (k' + 1)) +
              (1 / 2) * (C₀ * ((1 : ℝ) / 2) ^ (k' + 1)) := by
              gcongr
          _ ≤ 5 * C₀ * ((1 : ℝ) / 2) ^ (k' + 1) := by
              have : 0 ≤ C₀ * ((1 : ℝ) / 2) ^ (k' + 1) := by positivity
              linarith
    have hsum_bd : ‖∑ j ∈ Finset.range k,
        (1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ (Finset.range k).erase j, fac i z +
         1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ Finset.range k, fac i z)‖ ≤
        (k : ℝ) * (5 * C₀ * ((1 : ℝ) / 2) ^ k) := by
      calc ‖∑ j ∈ Finset.range k, _‖ ≤ ∑ j ∈ Finset.range k, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range k, (5 * C₀ * ((1 : ℝ) / 2) ^ k) := Finset.sum_le_sum hterm_bd
        _ = (k : ℝ) * (5 * C₀ * ((1 : ℝ) / 2) ^ k) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc ‖centralRatio k‖ * ‖∑ j ∈ Finset.range k, _‖
        ≤ 1 * ((k : ℝ) * (5 * C₀ * ((1 : ℝ) / 2) ^ k)) :=
          mul_le_mul (norm_centralRatio_le_one k) hsum_bd (norm_nonneg _) zero_le_one
      _ = (5 * C₀) * (k : ℝ) * ((1 : ℝ) / 2) ^ k := by ring

lemma summable_geom_poly_one (C : ℝ) :
    Summable (fun k : ℕ => C * (6 * (k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) := by
  have h1 : Summable (fun k : ℕ => (k : ℝ) * ((1 : ℝ) / 2) ^ k) :=
    by simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (1 : ℝ) / 2) (by norm_num))
  have h2 : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have heq : (fun k : ℕ => C * (6 * (k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) =
      fun k : ℕ => (6 * C) * ((k : ℝ) * ((1 : ℝ) / 2) ^ k) + C * ((1 : ℝ) / 2) ^ k := by
    ext k; ring
  rw [heq]
  exact (h1.const_smul (6 * C)).add (h2.const_smul C)

lemma summable_geom_poly_two (C : ℝ) :
    Summable (fun k : ℕ => C * (6 * (k : ℝ) + 1) * (k : ℝ) * ((1 : ℝ) / 2) ^ k) := by
  have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := (1 : ℝ) / 2) (by norm_num)
  have h2 : Summable (fun k : ℕ => (k : ℝ) * ((1 : ℝ) / 2) ^ k) :=
    by simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (1 : ℝ) / 2) (by norm_num))
  have heq : (fun k : ℕ => C * (6 * (k : ℝ) + 1) * (k : ℝ) * ((1 : ℝ) / 2) ^ k) =
      fun k : ℕ => (6 * C) * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k) + C * ((k : ℝ) * ((1 : ℝ) / 2) ^ k) := by
    ext k; ring
  rw [heq]
  exact (h1.const_smul (6 * C)).add (h2.const_smul C)

lemma summable_S0_term {z : ℂ} (hz : z ∈ strip) :
    Summable (fun k : ℕ => (6 * (k : ℂ) + 1) * W k z) := by
  rw [mem_strip_iff] at hz
  obtain ⟨C, _, hC⟩ := uniform_bound_W_WM hz (abs_nonneg z.re) (abs_nonneg z.im)
  refine Summable.of_norm_bounded (summable_geom_poly_one C) (fun k => ?_)
  have h6 : ‖6 * (k : ℂ) + 1‖ = 6 * (k : ℝ) + 1 := by
    have hc : 6 * (k : ℂ) + 1 = (((6 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h6]
  have hw := (hC k z le_rfl le_rfl).1
  calc (6 * (k : ℝ) + 1) * ‖W k z‖ ≤ (6 * (k : ℝ) + 1) * (C * ((1 : ℝ) / 2) ^ k) := by gcongr
    _ = C * (6 * (k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k := by ring

lemma summable_f_tilde_term {z : ℂ} (hz : z ∈ strip) :
    Summable (fun k : ℕ => (6 * (k : ℂ) + 1) * WM k z) := by
  rw [mem_strip_iff] at hz
  obtain ⟨C, _, hC⟩ := uniform_bound_W_WM hz (abs_nonneg z.re) (abs_nonneg z.im)
  refine Summable.of_norm_bounded (summable_geom_poly_two C) (fun k => ?_)
  have h6 : ‖6 * (k : ℂ) + 1‖ = 6 * (k : ℝ) + 1 := by
    have hc : 6 * (k : ℂ) + 1 = (((6 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h6]
  have hw := (hC k z le_rfl le_rfl).2
  calc (6 * (k : ℝ) + 1) * ‖WM k z‖ ≤ (6 * (k : ℝ) + 1) * (C * (k : ℝ) * ((1 : ℝ) / 2) ^ k) := by gcongr
    _ = C * (6 * (k : ℝ) + 1) * (k : ℝ) * ((1 : ℝ) / 2) ^ k := by ring

lemma differentiableOn_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) U :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha]
    exact h1.mul h2

lemma differentiableOn_S0 : DifferentiableOn ℂ S0 strip := by
  intro z₀ hz₀
  rw [mem_strip_iff] at hz₀
  let r : ℝ := (3 / 2 - |z₀.re|) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let M : ℝ := |z₀.re| + r
  have hM : M < 3 / 2 := by dsimp [M, r]; linarith
  let R : ℝ := |z₀.im| + r
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, _, hC⟩ := uniform_bound_W_WM hM hM0 hR0
  have hball_sub : Metric.ball z₀ r ⊆ strip := by
    intro w hw
    rw [mem_strip_iff]
    have hre : |w.re - z₀.re| < r :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀))
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)
    have habs : |w.re| ≤ |z₀.re| + |w.re - z₀.re| := by
      simpa using abs_add_le z₀.re (w.re - z₀.re)
    linarith
  have hdiff_terms : ∀ k : ℕ, DifferentiableOn ℂ (fun z => (6 * (k : ℂ) + 1) * W k z) (Metric.ball z₀ r) := by
    intro k
    refine DifferentiableOn.const_mul ?_ _
    unfold W
    refine DifferentiableOn.const_mul (differentiableOn_finset_prod fun j _ => ?_) _
    refine DifferentiableOn.div
      ((differentiableOn_const _).sub (differentiableOn_id.pow 2))
      ((differentiableOn_const _).sub (differentiableOn_id.pow 2))
      (fun z hz => fac_den_ne_zero_of_strip j (hball_sub hz))
  have hbd_terms : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ r,
      ‖(6 * (k : ℂ) + 1) * W k w‖ ≤ C * (6 * (k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k := by
    intro k w hw
    have hdist : ‖w - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hre : |w.re| ≤ M := by
      have h1 : |w.re - z₀.re| ≤ r := (Complex.abs_re_le_norm (w - z₀)).trans hdist.le
      have h2 : |w.re| ≤ |z₀.re| + |w.re - z₀.re| := by simpa using abs_add_le z₀.re (w.re - z₀.re)
      dsimp [M]; linarith
    have him : |w.im| ≤ R := by
      have h1 : |w.im - z₀.im| ≤ r := (Complex.abs_im_le_norm (w - z₀)).trans hdist.le
      have h2 : |w.im| ≤ |z₀.im| + |w.im - z₀.im| := by simpa using abs_add_le z₀.im (w.im - z₀.im)
      dsimp [R]; linarith
    have h6 : ‖6 * (k : ℂ) + 1‖ = 6 * (k : ℝ) + 1 := by
      have hc : 6 * (k : ℂ) + 1 = (((6 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, h6]
    have hw_bd := (hC k w hre him).1
    calc (6 * (k : ℝ) + 1) * ‖W k w‖ ≤ (6 * (k : ℝ) + 1) * (C * ((1 : ℝ) / 2) ^ k) := by gcongr
      _ = C * (6 * (k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k := by ring
  have hball_diff : DifferentiableOn ℂ S0 (Metric.ball z₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_geom_poly_one C) hdiff_terms
      Metric.isOpen_ball hbd_terms
  exact (hball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

lemma differentiableOn_f_tilde : DifferentiableOn ℂ f_tilde strip := by
  intro z₀ hz₀
  rw [mem_strip_iff] at hz₀
  let r : ℝ := (3 / 2 - |z₀.re|) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let M : ℝ := |z₀.re| + r
  have hM : M < 3 / 2 := by dsimp [M, r]; linarith
  let R : ℝ := |z₀.im| + r
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, _, hC⟩ := uniform_bound_W_WM hM hM0 hR0
  have hball_sub : Metric.ball z₀ r ⊆ strip := by
    intro w hw
    rw [mem_strip_iff]
    have hre : |w.re - z₀.re| < r :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀))
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)
    have habs : |w.re| ≤ |z₀.re| + |w.re - z₀.re| := by
      simpa using abs_add_le z₀.re (w.re - z₀.re)
    linarith
  have hdiff_terms : ∀ k : ℕ, DifferentiableOn ℂ (fun z => (6 * (k : ℂ) + 1) * WM k z) (Metric.ball z₀ r) := by
    intro k
    refine DifferentiableOn.const_mul ?_ _
    unfold WM
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun j _ => ?_) _
    have hden_diff : DifferentiableOn ℂ (fun z : ℂ => ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) (Metric.ball z₀ r) :=
      (differentiableOn_const _).sub (differentiableOn_id.pow 2)
    have hfac_diff : ∀ i : ℕ, DifferentiableOn ℂ (fac i) (Metric.ball z₀ r) := fun i =>
      DifferentiableOn.div ((differentiableOn_const _).sub (differentiableOn_id.pow 2))
        ((differentiableOn_const _).sub (differentiableOn_id.pow 2))
        (fun z hz => fac_den_ne_zero_of_strip i (hball_sub hz))
    refine DifferentiableOn.add ?_ ?_
    · refine DifferentiableOn.mul ?_ (differentiableOn_finset_prod fun i _ => hfac_diff i)
      refine DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_const _).mul hden_diff) (fun z hz => ?_)
      have h12 : (j : ℂ) + 1 / 2 ≠ 0 := by
        have hc : (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      exact mul_ne_zero h12 (fac_den_ne_zero_of_strip j (hball_sub hz))
    · refine DifferentiableOn.mul ?_ (differentiableOn_finset_prod fun i _ => hfac_diff i)
      refine DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_const _).mul hden_diff) (fun z hz => ?_)
      have h1 : (j : ℂ) + 1 ≠ 0 := by
        have hc : (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hc]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      exact mul_ne_zero (mul_ne_zero two_ne_zero h1) (fac_den_ne_zero_of_strip j (hball_sub hz))
  have hbd_terms : ∀ k : ℕ, ∀ w ∈ Metric.ball z₀ r,
      ‖(6 * (k : ℂ) + 1) * WM k w‖ ≤ C * (6 * (k : ℝ) + 1) * (k : ℝ) * ((1 : ℝ) / 2) ^ k := by
    intro k w hw
    have hdist : ‖w - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hre : |w.re| ≤ M := by
      have h1 : |w.re - z₀.re| ≤ r := (Complex.abs_re_le_norm (w - z₀)).trans hdist.le
      have h2 : |w.re| ≤ |z₀.re| + |w.re - z₀.re| := by simpa using abs_add_le z₀.re (w.re - z₀.re)
      dsimp [M]; linarith
    have him : |w.im| ≤ R := by
      have h1 : |w.im - z₀.im| ≤ r := (Complex.abs_im_le_norm (w - z₀)).trans hdist.le
      have h2 : |w.im| ≤ |z₀.im| + |w.im - z₀.im| := by simpa using abs_add_le z₀.im (w.im - z₀.im)
      dsimp [R]; linarith
    have h6 : ‖6 * (k : ℂ) + 1‖ = 6 * (k : ℝ) + 1 := by
      have hc : 6 * (k : ℂ) + 1 = (((6 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, h6]
    have hw_bd := (hC k w hre him).2
    calc (6 * (k : ℝ) + 1) * ‖WM k w‖ ≤ (6 * (k : ℝ) + 1) * (C * (k : ℝ) * ((1 : ℝ) / 2) ^ k) := by gcongr
      _ = C * (6 * (k : ℝ) + 1) * (k : ℝ) * ((1 : ℝ) / 2) ^ k := by ring
  have hball_diff : DifferentiableOn ℂ f_tilde (Metric.ball z₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_geom_poly_two C) hdiff_terms
      Metric.isOpen_ball hbd_terms
  exact (hball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

set_option maxHeartbeats 2500000 in
/-- Polynomial growth bound for `S0` and `f_tilde` on `{|Re z| ≤ 1}`. -/
lemma poly_bound_S0_and_f_tilde :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ 1 →
      ‖S0 z‖ ≤ C * (1 + |z.im|) ^ 2 ∧ ‖f_tilde z‖ ≤ C * (1 + |z.im|) ^ 3 := by
  let A : ℝ := ∑' k : ℕ, (6 * (k : ℝ) + 7) * ((1 : ℝ) / 2) ^ k
  let B : ℝ := ∑' k : ℕ, (6 * (k : ℝ) + 7) * ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k
  have hA_sum : Summable (fun k : ℕ => (6 * (k : ℝ) + 7) * ((1 : ℝ) / 2) ^ k) := by
    have := (summable_geom_poly_one 1).add ((summable_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_smul 6)
    refine this.congr (fun k => by ring)
  have hB_sum : Summable (fun k : ℕ => (6 * (k : ℝ) + 7) * ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) := by
    have h1 := (summable_geom_poly_two 1).add ((summable_geom_poly_one 1))
    have h2 : Summable (fun k : ℕ => 6 * (k : ℝ) * ((1 : ℝ) / 2) ^ k + 6 * ((1 : ℝ) / 2) ^ k) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := (1 : ℝ) / 2) (by norm_num)
      simpa only [pow_one, mul_assoc] using
        (h.mul_left (6 : ℝ)).add (summable_geometric_two.mul_left (6 : ℝ))
    refine (h1.add h2).congr (fun k => by ring)
  have hA_nonneg : 0 ≤ A := tsum_nonneg (fun k => by positivity)
  have hB_nonneg : 0 ≤ B := tsum_nonneg (fun k => by positivity)
  let C : ℝ := 1000 * (A + B + 1)
  refine ⟨C, by positivity, fun z hzr => ?_⟩
  have hz_strip : z ∈ strip := lt_of_le_of_lt hzr (by norm_num)
  let N : ℕ := Nat.ceil (2 * |z.im| + 2)
  have hN_le : (N : ℝ) ≤ 2 * |z.im| + 3 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * |z.im| + 2)
    linarith
  have hN_1 : (N : ℝ) ≤ 3 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
  have hfac_one : ∀ j : ℕ, ‖fac j z‖ ≤ 1 := fun j => norm_fac_le_one j hzr
  have hprod_le_one : ∀ S : Finset ℕ, ‖∏ i ∈ S, fac i z‖ ≤ 1 := by
    intro S
    rw [norm_prod]
    calc ∏ i ∈ S, ‖fac i z‖ ≤ ∏ _i ∈ S, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hfac_one i)
      _ = 1 := Finset.prod_const_one
  have hW_le_one : ∀ k : ℕ, ‖W k z‖ ≤ 1 := by
    intro k
    rw [W, norm_mul]
    exact mul_le_one₀ (norm_centralRatio_le_one k) (norm_nonneg _) (hprod_le_one _)
  have hW_tail : ∀ k : ℕ, ‖W (k + N) z‖ ≤ ((1 : ℝ) / 2) ^ k := by
    intro k
    rw [W, norm_mul, norm_prod]
    have hsplit : Finset.range (k + N) = Finset.range N ∪ Finset.Ico N (k + N) := by
      ext i; simp; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N (k + N)) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hp1 : ∏ j ∈ Finset.range N, ‖fac j z‖ ≤ 1 := by
      simpa [norm_prod] using hprod_le_one (Finset.range N)
    have hp2 : ∏ j ∈ Finset.Ico N (k + N), ‖fac j z‖ ≤ ((1 : ℝ) / 2) ^ k := by
      have hfac : ∀ j ∈ Finset.Ico N (k + N), ‖fac j z‖ ≤ 1 / 2 := by
        intro j hj
        apply norm_fac_le_half (hzr.trans (by norm_num))
        have hjN : (N : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
        linarith [Nat.le_ceil (2 * |z.im| + 2)]
      calc ∏ j ∈ Finset.Ico N (k + N), ‖fac j z‖ ≤ ∏ _j ∈ Finset.Ico N (k + N), ((1 : ℝ) / 2) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
        _ = ((1 : ℝ) / 2) ^ k := by
            rw [Finset.prod_const, Nat.card_Ico]; simp
    calc ‖centralRatio (k + N)‖ * ((∏ j ∈ Finset.range N, ‖fac j z‖) * (∏ j ∈ Finset.Ico N (k + N), ‖fac j z‖))
        ≤ 1 * (1 * ((1 : ℝ) / 2) ^ k) := by gcongr; exact norm_centralRatio_le_one _
      _ = ((1 : ℝ) / 2) ^ k := by ring
  have hWM_coeff_bd : ∀ j : ℕ,
      ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ ≤ 2 ∧
      ‖1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ ≤ 1 / 2 := by
    intro j
    have hden_ge : 1 ≤ ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by
      linarith [norm_fac_den_ge_of_strip j hz_strip]
    have h12_ge : (1 : ℝ) / 2 ≤ ‖(j : ℂ) + 1 / 2‖ := by
      have hc : ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1_ge : (1 : ℝ) ≤ ‖(j : ℂ) + 1‖ := by
      have hc : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    constructor
    · rw [norm_div, norm_one, norm_mul]
      have hd : (1 : ℝ) / 2 ≤ ‖(j : ℂ) + 1 / 2‖ * ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    · rw [norm_div, norm_one, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hd : (2 : ℝ) ≤ 2 * ‖(j : ℂ) + 1‖ * ‖(2 * (j : ℂ) + 2) ^ 2 - z ^ 2‖ := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hWM_le : ∀ k : ℕ, ‖WM k z‖ ≤ 3 * (k : ℝ) := by
    intro k
    rw [WM, norm_mul]
    have hterm : ∀ j ∈ Finset.range k,
        ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ (Finset.range k).erase j, fac i z +
         1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ Finset.range k, fac i z‖ ≤ 3 := by
      intro j _
      have hc := hWM_coeff_bd j
      calc ‖_‖ ≤ ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ *
            ‖∏ i ∈ (Finset.range k).erase j, fac i z‖ +
          ‖1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ *
            ‖∏ i ∈ Finset.range k, fac i z‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ 2 * 1 + (1 / 2) * 1 := by
            gcongr
            · exact hc.1
            · exact hprod_le_one _
            · exact hc.2
            · exact hprod_le_one _
        _ ≤ 3 := by norm_num
    have hs : ‖∑ j ∈ Finset.range k, ((1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))) *
        (∏ i ∈ (Finset.range k).erase j, fac i z) +
        (1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))) *
        (∏ i ∈ Finset.range k, fac i z))‖ ≤ (k : ℝ) * 3 := by
      calc ‖∑ j ∈ Finset.range k, _‖ ≤ ∑ j ∈ Finset.range k, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range k, (3 : ℝ) := Finset.sum_le_sum hterm
        _ = (k : ℝ) * 3 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc ‖centralRatio k‖ * ‖∑ j ∈ Finset.range k, _‖ ≤ 1 * ((k : ℝ) * 3) :=
          mul_le_mul (norm_centralRatio_le_one k) hs (norm_nonneg _) zero_le_one
      _ = 3 * (k : ℝ) := by ring
  have hWM_tail : ∀ k : ℕ, ‖WM (k + N) z‖ ≤ 5 * ((k : ℝ) + (N : ℝ)) * ((1 : ℝ) / 2) ^ k := by
    intro k
    rw [WM, norm_mul]
    have hprod_tail : ∀ S : Finset ℕ, Finset.Ico N (k + N) ⊆ S → ‖∏ i ∈ S, fac i z‖ ≤ ((1 : ℝ) / 2) ^ k := by
      intro S hsub
      let S₁ := S \ Finset.Ico N (k + N)
      have hdisj : Disjoint S₁ (Finset.Ico N (k + N)) := disjoint_sdiff_self_left
      have hunion : S = S₁ ∪ Finset.Ico N (k + N) := (Finset.sdiff_union_of_subset hsub).symm
      rw [hunion, Finset.prod_union hdisj, norm_mul]
      have hp2 : ‖∏ j ∈ Finset.Ico N (k + N), fac j z‖ ≤ ((1 : ℝ) / 2) ^ k := by
        rw [norm_prod]
        have hfac : ∀ j ∈ Finset.Ico N (k + N), ‖fac j z‖ ≤ 1 / 2 := by
          intro j hj
          apply norm_fac_le_half (hzr.trans (by norm_num))
          have hjN : (N : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
          linarith [Nat.le_ceil (2 * |z.im| + 2)]
        calc ∏ j ∈ Finset.Ico N (k + N), ‖fac j z‖ ≤ ∏ _j ∈ Finset.Ico N (k + N), ((1 : ℝ) / 2) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
          _ = ((1 : ℝ) / 2) ^ k := by
              rw [Finset.prod_const, Nat.card_Ico]; simp
      calc ‖∏ i ∈ S₁, fac i z‖ * ‖∏ j ∈ Finset.Ico N (k + N), fac j z‖
          ≤ 1 * ((1 : ℝ) / 2) ^ k := mul_le_mul (hprod_le_one S₁) hp2 (norm_nonneg _) zero_le_one
        _ = ((1 : ℝ) / 2) ^ k := one_mul _
    have hsum_tail : ‖∑ j ∈ Finset.range (k + N),
        (1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ (Finset.range (k + N)).erase j, fac i z +
         1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
            ∏ i ∈ Finset.range (k + N), fac i z)‖ ≤
        ((k : ℝ) + (N : ℝ)) * (5 * ((1 : ℝ) / 2) ^ k) := by
      have hterm : ∀ j ∈ Finset.range (k + N),
          ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
              ∏ i ∈ (Finset.range (k + N)).erase j, fac i z +
           1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
              ∏ i ∈ Finset.range (k + N), fac i z‖ ≤ 5 * ((1 : ℝ) / 2) ^ k := by
        intro j _
        have hc := hWM_coeff_bd j
        have hp_full : ‖∏ i ∈ Finset.range (k + N), fac i z‖ ≤ ((1 : ℝ) / 2) ^ k :=
          hprod_tail (Finset.range (k + N)) (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
        have hp_er : ‖∏ i ∈ (Finset.range (k + N)).erase j, fac i z‖ ≤ 2 * ((1 : ℝ) / 2) ^ k := by
          by_cases hj_ico : j ∈ Finset.Ico N (k + N)
          · have hkpos : 1 ≤ k := by
              have h1 := (Finset.mem_Ico.mp hj_ico).1
              have h2 := (Finset.mem_Ico.mp hj_ico).2
              omega
            let S' := (Finset.Ico N (k + N)).erase j
            have hsub : S' ⊆ (Finset.range (k + N)).erase j := by
              intro i hi
              rw [Finset.mem_erase] at hi ⊢
              exact ⟨hi.1, Finset.mem_range.mpr (Finset.mem_Ico.mp hi.2).2⟩
            let S₁ := ((Finset.range (k + N)).erase j) \ S'
            have hdisj : Disjoint S₁ S' := disjoint_sdiff_self_left
            have hunion : (Finset.range (k + N)).erase j = S₁ ∪ S' := (Finset.sdiff_union_of_subset hsub).symm
            rw [hunion, Finset.prod_union hdisj, norm_mul]
            have hpS' : ‖∏ i ∈ S', fac i z‖ ≤ ((1 : ℝ) / 2) ^ (k - 1) := by
              rw [norm_prod]
              have hfac : ∀ i ∈ S', ‖fac i z‖ ≤ 1 / 2 := by
                intro i hi
                apply norm_fac_le_half (hzr.trans (by norm_num))
                have hiN : (N : ℝ) ≤ i := Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).1
                linarith [Nat.le_ceil (2 * |z.im| + 2)]
              have hcard : S'.card = k - 1 := by
                rw [Finset.card_erase_of_mem hj_ico, Nat.card_Ico]; omega
              calc ∏ i ∈ S', ‖fac i z‖ ≤ ∏ _i ∈ S', ((1 : ℝ) / 2) :=
                    Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
                _ = ((1 : ℝ) / 2) ^ (k - 1) := by rw [Finset.prod_const, hcard]
            have hpow : ((1 : ℝ) / 2) ^ (k - 1) = 2 * ((1 : ℝ) / 2) ^ k := by
              have : k = (k - 1) + 1 := by omega
              conv_rhs => rw [this, pow_succ]
              ring
            calc ‖∏ i ∈ S₁, fac i z‖ * ‖∏ i ∈ S', fac i z‖
                ≤ 1 * ((1 : ℝ) / 2) ^ (k - 1) := mul_le_mul (hprod_le_one S₁) hpS' (norm_nonneg _) zero_le_one
              _ = 2 * ((1 : ℝ) / 2) ^ k := by linarith
          · have hsub : Finset.Ico N (k + N) ⊆ (Finset.range (k + N)).erase j := by
              intro i hi
              rw [Finset.mem_erase]
              exact ⟨fun heq => hj_ico (heq ▸ hi), Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2⟩
            calc ‖∏ i ∈ (Finset.range (k + N)).erase j, fac i z‖ ≤ ((1 : ℝ) / 2) ^ k :=
                  hprod_tail _ hsub
              _ ≤ 2 * ((1 : ℝ) / 2) ^ k := by
                  have : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
                  linarith
        calc ‖_‖ ≤ ‖1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ *
              ‖∏ i ∈ (Finset.range (k + N)).erase j, fac i z‖ +
            ‖1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))‖ *
              ‖∏ i ∈ Finset.range (k + N), fac i z‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ 2 * (2 * ((1 : ℝ) / 2) ^ k) + (1 / 2) * ((1 : ℝ) / 2) ^ k := by
              gcongr
              · exact hc.1
              · exact hc.2
          _ ≤ 5 * ((1 : ℝ) / 2) ^ k := by
              have : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
              linarith
      calc ‖∑ j ∈ Finset.range (k + N), _‖ ≤ ∑ j ∈ Finset.range (k + N), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (k + N), (5 * ((1 : ℝ) / 2) ^ k) := Finset.sum_le_sum hterm
        _ = ((k : ℝ) + (N : ℝ)) * (5 * ((1 : ℝ) / 2) ^ k) := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
    calc ‖centralRatio (k + N)‖ * ‖∑ j ∈ Finset.range (k + N), _‖
        ≤ 1 * (((k : ℝ) + (N : ℝ)) * (5 * ((1 : ℝ) / 2) ^ k)) :=
          mul_le_mul (norm_centralRatio_le_one _) hsum_tail (norm_nonneg _) zero_le_one
      _ = 5 * ((k : ℝ) + (N : ℝ)) * ((1 : ℝ) / 2) ^ k := by ring
  constructor
  · -- Bound `‖S0 z‖ ≤ C * (1 + |z.im|)^2`
    have hs := (summable_S0_term hz_strip).norm
    have hsplit_sum := hs.sum_add_tsum_nat_add N
    have hhead : ∑ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * W k z‖ ≤ (N : ℝ) * (6 * (N : ℝ) + 1) := by
      have hterm : ∀ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * W k z‖ ≤ 6 * (N : ℝ) + 1 := by
        intro k hk
        have h6 : ‖6 * (k : ℂ) + 1‖ = 6 * (k : ℝ) + 1 := by
          have hc : 6 * (k : ℂ) + 1 = (((6 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, h6]
        have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
        calc (6 * (k : ℝ) + 1) * ‖W k z‖ ≤ (6 * (N : ℝ) + 1) * 1 :=
              mul_le_mul (by linarith) (hW_le_one k) (norm_nonneg _) (by positivity)
          _ = 6 * (N : ℝ) + 1 := mul_one _
      calc ∑ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * W k z‖
          ≤ ∑ _k ∈ Finset.range N, (6 * (N : ℝ) + 1) := Finset.sum_le_sum hterm
        _ = (N : ℝ) * (6 * (N : ℝ) + 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have htail : ∑' k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * W (k + N) z‖ ≤ (1 + (N : ℝ)) * A := by
      have hterm : ∀ k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * W (k + N) z‖ ≤
          (1 + (N : ℝ)) * ((6 * (k : ℝ) + 7) * ((1 : ℝ) / 2) ^ k) := by
        intro k
        have h6 : ‖6 * ((k + N : ℕ) : ℂ) + 1‖ = 6 * ((k : ℝ) + (N : ℝ)) + 1 := by
          have hc : 6 * ((k + N : ℕ) : ℂ) + 1 = (((6 * ((k : ℝ) + (N : ℝ)) + 1 : ℝ) : ℂ)) := by
            push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, h6]
        have hlin : 6 * ((k : ℝ) + (N : ℝ)) + 1 ≤ (1 + (N : ℝ)) * (6 * (k : ℝ) + 7) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
        calc (6 * ((k : ℝ) + (N : ℝ)) + 1) * ‖W (k + N) z‖
            ≤ ((1 + (N : ℝ)) * (6 * (k : ℝ) + 7)) * ((1 : ℝ) / 2) ^ k :=
              mul_le_mul hlin (hW_tail k) (norm_nonneg _) (by positivity)
          _ = (1 + (N : ℝ)) * ((6 * (k : ℝ) + 7) * ((1 : ℝ) / 2) ^ k) := by ring
      have hsum_rhs : Summable (fun k : ℕ => (1 + (N : ℝ)) * ((6 * (k : ℝ) + 7) * ((1 : ℝ) / 2) ^ k)) :=
        hA_sum.const_smul (1 + (N : ℝ))
      calc ∑' k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * W (k + N) z‖
          ≤ ∑' k : ℕ, (1 + (N : ℝ)) * ((6 * (k : ℝ) + 7) * ((1 : ℝ) / 2) ^ k) :=
            (hs.comp_injective (add_left_injective N)).tsum_le_tsum hterm hsum_rhs
        _ = (1 + (N : ℝ)) * A := tsum_mul_left
    have hS0_le : ‖S0 z‖ ≤ (N : ℝ) * (6 * (N : ℝ) + 1) + (1 + (N : ℝ)) * A := by
      calc ‖S0 z‖ ≤ ∑' k : ℕ, ‖(6 * (k : ℂ) + 1) * W k z‖ := norm_tsum_le_tsum_norm hs
        _ = ∑ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * W k z‖ +
            ∑' k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * W (k + N) z‖ := hsplit_sum.symm
        _ ≤ (N : ℝ) * (6 * (N : ℝ) + 1) + (1 + (N : ℝ)) * A := add_le_add hhead htail
    have him0 : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
    let t : ℝ := 1 + |z.im|
    have hn : (N : ℝ) ≤ 3 * t := hN_1
    have ht : 1 ≤ t := him0
    have ht2 : t ≤ t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
    have hprod : (N : ℝ) * (6 * (N : ℝ) + 1) ≤ 3 * t * (19 * t) := by
      gcongr; linarith
    have htail' : (1 + (N : ℝ)) * A ≤ (4 * t ^ 2) * A := by
      gcongr; linarith
    exact hS0_le.trans (by
      change _ ≤ (1000 * (A + B + 1)) * t ^ 2
      nlinarith [mul_nonneg hA_nonneg (sq_nonneg t), mul_nonneg hB_nonneg (sq_nonneg t)])
  · -- Bound `‖f_tilde z‖ ≤ C * (1 + |z.im|)^3`
    have hs := (summable_f_tilde_term hz_strip).norm
    have hsplit_sum := hs.sum_add_tsum_nat_add N
    have hhead : ∑ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * WM k z‖ ≤
        (N : ℝ) * ((6 * (N : ℝ) + 1) * (3 * (N : ℝ))) := by
      have hterm : ∀ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * WM k z‖ ≤
          (6 * (N : ℝ) + 1) * (3 * (N : ℝ)) := by
        intro k hk
        have h6 : ‖6 * (k : ℂ) + 1‖ = 6 * (k : ℝ) + 1 := by
          have hc : 6 * (k : ℂ) + 1 = (((6 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, h6]
        have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
        have hwm := hWM_le k
        exact mul_le_mul (by linarith) (hwm.trans (by linarith)) (norm_nonneg _) (by positivity)
      calc ∑ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * WM k z‖
          ≤ ∑ _k ∈ Finset.range N, ((6 * (N : ℝ) + 1) * (3 * (N : ℝ))) := Finset.sum_le_sum hterm
        _ = (N : ℝ) * ((6 * (N : ℝ) + 1) * (3 * (N : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
    have htail : ∑' k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * WM (k + N) z‖ ≤ 5 * (1 + (N : ℝ)) ^ 2 * B := by
      have hterm : ∀ k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * WM (k + N) z‖ ≤
          (5 * (1 + (N : ℝ)) ^ 2) * ((6 * (k : ℝ) + 7) * ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) := by
        intro k
        have h6 : ‖6 * ((k + N : ℕ) : ℂ) + 1‖ = 6 * ((k : ℝ) + (N : ℝ)) + 1 := by
          have hc : 6 * ((k + N : ℕ) : ℂ) + 1 = (((6 * ((k : ℝ) + (N : ℝ)) + 1 : ℝ) : ℂ)) := by
            push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, h6]
        have hlin1 : 6 * ((k : ℝ) + (N : ℝ)) + 1 ≤ (1 + (N : ℝ)) * (6 * (k : ℝ) + 7) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
        have hlin2 : (k : ℝ) + (N : ℝ) ≤ (1 + (N : ℝ)) * ((k : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
        calc (6 * ((k : ℝ) + (N : ℝ)) + 1) * ‖WM (k + N) z‖
            ≤ (6 * ((k : ℝ) + (N : ℝ)) + 1) * (5 * ((k : ℝ) + (N : ℝ)) * ((1 : ℝ) / 2) ^ k) :=
              mul_le_mul_of_nonneg_left (hWM_tail k) (by positivity)
          _ ≤ ((1 + (N : ℝ)) * (6 * (k : ℝ) + 7)) * (5 * ((1 + (N : ℝ)) * ((k : ℝ) + 1)) * ((1 : ℝ) / 2) ^ k) := by
              gcongr
          _ = (5 * (1 + (N : ℝ)) ^ 2) * ((6 * (k : ℝ) + 7) * ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) := by ring
      have hsum_rhs : Summable (fun k : ℕ =>
          (5 * (1 + (N : ℝ)) ^ 2) * ((6 * (k : ℝ) + 7) * ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k)) :=
        hB_sum.const_smul (5 * (1 + (N : ℝ)) ^ 2)
      calc ∑' k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * WM (k + N) z‖
          ≤ ∑' k : ℕ, (5 * (1 + (N : ℝ)) ^ 2) * ((6 * (k : ℝ) + 7) * ((k : ℝ) + 1) * ((1 : ℝ) / 2) ^ k) :=
            (hs.comp_injective (add_left_injective N)).tsum_le_tsum hterm hsum_rhs
        _ = 5 * (1 + (N : ℝ)) ^ 2 * B := tsum_mul_left
    have hf_le : ‖f_tilde z‖ ≤ (N : ℝ) * ((6 * (N : ℝ) + 1) * (3 * (N : ℝ))) + 5 * (1 + (N : ℝ)) ^ 2 * B := by
      calc ‖f_tilde z‖ ≤ ∑' k : ℕ, ‖(6 * (k : ℂ) + 1) * WM k z‖ := norm_tsum_le_tsum_norm hs
        _ = ∑ k ∈ Finset.range N, ‖(6 * (k : ℂ) + 1) * WM k z‖ +
            ∑' k : ℕ, ‖(6 * ((k + N : ℕ) : ℂ) + 1) * WM (k + N) z‖ := hsplit_sum.symm
        _ ≤ (N : ℝ) * ((6 * (N : ℝ) + 1) * (3 * (N : ℝ))) + 5 * (1 + (N : ℝ)) ^ 2 * B :=
            add_le_add hhead htail
    have him0 : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
    let t : ℝ := 1 + |z.im|
    have hn : (N : ℝ) ≤ 3 * t := hN_1
    have ht : 1 ≤ t := him0
    have ht3 : t ^ 2 ≤ t ^ 3 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left ht (sq_nonneg t)
    have hprod : (N : ℝ) * ((6 * (N : ℝ) + 1) * (3 * (N : ℝ))) ≤
        3 * t * ((19 * t) * (9 * t)) := by
      exact mul_le_mul hn (mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)) (by positivity) (by positivity)
    have h1n : 1 + (N : ℝ) ≤ 4 * t := by linarith
    have htail' : 5 * (1 + (N : ℝ)) ^ 2 * B ≤ 5 * (4 * t) ^ 2 * B := by gcongr
    have htail'' : 5 * (4 * t) ^ 2 * B ≤ 80 * t ^ 3 * B := by
      rw [show 5 * (4 * t) ^ 2 = 80 * t ^ 2 by ring]
      gcongr
    exact hf_le.trans (by
      change _ ≤ (1000 * (A + B + 1)) * t ^ 3
      have ht0 : 0 ≤ t ^ 3 := by positivity
      nlinarith [htail'.trans htail'', mul_nonneg hA_nonneg ht0, mul_nonneg hB_nonneg ht0])

/-- Away from poles (`z.im ≠ 0`), `WM k z = W k z * Msum k z`. -/
lemma WM_eq_W_mul_Msum (k : ℕ) {z : ℂ} (him : z.im ≠ 0) :
    WM k z = W k z * Msum k z := by
  unfold WM W Msum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hsplit := Finset.mul_prod_erase (Finset.range k) (fun i => fac i z) hj
  have hden1 : ((j : ℂ) + 1 / 2) ^ 2 - z ^ 2 ≠ 0 := by
    have hc : ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact den_ne_zero_of_im_ne_zero ((j : ℝ) + 1 / 2) (by positivity) him
  have hden2 : (2 * (j : ℂ) + 2) ^ 2 - z ^ 2 ≠ 0 := by
    have hc : (2 * (j : ℂ) + 2) = (((2 * (j : ℝ) + 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hc]
    exact den_ne_zero_of_im_ne_zero (2 * (j : ℝ) + 2) (by positivity) him
  have hj1 : (j : ℂ) + 1 / 2 ≠ 0 := by
    have hc : ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hj2 : (j : ℂ) + 1 ≠ 0 := by
    have hc : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have heq : (centralRatio k * ∏ i ∈ Finset.range k, fac i z) *
      (1 / (((j : ℂ) + 1 / 2) * (((j : ℂ) + 1 / 2) ^ 2 - z ^ 2)) +
       1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2))) =
      centralRatio k *
      (1 / (((j : ℂ) + 1 / 2) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
          ∏ i ∈ (Finset.range k).erase j, fac i z +
       1 / (2 * ((j : ℂ) + 1) * ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2)) *
          ∏ i ∈ Finset.range k, fac i z) := by
    rw [← hsplit]
    generalize (∏ i ∈ (Finset.range k).erase j, fac i z) = P
    rw [show fac j z = (((j : ℂ) + 1 / 2) ^ 2 - z ^ 2) / ((2 * (j : ℂ) + 2) ^ 2 - z ^ 2) from rfl]
    generalize (j : ℂ) + 1 / 2 = a at hden1 hj1 ⊢
    generalize (j : ℂ) + 1 = b at hj2 ⊢
    generalize (2 * (j : ℂ) + 2) ^ 2 - z ^ 2 = d at hden2 ⊢
    field_simp [hden1, hden2, hj1, hj2]
  exact heq.symm

lemma Lsum_succ (k : ℕ) {z : ℂ} (him : z.im ≠ 0) :
    Lsum (k + 1) z - Lsum k z =
      -(((k : ℂ) + 1 / 2) / (((k : ℂ) + 1 / 2) ^ 2 - z ^ 2)) + 1 / ((k : ℂ) + 1 / 2) -
      ((k : ℂ) + 1) / (2 * (((k : ℂ) + 1) ^ 2 - z ^ 2 / 4)) + 1 / (2 * ((k : ℂ) + 1)) := by
  unfold Lsum Msum
  rw [Finset.sum_range_succ]
  have hden1 : ((k : ℂ) + 1 / 2) ^ 2 - z ^ 2 ≠ 0 := by
    have hc : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]; exact den_ne_zero_of_im_ne_zero ((k : ℝ) + 1 / 2) (by positivity) him
  have hden2 : (2 * (k : ℂ) + 2) ^ 2 - z ^ 2 ≠ 0 := by
    have hc : (2 * (k : ℂ) + 2) = (((2 * (k : ℝ) + 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hc]; exact den_ne_zero_of_im_ne_zero (2 * (k : ℝ) + 2) (by positivity) him
  have hden2' : ((k : ℂ) + 1) ^ 2 - z ^ 2 / 4 ≠ 0 := by
    intro h
    apply hden2
    linear_combination 4 * h
  have hk1 : (k : ℂ) + 1 / 2 ≠ 0 := by
    have hc : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hk2 : (k : ℂ) + 1 ≠ 0 := by
    have hc : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h4 : (2 * (k : ℂ) + 2) ^ 2 - z ^ 2 = 4 * (((k : ℂ) + 1) ^ 2 - z ^ 2 / 4) := by ring
  rw [h4]
  generalize (k : ℂ) + 1 / 2 = a at hden1 hk1 ⊢
  generalize (k : ℂ) + 1 = b at hden2' hk2 ⊢
  generalize hA : a ^ 2 - z ^ 2 = A at hden1 ⊢
  generalize hB : b ^ 2 - z ^ 2 / 4 = B at hden2' ⊢
  field_simp [hden1, hden2', hk1, hk2]
  rw [← hA, ← hB]
  ring


/-! ## A finite telescoping identity

The parameters come from Gessel and Stanton's summation as given in Wei and Gong
(arXiv:1202.1029, equation (5)). The deformation in `t` keeps the linear factor
`6 * k + 1` fixed, so the derivative comes entirely from the product.
-/

def stepRatio (x a b : ℂ) : ℂ :=
  (x + a) * (x + b) * (x + 1 - b) /
    (4 * (x + 1) * (x + (1 + a + b) / 2) * (x + (2 + a - b) / 2))

def shiftRatio (x a b : ℂ) : ℂ :=
  (x + b) * (x + b + 1) * (x + (a - b) / 2) /
    ((x - b) * (x - b - 1) * (x + (1 + a + b) / 2))

def shiftScale (a b : ℂ) : ℂ :=
  (a - 3 * b - 2) / (a + 3 * b + 1)

def certificate (x a b : ℂ) : ℂ :=
  -2 * x * (2 * b + 1) * (a - b + 2 * x) * (a + 3 * x - 2) /
    ((x - b) * (a + 3 * b + 1) * (x - b - 1))

lemma stepRatio_shift_identity (x a b : ℂ)
    (h₁ : x - b ≠ 0) (h₂ : x - b - 1 ≠ 0) (h₃ : x + 1 - b ≠ 0)
    (h₄ : x + 1 ≠ 0) (h₅ : x + (1 + a + b) / 2 ≠ 0)
    (h₆ : x + (2 + a - b) / 2 ≠ 0) (h₇ : x + (a - b) / 2 ≠ 0)
    (h₈ : x + (1 + a + b) / 2 + 1 ≠ 0) :
    shiftRatio (x + 1) a b * stepRatio x a b =
      stepRatio x a (b + 2) * shiftRatio x a b := by
  unfold shiftRatio stepRatio
  have e₁ : x + 1 - (b + 2) = x - b - 1 := by ring
  have e₂ : x + (1 + a + (b + 2)) / 2 = x + (1 + a + b) / 2 + 1 := by ring
  have e₃ : x + (2 + a - (b + 2)) / 2 = x + (a - b) / 2 := by ring
  have e₄ : x + 1 - b - 1 = x - b := by ring
  have e₅ : x + 1 + (1 + a + b) / 2 = x + (1 + a + b) / 2 + 1 := by ring
  rw [e₁, e₂, e₃, e₄, e₅]
  generalize he : x + (1 + a + b) / 2 = A at h₅ h₈ ⊢
  generalize hf : x + (2 + a - b) / 2 = B at h₆ ⊢
  generalize hg : x + (a - b) / 2 = C at h₇ ⊢
  field_simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  rw [← hf]
  ring

lemma certificate_identity (x a b : ℂ)
    (h₁ : x - b ≠ 0) (h₂ : x - b - 1 ≠ 0) (h₃ : x + 1 - b ≠ 0)
    (h₄ : x + 1 ≠ 0) (h₅ : x + (1 + a + b) / 2 ≠ 0)
    (h₆ : x + (2 + a - b) / 2 ≠ 0) (h₇ : a + 3 * b + 1 ≠ 0) :
    (3 * x + a) * (shiftRatio x a b - shiftScale a b) =
      certificate (x + 1) a b * stepRatio x a b - certificate x a b := by
  unfold shiftRatio shiftScale certificate stepRatio
  rw [show x + 1 - b - 1 = x - b by ring]
  generalize he : x + (1 + a + b) / 2 = A at h₅ ⊢
  generalize hf : x + (2 + a - b) / 2 = B at h₆ ⊢
  field_simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  rw [← he, ← hf]
  ring

def parameterA (t : ℂ) : ℂ := 1 / 2 + 3 * t / 2
def parameterB (z : ℂ) : ℂ := 1 / 2 + z
def parameterX (k : ℕ) (t : ℂ) : ℂ := k - t / 2

def stepAt (k : ℕ) (z t : ℂ) : ℂ :=
  stepRatio (parameterX k t) (parameterA t) (parameterB z)

def shiftAt (k : ℕ) (z t : ℂ) : ℂ :=
  shiftRatio (parameterX k t) (parameterA t) (parameterB z)

def scaleAt (z t : ℂ) : ℂ := shiftScale (parameterA t) (parameterB z)

def certAt (k : ℕ) (z t : ℂ) : ℂ :=
  2 * certificate (parameterX k t) (parameterA t) (parameterB z)

def perturbed (k : ℕ) (z t : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, stepAt j z t

def partialSeries (k : ℕ) (z t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, (6 * (j : ℂ) + 1) * perturbed j z t

lemma parameterX_succ (k : ℕ) (t : ℂ) : parameterX (k+1) t = parameterX k t + 1 := by
  simp [parameterX]
  ring

lemma ev_ne_zero {f : ℂ → ℂ} (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), f t ≠ 0 :=
  hf.eventually_ne h0

lemma shift_domain (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      parameterX k t - parameterB z ≠ 0 ∧
      parameterX k t - parameterB z - 1 ≠ 0 ∧
      parameterX k t + 1 - parameterB z ≠ 0 ∧
      parameterX k t + 1 ≠ 0 ∧
      parameterX k t + (1 + parameterA t + parameterB z) / 2 ≠ 0 ∧
      parameterX k t + (2 + parameterA t - parameterB z) / 2 ≠ 0 ∧
      parameterX k t + (parameterA t - parameterB z) / 2 ≠ 0 ∧
      parameterX k t + (1 + parameterA t + parameterB z) / 2 + 1 ≠ 0 ∧
      parameterA t + 3 * parameterB z + 1 ≠ 0 := by
  have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  repeat' apply Filter.Eventually.and
  all_goals
    apply ev_ne_zero (by simp only [parameterX, parameterA, parameterB]; fun_prop)
    dsimp [parameterX, parameterA, parameterB]
  all_goals
    first
    | simp only [zero_div, sub_zero] <;> exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity)
    | intro e
      have ei := congrArg Complex.im e
      simp [Complex.mul_im] at ei
      apply hz
      linarith

lemma perturbed_shift (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    (fun t => shiftAt 0 z t * perturbed k (z+2) t) =ᶠ[𝓝 (0 : ℂ)]
      fun t => shiftAt k z t * perturbed k z t := by
  induction k with
  | zero => simp [perturbed]
  | succ k ih =>
    filter_upwards [ih, shift_domain k hz] with t he hd
    simp only [perturbed, Finset.prod_range_succ]
    change shiftAt 0 z t * (perturbed k (z+2) t * stepAt k (z+2) t) =
      shiftAt (k+1) z t * (perturbed k z t * stepAt k z t)
    rw [← mul_assoc, he]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _⟩ := hd
    have hr := stepRatio_shift_identity _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have hb : parameterB (z+2) = parameterB z + 2 := by unfold parameterB; ring
    simp only [stepAt, shiftAt, parameterX_succ, hb] at *
    linear_combination -perturbed k z t * hr

lemma partial_shift (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    (fun t => shiftAt 0 z t * partialSeries k (z+2) t - scaleAt z t * partialSeries k z t) =ᶠ[𝓝 (0 : ℂ)]
      fun t => certAt k z t * perturbed k z t - certAt 0 z t := by
  induction k with
  | zero => simp [partialSeries, perturbed]
  | succ k ih =>
    filter_upwards [ih, perturbed_shift k hz, shift_domain k hz] with t hi hp hd
    simp only [partialSeries, Finset.sum_range_succ] at ⊢
    change shiftAt 0 z t * (partialSeries k (z+2) t + (6 * (k : ℂ) + 1) * perturbed k (z+2) t) -
        scaleAt z t * (partialSeries k z t + (6 * (k : ℂ) + 1) * perturbed k z t) =
      certAt (k+1) z t * perturbed (k+1) z t - certAt 0 z t
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _, _, h₉⟩ := hd
    have hr := certificate_identity _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₉
    have hw : 2 * (3 * parameterX k t + parameterA t) = 6 * (k : ℂ) + 1 := by
      unfold parameterX parameterA
      ring
    rw [show perturbed (k+1) z t = perturbed k z t * stepAt k z t from
      Finset.prod_range_succ _ _]
    simp only [certAt, parameterX_succ, scaleAt, stepAt, shiftAt] at *
    linear_combination hi + (6 * (k : ℂ) + 1) * hp +
      2 * perturbed k z t * hr - perturbed k z t *
        (shiftRatio (parameterX k t) (parameterA t) (parameterB z) -
          shiftScale (parameterA t) (parameterB z)) * hw


/-! ## Derivatives of the factors and the certificate -/

lemma deriv_rewrite {f g : ℂ → ℂ} {d e : ℂ} (h : HasDerivAt f d 0)
    (hf : g = f) (hd : e = d) : HasDerivAt g e 0 := by
  rw [hf, hd]
  exact h

lemma linear_hasDeriv (a b : ℂ) :
    HasDerivAt (fun t : ℂ => a + b * t) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).const_add a

lemma linearRatio_hasDeriv {a b c d : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℂ => (a + b * t) / (c + d * t))
      ((a / c) * (b / a - d / c)) 0 := by
  have hh := (linear_hasDeriv a b).div (linear_hasDeriv c d) (by simpa using hc)
  simp only [mul_zero, add_zero] at hh
  have he : (b * c - a * d) / c ^ 2 = (a / c) * (b / a - d / c) := by
    field_simp [ha, hc]
  rw [← he]
  exact hh

lemma stepAt_factors (k : ℕ) (z t : ℂ) :
    stepAt k z t =
      (((k : ℂ) + 1/2 + t) / ((k : ℂ) + 1 - t/2)) *
      (((k : ℂ) + 1/2 + z - t/2) / (2 * (k : ℂ) + 2 + z + t/2)) *
      (((k : ℂ) + 1/2 - z - t/2) / (2 * (k : ℂ) + 2 - z + t/2)) := by
  unfold stepAt stepRatio parameterX parameterA parameterB
  have ha : (k : ℂ) - t / 2 + (1 / 2 + 3 * t / 2) = (k : ℂ) + 1/2 + t := by ring
  have hb : (k : ℂ) - t / 2 + (1 / 2 + z) = (k : ℂ) + 1/2 + z - t/2 := by ring
  have hc : (k : ℂ) - t / 2 + 1 - (1 / 2 + z) = (k : ℂ) + 1/2 - z - t/2 := by ring
  have hd : (k : ℂ) - t/2 + 1 = (k : ℂ) + 1 - t/2 := by ring
  have he : (k : ℂ) - t/2 + (1 + (1 / 2 + 3 * t / 2) + (1 / 2 + z)) / 2 =
      (2 * (k : ℂ) + 2 + z + t/2) / 2 := by ring
  have hf : (k : ℂ) - t/2 + (2 + (1 / 2 + 3 * t / 2) - (1 / 2 + z)) / 2 =
      (2 * (k : ℂ) + 2 - z + t/2) / 2 := by ring
  rw [ha, hb, hc, hd, he, hf, div_mul_div_comm, div_mul_div_comm]
  congr 1
  ring

lemma stepAt_zero (k : ℕ) (z : ℂ) :
    stepAt k z 0 = (((k : ℂ) + 1 / 2) / ((k : ℂ) + 1)) * fac k z := by
  rw [stepAt_factors]
  unfold fac
  simp only [zero_div, add_zero, sub_zero, mul_assoc]
  rw [div_mul_div_comm]
  congr 2 <;> ring

lemma perturbed_zero (k : ℕ) (z : ℂ) : perturbed k z 0 = W k z := by
  induction k with
  | zero => simp [perturbed]
  | succ k ih =>
    rw [W_succ, show perturbed (k+1) z 0 = perturbed k z 0 * stepAt k z 0 from
      Finset.prod_range_succ _ _, ih, stepAt_zero]
    ring

lemma signed_pair (a z : ℂ) (ha : a + z ≠ 0) (hb : a - z ≠ 0) :
    (1/2 : ℂ) / (a + z) + (1/2 : ℂ) / (a - z) = a / (a^2-z^2) := by
  rw [show a^2-z^2 = (a+z)*(a-z) by ring]
  field_simp [ha, hb]
  ring

lemma stepAt_deriv (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (stepAt k z) (stepAt k z 0 * (Lsum (k+1) z - Lsum k z)) 0 := by
  let a : ℂ := (k : ℂ) + 1 / 2
  let b : ℂ := (k : ℂ) + 1
  have ha : a ≠ 0 := by
    have hh : a = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by simp [a]
    rw [hh]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : b ≠ 0 := by
    have hh : b = (((k : ℝ) + 1 : ℝ) : ℂ) := by simp [b]
    rw [hh]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h₁ : a + z ≠ 0 := by
    intro e
    simpa [a, hz] using congrArg Complex.im e
  have h₂ : a - z ≠ 0 := by
    intro e
    simpa [a, hz] using congrArg Complex.im e
  have h₃ : 2*b + z ≠ 0 := by
    intro e
    simpa [b, Complex.mul_im, hz] using congrArg Complex.im e
  have h₄ : 2*b - z ≠ 0 := by
    intro e
    simpa [b, Complex.mul_im, hz] using congrArg Complex.im e
  have he : ∀ t : ℂ, stepAt k z t =
      ((a + 1*t) / (b + (-1/2)*t)) *
      ((a + z + (-1/2)*t) / (2*b + z + (1/2)*t)) *
      ((a - z + (-1/2)*t) / (2*b - z + (1/2)*t)) := by
    intro t
    rw [stepAt_factors]
    dsimp [a, b]
    ring_nf
  have hh := (((linearRatio_hasDeriv (b := 1) (d := -1/2) ha hb).mul
    (linearRatio_hasDeriv (b := -1/2) (d := 1/2) h₁ h₃)).mul
    (linearRatio_hasDeriv (b := -1/2) (d := 1/2) h₂ h₄))
  have hp := signed_pair a z h₁ h₂
  have hq := signed_pair (2*b) z h₃ h₄
  have hq' : (2 * b) / ((2 * b)^2 - z^2) = b / (2 * (b^2 - z^2/4)) := by
    rw [show (2*b)^2 - z^2 = 2 * (2 * (b^2 - z^2/4)) by ring, mul_div_mul_left _ _ two_ne_zero]
  rw [hq'] at hq
  have hv : stepAt k z 0 * (Lsum (k+1) z - Lsum k z) =
      (a / b * (1 / a - (-1/2) / b) * ((a+z)/(2*b+z)) +
        a / b * (((a+z)/(2*b+z)) * ((-1/2)/(a+z) - (1/2)/(2*b+z)))) * ((a-z)/(2*b-z)) +
        (a/b * ((a+z)/(2*b+z))) * (((a-z)/(2*b-z)) * ((-1/2)/(a-z) - (1/2)/(2*b-z))) := by
    rw [he 0, Lsum_succ k hz]
    simp only [mul_zero, add_zero]
    change a/b * ((a+z)/(2*b+z)) * ((a-z)/(2*b-z)) *
      (-(a/(a^2-z^2)) + 1/a - b/(2*(b^2-z^2/4)) + 1/(2*b)) = _
    rw [← hp, ← hq]
    ring
  rw [hv, show stepAt k z = fun t => _ from funext he]
  simp only [Pi.mul_apply, mul_zero, add_zero] at hh
  exact hh

def Wprime (k : ℕ) (z : ℂ) : ℂ := -z^2 * WM k z

lemma perturbed_deriv (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (perturbed k z) (Wprime k z) 0 := by
  have hw (j : ℕ) : Wprime j z = W j z * Lsum j z := by
    rw [Wprime, WM_eq_W_mul_Msum j hz, Lsum]
    ring
  induction k with
  | zero =>
    rw [show perturbed 0 z = fun _ => 1 from funext (fun t => by simp [perturbed])]
    simpa [Wprime] using (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  | succ k ih =>
    have hh := ih.mul (stepAt_deriv k hz)
    rw [perturbed_zero, hw] at hh
    have hf : perturbed (k+1) z = perturbed k z * stepAt k z := by
      ext t
      exact Finset.prod_range_succ _ _
    have hd : Wprime (k+1) z =
        W k z * Lsum k z * stepAt k z 0 + W k z * (stepAt k z 0 * (Lsum (k+1) z - Lsum k z)) := by
      rw [hw, W_succ, stepAt_zero]
      ring
    rw [hf, hd]
    exact hh

def partialDerivative (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, (6 * (j : ℂ) + 1) * Wprime j z

lemma partialSeries_zero (k : ℕ) (z : ℂ) :
    partialSeries k z 0 = ∑ j ∈ Finset.range k, (6 * (j : ℂ) + 1) * W j z := by
  simp [partialSeries, perturbed_zero]

lemma partialSeries_deriv (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (partialSeries k z) (partialDerivative k z) 0 := by
  unfold partialSeries partialDerivative
  exact HasDerivAt.fun_sum fun j _ => (perturbed_deriv j hz).const_mul _

def shiftLog (z : ℂ) : ℂ :=
  -1/(z+1/2) - 1/(z+3/2) - (1/2)/z - (1/2)/(z+2)

lemma shift_start_factors (z t : ℂ) :
    shiftAt 0 z t =
      ((z+1/2+(-1/2)*t) / (-z-1/2+(-1/2)*t)) *
      ((z+3/2+(-1/2)*t) / (-z-3/2+(-1/2)*t)) *
      ((-z/2+(1/4)*t) / (1+z/2+(1/4)*t)) := by
  unfold shiftAt shiftRatio parameterX parameterA parameterB
  norm_num only [Nat.cast_zero]
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1 <;> ring

lemma shift_start {z : ℂ} (hz : z.im ≠ 0) :
    shiftAt 0 z 0 = -z / (z+2) := by
  rw [shift_start_factors]
  simp only [mul_zero, add_zero]
  have h₁ : z+(1:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₂ : z+(3:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  rw [show -z-1/2 = -(z+1/2) by ring, show -z-3/2 = -(z+3/2) by ring]
  simp only [div_neg, div_self h₁, div_self h₂, neg_mul_neg, one_mul]
  rw [show 1+z/2 = (z+2)/2 by ring, div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma shift_start_deriv {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (shiftAt 0 z) ((-z / (z+2)) * shiftLog z) 0 := by
  have h₁ : z+(1:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₂ : z+(3:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₃ : -z-(1:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₄ : -z-(3:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₅ : -z/2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ne_zero_of_im_ne_zero hz)) two_ne_zero
  have h₆ : 1+z/2 ≠ 0 := by
    intro e
    have e' := congrArg Complex.im e
    simp at e'
    exact hz (by linarith)
  have hh := (((linearRatio_hasDeriv (b := -1/2) (d := -1/2) h₁ h₃).mul
    (linearRatio_hasDeriv (b := -1/2) (d := -1/2) h₂ h₄)).mul
    (linearRatio_hasDeriv (b := 1/4) (d := 1/4) h₅ h₆))
  simp only [Pi.mul_apply, mul_zero, add_zero] at hh
  have hN := shift_start (z := z) hz
  rw [shift_start_factors] at hN
  simp only [mul_zero, add_zero] at hN
  have he : (-1/2)/(z+1/2) - (-1/2)/(-z-1/2) +
      ((-1/2)/(z+3/2) - (-1/2)/(-z-3/2)) +
      ((1/4)/(-z/2) - (1/4)/(1+z/2)) = shiftLog z := by
    unfold shiftLog
    rw [show -z-1/2 = -(z+1/2) by ring, show -z-3/2 = -(z+3/2) by ring,
      show 1+z/2 = (z+2)/2 by ring]
    simp only [div_neg, neg_div, div_div_eq_mul_div]
    ring
  rw [show shiftAt 0 z = fun t => _ from funext (shift_start_factors z), ← hN, ← he]
  refine deriv_rewrite hh rfl ?_
  ring

lemma scale_factors (z t : ℂ) : scaleAt z t = (-(z+1)+(1/2)*t) / ((z+1)+(1/2)*t) := by
  unfold scaleAt shiftScale parameterA parameterB
  rw [show 1/2+3*t/2-3*(1/2+z)-2 = 3*(-(z+1)+(1/2)*t) by ring,
    show 1/2+3*t/2+3*(1/2+z)+1 = 3*((z+1)+(1/2)*t) by ring,
    mul_div_mul_left _ _ (by norm_num : (3:ℂ) ≠ 0)]

lemma scale_start {z : ℂ} (hz : z.im ≠ 0) : scaleAt z 0 = -1 := by
  have hz' : z+1 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  rw [scale_factors]
  simp only [mul_zero, add_zero, neg_div, div_self hz']

lemma scale_deriv {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (scaleAt z) (1 / (z + 1)) 0 := by
  have hz' : z+1 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  rw [show scaleAt z = fun t => _ from funext (scale_factors z)]
  have he : (-(z+1)/(z+1)) * ((1/2)/(-(z+1)) - (1/2)/(z+1)) = 1/(z+1) := by
    rw [neg_div, div_self hz', div_neg]
    ring
  rw [← he]
  exact linearRatio_hasDeriv (neg_ne_zero.mpr hz') hz'

def certCoeff (k : ℕ) (z : ℂ) : ℂ :=
  (-4 * (2*z+2) * (3*(k:ℂ)-3/2)) *
    (2*(k:ℂ)-z) / ((k:ℂ)-z-1/2) / ((k:ℂ)-z-3/2) / (3*(z+1))

def certLog (k : ℕ) (z : ℂ) : ℂ :=
  (1/2)/(2*(k:ℂ)-z) + (1/2)/((k:ℂ)-z-1/2) + (1/2)/((k:ℂ)-z-3/2) -
    (3/2)/(3*(z+1))

def certDerivative (k : ℕ) (z : ℂ) : ℂ :=
  (k : ℂ) * (certCoeff k z * certLog k z) - certCoeff k z / 2

lemma cert_factors (k : ℕ) (z t : ℂ) :
    certAt k z t =
      (-4 * (2*z+2) * (3*(k:ℂ)-3/2)) *
      ((k:ℂ)+(-1/2)*t) *
      ((2*(k:ℂ)-z+(1/2)*t) / ((k:ℂ)-z-1/2+(-1/2)*t)) *
      (1 / ((k:ℂ)-z-3/2+(-1/2)*t)) *
      (1 / (3*(z+1)+(3/2)*t)) := by
  unfold certAt certificate parameterX parameterA parameterB
  have e₁ : (k : ℂ)-t/2-(1/2+z) = (k:ℂ)-z-1/2+(-1/2)*t := by ring
  have e₂ : (k : ℂ)-t/2-(1/2+z)-1 = (k:ℂ)-z-3/2+(-1/2)*t := by ring
  have e₃ : 1/2+3*t/2+3*(1/2+z)+1 = 3*(z+1)+(3/2)*t := by ring
  rw [e₂, e₁, e₃]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

lemma cert_start (k : ℕ) (z : ℂ) : certAt k z 0 = (k : ℂ) * certCoeff k z := by
  rw [cert_factors]
  simp only [mul_zero, add_zero, certCoeff, div_eq_mul_inv, one_mul]
  ring

lemma cert_deriv (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (certAt k z) (certDerivative k z) 0 := by
  have h₁ : 2*(k:ℂ)-z ≠ 0 := by intro e; simpa [Complex.mul_im, hz] using congrArg Complex.im e
  have h₂ : (k:ℂ)-z-1/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₃ : (k:ℂ)-z-3/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₄ : 3*(z+1) ≠ 0 := mul_ne_zero (by norm_num) (by intro e; simpa [hz] using congrArg Complex.im e)
  have hh := ((((linear_hasDeriv (k:ℂ) (-1/2)).const_mul
      (-4*(2*z+2)*(3*(k:ℂ)-3/2))).mul
    (linearRatio_hasDeriv (b := 1/2) (d := -1/2) h₁ h₂)).mul
    (linearRatio_hasDeriv (b := 0) (d := -1/2) one_ne_zero h₃)).mul
    (linearRatio_hasDeriv (b := 0) (d := 3/2) one_ne_zero h₄)
  simp only [mul_zero, add_zero, Pi.mul_apply, zero_div, zero_sub] at hh
  rw [show certAt k z = fun t => _ from funext (cert_factors k z)]
  dsimp only [certDerivative, certCoeff, certLog]
  refine deriv_rewrite hh ?_ ?_
  · ext t
    simp only [Pi.mul_apply, zero_mul, add_zero]
  · ring

lemma cert_deriv_start {z : ℂ} (hz : z.im ≠ 0) :
    certDerivative 0 z = 2*z/((z+1/2)*(z+3/2)) := by
  have hz' : z+1 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₁ : z+(1:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  have h₂ : z+(3:ℂ)/2 ≠ 0 := by intro e; simpa [hz] using congrArg Complex.im e
  unfold certDerivative certCoeff
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_sub]
  rw [show -z-1/2 = -(z+1/2) by ring, show -z-3/2 = -(z+3/2) by ring,
    show 2*z+2 = 2*(z+1) by ring]
  generalize z+(1:ℂ)/2 = a at h₁ ⊢
  generalize z+(3:ℂ)/2 = b at h₂ ⊢
  generalize z+1 = c at hz' ⊢
  field_simp [h₁, h₂, hz']; ring


/-! ## Uniqueness for the unperturbed series -/

lemma strip_overlap {z : ℂ} (hl : -(3 : ℝ) / 2 < z.re) (hr : z.re < -(1 : ℝ) / 2) :
    z ∈ strip ∧ z + 2 ∈ strip := by
  simp only [mem_strip_iff, abs_lt, Complex.add_re, Complex.re_ofNat]
  constructor <;> constructor <;> linarith

lemma strip_periodic_of_nonreal (H : ℂ → ℂ) (hH : ContinuousOn H strip)
    (hs : ∀ z : ℂ, -(3 : ℝ) / 2 < z.re → z.re < -(1 : ℝ) / 2 → z.im ≠ 0 →
      H (z+2) = H z) :
    ∀ z : ℂ, -(3 : ℝ) / 2 < z.re → z.re < -(1 : ℝ) / 2 → H (z+2) = H z := by
  let U : Set ℂ := {z | -(3 : ℝ) / 2 < z.re} ∩ {z | z.re < -(1 : ℝ) / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hc : ContinuousOn (fun z => H (z + 2)) U :=
    hH.comp (by fun_prop) (fun _ hz => (strip_overlap hz.1 hz.2).2)
  have hc' : ContinuousOn H U := hH.mono (fun _ hz => (strip_overlap hz.1 hz.2).1)
  exact fun z hl hr => eq_on_of_im_ne_zero _ _ hU hc hc'
    (fun z hz hi => hs z hz.1 hz.2 hi) z ⟨hl, hr⟩

lemma strip_poly_bound (H : ℂ → ℂ) (hH : ContinuousOn H strip)
    (C : ℝ) (M : ℕ) (h : ∀ z, |z.re| ≤ 1 → 1 ≤ |z.im| →
      ‖H z‖ ≤ C * (1 + |z.im|) ^ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |z.re| ≤ 1 → ‖H z‖ ≤ B * (1 + |z.im|) ^ M := by
  let K : Set ℂ := {z | |z.re| ≤ 1} ∩ {z | |z.im| ≤ 1}
  have hK : IsClosed K := (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    have hzr : |z.re| ≤ 1 := hz.1
    have hzi : |z.im| ≤ 1 := hz.2
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hKs : K ⊆ strip := by
    intro z hz
    exact (show |z.re| ≤ 1 from hz.1).trans_lt (by norm_num)
  obtain ⟨A, hA⟩ := (Metric.isCompact_of_isClosed_isBounded hK hbd).exists_bound_of_continuousOn
    (hH.mono hKs)
  let B := max (max A C) 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B, hB, fun z hz => ?_⟩
  by_cases hi : 1 ≤ |z.im|
  · exact (h z hz hi).trans (mul_le_mul_of_nonneg_right
      ((le_max_right A C).trans (le_max_left _ _)) (by positivity))
  · have hb := (hA z ⟨hz, le_of_not_ge hi⟩).trans
      ((le_max_left A C).trans (le_max_left (max A C) 0))
    have ht : 1 ≤ (1 + |z.im|) ^ M := one_le_pow₀ (by linarith [abs_nonneg z.im])
    exact hb.trans (le_mul_of_one_le_right hB ht)

lemma zcot_poly_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |z.re| ≤ 1 → ‖zcot z‖ ≤ C * (1 + |z.im|) := by
  obtain ⟨C, hC, h⟩ := strip_poly_bound zcot differentiableOn_zcot.continuousOn 4 1
    (fun z hz hi => by
      rw [pow_one]
      linarith [norm_zcot_le_four_mul_norm hi, Complex.norm_le_abs_re_add_abs_im z])
  exact ⟨C, hC, by simpa only [pow_one] using h⟩

lemma S0_half : S0 (1/2) = 1 := by
  have hw (k : ℕ) : W (k+1) (1/2) = 0 := by
    unfold W
    have : fac 0 (1/2) = 0 := by simp [fac]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k)) (by exact this), mul_zero]
  unfold S0
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hw, mul_zero]

lemma dslope_zero_of_even {f : ℂ → ℂ} (hd : DifferentiableAt ℂ f 0)
    (he : ∀ z, f (-z) = f z) : dslope f 0 0 = 0 := by
  rw [dslope_same]
  have hd' : HasDerivAt f (deriv f 0) ((-id : ℂ → ℂ) 0) := by simpa using hd.hasDerivAt
  have hh := hd'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).neg)
  have hneg : HasDerivAt f (-deriv f 0) 0 := by
    simpa [Function.comp_def, id, he] using hh
  have heq := hd.hasDerivAt.unique hneg
  linear_combination heq / 2

lemma S0_value (hs : ∀ {z : ℂ}, z ∈ strip → z+2 ∈ strip → z.im ≠ 0 →
    S0 (z+2) / (z+2) = S0 z/z) :
    ∀ z ∈ strip, S0 z = zcot z := by
  let c := S0 0 / zcot 0
  let p := fun z => S0 z - c * zcot z
  have hp0 : p 0 = 0 := by simp [p, c]
  have hp_diff : DifferentiableOn ℂ p strip :=
    differentiableOn_S0.sub (differentiableOn_zcot.const_mul _)
  have h0 : (0 : ℂ) ∈ strip := by norm_num [mem_strip_iff]
  let H := dslope p 0
  have hD : DifferentiableOn ℂ H strip :=
    (Complex.differentiableOn_dslope (isOpen_strip.mem_nhds h0)).2 hp_diff
  have hH0 : H 0 = 0 := dslope_zero_of_even
    (hp_diff.differentiableAt (isOpen_strip.mem_nhds h0))
    (fun z => by simp [p, S0_neg, zcot_neg])
  have hH {z : ℂ} (hz : z ≠ 0) : H z = p z / z := by
    change dslope p 0 z = p z / z
    simp [dslope_of_ne _ hz, slope_def_field, hp0]
  have hper : ∀ z : ℂ, -(3 : ℝ) / 2 < z.re → z.re < -(1 : ℝ) / 2 → H (z+2) = H z :=
    strip_periodic_of_nonreal H hD.continuousOn (fun z hl hr hi => by
      have hz := ne_zero_of_im_ne_zero hi
      have hz2 : z+2 ≠ 0 := ne_zero_of_im_ne_zero (by simpa using hi)
      have hd := strip_overlap hl hr
      rw [hH hz2, hH hz]
      dsimp [p]
      simp only [sub_div, mul_div_assoc, hs hd.1 hd.2 hi, zcot_shift hz hz2])
  obtain ⟨A, hA, hAB⟩ := poly_bound_S0_and_f_tilde
  obtain ⟨B, hB, hBB⟩ := zcot_poly_bound
  obtain ⟨C, hC, hCB⟩ := strip_poly_bound H hD.continuousOn (A + ‖c‖*B) 2
    (fun z hzr hzi => by
      have hzn : 1 ≤ ‖z‖ := hzi.trans (Complex.abs_im_le_norm z)
      have hz : z ≠ 0 := by intro e; rw [e, norm_zero] at hzn; norm_num at hzn
      rw [hH hz, norm_div]
      calc
        ‖p z‖ / ‖z‖ ≤ ‖p z‖ := (div_le_iff₀ (by linarith)).2 (le_mul_of_one_le_right (norm_nonneg _) hzn)
        _ ≤ ‖S0 z‖ + ‖c‖ * ‖zcot z‖ := by simpa [p, norm_mul] using norm_sub_le (S0 z) (c * zcot z)
        _ ≤ A * (1 + |z.im|)^2 + ‖c‖ * (B * (1 + |z.im|)) := by
          exact add_le_add (hAB z hzr).1 (mul_le_mul_of_nonneg_left (hBB z hzr) (norm_nonneg _))
        _ ≤ (A + ‖c‖*B) * (1 + |z.im|)^2 := by
          have ht : 1 + |z.im| ≤ (1 + |z.im|)^2 := by
            nlinarith [sq_nonneg |z.im|, abs_nonneg z.im]
          linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg c) hB)])
  have hzero := strip_periodic_eq_zero H hD hper ⟨C, 2, hC, hCB⟩ hH0
  have heq : ∀ z ∈ strip, S0 z = c * zcot z := by
    intro z hz
    by_cases hz0 : z = 0
    · exact sub_eq_zero.mp (hz0 ▸ hp0)
    · exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((hH hz0).symm.trans (hzero z hz))).resolve_right hz0)
  have hhalf : (1/2 : ℂ) ∈ strip := by norm_num [mem_strip_iff, Complex.div_re]
  have hcot : zcot (1/2) = 1 := by
    rw [zcot_eq_two_mul_cot (by norm_num : (1/2 : ℂ) ≠ 0)]
    rw [show (Real.pi : ℂ) * (1/2) / 2 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hr : ((√2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [div_self hr]
    norm_num
  have hc : c = 1 := by
    have hh := heq (1/2) hhalf
    rw [S0_half, hcot, mul_one] at hh
    exact hh.symm
  simpa [hc] using heq

lemma zcot_div_linear_diff {w : ℂ} (hw : w ∈ strip) :
    DifferentiableOn ℂ (dslope zcot w) strip :=
  (Complex.differentiableOn_dslope (isOpen_strip.mem_nhds hw)).2 differentiableOn_zcot

def cotQuotient : ℂ → ℂ := fun z => -dslope (dslope zcot 1) (-1) z

lemma one_mem_strip : (1 : ℂ) ∈ strip := by norm_num [mem_strip_iff]
lemma neg_one_mem_strip : (-1 : ℂ) ∈ strip := by norm_num [mem_strip_iff]

lemma differentiableOn_cotQuotient : DifferentiableOn ℂ cotQuotient strip :=
  ((Complex.differentiableOn_dslope (isOpen_strip.mem_nhds neg_one_mem_strip)).2
    (zcot_div_linear_diff one_mem_strip)).neg

lemma cotQuotient_eq {z : ℂ} (h₁ : z ≠ 1) (h₂ : z ≠ -1) :
    cotQuotient z = zcot z / (1 - z^2) := by
  have hn : (-1 : ℂ) ≠ 1 := by norm_num
  simp only [cotQuotient, dslope_of_ne _ h₂, dslope_of_ne _ h₁, dslope_of_ne _ hn,
    slope_def_field, zcot_one, zcot_neg_one, sub_zero, zero_div]
  rw [div_div, show 1 - z^2 = -((z-1)*(z- -1)) by ring, div_neg_eq_neg_div]


/-! ## Shift identities for paired inverse powers -/

def pairBase (a : ℝ) (n : ℕ) : ℂ := ((2 * (n : ℝ) + a : ℝ) : ℂ)

def pairTerm (a : ℝ) (d n : ℕ) (z : ℂ) : ℂ :=
  1 / ((pairBase a n)^d * ((pairBase a n)^2 - z^2))

def pairSum (a : ℝ) (d : ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, pairTerm a d n z

lemma pairBase_succ (a : ℝ) (n : ℕ) : pairBase a (n+1) = pairBase a n + 2 := by
  simp [pairBase]
  ring

lemma pairTerm_tail (a : ℝ) (d n : ℕ) (z : ℂ) :
    pairTerm a d (n+1) z = pairTerm (a+2) d n z := by
  unfold pairTerm
  rw [show pairBase a (n+1) = pairBase (a+2) n by simp [pairBase]; ring]

lemma pair_norm_bound (a M : ℝ) (ha : 1 ≤ a) (hM : M < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re| ≤ M → ∀ d n : ℕ,
      ‖pairTerm a d n z‖ ≤ B * (1 / ((n : ℝ) + 1)^2) := by
  let δ : ℝ := min 1 (a-M)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  refine ⟨1/δ^2, by positivity, fun z hz d n => ?_⟩
  let c : ℝ := 2 * (n : ℝ) + a
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ a-M := min_le_right _ _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hsmall : δ * ((n : ℝ)+1) ≤ c - M := by
    dsimp [c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ₁) hn]
  have hpos : 0 < δ * ((n : ℝ)+1) := by positivity
  have h₁ : δ*((n : ℝ)+1) ≤ ‖(c : ℂ) + z‖ := by
    have hr := Complex.re_le_norm ((c : ℂ) + z)
    simp at hr
    linarith [(abs_le.mp hz).1]
  have h₂ : δ*((n : ℝ)+1) ≤ ‖(c : ℂ) - z‖ := by
    have hr := Complex.re_le_norm ((c : ℂ) - z)
    simp at hr
    linarith [(abs_le.mp hz).2]
  have hb : (δ*((n : ℝ)+1))^2 ≤ ‖(c : ℂ)^2 - z^2‖ := by
    rw [show (c : ℂ)^2-z^2 = ((c : ℂ)+z)*((c : ℂ)-z) by ring, norm_mul, pow_two]
    exact mul_le_mul h₁ h₂ hpos.le (norm_nonneg _)
  have hpow : 1 ≤ ‖(c : ℂ)‖^d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact one_le_pow₀ hc
  change ‖1 / ((c : ℂ)^d * ((c : ℂ)^2-z^2))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, norm_pow]
  calc
    1 / (‖(c : ℂ)‖^d * ‖(c : ℂ)^2-z^2‖) ≤ 1 / (δ*((n : ℝ)+1))^2 := by
      exact one_div_le_one_div_of_le (by positivity)
        (hb.trans (le_mul_of_one_le_left (norm_nonneg _) hpow))
    _ = _ := by rw [mul_pow, one_div_mul_one_div]

lemma summable_inverse_square_succ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs

lemma pair_summable_of_abs_re (a : ℝ) (d : ℕ) {z : ℂ} (ha : 1 ≤ a) (hz : |z.re| < a) :
    Summable (fun n : ℕ => pairTerm a d n z) := by
  obtain ⟨B, _, hB⟩ := pair_norm_bound a |z.re| ha hz
  exact Summable.of_norm_bounded (summable_inverse_square_succ.mul_left B)
    (fun n => hB z le_rfl d n)

lemma pair_summable (a : ℝ) (d : ℕ) {z : ℂ} (ha : 3/2 ≤ a) (hz : z ∈ strip) :
    Summable (fun n : ℕ => pairTerm a d n z) :=
  pair_summable_of_abs_re a d (by linarith) ((mem_strip_iff z).1 hz |>.trans_le ha)

lemma pair_summable_one (d : ℕ) {z : ℂ} (hz : z ∈ strip) :
    Summable (fun n : ℕ => pairTerm 1 d n z) := by
  apply (summable_nat_add_iff 1).1
  simpa only [pairTerm_tail, show (1 : ℝ)+2=3 by norm_num] using pair_summable 3 d (by norm_num) hz

lemma pairSum_one_eq (d : ℕ) {z : ℂ} (hz : z ∈ strip) :
    pairSum 1 d z = pairTerm 1 d 0 z + pairSum 3 d z := by
  unfold pairSum
  rw [(pair_summable_one d hz).tsum_eq_zero_add]
  simp only [pairTerm_tail, show (1 : ℝ)+2=3 by norm_num]

lemma differentiableOn_pairSum (a : ℝ) (d : ℕ) (ha : 3/2 ≤ a) :
    DifferentiableOn ℂ (pairSum a d) strip := by
  intro z hz
  let M := (|z.re| + a) / 2
  have hm : |z.re| < a := (mem_strip_iff z).1 hz |>.trans_le ha
  have hm' : M < a := by dsimp [M]; linarith
  let U : Set ℂ := { w | |w.re| < M }
  have ho : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hzU : z ∈ U := by change |z.re| < M; dsimp [M]; linarith
  obtain ⟨B, _, hB⟩ := pair_norm_bound a M (by linarith) hm'
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (pairTerm a d n) U := by
    intro n w hw
    have hw' : |w.re| < a := (show |w.re| < M from hw).trans hm'
    let c : ℝ := 2 * (n:ℝ) + a
    have hc : a ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < ‖(c : ℂ)^2-w^2‖ := by
      have h := norm_sub_sq_ge_of_re (c := c) (hw'.trans_le hc)
      have hr : 0 < c ^ 2 - w.re ^ 2 := by
        have h₁ : |w.re| < c := hw'.trans_le hc
        nlinarith [sq_abs w.re, abs_nonneg w.re]
      exact hr.trans_le h
    have hne : (pairBase a n)^d * ((pairBase a n)^2-w^2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith : c ≠ 0)))
        (norm_pos_iff.mp hden)
    exact (DifferentiableAt.div (differentiableAt_const (1 : ℂ))
      (by fun_prop : DifferentiableAt ℂ (fun u : ℂ =>
        (pairBase a n)^d * ((pairBase a n)^2-u^2)) w) hne).differentiableWithinAt
  have he : DifferentiableOn ℂ (pairSum a d) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_inverse_square_succ.mul_left B) hd ho
      (fun n w hw => hB w (show |w.re| < M from hw).le d n)
  exact (he.differentiableAt (ho.mem_nhds hzU)).differentiableWithinAt

lemma pair_bounded (a : ℝ) (d : ℕ) (ha : 3/2 ≤ a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖pairSum a d z‖ ≤ B := by
  obtain ⟨C, hC, hbound⟩ := pair_norm_bound a 1 (by linarith) (by linarith)
  let g : ℕ → ℝ := fun n => C * (1 / ((n : ℝ)+1)^2)
  have hg : Summable g := summable_inverse_square_succ.mul_left C
  refine ⟨∑' n, g n, tsum_nonneg (fun n => by dsimp [g]; positivity), fun z hz => ?_⟩
  have hs := Summable.of_norm_bounded hg (fun n => hbound z hz d n)
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun n => hbound z hz d n) hg)

lemma tendsto_linear_inv (a : ℝ) (ha : 0 < a) (b : ℂ) :
    Tendsto (fun n : ℕ => ((a : ℂ) * (n : ℂ) + b)⁻¹) atTop (𝓝 0) := by
  refine Filter.tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp ?_)
  refine tendsto_atTop_mono (fun n => Complex.re_le_norm _) ?_
  have h : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => a * (n : ℝ) + b.re) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [tendsto_atTop.1 h (u-b.re)] with n hn
    linarith
  simpa [Complex.mul_re] using hh

def shiftedPair (sign : ℂ) (a : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (pairBase a n + z)⁻¹ + sign * (pairBase a n - z)⁻¹ -
    (1+sign) * (pairBase a n)⁻¹

lemma shiftedPair_shift (sign : ℂ) (a : ℝ) {z : ℂ}
    (h₁ : Summable (fun n : ℕ => shiftedPair sign a n z))
    (h₂ : Summable (fun n : ℕ => shiftedPair sign a n (z+2))) :
    (∑' n, shiftedPair sign a n (z+2)) - (∑' n, shiftedPair sign a n z) =
      -((a : ℂ)+z)⁻¹ + sign * ((a : ℂ)-z-2)⁻¹ := by
  let A (n : ℕ) := (pairBase a n+z)⁻¹
  let B (n : ℕ) := (pairBase a n-z-2)⁻¹
  have hA : Tendsto A atTop (𝓝 0) := by
    refine (tendsto_linear_inv 2 (by norm_num) ((a : ℂ)+z)).congr (fun n => ?_)
    apply congrArg Inv.inv
    simp [pairBase]
    ring
  have hB : Tendsto B atTop (𝓝 0) := by
    refine (tendsto_linear_inv 2 (by norm_num) ((a : ℂ)-z-2)).congr (fun n => ?_)
    apply congrArg Inv.inv
    simp [pairBase]
    ring
  have hh (n : ℕ) : (∑ j ∈ range n, shiftedPair sign a j (z+2)) -
      (∑ j ∈ range n, shiftedPair sign a j z) =
      (A n - A 0) - sign * (B n - B 0) := by
    rw [← sum_sub_distrib, ← sum_range_sub A n, ← sum_range_sub B n, mul_sum, ← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold shiftedPair A B
    rw [pairBase_succ]
    rw [show pairBase a j + (z+2) = pairBase a j + 2 + z by ring,
      show pairBase a j - (z+2) = pairBase a j-z-2 by ring,
      show pairBase a j + 2-z-2 = pairBase a j-z by ring]
    ring
  have hlim := (hA.sub (tendsto_const_nhds (x := A 0))).sub
    ((hB.sub (tendsto_const_nhds (x := B 0))).const_mul sign)
  have he := tendsto_nhds_unique (h₂.hasSum.tendsto_sum_nat.sub h₁.hasSum.tendsto_sum_nat)
    (hlim.congr (fun n => (hh n).symm))
  simpa [A, B, pairBase, mul_neg, sub_neg_eq_add] using he

lemma shiftedPair_forms (a : ℝ) (ha : 1 ≤ a) (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    shiftedPair 1 a n z = 2*z^2*pairTerm a 1 n z ∧
    shiftedPair (-1) a n z = -2*z*pairTerm a 0 n z := by
  let c := pairBase a n
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    linarith [Nat.cast_nonneg (α := ℝ) n] : 2*(n:ℝ)+a ≠ 0)
  have h₁ : c+z ≠ 0 := by intro e; simpa [c, pairBase, hz] using congrArg Complex.im e
  have h₂ : c-z ≠ 0 := by intro e; simpa [c, pairBase, hz] using congrArg Complex.im e
  change ((c+z)⁻¹ + 1*(c-z)⁻¹ - (1+1)*c⁻¹ =
    2*z^2*(1/(c^1*(c^2-z^2)))) ∧
    ((c+z)⁻¹ + (-1)*(c-z)⁻¹ - (1+(-1))*c⁻¹ =
      -2*z*(1/(c^0*(c^2-z^2))))
  rw [show c^2-z^2=(c+z)*(c-z) by ring]
  simp only [pow_one, pow_zero, one_mul]
  constructor <;> field_simp [hc, h₁, h₂] <;> ring

def symPairSum (a : ℝ) (z : ℂ) : ℂ := 2*z^2*pairSum a 1 z
def skewPairSum (a : ℝ) (z : ℂ) : ℂ := -2*z*pairSum a 0 z

lemma symPairSum_shift (a : ℝ) (ha : 1 ≤ a) {z : ℂ} (hi : z.im ≠ 0)
    (h₁ : Summable (fun n : ℕ => pairTerm a 1 n z))
    (h₂ : Summable (fun n : ℕ => pairTerm a 1 n (z+2))) :
    symPairSum a (z+2) - symPairSum a z = -((a : ℂ)+z)⁻¹ + ((a : ℂ)-z-2)⁻¹ := by
  have hj : (z+2).im ≠ 0 := by simpa using hi
  have hterm (w : ℂ) (hw : w.im ≠ 0) :
      (fun n => shiftedPair 1 a n w) = fun n : ℕ => 2*w^2*pairTerm a 1 n w :=
    funext fun n => (shiftedPair_forms a ha n hw).1
  have hs := shiftedPair_shift 1 a (by rw [hterm z hi]; exact h₁.mul_left _)
    (by rw [hterm (z+2) hj]; exact h₂.mul_left _)
  rw [hterm z hi, hterm (z+2) hj, tsum_mul_left, tsum_mul_left, one_mul] at hs
  exact hs

lemma skewPairSum_shift (a : ℝ) (ha : 1 ≤ a) {z : ℂ} (hi : z.im ≠ 0)
    (h₁ : Summable (fun n : ℕ => pairTerm a 0 n z))
    (h₂ : Summable (fun n : ℕ => pairTerm a 0 n (z+2))) :
    skewPairSum a (z+2) - skewPairSum a z = -((a : ℂ)+z)⁻¹ - ((a : ℂ)-z-2)⁻¹ := by
  have hj : (z+2).im ≠ 0 := by simpa using hi
  have hterm (w : ℂ) (hw : w.im ≠ 0) :
      (fun n => shiftedPair (-1) a n w) = fun n : ℕ => -2*w*pairTerm a 0 n w :=
    funext fun n => (shiftedPair_forms a ha n hw).2
  have hs := shiftedPair_shift (-1) a (by rw [hterm z hi]; exact h₁.mul_left _)
    (by rw [hterm (z+2) hj]; exact h₂.mul_left _)
  rw [hterm z hi, hterm (z+2) hj, tsum_mul_left, tsum_mul_left, neg_one_mul, ← sub_eq_add_neg] at hs
  exact hs


/-! ## Limits of the finite sums and certificates -/

open Asymptotics

def linearBound (k : ℕ) : ℝ := (k : ℝ) + 1

lemma affine_bigO (a b : ℂ) :
    (fun k : ℕ => a * (k : ℂ) + b) =O[atTop] linearBound := by
  refine IsBigO.of_bound (‖a‖ + ‖b‖) (Filter.Eventually.of_forall fun k => ?_)
  rw [linearBound, Real.norm_of_nonneg (by positivity)]
  calc
    ‖a * (k : ℂ) + b‖ ≤ ‖a‖ * (k : ℝ) + ‖b‖ := by simpa [norm_mul, Complex.norm_natCast] using norm_add_le (a*(k:ℂ)) b
    _ ≤ (‖a‖ + ‖b‖) * ((k:ℝ)+1) := by
      nlinarith [mul_nonneg (norm_nonneg b) (Nat.cast_nonneg (α := ℝ) k), norm_nonneg a]

lemma inverse_affine_bigO (a : ℝ) (ha : 0 < a) (b : ℂ) :
    (fun k : ℕ => ((a : ℂ) * (k : ℂ) + b)⁻¹) =O[atTop] (fun _ => (1 : ℝ)) :=
  isBigO_const_of_tendsto (tendsto_linear_inv a ha b) one_ne_zero

lemma linearBound_mono_pow {m n : ℕ} (hmn : m ≤ n) :
    (fun k => linearBound k ^ m) =O[atTop] (fun k => linearBound k ^ n) := by
  apply isBigO_of_le
  intro k
  have h : 1 ≤ linearBound k := by unfold linearBound; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ h hmn

lemma affine_bigO_one (a b : ℂ) :
    (fun k : ℕ => a * (k : ℂ) + b) =O[atTop] (fun k => linearBound k ^ 1) := by
  simpa only [pow_one] using affine_bigO a b

lemma coeff_bigO (z : ℂ) :
    (fun k : ℕ => certCoeff k z) =O[atTop] (fun k => linearBound k ^ 2) := by
  have h := ((((isBigO_const_one (F := ℝ) (-4 * (2*z+2)) (atTop : Filter ℕ)).mul
    (affine_bigO 3 (-3/2))).mul (affine_bigO 2 (-z))).mul
    (inverse_affine_bigO 1 (by norm_num) (-z-1/2))).mul
    ((inverse_affine_bigO 1 (by norm_num) (-z-3/2)).mul
      (isBigO_const_one (F := ℝ) ((3*(z+1))⁻¹) atTop))
  refine h.congr (fun k => ?_) (fun k => ?_)
  · simp only [certCoeff, Complex.ofReal_one, one_mul, sub_eq_add_neg, div_eq_mul_inv]
    ring
  · ring

lemma certLog_bigO (z : ℂ) :
    (fun k : ℕ => certLog k z) =O[atTop] (fun _ => (1 : ℝ)) := by
  have h₁ := (isBigO_const_one (F := ℝ) (1/2 : ℂ) (atTop : Filter ℕ)).mul
    (inverse_affine_bigO 2 (by norm_num) (-z))
  have h₂ := (isBigO_const_one (F := ℝ) (1/2 : ℂ) (atTop : Filter ℕ)).mul
    (inverse_affine_bigO 1 (by norm_num) (-z-1/2))
  have h₃ := (isBigO_const_one (F := ℝ) (1/2 : ℂ) (atTop : Filter ℕ)).mul
    (inverse_affine_bigO 1 (by norm_num) (-z-3/2))
  simp only [one_mul] at h₁ h₂ h₃
  have h := ((h₁.add h₂).add h₃).sub
    (isBigO_const_one (F := ℝ) ((3/2)/(3*(z+1))) atTop)
  refine h.congr (fun k => ?_) (fun _ => rfl)
  simp only [certLog, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul, sub_eq_add_neg, div_eq_mul_inv]
  ring_nf

lemma cert_bigO (z : ℂ) : (fun k : ℕ => certAt k z 0) =O[atTop] (fun k => linearBound k ^ 3) := by
  have h := (affine_bigO_one 1 0).mul (coeff_bigO z)
  refine h.congr (fun k => ?_) (fun k => ?_)
  · simp [cert_start]
  · ring

lemma cert_deriv_bigO (z : ℂ) :
    (fun k : ℕ => certDerivative k z) =O[atTop] (fun k => linearBound k ^ 3) := by
  have h := (affine_bigO_one 1 0).mul ((coeff_bigO z).mul (certLog_bigO z))
  have h₁ : (fun k : ℕ => (k : ℂ) * (certCoeff k z * certLog k z)) =O[atTop]
      (fun k => linearBound k ^ 3) := by
    refine h.congr (fun k => by simp) (fun k => by ring)
  have h₂ : (fun k : ℕ => certCoeff k z / 2) =O[atTop] (fun k => linearBound k ^ 2) := by
    have hh := (coeff_bigO z).mul (isBigO_const_one (F := ℝ) (2 : ℂ)⁻¹ atTop)
    simpa [div_eq_mul_inv] using hh
  exact h₁.sub (h₂.trans (linearBound_mono_pow (by decide)))

lemma linearBound_geom_tendsto (d : ℕ) :
    Tendsto (fun k => linearBound k ^ d * ((1 : ℝ)/2)^k) atTop (𝓝 0) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
    (r := (1:ℝ)/2) (by norm_num)
  apply Summable.tendsto_atTop_zero
  have h := ((summable_nat_add_iff 1).2 hs).mul_left (2:ℝ)
  refine h.congr (fun n => ?_)
  simp only [linearBound, Nat.cast_add, Nat.cast_one, pow_succ (n := n)]
  ring

lemma W_bigO {z : ℂ} (hz : z ∈ strip) :
    (fun k => W k z) =O[atTop] (fun k : ℕ => ((1 : ℝ)/2)^k) := by
  obtain ⟨C, _, hC⟩ := uniform_bound_W_WM ((mem_strip_iff z).1 hz)
    (abs_nonneg z.re) (abs_nonneg z.im)
  refine IsBigO.of_bound C (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (hC k z le_rfl le_rfl).1

lemma Wprime_bigO {z : ℂ} (hz : z ∈ strip) :
    (fun k => Wprime k z) =O[atTop] (fun k : ℕ => linearBound k ^ 1 * ((1 : ℝ)/2)^k) := by
  obtain ⟨C, hC₀, hC⟩ := uniform_bound_W_WM ((mem_strip_iff z).1 hz)
    (abs_nonneg z.re) (abs_nonneg z.im)
  refine IsBigO.of_bound (‖-z^2‖*C) (Filter.Eventually.of_forall fun k => ?_)
  rw [Wprime, norm_mul, Real.norm_of_nonneg (by unfold linearBound; positivity), linearBound, pow_one]
  calc
    ‖-z^2‖ * ‖WM k z‖ ≤ ‖-z^2‖ * (C * (k:ℝ) * ((1:ℝ)/2)^k) :=
      mul_le_mul_of_nonneg_left (hC k z le_rfl le_rfl).2 (norm_nonneg _)
    _ ≤ ‖-z^2‖ * (C * ((k:ℝ)+1) * ((1:ℝ)/2)^k) := by gcongr; linarith
    _ = _ := by ring

lemma cert_product_tendsto {z : ℂ} (hz : z ∈ strip) :
    Tendsto (fun k : ℕ => certAt k z 0 * W k z) atTop (𝓝 0) :=
  ((cert_bigO z).mul (W_bigO hz)).trans_tendsto (linearBound_geom_tendsto 3)

lemma cert_derivative_tendsto {z : ℂ} (hz : z ∈ strip) :
    Tendsto (fun k : ℕ => certDerivative k z * W k z + certAt k z 0 * Wprime k z) atTop (𝓝 0) := by
  have hl := ((cert_deriv_bigO z).mul (W_bigO hz)).trans_tendsto (linearBound_geom_tendsto 3)
  have h := (cert_bigO z).mul (Wprime_bigO hz)
  have h' : (fun k => linearBound k ^ 3 * (linearBound k ^ 1 * ((1:ℝ)/2)^k)) =
      (fun k => linearBound k ^ 4 * ((1:ℝ)/2)^k) := by ext k; ring
  rw [h'] at h
  simpa only [add_zero] using hl.add (h.trans_tendsto (linearBound_geom_tendsto 4))

lemma tendsto_partialSeries_zero {z : ℂ} (hz : z ∈ strip) :
    Tendsto (fun k => partialSeries k z 0) atTop (𝓝 (S0 z)) := by
  simpa only [partialSeries_zero, S0] using (summable_S0_term hz).hasSum.tendsto_sum_nat

lemma tendsto_partialDerivative {z : ℂ} (hz : z ∈ strip) :
    Tendsto (fun k => partialDerivative k z) atTop (𝓝 (-z^2 * f_tilde z)) := by
  have h := (summable_f_tilde_term hz).hasSum.tendsto_sum_nat.const_mul (-z^2)
  unfold f_tilde
  convert h using 1
  ext k
  unfold partialDerivative Wprime
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma S0_shift {z : ℂ} (hz : z ∈ strip) (hz₂ : z+2 ∈ strip) (hi : z.im ≠ 0) :
    S0 (z+2)/(z+2) = S0 z/z := by
  have hc : certAt 0 z 0 = 0 := by simp [cert_start]
  have h : ∀ k : ℕ, shiftAt 0 z 0 * partialSeries k (z+2) 0 - scaleAt z 0 * partialSeries k z 0 =
      certAt k z 0 * W k z := by
    intro k
    simpa only [perturbed_zero, hc, sub_zero] using (partial_shift k hi).eq_of_nhds
  have hl := ((tendsto_partialSeries_zero hz₂).const_mul (shiftAt 0 z 0)).sub
    ((tendsto_partialSeries_zero hz).const_mul (scaleAt z 0))
  have he := tendsto_nhds_unique hl ((cert_product_tendsto hz).congr (fun k => (h k).symm))
  rw [shift_start hi, scale_start hi] at he
  have hn := ne_zero_of_im_ne_zero hi
  have hn₂ : z+2 ≠ 0 := ne_zero_of_im_ne_zero (by simpa using hi)
  field_simp [hn, hn₂] at he ⊢
  linear_combination -he

lemma f_shift_raw {z : ℂ} (hz : z ∈ strip) (hz₂ : z+2 ∈ strip) (hi : z.im ≠ 0) :
    -(z+2) * f_tilde (z+2) - (-z * f_tilde z) =
      S0 z / z * (-1/(z+1) - shiftLog z) + 2/((z+1/2)*(z+3/2)) := by
  have hi₂ : (z+2).im ≠ 0 := by simpa using hi
  have hstep (k : ℕ) :
      (-z/(z+2))*shiftLog z*partialSeries k (z+2) 0 +
        (-z/(z+2))*partialDerivative k (z+2) -
          (1/(z+1)*partialSeries k z 0 + (-1)*partialDerivative k z) =
      certDerivative k z*W k z + certAt k z 0*Wprime k z - certDerivative 0 z := by
    have hl := ((shift_start_deriv hi).mul (partialSeries_deriv k hi₂)).sub
      ((scale_deriv hi).mul (partialSeries_deriv k hi))
    have hr := ((cert_deriv k hi).mul (perturbed_deriv k hi)).sub (cert_deriv 0 hi)
    have he := (hl.congr_of_eventuallyEq (partial_shift k hi).symm).unique hr
    rw [perturbed_zero, shift_start hi, scale_start hi] at he
    simpa only [mul_add, add_comm] using he
  have ha := ((tendsto_partialSeries_zero hz₂).const_mul ((-z/(z+2))*shiftLog z)).add
    ((tendsto_partialDerivative hz₂).const_mul (-z/(z+2)))
  have hb := ((tendsto_partialSeries_zero hz).const_mul (1/(z+1))).add
    ((tendsto_partialDerivative hz).const_mul (-1))
  have hval := tendsto_nhds_unique (ha.sub hb)
    (((cert_derivative_tendsto hz).sub (tendsto_const_nhds (x := certDerivative 0 z))).congr
      (fun k => (hstep k).symm))
  simp only [zero_sub] at hval
  have hs := S0_shift hz hz₂ hi
  have hn := ne_zero_of_im_ne_zero hi
  have hn₂ := ne_zero_of_im_ne_zero hi₂
  rw [cert_deriv_start hi] at hval
  have e : (-z/(z+2))*shiftLog z*S0 (z+2) = -shiftLog z*S0 z := by
    calc
      _ = -z*shiftLog z*(S0 (z+2)/(z+2)) := by ring
      _ = _ := by rw [hs]; field_simp [hn]
  rw [e] at hval
  rw [neg_div]
  generalize (1 / (z+1) : ℂ) = A at *
  generalize ((z+1/2)*(z+3/2) : ℂ) = B at *
  have he : z * (-(z+2)*f_tilde (z+2) - (-z*f_tilde z)) =
      S0 z * (-A - shiftLog z) + z*(2/B) := by
    have hh : (-z/(z+2)) * (-(z+2)^2*f_tilde (z+2)) = z*(z+2)*f_tilde (z+2) := by
      field_simp [hn₂]
    rw [hh] at hval
    linear_combination -hval
  apply mul_left_cancel₀ hn
  rw [he]
  ring_nf
  field_simp [hn]


/-! ## Evaluation of the perturbed series

At `z = ±1`, the zeros of the cotangent cancel the poles in the expression
formed from the inverse-power sums.
-/

def expected (z : ℂ) : ℂ :=
  zcot z * (2*pairSum (3/2) 1 z - pairSum 3 1 z + pairSum 2 1 z) -
    cotQuotient z + 4*pairSum (3/2) 0 z

lemma differentiableOn_expected : DifferentiableOn ℂ expected strip := by
  unfold expected
  exact ((differentiableOn_zcot.mul
    (((differentiableOn_pairSum (3/2) 1 le_rfl).const_mul 2).sub
      (differentiableOn_pairSum 3 1 (by norm_num)) |>.add
      (differentiableOn_pairSum 2 1 (by norm_num)))).sub differentiableOn_cotQuotient).add
      ((differentiableOn_pairSum (3/2) 0 le_rfl).const_mul 4)

lemma expected_sym_skew {z : ℂ} (hz : z ∈ strip) (hi : z.im ≠ 0) :
    -z * expected z =
      zcot z/z * (-symPairSum (3/2) z + symPairSum 1 z / 2 - symPairSum 2 z / 2) +
      2 * skewPairSum (3/2) z := by
  have hn := ne_zero_of_im_ne_zero hi
  have h₁ : z ≠ 1 := by intro e; exact hi (by simp [e])
  have h₂ : z ≠ -1 := by intro e; exact hi (by simp [e])
  unfold expected symPairSum skewPairSum
  rw [cotQuotient_eq h₁ h₂, pairSum_one_eq 1 hz]
  have hterm : pairTerm 1 1 0 z = 1/(1-z^2) := by simp [pairTerm, pairBase]
  rw [hterm]
  generalize 1-z^2 = a
  field_simp [hn]; ring

lemma symPairSum_shift' (a : ℝ) (ha : 1 ≤ a) {z : ℂ} (hi : z.im ≠ 0)
    (h₁ : Summable (fun n : ℕ => pairTerm a 1 n z))
    (h₂ : Summable (fun n : ℕ => pairTerm a 1 n (z+2))) :
    symPairSum a (z+2) - symPairSum a z = -(z+(a:ℂ))⁻¹ - (z+(2-(a:ℂ)))⁻¹ := by
  rw [symPairSum_shift a ha hi h₁ h₂, add_comm (a:ℂ) z,
    show (a:ℂ)-z-2 = -(z+(2-(a:ℂ))) by ring, inv_neg]
  ring

lemma expected_shift {z : ℂ} (hz : z ∈ strip) (hz₂ : z+2 ∈ strip) (hi : z.im ≠ 0) :
    -(z+2) * expected (z+2) - (-z * expected z) =
      zcot z / z * (-1/(z+1) - shiftLog z) + 2/((z+1/2)*(z+3/2)) := by
  have hi₂ : (z+2).im ≠ 0 := by simpa using hi
  have hs₁ := symPairSum_shift' (3/2) (by norm_num) hi
    (pair_summable (3/2) 1 le_rfl hz) (pair_summable (3/2) 1 le_rfl hz₂)
  have hs₂ := symPairSum_shift' 1 le_rfl hi (pair_summable_one 1 hz) (pair_summable_one 1 hz₂)
  have hs₃ := symPairSum_shift' 2 (by norm_num) hi
    (pair_summable 2 1 (by norm_num) hz) (pair_summable 2 1 (by norm_num) hz₂)
  have hs₄ := skewPairSum_shift (3/2) (by norm_num) hi
    (pair_summable (3/2) 0 le_rfl hz) (pair_summable (3/2) 0 le_rfl hz₂)
  have hs₄' : 2 * (skewPairSum (3/2) (z+2) - skewPairSum (3/2) z) =
      2/((z+1/2)*(z+3/2)) := by
    rw [hs₄]
    push_cast
    rw [show (3:ℂ)/2+z = z+3/2 by ring, show (3:ℂ)/2-z-2 = -(z+1/2) by ring, inv_neg]
    have h₁ : z+(1:ℂ)/2 ≠ 0 := by intro e; simpa [hi] using congrArg Complex.im e
    have h₂ : z+(3:ℂ)/2 ≠ 0 := by intro e; simpa [hi] using congrArg Complex.im e
    generalize ha : z+(1:ℂ)/2 = a at h₁ ⊢
    generalize hb : z+(3:ℂ)/2 = b at h₂ ⊢
    field_simp [h₁, h₂]
    rw [← ha, ← hb]
    ring
  have hs' :
      (-symPairSum (3/2) (z+2) + symPairSum 1 (z+2)/2 - symPairSum 2 (z+2)/2) -
      (-symPairSum (3/2) z + symPairSum 1 z/2 - symPairSum 2 z/2) =
      -1/(z+1) - shiftLog z := by
    push_cast at hs₁ hs₂ hs₃
    unfold shiftLog
    linear_combination -hs₁ + hs₂ / 2 - hs₃ / 2
  rw [expected_sym_skew hz₂ hi₂, expected_sym_skew hz hi,
    zcot_shift (ne_zero_of_im_ne_zero hi) (ne_zero_of_im_ne_zero hi₂), ← hs', ← hs₄']
  ring

lemma expected_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |z.re| ≤ 1 → 1 ≤ |z.im| →
      ‖expected z‖ ≤ B * (1+|z.im|) := by
  obtain ⟨A, hA, hAb⟩ := zcot_poly_bound
  obtain ⟨B, hB, hBb⟩ := pair_bounded (3/2) 1 le_rfl
  obtain ⟨C, hC, hCb⟩ := pair_bounded 3 1 (by norm_num)
  obtain ⟨D, hD, hDb⟩ := pair_bounded 2 1 (by norm_num)
  obtain ⟨E, hE, hEb⟩ := pair_bounded (3/2) 0 le_rfl
  refine ⟨A*(2*B+C+D+1)+4*E, by positivity, fun z hr hi => ?_⟩
  let t := 1+|z.im|
  have h₁ : z ≠ 1 := by intro e; norm_num [e] at hi
  have h₂ : z ≠ -1 := by intro e; norm_num [e] at hi
  have hden : 1 ≤ ‖1-z^2‖ := by
    rw [pow_two]
    have h := Complex.re_le_norm (1-z^2)
    simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re] at h
    nlinarith [sq_abs z.im, sq_abs z.re, sq_nonneg z.im,
      mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ |z.im|+1 by positivity),
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ |z.re|+1 by positivity)]
  have hquot : ‖cotQuotient z‖ ≤ A*t := by
    rw [cotQuotient_eq h₁ h₂, norm_div]
    exact ((div_le_iff₀ (by linarith)).2 (le_mul_of_one_le_right (norm_nonneg _) hden)).trans (hAb z hr)
  have hcomb : ‖2*pairSum (3/2) 1 z - pairSum 3 1 z + pairSum 2 1 z‖ ≤ 2*B+C+D := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (hDb z hr))
    rw [norm_mul, show ‖(2:ℂ)‖=2 by norm_num]
    exact add_le_add (by gcongr; exact hBb z hr) (hCb z hr)
  unfold expected
  calc
    ‖zcot z * (2*pairSum (3/2) 1 z - pairSum 3 1 z + pairSum 2 1 z) -
        cotQuotient z + 4*pairSum (3/2) 0 z‖ ≤
      ‖zcot z * (2*pairSum (3/2) 1 z - pairSum 3 1 z + pairSum 2 1 z)‖ +
      ‖cotQuotient z‖ + ‖4*pairSum (3/2) 0 z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (A*t)*(2*B+C+D) + A*t + 4*E := by
      rw [norm_mul, norm_mul, show ‖(4:ℂ)‖=4 by norm_num]
      exact add_le_add (add_le_add (mul_le_mul (hAb z hr) hcomb (norm_nonneg _) (by
        dsimp [t]; positivity)) hquot) (mul_le_mul_of_nonneg_left (hEb z hr) (by positivity))
    _ ≤ _ := by
      change _ ≤ (A*(2*B+C+D+1)+4*E)*t
      have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg z.im]
      nlinarith [mul_nonneg hE (sub_nonneg.mpr ht)]

lemma f_tilde_value : ∀ z ∈ strip, f_tilde z = expected z := by
  let G := fun z => -z * f_tilde z - (-z * expected z)
  have hd : DifferentiableOn ℂ G strip :=
    (differentiableOn_id.neg.mul differentiableOn_f_tilde).sub
      (differentiableOn_id.neg.mul differentiableOn_expected)
  have hper := strip_periodic_of_nonreal G hd.continuousOn (fun z hl hr hi => by
    obtain ⟨hz, hz₂⟩ := strip_overlap hl hr
    have hh := f_shift_raw hz hz₂ hi
    rw [S0_value (fun h h' => S0_shift h h') z hz] at hh
    have he := expected_shift hz hz₂ hi
    dsimp [G]
    linear_combination hh - he)
  obtain ⟨A, hA, hAb⟩ := poly_bound_S0_and_f_tilde
  obtain ⟨B, hB, hBb⟩ := expected_bound
  obtain ⟨C, hC, hCb⟩ := strip_poly_bound G hd.continuousOn (A+B) 4 (fun z hr hi => by
    let t := 1+|z.im|
    have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg z.im]
    have hzn : ‖z‖ ≤ t := by dsimp [t]; linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hb : (‖z‖ * ‖expected z‖) ≤ B*t^4 := by
      calc
        ‖z‖ * ‖expected z‖ ≤ t*(B*t) :=
          mul_le_mul hzn (hBb z hr hi) (norm_nonneg _) (by linarith)
        _ = B*t^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) hB
    have ha : (‖z‖ * ‖f_tilde z‖) ≤ A*t^4 := by
      calc
        ‖z‖ * ‖f_tilde z‖ ≤ t*(A*t^3) :=
          mul_le_mul hzn (hAb z hr).2 (norm_nonneg _) (by linarith)
        _ = _ := by ring
    change ‖G z‖ ≤ (A+B)*t^4
    have hnG := norm_sub_le (-z * f_tilde z) (-z * expected z)
    simp only [norm_mul, norm_neg] at hnG
    exact hnG.trans (by rw [add_mul]; exact add_le_add ha hb))
  have hg := strip_periodic_eq_zero G hd hper ⟨C, 4, hC, hCb⟩ (by simp [G])
  refine eq_on_of_im_ne_zero _ _ isOpen_strip differentiableOn_f_tilde.continuousOn
    differentiableOn_expected.continuousOn (fun z hz hi => ?_)
  have hz0 := ne_zero_of_im_ne_zero hi
  apply mul_left_cancel₀ (neg_ne_zero.mpr hz0)
  exact sub_eq_zero.mp (hg z hz)


/-! ## The binomial and harmonic factors at zero -/

lemma H3_succ_formula (n : ℕ) : H3 (n+1) = H3 n + 1/((n:ℝ)+1)^3 := by
  have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold H3
  rw [he, Finset.sum_insert (by simp)]
  push_cast
  ring

lemma H3_odd_even (k : ℕ) :
    H3 (2*k) - 7/64 * H3 k =
      ∑ j ∈ Finset.range k, (1/(2*(j:ℝ)+1)^3 + 1/(4*((j:ℝ)+1))^3) := by
  induction k with
  | zero => norm_num [H3]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, H3_succ_formula, H3_succ_formula (2*k),
      H3_succ_formula k, Finset.sum_range_succ, ← ih]
    push_cast
    rw [show 2*(k:ℝ)+1+1 = 2*((k:ℝ)+1) by ring, mul_pow, mul_pow]
    simp only [← div_div]
    norm_num
    ring

lemma Msum_at_zero (k : ℕ) :
    Msum k 0 = 8 * ((H3 (2*k) - 7/64*H3 k : ℝ):ℂ) := by
  rw [H3_odd_even, Complex.ofReal_sum, mul_sum]
  unfold Msum
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
  let a : ℂ := (j:ℂ)+1/2
  let b : ℂ := (j:ℂ)+1
  have ha : a ≠ 0 := by
    rw [show a = (((j:ℝ)+1/2:ℝ):ℂ) by simp [a]]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : b ≠ 0 := by
    rw [show b = (((j:ℝ)+1:ℝ):ℂ) by simp [b]]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show 2*(j:ℂ)+1=2*a by dsimp [a]; ring,
    show 2*(j:ℂ)+2=2*b by dsimp [b]; ring]
  change 1/(a*a^2)+1/(2*b*(2*b)^2) = 8*(1/(2*a)^3+1/(4*b)^3)
  generalize ha' : a = x at ha ⊢
  generalize hb' : b = y at hb ⊢
  field_simp [ha, hb]; ring

lemma WM_at_zero (k : ℕ) : WM k 0 = W k 0 * Msum k 0 := by
  unfold WM W Msum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hsplit := Finset.mul_prod_erase (Finset.range k) (fun i => fac i 0) hj
  rw [← hsplit]
  generalize (∏ i ∈ (Finset.range k).erase j, fac i 0) = P
  rw [show fac j 0 = (((j : ℂ)+1/2)^2) / ((2*(j:ℂ)+2)^2) by simp [fac]]
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
  let a : ℂ := (j:ℂ)+1/2
  let b : ℂ := (j:ℂ)+1
  have ha : a ≠ 0 := by
    rw [show a = (((j:ℝ)+1/2:ℝ):ℂ) by simp [a]]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : b ≠ 0 := by
    rw [show b = (((j:ℝ)+1:ℝ):ℂ) by simp [b]]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show 2*(j:ℂ)+2=2*b by dsimp [b]; ring]
  change centralRatio k * (1/(a*(2*b)^2) * P + 1/(2*b*(2*b)^2)*(a^2/(2*b)^2*P)) =
      (centralRatio k*(a^2/(2*b)^2*P))*(1/(a*a^2)+1/(2*b*(2*b)^2))
  generalize a = x at ha ⊢
  generalize b = y at hb ⊢
  field_simp [ha, hb]

lemma centralRatio_succ_formula (k : ℕ) :
    centralRatio (k+1) = centralRatio k * (((k:ℂ)+1/2)/((k:ℂ)+1)) :=
  Finset.prod_range_succ _ _

lemma centralRatio_choose (k : ℕ) :
    centralRatio k = (Nat.centralBinom k : ℂ) / (4:ℂ)^k := by
  induction k with
  | zero => simp [centralRatio]
  | succ k ih =>
    rw [centralRatio_succ_formula, ih, pow_succ]
    have h : ((k:ℂ)+1)*(Nat.centralBinom (k+1):ℂ) =
        2*(2*(k:ℂ)+1)*(Nat.centralBinom k:ℂ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show (k:ℝ)+1 ≠ 0 by positivity)
    have hfour : (4:ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize (4:ℂ)^k = q at hfour ⊢
    generalize (k:ℂ)+1 = a at hk h ⊢
    have e : (Nat.centralBinom (k+1):ℂ) = (2*(2*(k:ℂ)+1)*(Nat.centralBinom k:ℂ))/a :=
      (eq_div_iff hk).2 (by rw [mul_comm]; exact h)
    rw [e]
    field_simp [hfour, hk]; ring

lemma W_at_zero_ratio (k : ℕ) : W k 0 = centralRatio k ^ 3 / (4:ℂ)^k := by
  induction k with
  | zero => simp [centralRatio]
  | succ k ih =>
    rw [W_succ, ih, centralRatio_succ_formula, pow_succ (4:ℂ) k]
    have he : fac k 0 = ((((k:ℂ)+1/2)/((k:ℂ)+1))^2)/4 := by
      unfold fac
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
      rw [show 2*(k:ℂ)+2 = 2*((k:ℂ)+1) by ring, mul_pow, div_pow, div_div]
      norm_num
      rw [mul_comm (4:ℂ)]
    rw [he]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

lemma W_at_zero_choose (k : ℕ) :
    W k 0 = ((Nat.choose (2*k) k : ℂ)^3/(256:ℂ)^k) := by
  rw [W_at_zero_ratio, centralRatio_choose, Nat.centralBinom_eq_two_mul_choose, div_pow, div_div,
    ← pow_mul, Nat.mul_comm k 3, pow_mul, ← mul_pow]
  norm_num

def sunTerm (k : ℕ) : ℝ :=
  (6*(k:ℝ)+1) * ((Nat.choose (2*k) k : ℝ)^3/(256:ℝ)^k) * (H3 (2*k) - 7/64 * H3 k)

lemma complex_sunTerm (k : ℕ) :
    (1/8 : ℂ) * ((6*(k:ℂ)+1)*WM k 0) = (sunTerm k:ℂ) := by
  rw [WM_at_zero, Msum_at_zero, W_at_zero_choose]
  unfold sunTerm
  push_cast
  ring

lemma sun_hasSum_of_value (h : f_tilde 0 = ((25*zeta3/Real.pi - 8*catalan : ℝ) : ℂ)) :
    HasSum sunTerm (25*zeta3/(8*Real.pi)-catalan) := by
  have h0 : (0:ℂ) ∈ strip := by norm_num [mem_strip_iff]
  have hs : HasSum (fun k : ℕ => (6*(k:ℂ)+1)*WM k 0) (f_tilde 0) := (summable_f_tilde_term h0).hasSum
  rw [h] at hs
  have hs' := hs.mul_left (1/8:ℂ)
  have hc : (1/8:ℂ)*((25*zeta3/Real.pi - 8*catalan : ℝ):ℂ) =
      ((25*zeta3/(8*Real.pi)-catalan : ℝ):ℂ) := by
    push_cast
    rw [show (8:ℂ)*Real.pi = (Real.pi:ℂ)*8 by ring, ← div_div]
    ring
  rw [hc] at hs'
  apply Complex.hasSum_ofReal.mp
  exact hs'.congr_fun (fun k => (complex_sunTerm k).symm)


/-! ## Special values of the inverse-power sums -/

def powerSum (p a b : ℕ) : ℝ := ∑' n : ℕ, 1 / ((a:ℝ)*(n:ℝ)+(b:ℝ))^p

lemma summable_powerSum {p a : ℕ} (hp : 1 < p) (ha : a ≠ 0) (b : ℕ) :
    Summable (fun n : ℕ => 1 / ((a:ℝ)*(n:ℝ)+(b:ℝ))^p) := by
  have he : Function.Injective (fun n : ℕ => a*n+b) := by
    intro i j h
    exact mul_left_cancel₀ ha (Nat.add_right_cancel h)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul] using
    (Real.summable_one_div_nat_pow.2 hp).comp_injective he

lemma tsum_parity {f : ℕ → ℝ} (h : Summable f) :
    (∑' n : ℕ, f (2*n)) + (∑' n : ℕ, f (2*n+1)) = ∑' n : ℕ, f n := by
  apply tsum_even_add_odd
  · exact h.comp_injective (i := fun n : ℕ => 2*n) (by intro i j h; change 2*i = 2*j at h; omega)
  · exact h.comp_injective (i := fun n : ℕ => 2*n+1)
      (by intro i j h; change 2*i+1 = 2*j+1 at h; omega)

lemma powerSum_split {p a : ℕ} (hp : 1 < p) (ha : a ≠ 0) (b : ℕ) :
    powerSum p (2*a) b + powerSum p (2*a) (a+b) = powerSum p a b := by
  let f (n : ℕ) : ℝ := 1 / ((a:ℝ)*(n:ℝ)+(b:ℝ))^p
  have he : powerSum p (2*a) b = ∑' n : ℕ, f (2*n) := by
    apply tsum_congr
    intro n
    unfold f
    push_cast
    ring_nf
  have ho : powerSum p (2*a) (a+b) = ∑' n : ℕ, f (2*n+1) := by
    apply tsum_congr
    intro n
    unfold f
    push_cast
    ring_nf
  rw [he, ho]
  exact tsum_parity (summable_powerSum hp ha b)

lemma powerSum_scale (p a b c : ℕ) :
    powerSum p (c*a) (c*b) = 1/(c:ℝ)^p * powerSum p a b := by
  unfold powerSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  push_cast
  rw [show (c:ℝ)*(a:ℝ)*(n:ℝ)+(c:ℝ)*(b:ℝ) = (c:ℝ)*((a:ℝ)*(n:ℝ)+(b:ℝ)) by ring,
    mul_pow, one_div_mul_one_div]

lemma zeta2_powerSum : powerSum 2 1 1 = Real.pi^2/6 := by
  have hs := (hasSum_nat_add_iff (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 1).2 (by
    simpa using hasSum_zeta_two)
  simpa [powerSum, Nat.cast_add] using hs.tsum_eq

lemma odd_powerSum {p : ℕ} (hp : 1 < p) :
    powerSum p 2 1 = (1-1/(2:ℝ)^p)*powerSum p 1 1 := by
  have h := powerSum_split hp (by decide : (1:ℕ) ≠ 0) 1
  norm_num only [mul_one, Nat.reduceAdd] at h
  have e : powerSum p 2 2 = 1/(2:ℝ)^p*powerSum p 1 1 := by
    simpa only [mul_one, Nat.cast_ofNat] using powerSum_scale p 1 1 2
  rw [e] at h
  linear_combination h

def alternatingOdd (p : ℕ) (n : ℕ) : ℝ := (-1:ℝ)^n / (2*(n:ℝ)+1)^p

lemma alternatingOdd_summable {p : ℕ} (hp : 1 < p) :
    Summable (alternatingOdd p) := by
  refine Summable.of_norm_bounded (summable_powerSum hp (by decide : (2:ℕ) ≠ 0) 1) fun n => ?_
  unfold alternatingOdd
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
    Real.norm_of_nonneg (by positivity)]
  simp

lemma alternatingOdd_tsum {p : ℕ} (hp : 1 < p) :
    (∑' n, alternatingOdd p n) = powerSum p 4 1 - powerSum p 4 3 := by
  rw [← tsum_parity (alternatingOdd_summable hp)]
  have hev (n : ℕ) : alternatingOdd p (2*n) = 1 / (4*(n:ℝ)+1)^p := by
    unfold alternatingOdd
    rw [pow_mul]
    norm_num
    ring_nf
  have hod (n : ℕ) : alternatingOdd p (2*n+1) = -(1 / (4*(n:ℝ)+3)^p) := by
    unfold alternatingOdd
    rw [pow_succ, pow_mul]
    norm_num
    ring_nf
  simp_rw [hev, hod]
  rw [tsum_neg]
  simp [powerSum, sub_eq_add_neg]

lemma zeta3_powerSum : zeta3 = powerSum 3 1 1 := by simp [zeta3, powerSum]

lemma catalan_classes : catalan = powerSum 2 4 1 - powerSum 2 4 3 :=
  alternatingOdd_tsum (by decide : 1 < 2)

lemma beta_three : (∑' n, alternatingOdd 3 n) = Real.pi^3/32 := by
  let f (n : ℕ) := (1 : ℝ) / (n:ℝ)^3 * Real.sin (Real.pi*n/2)
  have hs : HasSum f (Real.pi^3/32) := hasSum_L_function_mod_four_eval_three
  have hh := hs.tsum_eq
  rw [← tsum_parity hs.summable] at hh
  have hev (n : ℕ) : f (2*n) = 0 := by
    unfold f
    rw [show Real.pi * ((2*n : ℕ) : ℝ) / 2 = n*Real.pi by push_cast; ring]
    simp
  have hod (n : ℕ) : f (2*n+1) = alternatingOdd 3 n := by
    unfold f alternatingOdd
    rw [show Real.pi * ((2*n+1 : ℕ) : ℝ) / 2 = Real.pi/2+n*Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    push_cast
    ring
  simpa only [hev, hod, tsum_zero, zero_add] using hh

lemma class_three_cubes :
    powerSum 3 4 3 = 7/16*zeta3 - Real.pi^3/64 := by
  have hs := powerSum_split (by decide : 1 < 3) (by decide : (2:ℕ) ≠ 0) 1
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at hs
  have hd := (alternatingOdd_tsum (by decide : 1 < 3)).symm.trans beta_three
  have ho := odd_powerSum (by decide : 1 < 3)
  rw [← zeta3_powerSum] at ho
  norm_num at ho
  linarith

lemma class_three_squares :
    powerSum 2 4 3 = Real.pi^2/16 - catalan/2 := by
  have hs := powerSum_split (by decide : 1 < 2) (by decide : (2:ℕ) ≠ 0) 1
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at hs
  have hd := catalan_classes
  have ho := odd_powerSum (by decide : 1 < 2)
  rw [zeta2_powerSum] at ho
  norm_num at ho
  linarith

lemma pairSum_zero_cast (a : ℝ) (d : ℕ) :
    pairSum a d 0 = ((∑' n : ℕ, 1/(2*(n:ℝ)+a)^(d+2) : ℝ) : ℂ) := by
  unfold pairSum
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [pairTerm, pairBase, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    zero_pow (by decide : 2 ≠ 0), sub_zero, pow_add, Complex.ofReal_mul]

lemma pairSum_zero_three_half (d : ℕ) :
    pairSum (3/2) d 0 = (((2:ℝ)^(d+2) * powerSum (d+2) 4 3 : ℝ) : ℂ) := by
  rw [pairSum_zero_cast]
  congr 1
  unfold powerSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  norm_num only [Nat.cast_ofNat]
  rw [show 4*(n:ℝ)+3 = 2*(2*(n:ℝ)+3/2) by ring, mul_pow, mul_div_assoc',
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))]

lemma inverse_powers_at_zero :
    (4 / (Real.pi:ℂ)) * (2*pairSum (3/2) 1 0 - pairSum 1 1 0 + pairSum 2 1 0) +
      4*pairSum (3/2) 0 0 = ((25*zeta3/Real.pi - 8*catalan : ℝ) : ℂ) := by
  have hc : pairSum 1 1 0 = ((7/8*zeta3 : ℝ) : ℂ) := by
    rw [pairSum_zero_cast]
    congr 1
    have hh := odd_powerSum (by decide : 1 < 3)
    rw [← zeta3_powerSum] at hh
    rw [show (1 - 1/(2:ℝ)^3)=7/8 by norm_num] at hh
    simpa only [powerSum, Nat.cast_ofNat, Nat.cast_one] using hh
  have he : pairSum 2 1 0 = ((zeta3/8 : ℝ) : ℂ) := by
    rw [pairSum_zero_cast]
    congr 1
    have h := powerSum_scale 3 1 1 2
    rw [← zeta3_powerSum] at h
    simpa [powerSum, div_eq_mul_inv, mul_comm, show (2:ℝ)^3=8 by norm_num] using h
  rw [pairSum_zero_three_half, pairSum_zero_three_half, hc, he, class_three_cubes, class_three_squares]
  push_cast
  norm_num only [Nat.reduceAdd, pow_succ]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring


lemma expected_zero :
    expected 0 = ((25*zeta3/Real.pi - 8*catalan : ℝ) : ℂ) := by
  have h0 : (0 : ℂ) ∈ strip := by norm_num [mem_strip_iff]
  have hpair := pairSum_one_eq 1 h0
  have hfirst : pairTerm 1 1 0 0 = 1 := by simp [pairTerm, pairBase]
  rw [hfirst] at hpair
  have hc : cotQuotient 0 = zcot 0 := by
    rw [cotQuotient_eq (by norm_num) (by norm_num)]
    simp
  unfold expected
  rw [hc, zcot_zero, ← inverse_powers_at_zero, hpair]
  ring

end OMA.S_arxiv_2210_07238.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_07238.main := by
  have h0 : (0 : ℂ) ∈ OMA.S_arxiv_2210_07238.Proof.strip := by
    norm_num [OMA.S_arxiv_2210_07238.Proof.mem_strip_iff]
  exact OMA.S_arxiv_2210_07238.Proof.sun_hasSum_of_value
    ((OMA.S_arxiv_2210_07238.Proof.f_tilde_value 0 h0).trans OMA.S_arxiv_2210_07238.Proof.expected_zero)
