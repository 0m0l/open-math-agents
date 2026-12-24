import OMAStatements.S_mo_432441
import Mathlib

open Filter MeasureTheory Set intervalIntegral

set_option maxHeartbeats 600000 in
private lemma robin_part4 :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (L h : ℝ), 0 < L → 0 < h →
      ∃! (μ : ℝ), μ ∈ Set.Ioo 0 (Real.pi / (2 * L)) ∧
        μ * Real.tan (μ * L) = ((n - 2 : ℝ) / 2) * h ∧
        let u : ℝ → ℝ := fun x => Real.cos (μ * x)
        (∀ x ∈ Set.Icc (-L) L, 0 < u x) ∧
        (∀ x : ℝ, deriv (deriv u) x + μ ^ 2 * u x = 0) ∧
        (deriv u L + ((n - 2 : ℝ) / 2) * h * u L = 0) ∧
        (-deriv u (-L) + ((n - 2 : ℝ) / 2) * h * u (-L) = 0) ∧
        (((∫ x in (-L)..L, (deriv u x) ^ 2) +
            ((n - 2 : ℝ) / 2) * (h * (u L) ^ 2 + h * (u (-L)) ^ 2)) /
            (∫ x in (-L)..L, (u x) ^ 2) = μ ^ 2) ∧
        μ ^ 2 < (Real.pi / (2 * L)) ^ 2 := by
  intro n hn L h hL hh
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := ((n - 2 : ℝ) / 2) * h
  have hc_pos : 0 < c := mul_pos (by linarith) hh
  set μ_max : ℝ := Real.pi / (2 * L)
  have hμmax_pos : 0 < μ_max := by positivity
  have hμmax_mul : μ_max * L = Real.pi / 2 := by dsimp [μ_max]; field_simp [hL.ne']
  set g : ℝ → ℝ := fun μ => μ * Real.tan (μ * L)
  have hcos_pos : ∀ μ ∈ Set.Ico 0 μ_max, 0 < Real.cos (μ * L) := by
    intro μ hμ
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [Real.pi_pos, hμ.1]
    · have : μ * L < μ_max * L := mul_lt_mul_of_pos_right hμ.2 hL
      linarith [hμmax_mul]
  have hg_cont : ContinuousOn g (Set.Ico 0 μ_max) := by
    intro μ hμ
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_id.mul
      (ContinuousAt.comp (g := Real.tan) (f := fun t : ℝ => t * L)
        (Real.continuousAt_tan.mpr (hcos_pos μ hμ).ne') (continuousAt_id.mul continuousAt_const))
  have hg_mono : StrictMonoOn g (Set.Ico 0 μ_max) := by
    intro x hx y hy hxy
    have htan_mono : Real.tan (x * L) < Real.tan (y * L) := by
      apply Real.strictMonoOn_tan
      · exact ⟨by nlinarith [Real.pi_pos, hx.1], by
          have := mul_lt_mul_of_pos_right hx.2 hL; linarith [hμmax_mul]⟩
      · exact ⟨by nlinarith [Real.pi_pos, hy.1], by
          have := mul_lt_mul_of_pos_right hy.2 hL; linarith [hμmax_mul]⟩
      · exact mul_lt_mul_of_pos_right hxy hL
    have htan_nn : 0 ≤ Real.tan (x * L) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hx.1 hL.le)
        (by have := mul_lt_mul_of_pos_right hx.2 hL; linarith [hμmax_mul, Real.pi_pos]))
        (hcos_pos x hx).le
    calc x * Real.tan (x * L) ≤ y * Real.tan (x * L) :=
          mul_le_mul_of_nonneg_right hxy.le htan_nn
      _ < y * Real.tan (y * L) :=
          mul_lt_mul_of_pos_left htan_mono (lt_of_le_of_lt hx.1 hxy)
  have hg_tendsto : Tendsto g (nhdsWithin μ_max (Set.Iio μ_max)) atTop := by
    have hsin_t : Tendsto (fun μ : ℝ => μ * Real.sin (μ * L))
        (nhdsWithin μ_max (Set.Iio μ_max)) (nhds (μ_max * 1)) := by
      have h1 : Tendsto (fun μ : ℝ => μ * Real.sin (μ * L))
          (nhds μ_max) (nhds (μ_max * Real.sin (μ_max * L))) :=
        continuous_id.continuousAt.mul (Real.continuous_sin.continuousAt.comp
          (continuous_id.continuousAt.mul continuous_const.continuousAt))
      rw [hμmax_mul, Real.sin_pi_div_two] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hcos_t : Tendsto (fun μ : ℝ => Real.cos (μ * L))
        (nhdsWithin μ_max (Set.Iio μ_max)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun μ : ℝ => Real.cos (μ * L))
            (nhds μ_max) (nhds (Real.cos (μ_max * L))) :=
          Real.continuous_cos.continuousAt.comp
            (continuous_id.continuousAt.mul continuous_const.continuousAt)
        rw [hμmax_mul, Real.cos_pi_div_two] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hμmax_pos] with μ hμ
        exact hcos_pos μ ⟨hμ.1.le, hμ.2⟩
    have hdiv : Tendsto (fun μ : ℝ => (μ * Real.sin (μ * L)) / Real.cos (μ * L))
        (nhdsWithin μ_max (Set.Iio μ_max)) atTop :=
      hsin_t.pos_mul_atTop (by linarith) (tendsto_inv_nhdsGT_zero.comp hcos_t)
        |> fun h => h.congr (fun μ => by simp only [Function.comp_apply, div_eq_mul_inv])
    exact hdiv.congr (fun μ => by dsimp [g]; rw [Real.tan_eq_sin_div_cos]; ring)
  have hgt_ev : ∀ᶠ μ in nhdsWithin μ_max (Set.Iio μ_max), c < g μ :=
    hg_tendsto.eventually (eventually_gt_atTop c)
  obtain ⟨μ₁, hμ₁_gt, hμ₁_oo⟩ := (hgt_ev.and (Ioo_mem_nhdsLT hμmax_pos)).exists
  have hIVT : c ∈ g '' Set.Icc 0 μ₁ :=
    intermediate_value_Icc hμ₁_oo.1.le
      (hg_cont.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hμ₁_oo.2⟩))
      ⟨by simp [g]; exact hc_pos.le, hμ₁_gt.le⟩
  obtain ⟨μ, hμ_cc, hμ_eq⟩ := hIVT
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_cc.1 ?_
    intro h0; rw [← h0] at hμ_eq; simp [g] at hμ_eq; linarith
  have hμ_oo : μ ∈ Set.Ioo 0 μ_max := ⟨hμ_pos, lt_of_le_of_lt hμ_cc.2 hμ₁_oo.2⟩
  refine ⟨μ, ?_, ?_⟩
  · dsimp only
    refine ⟨hμ_oo, hμ_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      apply Real.cos_pos_of_mem_Ioo
      have h1 : |μ * x| ≤ μ * L := by
        rw [abs_mul, abs_of_pos hμ_pos]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) hμ_pos.le
      have h2 : μ * L < Real.pi / 2 := by
        have := mul_lt_mul_of_pos_right hμ_oo.2 hL; linarith [hμmax_mul]
      exact abs_lt.mp (lt_of_le_of_lt h1 h2)
    · intro x
      have hlin : ∀ y, HasDerivAt (fun t => μ * t) μ y := fun y => by
        simpa using (hasDerivAt_id y).const_mul μ
      have hd1 : ∀ y, deriv (fun t => Real.cos (μ * t)) y = -μ * Real.sin (μ * y) := fun y => by
        have hc : HasDerivAt (fun t => Real.cos (μ * t)) (-Real.sin (μ * y) * μ) y :=
          (Real.hasDerivAt_cos (μ * y)).comp y (hlin y)
        rw [hc.deriv]; ring
      have hd2 : deriv (deriv (fun t => Real.cos (μ * t))) x = -μ ^ 2 * Real.cos (μ * x) := by
        have hs : HasDerivAt (fun t => -μ * Real.sin (μ * t)) (-μ * (Real.cos (μ * x) * μ)) x :=
          ((Real.hasDerivAt_sin (μ * x)).comp x (hlin x)).const_mul (-μ)
        rw [funext hd1, hs.deriv]; ring
      rw [hd2]; ring
    · have hd1 : deriv (fun t => Real.cos (μ * t)) L = -μ * Real.sin (μ * L) :=
        ((Real.hasDerivAt_cos (μ * L)).comp L ((hasDerivAt_id L).const_mul μ)).congr_deriv
          (by ring) |>.deriv
      rw [hd1]
      have hcp : Real.cos (μ * L) ≠ 0 := (hcos_pos μ ⟨hμ_pos.le, hμ_oo.2⟩).ne'
      have htan : Real.sin (μ * L) = Real.tan (μ * L) * Real.cos (μ * L) := by
        rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcp]
      rw [htan]
      have hrel : μ * Real.tan (μ * L) = c := hμ_eq
      rw [← hrel]; ring
    · have hd1 : deriv (fun t => Real.cos (μ * t)) (-L) = -μ * Real.sin (μ * (-L)) :=
        ((Real.hasDerivAt_cos (μ * (-L))).comp (-L) ((hasDerivAt_id (-L)).const_mul μ)).congr_deriv
          (by ring) |>.deriv
      rw [hd1, mul_neg, Real.sin_neg, Real.cos_neg]
      have hcp : Real.cos (μ * L) ≠ 0 := (hcos_pos μ ⟨hμ_pos.le, hμ_oo.2⟩).ne'
      have htan : Real.sin (μ * L) = Real.tan (μ * L) * Real.cos (μ * L) := by
        rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcp]
      rw [htan]
      have hrel : μ * Real.tan (μ * L) = c := hμ_eq
      rw [← hrel]; ring
    · have hd1 : ∀ y, deriv (fun t => Real.cos (μ * t)) y = -μ * Real.sin (μ * y) := fun y => by
        have h0 : HasDerivAt (fun t => μ * t) μ y := by simpa using (hasDerivAt_id y).const_mul μ
        have hc : HasDerivAt (fun t => Real.cos (μ * t)) (-Real.sin (μ * y) * μ) y :=
          (Real.hasDerivAt_cos (μ * y)).comp y h0
        rw [hc.deriv]; ring
      have hprim : ∀ x : ℝ, HasDerivAt
          (fun y => -μ * Real.sin (μ * y) * Real.cos (μ * y))
          ((deriv (fun t => Real.cos (μ * t)) x) ^ 2 - μ ^ 2 * (Real.cos (μ * x)) ^ 2) x := by
        intro x
        have h0 : HasDerivAt (fun t => μ * t) μ x := by simpa using (hasDerivAt_id x).const_mul μ
        have h1 : HasDerivAt (fun y => -μ * Real.sin (μ * y)) (-μ ^ 2 * Real.cos (μ * x)) x :=
          (((Real.hasDerivAt_sin (μ * x)).comp x h0).const_mul (-μ)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y => Real.cos (μ * y)) (-μ * Real.sin (μ * x)) x :=
          ((Real.hasDerivAt_cos (μ * x)).comp x h0).congr_deriv (by ring)
        refine (h1.fun_mul h2).congr_deriv ?_
        rw [hd1 x]; ring
      have hftc : ∫ x in (-L)..L,
            ((deriv (fun t => Real.cos (μ * t)) x) ^ 2 - μ ^ 2 * (Real.cos (μ * x)) ^ 2) =
          -2 * μ * Real.sin (μ * L) * Real.cos (μ * L) := by
        have hc1 : Continuous (fun x => (deriv (fun t => Real.cos (μ * t)) x) ^ 2 -
            μ ^ 2 * (Real.cos (μ * x)) ^ 2) := by
          simp_rw [hd1]
          fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprim x) (hc1.intervalIntegrable (-L) L)]
        rw [mul_neg, Real.sin_neg, Real.cos_neg]; ring
      have hf_cont : Continuous (fun x => (deriv (fun t => Real.cos (μ * t)) x) ^ 2) := by
        simp_rw [hd1]; fun_prop
      have hg_cont : Continuous (fun x => μ ^ 2 * (Real.cos (μ * x)) ^ 2) := by fun_prop
      have hsplit := intervalIntegral.integral_sub (a := -L) (b := L) (μ := volume)
        (hf_cont.intervalIntegrable (-L) L) (hg_cont.intervalIntegrable (-L) L)
      rw [intervalIntegral.integral_const_mul] at hsplit
      have hbd : c * ((Real.cos (μ * L)) ^ 2 + (Real.cos (μ * (-L))) ^ 2) =
          2 * μ * Real.sin (μ * L) * Real.cos (μ * L) := by
        rw [mul_neg, Real.cos_neg]
        have hcp : Real.cos (μ * L) ≠ 0 := (hcos_pos μ ⟨hμ_pos.le, hμ_oo.2⟩).ne'
        have htan : Real.sin (μ * L) = Real.tan (μ * L) * Real.cos (μ * L) := by
          rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcp]
        rw [htan]
        have hrel : μ * Real.tan (μ * L) = c := hμ_eq
        calc c * (Real.cos (μ * L) ^ 2 + Real.cos (μ * L) ^ 2)
            = 2 * (μ * Real.tan (μ * L)) * Real.cos (μ * L) ^ 2 := by rw [hrel]; ring
          _ = 2 * μ * (Real.tan (μ * L) * Real.cos (μ * L)) * Real.cos (μ * L) := by ring
      have hnum : (∫ x in (-L)..L, (deriv (fun t => Real.cos (μ * t)) x) ^ 2) +
            c * ((Real.cos (μ * L)) ^ 2 + (Real.cos (μ * (-L))) ^ 2) =
          μ ^ 2 * ∫ x in (-L)..L, (Real.cos (μ * x)) ^ 2 := by
        rw [hsplit] at hftc
        linear_combination hftc + hbd
      have hden_pos : 0 < ∫ x in (-L)..L, (Real.cos (μ * x)) ^ 2 :=
        intervalIntegral.integral_pos (by linarith)
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
          (fun x _ => sq_nonneg _)
          ⟨0, ⟨by linarith, by linarith⟩, by simp⟩
      have hbd_eq : ((n - 2 : ℝ) / 2) * (h * (Real.cos (μ * L)) ^ 2 + h * (Real.cos (μ * (-L))) ^ 2) =
          c * ((Real.cos (μ * L)) ^ 2 + (Real.cos (μ * (-L))) ^ 2) := by dsimp [c]; ring
      rw [hbd_eq, hnum, mul_div_cancel_right₀ _ hden_pos.ne']
    · nlinarith [hμ_oo.1, hμ_oo.2]
  · intro μ' hμ'
    exact hg_mono.injOn ⟨hμ'.1.1.le, hμ'.1.2⟩ ⟨hμ_oo.1.le, hμ_oo.2⟩ (by dsimp only [g]; exact hμ'.2.1.trans hμ_eq.symm)

theorem OMA.solution : type_of% @OMA.S_mo_432441.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: 1D IBP and Euler-Lagrange variation
    intro n hn a b hab R hR h_a h_b
    have hibp_fn : ∀ (u ψ : ℝ → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 1 ψ →
        (∫ x in a..b, deriv u x * deriv ψ x +
            ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x * ψ x) +
          ((n - 2 : ℝ) / 2) * (h_b * u b * ψ b + h_a * u a * ψ a) =
        (∫ x in a..b,
            (-deriv (deriv u) x + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x) * ψ x) +
          (deriv u b + ((n - 2 : ℝ) / 2) * h_b * u b) * ψ b +
          (-deriv u a + ((n - 2 : ℝ) / 2) * h_a * u a) * ψ a := by
      intro u ψ hu hψ
      have hu'_cont : ContDiff ℝ 1 (deriv u) := hu.deriv'
      have hu'_diff : Differentiable ℝ (deriv u) := hu'_cont.differentiable one_ne_zero
      have hψ_diff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
      have hu_cont : Continuous u := hu.continuous
      have hψ_cont : Continuous ψ := hψ.continuous
      have hdu_cont : Continuous (deriv u) := hu'_cont.continuous
      have hdψ_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
      have hddu_cont : Continuous (deriv (deriv u)) := hu'_cont.continuous_deriv le_rfl
      have hftc : ∫ x in a..b, (deriv (deriv u) x * ψ x + deriv u x * deriv ψ x) =
          deriv u b * ψ b - deriv u a * ψ a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (hu'_diff x).hasDerivAt.mul (hψ_diff x).hasDerivAt)
          (((hddu_cont.mul hψ_cont).add (hdu_cont.mul hdψ_cont)).intervalIntegrable a b)
      have h1 := intervalIntegral.integral_add (μ := volume)
        ((hddu_cont.mul hψ_cont).intervalIntegrable a b)
        ((hdu_cont.mul hdψ_cont).intervalIntegrable a b)
      have hR_int : IntervalIntegrable
          (fun x => ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x * ψ x) volume a b := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab.le]
        exact ((continuousOn_const.mul hR).mul hu_cont.continuousOn).mul hψ_cont.continuousOn
      have hsplit1 : ∫ x in a..b,
            deriv u x * deriv ψ x + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x * ψ x =
          (∫ x in a..b, deriv u x * deriv ψ x) +
            ∫ x in a..b, ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x * ψ x :=
        intervalIntegral.integral_add (μ := volume) ((hdu_cont.mul hdψ_cont).intervalIntegrable a b) hR_int
      dsimp only [Pi.add_apply, Pi.mul_apply] at h1
      have hsplit2 : ∫ x in a..b,
            (-deriv (deriv u) x + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x) * ψ x =
          -(∫ x in a..b, deriv (deriv u) x * ψ x) +
            ∫ x in a..b, ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x * ψ x := by
        have heq : (fun x => (-deriv (deriv u) x +
              ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x) * ψ x) =
            (fun x => -(deriv (deriv u) x * ψ x) +
              ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * u x * ψ x) := by
          ext x; ring
        have hneg_int : IntervalIntegrable (fun x => -(deriv (deriv u) x * ψ x)) volume a b :=
          (hddu_cont.mul hψ_cont).neg.intervalIntegrable a b
        rw [heq, intervalIntegral.integral_add (μ := volume) hneg_int hR_int,
          intervalIntegral.integral_neg]
      linarith
    refine ⟨hibp_fn, ?_⟩
    intro α hα u ψ hu hψ hu_pos
    set c_n : ℝ := (n - 2 : ℝ) / (4 * (n - 1 : ℝ))
    set E : (ℝ → ℝ) → ℝ := fun φ =>
      (∫ x in a..b, (deriv φ x) ^ 2 + c_n * R x * (φ x) ^ 2) +
        ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2)
    set B : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun f g =>
      (∫ x in a..b, deriv f x * deriv g x + c_n * R x * f x * g x) +
        ((n - 2 : ℝ) / 2) * (h_b * f b * g b + h_a * f a * g a)
    set J : (ℝ → ℝ) → ℝ := fun φ => ∫ x in a..b, (φ x) ^ (α + 1)
    have hu_cont : Continuous u := hu.continuous
    have hψ_cont : Continuous ψ := hψ.continuous
    have hdu_cont : Continuous (deriv u) := (hu.deriv' : ContDiff ℝ 1 (deriv u)).continuous
    have hdψ_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
    have hJu_pos : 0 < J u := by
      have hcont : ContinuousOn (fun x => (u x) ^ (α + 1)) (Set.Icc a b) :=
        fun x hx => (hu_cont.continuousAt.rpow_const (Or.inl (hu_pos x hx).ne')).continuousWithinAt
      exact intervalIntegral.integral_pos hab hcont
        (fun x hx => (Real.rpow_pos_of_pos (hu_pos x (Set.Ioc_subset_Icc_self hx)) _).le)
        ⟨a, Set.left_mem_Icc.mpr hab.le, Real.rpow_pos_of_pos (hu_pos a (Set.left_mem_Icc.mpr hab.le)) _⟩
    refine ⟨hJu_pos, ?_⟩
    -- Derivative of E(u + t * ψ) at t = 0
    have hE_eq : ∀ t : ℝ, E (fun x => u x + t * ψ x) = E u + 2 * B u ψ * t + E ψ * t ^ 2 := by
      intro t
      have hd : ∀ x, deriv (fun y => u y + t * ψ y) x = deriv u x + t * deriv ψ x := fun x =>
        ((hu.differentiable (by norm_num) x).hasDerivAt.add
          ((hψ.differentiable one_ne_zero x).hasDerivAt.const_mul t)).deriv
      have hInt_uu : IntervalIntegrable (fun x => (deriv u x) ^ 2 + c_n * R x * (u x) ^ 2) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab.le]
        exact (hdu_cont.pow 2).continuousOn.add ((continuousOn_const.mul hR).mul (hu_cont.pow 2).continuousOn)
      have hInt_uψ : IntervalIntegrable (fun x => deriv u x * deriv ψ x + c_n * R x * u x * ψ x) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab.le]
        exact (hdu_cont.mul hdψ_cont).continuousOn.add
          (((continuousOn_const.mul hR).mul hu_cont.continuousOn).mul hψ_cont.continuousOn)
      have hInt_ψψ : IntervalIntegrable (fun x => (deriv ψ x) ^ 2 + c_n * R x * (ψ x) ^ 2) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab.le]
        exact (hdψ_cont.pow 2).continuousOn.add ((continuousOn_const.mul hR).mul (hψ_cont.pow 2).continuousOn)
      have hfun : (fun x => (deriv (fun y => u y + t * ψ y) x) ^ 2 + c_n * R x * (u x + t * ψ x) ^ 2) =
          (fun x => ((deriv u x) ^ 2 + c_n * R x * (u x) ^ 2) +
            (2 * t) * (deriv u x * deriv ψ x + c_n * R x * u x * ψ x) +
            (t ^ 2) * ((deriv ψ x) ^ 2 + c_n * R x * (ψ x) ^ 2)) := by
        ext x; rw [hd x]; ring
      dsimp only [E, B]
      rw [hfun,
        intervalIntegral.integral_add (hInt_uu.add (hInt_uψ.const_mul (2 * t))) (hInt_ψψ.const_mul (t ^ 2)),
        intervalIntegral.integral_add hInt_uu (hInt_uψ.const_mul (2 * t)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    have hE_deriv : HasDerivAt (fun t : ℝ => E (fun x => u x + t * ψ x)) (2 * B u ψ) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ => E u + 2 * B u ψ * t + E ψ * t ^ 2)
          (0 + 2 * B u ψ * 1 + E ψ * (2 * (0 : ℝ) ^ 1)) 0 :=
        ((hasDerivAt_const 0 (E u)).add ((hasDerivAt_id 0).const_mul (2 * B u ψ))).add
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (E ψ))
      have h' : HasDerivAt (fun t : ℝ => E u + 2 * B u ψ * t + E ψ * t ^ 2) (2 * B u ψ) 0 :=
        hpoly.congr_deriv (by ring)
      exact h'.congr_of_eventuallyEq (Eventually.of_forall hE_eq)
    -- Derivative of J(u + t * ψ) at t = 0 via dominated convergence
    have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
    obtain ⟨x_m, hx_m, hmin⟩ := isCompact_Icc.exists_isMinOn hne hu_cont.continuousOn
    obtain ⟨x_U, hx_U, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont.continuousOn
    obtain ⟨x_M, hx_M, hMmax⟩ := isCompact_Icc.exists_isMaxOn hne hψ_cont.abs.continuousOn
    set m : ℝ := u x_m
    set U : ℝ := u x_U
    set M : ℝ := |ψ x_M| + 1
    have hm_pos : 0 < m := hu_pos x_m hx_m
    have hM_pos : 0 < M := by positivity
    set ε : ℝ := m / (2 * M)
    have hε_pos : 0 < ε := by positivity
    have hlow : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ x ∈ Set.Icc a b, m / 2 ≤ u x + t * ψ x := by
      intro t ht x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hψb : |ψ x| ≤ M := (hMmax hx).trans (by linarith)
      have htb : |t * ψ x| ≤ m / 2 := by
        rw [abs_mul]
        calc |t| * |ψ x| ≤ ε * M := by nlinarith [abs_nonneg t, abs_nonneg (ψ x)]
          _ = m / 2 := by dsimp [ε]; field_simp
      have h1 : -(m / 2) ≤ t * ψ x := by linarith [(abs_le.mp htb).1]
      linarith [show m ≤ u x from hmin hx]
    have hupp : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ x ∈ Set.Icc a b, u x + t * ψ x ≤ U + m / 2 := by
      intro t ht x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hψb : |ψ x| ≤ M := (hMmax hx).trans (by linarith)
      have htb : |t * ψ x| ≤ m / 2 := by
        rw [abs_mul]
        calc |t| * |ψ x| ≤ ε * M := by nlinarith [abs_nonneg t, abs_nonneg (ψ x)]
          _ = m / 2 := by dsimp [ε]; field_simp
      have h1 : t * ψ x ≤ m / 2 := (abs_le.mp htb).2
      linarith [show u x ≤ U from hmax hx]
    set Cbound : ℝ := (α + 1) * (U + m / 2) ^ α * M
    have hJ_deriv_res : HasDerivAt
        (fun t : ℝ => ∫ x in Set.Ioc a b, (u x + t * ψ x) ^ (α + 1))
        (∫ x in Set.Ioc a b, (α + 1) * (u x) ^ α * ψ x) 0 := by
      have hres := _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Set.Ioc a b))
        (F := fun t x => (u x + t * ψ x) ^ (α + 1))
        (F' := fun t x => (α + 1) * (u x + t * ψ x) ^ α * ψ x)
        (x₀ := (0 : ℝ))
        (s := Metric.ball (0 : ℝ) ε)
        (bound := fun _ => Cbound)
        (Metric.ball_mem_nhds 0 hε_pos)
        (by
          filter_upwards [Metric.ball_mem_nhds 0 hε_pos] with t ht
          have hcont_t : ContinuousOn (fun x => (u x + t * ψ x) ^ (α + 1)) (Set.Icc a b) := by
            intro x hx
            have hpos : 0 < u x + t * ψ x := by linarith [hlow t ht x hx]
            exact ((hu_cont.add (continuous_const.mul hψ_cont)).continuousAt.rpow_const
              (Or.inl hpos.ne')).continuousWithinAt
          exact (hcont_t.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by
          have hcont_0 : ContinuousOn (fun x => (u x + (0 : ℝ) * ψ x) ^ (α + 1)) (Set.Icc a b) := by
            intro x hx
            have hpos : 0 < u x + (0 : ℝ) * ψ x := by simpa using hu_pos x hx
            exact ((hu_cont.add (continuous_const.mul hψ_cont)).continuousAt.rpow_const
              (Or.inl hpos.ne')).continuousWithinAt
          exact (hcont_0.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        (by
          have hcont' : ContinuousOn (fun x => (α + 1) * (u x) ^ α * ψ x) (Set.Icc a b) := by
            intro x hx
            exact (((continuous_const.mul (continuous_id)).continuousAt.comp
              (hu_cont.continuousAt.rpow_const (Or.inl (hu_pos x hx).ne'))).mul
              hψ_cont.continuousAt).continuousWithinAt
          simpa using (hcont'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          intro t ht
          have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
          have hpos : 0 < u x + t * ψ x := by linarith [hlow t ht x hx']
          have hle : u x + t * ψ x ≤ U + m / 2 := hupp t ht x hx'
          have hψb : |ψ x| ≤ M := (hMmax hx').trans (by linarith)
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (by linarith : 0 < α + 1),
            abs_of_pos (Real.rpow_pos_of_pos hpos α)]
          have hrp : (u x + t * ψ x) ^ α ≤ (U + m / 2) ^ α :=
            Real.rpow_le_rpow hpos.le hle (by linarith)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hrp (by linarith))
            hψb (abs_nonneg _)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)))
        (by
          have hfin : volume (Set.Ioc a b) < ⊤ := by
            rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
          exact integrableOn_const (hs := hfin.ne))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          intro t ht
          have hpos : 0 < u x + t * ψ x := by linarith [hlow t ht x (Set.Ioc_subset_Icc_self hx)]
          have hlin : HasDerivAt (fun s : ℝ => u x + s * ψ x) (ψ x) t :=
            ((hasDerivAt_const t (u x)).add ((hasDerivAt_id t).mul_const (ψ x))).congr_deriv (by ring)
          have hrp : HasDerivAt (fun s : ℝ => (u x + s * ψ x) ^ (α + 1))
              (ψ x * (α + 1) * (u x + t * ψ x) ^ ((α + 1) - 1)) t :=
            hlin.rpow_const (p := α + 1) (Or.inl hpos.ne')
          exact hrp.congr_deriv (by ring_nf))
      simpa using hres.2
    have hJ_deriv : HasDerivAt (fun t : ℝ => J (fun x => u x + t * ψ x))
        ((α + 1) * ∫ x in a..b, (u x) ^ α * ψ x) 0 := by
      have heq1 : (fun t : ℝ => J (fun x => u x + t * ψ x)) =
          (fun t : ℝ => ∫ x in Set.Ioc a b, (u x + t * ψ x) ^ (α + 1)) := by
        ext t; exact intervalIntegral.integral_of_le hab.le
      rw [heq1]
      refine hJ_deriv_res.congr_deriv ?_
      rw [← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    have hJpow_deriv : HasDerivAt (fun t : ℝ => (J (fun x => u x + t * ψ x)) ^ (2 / (α + 1)))
        (2 * (J u) ^ (2 / (α + 1) - 1) * ∫ x in a..b, (u x) ^ α * ψ x) 0 := by
      have h0eq : (J fun x => u x + (0 : ℝ) * ψ x) = J u := by simp [J]
      have h1 := hJ_deriv.rpow_const (p := 2 / (α + 1)) (Or.inl (by rw [h0eq]; exact hJu_pos.ne'))
      refine h1.congr_deriv ?_
      rw [h0eq]
      have hne1 : α + 1 ≠ 0 := by linarith
      field_simp [hne1]
    have h0eq : (J fun x => u x + (0 : ℝ) * ψ x) = J u := by simp [J]
    have hQ_deriv := hE_deriv.div hJpow_deriv (by rw [h0eq]; exact (Real.rpow_pos_of_pos hJu_pos _).ne')
    refine hQ_deriv.congr_deriv ?_
    set β : ℝ := 2 / (α + 1)
    have hJβ_pos : 0 < (J u) ^ β := Real.rpow_pos_of_pos hJu_pos β
    have hE0eq : (E fun x => u x + (0 : ℝ) * ψ x) = E u := by simp [E]
    have hneg : (J u) ^ (-β) = ((J u) ^ β)⁻¹ := Real.rpow_neg hJu_pos.le β
    have hsq : ((J u) ^ β) ^ 2 = (J u) ^ β * (J u) ^ β := sq _
    change (2 * B u ψ * (J fun x => u x + (0 : ℝ) * ψ x) ^ β -
        (E fun x => u x + (0 : ℝ) * ψ x) * (2 * (J u) ^ (β - 1) * ∫ x in a..b, (u x) ^ α * ψ x)) /
        ((J fun x => u x + (0 : ℝ) * ψ x) ^ β) ^ 2 =
      2 * (J u) ^ (-β) * (B u ψ - (E u / (J u) ^ β) * (J u) ^ (β - 1) * ∫ x in a..b, (u x) ^ α * ψ x)
    rw [h0eq, hE0eq, hneg, hsq]
    field_simp [hJβ_pos.ne']
  · -- Part 2: homogeneity and critical scaling exponent on R^n
    intro n hn α hα φ c hc

    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hE_scale_c : ∫ x : Fin n → ℝ, ‖fderiv ℝ (fun y => c * φ y) x‖ ^ 2 =
        c ^ 2 * ∫ x : Fin n → ℝ, ‖fderiv ℝ φ x‖ ^ 2 := by
      have hf : ∀ x : Fin n → ℝ, ‖fderiv ℝ (fun y => c * φ y) x‖ ^ 2 =
          c ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 := by
        intro x
        have hfd : fderiv ℝ (fun y => c * φ y) x = c • fderiv ℝ φ x := by
          by_cases hd : DifferentiableAt ℝ φ x
          · exact fderiv_const_mul hd c
          · have hnd : ¬ DifferentiableAt ℝ (fun y => c * φ y) x := fun h =>
              hd (by simpa [hc] using h.const_mul c⁻¹)
            rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd, smul_zero]
        rw [hfd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hf, MeasureTheory.integral_const_mul]
    have hJ_scale_c : ∫ x : Fin n → ℝ, |c * φ x| ^ (α + 1) =
        |c| ^ (α + 1) * ∫ x : Fin n → ℝ, |φ x| ^ (α + 1) := by
      have hf : ∀ x : Fin n → ℝ, |c * φ x| ^ (α + 1) = |c| ^ (α + 1) * |φ x| ^ (α + 1) := by
        intro x; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
      simp_rw [hf, MeasureTheory.integral_const_mul]
    have hhomog : (∫ x : Fin n → ℝ, ‖fderiv ℝ (fun y => c * φ y) x‖ ^ 2) /
          (∫ x : Fin n → ℝ, |c * φ x| ^ (α + 1)) ^ (2 / (α + 1)) =
        (∫ x : Fin n → ℝ, ‖fderiv ℝ φ x‖ ^ 2) /
          (∫ x : Fin n → ℝ, |φ x| ^ (α + 1)) ^ (2 / (α + 1)) := by
      rw [hE_scale_c, hJ_scale_c]
      have hJnn : 0 ≤ ∫ x : Fin n → ℝ, |φ x| ^ (α + 1) :=
        MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) hJnn,
        ← Real.rpow_mul (abs_nonneg c), mul_div_cancel₀ _ (by linarith : α + 1 ≠ 0)]
      have hcpow : |c| ^ (2 : ℝ) = c ^ 2 := by norm_cast; exact sq_abs c
      rw [hcpow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
    refine ⟨hhomog, ?_⟩
    intro lam hlam
    dsimp only
    have hE_lam : ∫ x : Fin n → ℝ,
          ‖fderiv ℝ (fun y => lam ^ ((n - 2 : ℝ) / 2) * φ (lam • y)) x‖ ^ 2 =
        ∫ x : Fin n → ℝ, ‖fderiv ℝ φ x‖ ^ 2 := by
      have hf : ∀ x : Fin n → ℝ,
          ‖fderiv ℝ (fun y => lam ^ ((n - 2 : ℝ) / 2) * φ (lam • y)) x‖ ^ 2 =
          lam ^ n * ‖fderiv ℝ φ (lam • x)‖ ^ 2 := by
        intro x
        have hcomp_fd : fderiv ℝ (fun y => φ (lam • y)) x = lam • fderiv ℝ φ (lam • x) := by
          by_cases hd : DifferentiableAt ℝ φ (lam • x)
          · have h1 : HasFDerivAt (fun y : Fin n → ℝ => lam • y)
                (lam • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
              (hasFDerivAt_id x).const_smul lam
            have h2 : HasFDerivAt (fun y : Fin n → ℝ => φ (lam • y))
                ((fderiv ℝ φ (lam • x)).comp (lam • ContinuousLinearMap.id ℝ (Fin n → ℝ))) x :=
              hd.hasFDerivAt.comp x h1
            rw [h2.fderiv]
            ext v; simp
          · have hnd : ¬ DifferentiableAt ℝ (fun y => φ (lam • y)) x := by
              intro h
              have hinv : HasFDerivAt (fun y : Fin n → ℝ => lam⁻¹ • y)
                  (lam⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) (lam • x) :=
                (hasFDerivAt_id (lam • x)).const_smul lam⁻¹
              have hback : DifferentiableAt ℝ (fun y => φ (lam • (lam⁻¹ • y))) (lam • x) :=
                (show DifferentiableAt ℝ (fun y => φ (lam • y)) (lam⁻¹ • (lam • x)) by
                  simpa [hlam.ne'] using h).comp (lam • x) hinv.differentiableAt
              exact hd (by simpa [hlam.ne'] using hback)
            rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd, smul_zero]
        have hfd : fderiv ℝ (fun y => lam ^ ((n - 2 : ℝ) / 2) * φ (lam • y)) x =
            (lam ^ ((n - 2 : ℝ) / 2) * lam) • fderiv ℝ φ (lam • x) := by
          by_cases hd : DifferentiableAt ℝ (fun y => φ (lam • y)) x
          · rw [fderiv_const_mul hd, hcomp_fd, mul_smul]
          · have hcp_pos : 0 < lam ^ ((n - 2 : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
            have hnd : ¬ DifferentiableAt ℝ (fun y => lam ^ ((n - 2 : ℝ) / 2) * φ (lam • y)) x :=
              fun h => hd (by simpa [hcp_pos.ne'] using h.const_mul (lam ^ ((n - 2 : ℝ) / 2))⁻¹)
            have h0 : fderiv ℝ (fun y => φ (lam • y)) x = 0 := fderiv_zero_of_not_differentiableAt hd
            rw [hcomp_fd] at h0
            have h0' : fderiv ℝ φ (lam • x) = 0 := (smul_eq_zero.mp h0).resolve_left hlam.ne'
            rw [fderiv_zero_of_not_differentiableAt hnd, h0', smul_zero]
        rw [hfd, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos hlam _) hlam), mul_pow]
        congr 1
        have heq : (lam ^ ((n - 2 : ℝ) / 2) * lam) ^ 2 = lam ^ (n : ℝ) := by
          rw [← Real.rpow_add_one hlam.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le]
          congr 1; push_cast; ring
        rw [heq, Real.rpow_natCast]
      simp_rw [hf, MeasureTheory.integral_const_mul]
      rw [Measure.integral_comp_smul_of_nonneg volume (fun y => ‖fderiv ℝ φ y‖ ^ 2) lam (hR := hlam.le)]
      simp only [Module.finrank_fin_fun, smul_eq_mul]
      have hne : lam ^ n ≠ 0 := pow_ne_zero n hlam.ne'
      field_simp [hne]
    have hJ_lam : ∫ x : Fin n → ℝ,
          |lam ^ ((n - 2 : ℝ) / 2) * φ (lam • x)| ^ (α + 1) =
        lam ^ ((n - 2 : ℝ) * (α + 1) / 2 - (n : ℝ)) *
          ∫ x : Fin n → ℝ, |φ x| ^ (α + 1) := by
      have hf : ∀ x : Fin n → ℝ,
          |lam ^ ((n - 2 : ℝ) / 2) * φ (lam • x)| ^ (α + 1) =
          lam ^ ((n - 2 : ℝ) * (α + 1) / 2) * |φ (lam • x)| ^ (α + 1) := by
        intro x
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam _),
          Real.mul_rpow (Real.rpow_nonneg hlam.le _) (abs_nonneg _),
          ← Real.rpow_mul hlam.le]
        congr 2; ring
      simp_rw [hf, MeasureTheory.integral_const_mul]
      rw [Measure.integral_comp_smul_of_nonneg volume (fun y => |φ y| ^ (α + 1)) lam (hR := hlam.le)]
      simp only [Module.finrank_fin_fun, smul_eq_mul]
      rw [← mul_assoc]
      congr 1
      rw [Real.rpow_sub hlam, Real.rpow_natCast, ← div_eq_mul_inv]
    have hQ_lam : (∫ x : Fin n → ℝ,
            ‖fderiv ℝ (fun y => lam ^ ((n - 2 : ℝ) / 2) * φ (lam • y)) x‖ ^ 2) /
          (∫ x : Fin n → ℝ, |lam ^ ((n - 2 : ℝ) / 2) * φ (lam • x)| ^ (α + 1)) ^ (2 / (α + 1)) =
        lam ^ (2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ)) *
          ((∫ x : Fin n → ℝ, ‖fderiv ℝ φ x‖ ^ 2) /
            (∫ x : Fin n → ℝ, |φ x| ^ (α + 1)) ^ (2 / (α + 1))) := by
      rw [hE_lam, hJ_lam]
      have hJnn : 0 ≤ ∫ x : Fin n → ℝ, |φ x| ^ (α + 1) :=
        MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hJnn, ← Real.rpow_mul hlam.le]
      have hexp : -(((n - 2 : ℝ) * (α + 1) / 2 - (n : ℝ)) * (2 / (α + 1))) =
          2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) := by
        have hne : α + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [div_mul_eq_div_div, div_eq_mul_inv _ (lam ^ _), ← Real.rpow_neg hlam.le, hexp]
      ring
    have hpos1 : 0 < α + 1 := by linarith
    have hpos2 : 0 < (n - 2 : ℝ) := by linarith
    have hlt : α < (n + 2 : ℝ) / (n - 2 : ℝ) ↔ 0 < 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) := by
      rw [lt_div_iff₀ hpos2, sub_pos, lt_div_iff₀ hpos1]
      constructor <;> intro h <;> linarith
    have heq : α = (n + 2 : ℝ) / (n - 2 : ℝ) ↔ 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) = 0 := by
      rw [eq_div_iff hpos2.ne', sub_eq_zero, div_eq_iff hpos1.ne']
      constructor <;> intro h <;> linarith
    have hgt : (n + 2 : ℝ) / (n - 2 : ℝ) < α ↔ 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) < 0 := by
      rw [div_lt_iff₀ hpos2, sub_neg, div_lt_iff₀ hpos1]
      constructor <;> intro h <;> linarith
    exact ⟨hE_lam, hJ_lam, hQ_lam, hlt, heq, hgt⟩
  · -- Part 3: nonnegativity and trivial kernel
    intro n hn a b hab R hR hR_nn h_a h_b ha_nn hb_nn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hcn_pos : 0 < (n - 2 : ℝ) / (4 * (n - 1 : ℝ)) := div_pos hn2_pos (by linarith)
    have hbd_pos : 0 < (n - 2 : ℝ) / 2 := by linarith
    have hnonneg : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ →
        0 ≤ (∫ x in a..b, (deriv φ x) ^ 2 + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2) +
          ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2) := by
      intro φ hφ
      have hint_nn : 0 ≤ ∫ x in a..b, (deriv φ x) ^ 2 +
            ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 :=
        intervalIntegral.integral_nonneg hab.le (fun x hx => by
          have := hR_nn x hx; positivity)
      have hbd_nn : 0 ≤ ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2) := by positivity
      linarith
    refine ⟨hnonneg, ?_⟩
    intro hstrict φ hφ
    constructor
    · intro hzero
      have hint_nn : 0 ≤ ∫ x in a..b, (deriv φ x) ^ 2 +
            ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 :=
        intervalIntegral.integral_nonneg hab.le (fun x hx => by
          have := hR_nn x hx; positivity)
      have hbd_nn : 0 ≤ ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2) := by positivity
      have hint_0 : ∫ x in a..b, (deriv φ x) ^ 2 +
            ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 = 0 := by linarith
      have hbd_0 : h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2 = 0 := by nlinarith
      have hcont : ContinuousOn (fun x => (deriv φ x) ^ 2 +
            ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2) (Set.Icc a b) :=
        ((hφ.continuous_deriv le_rfl).pow 2).continuousOn.add
          ((continuousOn_const.mul hR).mul (hφ.continuous.pow 2).continuousOn)
      have hpt_0 : ∀ x ∈ Set.Icc a b,
          (deriv φ x) ^ 2 + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 = 0 := by
        intro x hx
        by_contra hne
        have hpos : 0 < (deriv φ x) ^ 2 + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 :=
          lt_of_le_of_ne (by have := hR_nn x hx; positivity) (Ne.symm hne)
        have hpos_int : 0 < ∫ t in a..b, (deriv φ t) ^ 2 +
              ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R t * (φ t) ^ 2 :=
          intervalIntegral.integral_pos hab hcont
            (fun t ht => by have := hR_nn t (Set.Ioc_subset_Icc_self ht); positivity) ⟨x, hx, hpos⟩
        linarith
      have hderiv_0 : ∀ x ∈ Set.Icc a b, deriv φ x = 0 := by
        intro x hx
        have h1 := hpt_0 x hx
        have h2 : 0 ≤ ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 := by
          have := hR_nn x hx; positivity
        nlinarith [sq_nonneg (deriv φ x)]
      have hconst : ∀ x ∈ Set.Icc a b, φ x = φ a := by
        intro x hx
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := a) (b := x)
          (fun y _ => (hφ.differentiable one_ne_zero y).hasDerivAt)
          ((hφ.continuous_deriv le_rfl).intervalIntegrable a x)
        have h0 : ∫ y in a..x, deriv φ y = 0 := by
          have hzero_ae : ∀ᵐ y ∂volume, y ∈ Set.uIoc a x → deriv φ y = 0 :=
          Filter.Eventually.of_forall fun y hy => by
            rw [Set.uIoc_of_le hx.1] at hy; exact hderiv_0 y ⟨hy.1.le, hy.2.trans hx.2⟩
          exact (intervalIntegral.integral_congr_ae hzero_ae).trans intervalIntegral.integral_zero
        linarith
      have hφa_0 : φ a = 0 := by
        have hsq0 : (φ a) ^ 2 = 0 := by
          rcases hstrict with ha_pos | hb_pos | ⟨x₀, hx₀, hRx₀⟩
          · nlinarith [sq_nonneg (φ a), sq_nonneg (φ b)]
          · have hfb := hconst b (Set.right_mem_Icc.mpr hab.le)
            rw [hfb] at hbd_0
            nlinarith [sq_nonneg (φ a)]
          · have h1 := hpt_0 x₀ hx₀
            rw [hconst x₀ hx₀] at h1
            nlinarith [sq_nonneg (deriv φ x₀), sq_nonneg (φ a), mul_pos hcn_pos hRx₀]
        exact sq_eq_zero_iff.mp hsq0
      intro x hx
      rw [hconst x hx, hφa_0]
    · intro hφ0
      have hd0 : ∀ x ∈ Set.Ioo a b, deriv φ x = 0 := by
        intro x hx
        have heq : φ =ᶠ[nhds x] fun _ => 0 :=
          Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) (fun y hy => hφ0 y hy)
        rw [heq.deriv_eq, deriv_const]
      have hint_0 : ∫ x in a..b, (deriv φ x) ^ 2 +
            ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 = 0 := by
        have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
            (deriv φ x) ^ 2 + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2 = 0 := by
          have hne_b : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
          filter_upwards [hne_b] with x hxb hx
          rw [Set.uIoc_of_le hab.le] at hx
          have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
          rw [hd0 x hx_oo, hφ0 x (Set.Ioo_subset_Icc_self hx_oo)]; ring
        calc ∫ x in a..b, (deriv φ x) ^ 2 + ((n - 2 : ℝ) / (4 * (n - 1 : ℝ))) * R x * (φ x) ^ 2
            = ∫ _x in a..b, (0 : ℝ) := intervalIntegral.integral_congr_ae hae
          _ = 0 := intervalIntegral.integral_zero
      dsimp only
      rw [hint_0, hφ0 a (Set.left_mem_Icc.mpr hab.le), hφ0 b (Set.right_mem_Icc.mpr hab.le)]
      ring
  · exact robin_part4
