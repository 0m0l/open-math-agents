import OMAStatements.S_mo_184561
import Mathlib

open Filter MeasureTheory OMA.S_mo_184561

private lemma hasDerivAt_tanh_mul (k x : ℝ) :
    HasDerivAt (fun s => Real.tanh (k * s)) (k / Real.cosh (k * x) ^ 2) x := by
  have hc : Real.cosh (k * x) ≠ 0 := (Real.cosh_pos _).ne'
  have ht : HasDerivAt Real.tanh (1 / Real.cosh (k * x) ^ 2) (k * x) := by
    have h : HasDerivAt (fun u => Real.sinh u / Real.cosh u)
        ((Real.cosh (k * x) * Real.cosh (k * x) - Real.sinh (k * x) * Real.sinh (k * x)) /
          Real.cosh (k * x) ^ 2) (k * x) :=
      (Real.hasDerivAt_sinh (k * x)).div (Real.hasDerivAt_cosh (k * x)) hc
    have hf : (fun u => Real.sinh u / Real.cosh u) = Real.tanh :=
      funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
    rw [hf] at h
    exact h.congr_deriv (by have := Real.cosh_sq_sub_sinh_sq (k * x); field_simp [hc]; linarith)
  have hl : HasDerivAt (fun s => k * s) k x :=
    ((hasDerivAt_id' x).const_mul k).congr_deriv (by ring)
  exact (ht.comp x hl).congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_184561.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Sharp 1D Morrey-Holder inequality via Young's inequality (no MeasureTheory.Lp boilerplate!)
    intro u a b p hu hab hp
    have hp_pos : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    set q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := div_pos hp_pos hp1
    have hconj : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp, ?_⟩
      dsimp only [q]; field_simp [hp_pos.ne', hp1.ne']; ring
    have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hdu_cont : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
    have hftc : ∫ s in a..b, deriv u s = u b - u a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hu_diff s).hasDerivAt)
        (hdu_cont.intervalIntegrable a b)
    have hL : |u b - u a| ≤ ∫ s in a..b, |deriv u s| := by
      rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs hab
    set I : ℝ := ∫ s in a..b, |deriv u s| ^ p
    have hI_cont : Continuous (fun s => |deriv u s| ^ p) :=
      (hdu_cont.abs).rpow_const fun _ => Or.inr hp_pos.le
    have hI_nn : 0 ≤ I :=
      intervalIntegral.integral_nonneg hab fun s _ => Real.rpow_nonneg (abs_nonneg _) _
    have hba_nn : 0 ≤ b - a := by linarith
    have hgoal_from_pos : ∀ ε : ℝ, 0 < ε →
        |u b - u a| ≤ (b - a + ε) ^ (1 - 1 / p) * (I + ε) ^ (1 / p) := by
      intro ε hε
      set A : ℝ := (b - a + ε) ^ (1 / q)
      set B : ℝ := (I + ε) ^ (1 / p)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos (by linarith) _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
      have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
      have hyoung : ∀ s ∈ Set.Icc a b,
          |deriv u s| / (A * B) ≤
            (1 / A ^ q) / q + (|deriv u s| ^ p / B ^ p) / p := by
        intro s _
        have h := Real.geom_mean_le_arith_mean2_weighted
          (w₁ := 1 / q) (w₂ := 1 / p) (p₁ := (1 / A) ^ q) (p₂ := (|deriv u s| / B) ^ p)
          (by positivity) (by positivity) (by positivity) (by positivity)
          (by simpa [one_div] using hconj.symm.inv_add_inv_eq_one)
        have hl : ((1 / A) ^ q) ^ (1 / q) * ((|deriv u s| / B) ^ p) ^ (1 / p) =
            |deriv u s| / (A * B) := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hq_pos.ne', mul_one_div_cancel hp_pos.ne',
            Real.rpow_one, Real.rpow_one]
          ring
        have hAq_inv : (1 / A) ^ q = 1 / A ^ q := by
          rw [one_div, Real.inv_rpow hA_pos.le, ← one_div]
        rw [hl, Real.div_rpow (abs_nonneg _) hB_pos.le, hAq_inv] at h
        calc |deriv u s| / (A * B)
            ≤ 1 / q * (1 / A ^ q) + 1 / p * (|deriv u s| ^ p / B ^ p) := h
          _ = (1 / A ^ q) / q + (|deriv u s| ^ p / B ^ p) / p := by ring
      have hint_l : Continuous (fun s => |deriv u s| / (A * B)) := hdu_cont.abs.div_const _
      have hint_r1 : Continuous (fun _ : ℝ => (1 / A ^ q) / q) := continuous_const
      have hint_r2 : Continuous (fun s => (|deriv u s| ^ p / B ^ p) / p) :=
        (hI_cont.div_const _).div_const _
      have hm := intervalIntegral.integral_mono_on (μ := volume) hab
        (hint_l.intervalIntegrable (μ := volume) a b)
        ((hint_r1.add hint_r2).intervalIntegrable (μ := volume) a b) hyoung
      have hadd := intervalIntegral.integral_add (μ := volume)
        (hint_r1.intervalIntegrable a b) (hint_r2.intervalIntegrable a b)
      change ∫ s in a..b, ((1 / A ^ q) / q + (|deriv u s| ^ p / B ^ p) / p) =
        (∫ _ in a..b, (1 / A ^ q) / q) + ∫ s in a..b, (|deriv u s| ^ p / B ^ p) / p at hadd
      dsimp only [Pi.add_apply] at hm
      rw [hadd, intervalIntegral.integral_div, intervalIntegral.integral_div,
        intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at hm
      have hAq : A ^ q = b - a + ε := by
        dsimp only [A]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hBp : B ^ p = I + ε := by
        dsimp only [B]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have h1 : (b - a) * ((1 / A ^ q) / q) ≤ 1 / q := by
        rw [hAq]; have hle1 : (b - a) / (b - a + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have h := mul_le_mul_of_nonneg_right hle1 (div_nonneg zero_le_one hq_pos.le)
        calc (b - a) * ((1 / (b - a + ε)) / q) = (b - a) / (b - a + ε) * (1 / q) := by ring
          _ ≤ 1 * (1 / q) := h
          _ = 1 / q := one_mul _
      have h2 : I / B ^ p / p ≤ 1 / p := by
        rw [hBp]; have hle1 : I / (I + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have h := mul_le_mul_of_nonneg_right hle1 (div_nonneg zero_le_one hp_pos.le)
        calc I / (I + ε) / p = I / (I + ε) * (1 / p) := by ring
          _ ≤ 1 * (1 / p) := h
          _ = 1 / p := one_mul _
      have hsum1 : 1 / q + 1 / p = 1 := by
        simpa [one_div] using hconj.symm.inv_add_inv_eq_one
      have h_pull : ∫ s in a..b, |deriv u s| ^ p / B ^ p / p = I / B ^ p / p := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
      rw [h_pull] at hm
      have hdiv_le : (∫ s in a..b, |deriv u s|) / (A * B) ≤ 1 := by
        linarith [show (b - a) * 1 / A ^ q / q = (b - a) * (1 / A ^ q / q) by ring]
      have hmul := (div_le_one hAB_pos).mp hdiv_le
      have hexp_eq : 1 / q = 1 - 1 / p := by
        dsimp only [q]; field_simp [hp_pos.ne', hp1.ne']
      exact hL.trans (hmul.trans_eq (by dsimp only [A, B]; rw [hexp_eq]))
    have ht : Tendsto (fun ε : ℝ => (b - a + ε) ^ (1 - 1 / p) * (I + ε) ^ (1 / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((b - a) ^ (1 - 1 / p) * I ^ (1 / p))) := by
      have he1 : 0 ≤ 1 - 1 / p := by
        have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp.le; linarith
      have hc1 : Continuous (fun ε : ℝ => (b - a + ε) ^ (1 - 1 / p)) :=
        (continuous_const.add continuous_id').rpow_const fun _ => Or.inr he1
      have hc2 : Continuous (fun ε : ℝ => (I + ε) ^ (1 / p)) :=
        (continuous_const.add continuous_id').rpow_const fun _ => Or.inr (by positivity)
      simpa [add_zero] using ((hc1.tendsto 0).mul (hc2.tendsto 0)).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε =>
      hgoal_from_pos ε (Set.mem_Ioi.mp hε))
  · -- (2) m-dimensional p-energy scaling exponent
    intro m p lam hlam
    refine ⟨by rw [← Real.rpow_add hlam]; rfl,
      ⟨fun h => by linarith, fun h => by linarith⟩,
      fun h => by rw [h, sub_self, Real.rpow_zero]⟩
  · -- (3) Strict convexity (p = 2) and 1D p-Laplace affine solutions
    intro u a b p _
    refine ⟨by ring, by nlinarith [sq_nonneg (a - b)], ?_⟩
    intro x haff
    have hd : deriv u = fun _ => b := by
      ext s
      rw [show u = fun r => a + b * r from funext haff]
      exact (((hasDerivAt_id' s).const_mul b).const_add a).deriv.trans (by ring)
    rw [hd, deriv_const]
  · -- (4) Breakdown of Holder modulus at p = 1 and tanh(kx) example
    intro p
    refine ⟨?_, by norm_num, ?_⟩
    · intro hp
      constructor
      · intro h; have : 1 / p < 1 := (div_lt_one hp).mpr h; linarith
      · intro h
        have : 1 / p < 1 := by linarith
        exact (div_lt_one hp).mp this
    · intro k hk
      have hcont : Continuous (fun s => k / Real.cosh (k * s) ^ 2) :=
        continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id')).pow 2)
          fun s => pow_ne_zero 2 (Real.cosh_pos _).ne'
      have hd_eq : deriv (fun s => Real.tanh (k * s)) = fun s => k / Real.cosh (k * s) ^ 2 :=
        funext fun x => (hasDerivAt_tanh_mul k x).deriv
      have hftc : ∫ x in (0 : ℝ)..1, deriv (fun s => Real.tanh (k * s)) x = Real.tanh k := by
        rw [hd_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hasDerivAt_tanh_mul k x) (hcont.intervalIntegrable 0 1)]
        simp [Real.tanh_zero]
      have ht_lt : Real.tanh k < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos k)]
        rw [Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-k)]
      have h0 : deriv (fun s => Real.tanh (k * s)) 0 = k := by
        rw [congrFun hd_eq 0]; simp
      exact ⟨hftc, ht_lt, h0⟩
