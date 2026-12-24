import OMAStatements.S_mo_130072
import Mathlib

open MeasureTheory OMA.S_mo_130072

private lemma hasDerivAt_robinSol (L tau g₀ g₁ x : ℝ) :
    HasDerivAt (robinSol L tau g₀ g₁) (robinB L tau g₀ g₁) x := by
  unfold robinSol
  exact (((hasDerivAt_id' x).const_mul (robinB L tau g₀ g₁)).const_add
    (robinA L tau g₀ g₁)).congr_deriv (by ring)

private lemma robinQuad_nonneg {L tau : ℝ} (hL : 0 < L) (htau : 0 < tau) (v : ℝ → ℝ) :
    0 ≤ robinQuad L tau v := by
  unfold robinQuad
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..L, (deriv v s) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _
  have h2 : 0 ≤ tau * ((v 0) ^ 2 + (v L) ^ 2) := by positivity
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_130072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exact 1D Robin BVP solution and C^2 uniqueness
    intro L tau g₀ g₁ x hL htau
    have hden : 2 + tau * L ≠ 0 := by nlinarith
    have hd1 : ∀ s : ℝ, deriv (robinSol L tau g₀ g₁) s = robinB L tau g₀ g₁ :=
      fun s => (hasDerivAt_robinSol L tau g₀ g₁ s).deriv
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [funext hd1, deriv_const]
    · rw [hd1 0, robinSol, robinA]; field_simp [htau.ne']; ring
    · rw [hd1 L, robinSol, robinA, robinB]; field_simp [htau.ne', hden]; ring
    · intro w hw hw2 hb0 hbL
      have hdw_d : Differentiable ℝ (deriv w) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hw).2.2.differentiable (by norm_num)
      have hdw_const : ∀ s : ℝ, deriv w s = deriv w 0 :=
        fun s => is_const_of_deriv_eq_zero hdw_d hw2 s 0
      have hw_lin : ∀ s : ℝ, w s = w 0 + deriv w 0 * s := fun s => by
        let g : ℝ → ℝ := fun r => w r - deriv w 0 * r
        have hgd : Differentiable ℝ g :=
          (hw.differentiable (by norm_num)).sub (fun r => ((hasDerivAt_id' r).const_mul _).differentiableAt)
        have hgd0 : ∀ r : ℝ, deriv g r = 0 := fun r => by
          have h := ((hw.differentiable (by norm_num) r).hasDerivAt).sub
            (((hasDerivAt_id' r).const_mul (deriv w 0)).congr_deriv (by ring))
          have hd := h.deriv
          change deriv g r = deriv w r - deriv w 0 at hd
          rw [hd, hdw_const r, sub_self]
        have hc := is_const_of_deriv_eq_zero hgd hgd0 s 0
        dsimp only [g] at hc; linarith
      have h0 : w 0 = deriv w 0 / tau := by field_simp [htau.ne']; linarith
      have hL_eq : (2 + tau * L) * deriv w 0 = 0 := by
        have hwL := hw_lin L
        rw [hdw_const L, hwL, h0] at hbL
        have h1 : (2 + tau * L) * deriv w 0 / tau = 0 := by
          field_simp [htau.ne'] at hbL ⊢; linarith
        exact (div_eq_zero_iff.mp h1).resolve_right htau.ne'
      have hb_zero : deriv w 0 = 0 := (mul_eq_zero.mp hL_eq).resolve_left hden
      have ha_zero : w 0 = 0 := by rw [h0, hb_zero, zero_div]
      rw [hw_lin x, ha_zero, hb_zero]; ring
  · -- (2) Trace/coercivity bound and uniqueness of zero-energy C^1 functions
    intro L tau w x hL htau hw hx
    have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
    have hdw_cont : Continuous (deriv w) := hw.continuous_deriv (by norm_num)
    have hftc : ∫ s in (0 : ℝ)..x, deriv w s = w x - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hwd s).hasDerivAt)
        (hdw_cont.intervalIntegrable 0 x)
    have hcs_int : (∫ s in (0 : ℝ)..x, deriv w s) ^ 2 ≤
        x * ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2 := by
      have h1 : ∫ s in (0 : ℝ)..x, |deriv w s| ≤
          Real.sqrt x * Real.sqrt (∫ s in (0 : ℝ)..x, (deriv w s) ^ 2) := by
        by_cases hx0 : x = 0
        · subst hx0; simp
        have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        set I := ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2
        have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hx.1 fun s _ => sq_nonneg _
        have hgoal_eps : ∀ ε : ℝ, 0 < ε →
            ∫ s in (0 : ℝ)..x, |deriv w s| ≤ Real.sqrt x * Real.sqrt (I + ε) := fun ε hε => by
          set A := Real.sqrt x
          set B := Real.sqrt (I + ε)
          have hA : 0 < A := Real.sqrt_pos.mpr hxp
          have hB : 0 < B := Real.sqrt_pos.mpr (by linarith)
          have hpt : ∀ s ∈ Set.Icc 0 x,
              |deriv w s| / (A * B) ≤ (1 / (2 * A ^ 2)) + ((deriv w s) ^ 2 / (2 * B ^ 2)) := by
            intro s _
            have hsq : 0 ≤ (1 / A - |deriv w s| / B) ^ 2 := sq_nonneg _
            have hexp : (1 / (2 * A ^ 2) + (deriv w s) ^ 2 / (2 * B ^ 2) - |deriv w s| / (A * B)) * 2 =
                (1 / A - |deriv w s| / B) ^ 2 := by
              rw [show (deriv w s) ^ 2 = |deriv w s| ^ 2 from (sq_abs _).symm]
              field_simp [hA.ne', hB.ne']; ring
            linarith
          have hc_l : Continuous (fun s => |deriv w s| / (A * B)) := hdw_cont.abs.div_const _
          have hc_r1 : Continuous (fun _ : ℝ => 1 / (2 * A ^ 2)) := continuous_const
          have hc_r2 : Continuous (fun s => (deriv w s) ^ 2 / (2 * B ^ 2)) := (hdw_cont.pow 2).div_const _
          have hm := intervalIntegral.integral_mono_on (μ := volume) hx.1
            (hc_l.intervalIntegrable (μ := volume) 0 x)
            ((hc_r1.add hc_r2).intervalIntegrable (μ := volume) 0 x) hpt
          dsimp only [Pi.add_apply] at hm
          have hadd := intervalIntegral.integral_add (μ := volume)
            (hc_r1.intervalIntegrable (μ := volume) 0 x)
            (hc_r2.intervalIntegrable (μ := volume) 0 x)
          rw [hadd, intervalIntegral.integral_div, intervalIntegral.integral_div,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
          have hA2 : A ^ 2 = x := Real.sq_sqrt hx.1
          have hB2 : B ^ 2 = I + ε := Real.sq_sqrt (by linarith)
          have h1 : x * (1 / (2 * A ^ 2)) = 1 / 2 := by rw [hA2]; field_simp [hxp.ne']
          have h2 : I / (2 * B ^ 2) ≤ 1 / 2 := by
            rw [hB2, show I / (2 * (I + ε)) = (I / (I + ε)) * (1 / 2) by
              field_simp [show I + ε ≠ 0 by linarith]]
            have : I / (I + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          have hdiv : (∫ s in (0 : ℝ)..x, |deriv w s|) / (A * B) ≤ 1 := by
            rw [intervalIntegral.integral_div] at hm
            linarith [show x * 1 / (2 * A ^ 2) = x * (1 / (2 * A ^ 2)) by ring]
          exact (div_le_one (mul_pos hA hB)).mp hdiv
        have ht : Filter.Tendsto (fun ε : ℝ => Real.sqrt x * Real.sqrt (I + ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt x * Real.sqrt I)) := by
          have hc : Continuous (fun ε : ℝ => Real.sqrt x * Real.sqrt (I + ε)) :=
            continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id'))
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε =>
          hgoal_eps ε (Set.mem_Ioi.mp hε))
      have h2 : |∫ s in (0 : ℝ)..x, deriv w s| ≤ ∫ s in (0 : ℝ)..x, |deriv w s| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
      have h3 := h2.trans h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hInn : 0 ≤ ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 fun s _ => sq_nonneg _
      rw [sq_abs, mul_pow, Real.sq_sqrt hx.1, Real.sq_sqrt hInn] at hsq
      exact hsq
    have hmono : ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2 ≤ ∫ s in (0 : ℝ)..L, (deriv w s) ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hdw_cont.pow 2).intervalIntegrable (μ := volume) 0 x)
        ((hdw_cont.pow 2).intervalIntegrable (μ := volume) x L)
      dsimp only [Pi.pow_apply] at hsplit
      have htail : 0 ≤ ∫ s in x..L, (deriv w s) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun s _ => sq_nonneg _
      linarith
    have hbound : (w x) ^ 2 ≤ (1 / tau + L) * (tau * (w 0) ^ 2 + ∫ s in (0 : ℝ)..L, (deriv w s) ^ 2) := by
      set I := ∫ s in (0 : ℝ)..L, (deriv w s) ^ 2
      set D := ∫ s in (0 : ℝ)..x, deriv w s
      have hInn : 0 ≤ I := intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _
      have hD2 : D ^ 2 ≤ L * I := by
        have hxI : 0 ≤ ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2 :=
          intervalIntegral.integral_nonneg hx.1 fun s _ => sq_nonneg _
        calc D ^ 2 ≤ x * ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2 := hcs_int
          _ ≤ L * ∫ s in (0 : ℝ)..x, (deriv w s) ^ 2 := mul_le_mul_of_nonneg_right hx.2 hxI
          _ ≤ L * I := mul_le_mul_of_nonneg_left hmono hL.le
      have hwx : w x = w 0 + D := by linarith
      rw [hwx]
      have hcs2 : (w 0 + D) ^ 2 ≤ (1 / tau + L) * (tau * (w 0) ^ 2 + D ^ 2 / L) := by
        have hsq : 0 ≤ (Real.sqrt (tau * L) * w 0 - D / Real.sqrt (tau * L)) ^ 2 := sq_nonneg _
        have htl_pos : 0 < tau * L := mul_pos htau hL
        have hsq_tl : (Real.sqrt (tau * L)) ^ 2 = tau * L := Real.sq_sqrt htl_pos.le
        have hne : Real.sqrt (tau * L) ≠ 0 := (Real.sqrt_pos.mpr htl_pos).ne'
        have hexp : (1 / tau + L) * (tau * (w 0) ^ 2 + D ^ 2 / L) - (w 0 + D) ^ 2 =
            (Real.sqrt (tau * L) * w 0 - D / Real.sqrt (tau * L)) ^ 2 := by
          field_simp [htau.ne', hL.ne', hne]; rw [hsq_tl]; ring
        linarith
      have hdiv : D ^ 2 / L ≤ I := (div_le_iff₀ hL).mpr (by linarith)
      have hfac : 0 ≤ 1 / tau + L := by positivity
      calc (w 0 + D) ^ 2
          ≤ (1 / tau + L) * (tau * (w 0) ^ 2 + D ^ 2 / L) := hcs2
        _ ≤ (1 / tau + L) * (tau * (w 0) ^ 2 + I) := mul_le_mul_of_nonneg_left (by linarith) hfac
    refine ⟨hbound, fun hq0 => ?_⟩
    unfold robinQuad at hq0
    have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..L, (deriv w s) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _
    have hw0_sq : (w 0) ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w L)]
    have hI_zero : ∫ s in (0 : ℝ)..L, (deriv w s) ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w L)]
    have hle0 : (w x) ^ 2 ≤ 0 := by
      rw [hw0_sq, hI_zero] at hbound; simpa using hbound
    exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
  · -- (3) Variational energy minimization identity
    intro L tau g₀ g₁ v hL htau hv
    set u := robinSol L tau g₀ g₁
    set b := robinB L tau g₀ g₁
    have hud : ∀ s : ℝ, deriv u s = b := fun s => (hasDerivAt_robinSol L tau g₀ g₁ s).deriv
    have hduv : ∀ s : ℝ, deriv (fun r => u r + v r) s = b + deriv v s := fun s => by
      have hd := (hasDerivAt_robinSol L tau g₀ g₁ s).add ((hv.differentiable (by norm_num) s).hasDerivAt)
      exact hd.deriv
    have hdv_cont : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
    have hsq_exp : ∫ s in (0 : ℝ)..L, (b + deriv v s) ^ 2 =
        (∫ s in (0 : ℝ)..L, b ^ 2) + 2 * b * (∫ s in (0 : ℝ)..L, deriv v s) +
          ∫ s in (0 : ℝ)..L, (deriv v s) ^ 2 := by
      have hfn : (fun s : ℝ => (b + deriv v s) ^ 2) =
          fun s => (b ^ 2 + 2 * b * deriv v s) + (deriv v s) ^ 2 := funext fun s => by ring
      rw [hfn]
      have h1 := intervalIntegral.integral_add (μ := volume)
        (((continuous_const (y := b ^ 2)).add (hdv_cont.const_mul (2 * b))).intervalIntegrable (μ := volume) 0 L)
        ((hdv_cont.pow 2).intervalIntegrable (μ := volume) 0 L)
      have h2 := intervalIntegral.integral_add (μ := volume)
        ((continuous_const (y := b ^ 2)).intervalIntegrable (μ := volume) 0 L)
        ((hdv_cont.const_mul (2 * b)).intervalIntegrable (μ := volume) 0 L)
      dsimp only [Pi.add_apply, Pi.pow_apply] at h1 h2
      rw [h1, h2, intervalIntegral.integral_const_mul]
    have hftc : ∫ s in (0 : ℝ)..L, deriv v s = v L - v 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ((hv.differentiable (by norm_num) s).hasDerivAt))
        (hdv_cont.intervalIntegrable (μ := volume) 0 L)
    have hb0 : -b + tau * u 0 = g₀ := by
      dsimp only [u, robinSol, b, robinA]; field_simp [htau.ne']; ring
    have hbL : b + tau * u L = g₁ := by
      have hden : 2 + tau * L ≠ 0 := by nlinarith
      dsimp only [u, robinSol, b, robinA, robinB]; field_simp [htau.ne', hden]; ring
    have hdiff : robinEnergy L tau g₀ g₁ (fun s => u s + v s) - robinEnergy L tau g₀ g₁ u =
        (1 / 2 : ℝ) * robinQuad L tau v := by
      unfold robinEnergy robinQuad
      simp_rw [hduv, hud]
      rw [hsq_exp, hftc, ← hb0, ← hbL]
      ring
    exact ⟨hdiff, by linarith [robinQuad_nonneg hL htau v]⟩
  · -- (4) Polar harmonic Robin modes on the disk
    intro k R tau hk hR htau
    dsimp only
    have hd1 : ∀ r : ℝ, deriv (fun s : ℝ => s ^ k) r = (k : ℝ) * r ^ (k - 1) :=
      fun r => (hasDerivAt_pow k r).deriv
    have hd2 : deriv (deriv (fun s : ℝ => s ^ k)) R = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * R ^ (k - 2) := by
      rw [funext hd1]
      exact (((hasDerivAt_pow (k - 1) R).const_mul (k : ℝ)).deriv).trans (by
        rw [Nat.sub_sub]; ring)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hode : R ^ 2 * deriv (deriv (fun s : ℝ => s ^ k)) R +
        R * deriv (fun s : ℝ => s ^ k) R - (k : ℝ) ^ 2 * R ^ k = 0 := by
      by_cases hk1 : k = 1
      · subst hk1; simp [hd1, hd2]
      · rw [hd2, hd1 R]
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
        have hp1 : R * R ^ (k - 1) = R ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        have hp2 : R ^ 2 * R ^ (k - 2) = R ^ k := by
          have : 2 ≤ k := by omega
          rw [← pow_add, Nat.add_sub_of_le this]
        rw [hcast]
        calc R ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) * R ^ (k - 2)) + R * ((k : ℝ) * R ^ (k - 1)) - (k : ℝ) ^ 2 * R ^ k
            = (k : ℝ) * ((k : ℝ) - 1) * (R ^ 2 * R ^ (k - 2)) + (k : ℝ) * (R * R ^ (k - 1)) - (k : ℝ) ^ 2 * R ^ k := by ring
          _ = (k : ℝ) * ((k : ℝ) - 1) * R ^ k + (k : ℝ) * R ^ k - (k : ℝ) ^ 2 * R ^ k := by rw [hp1, hp2]
          _ = 0 := by ring
    have hbc : deriv (fun s : ℝ => s ^ k) R + tau * R ^ k = ((k : ℝ) + tau * R) * R ^ (k - 1) := by
      rw [hd1 R, show R ^ k = R * R ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]; ring
    have hpos : 0 < (k : ℝ) + tau * R := by positivity
    have hrat : R ^ k / (deriv (fun s : ℝ => s ^ k) R + tau * R ^ k) = R / ((k : ℝ) + tau * R) := by
      rw [hbc, show R ^ k = R * R ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      have hne : R ^ (k - 1) ≠ 0 := (pow_pos hR _).ne'
      field_simp [hne, hpos.ne']
    have hle : R / ((k : ℝ) + tau * R) ≤ R / (k : ℝ) :=
      div_le_div_of_nonneg_left hR.le hk_pos (by linarith [mul_pos htau hR])
    exact ⟨hode, hbc, hpos, hrat, hle⟩
