import OMAStatements.S_mo_275823
import Mathlib

open Real OMA.S_mo_275823

private lemma partial_eq_fderiv_e1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    deriv (fun s => f (s, p.2)) p.1 = fderiv ℝ f p (1, 0) := by
  have hg : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hg).deriv

private lemma partial_eq_fderiv_e2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    deriv (fun s => f (p.1, s)) p.2 = fderiv ℝ f p (0, 1) := by
  have hg : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hg).deriv

private lemma log_r2_derivs (p : ℝ × ℝ) (hp : p ≠ (0, 0)) :
    let L : ℝ × ℝ → ℝ := fun q => (1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)
    HasDerivAt (fun s => L (s, p.2)) (p.1 / (p.1 ^ 2 + p.2 ^ 2)) p.1 ∧
    HasDerivAt (fun s => L (p.1, s)) (p.2 / (p.1 ^ 2 + p.2 ^ 2)) p.2 ∧
    deriv (fun t => deriv (fun s => L (s, p.2)) t) p.1 =
      (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
    deriv (fun t => deriv (fun s => L (p.1, s)) t) p.2 =
      (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
  intro L
  have hr2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    by_contra h
    push Not at h
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact hp (Prod.ext h1 h2)
  have hdx : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≠ 0 →
      HasDerivAt (fun s => L (s, y)) (x / (x ^ 2 + y ^ 2)) x := by
    intro x y hne
    have hin : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const (y ^ 2)).congr_deriv (by ring)
    exact ((hin.log hne).const_mul (1 / 2 : ℝ)).congr_deriv (by
      show (1 / 2 : ℝ) * (2 * x / (x ^ 2 + y ^ 2)) = x / (x ^ 2 + y ^ 2)
      ring)
  have hdy : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≠ 0 →
      HasDerivAt (fun s => L (x, s)) (y / (x ^ 2 + y ^ 2)) y := by
    intro x y hne
    have hin : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).const_add (x ^ 2)).congr_deriv (by ring)
    exact ((hin.log hne).const_mul (1 / 2 : ℝ)).congr_deriv (by
      show (1 / 2 : ℝ) * (2 * y / (x ^ 2 + y ^ 2)) = y / (x ^ 2 + y ^ 2)
      ring)
  have hxx : deriv (fun t => deriv (fun s => L (s, p.2)) t) p.1 =
      (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    have hev : (fun t => deriv (fun s => L (s, p.2)) t) =ᶠ[nhds p.1]
        fun t => t / (t ^ 2 + p.2 ^ 2) := by
      have hopen : IsOpen {t : ℝ | t ^ 2 + p.2 ^ 2 ≠ 0} :=
        isOpen_ne.preimage ((continuous_pow 2).add continuous_const)
      filter_upwards [hopen.mem_nhds hr2.ne'] with t ht
      exact (hdx t p.2 ht).deriv
    have hd := ((hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)).congr_deriv (show (2 : ℕ) * p.1 ^ (2 - 1) = 2 * p.1 by ring)
    have hq := (hasDerivAt_id p.1).fun_div hd hr2.ne'
    rw [(hev.hasDerivAt_iff.mpr hq).deriv]
    simp only [id_eq]; field_simp [hr2.ne']; ring
  have hyy : deriv (fun t => deriv (fun s => L (p.1, s)) t) p.2 =
      (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    have hev : (fun t => deriv (fun s => L (p.1, s)) t) =ᶠ[nhds p.2]
        fun t => t / (p.1 ^ 2 + t ^ 2) := by
      have hopen : IsOpen {t : ℝ | p.1 ^ 2 + t ^ 2 ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_pow 2))
      filter_upwards [hopen.mem_nhds hr2.ne'] with t ht
      exact (hdy p.1 t ht).deriv
    have hd := ((hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)).congr_deriv (show (2 : ℕ) * p.2 ^ (2 - 1) = 2 * p.2 by ring)
    have hq := (hasDerivAt_id p.2).fun_div hd hr2.ne'
    rw [(hev.hasDerivAt_iff.mpr hq).deriv]
    simp only [id_eq]; field_simp [hr2.ne']; ring
  exact ⟨hdx p.1 p.2 hr2.ne', hdy p.1 p.2 hr2.ne', hxx, hyy⟩

theorem OMA.solution : type_of% @OMA.S_mo_275823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Adapted coframe duality
    intro P Q p hne
    unfold alphaForm betaForm
    refine ⟨by field_simp [hne], ?_, ?_, by rw [show -Q p * p.1 + P p * p.2 = p.2 * P p - p.1 * Q p by ring, div_self hne]⟩
    · field_simp [hne]; ring
    · field_simp [hne]; ring
  · -- (2) Euler–Lagrange geodesibility identity
    intro P Q a b γ t ha hb _hnorm hγ
    dsimp only
    have had : DifferentiableAt ℝ a (γ t) := ha.differentiable one_ne_zero (γ t)
    have hbd : DifferentiableAt ℝ b (γ t) := hb.differentiable one_ne_zero (γ t)
    have hda : deriv (fun s => a (γ s)) t =
        fderiv ℝ a (γ t) (P (γ t), Q (γ t)) :=
      (had.hasFDerivAt.comp_hasDerivAt t hγ).deriv
    have hdb : deriv (fun s => b (γ s)) t =
        fderiv ℝ b (γ t) (P (γ t), Q (γ t)) :=
      (hbd.hasFDerivAt.comp_hasDerivAt t hγ).deriv
    have hsplit_vec : (P (γ t), Q (γ t)) = P (γ t) • ((1 : ℝ), (0 : ℝ)) +
        Q (γ t) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hfa : fderiv ℝ a (γ t) (P (γ t), Q (γ t)) =
        deriv (fun s => a (s, (γ t).2)) (γ t).1 * P (γ t) +
        deriv (fun s => a ((γ t).1, s)) (γ t).2 * Q (γ t) := by
      rw [hsplit_vec, map_add, map_smul, map_smul,
          ← partial_eq_fderiv_e1 a (γ t) had, ← partial_eq_fderiv_e2 a (γ t) had]
      simp [smul_eq_mul, mul_comm]
    have hfb : fderiv ℝ b (γ t) (P (γ t), Q (γ t)) =
        deriv (fun s => b (s, (γ t).2)) (γ t).1 * P (γ t) +
        deriv (fun s => b ((γ t).1, s)) (γ t).2 * Q (γ t) := by
      rw [hsplit_vec, map_add, map_smul, map_smul,
          ← partial_eq_fderiv_e1 b (γ t) hbd, ← partial_eq_fderiv_e2 b (γ t) hbd]
      simp [smul_eq_mul, mul_comm]
    rw [hda, hdb, hfa, hfb]
    exact ⟨by ring, by ring⟩
  · -- (3) Center singularity V = (-y, x)
    intro p hp
    dsimp only
    have hr2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra h; push Not at h
      exact hp (Prod.ext (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
                         (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
    have hdx_d : HasDerivAt (fun s : ℝ => s ^ 2 + p.2 ^ 2) (2 * p.1) p.1 :=
      ((hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)).congr_deriv (by ring)
    have hdy_d : HasDerivAt (fun s : ℝ => p.1 ^ 2 + s ^ 2) (2 * p.2) p.2 :=
      ((hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)).congr_deriv (by ring)
    have hbx : HasDerivAt (fun s : ℝ => s / (s ^ 2 + p.2 ^ 2))
        ((p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.1 :=
      ((hasDerivAt_id p.1).fun_div hdx_d hr2.ne').congr_deriv (by simp only [id_eq]; field_simp [hr2.ne']; ring)
    have hay : HasDerivAt (fun s : ℝ => -s / (p.1 ^ 2 + s ^ 2))
        ((p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.2 :=
      ((hasDerivAt_id p.2).neg.fun_div hdy_d hr2.ne').congr_deriv (by simp only [id_eq, Pi.neg_apply]; field_simp [hr2.ne']; ring)
    have hdx' : HasDerivAt (fun s : ℝ => p.2 / (s ^ 2 + p.2 ^ 2))
        (-(2 * p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.1 :=
      ((hasDerivAt_const p.1 p.2).fun_div hdx_d hr2.ne').congr_deriv (by field_simp [hr2.ne']; ring)
    have hcy : HasDerivAt (fun s : ℝ => p.1 / (p.1 ^ 2 + s ^ 2))
        (-(2 * p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.2 :=
      ((hasDerivAt_const p.2 p.1).fun_div hdy_d hr2.ne').congr_deriv (by field_simp [hr2.ne']; ring)
    refine ⟨hbx.deriv.trans hay.deriv.symm, hdx'.deriv.trans hcy.deriv.symm, ?_, ?_⟩
    · unfold confK
      obtain ⟨_, _, hxx, hyy⟩ := log_r2_derivs p hp
      have heq_u : (fun q : ℝ × ℝ => -(1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)) =
          fun q => -((1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)) := by ext q; ring
      rw [heq_u]
      have h1 : (fun t => deriv (fun s => -((1 / 2 : ℝ) * Real.log (s ^ 2 + p.2 ^ 2))) t) =
          fun t => -(deriv (fun s => (1 / 2 : ℝ) * Real.log (s ^ 2 + p.2 ^ 2)) t) := by
        ext t; exact deriv.neg
      have h2 : (fun t => deriv (fun s => -((1 / 2 : ℝ) * Real.log (p.1 ^ 2 + s ^ 2))) t) =
          fun t => -(deriv (fun s => (1 / 2 : ℝ) * Real.log (p.1 ^ 2 + s ^ 2)) t) := by
        ext t; exact deriv.neg
      rw [h1, h2]
      have hn1 : deriv (fun t => -deriv (fun s => (1 / 2 : ℝ) * Real.log (s ^ 2 + p.2 ^ 2)) t) p.1 = -deriv (fun t => deriv (fun s => (1 / 2 : ℝ) * Real.log (s ^ 2 + p.2 ^ 2)) t) p.1 := deriv.neg
      have hn2 : deriv (fun t => -deriv (fun s => (1 / 2 : ℝ) * Real.log (p.1 ^ 2 + s ^ 2)) t) p.2 = -deriv (fun t => deriv (fun s => (1 / 2 : ℝ) * Real.log (p.1 ^ 2 + s ^ 2)) t) p.2 := deriv.neg
      rw [hn1, hn2, hxx, hyy]
      have : -((p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2) +
          -((p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2) = 0 := by ring
      rw [this, mul_zero]
    · intro r t hr
      have hgx : HasDerivAt (fun s => r * Real.cos s) (-(r * Real.sin t)) t :=
        ((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring)
      have hgy : HasDerivAt (fun s => r * Real.sin s) (r * Real.cos t) t := by
        convert (Real.hasDerivAt_sin t).const_mul r using 1
      refine ⟨hgx.prodMk hgy, ?_⟩
      rw [hgx.deriv, hgy.deriv]
      have htrig : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq t]
      have htrig2 : (-(r * Real.sin t)) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq t]
      rw [htrig, htrig2]
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
      have hexp : Real.exp (2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2))) = (r ^ 2)⁻¹ := by
        have : 2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2)) = -Real.log (r ^ 2) := by ring
        rw [this, Real.exp_neg, Real.exp_log hr2_pos]
      rw [hexp, inv_mul_cancel₀ hr2_pos.ne']
  · -- (4) Curvature-zero transversality for V_λ
    intro lam p hp
    dsimp only
    let L : ℝ × ℝ → ℝ := fun q => (1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)
    have hlog_eq : ∀ q : ℝ × ℝ, Real.log (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) = L q := by
      intro q
      by_cases h0 : q.1 ^ 2 + q.2 ^ 2 = 0
      · simp [L, h0]
      · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        rw [Real.log_sqrt hpos.le]; dsimp only [L]; ring
    have hκ_formula : ∀ q : ℝ × ℝ, q ≠ (0, 0) →
        confK (fun w => Real.cos (Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) -
          Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) q =
        Real.exp (-(2 * Real.cos (L q))) * Real.cos (L q) := by
      intro q hq
      have hq2 : 0 < q.1 ^ 2 + q.2 ^ 2 := by
        by_contra h; push Not at h
        simpa only [L, one_div] using hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
                           (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
      let u : ℝ × ℝ → ℝ := fun w => Real.cos (L w) - L w
      have hu_eq : (fun w : ℝ × ℝ => Real.cos (Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) -
          Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) = u := funext fun w => by simp [u, hlog_eq w]
      rw [hu_eq]
      unfold confK
      have hux_ev : (fun t => deriv (fun s => u (s, q.2)) t) =ᶠ[nhds q.1]
          fun t => (-Real.sin (L (t, q.2)) - 1) * (t / (t ^ 2 + q.2 ^ 2)) := by
        have hopen : IsOpen {t : ℝ | t ^ 2 + q.2 ^ 2 ≠ 0} :=
          isOpen_ne.preimage ((continuous_pow 2).add continuous_const)
        filter_upwards [hopen.mem_nhds hq2.ne'] with t ht
        have hL_d : HasDerivAt (fun s => L (s, q.2)) (t / (t ^ 2 + q.2 ^ 2)) t := by
          have hin : HasDerivAt (fun s : ℝ => s ^ 2 + q.2 ^ 2) (2 * t) t :=
            ((hasDerivAt_pow 2 t).add_const (q.2 ^ 2)).congr_deriv (by ring)
          exact ((hin.log ht).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [ht])
        have hu_d : HasDerivAt (fun s => u (s, q.2))
            ((-Real.sin (L (t, q.2)) - 1) * (t / (t ^ 2 + q.2 ^ 2))) t :=
          ((hL_d.cos).fun_sub hL_d).congr_deriv (by ring)
        simpa only [L, one_div] using hu_d.deriv
      have huy_ev : (fun t => deriv (fun s => u (q.1, s)) t) =ᶠ[nhds q.2]
          fun t => (-Real.sin (L (q.1, t)) - 1) * (t / (q.1 ^ 2 + t ^ 2)) := by
        have hopen : IsOpen {t : ℝ | q.1 ^ 2 + t ^ 2 ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add (continuous_pow 2))
        filter_upwards [hopen.mem_nhds hq2.ne'] with t ht
        have hL_d : HasDerivAt (fun s => L (q.1, s)) (t / (q.1 ^ 2 + t ^ 2)) t := by
          have hin : HasDerivAt (fun s : ℝ => q.1 ^ 2 + s ^ 2) (2 * t) t :=
            ((hasDerivAt_pow 2 t).const_add (q.1 ^ 2)).congr_deriv (by ring)
          exact ((hin.log ht).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [ht])
        have hu_d : HasDerivAt (fun s => u (q.1, s))
            ((-Real.sin (L (q.1, t)) - 1) * (t / (q.1 ^ 2 + t ^ 2))) t :=
          ((hL_d.cos).fun_sub hL_d).congr_deriv (by ring)
        simpa only [L, one_div] using hu_d.deriv
      obtain ⟨hLx, hLy, _, _⟩ := log_r2_derivs q hq
      have huxx : deriv (fun t => deriv (fun s => u (s, q.2)) t) q.1 =
          -Real.cos (L q) * (q.1 / (q.1 ^ 2 + q.2 ^ 2)) ^ 2 +
          (-Real.sin (L q) - 1) * ((q.2 ^ 2 - q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) := by
        have hd1 : HasDerivAt (fun t => -Real.sin (L (t, q.2)) - 1)
            (-Real.cos (L q) * (q.1 / (q.1 ^ 2 + q.2 ^ 2))) q.1 :=
          ((hLx.sin.neg).sub_const 1).congr_deriv (by ring)
        have hd_den : HasDerivAt (fun t : ℝ => t ^ 2 + q.2 ^ 2) (2 * q.1) q.1 :=
          ((hasDerivAt_pow 2 q.1).add_const (q.2 ^ 2)).congr_deriv (by norm_num)
        have hd2 : HasDerivAt (fun t => t / (t ^ 2 + q.2 ^ 2))
            ((q.2 ^ 2 - q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) q.1 :=
          ((hasDerivAt_id q.1).fun_div hd_den hq2.ne').congr_deriv
            (by simp only [id_eq]; field_simp [hq2.ne']; ring)
        have hprod := hd1.fun_mul hd2
        rw [(hux_ev.hasDerivAt_iff.mpr hprod).deriv]
        ring
      have huyy : deriv (fun t => deriv (fun s => u (q.1, s)) t) q.2 =
          -Real.cos (L q) * (q.2 / (q.1 ^ 2 + q.2 ^ 2)) ^ 2 +
          (-Real.sin (L q) - 1) * ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) := by
        have hd1 : HasDerivAt (fun t => -Real.sin (L (q.1, t)) - 1)
            (-Real.cos (L q) * (q.2 / (q.1 ^ 2 + q.2 ^ 2))) q.2 :=
          ((hLy.sin.neg).sub_const 1).congr_deriv (by ring)
        have hd_den : HasDerivAt (fun t : ℝ => q.1 ^ 2 + t ^ 2) (2 * q.2) q.2 :=
          ((hasDerivAt_pow 2 q.2).const_add (q.1 ^ 2)).congr_deriv (by norm_num)
        have hd2 : HasDerivAt (fun t => t / (q.1 ^ 2 + t ^ 2))
            ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) q.2 :=
          ((hasDerivAt_id q.2).fun_div hd_den hq2.ne').congr_deriv
            (by simp only [id_eq]; field_simp [hq2.ne']; ring)
        have hprod := hd1.fun_mul hd2
        rw [(huy_ev.hasDerivAt_iff.mpr hprod).deriv]
        ring
      rw [huxx, huyy]
      have hlap : -Real.cos (L q) * (q.1 / (q.1 ^ 2 + q.2 ^ 2)) ^ 2 +
          (-Real.sin (L q) - 1) * ((q.2 ^ 2 - q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) +
          (-Real.cos (L q) * (q.2 / (q.1 ^ 2 + q.2 ^ 2)) ^ 2 +
          (-Real.sin (L q) - 1) * ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2)) =
          -Real.cos (L q) / (q.1 ^ 2 + q.2 ^ 2) := by
        field_simp [hq2.ne']; ring
      have hexp : Real.exp (-(2 * u q)) = Real.exp (-(2 * Real.cos (L q))) * (q.1 ^ 2 + q.2 ^ 2) := by
        dsimp only [u, L]
        have : -(2 * (Real.cos ((1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)) -
            (1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2))) =
            -(2 * Real.cos ((1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2))) +
            Real.log (q.1 ^ 2 + q.2 ^ 2) := by ring
        rw [this, Real.exp_add, Real.exp_log hq2]
      rw [hlap, hexp]
      field_simp [hq2.ne']
    refine ⟨by rw [hκ_formula p hp, hlog_eq p], fun hκ0 => ?_⟩
    have hp2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra h; push Not at h
      exact hp (Prod.ext (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
                         (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
    rw [hκ_formula p hp] at hκ0
    have hcos0 : Real.cos (L p) = 0 := (mul_eq_zero.mp hκ0).resolve_left (Real.exp_ne_zero _)
    have hsin_ne : Real.sin (L p) ≠ 0 := by
      intro hs0
      have := Real.sin_sq_add_cos_sq (L p)
      rw [hs0, hcos0] at this; norm_num at this
    let H : ℝ → ℝ := fun z => Real.exp (-(2 * Real.cos z)) * Real.cos z
    have hH_d : HasDerivAt H
        (Real.exp (-(2 * Real.cos (L p))) * (2 * Real.sin (L p) * Real.cos (L p) - Real.sin (L p))) (L p) := by
      have h1 : HasDerivAt (fun z => Real.exp (-(2 * Real.cos z)))
          (Real.exp (-(2 * Real.cos (L p))) * (2 * Real.sin (L p))) (L p) :=
        (((Real.hasDerivAt_cos (L p)).const_mul 2).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
      exact (h1.fun_mul (Real.hasDerivAt_cos (L p))).congr_deriv (by ring)
    have hH_val : Real.exp (-(2 * Real.cos (L p))) *
        (2 * Real.sin (L p) * Real.cos (L p) - Real.sin (L p)) = -Real.sin (L p) := by
      rw [hcos0]; simp
    obtain ⟨hLx, hLy, _, _⟩ := log_r2_derivs p hp
    have hκ_x : deriv (fun s => confK (fun w => Real.cos (Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) -
        Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) (s, p.2)) p.1 =
        (-Real.sin (L p)) * (p.1 / (p.1 ^ 2 + p.2 ^ 2)) := by
      have hev : (fun s => confK (fun w => Real.cos (Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) -
          Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) (s, p.2)) =ᶠ[nhds p.1]
          fun s => H (L (s, p.2)) := by
        have hopen : IsOpen {s : ℝ | s ^ 2 + p.2 ^ 2 ≠ 0} :=
          isOpen_ne.preimage ((continuous_pow 2).add continuous_const)
        filter_upwards [hopen.mem_nhds hp2.ne'] with s hs
        simpa only [L, one_div] using hκ_formula (s, p.2) fun h0 => hs (by rw [show s = 0 from congr_arg Prod.fst h0, show p.2 = 0 from congr_arg Prod.snd h0]; norm_num)
      have hc : HasDerivAt (fun s => H (L (s, p.2)))
          (Real.exp (-(2 * Real.cos (L p))) *
            (2 * Real.sin (L p) * Real.cos (L p) - Real.sin (L p)) *
            (p.1 / (p.1 ^ 2 + p.2 ^ 2))) p.1 := by
        exact HasDerivAt.comp (h₂ := H) (h := fun s => L (s, p.2)) p.1 hH_d hLx
      rw [(hev.hasDerivAt_iff.mpr hc).deriv, hH_val]
    have hκ_y : deriv (fun s => confK (fun w => Real.cos (Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) -
        Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) (p.1, s)) p.2 =
        (-Real.sin (L p)) * (p.2 / (p.1 ^ 2 + p.2 ^ 2)) := by
      have hev : (fun s => confK (fun w => Real.cos (Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) -
          Real.log (Real.sqrt (w.1 ^ 2 + w.2 ^ 2))) (p.1, s)) =ᶠ[nhds p.2]
          fun s => H (L (p.1, s)) := by
        have hopen : IsOpen {s : ℝ | p.1 ^ 2 + s ^ 2 ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add (continuous_pow 2))
        filter_upwards [hopen.mem_nhds hp2.ne'] with s hs
        simpa only [L, one_div] using hκ_formula (p.1, s) fun h0 => hs (by rw [show p.1 = 0 from congr_arg Prod.fst h0, show s = 0 from congr_arg Prod.snd h0]; norm_num)
      have hc : HasDerivAt (fun s => H (L (p.1, s)))
          (Real.exp (-(2 * Real.cos (L p))) *
            (2 * Real.sin (L p) * Real.cos (L p) - Real.sin (L p)) *
            (p.2 / (p.1 ^ 2 + p.2 ^ 2))) p.2 := by
        exact HasDerivAt.comp (h₂ := H) (h := fun s => L (p.1, s)) p.2 hH_d hLy
      rw [(hev.hasDerivAt_iff.mpr hc).deriv, hH_val]
    rw [hκ_x, hκ_y]
    have hsimp : (-Real.sin (L p)) * (p.1 / (p.1 ^ 2 + p.2 ^ 2)) * (-p.2 + lam * p.1) +
        (-Real.sin (L p)) * (p.2 / (p.1 ^ 2 + p.2 ^ 2)) * (p.1 + lam * p.2) =
        (-Real.sin (L p)) * lam := by
      field_simp [hp2.ne']; ring
    rw [hsimp]
    exact mul_ne_zero_iff.trans (and_iff_right (neg_ne_zero.mpr hsin_ne))
  · -- (5) Exact-form obstruction to periodic orbits
    intro Φ γ T hT hper hderiv
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
      (continuous_const.intervalIntegrable 0 T)
    rw [hper, sub_self, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hftc
    linarith
