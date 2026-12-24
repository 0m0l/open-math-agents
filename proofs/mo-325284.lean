import OMAStatements.S_mo_325284
import Mathlib

open Filter MeasureTheory OMA.S_mo_325284

private lemma pDeriv2_coord_diff (j : Fin 2) {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (p : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => f (Function.update p j s)) (p j) := by
  have hupd : DifferentiableAt ℝ (fun s : ℝ => Function.update p j s) (p j) := by
    rw [differentiableAt_pi]; intro k; by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  exact ((hf.differentiable (by norm_num)).differentiableAt (x := Function.update p j (p j))).comp (p j) hupd

private lemma pDeriv2_contDiff1 (j : Fin 2) {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (pDeriv2 j f) := by
  have heq : pDeriv2 j f = fun x => fderiv ℝ f x (Pi.single j 1) := by
    ext x
    have hupd : HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single j (1 : ℝ)) (x j) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = j
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (x k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (x j) (x k)
    have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]
      exact ((hf.differentiable (by norm_num)).differentiableAt (x := x)).hasFDerivAt
    exact (hfd.comp_hasDerivAt (x j) hupd).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))

private lemma pDeriv2_comm {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 2) (p : Fin 2 → ℝ) :
    pDeriv2 i (pDeriv2 j f) p = pDeriv2 j (pDeriv2 i f) p := by
  have h1 : ∀ a b : Fin 2, pDeriv2 a (pDeriv2 b f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hpd : pDeriv2 b f = fun y => fderiv ℝ f y (Pi.single b 1) := by
      ext y
      have hupd : HasDerivAt (fun s : ℝ => Function.update y b s) (Pi.single b (1 : ℝ)) (y b) := by
        rw [hasDerivAt_pi]; intro k; by_cases hk : k = b
        · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (y k)
        · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (y b) (y k)
      have hfd : HasFDerivAt f (fderiv ℝ f y) (Function.update y b (y b)) := by
        rw [Function.update_eq_self]
        exact ((hf.differentiable (by norm_num)).differentiableAt (x := y)).hasFDerivAt
      exact (hfd.comp_hasDerivAt (y b) hupd).deriv
    rw [pDeriv2, hpd]
    have hupd : HasDerivAt (fun s : ℝ => Function.update p a s) (Pi.single a (1 : ℝ)) (p a) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = a
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (p k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (p a) (p k)
    have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (Function.update p a (p a)) := by
      rw [Function.update_eq_self]
      have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
      exact ((hd1.differentiable (by norm_num)).differentiableAt (x := p)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (p a)
      (hdf.comp_hasDerivAt (p a) hupd)).deriv
  rw [h1 i j, h1 j i]
  exact ((hf.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)

theorem OMA.solution : type_of% @OMA.S_mo_325284.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Conformal flatness of |f(z)|^2 |dz|^2 for Cauchy-Riemann pairs
    intro u v p hu hv hcr1 hcr2 hpos
    have hlu : lap2 u p = 0 := by
      have h0 : pDeriv2 0 u = pDeriv2 1 v := funext hcr1
      have h1 : pDeriv2 1 u = fun q => -pDeriv2 0 v q := funext hcr2
      rw [lap2, h0, h1]
      have hneg : pDeriv2 1 (fun q => -pDeriv2 0 v q) p = -pDeriv2 1 (pDeriv2 0 v) p := by
        let ψ : ℝ → ℝ := fun s => pDeriv2 0 v (Function.update p 1 s)
        change deriv (-ψ) (p 1) = -deriv ψ (p 1); exact deriv.neg
      rw [hneg, pDeriv2_comm hv 0 1 p]; ring
    have hlv : lap2 v p = 0 := by
      have h0 : pDeriv2 0 v = fun q => -pDeriv2 1 u q := funext fun q => by linarith [hcr2 q]
      have h1 : pDeriv2 1 v = pDeriv2 0 u := funext fun q => (hcr1 q).symm
      rw [lap2, h0, h1]
      have hneg : pDeriv2 0 (fun q => -pDeriv2 1 u q) p = -pDeriv2 0 (pDeriv2 1 u) p := by
        let ψ : ℝ → ℝ := fun s => pDeriv2 1 u (Function.update p 0 s)
        change deriv (-ψ) (p 0) = -deriv ψ (p 0); exact deriv.neg
      rw [hneg, pDeriv2_comm hu 0 1 p]; ring
    have hopen : IsOpen {q : Fin 2 → ℝ | 0 < u q ^ 2 + v q ^ 2} :=
      isOpen_lt continuous_const ((hu.continuous.pow 2).add (hv.continuous.pow 2))
    have hlog_d1 : ∀ (j : Fin 2) (q : Fin 2 → ℝ), 0 < u q ^ 2 + v q ^ 2 →
        pDeriv2 j (fun y => Real.log (u y ^ 2 + v y ^ 2)) q =
        2 * (u q * pDeriv2 j u q + v q * pDeriv2 j v q) / (u q ^ 2 + v q ^ 2) := by
      intro j q hq
      have hdu := (pDeriv2_coord_diff j (hu.of_le (by norm_num)) q).hasDerivAt
      have hdv := (pDeriv2_coord_diff j (hv.of_le (by norm_num)) q).hasDerivAt
      have hsum := ((hdu.pow 2).add (hdv.pow 2)).log (by
        change u (Function.update q j (q j)) ^ 2 + v (Function.update q j (q j)) ^ 2 ≠ 0
        rw [Function.update_eq_self]; exact hq.ne')
      exact hsum.deriv.trans (by
        dsimp only [pDeriv2, Pi.add_apply, Pi.pow_apply]
        rw [Function.update_eq_self]; ring)
    have hlog_d2 : ∀ (j : Fin 2),
        pDeriv2 j (pDeriv2 j (fun y => Real.log (u y ^ 2 + v y ^ 2))) p =
        (2 * ((pDeriv2 j u p ^ 2 + u p * pDeriv2 j (pDeriv2 j u) p +
            pDeriv2 j v p ^ 2 + v p * pDeriv2 j (pDeriv2 j v) p) * (u p ^ 2 + v p ^ 2)) -
          4 * (u p * pDeriv2 j u p + v p * pDeriv2 j v p) ^ 2) / (u p ^ 2 + v p ^ 2) ^ 2 := by
      intro j
      have hcont : Continuous (fun s : ℝ => Function.update p j s) := by
        rw [continuous_pi_iff]; intro k; by_cases hk : k = j
        · subst hk; simpa using continuous_id'
        · simpa [Function.update_of_ne hk] using continuous_const
      have hmem : ∀ᶠ s in nhds (p j), 0 < u (Function.update p j s) ^ 2 + v (Function.update p j s) ^ 2 :=
        hcont.continuousAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hopen.mem_nhds hpos)
      have hev : (fun s : ℝ => pDeriv2 j (fun y => Real.log (u y ^ 2 + v y ^ 2)) (Function.update p j s)) =ᶠ[nhds (p j)]
          fun s => 2 * (u (Function.update p j s) * pDeriv2 j u (Function.update p j s) +
            v (Function.update p j s) * pDeriv2 j v (Function.update p j s)) /
            (u (Function.update p j s) ^ 2 + v (Function.update p j s) ^ 2) :=
        hmem.mono fun s hs => hlog_d1 j (Function.update p j s) hs
      have hu1 := (pDeriv2_coord_diff j (hu.of_le (by norm_num)) p).hasDerivAt
      have hv1 := (pDeriv2_coord_diff j (hv.of_le (by norm_num)) p).hasDerivAt
      have hu2 := (pDeriv2_coord_diff j (pDeriv2_contDiff1 j hu) p).hasDerivAt
      have hv2 := (pDeriv2_coord_diff j (pDeriv2_contDiff1 j hv) p).hasDerivAt
      have hnum := ((hu1.mul hu2).add (hv1.mul hv2)).const_mul 2
      have hden := (hu1.pow 2).add (hv1.pow 2)
      have hq := (hnum.div hden (by
        change u (Function.update p j (p j)) ^ 2 + v (Function.update p j (p j)) ^ 2 ≠ 0
        rw [Function.update_eq_self]; exact hpos.ne')).congr_of_eventuallyEq hev
      exact hq.deriv.trans (by
        dsimp only [pDeriv2, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
        rw [Function.update_eq_self]; ring)
    have hlog_lap : lap2 (fun q => Real.log (u q ^ 2 + v q ^ 2)) p = 0 := by
      rw [lap2, hlog_d2 0, hlog_d2 1]
      rw [lap2] at hlu hlv
      have hu01 := hcr1 p
      have hu10 := hcr2 p
      field_simp [hpos.ne']
      have hsub : 2 * (pDeriv2 0 u p ^ 2 + u p * pDeriv2 0 (pDeriv2 0 u) p +
            pDeriv2 0 v p ^ 2 + v p * pDeriv2 0 (pDeriv2 0 v) p) * (u p ^ 2 + v p ^ 2) -
          4 * (pDeriv2 0 u p * u p + pDeriv2 0 v p * v p) ^ 2 +
        (2 * (u p ^ 2 + v p ^ 2) * (pDeriv2 1 u p ^ 2 + u p * pDeriv2 1 (pDeriv2 1 u) p +
            pDeriv2 1 v p ^ 2 + v p * pDeriv2 1 (pDeriv2 1 v) p) -
          4 * (u p * pDeriv2 1 u p + v p * pDeriv2 1 v p) ^ 2) =
        2 * (u p ^ 2 + v p ^ 2) * (u p * (pDeriv2 0 (pDeriv2 0 u) p + pDeriv2 1 (pDeriv2 1 u) p) +
          v p * (pDeriv2 0 (pDeriv2 0 v) p + pDeriv2 1 (pDeriv2 1 v) p)) +
        2 * (u p ^ 2 + v p ^ 2) * (pDeriv2 0 u p ^ 2 + pDeriv2 1 u p ^ 2 + pDeriv2 0 v p ^ 2 + pDeriv2 1 v p ^ 2) -
        4 * ((pDeriv2 0 u p * u p + pDeriv2 0 v p * v p) ^ 2 + (u p * pDeriv2 1 u p + v p * pDeriv2 1 v p) ^ 2) := by ring
      rw [hsub, hlu, hlv, hu01, hu10]; ring
    refine ⟨hlu, hlv, hlog_lap, ?_⟩
    rw [gaussCurvConf, hlog_lap, mul_zero]
  · -- (2) Conformal Dirichlet invariance, spectral nonnegativity, cylinder eigenfunctions
    intro ρ gx gy lam E0 ω k t θ
    refine ⟨fun hρ => ⟨by field_simp [hρ.ne'], by positivity⟩,
      fun hE heq => by nlinarith [sq_nonneg gx, sq_nonneg gy], ?_⟩
    dsimp only
    have hdt1 : deriv (fun s => Real.sin (ω * s) * Real.cos (k * θ)) =
        fun s => ω * Real.cos (ω * s) * Real.cos (k * θ) := by
      ext s
      exact (((Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).mul_const (Real.cos (k * θ))).deriv.trans (by ring)
    have hdt2 : deriv (deriv (fun s => Real.sin (ω * s) * Real.cos (k * θ))) t =
        -(ω ^ 2) * (Real.sin (ω * t) * Real.cos (k * θ)) := by
      rw [hdt1]
      exact ((((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)).const_mul ω).mul_const (Real.cos (k * θ))).deriv.trans (by ring)
    have hda1 : deriv (fun a => Real.sin (ω * t) * Real.cos (k * a)) =
        fun a => -k * Real.sin (ω * t) * Real.sin (k * a) := by
      ext a
      exact (((Real.hasDerivAt_cos (k * a)).comp a ((hasDerivAt_id' a).const_mul k)).const_mul (Real.sin (ω * t))).deriv.trans (by ring)
    have hda2 : deriv (deriv (fun a => Real.sin (ω * t) * Real.cos (k * a))) θ =
        -(k ^ 2) * (Real.sin (ω * t) * Real.cos (k * θ)) := by
      rw [hda1]
      exact (((Real.hasDerivAt_sin (k * θ)).comp θ ((hasDerivAt_id' θ).const_mul k)).const_mul (-k * Real.sin (ω * t))).deriv.trans (by ring)
    rw [hdt2, hda2]
    exact ⟨by ring, by positivity⟩
  · -- (3) Monomial singularity z^m radial distance and area integrals
    intro m ε
    have hinv_int : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ r in δ..1, r ^ (-(1 : ℝ)) = -Real.log δ := by
      intro δ hδ _
      have h1 : (∫ r in δ..1, r ^ (-(1 : ℝ))) = ∫ r in δ..1, r⁻¹ :=
        intervalIntegral.integral_congr fun r _ => Real.rpow_neg_one r
      rw [h1, integral_inv_of_pos hδ (by norm_num : (0 : ℝ) < 1), one_div, Real.log_inv]
    have hlog_top : Tendsto (fun δ : ℝ => -Real.log δ) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hpow_int : ∀ (α δ : ℝ), α ≠ -1 → 0 < δ → δ ≤ 1 →
        ∫ r in δ..1, r ^ α = (1 - δ ^ (α + 1)) / (α + 1) := by
      intro α δ hα hδ hδ1
      have hne : (0 : ℝ) ∉ Set.uIcc δ 1 := by
        rw [Set.uIcc_of_le hδ1]; intro h0; linarith [h0.1]
      simpa [Real.one_rpow] using integral_rpow (a := δ) (b := 1) (r := α) (Or.inr ⟨hα, hne⟩)
    have htend_fin : ∀ (α : ℝ), -1 < α →
        Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (α + 1))) := by
      intro α hα
      have hp : 0 < α + 1 := by linarith
      have h0 : Tendsto (fun δ : ℝ => δ ^ (α + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc := Real.continuous_rpow_const hp.le
        simpa [Real.zero_rpow hp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun δ : ℝ => (1 - δ ^ (α + 1)) / (α + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (α + 1))) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (α + 1)
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
      exact (hpow_int α δ (by linarith) hδ0 hδ1.le).symm
    have htend_inf : ∀ (α : ℝ), α < -1 →
        Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ α) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      intro α hα
      have hp : 0 < -(α + 1) := by linarith
      have htop_r : Tendsto (fun δ : ℝ => δ ^ (α + 1)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hi : Tendsto (fun δ : ℝ => δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
        have h := (tendsto_rpow_atTop hp).comp hi
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        simp only [Function.comp_apply]
        rw [Real.inv_rpow (Set.mem_Ioi.mp hδ).le, ← Real.rpow_neg (Set.mem_Ioi.mp hδ).le]
        congr 1; ring
      have hlim : Tendsto (fun δ : ℝ => (δ ^ (α + 1) - 1) / (-(α + 1))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        ((Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) htop_r).congr fun δ => by ring).atTop_div_const hp
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
      rw [hpow_int α δ (by linarith) hδ0 hδ1.le]; field_simp [hp.ne']; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact ⟨fun hε hε1 => hpow_int (m : ℝ) ε (by linarith) hε hε1, htend_fin (m : ℝ) (by linarith)⟩
    · intro hm; subst hm
      refine ⟨fun hε hε1 => by simpa using hinv_int ε hε hε1, ?_⟩
      simpa using hlog_top.congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
        exact (hinv_int δ hδ0 hδ1.le).symm)
    · intro hm
      have hm2 : (m : ℝ) ≤ -2 := by exact_mod_cast hm
      have hp : 0 < -(m : ℝ) - 1 := by linarith
      refine ⟨fun hε hε1 => by
        rw [hpow_int (m : ℝ) ε (by linarith) hε hε1]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hp.ne', hm1]; ring,
        htend_inf (m : ℝ) (by linarith)⟩
    · intro hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      simpa [show (2 * (m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 2 by ring] using htend_fin (2 * (m : ℝ) + 1) (by linarith)
    · intro hm
      have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast hm
      by_cases h1 : m = -1
      · subst h1
        refine hlog_top.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
        have heq : (∫ r in δ..1, r ^ (2 * ((-1 : ℤ) : ℝ) + 1)) = ∫ r in δ..1, r ^ (-(1 : ℝ)) := by
          norm_num
        rw [heq, hinv_int δ hδ0 hδ1.le]
      · have hm2 : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
        exact htend_inf (2 * (m : ℝ) + 1) (by linarith)
