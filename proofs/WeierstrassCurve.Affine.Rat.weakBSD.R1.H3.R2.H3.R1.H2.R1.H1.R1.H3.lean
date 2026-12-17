-- Credit: @MBimrose
/-
Candidate reduction for `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H1.R1.H3`.

The statement asks: given a weight-two cusp form `f` whose coefficients match the
elliptic curve `E`, with the Fricke involution encoded by `c, e`, and a meromorphic
continuation `L` of `E.LSeries`, produce an analytic germ `G` at `1` whose order at
`1` equals the order of `L` and which satisfies the reflected functional equation
`G (2 - z) = (-1)^e * G z` near `z = 1`.

We take `G` to be the completed Mellin transform of the scaled cusp-form
`t ↦ f (i * c * t)` (i.e. the `Λ`-function of the associated strong FE-pair).  Its
functional equation is directly the given Fricke involution, and its order at `1`
is computed by comparing with `ModularForm.L` and using that the latter agrees with
`E.LSeries` (and hence `L`) on `Re s > 2`.  The factors relating `G`, `ModularForm.L`
and `L` are analytic and nonzero at `1`.
-/
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1

/-!
# Analytic continuation / Mellin reflection reduction

This file proves `...R1.H3.R2.H3.R1.H2.R1.H1.R1.H3` directly from the
`WeakFEPair` functional-equation API and the strong FE-pair attached to a
weight-two cusp form.
-/

open Filter WeierstrassCurve UpperHalfPlane MeasureTheory
open scoped Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1.H3 := by
  intro E _ N _ f c e L hcoeff hc href hL
  -- Basic setup -------------------------------------------------------------------------
  have hcpos : 0 < c := hc
  let F0 : ℝ → ℂ := fun t : ℝ =>
    (f : ℍ → ℂ) (UpperHalfPlane.ofComplex (Complex.I * ((t : ℝ) : ℂ)))
  let F : ℝ → ℂ := fun t : ℝ =>
    (f : ℍ → ℂ) (UpperHalfPlane.ofComplex (Complex.I * ((c * t : ℝ) : ℂ)))

  -- Continuity / local integrability of `F` on `(0, ∞)`.
  have hcont0 : ContinuousOn F0 (Set.Ioi 0) := by
    fun_prop
  have hcontF : ContinuousOn F (Set.Ioi 0) := by
    have hlin : ContinuousOn (fun t : ℝ => c * t) (Set.Ioi 0) := by fun_prop
    have hmaps : Set.MapsTo (fun t : ℝ => c * t) (Set.Ioi 0) (Set.Ioi 0) := by
      intro t ht
      exact mul_pos hcpos ht
    have hcomp := hcont0.comp hlin hmaps
    convert hcomp using 1
    funext t
    rfl
  have hF_int : LocallyIntegrableOn F (Set.Ioi 0) :=
    hcontF.locallyIntegrableOn measurableSet_Ioi

  -- `Im(i * c * t) → +∞` as `t → +∞`.
  have htend : Tendsto (fun t : ℝ =>
      UpperHalfPlane.ofComplex (Complex.I * ((c * t : ℝ) : ℂ))) atTop atImInfty := by
    have hinner : Tendsto (fun t : ℝ => Complex.I * ((c * t : ℝ) : ℂ)) atTop
        (Filter.comap Complex.im Filter.atTop) := by
      rw [Filter.tendsto_comap_iff]
      have hlin : Tendsto (fun t : ℝ => c * t) atTop atTop :=
        tendsto_id.const_mul_atTop hcpos
      have him : Tendsto (fun t : ℝ => (Complex.I * ((c * t : ℝ) : ℂ)).im) atTop atTop := by
        simpa [Complex.mul_im] using hlin
      simpa [Function.comp_def] using him
    exact UpperHalfPlane.tendsto_comap_im_ofComplex.comp hinner

  -- Rapid decay of `F` at `+∞`, from the cusp form's exponential decay at `i∞`.
  have hF_top : ∀ r : ℝ, (fun t : ℝ => F t - (0 : ℂ)) =O[atTop] (fun t : ℝ => t ^ r) := by
    intro r
    obtain ⟨C, hCpos, hCO⟩ :=
      CuspFormClass.exp_decay_atImInfty' (Γ := ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ))) (k := (2 : ℤ)) (f := f)
    have hcomp := hCO.comp_tendsto htend
    have hFbig : F =O[atTop] (fun t : ℝ => Real.exp (-C * (c * t))) := by
      refine hcomp.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rfl
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpos : 0 < (Complex.I * ((c * t : ℝ) : ℂ)).im := by
          simpa [Complex.mul_im] using mul_pos hcpos ht
        simp only [Function.comp_apply]
        have hIm : (UpperHalfPlane.ofComplex (Complex.I * ((c * t : ℝ) : ℂ))).im = c * t := by
          change (((UpperHalfPlane.ofComplex (Complex.I * ((c * t : ℝ) : ℂ)) : ℍ) : ℂ).im) = c * t
          rw [show UpperHalfPlane.ofComplex (Complex.I * ((c * t : ℝ) : ℂ)) =
              (⟨Complex.I * ((c * t : ℝ) : ℂ), hpos⟩ : ℍ) from
            UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
          simp [Complex.mul_im]
        rw [hIm]
    have hlit : (fun t : ℝ => Real.exp (-C * (c * t))) =o[atTop]
        (fun t : ℝ => t ^ r) := by
      have h := isLittleO_exp_neg_mul_rpow_atTop (mul_pos hCpos hcpos) r
      convert h using 2 with t
      ring
    have hbig : F =O[atTop] (fun t : ℝ => t ^ r) := hFbig.trans hlit.isBigO
    simpa using hbig

  -- Functional equation of `F` from the given Fricke involution.
  have hF_feq : ∀ x ∈ Set.Ioi (0 : ℝ), F (1 / x) = ((-1 : ℂ) ^ e * ↑(x ^ (2 : ℝ))) • F x := by
    intro x hx
    have hxpos : 0 < x := hx
    have h := href x hxpos
    -- Rewrite the target into the exact shape of `href`.
    have hxinv : (1 / x) = x⁻¹ := one_div x
    dsimp [F]
    rw [hxinv]
    have h' : (f : ℍ → ℂ) (UpperHalfPlane.ofComplex
        (Complex.I * ((c * x⁻¹ : ℝ) : ℂ))) =
        (-1 : ℂ) ^ e * ((x : ℂ) ^ 2 *
          (f : ℍ → ℂ) (UpperHalfPlane.ofComplex
            (Complex.I * ((c * x : ℝ) : ℂ)))) := by
      simpa using h
    rw [h']
    have hcast : (((x : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
      rw [Real.rpow_two, Complex.ofReal_pow]
    rw [hcast]
    ring

  -- Build the strong FE-pair with `f = g = F`, weight `2`, root number `(-1)^e`.
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := (2 : ℝ)
      ε := (-1 : ℂ) ^ e
      f₀ := 0
      g₀ := 0
      hf_int := hF_int
      hg_int := hF_int
      hk := by norm_num
      hε := pow_ne_zero e (by norm_num : (-1 : ℂ) ≠ 0)
      h_feq := hF_feq
      hf_top := hF_top
      hg_top := hF_top }
  have hPstrong : IsStrongFEPair P := ⟨rfl, rfl⟩

  -- The candidate `G`: the completed Mellin transform `P.Λ`.
  let G : ℂ → ℂ := P.Λ
  have hGdiff : Differentiable ℂ G := hPstrong.differentiable_Λ
  have hGanalytic : AnalyticAt ℂ G 1 := hGdiff.analyticAt 1

  -- Reflected functional equation near `1`.
  have hGsymm : P.symm.Λ = P.Λ := by
    rw [hPstrong.symm_Λ_eq, hPstrong.Λ_eq]
  have hGref : ∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) = (-1 : ℂ) ^ e * G z := by
    filter_upwards with z
    have h := P.functional_equation z
    rw [hGsymm] at h
    have hk2 : P.k = (2 : ℝ) := rfl
    have heps : P.ε = (-1 : ℂ) ^ e := rfl
    rw [hk2, heps] at h
    -- `((2 : ℝ) : ℂ) = 2`
    simpa [G, smul_eq_mul] using h

  -- Identification of `G` with a nonzero analytic factor times `ModularForm.L`.
  let Lam : ℂ → ℂ := ModularForm.Λ (by norm_num : (0 : ℤ) < 2) f
  let Lmod : ℂ → ℂ := ModularForm.L (by norm_num : (0 : ℤ) < 2) f
  have hΛ_mellin : Lam = mellin F0 := by
    simpa [Lam, F0] using
      (CuspForm.Λ_eq_mellin (Γ := ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ))) (k := (2 : ℤ)) (hk := by norm_num) (f := f))
  have hG_eq_Lam : ∀ s : ℂ, G s = (c : ℂ) ^ (-s) * Lam s := by
    intro s
    have h1 : G s = mellin F s := congr_fun hPstrong.Λ_eq s
    have h2 : F = fun t : ℝ => F0 (c * t) := rfl
    rw [h1, h2]
    rw [mellin_comp_mul_left F0 s hcpos]
    rw [← hΛ_mellin]
    simp [smul_eq_mul]

  -- `ModularForm.L` agrees with `E.LSeries` (hence `L`) on `Re s > 2`.
  have hEL_eq_Lmod : ∀ s : ℂ, 2 < s.re → E.LSeries s = Lmod s := by
    intro s hs
    have hwidth : Subgroup.strictWidthInfty
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) = 1 :=
      CongruenceSubgroup.strictWidthInfty_Gamma0 N
    have hraw := CuspForm.hasSum_L
      (Γ := ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)))
      (k := (2 : ℤ)) (hk := by norm_num) (f := f) (s := s) (by linarith)
    have hraw' : HasSum (fun n : ℕ => (qExpansion 1 f).coeff n / (n : ℂ) ^ s) (Lmod s) := by
      simpa [Lmod, hwidth] using hraw
    have hs0 : s ≠ 0 := by
      intro hzero
      rw [hzero] at hs
      norm_num at hs
    have hterm : ∀ n : ℕ, LSeries.term (fun k : ℕ => (qExpansion 1 f).coeff k) s n =
        (qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [LSeries.term, Complex.zero_cpow hs0]
      · simp [LSeries.term, hn]
    have hsum_g : HasSum (LSeries.term (fun k : ℕ => (qExpansion 1 f).coeff k) s) (Lmod s) :=
      hraw'.congr_fun hterm
    -- Replace coefficients by `E.LFunction` using the coefficient matching hypothesis.
    have hseq : E.LSeries s =
        LSeries (fun n : ℕ => ((E.LFunction n : ℤ) : ℂ)) s := rfl
    have ht : LSeries (fun n : ℕ => ((E.LFunction n : ℤ) : ℂ)) s =
        LSeries (fun k : ℕ => (qExpansion 1 f).coeff k) s := by
      unfold LSeries
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [LSeries.term]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have := hcoeff n hn1
        simp [LSeries.term, hn, this]
    calc
      E.LSeries s = LSeries (fun n : ℕ => ((E.LFunction n : ℤ) : ℂ)) s := hseq
      _ = LSeries (fun k : ℕ => (qExpansion 1 f).coeff k) s := ht
      _ = Lmod s := hsum_g.tsum_eq

  -- `L` and `Lmod` are both meromorphic with the same values on `Re s > 2`, hence
  -- they have the same germ at `1`.
  have hLmod_diff : Differentiable ℂ Lmod := by
    simpa [Lmod] using CuspForm.differentiable_L
      (Γ := ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)))
      (k := (2 : ℤ)) (hk := by norm_num) (f := f)
  have hLsub_mero : Meromorphic (L - Lmod) := by
    refine hL.1.sub ?_
    intro z
    exact (hLmod_diff.analyticAt z).meromorphicAt
  have hord_at3 : meromorphicOrderAt (L - Lmod) 3 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    refine Filter.eventually_of_mem
      (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (2 : ℝ)).mem_nhds ?_) ?_
    · norm_num
    · intro s hs
      have hs' : 2 < s.re := hs
      rw [Pi.sub_apply, sub_eq_zero]
      rw [hL.2 s (by linarith [hs']), hEL_eq_Lmod s hs']
  have hL_germ : L =ᶠ[𝓝[≠] (1 : ℂ)] Lmod := by
    -- Identity theorem for meromorphic functions: the two functions agree on the
    -- nonempty open set `Re s > 2`, hence have the same germ at every point.
    have key : meromorphicOrderAt (L - Lmod) 1 = ⊤ := by
      by_contra hx
      have hall := (hLsub_mero.exists_meromorphicOrderAt_ne_top_iff_forall).1 ⟨1, hx⟩
      exact hall 3 hord_at3
    exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs => sub_eq_zero.1 hs

  -- Analyticity and nonvanishing of the first factor `c^(-s)` at `1`.
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hc_cpow_diff : Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ (-s)) :=
    differentiable_neg.const_cpow (Or.inl hc_ne)
  have hc_cpow_an : AnalyticAt ℂ (fun s : ℂ => (c : ℂ) ^ (-s)) 1 :=
    hc_cpow_diff.analyticAt 1
  have hc_cpow_ne : (c : ℂ) ^ (-(1 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hc_ne)

  -- Analyticity and nonvanishing of `Gammaℂ s / 2` at `1`.
  have hGamma_inv_diff : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) :=
    Complex.differentiable_Gammaℂ_inv
  have hGamma_inv_an : AnalyticAt ℂ (fun s : ℂ => (Complex.Gammaℂ s)⁻¹) 1 :=
    hGamma_inv_diff.analyticAt 1
  have hGamma1_ne : Complex.Gammaℂ 1 ≠ 0 := by
    rw [Complex.Gammaℂ_one]
    exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hGamma_inv_ne : (Complex.Gammaℂ 1)⁻¹ ≠ 0 := inv_ne_zero hGamma1_ne
  have hGamma_an : AnalyticAt ℂ Complex.Gammaℂ 1 := by
    have h := hGamma_inv_an.inv hGamma_inv_ne
    have hfun : (fun s : ℂ => (Complex.Gammaℂ s)⁻¹)⁻¹ = Complex.Gammaℂ := by
      funext s
      simp
    rwa [hfun] at h
  have hGamma_div2_an : AnalyticAt ℂ (fun s : ℂ => Complex.Gammaℂ s / 2) 1 :=
    hGamma_an.div_const (c := (2 : ℂ))
  have hGamma_div2_ne : Complex.Gammaℂ 1 / 2 ≠ 0 :=
    div_ne_zero hGamma1_ne (by norm_num : (2 : ℂ) ≠ 0)

  let H : ℂ → ℂ := fun s : ℂ => (c : ℂ) ^ (-s) * (Complex.Gammaℂ s / 2)
  have hH_an : AnalyticAt ℂ H 1 := hc_cpow_an.mul hGamma_div2_an
  have hH_ne : H 1 ≠ 0 := mul_ne_zero hc_cpow_ne hGamma_div2_ne

  -- Near `1`, `G = H * Lmod`, because `Gammaℂ` is nonzero there.
  have hGamma_event : ∀ᶠ s in 𝓝 (1 : ℂ), Complex.Gammaℂ s ≠ 0 :=
    hGamma_an.continuousAt.eventually_ne hGamma1_ne
  have hG_prod : G =ᶠ[𝓝[≠] (1 : ℂ)] (fun s : ℂ => H s * Lmod s) := by
    filter_upwards [hGamma_event.filter_mono nhdsWithin_le_nhds] with s hs
    rw [hG_eq_Lam s]
    have hLunfold : Lmod s = Lam s * (2 / Complex.Gammaℂ s) := rfl
    rw [hLunfold]
    dsimp only [H]
    -- `ModularForm.L` is `Λ * (2 / Gammaℂ s)`; cancel the Gamma factor.
    field_simp [hs]
  have hord_G : meromorphicOrderAt G 1 = meromorphicOrderAt (fun s : ℂ => H s * Lmod s) 1 :=
    meromorphicOrderAt_congr hG_prod
  have hord_mul : meromorphicOrderAt (fun s : ℂ => H s * Lmod s) 1 =
      meromorphicOrderAt Lmod 1 :=
    meromorphicOrderAt_mul_of_ne_zero hH_an hH_ne
  have hord_Lmod_L : meromorphicOrderAt Lmod 1 = meromorphicOrderAt L 1 :=
    (meromorphicOrderAt_congr hL_germ).symm
  have hord : meromorphicOrderAt G 1 = meromorphicOrderAt L 1 :=
    hord_G.trans (hord_mul.trans hord_Lmod_L)

  exact ⟨G, hGanalytic, hord, hGref⟩
