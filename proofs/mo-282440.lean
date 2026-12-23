/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @Toolbloxindex, based on the question of Ali Taghavi on MathOverflow (https://mathoverflow.net/questions/282440, CC BY-SA).
Proof adapted from @xor2k, lefttosolve2/open-math-agents PR #195627.
Source: https://github.com/xor2k/open-math-agents/blob/3f77de55f0cd6a77be0877173c7c6406c1ca97c1/proofs/mo-282440.lean
Source commit: 3f77de55f0cd6a77be0877173c7c6406c1ca97c1
PR commit credit: Claude Opus 5.5 (@claude), Michael Siebert (@xor2k).
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_282440
open OMA.S_mo_282440
open scoped ContDiff Topology
open Filter Set
noncomputable def moPolar (p : Plane) : Plane :=
  Complex.equivRealProdCLM (Complex.exp (Complex.equivRealProdCLM.symm p))

noncomputable def moPolarD (p : Plane) : Plane ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.trans
    (((ContinuousLinearEquiv.unitsEquivAut ℂ
      (Units.mk0 _ (Complex.exp_ne_zero (Complex.equivRealProdCLM.symm p)))).restrictScalars ℝ).trans
      Complex.equivRealProdCLM)

lemma moPolar_strict (p : Plane) :
    HasStrictFDerivAt moPolar (moPolarD p : Plane →L[ℝ] Plane) p := by
  have h := (Complex.hasStrictDerivAt_exp (Complex.equivRealProdCLM.symm p)).hasStrictFDerivAt.restrictScalars ℝ
  have hh := Complex.equivRealProdCLM.hasStrictFDerivAt.comp p
    (h.comp p Complex.equivRealProdCLM.symm.hasStrictFDerivAt)
  change HasStrictFDerivAt moPolar _ p at hh
  have hD : (moPolarD p : Plane →L[ℝ] Plane) =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.exp (Complex.equivRealProdCLM.symm p))).restrictScalars ℝ).comp
          (Complex.equivRealProdCLM.symm : Plane →L[ℝ] ℂ)) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [moPolarD, mul_comm]
  rw [hD]
  exact hh

lemma moPolar_smooth : ContDiff ℝ ∞ moPolar :=
  Complex.equivRealProdCLM.contDiff.comp
    (Complex.contDiff_exp.comp Complex.equivRealProdCLM.symm.contDiff)

lemma moPolar_second (p : Plane) : (moPolar p).2 = Real.exp p.1 * Real.sin p.2 := by
  rcases p with ⟨x,y⟩
  simp [moPolar, Complex.exp_im]

lemma moChart (p : Plane) :
    ∃ c : PlaqueChart, p ∈ c.coords.source ∧ (c.coords : Plane → Plane) = moPolar := by
  let e := (moPolar_strict p).toOpenPartialHomeomorph moPolar
  have hp : p ∈ e.source := (moPolar_strict p).mem_toOpenPartialHomeomorph_source
  have he : (e : Plane → Plane) = moPolar := (moPolar_strict p).toOpenPartialHomeomorph_coe
  let z := e p
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hp))
  let B := Metric.ball z r
  let d := (e.symm.restr B).symm
  have hB : IsOpen B := Metric.isOpen_ball
  have ht : d.target = B := by
    change (e.symm.restr B).source = B
    rw [OpenPartialHomeomorph.restr_source, hB.interior_eq]
    exact inter_eq_right.mpr hsub
  have hd : (d : Plane → Plane) = moPolar := he
  have hds : p ∈ d.source := by
    change p ∈ (e.symm.restr B).target
    rw [OpenPartialHomeomorph.restr_target, hB.interior_eq]
    exact ⟨hp, Metric.mem_ball_self hr⟩
  refine ⟨⟨d, ?_, ?_, ?_⟩, hds, hd⟩
  · refine ⟨z.1-r,z.1+r,z.2-r,z.2+r, by linarith, by linarith, ?_⟩
    rw [ht]
    ext q
    simp [B, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> intro h <;> rcases h with ⟨⟨a,b⟩,⟨c,d⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  · rw [hd]
    exact moPolar_smooth.contDiffOn
  · intro w hw
    apply ContDiffAt.contDiffWithinAt
    apply d.contDiffAt_symm hw (f₀' := moPolarD (d.symm w))
    · rw [hd]
      exact (moPolar_strict _).hasFDerivAt
    · rw [hd]
      exact moPolar_smooth.contDiffAt

noncomputable def moFoliation : PlaneFoliation where
  charts := {c | (c.coords : Plane → Plane) = moPolar}
  covers p := by
    obtain ⟨c, hp, hc⟩ := moChart p
    exact ⟨c, hc, hp⟩
  compatible := by
    intro c hc d hd z hz hdz
    have hc' : (c.coords : Plane → Plane) = moPolar := hc
    have hd' : (d.coords : Plane → Plane) = moPolar := hd
    have hcont : ContinuousAt (fun t : ℝ => (t,z.2)) z.1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h1 := hcont.eventually (c.coords.open_target.mem_nhds hz)
    have h2 := ((c.coords.continuousAt_symm hz).comp hcont).eventually
      (d.coords.open_source.mem_nhds hdz)
    filter_upwards [h1,h2] with t ht hu
    refine ⟨ht,hu,?_⟩
    rw [hd', ← hc', c.coords.right_inv ht, c.coords.right_inv hz]

noncomputable def moTan (l : Plane →L[ℝ] ℝ) : Plane :=
  (-l (0,1), l (1,0))

lemma moDecomp (l : Plane →L[ℝ] ℝ) (v : Plane) :
    l v = v.1 * l (1,0) + v.2 * l (0,1) := by
  have h : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
    ext <;> simp
  calc
    l v = l (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) := congrArg l h
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

lemma moKer (l : Plane →L[ℝ] ℝ) (hl : l ≠ 0) (v : Plane) (hv : l v = 0) :
    ∃ a : ℝ, v = a • moTan l := by
  have he := moDecomp l v
  rw [hv] at he
  by_cases h : l (1,0) = 0
  · have hb : l (0,1) ≠ 0 := by
      intro hb
      apply hl
      apply ContinuousLinearMap.ext
      intro w
      simp [moDecomp l w, h, hb]
    have hv2 : v.2 = 0 := by
      have hh : v.2 * l (0,1) = 0 := by simpa [h] using he.symm
      exact (mul_eq_zero.mp hh).resolve_right hb
    refine ⟨v.1 / (-l (0,1)), ?_⟩
    ext
    · simp [moTan, div_mul_cancel₀ _ (neg_ne_zero.mpr hb)]
    · simp [moTan, h, hv2]
  · refine ⟨v.2 / l (1,0), ?_⟩
    ext
    · simp only [moTan, Prod.smul_fst, smul_eq_mul]
      field_simp
      linarith only [he]
    · simp [moTan, div_mul_cancel₀ _ h]

noncomputable def moQ (f : Plane → ℝ) (p v : Plane) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) p v) v

lemma moQ_smul (f : Plane → ℝ) (p v : Plane) (a : ℝ) :
    moQ f p (a • v) = a ^ 2 * moQ f p v := by
  simp [moQ, smul_eq_mul]
  ring

lemma moSecond (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f)
    (g : ℝ → Plane) (t : ℝ) (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (f ∘ g)) t =
      moQ f (g t) (deriv g t) + fderiv ℝ f (g t) (deriv (deriv g) t) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hgt := (hg.differentiableAt (by decide)).hasDerivAt
  have hgd : DifferentiableAt ℝ (deriv g) t := by
    have hh : ContDiffAt ℝ 1 (fderiv ℝ g) t := hg.fderiv_right (by norm_num)
    have h := hh.differentiableAt (by decide)
    have he (x : ℝ) : fderiv ℝ g x 1 = deriv g x := by
      exact fderiv_apply_one_eq_deriv
    simpa only [he] using h.clm_apply (differentiableAt_const (c := (1 : ℝ)))
  have hh := ((hd.differentiable (by decide) (g t)).hasFDerivAt.comp_hasDerivAt t hgt).clm_apply
    hgd.hasDerivAt
  have hev : deriv (f ∘ g) =ᶠ[𝓝 t] fun x => fderiv ℝ f (g x) (deriv g x) := by
    filter_upwards [hg.eventually (by decide)] with x hx
    exact fderiv_comp_deriv _ (hf.differentiable (by decide) _) (hx.differentiableAt (by decide))
  exact hev.deriv_eq.trans hh.deriv

lemma moFirst (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f)
    (g : ℝ → Plane) (t : ℝ) (hg : ContDiffAt ℝ 2 g t) :
    deriv (f ∘ g) t = fderiv ℝ f (g t) (deriv g t) :=
  fderiv_comp_deriv _ (hf.differentiable (by decide) _) (hg.differentiableAt (by decide))

lemma moNoMax (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ)
    (ht : IsLocalMax h t) : deriv (deriv h) t ≤ 0 := by
  by_contra! hpos
  have hd : DifferentiableAt ℝ (deriv h) t := by
    have H : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by decide)
    have he (x : ℝ) : fderiv ℝ h x 1 = deriv h x := fderiv_apply_one_eq_deriv
    simpa only [he] using
      (H.differentiable (by decide) t).clm_apply (differentiableAt_const (c := (1 : ℝ)))
  have hp : ∀ᶠ x in 𝓝[≠] t, 0 < slope (deriv h) t x :=
    hd.hasDerivAt.tendsto_slope (isOpen_Ioi.mem_nhds hpos)
  have he : ∀ᶠ x in 𝓝[>] t, 0 < deriv h x := by
    have hp' := hp.filter_mono (nhdsGT_le_nhdsNE t)
    filter_upwards [hp', self_mem_nhdsWithin] with x hx hxt
    change 0 < slope (deriv h) t x at hx
    rw [slope_def_field, ht.deriv_eq_zero, sub_zero] at hx
    exact (div_pos_iff.mp hx).elim And.left (fun h => False.elim
      ((not_lt_of_ge (sub_nonneg.mpr (le_of_lt hxt))) h.2))
  have hv := eventually_nhdsWithin_iff.mp he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hv.and ht)
  let b := t + r/2
  have htb : t < b := by dsimp [b]; linarith
  have hb : b ∈ Metric.ball t r := by
    rw [Real.ball_eq_Ioo]
    change t-r < t+r/2 ∧ t+r/2 < t+r
    constructor <;> linarith
  obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope h htb hh.continuous.continuousOn
    (hh.differentiable (by decide)).differentiableOn
  have hcb : c ∈ Metric.ball t r := by
    rw [Real.ball_eq_Ioo]
    change t-r < c ∧ c < t+r
    have h1 := hc.1
    have h2 := hc.2
    dsimp [b] at h2
    constructor <;> linarith
  have h1 := (hball hcb).1 hc.1
  have h2 : h b ≤ h t := (hball hb).2
  rw [hcs] at h1
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2)
    (sub_nonneg.mpr htb.le))) h1

lemma moLine (p v : Plane) (t : ℝ) :
    HasDerivAt (fun x : ℝ => p + x • v) v t := by
  simpa using (((hasDerivAt_id t).smul_const v).const_add p)

lemma moLine_smooth (p v : Plane) : ContDiff ℝ ∞ (fun x : ℝ => p + x • v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

lemma moLine_first (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (p v : Plane) (t : ℝ) :
    deriv (fun x : ℝ => f (p + x • v)) t = fderiv ℝ f (p + t • v) v := by
  exact ((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (moLine p v t)).deriv

lemma moLine_second (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (p v : Plane) (t : ℝ) :
    deriv (deriv (fun x : ℝ => f (p + x • v))) t = moQ f (p + t • v) v := by
  have h (x : ℝ) : deriv (fun y : ℝ => p + y • v) x = v := (moLine p v x).deriv
  have hz : deriv (deriv (fun y : ℝ => p + y • v)) t = 0 := by
    rw [show deriv (fun y : ℝ => p + y • v) = fun _ => v from funext h]
    simp
  have hs := moSecond f hf (fun x : ℝ => p + x • v) t
    ((moLine_smooth p v).contDiffAt.of_le (by decide))
  rw [h,hz] at hs
  simpa only [Function.comp_def,map_zero,add_zero] using hs

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282440.main) := by
  intro H
  obtain ⟨e, he⟩ := H moFoliation
  let f : Plane → ℝ := fun p => (moPolar (e.symm p)).2
  have hf : ContDiff ℝ ∞ f := (moPolar_smooth.comp e.symm.contDiff).snd
  let K : Plane → ℝ := fun p => moQ f p (moTan (fderiv ℝ f p))
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hcK : Continuous K := by
    have h1 := hdf.continuous
    have h2 : Continuous (fun p : Plane => moTan (fderiv ℝ f p)) :=
      (h1.clm_apply continuous_const).neg.prodMk (h1.clm_apply continuous_const)
    exact ((hdf.continuous_fderiv (by decide)).clm_apply h2).clm_apply h2
  have hlocal (p : Plane) : fderiv ℝ f p ≠ 0 ∧ K p ≠ 0 := by
    obtain ⟨c, hc, hp⟩ := moFoliation.covers (e.symm p)
    let z := c.coords (e.symm p)
    have hz : z ∈ c.coords.target := c.coords.map_source hp
    have hco : (c.coords : Plane → Plane) = moPolar := hc
    let B : Plane → Plane := fun w => e (c.coords.symm w)
    have hB (w : Plane) (hw : w ∈ c.coords.target) : f (B w) = w.2 := by
      change (moPolar (e.symm (e (c.coords.symm w)))).2 = w.2
      rw [e.symm_apply_apply, ← hco, c.coords.right_inv hw]
    have hBp : B z = p := by
      change e (c.coords.symm (c.coords (e.symm p))) = p
      rw [c.coords.left_inv hp, e.apply_symm_apply]
    have hBs : ContDiffAt ℝ ∞ B z :=
      e.contDiff.contDiffAt.comp z
        (c.smoothInverse.contDiffAt (c.coords.open_target.mem_nhds hz))
    let δ : ℝ → Plane := fun t => B (z.1,t)
    have hδs : ContDiffAt ℝ 2 δ z.2 :=
      (hBs.comp z.2 (contDiff_const.prodMk contDiff_id).contDiffAt).of_le (by decide)
    have hδp : δ z.2 = p := hBp
    have hδ : f ∘ δ =ᶠ[𝓝 z.2] id := by
      have hh : ContinuousAt (fun t : ℝ => (z.1,t)) z.2 :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [hh.eventually (c.coords.open_target.mem_nhds hz)] with x hx
      exact hB _ hx
    have hd := moFirst f hf δ z.2 hδs
    rw [hδ.deriv_eq, (hasDerivAt_id z.2).deriv, hδp] at hd
    have hl : fderiv ℝ f p ≠ 0 := by
      intro heq
      rw [heq] at hd
      norm_num at hd
    let γ : ℝ → Plane := fun t => B (t,z.2)
    have hγp : γ z.1 = p := hBp
    have hγ : f ∘ γ =ᶠ[𝓝 z.1] fun _ => z.2 := by
      have hh : ContinuousAt (fun t : ℝ => (t,z.2)) z.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hh.eventually (c.coords.open_target.mem_nhds hz)] with x hx
      exact hB _ hx
    let u := c.coords.symm z
    have hu : {q | Relation.EqvGen moFoliation.samePlaque u q} ∈ moFoliation.leaves :=
      ⟨u, rfl⟩
    obtain ⟨hs,hn⟩ := he _ hu c hc z hz (Relation.EqvGen.refl u)
    change ContDiffAt ℝ 2 γ z.1 at hs
    change planarDet (deriv γ z.1) (iteratedDeriv 2 γ z.1) ≠ 0 at hn
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at hn
    have hv := moFirst f hf γ z.1 hs
    rw [hγ.deriv_eq, hγp, deriv_const] at hv
    obtain ⟨a, ha⟩ := moKer _ hl _ hv.symm
    refine ⟨hl, ?_⟩
    intro hk
    have hacc := moSecond f hf γ z.1 hs
    have hzero : deriv (deriv (f ∘ γ)) z.1 = 0 := by
      have hh := hγ.iteratedDeriv_eq 2
      rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one] at hh
      simpa using hh
    rw [hzero, hγp, ha, moQ_smul] at hacc
    change moQ f p (moTan (fderiv ℝ f p)) = 0 at hk
    rw [hk, mul_zero, zero_add] at hacc
    obtain ⟨b, hb⟩ := moKer _ hl _ hacc.symm
    apply hn
    rw [ha, hb]
    simp [planarDet, Matrix.det_fin_two, smul_eq_mul]
    ring
  have hsign : (∀ p, 0 < K p) ∨ (∀ p, K p < 0) := by
    by_cases h : 0 < K (0 : Plane)
    · left
      intro p
      by_contra! hp
      obtain ⟨q, _, hq⟩ := isPreconnected_univ.intermediate_value
        (mem_univ p) (mem_univ (0 : Plane)) hcK.continuousOn
        (show 0 ∈ Icc (K p) (K 0) from ⟨hp,h.le⟩)
      exact (hlocal q).2 hq
    · right
      intro p
      by_contra! hp
      obtain ⟨q, _, hq⟩ := isPreconnected_univ.intermediate_value
        (mem_univ (0 : Plane)) (mem_univ p) hcK.continuousOn
        (show 0 ∈ Icc (K 0) (K p) from ⟨le_of_not_gt h,hp⟩)
      exact (hlocal q).2 hq
  obtain ⟨s, θ, hs, hθ, hsK⟩ :
      ∃ s θ : ℝ, s ≠ 0 ∧ Real.sin θ = -s ∧ ∀ p, 0 < s * K p := by
    rcases hsign with hp | hn
    · refine ⟨1, -(Real.pi / 2), by norm_num, by simp, ?_⟩
      simpa using hp
    · refine ⟨-1, Real.pi / 2, by norm_num, by simp, ?_⟩
      intro p
      simpa using hn p
  let p : Plane := e (0,θ)
  let q : Plane := e (0,θ + Real.pi + Real.pi)
  let v : Plane := q - p
  let g : ℝ → Plane := fun t => p + t • v
  let A : ℝ → ℝ := fun t => (e.symm (g t)).2
  have g0 : g 0 = p := by simp [g]
  have g1 : g 1 = q := by simp [g,v,add_comm]
  have A0 : A 0 = θ := by simp [A,g0,p]
  have A1 : A 1 = θ + Real.pi + Real.pi := by simp [A,g1,q]
  have hv : v ≠ 0 := by
    intro hv
    have hh : A 0 = A 1 := by simp [A,g,hv]
    rw [A0,A1] at hh
    linarith [Real.pi_pos]
  have hg : ContDiff ℝ ∞ g := moLine_smooth p v
  have hA : Continuous A := (e.symm.contDiff.continuous.comp hg.continuous).snd
  obtain ⟨r, hr, hAr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hA.continuousOn
    (show θ + Real.pi ∈ Icc (A 0) (A 1) by
      rw [A0,A1]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  let u : ℝ → ℝ := f ∘ g
  let h : ℝ → ℝ := fun x => s * u x
  have hh : ContDiff ℝ ∞ h := contDiff_const.mul (hf.comp hg)
  have heval (x : ℝ) : h x = s * (Real.exp (e.symm (g x)).1 * Real.sin (A x)) := by
    change s * (moPolar (e.symm (g x))).2 = _
    rw [moPolar_second]
  have hss : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hneg (x : ℝ) (hx : Real.sin (A x) = -s) : h x < 0 := by
    rw [heval, hx]
    have hp := mul_pos hss (Real.exp_pos (e.symm (g x)).1)
    nlinarith only [hp]
  have h0 := hneg 0 (by rw [A0,hθ])
  have h1 := hneg 1 (by rw [A1,Real.sin_add_pi,Real.sin_add_pi,neg_neg,hθ])
  have hrp : 0 < h r := by
    rw [heval,hAr,Real.sin_add_pi,hθ,neg_neg]
    have hp := mul_pos hss (Real.exp_pos (e.symm (g r)).1)
    nlinarith only [hp]
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨r,hr⟩) hh.continuous.continuousOn
  have htp : 0 < h t := hrp.trans_le (isMaxOn_iff.mp hmax r hr)
  have ht0 : 0 < t := by
    rcases lt_or_eq_of_le ht.1 with hlt | heq
    · exact hlt
    · rw [← heq] at htp
      linarith
  have ht1 : t < 1 := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact hlt
    · rw [heq] at htp
      linarith
  have hmx : IsLocalMax h t := hmax.isLocalMax (Icc_mem_nhds ht0 ht1)
  have hder (x : ℝ) : deriv h x = s * deriv u x := deriv_const_mul_field s
  have hvker : fderiv ℝ f (g t) v = 0 := by
    have hz := hmx.deriv_eq_zero
    rw [hder, show deriv u t = fderiv ℝ f (g t) v from moLine_first f hf p v t] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs
  obtain ⟨a, ha⟩ := moKer _ (hlocal (g t)).1 v hvker
  have ha0 : a ≠ 0 := by
    intro h0
    exact hv (by simp [ha,h0])
  have hdd : deriv (deriv h) t = s * moQ f (g t) v := by
    rw [show deriv h = fun x => s * deriv u x from funext hder, deriv_const_mul_field]
    rw [show deriv (deriv u) t = moQ f (g t) v from moLine_second f hf p v t]
  have hnon := moNoMax h hh t hmx
  rw [hdd,ha,moQ_smul] at hnon
  have hpos := mul_pos (sq_pos_of_ne_zero ha0) (hsK (g t))
  change 0 < a ^ 2 * (s * moQ f (g t) (moTan (fderiv ℝ f (g t)))) at hpos
  nlinarith only [hnon,hpos]
