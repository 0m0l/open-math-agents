import OMAStatements.S_mo_261181
import Mathlib

open OMA.S_mo_261181 MeasureTheory

namespace OMA_H_S

theorem domega {a b : ℝ → ℂ × ℂ} {a' b' : ℂ × ℂ} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => omega (a t) (b t)) (omega a' (b t) + omega (a t) b') t := by
  have c : ∀ {g : ℝ → ℂ} {g' : ℂ}, HasDerivAt g g' t →
      HasDerivAt (fun x => starRingEnd ℂ (g x)) (starRingEnd ℂ g') t := fun h =>
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have h := ((c ha.fst).mul hb.fst).add ((c ha.snd).mul hb.snd)
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine h2.congr_deriv ?_
  simp only [omega, Complex.imCLM_apply, Complex.add_im]
  ring

theorem comega {X : Type*} [TopologicalSpace X] {a b : X → ℂ × ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun t => omega (a t) (b t)) := by
  unfold omega
  exact Complex.continuous_im.comp (((Complex.continuous_conj.comp ha.fst).mul hb.fst).add
    ((Complex.continuous_conj.comp ha.snd).mul hb.snd))

noncomputable def H (p : ℝ × ℝ) : ℂ × ℂ :=
  ((Real.cos p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I), (Real.sin p.1 : ℂ))

theorem cH : ContDiff ℝ 2 H := by
  have e : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold H
  refine ContDiff.prodMk (ContDiff.mul (e.comp (Real.contDiff_cos.comp contDiff_fst)) ?_)
    (e.comp (Real.contDiff_sin.comp contDiff_fst))
  exact ((e.comp contDiff_snd).mul contDiff_const).cexp

theorem mem (p : ℝ × ℝ) : H p ∈ S3 := by
  show realInner (H p) (H p) = 1
  simp [realInner, H, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  linear_combination (Real.cos p.1)^2 * Real.sin_sq_add_cos_sq p.2 + Real.sin_sq_add_cos_sq p.1

noncomputable def Hr (p : ℝ × ℝ) : ℂ × ℂ :=
  (-(Real.sin p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I), (Real.cos p.1 : ℂ))
noncomputable def Ht (p : ℝ × ℝ) : ℂ × ℂ :=
  ((Real.cos p.1 : ℂ) * (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I), 0)

theorem dHr (r θ : ℝ) : HasDerivAt (fun r => H (r, θ)) (Hr (r, θ)) r := by
  unfold H Hr
  refine HasDerivAt.prodMk ?_ (Real.hasDerivAt_sin r).ofReal_comp
  simpa using (Real.hasDerivAt_cos r).ofReal_comp.mul_const (Complex.exp ((θ : ℂ) * Complex.I))

theorem dHt (r θ : ℝ) : HasDerivAt (fun θ => H (r, θ)) (Ht (r, θ)) θ := by
  unfold H Ht
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const θ (Real.sin r : ℂ))
  have h : HasDerivAt (fun x : ℝ => (x:ℂ) * Complex.I) Complex.I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
  exact h.cexp.const_mul ((Real.cos r : ℂ))

theorem tr (p : ℝ × ℝ) : Hr p ∈ tangentS3 (H p) := by
  show realInner (H p) (Hr p) = 0
  simp [realInner, H, Hr, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  linear_combination (-(Real.cos p.1 * Real.sin p.1)) * Real.sin_sq_add_cos_sq p.2

theorem tt (p : ℝ × ℝ) : Ht p ∈ tangentS3 (H p) := by
  show realInner (H p) (Ht p) = 0
  simp [realInner, H, Ht, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ring

theorem obstruction (U : Set (ℂ × ℂ)) (f : ℂ × ℂ → ℂ × ℂ) (hU : IsOpen U) (hS : S3 ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hm : ∀ z ∈ S3, f z ∈ S3)
    (heq : ∀ z ∈ S3, ∀ θ : ℝ, f (hopfAction (-1) θ z) = hopfAction 1 θ (f z))
    (hp : PreservesReducedOmega f) : False := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ × ℂ, F = fun p => f (H p) := ⟨_, rfl⟩
  have cfa : ∀ p, ContDiffAt ℝ 2 f (H p) := fun p =>
    hf.contDiffAt (hU.mem_nhds (hS (mem p)))
  have cF : ContDiff ℝ 2 F := by
    rw [hF]; exact contDiff_iff_contDiffAt.2 fun p => (cfa p).comp p cH.contDiffAt
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = fderiv ℝ F := ⟨_, rfl⟩
  have cD1 : ContDiff ℝ 1 D1 := by
    rw [hD1]; exact cF.fderiv_right (by norm_num)
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = fderiv ℝ D1 := ⟨_, rfl⟩
  have cD2 : Continuous D2 := by
    rw [hD2]; exact cD1.continuous_fderiv one_ne_zero
  have l1 : ∀ r θ : ℝ, HasDerivAt (fun r => ((r, θ) : ℝ × ℝ)) (1, 0) r := fun r θ =>
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  have l2 : ∀ r θ : ℝ, HasDerivAt (fun θ => ((r, θ) : ℝ × ℝ)) (0, 1) θ := fun r θ =>
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have dF : ∀ p, HasFDerivAt F (D1 p) p := fun p => by
    rw [hD1]; exact (cF.differentiable two_ne_zero p).hasFDerivAt
  have dD : ∀ p, HasFDerivAt D1 (D2 p) p := fun p => by
    rw [hD2]; exact (cD1.differentiable one_ne_zero p).hasFDerivAt
  have Fr : ∀ r θ, HasDerivAt (fun r => F (r, θ)) (D1 (r, θ) (1, 0)) r := fun r θ =>
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, θ)) r (dF (r, θ)) (l1 r θ)
  have Ft : ∀ r θ, HasDerivAt (fun θ => F (r, θ)) (D1 (r, θ) (0, 1)) θ := fun r θ =>
    HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (r, θ)) θ (dF (r, θ)) (l2 r θ)
  have Ftr : ∀ r θ, HasDerivAt (fun r => D1 (r, θ) (0, 1)) (D2 (r, θ) (1, 0) (0, 1)) r := by
    intro r θ
    have := (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, θ)) r (dD (r, θ)) (l1 r θ)).clm_apply (hasDerivAt_const r ((0, 1) : ℝ × ℝ))
    simpa using this
  have Frt : ∀ r θ, HasDerivAt (fun θ => D1 (r, θ) (1, 0)) (D2 (r, θ) (1, 0) (0, 1)) θ := by
    intro r θ
    have := (HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (r, θ)) θ (dD (r, θ)) (l2 r θ)).clm_apply (hasDerivAt_const θ ((1, 0) : ℝ × ℝ))
    have s : D2 (r, θ) (0, 1) (1, 0) = D2 (r, θ) (1, 0) (0, 1) :=
      by
      rw [hD2, hD1]; exact (cF.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
    simpa [s] using this
  have chainr : ∀ r θ, D1 (r, θ) (1, 0) = fderiv ℝ f (H (r, θ)) (Hr (r, θ)) := fun r θ =>
    by
      have h := Fr r θ
      rw [hF] at h
      exact h.unique (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => H (r, θ)) r
        ((cfa (r, θ)).differentiableAt two_ne_zero).hasFDerivAt (dHr r θ))
  have chaint : ∀ r θ, D1 (r, θ) (0, 1) = fderiv ℝ f (H (r, θ)) (Ht (r, θ)) := fun r θ =>
    by
      have h := Ft r θ
      rw [hF] at h
      exact h.unique (HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => H (r, θ)) θ
        ((cfa (r, θ)).differentiableAt two_ne_zero).hasFDerivAt (dHt r θ))
  have om : ∀ r θ, omega (D1 (r, θ) (1, 0)) (D1 (r, θ) (0, 1)) = omega (Hr (r, θ)) (Ht (r, θ)) := by
    intro r θ
    rw [chainr, chaint]
    exact hp _ (mem _) _ (tr _) _ (tt _)
  have anti : ∀ a b, omega a b = -omega b a := by
    intro a b
    simp only [omega, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have Htr : ∀ r θ : ℝ, HasDerivAt (fun r => Ht (r, θ))
      (-(Real.sin r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I), (0:ℂ)) r := by
    intro r θ
    unfold Ht
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const r _)
    simpa using (Real.hasDerivAt_cos r).ofReal_comp.mul_const
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
  have Hrt : ∀ r θ : ℝ, HasDerivAt (fun θ => Hr (r, θ))
      (-(Real.sin r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I), (0:ℂ)) θ := by
    intro r θ
    unfold Hr
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const θ (Real.cos r : ℂ))
    have h : HasDerivAt (fun x : ℝ => (x:ℂ) * Complex.I) Complex.I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
    exact h.cexp.const_mul (-(Real.sin r : ℂ))
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ → ℝ, D = fun r θ => omega (F (r, θ)) (D2 (r, θ) (1, 0) (0, 1)) -
    omega (H (r, θ)) (-(Real.sin r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I), (0:ℂ)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ → ℝ, P = fun r θ => omega (F (r, θ)) (D1 (r, θ) (0, 1)) - omega (H (r, θ)) (Ht (r, θ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ → ℝ, Q = fun r θ => omega (F (r, θ)) (D1 (r, θ) (1, 0)) - omega (H (r, θ)) (Hr (r, θ)) := ⟨_, rfl⟩
  have dP : ∀ r θ, HasDerivAt (fun r => P r θ) (D r θ) r := by
    intro r θ
    simp only [hP]
    refine ((domega (Fr r θ) (Ftr r θ)).sub (domega (dHr r θ) (Htr r θ))).congr_deriv ?_
    simp only [hD, om]
    ring
  have dQ : ∀ r θ, HasDerivAt (fun θ => Q r θ) (D r θ) θ := by
    intro r θ
    simp only [hQ]
    refine ((domega (Ft r θ) (Frt r θ)).sub (domega (dHt r θ) (Hrt r θ))).congr_deriv ?_
    simp only [hD]
    rw [anti (D1 (r, θ) (0, 1)), om, ← anti]
    ring
  have cD : Continuous (Function.uncurry D) := by
    have e : Continuous (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal
    simp only [hD]
    apply Continuous.sub
    · exact comega cF.continuous ((cD2.clm_apply continuous_const).clm_apply continuous_const)
    · refine comega cH.continuous ?_
      show Continuous (fun p : ℝ × ℝ =>
        ((-(Real.sin p.1 : ℂ) * (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I), (0:ℂ)) : ℂ × ℂ))
      fun_prop
  have cP : ∀ r, Continuous (P r) := by
    intro r
    have c1 : Continuous (fun θ : ℝ => ((r, θ) : ℝ × ℝ)) := by fun_prop
    simp only [hP]
    apply Continuous.sub
    · exact comega (cF.continuous.comp c1) ((cD1.continuous.comp c1).clm_apply continuous_const)
    · refine comega (cH.continuous.comp c1) ?_
      unfold Ht
      fun_prop
  have per : ∀ r, Q r (2 * Real.pi) = Q r 0 := by
    intro r
    have hH : ∀ s, H (s, 2 * Real.pi) = H (s, 0) := by
      intro s
      simp [H, Complex.exp_two_pi_mul_I]
    have h1 : F (r, 2 * Real.pi) = F (r, 0) := by simp only [hF, hH]
    have h2 : D1 (r, 2 * Real.pi) (1, 0) = D1 (r, 0) (1, 0) := by
      have := Fr r (2 * Real.pi)
      have e : (fun s => F (s, 2 * Real.pi)) = fun s => F (s, 0) := by
        funext s; simp only [hF, hH]
      rw [e] at this
      exact this.unique (Fr r 0)
    have h3 : Hr (r, 2 * Real.pi) = Hr (r, 0) := by
      simp [Hr, Complex.exp_two_pi_mul_I]
    simp only [hQ, h1, h2, h3, hH]
  have i1 : ∀ θ, ∫ r in (0:ℝ)..(Real.pi/2), D r θ = P (Real.pi/2) θ - P 0 θ := by
    intro θ
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dP r θ) ?_
    exact (cD.comp (by fun_prop : Continuous (fun r : ℝ => (r, θ)))).intervalIntegrable _ _
  have i2 : ∀ r, ∫ θ in (0:ℝ)..(2 * Real.pi), D r θ = 0 := by
    intro r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => dQ r θ), per, sub_self]
    exact (cD.comp (by fun_prop : Continuous (fun θ : ℝ => (r, θ)))).intervalIntegrable _ _
  have sw : ∫ r in (0:ℝ)..(Real.pi/2), ∫ θ in (0:ℝ)..(2 * Real.pi), D r θ =
      ∫ θ in (0:ℝ)..(2 * Real.pi), ∫ r in (0:ℝ)..(Real.pi/2), D r θ := by
    have h1 : (0:ℝ) ≤ Real.pi/2 := by positivity
    have h2 : (0:ℝ) ≤ 2 * Real.pi := by positivity
    simp only [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2]
    apply MeasureTheory.integral_integral_swap
    rw [Measure.prod_restrict]
    exact (cD.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact
        (Set.Icc (0:ℝ) (Real.pi/2) ×ˢ Set.Icc (0:ℝ) (2 * Real.pi)))).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have p0 : ∀ θ, P 0 θ = -2 := by
    intro θ
    set e : ℂ × ℂ := H (0, 0) with he
    have hFe : ∀ t, F (0, t) = hopfAction 1 (-t) (f e) := by
      intro t
      have : H (0, t) = hopfAction (-1) (-t) e := by
        simp [he, H, hopfAction]
      simp only [hF, this]
      exact heq e (mem _) (-t)
    have hw := hm e (mem _)
    have hd : HasDerivAt (fun t => F (0, t))
        (-Complex.I * (F (0, θ)).1, -Complex.I * (F (0, θ)).2) θ := by
      have h : HasDerivAt (fun t : ℝ => Complex.exp (((1 * -t : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((1 * -θ : ℝ) : ℂ) * Complex.I) * -Complex.I) θ := by
        have h0 : HasDerivAt (fun t : ℝ => ((1 * -t : ℝ) : ℂ) * Complex.I) (-Complex.I) θ := by
          simpa using (((hasDerivAt_id θ).neg.const_mul (1:ℝ)).ofReal_comp.mul_const Complex.I)
        exact h0.cexp
      have := (h.mul_const (f e).1).prodMk (h.mul_const (f e).2)
      have e2 : (fun t => F (0, t)) = fun t => (Complex.exp (((1 * -t : ℝ) : ℂ) * Complex.I) * (f e).1,
          Complex.exp (((1 * -t : ℝ) : ℂ) * Complex.I) * (f e).2) := funext hFe
      rw [e2]
      refine this.congr_deriv ?_
      rw [hFe θ]
      refine Prod.ext ?_ ?_ <;> simp only [hopfAction] <;> ring
    have h1 := (Ft 0 θ).unique hd
    have h2 : realInner (F (0, θ)) (F (0, θ)) = 1 := by
      rw [hF]; exact hm _ (mem _)
    have h3 : omega (F (0, θ)) (D1 (0, θ) (0, 1)) = -1 := by
      rw [h1, ← h2]
      simp [omega, realInner, Complex.mul_re, Complex.mul_im]
      ring
    have h4 : omega (H (0, θ)) (Ht (0, θ)) = 1 := by
      simp [omega, H, Ht, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      linear_combination Real.sin_sq_add_cos_sq θ
    simp only [hP, h3, h4]
    norm_num
  have p1 : ∀ θ, P (Real.pi/2) θ = 0 := by
    intro θ
    have h1 : Ht (Real.pi/2, θ) = 0 := by simp [Ht, Prod.ext_iff]
    have h2 : D1 (Real.pi/2, θ) (0, 1) = 0 := by
      rw [chaint, h1, map_zero]
    simp [hP, h1, h2, omega]
  have j1 : (fun r => ∫ θ in (0:ℝ)..(2 * Real.pi), D r θ) = fun _ => (0:ℝ) := funext i2
  have j2 : (fun θ => ∫ r in (0:ℝ)..(Real.pi/2), D r θ) = fun _ => (2:ℝ) := by
    funext θ
    rw [i1, p0, p1]; norm_num
  rw [j1, j2] at sw
  simp at sw

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_261181.main := by
  refine ⟨?_, OMA_H_S.obstruction, ?_, ?_⟩
  · intro s hs z hz
    have hs2 : s * s = 1 := by rcases hs with h | h <;> subst h <;> norm_num
    have hz' : realInner z z = 1 := hz
    have key : ∀ X : ℂ × ℂ, omega (hopfVec s z) X = -s * realInner z X := by
      intro X
      simp [omega, realInner, hopfVec, Complex.mul_re, Complex.mul_im]
      ring
    have ht : hopfVec s z ∈ tangentS3 z := by
      show realInner z (hopfVec s z) = 0
      simp [realInner, hopfVec, Complex.mul_re, Complex.mul_im]
      ring
    refine ⟨?_, ?_, ht, ?_, key⟩
    · intro θ
      show realInner _ _ = 1
      rw [← hz']
      simp only [hopfAction, realInner, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination (z.1.re^2 + z.1.im^2 + z.2.re^2 + z.2.im^2) * Real.sin_sq_add_cos_sq (s * θ)
    · have h : HasDerivAt (fun θ : ℝ => Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I))
          ((s:ℂ) * Complex.I) 0 := by
        have h0 : HasDerivAt (fun θ : ℝ => ((s * θ : ℝ) : ℂ) * Complex.I) ((s:ℂ) * Complex.I) 0 := by
          simpa using (((hasDerivAt_id (0:ℝ)).const_mul s).ofReal_comp.mul_const Complex.I)
        simpa using h0.cexp
      exact (h.mul_const z.1).prodMk (h.mul_const z.2)
    · intro v hv
      constructor
      · intro h
        set l : ℝ := realInner z (Complex.I * v.1, Complex.I * v.2) with hl
        set w : ℂ × ℂ := (Complex.I * v.1 - (l:ℂ) * z.1, Complex.I * v.2 - (l:ℂ) * z.2) with hw
        have hwt : w ∈ tangentS3 z := by
          show realInner z w = 0
          have : realInner z w = l - l * realInner z z := by
            rw [hw]
            conv_rhs => arg 1; rw [hl]
            simp [realInner, Complex.mul_re, Complex.mul_im]
            ring
          rw [this, hz']; ring
        have h0 := h w hwt
        have hww : realInner w w = omega v w - l * realInner z w := by
          rw [hw]
          simp [omega, realInner, Complex.mul_re, Complex.mul_im]
          ring
        rw [h0, show realInner z w = 0 from hwt, mul_zero, sub_zero] at hww
        simp only [realInner, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hww
        have a : w.1.re = 0 := by
          nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
        have b : w.1.im = 0 := by
          nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
        have c : w.2.re = 0 := by
          nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
        have d : w.2.im = 0 := by
          nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
        have e1 : Complex.I * v.1 = (l:ℂ) * z.1 := sub_eq_zero.1 (Complex.ext a b)
        have e2 : Complex.I * v.2 = (l:ℂ) * z.2 := sub_eq_zero.1 (Complex.ext c d)
        have hs2' : (s:ℂ) * s = 1 := by exact_mod_cast hs2
        refine ⟨-l * s, Prod.ext ?_ ?_⟩
        · simp only [hopfVec, Prod.smul_fst, Complex.real_smul]
          push_cast
          linear_combination (-Complex.I) * e1 + v.1 * Complex.I_mul_I + (l:ℂ) * Complex.I * z.1 * hs2'
        · simp only [hopfVec, Prod.smul_snd, Complex.real_smul]
          push_cast
          linear_combination (-Complex.I) * e2 + v.2 * Complex.I_mul_I + (l:ℂ) * Complex.I * z.2 * hs2'
      · rintro ⟨c, rfl⟩ w hw
        have : omega (c • hopfVec s z) w = c * omega (hopfVec s z) w := by
          simp [omega, Complex.mul_im, Complex.mul_re]
          ring
        rw [this, key, show realInner z w = 0 from hw]
        ring
  · refine ⟨id, contDiff_id, Function.bijective_id, fun z h => h, fun _ _ _ => rfl, ?_⟩
    intro z _ u _ v _
    simp
  · set L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
      (Complex.conjCLE.toContinuousLinearMap).prodMap (Complex.conjCLE.toContinuousLinearMap) with hL
    have app : ∀ z, L z = (starRingEnd ℂ z.1, starRingEnd ℂ z.2) := fun z => rfl
    have inv : Function.Involutive L := fun z => by simp [app]
    refine ⟨L, L.contDiff, inv.bijective, ?_, ?_, ?_⟩
    · intro z hz
      show realInner _ _ = 1
      rw [← show realInner z z = 1 from hz]
      simp [app, realInner]
    · intro z _ θ
      simp only [app, hopfAction, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      congr 3 <;> push_cast <;> ring
    · intro z _ u _ v _
      rw [L.fderiv]
      simp [app, omega, Complex.mul_im]
      ring
