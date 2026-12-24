import OMAStatements.S_mo_433426
import Mathlib

namespace OMA_H_S
open OMA.S_mo_433426

noncomputable def D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ) (w : E) (p : E) : ℂ :=
  fderiv ℝ f p w

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_433426.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d σ Ψ hΨ hs
    have hsp : ∀ t, ContDiff ℝ 2 (fun y => Ψ y t) := fun t =>
      hΨ.comp (contDiff_id.prodMk contDiff_const)
    have htm : ∀ y, Differentiable ℝ (fun s => Ψ y s) := fun y =>
      (hΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    have pd : ∀ (g : (Fin d → ℝ) → ℂ), Differentiable ℝ g → ∀ j x,
        OMA.S_mo_433426.pderivC j g x = fderiv ℝ g x (Pi.single j 1) := by
      intro g hg j x
      unfold OMA.S_mo_433426.pderivC
      have h1 := hasDerivAt_update x j (x j)
      have h2 : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
        rw [Function.update_eq_self]; exact (hg x).hasFDerivAt
      exact (h2.comp_hasDerivAt (x j) h1).deriv
    have d1 : ∀ (g : (Fin d → ℝ) → ℂ), ContDiff ℝ 2 g → Differentiable ℝ g := fun g hg =>
      hg.differentiable (by norm_num)
    have d2 : ∀ (g : (Fin d → ℝ) → ℂ), ContDiff ℝ 2 g → Differentiable ℝ (fderiv ℝ g) := fun g hg =>
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have lap : ∀ (g : (Fin d → ℝ) → ℂ), ContDiff ℝ 2 g → ∀ x,
        OMA.S_mo_433426.laplC g x = ∑ j, fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single j 1) := by
      intro g hg x
      unfold OMA.S_mo_433426.laplC
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have e : OMA.S_mo_433426.pderivC j g = fun y => fderiv ℝ g y (Pi.single j 1) :=
        funext fun y => pd g (d1 g hg) j y
      rw [e, pd _ (fun y => (d2 g hg y).clm_apply (differentiableAt_const _))]
      rw [fderiv_clm_apply (d2 g hg x) (differentiableAt_const _)]
      simp
    -- affine change of variables
    have chain : ∀ (g : (Fin d → ℝ) → ℂ), ContDiff ℝ 2 g →
        ∀ (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (b x u w : Fin d → ℝ),
        fderiv ℝ (fderiv ℝ (fun y => g (A y + b))) x u w
          = fderiv ℝ (fderiv ℝ g) (A x + b) (A u) (A w) := by
      intro g hg A b x u w
      have hA : ∀ y, HasFDerivAt (fun y => A y + b) A y := fun y => A.hasFDerivAt.add_const b
      have e : fderiv ℝ (fun y => g (A y + b)) = fun y => (fderiv ℝ g (A y + b)).comp A :=
        funext fun y => ((d1 g hg _).hasFDerivAt.comp y (hA y)).fderiv
      rw [e]
      have h := ((d2 g hg _).hasFDerivAt.comp x (hA x)).clm_comp (hasFDerivAt_const A x)
      rw [Function.comp_def] at h
      rw [h.fderiv]
      simp
    have cd : ∀ (g : (Fin d → ℝ) → ℂ), ContDiff ℝ 2 g →
        ∀ (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (b : Fin d → ℝ), ContDiff ℝ 2 (fun y => g (A y + b)) :=
      fun g hg A b => hg.comp (A.contDiff.add contDiff_const)
    have lsmul : ∀ (g : (Fin d → ℝ) → ℂ), ContDiff ℝ 2 g → ∀ (c : ℂ) x,
        OMA.S_mo_433426.laplC (fun y => c * g y) x = c * OMA.S_mo_433426.laplC g x := by
      intro g hg c x
      rw [lap g hg, lap _ (contDiff_const.mul hg), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have e : fderiv ℝ (fun y => c * g y) = fun y => c • fderiv ℝ g y :=
        funext fun y => fderiv_const_mul (d1 g hg y) c
      rw [e, fderiv_fun_const_smul (d2 g hg x)]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro θ x t
      have hn : ‖Complex.exp (Complex.I * (θ:ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      dsimp only
      rw [deriv_const_mul _ (htm x t), lsmul _ (hsp t), norm_mul, hn, one_mul]
      linear_combination Complex.exp (Complex.I * (θ:ℂ)) * hs x t
    · intro a x t
      have key : OMA.S_mo_433426.laplC (fun y => Ψ (y - a) t) x
          = OMA.S_mo_433426.laplC (fun y => Ψ y t) (x - a) := by
        have e : (fun y => Ψ (y - a) t)
            = fun y => (fun z => Ψ z t) (ContinuousLinearMap.id ℝ (Fin d → ℝ) y + (-a)) := by
          funext y; simp [sub_eq_add_neg]
        rw [e, lap _ (cd _ (hsp t) _ _), lap _ (hsp t)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [chain _ (hsp t)]
        simp [sub_eq_add_neg]
      dsimp only
      rw [key]; exact hs (x - a) t
    · intro R hR x t
      have key : OMA.S_mo_433426.laplC (fun y => Ψ (R.mulVec y) t) x
          = OMA.S_mo_433426.laplC (fun y => Ψ y t) (R.mulVec x) := by
        let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)
        have e : (fun y => Ψ (R.mulVec y) t) = fun y => (fun z => Ψ z t) (A y + 0) := by
          funext y; simp [A]
        rw [e, lap _ (cd _ (hsp t) _ _), lap _ (hsp t)]
        have hAx : A x + 0 = R.mulVec x := by simp [A]
        simp only [chain _ (hsp t), hAx]
        generalize fderiv ℝ (fderiv ℝ (fun y => Ψ y t)) (R.mulVec x) = B
        have hRR : R * R.transpose = 1 := mul_eq_one_comm.mp hR
        have hA : ∀ j, A (Pi.single j 1) = ∑ i, R i j • (Pi.single i (1:ℝ) : Fin d → ℝ) := by
          intro j
          funext k
          simp [A, Finset.sum_apply, Pi.single_apply]
        have ex : ∀ j, B (A (Pi.single j 1)) (A (Pi.single j 1))
            = ∑ i, ∑ k, (R i j * R k j) • B (Pi.single i 1) (Pi.single k 1) := by
          intro j
          simp only [hA, map_sum, map_smul, ContinuousLinearMap.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
          first
            | (refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_)); congr 1; ring; done)
            | (rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_)); congr 1; ring; done)
        rw [Finset.sum_congr rfl (fun j _ => ex j), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul]
        have h : ∀ k, ∑ j, R i j * R k j = if i = k then 1 else 0 := by
          intro k
          have := congrFun (congrFun hRR i) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp [h]
      dsimp only
      rw [key]; exact hs (R.mulVec x) t
    · intro v x t
      let g : (Fin d → ℝ) → ℂ := fun y => Ψ y t
      let c : Fin d → ℝ := fun j => 2 * t * v j
      let q : ℝ := ∑ j : Fin d, (v j) ^ 2
      let E : (Fin d → ℝ) → ℂ := fun y => Complex.exp (Complex.I * (((∑ j : Fin d, v j * y j) - q * t : ℝ) : ℂ))
      have hg : ContDiff ℝ 2 g := hsp t
      have step : ∀ (h : (Fin d → ℝ) → ℂ), Differentiable ℝ h → ∀ j y,
          OMA.S_mo_433426.pderivC j (fun y => E y * h (y - c)) y
            = E y * (Complex.I * (v j : ℂ) * h (y - c) + fderiv ℝ h (y - c) (Pi.single j 1)) := by
        intro h hh j y
        unfold OMA.S_mo_433426.pderivC
        have h1 := hasDerivAt_update y j (y j)
        have hL : HasDerivAt (fun s => ∑ k : Fin d, v k * Function.update y j s k) (v j) (y j) := by
          have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
            ((hasDerivAt_pi.mp h1) k).const_mul (v k))
          simpa [Pi.single_apply] using this
        have hE := (((hL.sub_const (q * t)).ofReal_comp).const_mul Complex.I).cexp
        have h2 : HasFDerivAt h (fderiv ℝ h (y - c)) (Function.update y j (y j) - c) := by
          rw [Function.update_eq_self]; exact (hh _).hasFDerivAt
        have h3 := h2.comp_hasDerivAt (y j) (h1.sub_const c)
        have := hE.mul h3
        refine this.deriv.trans ?_
        simp only [Function.comp_apply, Function.update_eq_self, E]
        ring
      have dg : Differentiable ℝ g := d1 g hg
      have dg2 : ∀ j, Differentiable ℝ (fun z => fderiv ℝ g z (Pi.single j 1)) := fun j z =>
        (d2 g hg z).clm_apply (differentiableAt_const _)
      have lapE : OMA.S_mo_433426.laplC (fun y => E y * g (y - c)) x
          = E x * (-(q:ℂ) * g (x - c)
              + 2 * Complex.I * (∑ j, (v j : ℂ) * fderiv ℝ g (x - c) (Pi.single j 1))
              + OMA.S_mo_433426.laplC g (x - c)) := by
        have one : ∀ j, OMA.S_mo_433426.pderivC j (OMA.S_mo_433426.pderivC j (fun y => E y * g (y - c))) x
            = E x * (-((v j : ℂ)^2) * g (x - c)
              + 2 * Complex.I * ((v j : ℂ) * fderiv ℝ g (x - c) (Pi.single j 1))
              + fderiv ℝ (fderiv ℝ g) (x - c) (Pi.single j 1) (Pi.single j 1)) := by
          intro j
          let h2 : (Fin d → ℝ) → ℂ := fun z => Complex.I * (v j : ℂ) * g z + fderiv ℝ g z (Pi.single j 1)
          have e : OMA.S_mo_433426.pderivC j (fun y => E y * g (y - c)) = fun y => E y * h2 (y - c) :=
            funext fun y => step g dg j y
          have dh2 : Differentiable ℝ h2 := (dg.const_mul _).add (dg2 j)
          rw [e, step h2 dh2]
          have f2 : fderiv ℝ h2 (x - c) (Pi.single j 1)
              = Complex.I * (v j : ℂ) * fderiv ℝ g (x - c) (Pi.single j 1)
                + fderiv ℝ (fderiv ℝ g) (x - c) (Pi.single j 1) (Pi.single j 1) := by
            have := ((dg (x - c)).hasFDerivAt.const_mul (Complex.I * (v j : ℂ))).add
              ((d2 g hg (x - c)).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1:ℝ) : Fin d → ℝ) (x - c)))
            rw [HasFDerivAt.fderiv (f := h2) this]
            simp
          rw [f2]
          simp only [h2]
          linear_combination (E x * (v j : ℂ)^2 * g (x - c)) * Complex.I_sq
        rw [lap g hg]
        unfold OMA.S_mo_433426.laplC
        rw [Finset.sum_congr rfl (fun j _ => one j), ← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, q]
        push_cast
        ring
      have hU := (hΨ.differentiable (by norm_num)) (x - c, t)
      have ht1 : deriv (fun s => Ψ (x - c) s) t = fderiv ℝ (Function.uncurry Ψ) (x - c, t) (0, 1) := by
        exact (hU.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (x - c)).prodMk (hasDerivAt_id t))).deriv
      have hsx : ∀ j, fderiv ℝ g (x - c) (Pi.single j 1)
          = fderiv ℝ (Function.uncurry Ψ) (x - c, t) (Pi.single j 1, 0) := by
        intro j
        have : HasFDerivAt g _ (x - c) :=
          HasFDerivAt.comp (x - c) (g := Function.uncurry Ψ) (f := fun y => (y, t)) hU.hasFDerivAt
            ((hasFDerivAt_id (x - c)).prodMk (hasFDerivAt_const t (x - c)))
        rw [this.fderiv]; rfl
      have htot : HasDerivAt (fun s => Ψ (fun j => x j - 2 * s * v j) s)
          (deriv (fun s => Ψ (x - c) s) t
            - 2 * ∑ j, (v j : ℂ) * fderiv ℝ g (x - c) (Pi.single j 1)) t := by
        have hc : HasDerivAt (fun s => fun j => x j - 2 * s * v j) (fun j => -(2 * v j)) t := by
          rw [hasDerivAt_pi]; intro j
          have := (((hasDerivAt_id t).const_mul 2).mul_const (v j)).const_sub (x j)
          simpa using this
        have hU' : HasFDerivAt (Function.uncurry Ψ) (fderiv ℝ (Function.uncurry Ψ) (x - c, t))
            ((fun j => x j - 2 * t * v j), t) := hU.hasFDerivAt
        have := HasFDerivAt.comp_hasDerivAt (f := fun s => ((fun j => x j - 2 * s * v j), s)) t hU' (hc.prodMk (hasDerivAt_id t))
        refine this.congr_deriv ?_
        have dec : (((fun j => -(2 * v j)), (1:ℝ)) : (Fin d → ℝ) × ℝ)
            = (0, 1) + ∑ j, (-(2 * v j)) • ((Pi.single j 1 : Fin d → ℝ), (0:ℝ)) := by
          refine Prod.ext ?_ ?_
          · funext k
            simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · simp [Prod.snd_sum]
        rw [dec, map_add, map_sum, ht1, Finset.mul_sum]
        rw [show ∀ a b : ℂ, a - b = a + -b from fun a b => sub_eq_add_neg a b, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, hsx, Complex.real_smul]
        push_cast; ring
      have hEt : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (((∑ j : Fin d, v j * x j) - q * s : ℝ) : ℂ)))
          (E x * (Complex.I * (-(q:ℂ)))) t := by
        have := ((((hasDerivAt_id t).const_mul q).const_sub (∑ j : Fin d, v j * x j)).ofReal_comp.const_mul Complex.I).cexp
        simpa [E] using this
      have hn : ‖E x‖ = 1 := by
        simp only [E]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      have hxc : (fun j => x j - 2 * t * v j) = x - c := rfl
      have hfun : (fun y => Complex.exp (Complex.I *
            (((∑ j : Fin d, v j * y j) - (∑ j : Fin d, (v j) ^ 2) * t : ℝ) : ℂ)) *
          Ψ (fun j => y j - 2 * t * v j) t) = fun y => E y * g (y - c) := rfl
      dsimp only
      rw [hfun, lapE]
      rw [HasDerivAt.deriv (f := fun s => Complex.exp (Complex.I *
            (((∑ j : Fin d, v j * x j) - (∑ j : Fin d, (v j) ^ 2) * s : ℝ) : ℂ)) *
          Ψ (fun j => x j - 2 * s * v j) s) (hEt.mul htot)]
      change _ = -(E x * _) + ((‖E x * Ψ (x - c) t‖ ^ σ : ℝ) : ℂ) * (E x * Ψ (x - c) t)
      rw [norm_mul, hn, one_mul]
      change Complex.I * (E x * (Complex.I * (-(q:ℂ))) * Ψ (x - c) t + E x * _) = _
      have := hs (x - c) t
      change _ = -OMA.S_mo_433426.laplC g (x - c) + _ at this
      simp only [g] at this ⊢
      linear_combination (E x) * this - (E x * (q:ℂ) * Ψ (x - c) t) * Complex.I_sq
    · intro lam hσ hl x t
      have hsm : deriv (fun s => Ψ (lam • x) (lam ^ 2 * s)) t
          = ((lam^2 : ℝ):ℂ) * deriv (fun s => Ψ (lam • x) s) (lam^2 * t) := by
        rw [deriv_comp_mul_left (lam^2) (fun s => Ψ (lam • x) s) t, Complex.real_smul]
      have key : OMA.S_mo_433426.laplC (fun y => Ψ (lam • y) (lam^2*t)) x
          = ((lam^2 : ℝ):ℂ) * OMA.S_mo_433426.laplC (fun y => Ψ y (lam^2*t)) (lam • x) := by
        let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := lam • ContinuousLinearMap.id ℝ (Fin d → ℝ)
        have e : (fun y => Ψ (lam • y) (lam^2*t)) = fun y => (fun z => Ψ z (lam^2*t)) (A y + 0) := by
          funext y; simp [A]
        rw [e, lap _ (cd _ (hsp _) _ _), lap _ (hsp _), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [chain _ (hsp _)]
        simp [A, smul_smul, pow_two]
        ring
      have hc : 0 < lam ^ (2/σ) := Real.rpow_pos_of_pos hl _
      have hpow : (lam ^ (2/σ)) ^ σ = lam^2 := by
        rw [← Real.rpow_mul hl.le, div_mul_cancel₀ _ hσ, Real.rpow_two]
      dsimp only
      rw [deriv_const_mul _ (by
          exact ((htm _).comp (differentiable_id.const_mul (lam^2))) t), hsm,
        lsmul _ (by
          have := cd _ (hsp (lam^2*t)) (lam • ContinuousLinearMap.id ℝ (Fin d → ℝ)) 0
          simpa using this), key, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
        Real.mul_rpow hc.le (norm_nonneg _), hpow]
      push_cast
      linear_combination ((lam:ℂ)^2 * ((lam ^ (2/σ) : ℝ) : ℂ)) * hs (lam • x) (lam^2*t)
  · intro σ L V Ψ hL hΨ hs hp t
    have dU : Differentiable ℝ (Function.uncurry Ψ) := hΨ.differentiable (by norm_num)
    let U := Function.uncurry Ψ
    let Ut : ℝ × ℝ → ℂ := fun p => fderiv ℝ U p (0, 1)
    let Ux : ℝ × ℝ → ℂ := fun p => fderiv ℝ U p (1, 0)
    have hF : ContDiff ℝ 1 (fderiv ℝ U) := hΨ.fderiv_right (by norm_num)
    have cUx1 : ContDiff ℝ 1 Ux := hF.clm_apply contDiff_const
    have cUt : Continuous Ut := (hF.clm_apply contDiff_const).continuous
    have cU : Continuous U := hΨ.continuous
    have ht : ∀ x s, HasDerivAt (fun s => Ψ x s) (Ut (x, s)) s := fun x s =>
      HasFDerivAt.comp_hasDerivAt (f := fun s => (x, s)) s (dU (x, s)).hasFDerivAt ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
    have hx : ∀ x s, HasDerivAt (fun x => Ψ x s) (Ux (x, s)) x := fun x s =>
      HasFDerivAt.comp_hasDerivAt (f := fun x => (x, s)) x (dU (x, s)).hasFDerivAt ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))
    let F' : ℝ → ℝ → ℝ := fun s x => 2 * inner ℝ (U (x, s)) (Ut (x, s))
    have cF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) :=
      continuous_const.mul ((cU.comp continuous_swap).inner (cUt.comp continuous_swap))
    have cF : ∀ s, Continuous (fun x => ‖Ψ x s‖ ^ 2) := fun s =>
      ((cU.comp (continuous_id.prodMk continuous_const)).norm).pow 2
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_uIcc (a := 0) (b := L))).exists_bound_of_continuousOn
      cF'.continuousOn
    have main := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := 0) (b := L) (F := fun s x => ‖Ψ x s‖ ^ 2) (F' := F')
      (x₀ := t) (bound := fun _ => C) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
      (Filter.Eventually.of_forall fun s => (cF s).aestronglyMeasurable)
      ((cF t).intervalIntegrable _ _)
      (cF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x hx' s hs' =>
        hC (s, x) ⟨Metric.ball_subset_closedBall hs', Set.uIoc_subset_uIcc hx'⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ s _ => (ht x s).norm_sq)).2
    rw [main.deriv]
    let G : ℝ → ℝ := fun x => 2 * inner ℝ (Ψ x t) (Complex.I * Ux (x, t))
    have hG : ∀ x, HasDerivAt G (F' t x) x := by
      intro x
      have dUx : HasDerivAt (fun x => Ux (x, t)) (deriv (fun x => Ux (x, t)) x) x :=
        (((cUx1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) x).hasDerivAt
      have := (((hx x t).inner ℝ (dUx.const_mul Complex.I)).const_mul 2)
      refine this.congr_deriv ?_
      have e1 : (fun z => deriv (fun r => Ψ r t) z) = fun z => Ux (z, t) :=
        funext fun z => (hx z t).deriv
      have eq := hs x t
      rw [e1, (ht x t).deriv] at eq
      have eq2 : Ut (x, t) = Complex.I * deriv (fun x => Ux (x, t)) x
          - Complex.I * (((V x + ‖Ψ x t‖ ^ σ : ℝ)) : ℂ) * Ψ x t := by
        push_cast
        linear_combination (-Complex.I) * eq + (Ut (x,t)) * Complex.I_sq
      simp only [F']
      change 2 * _ = 2 * inner ℝ (Ψ x t) (Ut (x, t))
      rw [eq2]
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
      ((cF'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have e0 : Ux (L, t) = Ux (0, t) := by
      rw [← (hx L t).deriv, ← (hx 0 t).deriv]; exact (hp t).2
    simp only [G, e0, (hp t).1, sub_self]
  · intro θ a v x t
    have htanh : ∀ u : ℝ, HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
      intro u
      have hc := (Real.cosh_pos u).ne'
      have := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
      have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
      rw [e]
      refine this.congr_deriv ?_
      simp only []
      field_simp
    let r : ℝ := (Real.sqrt 2)⁻¹
    have hr : (r:ℂ)^2 = 1/2 := by
      have : r^2 = 1/2 := by simp [r, inv_pow]
      have := congrArg Complex.ofReal this
      simpa using this
    let E : ℝ → ℝ → ℂ := fun x t => Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ))
    let T : ℝ → ℝ → ℝ := fun x t => Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2)
    have Tx : ∀ x t, HasDerivAt (fun x => (T x t : ℂ)) ((1 - (T x t : ℂ)^2) * r) x := by
      intro x t
      have h := (((hasDerivAt_id x).sub_const a).sub_const (2*v*t)).div_const (Real.sqrt 2)
      have := ((htanh _).comp x h).ofReal_comp
      refine this.congr_deriv ?_
      simp [T, r]
    have Tt : HasDerivAt (fun t => (T x t : ℂ)) ((1 - (T x t : ℂ)^2) * (-(2*v) * r)) t := by
      have h := (((hasDerivAt_id t).const_mul (2*v)).const_sub (x - a)).div_const (Real.sqrt 2)
      have := ((htanh _).comp t h).ofReal_comp
      refine this.congr_deriv ?_
      simp [T, r, div_eq_mul_inv]
    have Ex : ∀ x t, HasDerivAt (fun x => E x t) (E x t * (Complex.I * v)) x := by
      intro x t
      have := ((((((hasDerivAt_id x).sub_const a).const_mul v).const_add θ).sub_const ((v^2+1)*t)).ofReal_comp.const_mul Complex.I).cexp
      simpa [E] using this
    have Et : HasDerivAt (fun t => E x t) (E x t * (Complex.I * (-((v:ℂ)^2+1)))) t := by
      have := ((((hasDerivAt_id t).const_mul (v^2+1)).const_sub (θ + v * (x - a))).ofReal_comp.const_mul Complex.I).cexp
      simpa [E] using this
    have e : ∀ x t, OMA.S_mo_433426.darkSoliton1D θ a v x t = E x t * (T x t : ℂ) := fun _ _ => rfl
    have dx : (fun z => deriv (fun r => OMA.S_mo_433426.darkSoliton1D θ a v r t) z)
        = fun z => E z t * (Complex.I * v) * (T z t : ℂ) + E z t * ((1 - (T z t : ℂ)^2) * r) :=
      funext fun z => ((Ex z t).mul (Tx z t)).deriv
    have dxx := ((((Ex x t).mul_const (Complex.I * v)).mul (Tx x t)).add
      ((Ex x t).mul ((((Tx x t).pow 2).const_sub 1).mul_const (r:ℂ))))
    have dt := Et.mul Tt
    have hn : ‖E x t‖ = 1 := by
      simp only [E]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hN : ((‖OMA.S_mo_433426.darkSoliton1D θ a v x t‖ ^ 2 : ℝ) : ℂ) = (T x t : ℂ)^2 := by
      rw [e, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast; rfl
    rw [hN, dx]
    rw [HasDerivAt.deriv (f := fun s => OMA.S_mo_433426.darkSoliton1D θ a v x s) dt]
    rw [HasDerivAt.deriv (f := fun z => E z t * (Complex.I * v) * (T z t : ℂ) + E z t * ((1 - (T z t : ℂ)^2) * r)) dxx, e]
    simp only [Pi.pow_apply]
    push_cast
    linear_combination (E x t * (T x t : ℂ) * (v:ℂ)^2 - E x t * (T x t:ℂ) * ((v:ℂ)^2+1)) * Complex.I_sq
      - (2 * E x t * (T x t : ℂ) * (1 - (T x t:ℂ)^2)) * hr
  · intro f
    have h1 : f 1 = 0 := by simp [f]
    have h2 : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
      rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
    rw [h1, h2]
    have : f (Complex.I * 1) = Complex.log (-1) := by
      simp [f, div_neg]
    rw [this, Complex.log_neg_one]
    simp [Real.pi_ne_zero]
  · intro V x0 x1 h
    refine ⟨fun _ => 1, fun c => one_ne_zero (congrFun c 0), fun c => h ?_⟩
    have := congrFun c x1
    simpa using this.symm
  · intro V R
    have e : R = !![0, -1; 1, 0] := rfl
    refine ⟨?_, ?_, fun c => ?_⟩
    · rw [e]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    · rw [e, Matrix.det_fin_two_of]
      norm_num
    · have := congrFun c ![1,0]
      simp [V, R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
