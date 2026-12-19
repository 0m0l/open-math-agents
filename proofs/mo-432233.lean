import OMAStatements.S_mo_432233

open OMA.S_mo_432233
open MeasureTheory Set Function
open scoped ContDiff

private theorem sliceC {E : Type*} [TopologicalSpace E] {f : ℝ × E → ℝ}
    (h : HasCompactSupport f) (x : E) : HasCompactSupport (fun t => f (t,x)) := by
  apply HasCompactSupport.intro (h.image continuous_fst)
  intro t ht
  by_contra hn
  exact ht ⟨(t,x), subset_tsupport f hn, rfl⟩

private theorem plusSign (n : ℕ) (b : Space n → Space n) (X : ℝ → Space n → Space n)
    (hb : Continuous b) (hX : IsFlow b X) : weakSign 1 b X := by
  rcases hX with ⟨hc,h0,hs,hd⟩
  intro φ hφ
  rcases hφ with ⟨hf,hk,_⟩
  let Y : ℝ × Space n → ℝ × Space n := fun p => (p.1,X p.1 p.2)
  let Z : ℝ × Space n → ℝ × Space n := fun p => (p.1,X (-p.1) p.2)
  have hY : Continuous Y := continuous_fst.prodMk hc
  have hZ : Continuous Z := continuous_fst.prodMk (hc.comp (continuous_fst.neg.prodMk continuous_snd))
  have hZY (p : ℝ × Space n) : Z (Y p) = p := by
    simp [Z,Y,← hs, h0]
  let D : ℝ × Space n → ℝ := fun p => fderiv ℝ φ p (1,b p.2)
  have hD : Continuous D := (hf.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk (continuous_const.prodMk (hb.comp continuous_snd)))
  have hK (g : ℝ × Space n → ℝ) (hg : ∀ p, p ∉ tsupport φ → g p = 0) :
      HasCompactSupport (g ∘ Y) := by
    apply HasCompactSupport.intro (hk.image hZ)
    intro p hp
    apply hg
    intro hm
    exact hp ⟨Y p,hm,hZY p⟩
  have hDC : HasCompactSupport (D ∘ Y) := hK D (fun p hp => by
    change fderiv ℝ φ p (1,b p.2) = 0
    rw [fderiv_of_notMem_tsupport ℝ hp]
    rfl)
  have hFC : HasCompactSupport (φ ∘ Y) := hK φ (fun p hp => by
    by_contra hh
    exact hp (subset_tsupport φ hh))
  have hEq (t : ℝ) (x : Space n) :
      timeTest φ t x + 1 * transportTest b φ t x = D (t,x) := by
    simp only [timeTest,transportTest,one_mul,D, ← map_add]
    congr 1
    simp
  simp_rw [hEq]
  have hm (t : ℝ) : (∫ x, D (t,x) ∂Measure.map (X t) volume) =
      ∫ x, (D ∘ Y) (t,x) := by
    exact integral_map (hc.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
      ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  simp_rw [hm]
  rw [integral_integral_swap (f := fun t x => (D ∘ Y) (t,x))
    ((hD.comp hY).integrable_of_hasCompactSupport hDC)]
  rw [← integral_zero (α := Space n) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => (φ ∘ Y) (t,x))
  · intro t
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hd t x))
  · exact ((hD.comp hY).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (sliceC hDC x)
  · exact ((hf.continuous.comp hY).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (sliceC hFC x)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_432233.main := by
  constructor
  · intro n b X ⟨K,hK⟩ hX
    exact plusSign n b X hK.continuous hX
  · let A : ContDiffBump (2 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
    let B : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
    let φ : ℝ × ℝ → ℝ := fun p => A p.1 * B p.2
    refine ⟨id,fun t x => Real.exp t * x,LipschitzWith.id,?_,?_⟩
    · refine ⟨by fun_prop,by simp,?_,?_⟩
      · intro s t x
        change Real.exp (s+t) * x = Real.exp s * (Real.exp t * x)
        rw [Real.exp_add,mul_assoc]
      · intro t x
        exact (Real.hasDerivAt_exp t).mul_const x
    · intro h
      have hAc : ContDiff ℝ ∞ A := A.contDiff
      have hBc : ContDiff ℝ ∞ B := B.contDiff
      have hk : HasCompactSupport φ := by
        apply HasCompactSupport.intro (A.hasCompactSupport.prod B.hasCompactSupport)
        intro p hp
        by_contra hn
        exact hp ⟨subset_tsupport _ (fun hh => hn (by simp [φ,hh])),
          subset_tsupport _ (fun hh => hn (by simp [φ,hh]))⟩
      have htest : IsTest φ := by
        refine ⟨(hAc.comp contDiff_fst).mul (hBc.comp contDiff_snd), hk,?_⟩
        refine Set.Subset.trans (b := Prod.fst ⁻¹' Ici (1 : ℝ)) ?_ (fun p hp => by
          change 0 < p.1
          change 1 ≤ p.1 at hp
          linarith)
        apply closure_minimal _ (isClosed_Ici.preimage continuous_fst)
        intro p hp
        have ha : p.1 ∈ Function.support A := by
          intro hh
          exact hp (by simp [φ,hh])
        rw [A.support_eq,Metric.mem_ball,Real.dist_eq] at ha
        simp only [mem_preimage, mem_Ici]
        change 1 ≤ p.1
        have := (abs_lt.mp ha).1
        change -1 < p.1 - 2 at this
        linarith
      have ht := h φ htest
      have hder (t x : ℝ) : ∀ v : ℝ × ℝ, fderiv ℝ φ (t,x) v =
          A t * (deriv B x * v.2) + B x * (deriv A t * v.1) := by
        intro v
        have ha0 : HasDerivAt (A : ℝ → ℝ) (deriv A t) ((t,x).1) := (hAc.differentiable (by simp) t).hasDerivAt
        have hb0 : HasDerivAt (B : ℝ → ℝ) (deriv B x) ((t,x).2) := (hBc.differentiable (by simp) x).hasDerivAt
        have ha := ha0.hasFDerivAt.comp (t,x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x)))
        have hb := hb0.hasFDerivAt.comp (t,x) (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,x)))
        change fderiv ℝ ((A : ℝ → ℝ) ∘ Prod.fst * (B : ℝ → ℝ) ∘ Prod.snd) (t,x) v = _
        rw [(ha.mul hb).fderiv]
        simp [mul_comm]
      have hBi : Integrable (B : ℝ → ℝ) := hBc.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
      have hBd := (hBc.continuous_fderiv_apply (by simp))
      have hBdc : Continuous (deriv (B : ℝ → ℝ)) := hBc.continuous_deriv (by simp)
      have hBdi : Integrable (fun x => deriv B x * x) :=
        (hBdc.mul continuous_id).integrable_of_hasCompactSupport B.hasCompactSupport.deriv.mul_right
      have hBzero : (∫ x, deriv B x * x + B x) = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => B x * x)
          (fun x => by simpa using ((hBc.differentiable (by simp) x).hasDerivAt.fun_mul (hasDerivAt_id x)))
          (hBdi.add hBi)
          ((hBc.continuous.mul continuous_id).integrable_of_hasCompactSupport B.hasCompactSupport.mul_right)
      rw [integral_add hBdi hBi] at hBzero
      have hBpos : 0 < ∫ x, B x := hBc.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        B.hasCompactSupport B.nonneg' (B.pos_of_mem_ball (Metric.mem_ball_self B.rOut_pos)).ne'
      have heq (t : ℝ) : (∫ x, timeTest φ t x + -1 * transportTest id φ t x
          ∂Measure.map (fun x => Real.exp t * x) volume) =
          Real.exp (-t) * ((deriv A t + A t) * ∫ x, B x) := by
        unfold timeTest transportTest
        simp_rw [hder]
        have hpoint (x : ℝ) : A t * (deriv B x * (0 : ℝ)) + B x * (deriv A t * 1) +
            -1 * (A t * (deriv B x * id x) + B x * (deriv A t * 0)) =
            deriv A t * B x - A t * (deriv B x * x) := by simp; ring
        simp_rw [hpoint]
        have hgc : Continuous (fun x => deriv A t * B x - A t * (deriv B x * x)) :=
          (continuous_const.mul hBc.continuous).sub (continuous_const.mul (hBdc.mul continuous_id))
        rw [integral_map (by fun_prop) hgc.aestronglyMeasurable,
          Measure.integral_comp_mul_left (fun x => deriv A t * B x - A t * (deriv B x * x)),
          abs_of_pos (inv_pos.mpr (Real.exp_pos t)), ← Real.exp_neg, smul_eq_mul,
          integral_sub (hBi.const_mul _) (hBdi.const_mul _), integral_const_mul, integral_const_mul]
        congr 1
        have hbEq : (∫ x, deriv B x * x) = -(∫ x, B x) := by linarith
        rw [hbEq]
        ring
      simp_rw [heq] at ht
      have hAdc : Continuous (deriv (A : ℝ → ℝ)) := hAc.continuous_deriv (by simp)
      have hAi : Integrable (fun t => Real.exp (-t) * A t) :=
        (by fun_prop : Continuous (fun t => Real.exp (-t) * A t)).integrable_of_hasCompactSupport A.hasCompactSupport.mul_left
      have hAdi : Integrable (fun t => Real.exp (-t) * deriv A t) :=
        (by fun_prop : Continuous (fun t => Real.exp (-t) * deriv A t)).integrable_of_hasCompactSupport A.hasCompactSupport.deriv.mul_left
      have hAz : (∫ t, Real.exp (-t) * deriv A t - Real.exp (-t) * A t) = 0 := by
        apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => Real.exp (-t) * A t) _ (hAdi.sub hAi) hAi
        intro t
        have hh := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).fun_mul
          ((hAc.differentiable (by simp) t).hasDerivAt)
        change HasDerivAt (fun r => Real.exp (-r) * A r) (Real.exp (-t) * deriv A t - Real.exp (-t) * A t) t
        rw [sub_eq_add_neg, add_comm]
        simpa only [Function.comp_apply, mul_neg, mul_one, neg_mul] using hh
      have hAp : 0 < ∫ t, Real.exp (-t) * A t :=
        (by fun_prop : Continuous (fun t => Real.exp (-t) * A t)).integral_pos_of_hasCompactSupport_nonneg_nonzero
          A.hasCompactSupport.mul_left (fun t => mul_nonneg (Real.exp_pos _).le A.nonneg)
          (mul_ne_zero (Real.exp_pos _).ne' (A.pos_of_mem_ball (Metric.mem_ball_self A.rOut_pos)).ne')
      have hAz' : (∫ t, Real.exp (-t) * deriv A t) - ∫ t, Real.exp (-t) * A t = 0 := by
        rw [← integral_sub hAdi hAi]
        exact hAz
      simp_rw [← mul_assoc, mul_add] at ht
      rw [integral_mul_const, integral_add hAdi hAi] at ht
      have hsum : 0 < (∫ t, Real.exp (-t) * deriv A t) + ∫ t, Real.exp (-t) * A t := by linarith
      exact (mul_pos hsum hBpos).ne' ht
