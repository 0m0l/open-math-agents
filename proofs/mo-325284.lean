import OMAStatements.S_mo_325284
import Mathlib

namespace OMA_H_S
open OMA.S_mo_325284 Filter

noncomputable def e (j : Fin 2) : Fin 2 → ℝ := Pi.single j 1

lemma upd (p : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) : Function.update p j s = p + (s - p j) • e j := by
  funext i
  by_cases h : i = j
  · subst h; simp [e]
  · simp [e, h]

lemma pd (h : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) (j : Fin 2) (hd : DifferentiableAt ℝ h p) :
    pDeriv2 j h p = fderiv ℝ h p (e j) := by
  unfold pDeriv2
  have h1 : HasDerivAt (fun s : ℝ => p + (s - p j) • e j) (e j) (p j) := by
    simpa using (((hasDerivAt_id (p j)).sub_const (p j)).smul_const (e j)).const_add p
  have h2 : HasFDerivAt h (fderiv ℝ h p) (p + (p j - p j) • e j) := by
    simpa using hd.hasFDerivAt
  have := h2.comp_hasDerivAt (p j) h1
  simp only [upd]
  exact this.deriv

lemma d1 (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (j : Fin 2) :
    ContDiff ℝ 1 (fun q => fderiv ℝ u q (e j)) :=
  (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

lemma pdf (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (j : Fin 2) :
    pDeriv2 j u = fun q => fderiv ℝ u q (e j) := by
  funext q
  exact pd u q j (hu.differentiable (by norm_num) q)

lemma symm (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (p : Fin 2 → ℝ) (i j : Fin 2) :
    pDeriv2 i (pDeriv2 j u) p = pDeriv2 j (pDeriv2 i u) p := by
  rw [pdf u hu, pdf u hu, pd _ _ _ ((d1 u hu j).differentiable (by norm_num) p),
    pd _ _ _ ((d1 u hu i).differentiable (by norm_num) p)]
  have hf : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  rw [fderiv_clm_apply hf (differentiableAt_const _), fderiv_clm_apply hf (differentiableAt_const _)]
  simpa using (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e i) (e j)

lemma pneg (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) (j : Fin 2) :
    pDeriv2 j (fun q => -f q) p = -pDeriv2 j f p := by
  unfold pDeriv2; exact deriv.neg

lemma harm (u v : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (h1 : ∀ q, pDeriv2 0 u q = pDeriv2 1 v q) (h2 : ∀ q, pDeriv2 1 u q = -pDeriv2 0 v q)
    (p : Fin 2 → ℝ) : lap2 u p = 0 ∧ lap2 v p = 0 := by
  have a : pDeriv2 0 u = pDeriv2 1 v := funext h1
  have b : pDeriv2 1 u = fun q => -pDeriv2 0 v q := funext h2
  have c : pDeriv2 0 v = fun q => -pDeriv2 1 u q := by funext q; rw [h2]; ring
  constructor
  · unfold lap2
    rw [a, b, pneg, symm v hv p 0 1]; ring
  · unfold lap2
    rw [c, ← a, pneg, symm u hu p 0 1]; ring

lemma pdAt (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (j : Fin 2) (q : Fin 2 → ℝ) :
    HasDerivAt (fun s => u (Function.update q j s)) (pDeriv2 j u q) (q j) := by
  have : DifferentiableAt ℝ (fun s => u (Function.update q j s)) (q j) := by
    simp only [upd]
    exact ((hu.differentiable (by norm_num)) _).comp _ (by fun_prop)
  exact this.hasDerivAt

lemma logd (u v : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (p : Fin 2 → ℝ)
    (hp : 0 < u p ^ 2 + v p ^ 2) (j : Fin 2) :
    pDeriv2 j (pDeriv2 j (fun q => Real.log (u q ^ 2 + v q ^ 2))) p =
      ((2 * (pDeriv2 j u p ^ 2 + u p * pDeriv2 j (pDeriv2 j u) p
        + pDeriv2 j v p ^ 2 + v p * pDeriv2 j (pDeriv2 j v) p)) * (u p ^ 2 + v p ^ 2)
        - (2 * (u p * pDeriv2 j u p + v p * pDeriv2 j v p)) ^ 2) / (u p ^ 2 + v p ^ 2) ^ 2 := by
  have up : ∀ q : Fin 2 → ℝ, Function.update q j (q j) = q := fun q => Function.update_eq_self _ _
  have hc : Continuous (fun q => u q ^ 2 + v q ^ 2) :=
    (hu.continuous.pow 2).add (hv.continuous.pow 2)
  have hline : Continuous (fun s => Function.update p j s) := continuous_const.update j continuous_id
  have hev : ∀ᶠ s in nhds (p j), 0 < u (Function.update p j s) ^ 2 + v (Function.update p j s) ^ 2 := by
    have := (hc.comp hline).tendsto (p j)
    simp only [Function.comp_def, up] at this
    exact this.eventually_const_lt hp
  have key : (fun s => pDeriv2 j (fun q => Real.log (u q ^ 2 + v q ^ 2)) (Function.update p j s))
      =ᶠ[nhds (p j)] fun s => (2 * (u (Function.update p j s) * pDeriv2 j u (Function.update p j s)
          + v (Function.update p j s) * pDeriv2 j v (Function.update p j s)))
          / (u (Function.update p j s) ^ 2 + v (Function.update p j s) ^ 2) := by
    filter_upwards [hev] with s hs
    have A := pdAt u hu j (Function.update p j s)
    have B := pdAt v hv j (Function.update p j s)
    have C := ((A.pow 2).add (B.pow 2)).log (by
      simp only [Pi.add_apply, Pi.pow_apply, up]; exact hs.ne')
    simp only [Pi.add_apply, Pi.pow_apply, up] at C
    unfold pDeriv2 at C ⊢
    rw [C.deriv]
    simp
    ring
  have du : ∀ w : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 w →
      HasDerivAt (fun s => pDeriv2 j w (Function.update p j s)) (pDeriv2 j (pDeriv2 j w) p) (p j) := by
    intro w hw
    have : DifferentiableAt ℝ (fun s => pDeriv2 j w (Function.update p j s)) (p j) := by
      rw [pdf w hw]
      simp only [upd]
      exact ((d1 w hw j).differentiable (by norm_num) _).comp _ (by fun_prop)
    exact this.hasDerivAt
  have A := pdAt u hu j p
  have B := pdAt v hv j p
  have N := ((A.mul (du u hu)).add (B.mul (du v hv))).const_mul 2
  have D := (A.pow 2).add (B.pow 2)
  have Q := N.div D (by simp only [Pi.add_apply, Pi.pow_apply, up]; exact hp.ne')
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, up] at Q
  refine ((Q.congr_of_eventuallyEq key).deriv).trans ?_
  simp
  ring

lemma loglap (u v : (Fin 2 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (h1 : ∀ q, pDeriv2 0 u q = pDeriv2 1 v q) (h2 : ∀ q, pDeriv2 1 u q = -pDeriv2 0 v q)
    (p : Fin 2 → ℝ) (hp : 0 < u p ^ 2 + v p ^ 2) :
    lap2 (fun q => Real.log (u q ^ 2 + v q ^ 2)) p = 0 := by
  obtain ⟨a, b⟩ := harm u v hu hv h1 h2 p
  unfold lap2 at a b ⊢
  rw [logd u v hu hv p hp, logd u v hu hv p hp, ← add_div, div_eq_zero_iff]
  left
  have a' := eq_neg_of_add_eq_zero_right a
  have b' := eq_neg_of_add_eq_zero_right b
  rw [a', b', h2 p, h1 p]
  ring

lemma T (a : ℝ) (ha : 0 < a) : Tendsto (fun δ : ℝ => δ ^ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma I (a ε : ℝ) (hε : 0 < ε) (ha : a ≠ -1) :
    ∫ r in ε..1, r ^ a = (1 - ε ^ (a + 1)) / (a + 1) := by
  rw [integral_rpow (Or.inr ⟨ha, Set.notMem_uIcc_of_lt hε one_pos⟩), Real.one_rpow]

lemma conv (a : ℝ) (ha : -1 < a) :
    Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (a + 1))) := by
  have h := ((T (a+1) (by linarith)).const_sub 1).div_const (a+1)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (I a δ hδ (by linarith)).symm

lemma dlog : Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ (-1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [Real.rpow_neg_one, Function.comp]
  rw [integral_inv_of_pos hδ one_pos, one_div, Real.log_inv]

lemma dpow (a : ℝ) (ha : a < -1) :
    Tendsto (fun δ : ℝ => ∫ r in δ..1, r ^ a) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h := tendsto_rpow_neg_nhdsGT_zero (y := a+1) (by linarith)
  have h2 := (tendsto_atTop_add_const_right _ (-1) h).atTop_div_const (r := -(a+1)) (by linarith)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [I a δ hδ (by linarith), div_neg, ← neg_div]
  ring

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_325284.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v p hu hv h1 h2 hp
    obtain ⟨a, b⟩ := harm u v hu hv h1 h2 p
    have c := loglap u v hu hv h1 h2 p hp
    exact ⟨a, b, c, by unfold OMA.S_mo_325284.gaussCurvConf; rw [c, mul_zero]⟩
  · intro ρ gx gy lam E0 ω k t θ
    refine ⟨fun h => ⟨by field_simp, by positivity⟩, fun hE h => ?_, ?_, by positivity⟩
    · have : 0 ≤ lam * E0 := by rw [h]; positivity
      exact nonneg_of_mul_nonneg_left this hE
    · have s1 : ∀ x, HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * x) * ω) x := fun x => by
        simpa using ((hasDerivAt_id x).const_mul ω).sin
      have s2 : ∀ x, HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * x) * ω) x := fun x => by
        simpa using ((hasDerivAt_id x).const_mul ω).cos
      have c1 : ∀ x, HasDerivAt (fun s => Real.cos (k * s)) (-Real.sin (k * x) * k) x := fun x => by
        simpa using ((hasDerivAt_id x).const_mul k).cos
      have c2 : ∀ x, HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k * x) * k) x := fun x => by
        simpa using ((hasDerivAt_id x).const_mul k).sin
      have A : deriv (fun s => Real.sin (ω * s) * Real.cos (k * θ))
          = fun x => Real.cos (ω * x) * ω * Real.cos (k * θ) :=
        funext fun x => ((s1 x).mul_const _).deriv
      have B : deriv (fun a => Real.sin (ω * t) * Real.cos (k * a))
          = fun x => Real.sin (ω * t) * (-Real.sin (k * x) * k) :=
        funext fun x => ((c1 x).const_mul _).deriv
      have C := (((s2 t).mul_const ω).mul_const (Real.cos (k * θ))).deriv
      have D := ((((c2 θ).neg).mul_const k).const_mul (Real.sin (ω * t))).deriv
      simp only [Pi.neg_apply] at D
      simp only [A, B]
      rw [C, D]
      ring
  · intro m ε
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · have : (0:ℝ) ≤ m := by exact_mod_cast hm
      exact ⟨fun h _ => I _ _ h (by linarith), conv _ (by linarith)⟩
    · subst hm
      simp only [Int.cast_neg, Int.cast_one]
      refine ⟨fun h _ => ?_, dlog⟩
      simp only [Real.rpow_neg_one]
      rw [integral_inv_of_pos h one_pos, one_div, Real.log_inv]
    · have : (m:ℝ) ≤ -2 := by exact_mod_cast hm
      refine ⟨fun h _ => ?_, dpow _ (by linarith)⟩
      rw [I _ _ h (by linarith), show -(m:ℝ) - 1 = -((m:ℝ)+1) by ring, div_neg, ← neg_div, neg_sub]
    · have : (0:ℝ) ≤ m := by exact_mod_cast hm
      have h := conv (2 * (m:ℝ) + 1) (by linarith)
      rwa [show 2 * (m:ℝ) + 1 + 1 = 2 * (m:ℝ) + 2 by ring] at h
    · have : (m:ℝ) ≤ -1 := by exact_mod_cast hm
      rcases eq_or_lt_of_le hm with h | h
      · subst h
        norm_num only [Int.cast_neg, Int.cast_one]
        exact dlog
      · have : (m:ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
        exact dpow _ (by linarith)
