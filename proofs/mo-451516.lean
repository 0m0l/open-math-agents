import OMAStatements.S_mo_451516
import Mathlib

/-!
The real-part energy calculation adapts the complex-vector norm argument
from the local proof of MathOverflow 243197. The rotating carrier calculation
adapts the exponential derivative from the local proof of MathOverflow 236354.
The determinant, finite Fourier residual and population-transfer results
are proved here for the time-dependent system.
-/

noncomputable section
namespace QuantumRotation
open OMA.S_mo_451516 MeasureTheory Filter Matrix
open scoped Topology BigOperators InnerProductSpace
variable {n k m : ℕ}

section EnergyCalculation

local instance : InnerProductSpace ℝ (Space n) := InnerProductSpace.rclikeToReal ℂ (Space n)

private lemma skew (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (x : Space n) :
    inner ℝ x (field H x) = 0 := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).im_inner_self_apply x
  rw [real_inner_eq_re_inner ℂ, field, inner_smul_right]
  simpa [Complex.mul_re] using h

theorem normConstant (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u : ℝ → Space n) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t) (t : ℝ) :
    ‖u t‖ = ‖u 0‖ := by
  have h (s : ℝ) : HasDerivAt (fun z => ‖u z‖^2) 0 s := by
    simpa [skew _ (hH s)] using (hu s).norm_sq
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  nlinarith [norm_nonneg (u t), norm_nonneg (u 0)]

theorem residualBound (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u v r : ℝ → Space n) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t)
    (hv : ∀ t, HasDerivAt v (field (H t) (v t) + r t) t)
    {ε T : ℝ} (hT : 0 ≤ T) (hr : ∀ s ∈ Set.Icc 0 T, ‖r s‖ ≤ ε) :
    ‖v T-u T‖ ≤ ‖v 0-u 0‖ + T*ε := by
  let e (s : ℝ) := v s-u s
  have de (s : ℝ) : HasDerivAt e (field (H s) (e s)+r s) s := by
    refine ((hv s).sub (hu s)).congr_deriv ?_
    simp [e,field,smul_sub]; abel
  have ds (s : ℝ) : HasDerivAt (fun z => ‖e z‖^2) (2*inner ℝ (e s) (r s)) s := by
    simpa [inner_add_right,skew _ (hH s)] using (de s).norm_sq
  have bound (δ : ℝ) (hd : 0 < δ) :
      ‖e T‖ ≤ ‖e 0‖ + δ + T*ε := by
    let g (s : ℝ) := Real.sqrt (‖e s‖^2+δ^2)
    have pos (s : ℝ) : 0 < ‖e s‖^2+δ^2 := by positivity
    have dg (s : ℝ) : HasDerivAt g ((2*inner ℝ (e s) (r s))/(2*g s)) s := by
      simpa [g] using ((ds s).add_const (δ^2)).sqrt (pos s).ne'
    have gpos (s : ℝ) : 0 < g s := Real.sqrt_pos.mpr (pos s)
    have gle (s : ℝ) : ‖e s‖ ≤ g s := by
      have hh := Real.sq_sqrt (pos s).le
      change ‖e s‖ ≤ Real.sqrt _
      nlinarith [sq_nonneg δ,Real.sqrt_nonneg (‖e s‖^2+δ^2),norm_nonneg (e s)]
    have gzero : g 0 ≤ ‖e 0‖+δ := by
      have hh := Real.sq_sqrt (pos 0).le
      dsimp [g]
      nlinarith [mul_nonneg (norm_nonneg (e 0)) hd.le,Real.sqrt_nonneg (‖e 0‖^2+δ^2),norm_nonneg (e 0)]
    have absd (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
        ‖(2*inner ℝ (e s) (r s))/(2*g s)‖ ≤ ε := by
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (mul_pos (by norm_num) (gpos s)), div_le_iff₀ (mul_pos (by norm_num) (gpos s))]
      have p := (abs_real_inner_le_norm (e s) (r s)).trans
        (mul_le_mul (gle s) (hr s hs) (norm_nonneg _) (gpos s).le)
      linarith
    have lip := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (dg s).hasDerivWithinAt) absd (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
    simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hT] at lip
    have := le_abs_self (g T-g 0)
    nlinarith [gle T]
  by_contra! h
  have hp : 0 < (‖e T‖-(‖e 0‖+T*ε))/2 := by dsimp [e]; linarith
  have hh := bound _ hp
  dsimp [e] at hh
  linarith

end EnergyCalculation

private lemma derivativeDetRows (U : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => U s i j) (V i j) t) :
    HasDerivAt (fun s => (U s).det) (∑ i, ((U t).updateRow i (V i)).det) t := by
  classical
  have formula (M : Matrix (Fin n) (Fin n) ℂ) :
      M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ j, M j (σ j) := by
    rw [← Matrix.det_transpose M, Matrix.det_apply']; rfl
  simp_rw [formula]
  have hprod (σ : Equiv.Perm (Fin n)) := HasDerivAt.fun_finsetProd (u:=Finset.univ)
    (fun i _ => h i (σ i))
  refine (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun σ _ => (hprod σ).const_mul (Equiv.Perm.sign σ : ℂ))).congr_deriv ?_
  simp only [smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Matrix.updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

theorem determinantLaw (U A : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => U s i j) ((A t * U t) i j) t) :
    HasDerivAt (fun s => (U s).det) ((A t).trace * (U t).det) t := by
  refine (derivativeDetRows U (A t * U t) t h).congr_deriv ?_
  rw [Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have row : (A t * U t) i = ∑ j, A t i j • U t j := by
    ext k
    simp [Matrix.mul_apply,Finset.sum_apply]
  rw [row, Matrix.det_updateRow_sum]
  rfl

theorem angleDerivative (h : ℝ → ℝ) (hc : Continuous h) (t : ℝ) :
    HasDerivAt (angle h) (-h t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg

private theorem phaseDeriv (p : ℝ → ℝ) {v t : ℝ} (hd : HasDerivAt p v t) :
    HasDerivAt (fun s => Complex.exp (Complex.I*(p s : ℂ)))
      (Complex.exp (Complex.I*(p t : ℂ))*(Complex.I*(v : ℂ))) t := by
  apply HasDerivAt.cexp
  apply HasDerivAt.const_mul
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd : _)

theorem determinantPhase (H U : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ t i j, HasDerivAt (fun s => U s i j) (((-Complex.I) • H t * U t) i j) t)
    (hH : ∀ t, (H t).IsHermitian) (hc : Continuous (fun t => (H t).trace.re))
    (h0 : U 0 = 1) (t : ℝ) :
    (U t).det = Complex.exp (Complex.I * (angle (fun s => (H s).trace.re) t : ℂ)) := by
  let h (s : ℝ) := (H s).trace.re
  have realTrace (s : ℝ) : (h s : ℂ) = (H s).trace := by
    have hs := Matrix.trace_conjTranspose (H s)
    rw [(hH s).eq] at hs
    apply Complex.ext
    · rfl
    · have hIm := congrArg Complex.im hs
      simp only [Complex.ofReal_im,Complex.star_def,Complex.conj_im] at *
      linarith
  let p := angle h
  have inv (s : ℝ) := phaseDeriv (fun z => -p z) ((angleDerivative h hc s).neg)
  have ddet (s : ℝ) := determinantLaw U (fun z => -Complex.I • H z) s (hu s)
  let f (s : ℝ) := (U s).det * Complex.exp (Complex.I*((-p s : ℝ) : ℂ))
  have df (s : ℝ) : HasDerivAt f 0 s := by
    refine ((ddet s).mul (inv s)).congr_deriv ?_
    simp only [Matrix.trace_smul, smul_eq_mul, neg_neg,realTrace]
    ring
  have same := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt) (fun s => (df s).deriv) t 0
  have heq : (U t).det * Complex.exp (-(Complex.I * (p t : ℂ))) = 1 := by
    simpa [f,p,angle, h0] using same
  rw [Complex.exp_neg] at heq
  exact eq_of_div_eq_one (by simpa [div_eq_mul_inv] using heq)

theorem trigPrimitive {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (hw : ∀ j, w j ≠ 0) (t : ℝ) :
    angle (trigTrace a b w φ) t = -primitive a b w φ t := by
  have h (s : ℝ) : HasDerivAt (primitive a b w φ) (trigTrace a b w φ s) s := by
    unfold primitive trigTrace
    apply HasDerivAt.add
    · simpa using (hasDerivAt_id s).const_mul a
    · apply HasDerivAt.fun_sum
      intro j _
      refine (((((hasDerivAt_id s).const_mul (w j)).add_const (φ j)).sin.sub_const _).const_mul _).congr_deriv ?_
      dsimp
      field_simp [hw j]
  have hc : Continuous (trigTrace a b w φ) := by unfold trigTrace; fun_prop
  have zero (s : ℝ) : HasDerivAt (fun z => angle (trigTrace a b w φ) z + primitive a b w φ z) 0 s := by
    exact ((angleDerivative _ hc s).add (h s)).congr_deriv (by ring)
  have hh := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt) (fun s => (zero s).deriv) t 0
  simp [angle,primitive] at hh ⊢
  linarith

theorem trigError {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (hw : ∀ j, w j ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    |angle (trigTrace a b w φ) t / t + a| ≤ (2*∑ j, |b j/w j|)/t := by
  rw [trigPrimitive _ _ _ _ hw]
  unfold primitive
  rw [show -(a*t+∑ j, b j/w j*(Real.sin (w j*t+φ j)-Real.sin (φ j)))/t+a =
    -(∑ j, b j/w j*(Real.sin (w j*t+φ j)-Real.sin (φ j)))/t by field_simp; ring,
    abs_div, abs_neg, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (w i*t+φ i),Real.abs_sin_le_one (φ i)])

theorem carrierDeriv (w t : ℝ) :
    HasDerivAt (carrier w) (carrier w t*(Complex.I*(w:ℂ))) t := by
  apply HasDerivAt.cexp
  simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (Complex.I*(w:ℂ))

theorem carrierNorm (w t : ℝ) : ‖carrier w t‖=1 := by
  rw [carrier, Complex.norm_exp]
  simp [Complex.mul_re]

theorem shiftCarrier (u v t : ℝ) : carrier u t*carrier v t = carrier (u+v) t := by
  rw [carrier,carrier,← Complex.exp_add,carrier]; push_cast; ring_nf

private lemma cosDerivC (a t : ℝ) : HasDerivAt (fun s => (Real.cos (a*s):ℂ)) ((-Real.sin (a*t)*a:ℝ):ℂ) t := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos (a*s)) (-Real.sin (a*t)*a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).cos
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hc

private lemma sinDerivC (a t : ℝ) : HasDerivAt (fun s => (Real.sin (a*s):ℂ)) ((Real.cos (a*t)*a:ℝ):ℂ) t := by
  have hc : HasDerivAt (fun s : ℝ => Real.sin (a*s)) (Real.cos (a*t)*a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).sin
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hc

private theorem rotatingEvolution (δ g t : ℝ) (hg : g ≠ 0) :
    HasDerivAt (firstAmp δ g) (-Complex.I*((δ:ℂ)*firstAmp δ g t+(g:ℂ)*secondAmp δ g t)) t ∧
    HasDerivAt (secondAmp δ g) (-Complex.I*((g:ℂ)*firstAmp δ g t-(δ:ℂ)*secondAmp δ g t)) t := by
  let L := rfreq δ g
  have hL : 0 < L := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hg,sq_nonneg δ])
  have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLsq : (L:ℂ)^2=(δ:ℂ)^2+(g:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ δ^2+g^2)
  constructor
  · refine ((cosDerivC L t).sub ((sinDerivC L t).const_mul (Complex.I*(δ/L:ℝ)))).congr_deriv ?_
    unfold firstAmp secondAmp
    change _ = -Complex.I*((δ:ℂ)*((Real.cos (L*t):ℂ)-Complex.I*(δ/L:ℝ)*(Real.sin (L*t):ℂ))+
      g*(-Complex.I*(g/L:ℝ)*(Real.sin (L*t):ℂ)))
    push_cast
    field_simp [hL']
    ring_nf
    simp only [Complex.I_sq,hLsq]
    ring
  · refine ((sinDerivC L t).const_mul (-Complex.I*(g/L:ℝ))).congr_deriv ?_
    unfold firstAmp secondAmp
    change _ = -Complex.I*((g:ℂ)*((Real.cos (L*t):ℂ)-Complex.I*(δ/L:ℝ)*(Real.sin (L*t):ℂ))-
      δ*(-Complex.I*(g/L:ℝ)*(Real.sin (L*t):ℂ)))
    push_cast
    field_simp [hL']
    ring

theorem labEvolution (δ g ω t : ℝ) (hg : g ≠ 0) :
    HasDerivAt (labA δ g ω)
      (-Complex.I*(((δ+ω/2:ℝ):ℂ)*labA δ g ω t + g*carrier (-ω) t*labB δ g ω t)) t ∧
    HasDerivAt (labB δ g ω)
      (-Complex.I*(g*carrier ω t*labA δ g ω t - ((δ+ω/2:ℝ):ℂ)*labB δ g ω t)) t := by
  obtain ⟨da,db⟩ := rotatingEvolution δ g t hg
  have e₁ : carrier (-ω) t*carrier (ω/2) t = carrier (-ω/2) t := by
    rw [shiftCarrier]; congr 2; ring
  have e₂ : carrier ω t*carrier (-ω/2) t = carrier (ω/2) t := by
    rw [shiftCarrier]; congr 2; ring
  constructor
  · refine ((carrierDeriv (-ω/2) t).mul da).congr_deriv ?_
    unfold labA labB
    push_cast
    linear_combination Complex.I*(g:ℂ)*secondAmp δ g t*e₁
  · refine ((carrierDeriv (ω/2) t).mul db).congr_deriv ?_
    unfold labA labB
    push_cast
    linear_combination Complex.I*(g:ℂ)*firstAmp δ g t*e₂

theorem labInitial (δ g ω : ℝ) : labA δ g ω 0 = 1 ∧ labB δ g ω 0 = 0 := by
  simp [labA,labB,carrier,firstAmp,secondAmp]

theorem halfTransfer (δ g ω : ℝ) (hg : g≠0) :
    (∃ t : ℝ, 0 ≤ t ∧ 1/2 ≤ ‖labB δ g ω t‖^2) ↔ |δ|≤|g| := by
  let L := rfreq δ g
  have hL : 0<L := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hg,sq_nonneg δ])
  have hsq : L^2=δ^2+g^2 := Real.sq_sqrt (by positivity)
  have prob (t : ℝ) : ‖labB δ g ω t‖^2 = (g^2/L^2)*(Real.sin (L*t))^2 := by
    simp only [labB,secondAmp,norm_mul,carrierNorm,one_mul,norm_neg,Complex.norm_I,Complex.norm_real, Real.norm_eq_abs,mul_pow,div_pow,sq_abs, L, Real.norm_eq_abs]
  constructor
  · rintro ⟨t,_,ht⟩
    rw [prob] at ht
    have hh := Real.sin_sq_le_one (L*t)
    have hc : 1/2 ≤ g^2/L^2 := ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤g^2/L^2 by positivity)])
    rw [le_div_iff₀ (sq_pos_of_pos hL)] at hc
    nlinarith [sq_abs δ,sq_abs g,abs_nonneg δ,abs_nonneg g]
  · intro h
    refine ⟨(Real.pi/2)/L,by positivity,?_⟩
    rw [prob,show L*((Real.pi/2)/L)=Real.pi/2 by field_simp, Real.sin_pi_div_two]
    have h2 := sq_le_sq' (by linarith [abs_nonneg δ,abs_nonneg g] : -|g| ≤ |δ|) h
    simp only [one_pow,mul_one,sq_abs] at *
    rw [le_div_iff₀ (sq_pos_of_pos hL)]
    linarith

theorem distanceConstant (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u v : ℝ → Space n) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t)
    (hv : ∀ t, HasDerivAt v (field (H t) (v t)) t) (t : ℝ) :
    ‖v t-u t‖=‖v 0-u 0‖ := by
  apply normConstant H hH (fun s => v s-u s)
  intro s
  refine ((hv s).sub (hu s)).congr_deriv ?_
  simp [field,smul_sub]

theorem growthRate (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u : ℝ → Space n) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t) (h0 : u 0 ≠ 0) :
    Tendsto (fun t => Real.log (‖u t‖/‖u 0‖)/t) atTop (𝓝 0) := by
  simpa [normConstant H hH u hu, norm_ne_zero_iff.mpr h0] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))

theorem trialEstimate (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u q q' : ℝ → Space n) (freq : ℝ) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) {ε T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ s ∈ Set.Icc 0 T, ‖defect H freq q q' s‖ ≤ ε) :
    ‖trial freq q T-u T‖ ≤ ‖q 0-u 0‖ + T*ε := by
  let r (s : ℝ) := carrier (-freq) s • defect H freq q q' s
  have dv (s : ℝ) : HasDerivAt (trial freq q) (field (H s) (trial freq q s)+r s) s := by
    refine ((carrierDeriv (-freq) s).smul (hq s)).congr_deriv ?_
    dsimp [field,trial,r,defect]
    simp only [map_smul,smul_add,smul_sub,smul_smul,Complex.ofReal_neg,mul_neg,neg_mul]
    rw [mul_comm Complex.I (carrier (-freq) s)]
    abel
  have rr (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ‖r s‖ ≤ ε := by
    simpa [r,norm_smul,carrierNorm] using hr s hs
  simpa [trial,carrier] using residualBound H hH u (trial freq q) r hu dv hT rr

theorem trigRate {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (hw : ∀ j, w j ≠ 0) :
    Tendsto (fun t => angle (trigTrace a b w φ) t/t) atTop (𝓝 (-a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa [Real.norm_eq_abs] using trigError a b w φ hw t ht
  · exact tendsto_const_nhds.div_atTop tendsto_id

private lemma gather (K : Finset ℝ) (w : Fin k → ℝ) (v : Fin k → Space n)
    (hw : ∀ j, w j ∈ K) (t : ℝ) :
    (∑ z ∈ K, carrier z t • (∑ j, if z=w j then v j else 0)) = modeSum w v t := by
  classical
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_ite, hw j]

private lemma modeDeriv (w : Fin k → ℝ) (v : Fin k → Space n) (t : ℝ) :
    HasDerivAt (modeSum w v)
      (modeSum w (fun j => (Complex.I*(w j:ℂ)) • v j) t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  simpa [smul_smul] using (carrierDeriv (w j) t).smul_const (v j)

private lemma harmonicIdentity (H : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (freq : ℝ) (w : Fin k → ℝ) (v : Fin k → Space n) (ω : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (K : Finset ℝ)
    (hH : ∀ s x, (H s).toEuclideanLin x = ∑ i, carrier (ω i) s • (A i).toEuclideanLin x)
    (hw : ∀ j, w j ∈ K) (hp : ∀ i j, ω i+w j ∈ K) (s : ℝ) :
    defect H freq (modeSum w v) (modeSum w (fun j => (Complex.I*(w j:ℂ)) • v j)) s =
    ∑ z ∈ K, carrier z s • harmonicResidual freq w v ω A z := by
  classical
  unfold harmonicResidual
  simp_rw [smul_add,Finset.sum_add_distrib]
  rw [gather _ _ _ hw]
  have conv :
      (∑ z ∈ K, carrier z s • ∑ i, ∑ j, if z=ω i+w j then Complex.I • (A i).toEuclideanLin (v j) else 0) =
      ∑ i, modeSum (fun j => ω i+w j) (fun j => Complex.I • (A i).toEuclideanLin (v j)) s := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Finset.smul_sum] using gather K (fun j => ω i+w j)
      (fun j => Complex.I • (A i).toEuclideanLin (v j)) (hp i) s
  rw [conv]
  unfold defect field
  rw [hH]
  simp only [modeSum,map_sum,map_smul,Finset.smul_sum,smul_smul,← Finset.sum_add_distrib]
  rw [sub_eq_add_neg]
  simp only [← Finset.sum_neg_distrib, ← neg_smul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [← add_smul]
    congr 1
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← shiftCarrier]
    congr 1
    ring

theorem harmonicCertificate (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (herm : ∀ s, (H s).IsHermitian)
    (u : ℝ → Space n) (hu : ∀ s, HasDerivAt u (field (H s) (u s)) s)
    (freq : ℝ) (w : Fin k → ℝ) (v : Fin k → Space n) (ω : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (K : Finset ℝ)
    (hH : ∀ s x, (H s).toEuclideanLin x = ∑ i, carrier (ω i) s • (A i).toEuclideanLin x)
    (hw : ∀ j, w j ∈ K) (hp : ∀ i j, ω i+w j ∈ K) (T : ℝ) (hT : 0 ≤ T) :
    ‖trial freq (modeSum w v) T-u T‖ ≤ ‖modeSum w v 0-u 0‖ +
      T * ∑ z ∈ K, ‖harmonicResidual freq w v ω A z‖ := by
  apply trialEstimate H herm u _ _ freq hu (modeDeriv w v) hT
  intro s _
  rw [harmonicIdentity H freq w v ω A K hH hw hp]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_smul,carrierNorm])

end QuantumRotation
end
open QuantumRotation in
theorem OMA.solution : type_of% @OMA.S_mo_451516.main := by
  exact ⟨determinantPhase, trigError, labEvolution, labInitial, halfTransfer, distanceConstant, growthRate, trialEstimate, trigRate, harmonicCertificate⟩
