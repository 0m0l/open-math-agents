import OMAStatements.S_mo_303128

open OMA.S_mo_303128 Set Filter MeasureTheory Metric
open scoped Topology Interval ComplexOrder
namespace SphereWave

noncomputable def defect (z : ℂ) : ℂ := (1+Complex.sqrt (1+z⁻¹))⁻¹
noncomputable def extAmp (t h : ℝ) (z : ℂ) : ℂ :=
  (2*z+1)*Complex.exp (defect z*t*Complex.I-h*(z*(z+1)))

theorem sqrtRealNonneg (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  positivity

theorem denom (z : ℂ) : 1 ≤ ‖1+Complex.sqrt (1+z⁻¹)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.add_re,Complex.one_re]
  exact le_add_of_nonneg_right (sqrtRealNonneg _)

theorem defectBound (z : ℂ) : ‖defect z‖ ≤ 1 := by
  rw [defect,norm_inv]
  exact inv_le_one_of_one_le₀ (denom z)

theorem defectAnalytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ defect z := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hs : (1+z⁻¹) ∈ Complex.slitPlane := by
    left
    simp only [Complex.add_re,Complex.one_re,Complex.inv_re]
    have := div_nonneg hz.le (Complex.normSq_nonneg z)
    linarith
  have root := (analyticAt_const.add (analyticAt_id.inv hn)).cpow
    (analyticAt_const (v:=(2:ℂ)⁻¹)) hs
  have den : 1+Complex.sqrt (1+z⁻¹) ≠ 0 := by
    intro he
    have := denom z
    rw [he,norm_zero] at this
    linarith
  exact (analyticAt_const.add root).inv den

theorem ampAnalytic (t h : ℝ) {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (extAmp t h) z := by
  unfold extAmp
  apply AnalyticAt.mul (by fun_prop)
  apply AnalyticAt.cexp
  exact (((defectAnalytic hz).mul analyticAt_const).mul analyticAt_const).sub (by fun_prop)

theorem coord {x : ℝ} {w : ℂ} (hw : ‖w-(x:ℂ)‖ ≤ x/4) :
    x-x/4 ≤ w.re ∧ |w.im| ≤ x/4 ∧ ‖w‖ ≤ x/4+|x| := by
  have a := (Complex.abs_re_le_norm (w-(x:ℂ))).trans hw
  have b := (Complex.abs_im_le_norm (w-(x:ℂ))).trans hw
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at a b
  refine ⟨by linarith [(abs_le.mp a).1],b,?_⟩
  have c := norm_add_le (w-(x:ℂ)) (x:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at c
  linarith

theorem ampBound (t : ℝ) {h x : ℝ} (hh : 0 ≤ h) (hx : 1 ≤ x) {w : ℂ}
    (hw : ‖w-(x:ℂ)‖ ≤ x/4) : ‖extAmp t h w‖ ≤ (4*x)*Real.exp |t| := by
  obtain ⟨hr,hi,hn⟩ := coord hw
  have hr0 : 0 ≤ w.re := by linarith
  have hl : |w.im| ≤ w.re := by linarith
  have hp : 0 ≤ (w*(w+1)).re := by
    simp only [Complex.mul_re,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero]
    nlinarith [sq_le_sq.mpr (by simpa [abs_of_nonneg hr0] using hl : |w.im| ≤ |w.re|)]
  rw [extAmp,norm_mul,Complex.norm_exp]
  apply mul_le_mul _ (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (by positivity)
  · calc
      _ ≤ ‖(2:ℂ)*w‖+‖(1:ℂ)‖ := norm_add_le .. 
      _ ≤ 4*x := by rw [norm_mul,norm_one]; norm_num; rw [abs_of_nonneg (by linarith : 0 ≤ x)] at hn; linarith
  · have v := Complex.re_le_norm (defect w*(t:ℂ)*Complex.I)
    have b : ‖defect w*(t:ℂ)*Complex.I‖ ≤ |t| := by
      rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (defectBound w)
    rw [Complex.sub_re,Complex.mul_re (h:ℂ)]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith [mul_nonneg hh hp]

theorem cauchy (t : ℝ) {h x : ℝ} (hh : 0 ≤ h) (hx : 1 ≤ x) (m : ℕ) :
    ‖iteratedDeriv m (extAmp t h) (x:ℂ)‖ ≤ m.factorial*4^(m+1)*Real.exp |t| *(x/x^m) := by
  have hpos : 0 < x/4 := by linarith
  have reg : DifferentiableOn ℂ (extAmp t h) {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (ampAnalytic t h hz).differentiableAt.differentiableWithinAt
  have cl : closedBall (x:ℂ) (x/4) ⊆ {z : ℂ | 0 < z.re} := by
    intro w hw
    have := (coord (mem_closedBall_iff_norm.mp hw)).1
    change 0 < w.re; linarith
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hpos
    (reg.diffContOnCl_ball cl) (fun w hw ↦ ampBound t hh hx (mem_sphere_iff_norm.mp hw).le)).trans_eq
  rw [div_pow,pow_succ (4:ℝ),div_div_eq_mul_div]; ring

theorem ampNat (t h : ℝ) {n : ℕ} (hn : 0 < n) :
    extAmp t h (n:ℂ) = amplitude t h n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 ≤ 1+(n:ℝ)⁻¹ := by positivity
  have sq : (1+((n:ℂ))⁻¹).sqrt = (Real.sqrt (1+(n:ℝ)⁻¹):ℂ) := by
    rw [show (1+(n:ℂ)⁻¹) = ((1+(n:ℝ)⁻¹:ℝ):ℂ) by push_cast; rfl]
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast hp')]; rfl
  have freqEq : freq n = (n:ℝ)*Real.sqrt (1+(n:ℝ)⁻¹) := by
    unfold freq
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hp']
    field_simp <;> ring
  have iden : (1+Real.sqrt (1+(n:ℝ)⁻¹))⁻¹ = freq n - (n:ℝ) := by
    rw [freqEq,inv_eq_one_div,div_eq_iff (by positivity : 1+Real.sqrt (1+(n:ℝ)⁻¹) ≠ 0)]
    have hs := Real.sq_sqrt hp'
    have hc : (n:ℝ)*(n:ℝ)⁻¹=1 := mul_inv_cancel₀ hp.ne'
    linear_combination -(n:ℝ)*hs - hc
  unfold extAmp amplitude defect
  rw [sq]
  push_cast
  have hi := congrArg Complex.ofReal iden
  push_cast at hi
  rw [hi]

end SphereWave


open OMA.S_mo_303128 Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace SphereWave

noncomputable def forward (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => f x
  | m+1, x => forward f m (x+1)-forward f m x

theorem forwardDeriv {f g : ℝ → ℂ} (hd : ∀ x, 1 ≤ x → HasDerivAt f (g x) x)
    (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : HasDerivAt (forward f m) (forward g m x) x := by
  induction m generalizing x with
  | zero => exact hd x hx
  | succ m ih =>
    have add := (ih (x:=x+1) (by linarith)).scomp x ((hasDerivAt_id x).add_const 1)
    change HasDerivAt (fun y ↦ forward f m (y+1)-forward f m y) (forward g m (x+1)-forward g m x) x
    simpa only [one_smul,Function.comp_def,Pi.sub_apply,id_eq,Pi.sub_def] using add.sub (ih hx)

theorem forwardEstimate (F : ℕ → ℝ → ℂ)
    (hd : ∀ j x, 1 ≤ x → HasDerivAt (F j) (F (j+1) x) x)
    (n j : ℕ) (x C : ℝ) (hx : 1 ≤ x) (hb : ∀ y ∈ Icc x (x+n), ‖F (j+n) y‖ ≤ C) :
    ‖forward (F j) n x‖ ≤ C := by
  induction n generalizing j x with
  | zero => exact hb x (by simp)
  | succ n ih =>
    have inside (y : ℝ) (hy : y ∈ Icc x (x+1)) : 1 ≤ y := hx.trans hy.1
    have d (y : ℝ) (hy : y ∈ Icc x (x+1)) :=
      (forwardDeriv (hd j) n (inside y hy)).hasDerivWithinAt (s:=Icc x (x+1))
    have bound (y : ℝ) (hy : y ∈ Ico x (x+1)) : ‖forward (F (j+1)) n y‖ ≤ C := by
      apply ih (j+1) y (hx.trans hy.1)
      intro a ha
      rw [show j+1+n=j+(n+1) by omega]
      apply hb a
      constructor
      · exact hy.1.trans ha.1
      · push_cast
        linarith [ha.2,hy.2]
    have estimate := norm_image_sub_le_of_norm_deriv_le_segment' d bound (x+1) (by constructor <;> linarith)
    simpa [forward] using estimate

theorem link {a : ℕ → ℂ} {f : ℝ → ℂ} (eq : ∀ n : ℕ, 0 < n → f n = a n)
    (m n : ℕ) (hn : 0 < n) : diff a m (n+m) = forward f m n := by
  induction m generalizing n with
  | zero => exact (eq n hn).symm
  | succ m ih =>
    simp only [Nat.add_succ,diff,forward]
    change diff a m (n+m+1)-diff a m (n+m) = _
    rw [show (n+m)+1=(n+1)+m by omega,ih (n+1) (by omega),ih n hn]
    push_cast; rfl

noncomputable def constBound (m : ℕ) (t : ℝ) : ℝ :=
  (m.factorial:ℝ)*4^(m+1)*Real.exp |t|

theorem coefficientEstimate (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (k n : ℕ) (hn : 0 < n) :
    ‖diff (amplitude t h) (k+3) (n+(k+3))‖ ≤ constBound (k+3) t/((n:ℝ)^k*(n:ℝ)^2) := by
  let f := extAmp t h
  let F (j : ℕ) (x : ℝ) := iteratedDeriv j f (x:ℂ)
  have an (j : ℕ) (x : ℝ) (hx : 1 ≤ x) : AnalyticAt ℂ (iteratedDeriv j f) (x:ℂ) := by
    induction j with
    | zero => simpa [f] using ampAnalytic t h (z:=(x:ℂ)) (by simp; linarith)
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have der (j : ℕ) (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (F j) (F (j+1) x) x := by
    dsimp only [F]
    rw [iteratedDeriv_succ]
    exact (an j x hx).differentiableAt.hasDerivAt.comp_ofReal
  rw [link (f:=fun x : ℝ ↦ f (x:ℂ)) (fun n hn ↦ by simpa [f] using ampNat t h hn) _ _ hn]
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := forwardEstimate F der (k+3) 0 n (constBound (k+3) t/((n:ℝ)^k*(n:ℝ)^2)) hnr
  apply he
  intro y hy
  have hy1 := hnr.trans hy.1
  simp only [F,f,zero_add]
  apply (cauchy t hh hy1 (k+3)).trans
  change constBound (k+3) t*(y/y^(k+3)) ≤ _
  rw [show y/y^(k+3) = 1/(y^k*y^2) by rw [pow_add]; field_simp <;> ring]
  rw [← div_eq_mul_one_div]
  have hp : 0 ≤ constBound (k+3) t := by unfold constBound; positivity
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  gcongr <;> exact hy.1

end SphereWave


open OMA.S_mo_303128 Set Filter MeasureTheory Metric
open scoped Topology Interval ComplexConjugate
namespace SphereWave


theorem pointCont (θ : ℝ) : Continuous (point θ) := by unfold point; fun_prop
theorem phaseCont (θ t : ℝ) : Continuous (phase θ t) := by unfold phase; exact continuous_const.mul (pointCont _)

theorem pointNorm (θ u : ℝ) : ‖point θ u‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [point,Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  have hc := Real.cos_sq_le_one u
  nlinarith [Real.sin_sq_add_cos_sq θ,mul_le_mul_of_nonneg_left hc (sq_nonneg (Real.sin θ))]

theorem phaseNorm (θ t u : ℝ) : ‖phase θ t u‖ ≤ 1 := by
  simpa [phase,norm_mul,Complex.norm_exp] using pointNorm θ u

theorem phaseGap (θ t u : ℝ) : |Real.cos t-Real.cos θ| ≤ ‖1-phase θ t u‖ := by
  let e := Complex.exp ((t:ℂ)*Complex.I)
  have he : ‖e‖ = 1 := by simp [e,Complex.norm_exp]
  have hinv : conj e*e=1 := by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,he]; norm_num
  have q : conj e*(1-phase θ t u)=conj e-point θ u := by
    change conj e*(1-e*point θ u) = _
    rw [mul_sub,mul_one,← mul_assoc,hinv,one_mul]
  have hn := congrArg norm q
  rw [norm_mul,Complex.norm_conj,he,one_mul] at hn
  rw [hn]
  simpa [e,point,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using
    (Complex.abs_re_le_norm (conj e-point θ u))

theorem moment (θ : ℝ) (n : ℕ) :
    (∫ u in 0..Real.pi, (point θ u)^n) = (Real.pi:ℂ)*legendre θ n := by
  have symmetry (u : ℝ) : conj (point θ u) = point θ (Real.pi-u) := by
    simp only [point,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Real.cos_pi_sub,Complex.ofReal_mul,Complex.ofReal_neg]; ring
  have real : conj (∫ u in 0..Real.pi,(point θ u)^n) = ∫ u in 0..Real.pi,(point θ u)^n := by
    rw [← intervalIntegral.intervalIntegral_conj]
    simp_rw [map_pow,symmetry]
    simpa using intervalIntegral.integral_comp_sub_left (fun u ↦ (point θ u)^n) Real.pi (a:=0) (b:=Real.pi)
  rw [← Complex.conj_eq_iff_re.mp real]
  have h := intervalIntegral.intervalIntegral_re (((pointCont θ).pow n).intervalIntegrable (μ:=volume) 0 Real.pi)
  change (∫ u in 0..Real.pi,((point θ u)^n).re) = (∫ u in 0..Real.pi,(point θ u)^n).re at h
  rw [← h,legendre]
  push_cast; field_simp [Real.pi_ne_zero]

theorem recurrence (θ : ℝ) :
    legendre θ 0 = 1 ∧ legendre θ 1 = Real.cos θ ∧ ∀ n : ℕ, (n+2:ℝ)*legendre θ (n+2) =
      (2*n+3:ℝ)*Real.cos θ*legendre θ (n+1)-(n+1:ℝ)*legendre θ n := by
  refine ⟨by simp [legendre,Real.pi_ne_zero],by simp [legendre,point,Complex.mul_re,Real.pi_ne_zero,Complex.cos_ofReal_re],?_⟩
  intro n
  let c : ℂ := Real.cos θ
  let b : ℂ := Complex.I*(Real.sin θ:ℂ)
  have p (u : ℝ) : point θ u = c+b*(Real.cos u:ℂ) := by dsimp [point,c,b]; push_cast; ring
  have conic (u : ℝ) : -b^2*(Real.sin u:ℂ)^2 = (point θ u)^2-2*c*(point θ u)+1 := by
    rw [p]
    dsimp [c,b]
    have a : (Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq θ
    have d : (Real.sin u:ℂ)^2+(Real.cos u:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq u
    linear_combination -Complex.I^2*(Real.sin θ:ℂ)^2*d + a - (Real.sin θ:ℂ)^2*Complex.I_sq
  let g (u : ℝ) := b*(Real.sin u:ℂ)*(point θ u)^(n+1)
  let v (u : ℝ) := (n+2:ℂ)*(point θ u)^(n+2)-
    ((2*n+3:ℂ)*c)*(point θ u)^(n+1)+(n+1:ℂ)*(point θ u)^n
  have hd (u : ℝ) : HasDerivAt g (v u) u := by
    have dc := (Real.hasDerivAt_cos u).ofReal_comp
    have ds := (Real.hasDerivAt_sin u).ofReal_comp
    have dp : HasDerivAt (point θ) (b*(-(Real.sin u:ℂ))) u := by
      simp_rw [funext p]
      simpa using (dc.const_mul b).const_add c
    apply ((ds.const_mul b).mul (dp.pow (n+1))).congr_deriv
    dsimp [v]
    push_cast
    rw [show (point θ u)^(n+2)=(point θ u)^n*(point θ u)^2 from pow_add ..,
      pow_succ (point θ u) n]
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin]
    linear_combination -(point θ u)^n*(point θ u)*(p u) +
      (n+1:ℂ)*(point θ u)^n*conic u
  have intP (j : ℕ) : IntervalIntegrable (fun u ↦ (point θ u)^j) volume 0 Real.pi :=
    ((pointCont θ).pow _).intervalIntegrable ..
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (show IntervalIntegrable v volume 0 Real.pi from (by
      exact ((continuous_const.mul ((pointCont θ).pow _)).sub (continuous_const.mul ((pointCont θ).pow _))).add (continuous_const.mul ((pointCont θ).pow _)) : Continuous v).intervalIntegrable ..)
  simp only [v,g,Real.sin_pi,Real.sin_zero,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero] at H
  rw [intervalIntegral.integral_add ((intP _).const_mul _ |>.sub ((intP _).const_mul _))
    ((intP _).const_mul _),intervalIntegral.integral_sub ((intP _).const_mul _) ((intP _).const_mul _)] at H
  simp_rw [intervalIntegral.integral_const_mul,moment] at H
  dsimp only [c] at H
  have HH := congrArg Complex.re H
  simp [Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] at HH
  apply (mul_left_cancel₀ Real.pi_ne_zero)
  linear_combination HH

end SphereWave


open OMA.S_mo_303128 Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace SphereWave

theorem ampNorm (t h : ℝ) (n : ℕ) : ‖amplitude t h n‖ =
    (2*n+1 : ℝ)*Real.exp (-h*((n:ℝ)*(n+1))) := by
  rw [amplitude,norm_mul,Complex.norm_exp]
  have z : (2*(n:ℂ)+1) = ((2*n+1:ℝ):ℂ) := by push_cast; rfl
  rw [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp [Complex.sub_re,Complex.mul_re,neg_mul]

theorem crude (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (m n : ℕ) :
    ‖diff (amplitude t h) m n‖ ≤ (2:ℝ)^m*(2*n+1) := by
  induction m generalizing n with
  | zero =>
    simp only [diff,pow_zero,one_mul,ampNorm]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (by positivity)
  | succ m ih =>
    cases n with
    | zero =>
      apply (ih 0).trans
      rw [pow_succ]; norm_num
    | succ n =>
      apply (norm_sub_le ..).trans
      apply (add_le_add (ih (n+1)) (ih n)).trans
      push_cast; rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]

theorem coeffCont (t : ℝ) (m n : ℕ) : Continuous (fun h ↦ diff (amplitude t h) m n) := by
  induction m generalizing n with
  | zero => simp only [diff,amplitude]; fun_prop
  | succ m ih => cases n with
    | zero => exact ih 0
    | succ n => exact (ih (n+1)).sub (ih n)

noncomputable def tel (N j : ℕ) : ℝ := 1/(j+N:ℝ)-1/(j+N+1:ℝ)

theorem telNonneg {N : ℕ} (hN : 0 < N) (j : ℕ) : 0 ≤ tel N j := by
  unfold tel
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem telSum {N : ℕ} (hN : 0 < N) : HasSum (tel N) (1/(N:ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (telNonneg hN)]
  have sum (n : ℕ) : ∑ j ∈ Finset.range n,tel N j = 1/(N:ℝ)-1/(n+N:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,tel]; push_cast; ring
  simp_rw [sum]
  have hy : Tendsto (fun n : ℕ ↦ 1/(n+N:ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add] using
      ((tendsto_add_atTop_iff_nat N).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)))
  simpa using (tendsto_const_nhds (x:=1/(N:ℝ))).sub hy

theorem majorTail (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (k N : ℕ) (hN : 0 < N) (j : ℕ) :
    ‖diff (amplitude t h) (k+3) (j+(k+3+N))‖ ≤
      (2*constBound (k+3) t/(N:ℝ)^k)*tel N j := by
  let C := constBound (k+3) t
  have hc : 0 ≤ C := by dsimp [C,constBound]; positivity
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  let x := (j:ℝ)+N
  have pn : (N:ℝ) ≤ x := by dsimp [x]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have x1 : 1 ≤ x := by exact (show (1:ℝ) ≤ N by exact_mod_cast hN).trans pn
  have xp : 0 < x := p.trans_le pn
  rw [show j+(k+3+N)=(j+N)+(k+3) by omega]
  apply (coefficientEstimate t hh k (j+N) (by omega)).trans
  push_cast
  change C/(x^k*x^2) ≤ 2*C/(N:ℝ)^k*(1/x-1/(x+1))
  have eq : 1/x-1/(x+1)=1/(x*(x+1)) := by field_simp; ring
  rw [eq]
  calc
    _ ≤ C/((N:ℝ)^k*x^2) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hc (pow_nonneg p.le k)) (mul_nonneg xp.le (sub_nonneg.mpr x1))]

noncomputable def major (t : ℝ) (k n : ℕ) : ℝ :=
  if n < k+3+1 then (2:ℝ)^(k+3)*(2*n+1)
  else 2*constBound (k+3) t*tel 1 (n-(k+3+1))

theorem majorBound (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (k n : ℕ) :
    ‖diff (amplitude t h) (k+3) n‖ ≤ major t k n := by
  unfold major
  split_ifs with hn
  · exact crude t hh _ _
  · let j := n-(k+3+1)
    have eq : j+(k+3+1)=n := by dsimp [j]; omega
    simpa only [eq,Nat.cast_one,one_pow,div_one,j] using majorTail t hh k 1 (by decide) j

theorem majorSum (t : ℝ) (k : ℕ) : Summable (major t k) := by
  apply (summable_nat_add_iff (k+3+1)).mp
  simpa only [major,not_lt_of_ge (Nat.le_add_left _ _),if_false,Nat.add_sub_cancel] using
    (show Summable (fun n ↦ 2*constBound (k+3) t*tel 1 n) from
      (telSum (N:=1) (by decide)).summable.mul_left _)

theorem weighted (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖diff (amplitude t h) (k+3) n*z^n‖ ≤ major t k n := by
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (majorBound t hh k n)

theorem tail (t : ℝ) (k N : ℕ) (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∑' n, diff (amplitude t 0) (k+3) n*z^n)-
       ∑ n ∈ Finset.range (k+3+N),diff (amplitude t 0) (k+3) n*z^n‖ ≤
        2*constBound (k+3) t/(N:ℝ)^(k+1) := by
  let v (n : ℕ) := diff (amplitude t 0) (k+3) n*z^n
  have hs : Summable v := (majorSum t k).of_norm_bounded (weighted t le_rfl k hz)
  have he := hs.sum_add_tsum_nat_add (k+3+N)
  change ‖(∑' n,v n)-∑ n ∈ Finset.range (k+3+N), v n‖ ≤ _
  rw [← he,add_sub_cancel_left]
  apply (tsum_of_norm_bounded ((telSum hN).mul_left (2*constBound (k+3) t/(N:ℝ)^k)) _).trans_eq
  · rw [pow_succ]; ring
  · intro j
    dsimp only [v]
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (majorTail t le_rfl k N hN j)

end SphereWave


open OMA.S_mo_303128 Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace SphereWave

theorem heatWeight (h : ℝ) (hh : 0 < h) :
    Summable (fun n : ℕ ↦ (2*n+1 : ℝ)*(Real.exp (-h))^n) := by
  let r := Real.exp (-h)
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have a := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (2:ℝ)
  have b := summable_geometric_of_norm_lt_one hr
  apply (a.add b).congr
  intro n
  simp [r]; ring

theorem heatModeBound (t : ℝ) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖amplitude t h n*z^n‖ ≤ (2*n+1 : ℝ)*(Real.exp (-h))^n := by
  rw [norm_mul,norm_pow]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
  rw [ampNorm,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hh.le (sq_nonneg (n:ℝ))]

theorem stepSum (a : ℕ → ℂ) (z : ℂ) (m : ℕ) (ha : Summable (fun n ↦ a n*z^n)) :
    HasSum (fun n ↦ diff a m n*z^n) ((1-z)^m*∑' n,a n*z^n) := by
  induction m with
  | zero => simpa [diff] using ha.hasSum
  | succ m ih =>
    let sh : ℕ → ℂ := fun n ↦ match n with
      | 0 => 0
      | j+1 => z*(diff a m j*z^j)
    have shs : Summable sh := (summable_nat_add_iff 1).mp (ih.summable.mul_left z)
    have shifted : HasSum sh (z*((1-z)^m*∑' n,a n*z^n)) := by
      convert shs.hasSum using 1
      rw [shs.tsum_eq_zero_add]
      simp only [sh,zero_add,tsum_mul_left,ih.tsum_eq]
    have eq (n : ℕ) : diff a (m+1) n*z^n = diff a m n*z^n-sh n := by
      cases n with
      | zero => simp [diff,sh]
      | succ n => simp only [diff,sh,pow_succ]; ring
    simp_rw [eq]
    rw [show (1-z)^(m+1)*(∑' n,a n*z^n) = (1-z)^m*(∑' n,a n*z^n)-z*((1-z)^m*(∑' n,a n*z^n)) by rw [pow_succ]; ring]
    exact ih.sub shifted

theorem unweight (t : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : 1-z ≠ 0) : (∑' n,diff (amplitude t h) m n*z^n)/(1-z)^m = ∑' n,amplitude t h n*z^n := by
  rw [(stepSum (amplitude t h) z m ((heatWeight h hh).of_norm_bounded (heatModeBound t hh hz))).tsum_eq]
  field_simp

theorem rotateMode (t h : ℝ) (n : ℕ) :
    amplitude t h n*(Complex.exp (t*Complex.I))^n =
      (2*n+1:ℂ)*Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I-(h*((n:ℝ)*(n+1)):ℝ)) := by
  rw [amplitude,mul_assoc,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 2
  push_cast; ring

theorem angularMode (θ t h : ℝ) (n : ℕ) :
    (∫ u in 0..Real.pi,(amplitude t h n*(phase θ t u)^n).re) =
      Real.pi*((2*n+1:ℝ)*legendre θ n*Real.cos (freq n*t)*Real.exp (-h*((n:ℝ)*(n+1)))) := by
  have int : IntervalIntegrable (fun u ↦ amplitude t h n*(phase θ t u)^n) volume 0 Real.pi :=
    (continuous_const.mul ((phaseCont θ t).pow _)).intervalIntegrable ..
  rw [show (∫ u in 0..Real.pi,(amplitude t h n*(phase θ t u)^n).re) =
    (∫ u in 0..Real.pi,amplitude t h n*(phase θ t u)^n).re from intervalIntegral.intervalIntegral_re int]
  simp only [phase,mul_pow,← mul_assoc,intervalIntegral.integral_const_mul,moment,rotateMode]
  rw [show (2*(n:ℂ)+1) = ((2*n+1:ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,zero_mul,mul_zero,
    zero_add,add_zero,sub_zero,Complex.exp_re,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,mul_one,one_mul,zero_sub]
  ring

theorem heatAngular (θ t : ℝ) {h : ℝ} (hh : 0 < h) :
    heat θ t h = (∫ u in 0..Real.pi,(∑' n,amplitude t h n*(phase θ t u)^n).re)/Real.pi := by
  let F (n : ℕ) (u : ℝ) := amplitude t h n*(phase θ t u)^n
  let b (n : ℕ) := (2*n+1:ℝ)*(Real.exp (-h))^n
  have hs (u : ℝ) : Summable (fun n ↦ F n u) := (heatWeight h hh).of_norm_bounded (heatModeBound t hh (phaseNorm θ t u))
  have hre (u : ℝ) : HasSum (fun n ↦ (F n u).re) (∑' n,F n u).re :=
    Complex.reCLM.hasSum (hs u).hasSum
  have total := intervalIntegral.hasSum_integral_of_dominated_convergence (a:=0) (b:=Real.pi) (μ:=volume)
    (F:=fun n u ↦ (F n u).re) (f:=fun u ↦ (∑' n,F n u).re) (fun n _ ↦ b n)
    (fun n ↦ (Complex.continuous_re.comp (continuous_const.mul ((phaseCont θ t).pow n))).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun u _ ↦ (Complex.abs_re_le_norm _).trans (heatModeBound t hh (phaseNorm θ t u) n))
    (ae_of_all _ fun _ _ ↦ heatWeight h hh) intervalIntegrable_const
    (ae_of_all _ fun u _ ↦ hre u)
  dsimp only [F] at total
  simp_rw [angularMode] at total
  rw [← total.tsum_eq,tsum_mul_left,heat]
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]

end SphereWave


open OMA.S_mo_303128 Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace SphereWave

private theorem slice {F : ℝ → ℝ → ℂ} (hc : Continuous F.uncurry) (a : ℝ) : Continuous (F a) := by
  change Continuous (F.uncurry ∘ (fun u : ℝ ↦ (a,u)))
  apply Continuous.comp hc
  exact continuous_const.prodMk continuous_id

set_option maxHeartbeats 350000 in
private theorem solution (θ t : ℝ) (front : Real.cos t ≠ Real.cos θ) (k : ℕ) :
    let m := k+3
    Tendsto (heat θ t) (𝓝[>] 0) (𝓝 (kernel θ t m)) ∧
    (∀ u : ℝ, Summable (fun n ↦ ‖diff (amplitude t 0) m n*(phase θ t u)^n‖)) ∧
    ∀ N : ℕ, 0 < N → |kernel θ t m-cut θ t m N| ≤
      2*(m.factorial:ℝ)*4^(m+1)*Real.exp |t| /
        (|Real.cos t-Real.cos θ|^m*(N:ℝ)^(k+1)) := by
  intro m
  let δ := |Real.cos t-Real.cos θ|
  have dh : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr front)
  let z := phase θ t
  have nz (u : ℝ) : 1-z u ≠ 0 := norm_pos_iff.mp (dh.trans_le (phaseGap θ t u))
  let J (h u : ℝ) : ℂ := (∑' n,diff (amplitude t (max 0 h)) m n*(z u)^n)/(1-z u)^m
  have cs : Continuous (fun p : ℝ×ℝ ↦ ∑' n, diff (amplitude t (max 0 p.1)) m n*(z p.2)^n) := by
    refine continuous_tsum (u:=major t k) ?_ (majorSum t k) ?_
    · intro n
      exact ((coeffCont t m n).comp (continuous_const.max continuous_fst)).mul
        (((phaseCont θ t).comp continuous_snd).pow n)
    · intro n p
      exact weighted t (le_max_left ..) k (phaseNorm θ t p.2) n
  have jc : Continuous J.uncurry :=
    cs.div ((continuous_const.sub ((phaseCont θ t).comp continuous_snd)).pow m)
      (fun p ↦ pow_ne_zero m (nz p.2))
  let G (h : ℝ) := (∫ u in 0..Real.pi,(J h u).re)/Real.pi
  have gc : Continuous G :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun h u ↦ (J h u).re)
      (Complex.continuous_re.comp jc) (0:ℝ) Real.pi).div_const _
  have g0 : G 0 = kernel θ t m := by simp [G,J,kernel,z]
  refine ⟨?_,fun u ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (weighted t (h:=0) le_rfl k (phaseNorm θ t u)) (majorSum t k),?_⟩
  · rw [← g0]
    apply (gc.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [heatAngular θ t hh]
    dsimp only [G,J]
    rw [max_eq_right hh.le]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    exact congrArg Complex.re (unweight t hh m (phaseNorm θ t u) (nz u))
  · intro N hN
    let T (u : ℝ) := (∑ n ∈ Finset.range (m+N),diff (amplitude t 0) m n*(z u)^n)/(1-z u)^m
    have tc : Continuous T := by
      exact (continuous_finsetSum _ (fun n _ ↦ continuous_const.mul ((phaseCont θ t).pow n))).div
        ((continuous_const.sub (phaseCont θ t)).pow m) (fun u ↦ pow_ne_zero m (nz u))
    have jc0 : Continuous (J 0) := slice (F:=J) jc 0
    let B := (2*constBound m t/(N:ℝ)^(k+1))/δ^m
    have estimate (u : ℝ) : |(J 0 u).re-(T u).re| ≤ B := by
      rw [← Complex.sub_re]
      apply (Complex.abs_re_le_norm _).trans
      simp only [J,T,max_self]
      rw [← sub_div,norm_div,norm_pow]
      exact div_le_div₀ (by dsimp [constBound]; positivity) (tail t k N hN (phaseNorm θ t u))
        (pow_pos dh _) (pow_le_pow_left₀ dh.le (phaseGap θ t u) m)
    have integralBound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=Real.pi) (f:=fun u ↦ (J 0 u).re-(T u).re) (fun u _ ↦ estimate u)
    rw [← g0]
    change |(∫ u in 0..Real.pi,(J 0 u).re)/Real.pi-(∫ u in 0..Real.pi,(T u).re)/Real.pi| ≤ _
    rw [← sub_div,← intervalIntegral.integral_sub (f:=fun u ↦ (J 0 u).re) (g:=fun u ↦ (T u).re)
      ((Complex.continuous_re.comp jc0).intervalIntegrable ..)
      ((Complex.continuous_re.comp tc).intervalIntegrable ..),abs_div,abs_of_pos Real.pi_pos]
    calc
      _ ≤ B*Real.pi/Real.pi := by
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        simpa [Real.norm_eq_abs,abs_of_pos Real.pi_pos] using integralBound
      _ = _ := by dsimp [B,constBound,δ]; field_simp [Real.pi_ne_zero]

end SphereWave

theorem OMA.solution : type_of% @OMA.S_mo_303128.main :=
  ⟨SphereWave.recurrence,fun θ t _ _ hf ↦ SphereWave.solution θ t hf⟩
