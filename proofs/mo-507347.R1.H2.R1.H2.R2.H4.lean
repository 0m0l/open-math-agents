import OMAReductions.R_mo_507347_R1_H2_R1_H2_R2
import Mathlib

/-! # Hermite-moment series: strict positivity on the certified degree ranges
This proves the normalized exterior Euler transport for every degree k ≥ 77.
The original moment-continuation identification is a separate hypothesis. The continuation and
moment germ use @longvvy's merged mo-507347.R1.H1. The large-degree geometric
approach was informed by @yuka30240's public desk analysis of MO 507347.
-/

/-! ### Geometry -/
noncomputable section
open Set Finset Complex Real
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def L (r : ι → ℝ) (z : ℂ) : ℂ := ∑ i, Complex.log (z - r i)
def dL (r : ι → ℝ) (z : ℂ) : ℂ := ∑ i, (z - r i)⁻¹
theorem slit (r : ℝ) (z : ℂ) (h : 0 < z.im) : z-r ∈ Complex.slitPlane := by
  right;simpa using h.ne'
theorem Ld (r : ι → ℝ) (z : ℂ) (h : 0 < z.im) : HasDerivAt (L r) (dL r z) z := by
  apply HasDerivAt.fun_sum;intro i _
  simpa [Function.comp_def] using (Complex.hasDerivAt_log (slit (r i) z h)).comp z ((hasDerivAt_id z).sub_const (r i : ℂ))
open Filter Topology
def U := {z : ℂ | 0 < z.im}
def P (r : ι → ℝ) (z : ℂ) := ∏ i, (z-r i)
end Wick
end

/-! ### Rays -/
noncomputable section
open Complex Real Set Finset Filter Topology
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def wind (r : ι → ℝ) (z : ℂ) := Complex.exp (L r z / (Fintype.card ι))
end Wick
end

/-! ### Bank -/
noncomputable section
open Complex Real Set MeasureTheory Metric Filter Topology
open scoped Interval
namespace Wick
def bankSet := {z : ℂ | 0<z.re ∧ 0≤z.im}
def bankOpen := {z : ℂ | 0<z.re ∧ 0<z.im}
def horiz (f : ℂ → ℂ) (x y h : ℝ) := ∫ t:ℝ in x..y, f (t+h*I)
def vert (f : ℂ → ℂ) (x l u : ℝ) := I * ∫ t:ℝ in l..u, f (x+t*I)
theorem bank_rect {f : ℂ → ℂ} (fc : ContinuousOn f bankSet) (fd : DifferentiableOn ℂ f bankOpen)
    {x y h : ℝ} (xp : 0<x) (yp : 0<y) (hp : 0≤h) :
    horiz f x y 0 - horiz f x y h + vert f y 0 h - vert f x 0 h=0 := by
  let z : ℂ := x
  let w : ℂ := y+h*I
  have zw : z.re=x ∧ z.im=0 ∧ w.re=y ∧ w.im=h := by simp [z,w]
  have c := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
  simp only [zw.1,zw.2.1,zw.2.2.1,zw.2.2.2,min_eq_left hp,max_eq_right hp] at c
  apply c
  · apply fc.mono;rintro t ⟨hr,hi⟩;exact ⟨(lt_min xp yp).trans_le hr.1,(by simpa [hp] using hi.1)⟩
  · apply fd.mono;rintro t ⟨hr,hi⟩;exact ⟨(lt_min xp yp).trans hr.1,hi.1⟩
end Wick
end

/-! ### BoundaryWind -/
noncomputable section
open Complex Real Set Finset Filter Topology
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def closedU := {z : ℂ | 0≤z.im}
theorem upper_cpow {p : ℝ} (hp : 0<p) : ContinuousOn (fun z:ℂ => z^(p:ℂ)) closedU := by
  intro z hz
  by_cases h : 0≤z.re ∨ z.im ≠ 0
  · exact (Complex.continuousAt_cpow_const_of_re_pos h (by simpa using hp)).continuousWithinAt
  push Not at h
  have zn : z≠0 := by intro e;subst z;simp at h
  have hc := ((Complex.continuousWithinAt_log_of_re_neg_of_im_zero h.1 h.2).mul_const (p:ℂ)).cexp
  apply hc.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero zn _)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds zn)] with w hw
  exact Complex.cpow_def_of_ne_zero hw _
def windB (r : ι → ℝ) (z : ℂ) := ∏ i, (z-r i) ^ ((((Fintype.card ι):ℝ)⁻¹:ℝ):ℂ)
theorem windB_cont (r : ι → ℝ) : ContinuousOn (windB r) closedU := by
  apply continuousOn_finsetProd;intro i _
  refine (upper_cpow (by positivity : 0<((Fintype.card ι):ℝ)⁻¹)).comp ((continuous_id.sub continuous_const).continuousOn) ?_
  intro z hz;simpa [closedU] using hz
theorem windB_eq (r : ι → ℝ) (z : ℂ) (hz : z∈U) : windB r z=wind r z := by
  rw [wind,windB,L,div_eq_mul_inv,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl;intro i _
  simpa using Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (slit (r i) z hz)) (((Fintype.card ι):ℂ)⁻¹)
theorem windB_diff (r : ι → ℝ) : DifferentiableOn ℂ (windB r) U := by
  intro z hz
  apply DifferentiableWithinAt.congr ?_ (fun x h => windB_eq r x h) (windB_eq r z hz)
  exact (((Ld r z hz).div_const ((Fintype.card ι):ℂ)).cexp).differentiableAt.differentiableWithinAt
theorem windB_le (r : ι → ℝ) (z : ℂ) : ‖windB r z‖≤ ‖z‖+∑ i, |r i| := by
  let M:=‖z‖+∑ i, |r i|
  have mp : 0≤M := by dsimp [M];positivity
  have kn : ((Fintype.card ι):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have dd (i : ι) : ‖z-(r i:ℂ)‖≤M := (norm_sub_le _ _).trans (add_le_add_right
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using (Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i))) _)
  rw [windB,norm_prod];simp_rw [Complex.norm_cpow_real]
  calc ∏ i, ‖z-(r i:ℂ)‖^((Fintype.card ι):ℝ)⁻¹ ≤ ∏ _:ι,M^((Fintype.card ι):ℝ)⁻¹ := Finset.prod_le_prod
         (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun i _ => Real.rpow_le_rpow (norm_nonneg _) (dd i) (by positivity)
       _ = M := by simp only [Finset.prod_const,Finset.card_univ,← Real.rpow_mul_natCast mp,inv_mul_cancel₀ kn,Real.rpow_one]
def rho (z : ℂ) := Complex.exp (-z)*((π:ℂ)/z)^((1/2:ℝ):ℂ)
theorem rho_diff (z : ℂ) (h : 0<z.re) : DifferentiableAt ℂ rho z := by
  have zn : z≠0 := by intro e;subst z;simp at h
  have p : (π:ℂ)/z∈slitPlane := by
    left;rw [Complex.div_re];simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero];
    exact div_pos (mul_pos Real.pi_pos h) (Complex.normSq_pos.mpr zn)
  exact (differentiableAt_id.neg.cexp).mul (((differentiableAt_const (π:ℂ)).div differentiableAt_id zn).cpow_const p)
theorem rho_bound {c : ℝ} (cp : 0<c) (z : ℂ) (zc : c≤z.re) :
    ‖rho z‖ ≤ Real.exp (-z.re)*Real.sqrt (π/c) := by
  have hn : c≤‖z‖ := zc.trans (Complex.re_le_norm _)
  rw [rho,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.norm_cpow_real,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Real.sqrt_eq_rpow]
  gcongr
def integrand (r : ι → ℝ) (b : ℂ) (z : ℂ) := Complex.exp (b*windB r z)*rho z
theorem integrand_cont (r : ι → ℝ) (b : ℂ) : ContinuousOn (integrand r b) bankSet :=
  (continuousOn_const.mul ((windB_cont r).mono (fun _ h => h.2))).cexp.mul (fun z hz => (rho_diff z hz.1).continuousAt.continuousWithinAt)
theorem integrand_diff (r : ι → ℝ) (b : ℂ) : DifferentiableOn ℂ (integrand r b) bankOpen :=
  ((differentiableOn_const b).mul ((windB_diff r).mono (fun _ h => h.2))).cexp.mul (fun z hz => (rho_diff z hz.1).differentiableWithinAt)
end Wick
end

/-! ### Envelope -/
noncomputable section
open Real MeasureTheory Set Topology Filter
namespace Wick
theorem compactD (F D : ℝ → ℝ → ℝ)
    (fc : Continuous (Function.uncurry F)) (dc : Continuous (Function.uncurry D))
    (d : ∀ x t, HasDerivAt (fun x => F x t) (D x t) x) (x : ℝ) :
    HasDerivAt (fun x => ∫ t : ℝ in 0..1,F x t) (∫ t : ℝ in 0..1,D x t) x := by
  let s := Set.Icc (x-1) (x+1)
  have hc : IsCompact (s ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn dc.continuousOn
  have nh : s ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have f1 (u : ℝ) : Continuous (F u) := fc.comp (continuous_const.prodMk continuous_id)
  have d1 (u : ℝ) : Continuous (D u) := dc.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun _ => C) nh
    (Eventually.of_forall (fun u => (f1 u).aestronglyMeasurable)) ((f1 x).intervalIntegrable 0 1)
    (d1 x).aestronglyMeasurable _ (intervalIntegrable_const) (ae_of_all _ (fun t _ u _ => d u t))).2
  filter_upwards with t ht;intro u hu
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact hC (u,t) ⟨hu,⟨ht.1.le,ht.2⟩⟩
def K (n : ℕ) (x t : ℝ) := Real.exp (x^2*t^2/2)*(1-t^2)^(n+1)/(1+t^2)^(n+2)
theorem Kcont (n : ℕ) : Continuous (Function.uncurry (K n)) := by
  unfold Function.uncurry K
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun p => by positivity)
theorem Kx (n : ℕ) (x t : ℝ) : HasDerivAt (fun x => K n x t) (x*t^2*K n x t) x := by
  have h := ((((hasDerivAt_pow 2 x).mul_const (t^2)).div_const 2).exp.mul_const ((1-t^2)^(n+1))).div_const ((1+t^2)^(n+2))
  apply h.congr_deriv;dsimp [K];ring
def J (n j : ℕ) (x : ℝ) := ∫ t : ℝ in 0..1,t^(2*j)*K n x t
theorem Jd (n j : ℕ) (x : ℝ) : HasDerivAt (J n j) (x*J n (j+1) x) x := by
  let F := fun (x t : ℝ) => t^(2*j)*K n x t
  let D := fun (x t : ℝ) => x*(t^(2*(j+1))*K n x t)
  have k := Kcont n
  have fc : Continuous (Function.uncurry F) := by change Continuous (fun p:ℝ×ℝ => p.2^(2*j)*Function.uncurry (K n) p);exact (by fun_prop : Continuous (fun p:ℝ×ℝ => p.2^(2*j))).mul k
  have dc : Continuous (Function.uncurry D) := by change Continuous (fun p:ℝ×ℝ => p.1*(p.2^(2*(j+1))*Function.uncurry (K n) p));exact continuous_fst.mul ((by fun_prop : Continuous (fun p:ℝ×ℝ => p.2^(2*(j+1)))).mul k)
  have h (u t : ℝ) : HasDerivAt (fun x => F x t) (D u t) u := by
    apply ((Kx n u t).const_mul (t^(2*j))).congr_deriv
    dsimp [D];rw [show 2*(j+1)=2*j+2 by omega,pow_add];ring
  have := compactD F D fc dc h x
  change HasDerivAt (fun x => ∫ t : ℝ in 0..1,F x t) _ x
  simpa only [D,J,intervalIntegral.integral_const_mul] using this
theorem Jpos (n j : ℕ) (x : ℝ) : 0<J n j x := by
  have kc : Continuous (K n x) := (Kcont n).comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (((show Continuous (fun t : ℝ => t^(2*j)) by fun_prop).mul kc).intervalIntegrable 0 1) _ zero_lt_one
  intro t ht;dsimp [K]
  have h1 : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  exact mul_pos (pow_pos ht.1 _) (div_pos (mul_pos (Real.exp_pos _) (pow_pos h1 _)) (by positivity))
def q (n : ℕ) (x : ℝ) := (n:ℝ)+1+1/2-x^2/4
def S (n : ℕ) (x : ℝ) := J n 0 x
def S1 (n : ℕ) (x : ℝ) := x*J n 1 x
def S2 (n : ℕ) (x : ℝ) := J n 1 x+x^2*J n 2 x
def S3 (n : ℕ) (x : ℝ) := 3*x*J n 2 x+x^3*J n 3 x
theorem Sd (n : ℕ) (x : ℝ) : HasDerivAt (S n) (S1 n x) x := Jd n 0 x
theorem S1d (n : ℕ) (x : ℝ) : HasDerivAt (S1 n) (S2 n x) x := by
  apply ((hasDerivAt_id x).mul (Jd n 1 x)).congr_deriv;dsimp [S2];ring
theorem S2d (n : ℕ) (x : ℝ) : HasDerivAt (S2 n) (S3 n x) x := by
  apply ((Jd n 1 x).add ((hasDerivAt_pow 2 x).mul (Jd n 2 x))).congr_deriv;dsimp [S3];ring
theorem Ktel (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => s*(s^4-1)*K n x s)
      ((-1+(4*((n:ℝ)+1)+2)*t^2+3*t^4+x^2*(t^6-t^2))*K n x t) t := by
  have p := hasDerivAt_pow 2 t
  have den : 1+t^2 ≠ 0 := by positivity
  have a := (((p.const_mul (x^2)).div_const 2).exp).mul ((p.const_sub 1).pow (n+1))
  have b := a.div ((p.const_add 1).pow (n+2)) (pow_ne_zero _ den)
  have h := (((hasDerivAt_id t).mul ((hasDerivAt_pow 4 t).sub_const 1)).mul b)
  apply h.congr_deriv
  simp only [K,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq,Nat.cast_succ,Nat.add_sub_cancel,Nat.reduceSub,
    show n+2-1=n+1 by omega]
  simp only [pow_succ (n:=n+1),pow_succ (n:=n)]
  field_simp [den];ring
theorem Jrel (n : ℕ) (x : ℝ) :
    -J n 0 x + (4*((n:ℝ)+1)+2-x^2)*J n 1 x + 3*J n 2 x + x^2*J n 3 x=0 := by
  let a := 4*((n:ℝ)+1)+2-x^2
  let K0 := K n x
  have kc : Continuous K0 := (Kcont n).comp (continuous_const.prodMk continuous_id)
  let g := fun t : ℝ => -K0 t + a*(t^2*K0 t) + 3*(t^4*K0 t) + x^2*(t^6*K0 t)
  have gc : Continuous g := by dsimp [g];fun_prop
  have L : (∫ t:ℝ in 0..1,g t)=0 := by
    have d (t : ℝ) : HasDerivAt (fun t => t*(t^4-1)*K0 t) (g t) t := by
      apply (Ktel n x t).congr_deriv;dsimp [g,K0,a];ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (gc.intervalIntegrable 0 1)
    simpa using h
  have I (f : ℝ → ℝ) (cf : Continuous f) : IntervalIntegrable f volume 0 1 := cf.intervalIntegrable 0 1
  dsimp only [g] at L
  simp (disch := (apply I; fun_prop)) only [intervalIntegral.integral_add,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at L
  simpa only [J,Nat.mul_zero,pow_zero,one_mul,Nat.reduceMul,a,K0] using L
theorem symmetric_square (n : ℕ) (x : ℝ) :
    S3 n x + 4*q n x*S1 n x - x*S n x=0 := by
  have h := congrArg (fun y : ℝ => x*y) (Jrel n x)
  dsimp [S3,S1,q,S];linear_combination h
def invsq (n : ℕ) (x : ℝ) := q n x*(S n x)^2+S n x*S2 n x/2-(S1 n x)^2/4
theorem invsq_d (n : ℕ) (x : ℝ) : HasDerivAt (invsq n) 0 x := by
  have d := Sd n x
  have d1 := S1d n x
  have d2 := S2d n x
  have dq : HasDerivAt (q n) (-x/2) x := by
    apply (((hasDerivAt_pow 2 x).div_const 4).const_sub ((n:ℝ)+1+1/2)).congr_deriv;norm_num;ring
  have e := ((dq.mul (d.pow 2)).add ((d.mul d2).div_const 2)).sub ((d1.pow 2).div_const 4)
  apply e.congr_deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination S n x/2 * symmetric_square n x
theorem invsq_const (n : ℕ) (x : ℝ) : invsq n x = invsq n 0 := by
  apply is_const_of_deriv_eq_zero (fun t => (invsq_d n t).differentiableAt) (fun t => (invsq_d n t).deriv)
theorem invsq_pos (n : ℕ) : 0 < invsq n 0 := by
  have p := Jpos n 0 0
  have p' := Jpos n 1 0
  simp only [invsq,q,S,S1,S2,zero_pow (by decide : 2≠0),zero_div,sub_zero,zero_mul,add_zero]
  positivity
def W0 (n : ℕ) := Real.sqrt (invsq n 0)
def amp (n : ℕ) (x : ℝ) := Real.sqrt (S n x)
def vel (n : ℕ) (x : ℝ) := W0 n/S n x
def logvel (n : ℕ) (x : ℝ) := S1 n x/(2*S n x)
def phase (n : ℕ) (x : ℝ) := ∫ t : ℝ in 0..x,vel n t
theorem W0pos (n : ℕ) : 0 < W0 n := Real.sqrt_pos.mpr (invsq_pos n)
theorem W0sq (n : ℕ) (x : ℝ) : (W0 n)^2 = invsq n x :=
  (Real.sq_sqrt (invsq_pos n).le).trans (invsq_const n x).symm
theorem Spos (n : ℕ) (x : ℝ) : 0 < S n x := Jpos n 0 x
theorem amp_pos (n : ℕ) (x : ℝ) : 0 < amp n x := Real.sqrt_pos.mpr (Spos n x)
theorem amp_sq (n : ℕ) (x : ℝ) : (amp n x)^2 = S n x := Real.sq_sqrt (Spos n x).le
theorem amp_d (n : ℕ) (x : ℝ) : HasDerivAt (amp n) (logvel n x * amp n x) x := by
  apply ((Sd n x).sqrt (Spos n x).ne').congr_deriv
  change _ /(2*amp n x) = _
  dsimp only [logvel];field_simp [(amp_pos n x).ne',(Spos n x).ne']
  linear_combination -(S1 n x) * amp_sq n x
theorem phase_d (n : ℕ) (x : ℝ) : HasDerivAt (phase n) (vel n x) x := by
  have hc : Continuous (vel n) := continuous_const.div₀ (continuous_iff_continuousAt.mpr (fun x => (Sd n x).continuousAt)) (fun x => (Spos n x).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
theorem oscillator (n : ℕ) (u v : ℝ → ℝ)
    (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (-q n x*u x) x)
    (vz : v 0=0) (x : ℝ) :
    u x = u 0/amp n 0 * amp n x * Real.cos (phase n x) := by
  let X := fun t => 2*W0 n*u t
  let Y := fun t => u t*S1 n t-2*S n t*v t
  have Xd (t : ℝ) : HasDerivAt X (logvel n t*X t-vel n t*Y t) t := by
    apply ((du t).const_mul (2*W0 n)).congr_deriv
    dsimp [X,Y,logvel,vel];field_simp [(Spos n t).ne'];ring
  have Yd (t : ℝ) : HasDerivAt Y (vel n t*X t+logvel n t*Y t) t := by
    have d := (((du t).mul (S1d n t)).sub (((Sd n t).const_mul 2).mul (dv t)))
    apply d.congr_deriv
    simp only [X,Y,logvel,vel]
    have w := W0sq n t
    dsimp [invsq] at w
    field_simp [(Spos n t).ne']
    linear_combination -4*u t*w
  let A := fun t => (X t*Real.cos (phase n t)+Y t*Real.sin (phase n t))/amp n t
  let B := fun t => (Y t*Real.cos (phase n t)-X t*Real.sin (phase n t))/amp n t
  have Ad (t : ℝ) : HasDerivAt A 0 t := by
    have d := phase_d n t
    apply ((((Xd t).mul d.cos).add ((Yd t).mul d.sin)).div (amp_d n t) (amp_pos n t).ne').congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply];ring
  have Bd (t : ℝ) : HasDerivAt B 0 t := by
    have d := phase_d n t
    apply ((((Yd t).mul d.cos).sub ((Xd t).mul d.sin)).div (amp_d n t) (amp_pos n t).ne').congr_deriv
    simp only [Pi.sub_apply,Pi.mul_apply];ring
  have AA : A x=A 0 := is_const_of_deriv_eq_zero (fun t => (Ad t).differentiableAt) (fun t => (Ad t).deriv) x 0
  have BB : B x=B 0 := is_const_of_deriv_eq_zero (fun t => (Bd t).differentiableAt) (fun t => (Bd t).deriv) x 0
  have pz : phase n 0=0 := by simp [phase]
  have yz : Y 0=0 := by simp [Y,S1,vz]
  simp only [A,B,pz,Real.cos_zero,Real.sin_zero,mul_zero,add_zero,sub_zero,mul_one,yz,zero_div] at AA BB
  have am := (amp_pos n x).ne'
  have am0 := (amp_pos n 0).ne'
  have Wn := (W0pos n).ne'
  have ts := Real.cos_sq_add_sin_sq (phase n x)
  dsimp [X] at AA BB
  field_simp [am,am0] at AA BB
  field_simp [am0]
  have g : (2*W0 n)*(u x*amp n 0-u 0*amp n x*Real.cos (phase n x))=0 := by
    linear_combination (Real.cos (phase n x))*AA-amp n 0*(Real.sin (phase n x))*BB-2*W0 n*u x*amp n 0*ts
  rcases mul_eq_zero.mp g with hh|hh
  · exact False.elim ((mul_ne_zero (by norm_num) Wn) hh)
  · linarith
theorem S_mono (n : ℕ) : MonotoneOn (S n) (Set.Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun x _ => (Sd n x).continuousAt.continuousWithinAt) (fun x _ => (Sd n x).hasDerivWithinAt)
  intro x hx;exact mul_nonneg (interior_subset hx : x∈Set.Ici 0) (Jpos n 1 x).le
theorem phase_inc (n : ℕ) : StrictMono (phase n) :=
  strictMono_of_hasDerivAt_pos (phase_d n) (fun x => div_pos (W0pos n) (Spos n x))
def weight (n : ℕ) (α β x : ℝ) := (S n x)^α*Real.exp (β*x^2)
open Polynomial
def P0 (d : ℕ) : ℝ[X] := (hermite d).map (Int.castRingHom ℝ)
theorem P_rec (d : ℕ) : P0 (d+1)=X*P0 d-derivative (P0 d) := by
  simp [P0,hermite_succ,Polynomial.map_mul,Polynomial.map_sub,derivative_map]
theorem P_der (d : ℕ) : derivative (P0 (d+1)) = ((d:ℝ[X])+1)*P0 d := by
  induction d with
  | zero => simp [P0,hermite_zero]
  | succ d ih =>
    rw [P_rec (d+1),derivative_sub,derivative_mul,derivative_X,one_mul,ih]
    simp only [derivative_mul,derivative_add,derivative_natCast,derivative_one,add_zero,zero_mul,zero_add]
    rw [P_rec d];push_cast;ring
theorem P_equation (d : ℕ) (x : ℝ) :
    (derivative (derivative (P0 d))).eval x = x*(derivative (P0 d)).eval x-(d:ℝ)*(P0 d).eval x := by
  have h := P_der d
  rw [P_rec d,derivative_sub,derivative_mul,derivative_X,one_mul] at h
  have he := congrArg (fun p : ℝ[X] => p.eval x) h
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_natCast,eval_one] at he
  linarith
def hermU (d : ℕ) (x : ℝ) := Real.exp (-x^2/4)*(P0 d).eval x
def hermV (d : ℕ) (x : ℝ) := Real.exp (-x^2/4)*((derivative (P0 d)).eval x-(x/2)*(P0 d).eval x)
theorem gauss_d (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x^2/4)) ((-x/2)*Real.exp (-x^2/4)) x := by
  apply ((((hasDerivAt_pow 2 x).neg).div_const 4).exp).congr_deriv;norm_num;ring
theorem hermUd (d : ℕ) (x : ℝ) : HasDerivAt (hermU d) (hermV d x) x := by
  apply ((gauss_d x).mul (Polynomial.hasDerivAt (P0 d) x)).congr_deriv;dsimp [hermV];ring
theorem hermVd (n : ℕ) (x : ℝ) : HasDerivAt (hermV (n+1)) (-(q n x)*hermU (n+1) x) x := by
  have d0 := Polynomial.hasDerivAt (P0 (n+1)) x
  have d1 := Polynomial.hasDerivAt (derivative (P0 (n+1))) x
  have d := (gauss_d x).mul (d1.sub (((hasDerivAt_id x).div_const 2).mul d0))
  apply d.congr_deriv;rw [P_equation]
  simp only [q,hermU,Pi.sub_apply,Pi.mul_apply,id_eq,Nat.cast_succ];ring
theorem hermVzero (k : ℕ) : hermV (2*k) 0=0 := by
  have h : Odd (2*k+1) := ⟨k,by omega⟩
  have h1 := Polynomial.coeff_hermite_of_odd_add h
  have eq : (derivative (P0 (2*k))).eval 0=0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,P0,Polynomial.coeff_map];simp [h1]
  simp [hermV,eq]
theorem hermite_phase (k : ℕ) (hk : 0<k) (x : ℝ) :
    Real.exp (-x^2/4)*(P0 (2*k)).eval x =
      (P0 (2*k)).eval 0 / amp (2*k-1) 0 * amp (2*k-1) x * Real.cos (phase (2*k-1) x) := by
  have he : 2*k-1+1=2*k := by omega
  have hv (t : ℝ) := hermVd (2*k-1) t
  simp only [he] at hv
  simpa [hermU] using oscillator (2*k-1) (hermU (2*k)) (hermV (2*k)) (hermUd (2*k)) hv (hermVzero k) x
end Wick
end

/-! ### HermiteRoots -/
noncomputable section
open Set Filter Topology Real Polynomial Finset
namespace Wick
theorem rolle_tail_count (s t : Finset ℝ) (f g : ℝ → ℝ)
    (sf : ∀ a∈s,f a=0) (tg : ∀ b,g b = 0 → b∈t)
    (d : ∀ x,HasDerivAt f (g x) x) (lo : Tendsto f atBot (𝓝 0))
    (hi : Tendsto f atTop (𝓝 0)) : s.card+1 ≤ t.card := by
  classical
  let b := π/2
  let u := s.image arctan
  let S := insert (-b) (insert b u)
  have bp : 0<b := Real.pi_div_two_pos
  have bound {a : ℝ} (ha : a∈S) : -b≤a ∧ a≤b := by
    rcases Finset.mem_insert.mp ha with rfl|hc
    · exact ⟨le_rfl,by linarith⟩
    rcases Finset.mem_insert.mp hc with rfl|hu
    · exact ⟨by linarith,le_rfl⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have inter {a : ℝ} (h : a∈u) : -b<a ∧ a<b := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have lim {a : ℝ} (h : a∈u) : ContinuousAt (f ∘ Real.tan) a ∧ (f ∘ Real.tan) a=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    constructor
    · apply (d _).continuousAt.comp
      exact (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩).ne').continuousAt
    · simpa [Function.comp_def] using sf x hx
  have N : S.card ≤ (t.image arctan).card+1 := by
    apply Finset.card_le_of_interleaved
    intro a ha c hc ac _
    have hbnd := bound ha
    have cbnd := bound hc
    have la : Tendsto (f ∘ Real.tan) (𝓝[>] a) (𝓝 0) := by
      rcases Finset.mem_insert.mp ha with rfl|h'
      · exact lo.comp Real.tendsto_tan_neg_pi_div_two
      rcases Finset.mem_insert.mp h' with rfl|au
      · linarith
      · rw [← (lim au).2];exact (lim au).1.continuousWithinAt
    have lc : Tendsto (f ∘ Real.tan) (𝓝[<] c) (𝓝 0) := by
      rcases Finset.mem_insert.mp hc with rfl|h'
      · linarith
      rcases Finset.mem_insert.mp h' with rfl|au
      · exact hi.comp Real.tendsto_tan_pi_div_two
      · rw [← (lim au).2];exact (lim au).1.continuousWithinAt
    have dd (x : ℝ) (hx:x∈Ioo a c) : HasDerivAt (f ∘ Real.tan) (g (Real.tan x)*(1/(Real.cos x)^2)) x := by
      exact (d _).comp _ (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨hbnd.1.trans_lt hx.1,hx.2.trans_le cbnd.2⟩).ne')
    obtain ⟨y,hay,hy⟩ := exists_hasDerivAt_eq_zero' ac la lc dd
    have yb : y∈Ioo (-b) b := ⟨hbnd.1.trans_lt hay.1,hay.2.trans_le cbnd.2⟩
    have cg := (Real.cos_pos_of_mem_Ioo yb).ne'
    have h0 := (mul_eq_zero.mp hy).resolve_right (one_div_ne_zero (pow_ne_zero 2 cg))
    exact ⟨y,Finset.mem_image.mpr ⟨_,tg _ h0,Real.arctan_tan yb.1 yb.2⟩,hay⟩
  have ub : b∉u := fun h => (lt_irrefl b) (inter h).2
  have ua : -b∉insert b u := by
    intro h;rcases Finset.mem_insert.mp h with e|e
    · linarith
    · exact (lt_irrefl (-b)) (inter e).1
  simp only [S,Finset.card_insert_of_notMem ua,Finset.card_insert_of_notMem ub,u,Finset.card_image_of_injective _ Real.arctan_injective] at N
  omega
theorem Gauss_poly_top (p : ℝ[X]) : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/2:ℝ)*x^2)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,add_mul,add_zero] using hp.add hq
  | monomial n a =>
    have E : Tendsto (fun x : ℝ => Real.exp (-(1/2:ℝ)*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
    have g := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b:=1/2) (by norm_num) (n:ℝ)).tendsto_zero_of_tendsto E
    simpa [eval_monomial,Real.rpow_natCast,mul_assoc] using g.const_mul a
theorem Gauss_poly_bot (p : ℝ[X]) : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/2:ℝ)*x^2)) atBot (𝓝 0) := by
  simpa [Function.comp_def,eval_comp,eval_neg] using (Gauss_poly_top (p.comp (-X))).comp tendsto_neg_atBot_atTop
def gaussianPoly (n : ℕ) (x : ℝ) := (P0 n).eval x * Real.exp (-(1/2:ℝ)*x^2)
theorem gaussianPoly_d (n : ℕ) (x : ℝ) : HasDerivAt (gaussianPoly n) (-gaussianPoly (n+1) x) x := by
  have e := ((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp
  apply ((Polynomial.hasDerivAt (P0 n) x).mul e).congr_deriv
  simp only [gaussianPoly,P_rec,eval_sub,eval_mul,eval_X,Nat.cast_ofNat,Nat.reduceSub];ring
theorem Pmonic (n : ℕ) : (P0 n).Monic := (hermite_monic n).map _
theorem Pdegree (n : ℕ) : (P0 n).natDegree=n := by
  rw [P0,(hermite_monic n).natDegree_map,natDegree_hermite]
theorem hermite_roots_count (n : ℕ) : (P0 n).roots.toFinset.card=n := by
  classical
  apply le_antisymm
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (Pdegree n))
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have t := rolle_tail_count (P0 n).roots.toFinset (P0 (n+1)).roots.toFinset (gaussianPoly n) (fun t => -gaussianPoly (n+1) t)
      (fun a ha => by rw [gaussianPoly,(Polynomial.mem_roots (Pmonic n).ne_zero).mp (Multiset.mem_toFinset.mp ha),zero_mul])
      (fun b hb => by
        rw [Multiset.mem_toFinset,Polynomial.mem_roots (Pmonic _).ne_zero]
        exact (mul_eq_zero.mp (neg_eq_zero.mp hb)).resolve_right (Real.exp_ne_zero _))
      (gaussianPoly_d n) (Gauss_poly_bot _) (Gauss_poly_top _)
    omega
theorem hermite_prod_roots (n : ℕ) : P0 n = ∏ x ∈ (P0 n).roots.toFinset,(X-C x) := by
  classical
  have hs := hermite_roots_count n
  have hc : (P0 n).roots.card = (P0 n).natDegree := by
    have h := Multiset.toFinset_card_le (P0 n).roots
    have H := Polynomial.card_roots' (P0 n)
    rw [Pdegree,hs] at *;omega
  have nd : (P0 n).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (hs.trans ((Pdegree n).symm.trans hc.symm))
  have h := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Pmonic n) hc).symm
  simpa only [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd] using h
theorem parity (n : ℕ) (x : ℝ) : (P0 n).eval (-x)=(-1:ℝ)^n*(P0 n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [P0]
    | 1 => simp [P0]
    | n+2 =>
      rw [P_rec (n+1),P_der n]
      simp only [eval_sub,eval_mul,eval_X,eval_add,eval_natCast,eval_one]
      rw [ih (n+1) (by omega),ih n (by omega)];ring
theorem hermite_even (k : ℕ) (x : ℝ) : (P0 (2*k)).eval (-x)=(P0 (2*k)).eval x := by
  rw [parity,pow_mul];norm_num
theorem hermite_nonzero_zero (k : ℕ) : (P0 (2*k)).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,P0,Polynomial.coeff_map]
  have e := Polynomial.coeff_hermite_explicit k 0
  simp only [add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at e
  rw [e];simp only [map_mul, map_pow,map_neg,map_one,map_natCast]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
def pr (k : ℕ) := (P0 (2*k)).roots.toFinset.filter (fun x => 0<x)
theorem pr_mem (k : ℕ) (x : ℝ) : x∈pr k ↔ x∈(P0 (2*k)).roots.toFinset ∧ 0<x := Finset.mem_filter
theorem pr_disjoint (k : ℕ) : Disjoint (pr k) ((pr k).image Neg.neg) := by
  rw [Finset.disjoint_left];intro x hx hy
  obtain ⟨y,hp,e⟩ := Finset.mem_image.mp hy
  have a := (pr_mem k x).mp hx; have b := (pr_mem k y).mp hp
  linarith only [a.2,b.2,e]
theorem pr_union (k : ℕ) : (P0 (2*k)).roots.toFinset=pr k ∪ (pr k).image Neg.neg := by
  ext x
  have negroot (z : ℝ) : -z∈(P0 (2*k)).roots.toFinset ↔ z∈(P0 (2*k)).roots.toFinset := by
    simp only [Multiset.mem_toFinset,Polynomial.mem_roots (Pmonic _).ne_zero,Polynomial.IsRoot,hermite_even]
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with h|rfl|h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x,(pr_mem k _).mpr ⟨(negroot x).mpr hx,neg_pos.mpr h⟩,neg_neg x⟩)
    · exact False.elim (hermite_nonzero_zero k ((Polynomial.mem_roots (Pmonic _).ne_zero).mp (Multiset.mem_toFinset.mp hx)))
    · exact Finset.mem_union_left _ ((pr_mem k _).mpr ⟨hx,h⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ((pr_mem k x).mp h).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (negroot _).mpr ((pr_mem k _).mp hy).1
theorem pr_card (k : ℕ) : (pr k).card=k := by
  have h := hermite_roots_count (2*k)
  rw [pr_union,Finset.card_union_of_disjoint (pr_disjoint k),Finset.card_image_of_injective _ neg_injective] at h
  omega
def posroot (k : ℕ) : Fin k ↪o ℝ := (pr k).orderEmbOfFin (pr_card k)
theorem posroot_pos {k : ℕ} (i : Fin k) : 0<posroot k i := ((pr_mem k _).mp ((pr k).orderEmbOfFin_mem _ i)).2
def gammaRoot (k : ℕ) (i : Fin k) := (posroot k i)^2/2
theorem gammaRoot_pos {k : ℕ} (i : Fin k) : 0<gammaRoot k i := by dsimp [gammaRoot];have := posroot_pos i;positivity
theorem gammaRoot_inc (k : ℕ) : StrictMono (gammaRoot k) := by
  intro i j ij
  have h := (posroot k).strictMono ij
  have p := posroot_pos i;have q := posroot_pos j
  dsimp [gammaRoot];nlinarith only [mul_pos (sub_pos.mpr h) (add_pos p q)]
theorem pairprod (k : ℕ) (x : ℝ) : (P0 (2*k)).eval x = ∏ z∈pr k,(x^2-z^2) := by
  classical
  calc (P0 (2*k)).eval x = ∏ z∈(P0 (2*k)).roots.toFinset,(x-z) := by
         conv_lhs => rw [hermite_prod_roots]
         simp [Polynomial.eval_prod]
       _ = _ := by
         rw [pr_union,Finset.prod_union (pr_disjoint k),Finset.prod_image (fun a _ b _ h => neg_injective h),← Finset.prod_mul_distrib]
         apply Finset.prod_congr rfl;intro z _;ring
theorem gammaProd (k : ℕ) (x : ℝ) :
    (P0 (2*k)).eval x / 2^k = ∏ i:Fin k,(x^2/2-gammaRoot k i) := by
  classical
  let rew := (pr k).orderIsoOfFin (pr_card k)
  rw [pairprod,← Finset.prod_coe_sort (pr k) (fun z => x^2-z^2),← Equiv.prod_comp (rew.toEquiv) (fun z : pr k => x^2-(z:ℝ)^2)]
  change (∏ i:Fin k,(x^2-(posroot k i)^2))/2^k = _
  rw [show (2:ℝ)^k=∏ _:Fin k,(2:ℝ) by simp,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro i _;dsimp [gammaRoot];ring
end Wick
end

/-! ### Sonin -/
noncomputable section
open Real Polynomial Set Filter Topology
namespace Wick
def energy (d : ℕ) (x : ℝ) := ((P0 d).eval x)^2+((derivative (P0 d)).eval x)^2/d
theorem energy_d {d : ℕ} (hd : 0 < d) (x : ℝ) : HasDerivAt (energy d)
    (2*x*((derivative (P0 d)).eval x)^2/d) x := by
  have u := Polynomial.hasDerivAt (P0 d) x
  have v := Polynomial.hasDerivAt (derivative (P0 d)) x
  apply ((u.pow 2).add ((v.pow 2).div_const (d:ℝ))).congr_deriv
  rw [P_equation];simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [Nat.cast_ne_zero.mpr hd.ne'];ring
theorem energy_mono {d : ℕ} (hd : 0<d) : MonotoneOn (energy d) (Set.Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun x _ => (energy_d hd x).continuousAt.continuousWithinAt)
    (fun x _ => (energy_d hd x).hasDerivWithinAt)
  intro x hx;have xp : 0≤x := interior_subset hx;positivity
theorem paired_fin_eval (k : ℕ) (x : ℝ) : (P0 (2*k)).eval x = ∏ i:Fin k,(x^2-(posroot k i)^2) := by
  let e := (pr k).orderIsoOfFin (pr_card k)
  rw [pairprod,← Finset.prod_coe_sort (pr k) (fun z => x^2-z^2),← Equiv.prod_comp e.toEquiv (fun z : pr k => x^2-(z:ℝ)^2)]
  rfl
def beforeLast (m : ℕ) := posroot (m+2) ⟨m,by omega⟩
def lastRoot (m : ℕ) := posroot (m+2) (Fin.last (m+1))
theorem boundPair (m : ℕ) : 0 < beforeLast m ∧ beforeLast m < lastRoot m := by
  constructor
  · exact posroot_pos _
  · exact (posroot _).strictMono (show (⟨m,by omega⟩:Fin (m+2))<Fin.last (m+1) from Nat.lt_succ_self _)
theorem rootEval {k : ℕ} (i : Fin k) : (P0 (2*k)).eval (posroot k i)=0 := by
  have mem := ((pr_mem k (posroot k i)).mp ((pr k).orderEmbOfFin_mem (pr_card k) i)).1
  exact (Polynomial.mem_roots (Pmonic _).ne_zero).mp (Multiset.mem_toFinset.mp mem)
theorem negative_lobe {m : ℕ} {x : ℝ} (hx : x∈Set.Ioo (beforeLast m) (lastRoot m)) :
    (P0 (2*(m+2))).eval x<0 := by
  rw [paired_fin_eval,Fin.prod_univ_castSucc]
  have xp := (boundPair m).1.trans hx.1
  apply mul_neg_of_pos_of_neg
  · apply Finset.prod_pos;intro i _
    have ib : (posroot (m+2)) i.castSucc≤beforeLast m := (posroot _).monotone (show i.castSucc≤(⟨m,by omega⟩:Fin (m+2)) from Nat.le_of_lt_succ i.isLt)
    have a := ib.trans_lt hx.1
    have b := posroot_pos i.castSucc
    nlinarith only [mul_pos (sub_pos.mpr a) (add_pos xp b)]
  · change x^2-(lastRoot m)^2<0
    nlinarith only [mul_pos (sub_pos.mpr hx.2) (add_pos xp (xp.trans hx.2))]
theorem dominant_negative_lobe (m : ℕ) : ∃ x ∈ Set.Ioo (beforeLast m) (lastRoot m),
    (P0 (2*(m+2))).eval x < 0 ∧ ∀ y ∈ Set.Icc 0 (lastRoot m),
      |(P0 (2*(m+2))).eval y| ≤ -(P0 (2*(m+2))).eval x := by
  let d := 2*(m+2)
  let a:=beforeLast m
  let b:=lastRoot m
  have ab : a<b := (boundPair m).2
  have za : (P0 d).eval a=0 := rootEval _
  have zb : (P0 d).eval b=0 := rootEval _
  obtain ⟨x,hx,mn⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ab.le) (P0 d).continuous.continuousOn
  have mid : (a+b)/2 ∈ Set.Ioo a b := ⟨by linarith,by linarith⟩
  have xn : (P0 d).eval x<0 := (mn (Set.mem_Icc_of_Ioo mid)).trans_lt (negative_lobe mid)
  have mem : x∈Set.Ioo a b := ⟨lt_of_le_of_ne hx.1 (by intro e;subst x;linarith),lt_of_le_of_ne hx.2 (by intro e;subst x;linarith)⟩
  have dp : (derivative (P0 d)).eval x=0 := (mn.isLocalMin (Icc_mem_nhds mem.1 mem.2)).hasDerivAt_eq_zero (Polynomial.hasDerivAt (P0 d) x)
  refine ⟨x,mem,xn,?_⟩
  intro y hy
  by_cases yx : y≤x
  · have e := energy_mono (show 0<d by dsimp [d];omega) hy.1 (hy.1.trans yx) yx
    have en : |(P0 d).eval y|^2 ≤ (-(P0 d).eval x)^2 := by
      dsimp [energy] at e;rw [dp] at e;simp only [zero_pow (by decide : 2≠0),zero_div,add_zero] at e
      rw [sq_abs,neg_sq];exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))).trans e
    exact (sq_le_sq₀ (abs_nonneg _) (neg_nonneg.mpr xn.le)).mp en
  · have yy : y∈Set.Icc a b := ⟨mem.1.le.trans (le_of_not_ge yx),hy.2⟩
    have yn : (P0 d).eval y ≤ 0 := by
      rcases lt_or_eq_of_le yy.2 with lt|rfl
      · exact (negative_lobe ⟨mem.1.trans (lt_of_not_ge yx),lt⟩).le
      · exact zb.le
    rw [abs_of_nonpos yn];exact neg_le_neg (mn yy)
end Wick
end

/-! ### Shells -/
noncomputable section
open Complex Real Set Finset Filter Topology
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def cis (α : ℝ) := Complex.exp ((α:ℂ)*I)
theorem cis_add (x y : ℝ) : cis (x+y)=cis x*cis y := by simp [cis,add_mul,Complex.exp_add]
theorem cis_re (x : ℝ) : (cis x).re=Real.cos x := by simp [cis,Complex.exp_re]
theorem cis_norm (x : ℝ) : ‖cis x‖=1 := by simp [cis,Complex.norm_exp]
def ampP (r : ι → ℝ) (x : ℝ) := (∏ i, |x-r i|)^(((Fintype.card ι):ℝ)⁻¹)
def above (r : ι → ℝ) (x : ℝ) := (Finset.univ.filter (fun i => x<r i)).card
def shellPhase (r : ι → ℝ) (x : ℝ) := (above r x:ℝ)*π/(Fintype.card ι)
theorem factor_cis (v p : ℝ) : (v:ℂ)^(p:ℂ)=(|v|^p:ℝ)*cis ((if v<0 then π else 0)*p) := by
  rw [Complex.cpow_ofReal,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : v<0
  · rw [if_pos h,Complex.arg_ofReal_of_neg h];simp [cis,Complex.exp_mul_I]
  · rw [if_neg h,Complex.arg_ofReal_of_nonneg (le_of_not_gt h)];simp [cis]
theorem windB_real (r : ι → ℝ) (x : ℝ) : windB r (x:ℂ)=(ampP r x:ℂ)*cis (shellPhase r x) := by
  classical
  let p:ℝ:=((Fintype.card ι):ℝ)⁻¹
  have h (i : ι) : ((x:ℂ)-(r i:ℂ))^(p:ℂ) = (|x-r i|^p:ℝ)*cis ((if x<r i then π else 0)*p) := by
    simpa [sub_neg] using factor_cis (x-r i) p
  change (∏ i, ((x:ℂ)-(r i:ℂ))^(p:ℂ))=_
  simp_rw [h];rw [Finset.prod_mul_distrib]
  congr 1
  · unfold ampP;rw [← Real.finsetProd_rpow Finset.univ (fun i => |x-r i|) (fun i _ => abs_nonneg _)];push_cast;rfl
  · have sumangle : (∑ i, (if x<r i then π else 0)*p)=shellPhase r x := by
      rw [←Finset.sum_mul,← Finset.sum_filter];simp [shellPhase,above,p,div_eq_mul_inv]
    rw [←sumangle,cis,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    rfl
theorem windB_real_pow (r : ι → ℝ) (x : ℝ) : windB r (x:ℂ)^(Fintype.card ι)=P r (x:ℂ) := by
  rw [windB,←Finset.prod_pow,P];apply Finset.prod_congr rfl;intro i _
  rw [← Complex.cpow_mul_nat];simp [Fintype.card_ne_zero]
theorem ampP_cont (r : ι → ℝ) : Continuous (ampP r) := by
  apply Continuous.rpow_const (by fun_prop)
  intro x;right;positivity
end Wick
end

/-! ### GaussianMix -/
noncomputable section
open Real Complex MeasureTheory ProbabilityTheory Set Filter Topology
namespace Wick
def hsq (x : ℝ) := x^2/2
def pdf (x : ℝ) := (Real.sqrt (2*π))⁻¹*Real.exp (-x^2/2)
def gammaPDF (h : ℝ) := Real.exp (-h)/Real.sqrt (π*h)
theorem hsq_deriv (x : ℝ) : HasDerivAt hsq x x := by
  apply ((hasDerivAt_pow 2 x).div_const 2).congr_deriv;norm_num
theorem hsq_image : hsq '' Set.Ioi 0=Set.Ioi 0 := by
  ext h;constructor
  · rintro ⟨x,hx,rfl⟩;change 0<x at hx;change 0<x^2/2;positivity
  · intro hh;change 0<h at hh;refine ⟨Real.sqrt (2*h),Real.sqrt_pos.mpr (mul_pos two_pos hh),?_⟩
    dsimp [hsq];rw [Real.sq_sqrt (mul_nonneg two_pos.le (le_of_lt hh))];ring
theorem hsq_inj : Set.InjOn hsq (Set.Ioi 0) := by
  intro x hx y hy e;dsimp [hsq] at e
  change 0<x at hx;change 0<y at hy
  exact (sq_eq_sq₀ hx.le hy.le).mp (by linarith)
theorem density_jacobian {x : ℝ} (xp : 0<x) : x*gammaPDF (hsq x)=2*pdf x := by
  dsimp [gammaPDF,hsq,pdf]
  have s : Real.sqrt (π*(x^2/2))=x*Real.sqrt (2*π)/2 := by
    have := Real.sq_sqrt (mul_nonneg Real.pi_pos.le (div_nonneg (sq_nonneg x) two_pos.le))
    have r := Real.sq_sqrt (mul_nonneg two_pos.le Real.pi_pos.le)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [this,congrArg (fun u : ℝ => x^2*u/4) r]
  rw [s];field_simp [xp.ne',(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
theorem square_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hi : Integrable (fun x => pdf x • f (hsq x))) :
    (∫ x, f (hsq x) ∂(gaussianReal 0 1)) = ∫ h : ℝ in Set.Ioi 0,gammaPDF h • f h := by
  have p (x : ℝ) : gaussianPDFReal 0 1 x = pdf x := by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)];simp_rw [p]
  let g := fun x => pdf x • f (hsq x)
  have ev (x : ℝ) : g (-x)=g x := by simp [g,pdf,hsq]
  have left : (∫ x : ℝ in Set.Iic 0,g x) = ∫ x : ℝ in Set.Ioi 0,g x := by
    have h := integral_comp_neg_Ioi (0:ℝ) g
    simp only [neg_zero,ev] at h;exact h.symm
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hsq_deriv x).hasDerivWithinAt) hsq_inj (fun h => gammaPDF h • f h)
  rw [hsq_image] at jac
  change (∫ x : ℝ,g x)=_
  rw [← integral_add_compl measurableSet_Ioi hi,compl_Ioi,left,jac]
  rw [← two_smul ℝ,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  dsimp [g];rw [abs_of_pos ht,smul_smul,smul_smul,density_jacobian ht]
def gammaP (k : ℕ) (h : ℝ) := ∏ i : Fin k, (h - gammaRoot k i)
end Wick
end

/-! ### Dominant -/
noncomputable section
open Complex Real Set Finset Filter Topology
namespace Wick
def gLeft (m : ℕ) := (beforeLast m)^2/2
def gRight (m : ℕ) := (lastRoot m)^2/2
theorem gLeft_pos (m : ℕ) : 0<gLeft m := by dsimp [gLeft];have h:=(boundPair m).1;positivity
theorem gRight_pos (m : ℕ) : 0<gRight m := by dsimp [gRight];have h:=(boundPair m).1.trans (boundPair m).2;positivity
theorem gmax (m : ℕ) (i : Fin (m+2)) : gammaRoot (m+2) i ≤ gRight m := (gammaRoot_inc _).monotone (Fin.le_last i)
theorem gcount (m : ℕ) {h : ℝ} (mem : h∈Set.Ioo (gLeft m) (gRight m)) :
    above (gammaRoot (m+2)) h=1 := by
  classical
  have q : Finset.univ.filter (fun i : Fin (m+2) => h<gammaRoot (m+2) i)={Fin.last (m+1)} := by
    ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hh;by_contra ne
      have l : (i:ℕ)≤ m := by by_contra! n;exact ne (Fin.ext (by change i.val=m+1;omega))
      have q := (gammaRoot_inc (m+2)).monotone (show i≤(⟨m,by omega⟩:Fin (m+2)) from l)
      change gammaRoot (m+2) i≤gLeft m at q
      linarith only [hh,q,mem.1]
    · rintro rfl;exact mem.2
  unfold above;rw [q];simp
def modeAngle {k : ℕ} (j : Fin k) := π*(2*(j.val:ℝ)+1)/(k:ℝ)
def mode (r : Fin k → ℝ) (α L h : ℝ) := Complex.exp (cis α*(L:ℂ)*windB r (h:ℂ))
theorem mode_eval {k : ℕ} [NeZero k] (r : Fin k → ℝ) (α L h : ℝ) :
    mode r α L h=Complex.exp ((L*ampP r h:ℝ)*cis (α+(above r h:ℝ)*π/k)) := by
  rw [mode,windB_real,cis_add];simp [shellPhase,Complex.ofReal_mul];ring_nf
theorem mode_norm {k : ℕ} [NeZero k] (r : Fin k → ℝ) (α L h : ℝ) :
    ‖mode r α L h‖=Real.exp (L*ampP r h*Real.cos (α+(above r h:ℝ)*π/k)) := by
  rw [mode_eval,Complex.norm_exp,Complex.re_ofReal_mul,cis_re]
end Wick
end

/-! ### GapBound -/
noncomputable section
open Complex Real Set Finset Filter Topology
namespace Wick
theorem arm_lower {k : ℕ} [NeZero k] (j : Fin k) : π/(k:ℝ)≤ modeAngle j := by
  dsimp [modeAngle];gcongr;exact (le_mul_iff_one_le_right Real.pi_pos).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) j.val])
theorem arm_rev {k : ℕ} [NeZero k] (j : Fin k) : modeAngle j.rev=2*π-modeAngle j := by
  have a : j.rev.val+j.val+1=k := by rw [Fin.val_rev];omega
  have e : (j.rev.val:ℝ)+(j.val:ℝ)+1=k := by exact_mod_cast a
  unfold modeAngle
  rw [show 2*(j.rev.val:ℝ)+1=2*k-(2*(j.val:ℝ)+1) by linarith only [e]]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne k): (k:ℝ)≠0)] <;> ring
def positiveArm {k : ℕ} (j : Fin k) : Fin k := if modeAngle j≤π then j else j.rev
theorem positive_le {k : ℕ} [NeZero k] (j : Fin k) : modeAngle (positiveArm j)≤π := by
  unfold positiveArm;split_ifs with h
  · exact h
  · rw [arm_rev];linarith
theorem amp_nonneg {k : ℕ} (r : Fin k → ℝ) (x : ℝ) : 0≤ampP r x := by unfold ampP;positivity
end Wick
end

/-! ### ShellMass -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem gamma_nonneg (x : ℝ) : 0≤gammaPDF x := by unfold gammaPDF;positivity
theorem gamma_cont : ContinuousOn gammaPDF (Set.Ioi 0) := by
  intro x hx
  refine (continuous_neg.rexp.continuousAt.div (Real.continuous_sqrt.continuousAt.comp (continuous_const.mul continuous_id).continuousAt) ?_).continuousWithinAt
  exact (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hx)).ne'
theorem gamma_int : IntegrableOn gammaPDF (Set.Ioi (0:ℝ)) := by
  have b:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=1) (by norm_num) one_pos one_pos
  apply IntegrableOn.congr_fun (b.const_mul ((Real.sqrt π)⁻¹)) _ measurableSet_Ioi
  intro x hx;change 0<x at hx;unfold gammaPDF;dsimp only
  rw [Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,Real.rpow_one,neg_one_mul,Real.sqrt_mul Real.pi_pos.le];ring
theorem rho_real {x : ℝ} (xp : 0<x) :
    rho (x:ℂ) = ((π*gammaPDF x:ℝ):ℂ) := by
  have q : 0≤π/x := div_nonneg Real.pi_pos.le xp.le
  rw [rho,←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_div,←Complex.ofReal_cpow q,←Real.sqrt_eq_rpow,←Complex.ofReal_mul]
  congr 1;unfold gammaPDF;rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr xp).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith only [Real.sq_sqrt Real.pi_pos.le]
def mass (s : Set ℝ) := ∫ x:ℝ in s,gammaPDF x
def massMode {k : ℕ} (r : Fin k→ℝ) (α : ℝ) (s : Set ℝ) (z : ℂ) :=
  ∫ x:ℝ in s,(gammaPDF x:ℂ)*Complex.exp (z*(cis α*windB r (x:ℂ)))
theorem massMode_diff {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α : ℝ) {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ}
    (inc : s⊆Set.Ioc 0 R) : Differentiable ℂ (massMode r α s) := by
  let w:=fun x:ℝ => cis α*windB r (x:ℂ)
  let M:=R+∑ i, |r i|
  have cw : ContinuousOn w s := continuousOn_const.mul ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun (x:ℝ) _ => (show 0≤(x:ℂ).im by simp)))
  have cb (x : ℝ) (hx : x∈s) : ‖w x‖≤M := by
    have q:=inc hx
    dsimp [w];rw [norm_mul,cis_norm,one_mul]
    exact (windB_le r _).trans (by simpa [M,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.1] using add_le_add_left q.2 (∑ i,|r i|))
  have gc := gamma_cont.mono (fun _ h => (inc h).1)
  have gi := gamma_int.mono_set (fun _ h => (inc h).1)
  intro z
  let F:=fun (b:ℂ) (x:ℝ) => (gammaPDF x:ℂ)*Complex.exp (b*w x)
  let D:=fun (b:ℂ) (x:ℝ) => w x*F b x
  let T:=max M 0
  let B:=Real.exp ((‖z‖+1)*T)
  have tp : 0≤T := le_max_right _ _
  have wp (x:ℝ) (hx:x∈s) := (cb x hx).trans (le_max_left M 0)
  have cf(b:ℂ) : ContinuousOn (F b) s :=
    (Complex.continuous_ofReal.continuousOn.comp gc (Set.mapsTo_univ _ _)).mul (continuousOn_const.mul cw).cexp
  have bd (b:ℂ) (hb : ‖b‖≤‖z‖+1) (x:ℝ) (hx:x∈s) : ‖F b x‖≤gammaPDF x*B := by
    dsimp [F,B];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _),Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (gamma_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul hb (wp x hx) (norm_nonneg _) (by positivity))
  have fi : IntegrableOn (F z) s := by
    refine (gi.mul_const B).mono' ((cf z).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with x hx;exact bd z (by linarith) x hx
  have n : {b:ℂ|‖b‖<‖z‖+1}∈𝓝 z := IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) (by simp)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun x => T*(gammaPDF x*B)) n
    (Eventually.of_forall (fun b => (cf b).aestronglyMeasurable hs)) fi ((cw.mul (cf z)).aestronglyMeasurable hs) _
    ((gi.mul_const B).const_mul T) (ae_of_all _ (fun x b _ => ?_))).2.differentiableAt
  · filter_upwards [ae_restrict_mem hs] with x hx
    intro b hb;rw [show D b x=w x*F b x from rfl,norm_mul]
    exact mul_le_mul (wp x hx) (bd b (le_of_lt hb) x hx) (norm_nonneg _) tp
  · have d:=(((hasDerivAt_id b).mul_const (w x)).cexp).const_mul (gammaPDF x:ℂ)
    simpa [F,D,mul_comm,mul_left_comm,mul_assoc] using d
end Wick
end

/-! ### WickUpstream.Continuation -/
section
namespace OMA.P_mo_507347_R1_H1
open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped BigOperators NNReal Real
lemma aeval_int_poly_continuous (p : Polynomial ℤ) :
    Continuous (fun x : ℝ => (Polynomial.aeval x p : ℝ)) := by
  have h : (fun x : ℝ => (Polynomial.aeval x p : ℝ)) =
      fun x => (Polynomial.map (Int.castRingHom ℝ) p).eval x := by
    funext x; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact (Polynomial.map (Int.castRingHom ℝ) p).continuous
lemma integrable_gaussianReal_iff_mul_pdf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun y : ℝ => gaussianPDFReal 0 1 y • f y) volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hmeas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have htop : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ := ae_of_all _ (fun _ => gaussianPDF_lt_top)
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]
theorem dGaussPoly(p:Polynomial ℤ):
 Integrable (fun x:ℝ=>(Polynomial.aeval x p:ℝ)) (gaussianReal 0 1):=by
 induction p using Polynomial.induction_on' with
 | add p q ip iq =>
   apply (ip.add iq).congr;filter_upwards with x;exact (map_add (Polynomial.aeval x) p q).symm
 | monomial n a =>
   have idp:MemLp (id:ℝ→ℝ) n (gaussianReal 0 1):=memLp_id_gaussianReal' _ (by simp)
   have ii:Integrable (fun x:ℝ=>x^n) (gaussianReal 0 1):=by
     apply idp.integrable_norm_pow'.mono' ((continuous_id.pow n).aestronglyMeasurable)
     exact ae_of_all _ (fun x=>by simp [norm_pow])
   simp only [Polynomial.aeval_monomial];exact ii.const_mul _
lemma integrable_H_abs_pow(k m:ℕ):
 Integrable (fun x:ℝ=>|OMA.S_mo_507347.H (2*k) x|^m) (gaussianReal 0 1):=by
 have i:=((dGaussPoly ((Polynomial.hermite (2*k))^m)).abs).div_const (Real.sqrt ((2*k).factorial:ℝ)^m)
 simpa only [OMA.S_mo_507347.H,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,map_pow,abs_pow] using i
noncomputable def E_k (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ m / ((k * m).factorial : ℂ)
noncomputable def alpha (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ))
lemma E_k_neg_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    E_k k (-(w ^ k)) = ((k : ℂ)⁻¹) * ∑ j : Fin k, Complex.exp (alpha k j * w) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j : Fin k, Complex.exp (alpha k j * w) =
      ∑' r : ℕ, (alpha k j * w) ^ r / (r.factorial : ℂ) := by
    intro j
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp]
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Summable (fun r : ℕ => (alpha k j * w) ^ r / (r.factorial : ℂ)) := fun j _ =>
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖alpha k j * w‖)
      (fun r => by rw [norm_div, norm_pow, Complex.norm_natCast])
  rw [← Summable.tsum_finsetSum hsum]
  rw [← tsum_mul_left]
  let α₀ : ℂ := Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ))
  have hαj : ∀ j : Fin k, alpha k j = α₀ * ω ^ j.val := by
    intro j
    dsimp [alpha, α₀, ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hα0k : α₀ ^ k = -1 := by
    dsimp [α₀]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_pi_mul_I]
  have hωk : ω ^ k = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hinner : ∀ r : ℕ, (k : ℂ)⁻¹ * ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
      if k ∣ r then (-1 : ℂ) ^ (r / k) * w ^ r / (r.factorial : ℂ) else 0 := by
    intro r
    have hfactor : ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
        (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
      calc ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ)
          = ∑ j : Fin k, (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * (ω ^ r) ^ j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hαj j, mul_pow, mul_pow, ← pow_mul, mul_comm j.val r, pow_mul]
            ring
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j : Fin k, (ω ^ r) ^ j.val := by
            rw [← Finset.mul_sum]
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
            rw [Fin.sum_univ_eq_sum_range]
    rw [hfactor]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      have hωr : ω ^ (k * m) = 1 := by rw [pow_mul, hωk, one_pow]
      have hαr : α₀ ^ (k * m) = (-1 : ℂ) ^ m := by rw [pow_mul, hα0k]
      rw [hωr, hαr, Nat.mul_div_cancel_left m hk]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp [hk0]
    · have hωne : ω ^ r ≠ 1 := by
        intro h1
        dsimp [ω] at h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hEqC : ((r : ℂ) / (k : ℂ)) = (n : ℂ) := by
          have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          have : ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
            calc ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I)
                = (r : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) := by
                  push_cast; ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          exact mul_right_cancel₀ h2 this
        have hEqZ : (r : ℤ) = (k : ℤ) * n := by
          have hC : (r : ℂ) = (k : ℂ) * (n : ℂ) := by
            rwa [div_eq_iff hk0, mul_comm] at hEqC
          exact_mod_cast hC
        have hn0 : 0 ≤ n := by nlinarith
        lift n to ℕ using hn0
        exact hdvd ⟨n, by exact_mod_cast hEqZ⟩
      have hgeom : ∑ j ∈ Finset.range k, (ω ^ r) ^ j = 0 := by
        have hmul := geom_sum_mul (ω ^ r) k
        have hpow : (ω ^ r) ^ k = 1 := by rw [← pow_mul, mul_comm r k, pow_mul, hωk, one_pow]
        rw [hpow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωne)
      rw [hgeom, mul_zero, mul_zero]
  simp_rw [hinner]
  dsimp [E_k]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => k * m.1) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hk h)
  · intro r hr
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hr
    obtain ⟨hdvd, hne⟩ := hr
    obtain ⟨m, rfl⟩ := hdvd
    refine ⟨⟨m, ?_⟩, rfl⟩
    simp only [Function.mem_support, ne_eq]
    intro hzero
    apply hne
    rw [Nat.mul_div_cancel_left m hk]
    rw [show (-w ^ k) ^ m = (-1 : ℂ) ^ m * (w ^ k) ^ m by rw [← mul_pow, neg_one_mul],
      ← pow_mul] at hzero
    exact hzero
  · intro m
    rw [if_pos (dvd_mul_right k m.1), Nat.mul_div_cancel_left m.1 hk]
    rw [show (-w ^ k) ^ m.1 = (-1 : ℂ) ^ m.1 * (w ^ k) ^ m.1 by rw [← mul_pow, neg_one_mul],
      pow_mul]
noncomputable def He_C (k : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (Polynomial.hermite (2 * k))
noncomputable def H_C (k : ℕ) (z : ℂ) : ℂ :=
  He_C k z / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)
lemma H_C_ofReal (k : ℕ) (x : ℝ) :
    H_C k (x : ℂ) = (OMA.S_mo_507347.H (2 * k) x : ℂ) := by
  simp only [H_C, He_C, OMA.S_mo_507347.H, Complex.ofReal_div]
  congr 1
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_pow]
lemma H_C_continuous (k : ℕ) : Continuous (H_C k) := by
  have hdef : H_C k = fun z : ℂ =>
      Polynomial.aeval z (Polynomial.hermite (2 * k)) / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := rfl
  rw [hdef]
  have h : Continuous (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) := by
    have heq : (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) =
        fun z : ℂ => ∑ j ∈ Finset.range (2 * k + 1),
          (((Polynomial.hermite (2 * k)).coeff j : ℤ) : ℂ) * z ^ j := by
      ext z
      rw [Polynomial.aeval_eq_sum_range'
        (lt_of_le_of_lt (Polynomial.natDegree_hermite (n := 2 * k)).le (Nat.lt_succ_self _))]
      congr 1; ext j
      simp [zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow j))
  exact h.div_const _
noncomputable def R_conv (k : ℕ) : ℝ :=
  Real.sqrt ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k
lemma R_conv_pos (k : ℕ) : 0 < R_conv k := by
  dsimp [R_conv]
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (by positivity)
noncomputable def momentC (k m : ℕ) : ℂ :=
  ((∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1) : ℝ) : ℂ)
noncomputable def A_series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1 : ℂ) ^ m * momentC k m / ((k * m).factorial : ℂ)) * z ^ m
end OMA.P_mo_507347_R1_H1
end

/-! ### ProjectODE -/
noncomputable section
open Complex Real Set MeasureTheory ProbabilityTheory Filter Topology
open OMA.P_mo_507347_R1_H1
end

/-! ### ProjectMix -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
def fullMode (k : ℕ) (r : Fin k→ℝ) (L x : ℝ) :=
  ((k:ℂ)⁻¹)* ∑ j:Fin k, mode r (modeAngle j) L x
theorem rc_factor (k : ℕ) (x : ℝ) : R_conv k*OMA.S_mo_507347.H (2*k) x=gammaP k (hsq x) := by
  have p : (P0 (2*k)).eval x=Polynomial.aeval x (Polynomial.hermite (2*k)) := by rw [P0,Polynomial.eval_map,Polynomial.aeval_def];rfl
  have q:=gammaProd k x
  change _=∏ i:Fin k,(x^2/2-gammaRoot k i)
  rw [←q,p,R_conv,OMA.S_mo_507347.H]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne']
theorem root_P_real (r : Fin k→ℝ) (h:ℝ) : P r (h:ℂ) = ((∏ i,(h-r i)):ℝ) := by unfold P;push_cast;rfl
theorem E_real_filter {k : ℕ} [NeZero k] (L x : ℝ) :
    E_k k (-((R_conv k*L^k:ℝ):ℂ)*H_C k (x:ℂ))=fullMode k (gammaRoot k) L (hsq x) := by
  let r:=gammaRoot k
  let v:=windB r ((hsq x:ℝ):ℂ)
  have id : -((R_conv k*L^k:ℝ):ℂ)*H_C k (x:ℂ) = -(((L:ℂ)*v)^k) := by
    rw [H_C_ofReal,mul_pow,show v^k=P r (hsq x:ℂ) by simpa [v] using windB_real_pow r (hsq x),root_P_real,←Complex.ofReal_pow]
    norm_cast
    change -(R_conv k*L^k)*OMA.S_mo_507347.H (2*k) x= -(L^k*gammaP k (hsq x))
    rw [←rc_factor];ring
  rw [id,E_k_neg_pow (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))]
  congr 1;apply Finset.sum_congr rfl;intro i _
  have a : alpha k i=cis (modeAngle i) := by unfold alpha cis modeAngle;rw [mul_comm I]
  rw [a];unfold mode;congr 1;dsimp only [v,r];ring
theorem norm_fullMode {k : ℕ} [NeZero k] (r : Fin k→ℝ) {L x : ℝ} (lp:0≤L) (xp:0≤x) :
    ‖fullMode k r L x‖≤Real.exp (L*(x+∑ i,|r i|)) := by
  let B:=Real.exp (L*(x+∑ i,|r i|))
  have ub(i : Fin k) : ‖mode r (modeAngle i) L x‖≤B := by
    rw [mode,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
    apply mul_le_mul_of_nonneg_left _ lp
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg xp] using windB_le r (x:ℂ)
  have ss: ‖∑ i:Fin k,mode r (modeAngle i) L x‖≤k*B :=
    (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ub i))
  rw [fullMode,norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ss (by positivity)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)),one_mul])
theorem fullMode_cont {k : ℕ} [NeZero k] (r:Fin k→ℝ) (L:ℝ) : Continuous (fullMode k r L) := by
  have w : Continuous (fun x:ℝ=>windB r (x:ℂ)) :=
    continuousOn_univ.mp ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun x _ => (show 0≤(x:ℂ).im by simp)))
  apply continuous_const.mul;apply continuous_finsetSum;intro i _
  exact (continuous_const.mul w).cexp
theorem small_full_integrable {k : ℕ} [NeZero k] (r:Fin k→ℝ) {L:ℝ} (lp:0≤L) (ls:L≤1/2) :
    Integrable (fun x:ℝ => pdf x • fullMode k r L (hsq x)) := by
  let M:=∑ i, |r i|
  let C:=(Real.sqrt (2*π))⁻¹*Real.exp (L*M)
  have cc : Continuous fun x:ℝ => pdf x • fullMode k r L (hsq x) :=
    (show Continuous pdf by unfold pdf;fun_prop).smul ((fullMode_cont r L).comp (by unfold hsq;fun_prop))
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul C).mono' cc.aestronglyMeasurable
  filter_upwards with x
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [pdf];positivity)]
  have sm:=mul_le_mul_of_nonneg_left (norm_fullMode r lp (x:=hsq x) (by dsimp [hsq];positivity)) (show 0≤pdf x by dsimp [pdf];positivity)
  apply sm.trans;dsimp [pdf,hsq,C]
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity);apply Real.exp_le_exp.mpr
  dsimp [M];nlinarith only [mul_le_mul_of_nonneg_right ls (sq_nonneg x)]
end Wick
end

/-! ### Flux -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem mode_cont {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L : ℝ) : Continuous (mode r α L) := by
  have w : Continuous (fun x:ℝ=>windB r (x:ℂ)) :=
    continuousOn_univ.mp ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun x _ => (show 0≤(x:ℂ).im by simp)))
  exact (continuous_const.mul w).cexp
theorem gamma_mode_Ioi {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α : ℝ) {L : ℝ} (lp:0≤L) (lb:L<1) :
    IntegrableOn (fun x:ℝ => (gammaPDF x:ℂ)*mode r α L x) (Set.Ioi 0) := by
  let M:=∑ i, |r i|
  let C:=Real.exp (L*M)/(Real.sqrt π)
  have cp : 0≤C := by unfold C;positivity
  have d:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=1-L) (by norm_num) one_pos (sub_pos.mpr lb)
  have co : ContinuousOn (fun x:ℝ => (gammaPDF x:ℂ)*mode r α L x) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn gamma_cont).mul (mode_cont r α L).continuousOn
  apply (d.const_mul C).mono' (co.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0<x at hx
  have nbd : ‖mode r α L x‖≤Real.exp (L*(x+M)) := by
    rw [mode,Complex.norm_exp];apply Real.exp_le_exp.mpr;apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
    exact mul_le_mul_of_nonneg_left (by simpa [M,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using windB_le r (x:ℂ)) lp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  apply (mul_le_mul_of_nonneg_left nbd (gamma_nonneg x)).trans_eq
  dsimp only [gammaPDF,C];rw [Real.sqrt_mul Real.pi_pos.le,Real.rpow_neg hx.le,←Real.sqrt_eq_rpow,Real.rpow_one]
  field_simp [(Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [←Real.exp_add,←Real.exp_add];congr 1;ring
theorem massMode_int {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {R : ℝ} (inc : s⊆Set.Ioc 0 R) :
    IntegrableOn (fun h:ℝ => (gammaPDF h:ℂ)*mode r α L h) s := by
  let B:=Real.exp (|L| *(R+∑ i, |r i|))
  have gs : s⊆Set.Ioi 0 := fun x hx => (inc hx).1
  have co := (Complex.continuous_ofReal.comp_continuousOn (gamma_cont.mono gs)).mul (mode_cont r α L).continuousOn
  apply ((gamma_int.mono_set gs).mul_const B).mono' (co.aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem hs] with h hh
  change ‖(gammaPDF h:ℂ)*mode r α L h‖≤gammaPDF h*B
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (gamma_nonneg _)
  rw [mode,Complex.norm_exp]
  apply Real.exp_le_exp.mpr;apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (windB_le r _).trans (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inc hh).1] using add_le_add_left (inc hh).2 (∑ i,|r i|))
theorem massMode_as_integral {k : ℕ} (r : Fin k→ℝ) (α L : ℝ) (s : Set ℝ) :
    massMode r α s (L:ℂ) = ∫ x:ℝ in s, (gammaPDF x:ℂ)*mode r α L x := by
  unfold massMode mode;congr 1;ext x;congr 2;ring
theorem gamma_tail_eq {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L a : ℝ) (ap:0<a) :
    (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis α) (x:ℂ)) =
      (π:ℂ)*(∫ x:ℝ in Set.Ioi a,(gammaPDF x:ℂ)*mode r α L x) := by
  rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  dsimp only;rw [integrand,rho_real (ap.trans hx),mode,Complex.ofReal_mul];ring_nf
theorem mode_fold_re {k : ℕ} [NeZero k] (r : Fin k→ℝ) (j : Fin k) (L h : ℝ) (hr : ∀ i,r i≤h) :
    (mode r (modeAngle j) L h).re=(mode r (modeAngle (positiveArm j)) L h).re := by
  have z : above r h=0 := by simp [above,Finset.filter_eq_empty_iff.mpr (fun i _ => not_lt.mpr (hr i))]
  unfold positiveArm
  split_ifs with hj
  · rfl
  · rw [arm_rev,mode_eval,mode_eval,z];simp only [Nat.cast_zero,zero_mul,zero_div,add_zero,Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re]
    have im(θ:ℝ) : (cis θ).im=Real.sin θ := by simp [cis,Complex.exp_im]
    simp [im,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
end Wick
end

/-! ### IntegralGap -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem integral_compact_sum {k : ℕ} [NeZero k] (r:Fin k→ℝ) (L R : ℝ) :
    (∑ j:Fin k,massMode r (modeAngle j) (Set.Ioc 0 R) (L:ℂ)).re =
      ∫ x:ℝ in Set.Ioc 0 R,gammaPDF x*∑ j:Fin k,(mode r (modeAngle j) L x).re := by
  let s:=Set.Ioc (0:ℝ) R
  let f:=fun (j:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (modeAngle j) L x
  have h(j:Fin k):IntegrableOn (f j) s := massMode_int r _ _ measurableSet_Ioc (fun _ h => h)
  simp_rw [massMode_as_integral];rw [←integral_finsetSum Finset.univ (fun j _ => h j)]
  change RCLike.re (∫ x in s,∑ j:Fin k,f j x) = _
  rw [←integral_re (integrable_finsetSum _ (fun j _ => h j))]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x _
  change (∑ j:Fin k,f j x).re=_
  simp [f,Complex.re_sum,Finset.mul_sum]
end Wick
end

/-! ### Split -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem int_split {a b : ℝ} (ab : a≤b) {f:ℝ→ℂ} (h : IntegrableOn f (Set.Ioi a)) :
    (∫ x:ℝ in Set.Ioi a,f x)=(∫ x:ℝ in Set.Ioc a b,f x)+(∫ x:ℝ in Set.Ioi b,f x) := by
  have e:=setIntegral_union (f:=f) (s:=Set.Ioc a b) (t:=Set.Ioi b) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set (fun _ hc => hc.1)) (h.mono_set (Set.Ioi_subset_Ioi ab))
  rwa [Set.Ioc_union_Ioi_eq_Ioi ab] at e
theorem normed_full {k : ℕ} [NeZero k] (r : Fin k→ℝ) {L : ℝ} (lp:0≤L) (ls:L<1) :
    (∫ x:ℝ in Set.Ioi 0,gammaPDF x • fullMode k r L x) =
      (k:ℂ)⁻¹*∑ j:Fin k, ∫ x:ℝ in Set.Ioi 0,(gammaPDF x:ℂ)*mode r (modeAngle j) L x := by
  rw [←integral_finsetSum Finset.univ (fun j _=>gamma_mode_Ioi r (modeAngle j) lp ls),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x _
  simp only [fullMode,Complex.real_smul,←Finset.mul_sum];ring
end Wick
end

/-! ### AllParameter -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem re_analytic_real {f:ℂ→ℂ} {x:ℝ} (h:AnalyticAt ℂ f (x:ℂ)) :
    AnalyticAt ℝ (fun x:ℝ => (f (x:ℂ)).re) x :=
  (Complex.reCLM.analyticAt _).comp (h.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
end Wick
end

/-! ### PhaseRank -/
noncomputable section
open Real Set Finset
namespace Wick
theorem gapless_rank {k : ℕ} (g : Fin k → ℕ) (hg : StrictMono g)
    (down : ∀ i j,j<g i → ∃ e,g e=j) (i : Fin k) : g i=i.val := by
  have gen (j : ℕ) : ∀ hj:j<k,g ⟨j,hj⟩=j := by
    induction j with
    | zero =>
      intro hj
      by_contra h
      obtain ⟨e,he⟩ := down ⟨0,hj⟩ 0 (Nat.pos_of_ne_zero h)
      have le := hg.monotone (show (⟨0,hj⟩:Fin k)≤e from Nat.zero_le _)
      omega
    | succ j ih =>
      intro hj
      let a : Fin k := ⟨j,by omega⟩
      let b : Fin k := ⟨j+1,hj⟩
      have ha : g a=j := ih a.isLt
      have ab := hg (show a<b from Nat.lt_succ_self _)
      have ge : j+1 ≤ g b := by omega
      by_contra hn
      have ne : g b ≠ j+1 := hn
      obtain ⟨e,he⟩ := down b (j+1) (by omega)
      have ae := hg.lt_iff_lt.mp (show g a<g e by omega)
      have eb := hg.lt_iff_lt.mp (show g e<g b by omega)
      change j<e.val at ae;change e.val<j+1 at eb;omega
  exact gen i.val i.isLt
def halfPhase (j : ℕ) := (2*(j:ℝ)+1)*π/2
theorem halfPhase_inc : StrictMono halfPhase := by
  intro i j ij;have h : (i:ℝ)<j := by exact_mod_cast ij
  dsimp [halfPhase];nlinarith only [mul_pos (sub_pos.mpr h) Real.pi_pos]
theorem halfPhase_pos (j : ℕ) : 0<halfPhase j := by dsimp [halfPhase];positivity
theorem cos_halfPhase (j : ℕ) : Real.cos (halfPhase j)=0 := by
  apply Real.cos_eq_zero_iff.mpr;exact ⟨j,by simp [halfPhase]⟩
theorem halfPhase_exists {y : ℝ} (hy : 0<y) (hc : Real.cos y=0) : ∃ j : ℕ,y=halfPhase j := by
  obtain ⟨m,hm⟩ := Real.cos_eq_zero_iff.mp hc
  have mp : 0≤ m := by
    by_contra! hn
    have m1 : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith only [hm,hy,mul_nonpos_of_nonpos_of_nonneg (show 2*(m:ℝ)+1≤0 by linarith) Real.pi_pos.le]
  lift m to ℕ using mp with n
  exact ⟨n,by simpa [halfPhase] using hm⟩
theorem positive_cos_zero_iff {k : ℕ} (hk : 0<k) (x : ℝ) (hx : 0<x) :
    Real.cos (phase (2*k-1) x)=0 ↔ ∃ i : Fin k,posroot k i=x := by
  have h := hermite_phase k hk x
  have z : (P0 (2*k)).eval x=0 ↔ Real.cos (phase (2*k-1) x)=0 := by
    have a := (amp_pos (2*k-1) x).ne'
    have b := (amp_pos (2*k-1) 0).ne'
    have c := hermite_nonzero_zero k
    constructor
    · intro he;rw [he,mul_zero] at h
      simpa [a,b,c] using h.symm
    · intro he;rw [he,mul_zero] at h;exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  rw [← z]
  constructor
  · intro h
    have mem := (pr_mem k x).mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Pmonic _).ne_zero).mpr h),hx⟩
    obtain ⟨i,hi⟩ := ((pr k).orderIsoOfFin (pr_card k)).surjective ⟨x,mem⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (Polynomial.mem_roots (Pmonic _).ne_zero).mp (Multiset.mem_toFinset.mp ((pr_mem k _).mp ((pr k).orderEmbOfFin_mem _ i)).1)
theorem hermite_phase_rank {k : ℕ} (i : Fin k) : phase (2*k-1) (posroot k i) = halfPhase i.val := by
  have hk : 0<k := Nat.zero_lt_of_lt i.isLt
  let T := phase (2*k-1)
  have T0 : T 0=0 := by simp [T,phase]
  have ti : StrictMono T := phase_inc _
  have tc : Continuous T := continuous_iff_continuousAt.mpr (fun x => (phase_d _ x).continuousAt)
  have rz (j : Fin k) : Real.cos (T (posroot k j))=0 := (positive_cos_zero_iff hk _ (posroot_pos _)).mpr ⟨j,rfl⟩
  have ex (j : Fin k) := halfPhase_exists (T0 ▸ ti (posroot_pos j) : 0 < T (posroot k j)) (rz j)
  choose g hg using ex
  have gm : StrictMono g := by
    intro a b ab;apply halfPhase_inc.lt_iff_lt.mp;rw [← hg,← hg];exact ti ((posroot k).strictMono ab)
  have down (j : Fin k) (m : ℕ) (mj : m<g j) : ∃ e,g e=m := by
    have less := halfPhase_inc mj
    rw [← hg] at less
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (posroot_pos j).le tc.continuousOn
      (show halfPhase m∈Set.Icc (T 0) (T (posroot k j)) from ⟨by rw [T0];exact (halfPhase_pos m).le,less.le⟩)
    have xp := ti.lt_iff_lt.mp (show T 0<T x by rw [T0,hx];exact halfPhase_pos m)
    have z := (positive_cos_zero_iff hk x xp).mp (by change Real.cos (T x)=0;rw [hx];exact cos_halfPhase m)
    obtain ⟨e,he⟩ := z
    exact ⟨e,halfPhase_inc.injective (by rw [← hg,he,hx])⟩
  exact (hg i).trans (congrArg halfPhase (gapless_rank g gm down i))
end Wick
end

/-! ### LobeMass -/
noncomputable section
open Real Set Filter Topology
namespace Wick
def coord (n : ℕ) := Function.invFun (phase n)
theorem coord_of_phase (n : ℕ) (x : ℝ) : coord n (phase n x)=x := Function.leftInverse_invFun (phase_inc n).injective x
theorem vel_cont (n : ℕ) : Continuous (vel n) := continuous_const.div₀ (continuous_iff_continuousAt.mpr fun x => (Sd n x).continuousAt) fun x => (Spos n x).ne'
theorem coord_d (n : ℕ) (x : ℝ) : HasStrictDerivAt (coord n) (vel n x)⁻¹ (phase n x) := by
  have h : HasStrictDerivAt (phase n) (vel n x) x :=
    intervalIntegral.integral_hasStrictDerivAt_right ((vel_cont n).intervalIntegrable 0 x)
      ((vel_cont n).stronglyMeasurableAtFilter _ _) (vel_cont n).continuousAt
  exact h.to_local_left_inverse (div_pos (W0pos n) (Spos n x)).ne' (Eventually.of_forall (coord_of_phase n))
def density (k : ℕ) (p x : ℝ) := Real.exp (-x^2/2)*|(P0 (2*k)).eval x|^p
def fac (k : ℕ) (p : ℝ) := (|(P0 (2*k)).eval 0|/amp (2*k-1) 0)^p / W0 (2*k-1)
def envelopeMass (n : ℕ) (p s : ℝ) := |Real.cos s|^p * weight n (p/2+1) ((p-2)/4) (coord n s)
theorem fac_pos (k : ℕ) (p : ℝ) : 0 < fac k p := div_pos
  (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr (hermite_nonzero_zero k)) (amp_pos _ _)) _) (W0pos _)
theorem weight_ct (n : ℕ) (p x : ℝ) : ContinuousAt (weight n (p/2+1) ((p-2)/4)) x := by
  have h := (Sd n x).continuousAt
  exact (h.rpow_const (Or.inl (Spos n x).ne')).mul (by fun_prop)
theorem mass_ct (n : ℕ) (p : ℝ) (hp : 0≤p) (x : ℝ) : ContinuousAt (envelopeMass n p) (phase n x) := by
  have C := (coord_d n x).hasDerivAt.continuousAt
  exact (Real.continuous_cos.continuousAt.abs.rpow_const (Or.inr hp)).mul ((weight_ct n p _).comp C)
theorem density_chain (k : ℕ) (hk : 0<k) (p x : ℝ) :
    density k p x = fac k p * (envelopeMass (2*k-1) p (phase (2*k-1) x)*vel (2*k-1) x) := by
  let n := 2*k-1
  have hr := congrArg abs (hermite_phase k hk x)
  simp only [abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_pos (amp_pos _ _)] at hr
  have he : |(P0 (2*k)).eval x| = (Real.exp (x^2/4) * (|(P0 (2*k)).eval 0|/amp n 0)) * (amp n x * |Real.cos (phase n x)|) := by
    have m := congrArg (fun z : ℝ => Real.exp (x^2/4)*z) hr
    rw [← mul_assoc,← Real.exp_add,show x^2/4 + -x^2/4=0 by ring,Real.exp_zero,one_mul] at m
    dsimp [n] at *;linarith only [m]
  have hc : 0≤|(P0 (2*k)).eval 0| / amp n 0 := div_nonneg (abs_nonneg _) (amp_pos _ _).le
  have sc := Spos n x
  have ac := (amp_pos n x).le
  have apow : (amp n x)^p=(S n x)^(p/2) := by
    rw [amp,Real.sqrt_eq_rpow,← Real.rpow_mul sc.le,show (1/2:ℝ)*p=p/2 by ring]
  have ex : Real.exp (-x^2/2)*(Real.exp (x^2/4))^p=Real.exp ((p-2)/4*x^2) := by
    rw [← Real.exp_mul,← Real.exp_add];congr 1;ring
  change Real.exp (-x^2/2)*|(P0 (2*k)).eval x|^p = _;rw [he]
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le hc) (mul_nonneg ac (abs_nonneg _)),
      Real.mul_rpow (Real.exp_pos _).le hc,Real.mul_rpow ac (abs_nonneg _),apow]
  simp only [envelopeMass,coord_of_phase,weight,fac,vel,← show n=2*k-1 from rfl,Real.rpow_add sc,Real.rpow_one]
  rw [← ex];field_simp [(W0pos n).ne',sc.ne']
theorem lobe_integral (k : ℕ) (hk : 0<k) (p a b : ℝ) (hp : 0≤p) :
    (∫ x:ℝ in a..b,density k p x)=fac k p * ∫ s:ℝ in phase (2*k-1) a..phase (2*k-1) b,envelopeMass (2*k-1) p s := by
  let n:=2*k-1
  have ct : ContinuousOn (envelopeMass n p) (phase n '' Set.uIcc a b) := by
    rintro _ ⟨x,_,rfl⟩;exact (mass_ct n p hp x).continuousWithinAt
  have c := intervalIntegral.integral_comp_mul_deriv' (fun x (_:x∈Set.uIcc a b) => phase_d n x) (vel_cont n).continuousOn ct
  calc _ = ∫ x:ℝ in a..b,fac k p*(envelopeMass n p (phase n x)*vel n x) :=
         intervalIntegral.integral_congr (fun x _ => density_chain k hk p x)
       _ = _ := by rw [intervalIntegral.integral_const_mul];exact congrArg (fun v => fac k p*v) c
theorem weight_mono (n : ℕ) {α β x y : ℝ} (ha : 0≤α) (hb : 0≤β) (hx : 0≤x) (xy : x≤y) :
    weight n α β x ≤ weight n α β y := by
  apply mul_le_mul (Real.rpow_le_rpow (Spos n x).le (S_mono n hx (hx.trans xy) xy) ha)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx xy _) hb))
    (Real.exp_pos _).le (Real.rpow_nonneg (Spos n y).le _)
def Wphase (n : ℕ) (p s : ℝ) := weight n (p/2+1) ((p-2)/4) (coord n |s|)
def window (k j : ℕ) (p t : ℝ) := |Real.cos t|^p * Wphase (2*k-1) p (t+j*π)
def lobe (k j : ℕ) (p : ℝ) := ∫ t : ℝ in -(π/2)..π/2,window k j p t
theorem window_in_range {k j : ℕ} (jk:j<k) {t:ℝ} (ht:t∈Set.Icc (-(π/2)) (π/2)) :
    |t+j*π| ∈ Set.range (phase (2*k-1)) := by
  let i : Fin k := ⟨j,jk⟩
  have e := hermite_phase_rank i
  have T0 : phase (2*k-1) 0=0 := by simp [phase]
  have b : |t+(j:ℝ)*π|≤halfPhase j := by
    rw [abs_le];dsimp [halfPhase]
    have g:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) Real.pi_pos.le
    constructor <;> linarith only [ht.1,ht.2,g]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (posroot_pos i).le
    (fun x _ => (phase_d (2*k-1) x).continuousAt.continuousWithinAt)
    (show |t+(j:ℝ)*π|∈Set.Icc (phase (2*k-1) 0) (phase (2*k-1) (posroot k i)) from
      ⟨by rw [T0];exact abs_nonneg _,by rw [e];exact b⟩)
  exact ⟨x,hx⟩
theorem coord_pos_of_range (n : ℕ) {s : ℝ} (hs : s ∈ Set.range (phase n)) (sp : 0≤ s) : 0≤coord n s := by
  have e := Function.invFun_eq hs
  apply (phase_inc n).le_iff_le.mp
  simpa [phase,coord] using (show phase n 0≤phase n (Function.invFun (phase n) s) by rw [e];simpa [phase])
theorem window_integrable {k j : ℕ} (jk : j<k) (p : ℝ) (hp : 0≤p) :
    IntervalIntegrable (window k j p) MeasureTheory.volume (-(π/2)) (π/2) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π/2)≤π/2)]
  intro t ht
  obtain ⟨x,hx⟩ := window_in_range jk ht
  have C : ContinuousAt (coord (2*k-1)) |t+j*π| := hx ▸ (coord_d (2*k-1) x).hasDerivAt.continuousAt
  have D : ContinuousAt (fun u : ℝ => |u+(j:ℝ)*π|) t := by fun_prop
  have E := (weight_ct (2*k-1) p _).comp (f:=fun u : ℝ => coord (2*k-1) |u+j*π|) (C.comp (f:=fun u : ℝ => |u+j*π|) D)
  exact ((Real.continuous_cos.continuousAt.abs.rpow_const (Or.inr hp)).mul E).continuousWithinAt
theorem lobe_le_succ {k j : ℕ} (jk : j+1<k) (p : ℝ) (hp : 2≤p) : lobe k j p ≤ lobe k (j+1) p := by
  have p0 : 0≤p := by linarith
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (window_integrable (by omega : j<k) p p0) (window_integrable jk p p0)
  intro t ht
  let S := fun i : ℕ => |t+(i:ℝ)*π|
  let n:=2*k-1
  have E (i : ℕ) (ik : i<k) : phase n (coord n (S i))=S i := Function.invFun_eq (window_in_range ik ht)
  have Z : 0≤coord n (S j) := coord_pos_of_range n (window_in_range (by omega:j<k) ht) (abs_nonneg _)
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) Real.pi_pos.le
  have z : 0≤t+((j:ℝ)+1)*π := by nlinarith only [ht.1,q,Real.pi_pos]
  have sm : S j≤S (j+1) := by
    dsimp [S];push_cast;rw [abs_of_nonneg z,abs_le];constructor <;> linarith only [ht.1,q,Real.pi_pos]
  have co := (phase_inc n).le_iff_le.mp (show phase n (coord n (S j))≤phase n (coord n (S (j+1))) by rw [E _ (by omega),E _ jk];exact sm)
  exact mul_le_mul_of_nonneg_left (weight_mono n (by linarith : 0≤p/2+1) (by linarith : 0≤(p-2)/4) Z co) (Real.rpow_nonneg (abs_nonneg _) _)
theorem bounded_lobe_eq {k j : ℕ} (jk : j+1<k) (p : ℝ) (hp : 0≤p) :
    (∫ x:ℝ in (posroot k ⟨j,by omega⟩)..(posroot k ⟨j+1,jk⟩),density k p x)=fac k p*lobe k (j+1) p := by
  let n:=2*k-1
  rw [lobe_integral k (by omega) _ _ _ hp,hermite_phase_rank,hermite_phase_rank]
  congr 1
  have tr := intervalIntegral.integral_comp_add_right (f:=envelopeMass n p) (a:= -(π/2)) (b:=π/2) (((j+1:ℕ):ℝ)*π)
  have lo : -(π/2)+((j+1:ℕ):ℝ)*π=halfPhase j := by dsimp [halfPhase];push_cast;ring
  have hi : π/2+((j+1:ℕ):ℝ)*π=halfPhase (j+1) := by dsimp [halfPhase];ring
  change (∫ s:ℝ in halfPhase j..halfPhase (j+1),envelopeMass n p s) = _
  rw [← lo,← hi,← tr]
  apply intervalIntegral.integral_congr;intro t ht
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
  have H : 0≤t+((j+1:ℕ):ℝ)*π := by push_cast;nlinarith only [ht.1,Real.pi_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) Real.pi_pos.le]
  simp only [envelopeMass,window,Wphase,abs_of_nonneg H,Real.cos_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,n]
theorem center_lobe_eq {k : ℕ} (hk : 0<k) (p : ℝ) (hp : 0≤p) :
    2*(∫ x:ℝ in 0..(posroot k ⟨0,hk⟩),density k p x)=fac k p*lobe k 0 p := by
  let n:=2*k-1
  rw [lobe_integral k hk _ _ _ hp,hermite_phase_rank]
  have z : halfPhase 0=π/2 := by simp [halfPhase]
  have t0 : phase n 0=0 := by simp [phase]
  change 2*(fac k p*∫ s:ℝ in phase n 0..halfPhase 0,envelopeMass n p s)=_
  rw [z,t0]
  have w := window_integrable (j:=0) hk p hp
  have e (t:ℝ) : window k 0 p (-t)=window k 0 p t := by simp [window,Wphase]
  have lo : -(π/2) ≤ (0:ℝ) := by linarith [Real.pi_pos]
  have hi : (0:ℝ) ≤ π/2 := by linarith [Real.pi_pos]
  have w1 := (w.mono_set (show Set.uIcc (-(π/2)) (0:ℝ) ⊆ Set.uIcc (-(π/2)) (π/2) by rw [Set.uIcc_of_le lo,Set.uIcc_of_le (lo.trans hi)];exact Set.Icc_subset_Icc_right hi))
  have w2 := (w.mono_set (show Set.uIcc 0 (π/2) ⊆ Set.uIcc (-(π/2)) (π/2) by rw [Set.uIcc_of_le hi,Set.uIcc_of_le (lo.trans hi)];exact Set.Icc_subset_Icc_left lo))
  have c := intervalIntegral.integral_add_adjacent_intervals w1 w2
  have even := intervalIntegral.integral_comp_neg (f:=window k 0 p) (a:=0) (b:=π/2)
  simp only [e,neg_zero] at even
  rw [← even] at c
  have r : (∫ s:ℝ in 0..π/2,window k 0 p s)=∫ s:ℝ in 0..π/2,envelopeMass n p s := by
    apply intervalIntegral.integral_congr;intro s hs;rw [Set.uIcc_of_le hi] at hs
    simp [n,window,Wphase,envelopeMass,abs_of_nonneg hs.1]
  rw [r] at c;dsimp [lobe];rw [← c];ring
end Wick
end

/-! ### GammaWindow -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem hsq_window {a b:ℝ} (a0:0≤a) (ab:a≤b) : hsq '' Ioc a b=Ioc (hsq a) (hsq b) := by
  ext h;constructor
  · rintro ⟨x,⟨ax,bx⟩,rfl⟩;dsimp [hsq];constructor
    · nlinarith only [mul_pos (sub_pos.mpr ax) (show 0<x+a by linarith only [ax,a0])]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr bx) (show 0≤b+x by linarith only [a0,ax,bx])]
  · rintro ⟨ha,hb⟩
    have hp:0<h:=lt_of_le_of_lt (by dsimp [hsq];positivity) ha
    let x:=Real.sqrt (2*h)
    have xp:0≤x:=Real.sqrt_nonneg _
    have sq:x^2=2*h:=Real.sq_sqrt (by positivity)
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · dsimp [hsq] at ha;exact (sq_lt_sq₀ a0 xp).mp (by linarith)
    · dsimp [hsq] at hb;exact (sq_le_sq₀ xp (a0.trans ab)).mp (by linarith)
    · dsimp [hsq];linarith
def scaleMoment (k n:ℕ):ℝ:=2*(Real.sqrt (2*π))⁻¹/(2^k:ℝ)^n
theorem scaleMoment_pos (k n:ℕ):0< scaleMoment k n:=by unfold scaleMoment;positivity
theorem gamma_moment_window (k n:ℕ) {a b:ℝ} (a0:0≤a) (ab:a≤b) :
    (∫ h:ℝ in Ioc (hsq a) (hsq b),gammaPDF h*|gammaP k h|^n)=
      scaleMoment k n*(∫ x:ℝ in a..b,density k (n:ℝ) x) := by
  let S:=Ioc a b
  have inj:InjOn hsq S:=hsq_inj.mono fun _ h => a0.trans_lt h.1
  have jac:=integral_image_eq_integral_abs_deriv_smul (s:=S) measurableSet_Ioc
    (fun x _ => (hsq_deriv x).hasDerivWithinAt) inj (fun h:ℝ=>gammaPDF h*|gammaP k h|^n)
  rw [show hsq '' S=Ioc (hsq a) (hsq b) from hsq_window a0 ab] at jac
  rw [jac,intervalIntegral.integral_of_le ab,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
  have xp:=a0.trans_lt hx.1
  have eq:gammaP k (hsq x)=(P0 (2*k)).eval x/2^k:=(gammaProd k x).symm
  change |x| • (gammaPDF (hsq x)*|gammaP k (hsq x)|^n)=scaleMoment k n*density k (n:ℝ) x
  rw [abs_of_pos xp,smul_eq_mul,←mul_assoc,density_jacobian xp,eq,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
  simp only [density,Real.rpow_natCast,pdf,scaleMoment,div_pow];ring
theorem gamma_lobe_step (k n j:ℕ) (jk:j+1<k) :
    (∫ h:ℝ in Ioc (gammaRoot k ⟨j,by omega⟩) (gammaRoot k ⟨j+1,jk⟩),gammaPDF h*|gammaP k h|^n)=
      scaleMoment k n*fac k n*lobe k (j+1) n := by
  rw [show gammaRoot k ⟨j,by omega⟩=hsq (posroot k ⟨j,by omega⟩) from rfl,
     show gammaRoot k ⟨j+1,jk⟩=hsq (posroot k ⟨j+1,jk⟩) from rfl,
     gamma_moment_window _ _ (posroot_pos _).le ((posroot k).monotone (by exact Nat.le_succ _)),
     bounded_lobe_eq jk _ (Nat.cast_nonneg n)];ring
end Wick
end

/-! ### SmallFlux -/
noncomputable section
open Complex Real Filter Set Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
end

/-! ### DirectSignal -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
end

/-! ### DirectTail -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
end

/-! ### CubicMoments -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem int_gamma_cont {f:ℝ→ℝ} (fc:Continuous f) {a b:ℝ} (a0:0≤a) :
    IntegrableOn (fun x=>gammaPDF x*f x) (Ioc a b) := by
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a b) fc.continuousOn
  have gs:Ioc a b⊆Ioi 0:=fun x hx=>a0.trans_lt hx.1
  apply ((gamma_int.mono_set gs).mul_const C).mono' (((gamma_cont.mono gs).mul fc.continuousOn).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg x)]
  exact mul_le_mul_of_nonneg_left (hC x ⟨hx.1.le,hx.2⟩) (gamma_nonneg _)
end Wick
end

/-! ### AllCompactMoments -/
noncomputable section
open Real Set Finset Filter Topology MeasureTheory
namespace Wick
def hcut(k j:ℕ):ℝ:=if h:0<j ∧ j≤k then gammaRoot k ⟨j-1,by omega⟩ else 0
theorem hcut_zero(k:ℕ):hcut k 0=0:=by simp [hcut]
theorem hcut_succ {k j:ℕ}(hj:j<k):hcut k (j+1)=gammaRoot k ⟨j,hj⟩:=by simp [hcut,hj]
theorem hcut_nn(k j:ℕ):0≤hcut k j:=by unfold hcut;split_ifs;exact (gammaRoot_pos _).le;exact le_rfl
theorem hcut_step {k j:ℕ}(jk:j<k):hcut k j≤hcut k (j+1):=by
  rw [hcut_succ jk]
  cases j with
  | zero=>rw [hcut_zero];exact (gammaRoot_pos _).le
  | succ i=>rw [hcut_succ (by omega)];exact (gammaRoot_inc _).monotone (by exact Nat.le_succ i)
def lobeAbs (k n j:ℕ):ℝ:=∫ h:ℝ in Set.Ioc (hcut k j) (hcut k (j+1)),gammaPDF h*|gammaP k h|^n
def lobeSign (k n j:ℕ):ℝ:=∫ h:ℝ in Set.Ioc (hcut k j) (hcut k (j+1)),gammaPDF h*(-gammaP k h)^n
theorem lobeAbs_nn (k n j:ℕ):0≤lobeAbs k n j:=by
  apply setIntegral_nonneg measurableSet_Ioc;exact fun x _=> mul_nonneg (gamma_nonneg x) (pow_nonneg (abs_nonneg _) n)
theorem lobeAbs_middle {k j:ℕ}(hj:j+1<k)(n:ℕ):lobeAbs k n (j+1)=scaleMoment k n*fac k n*lobe k (j+1) n:=by
  rw [lobeAbs,hcut_succ hj,hcut_succ (by omega)];exact gamma_lobe_step _ _ _ hj
theorem lobeAbs_zero {k:ℕ}(hk:0<k)(n:ℕ):2*lobeAbs k n 0=scaleMoment k n*fac k n*lobe k 0 n:=by
  rw [lobeAbs,hcut_zero,hcut_succ hk]
  have e:=gamma_moment_window k n (a:=0) (b:=posroot k ⟨0,hk⟩) le_rfl (posroot_pos _).le
  rw [show hsq 0=0 by norm_num [hsq]] at e
  change (∫ h:ℝ in Set.Ioc 0 (gammaRoot k ⟨0,hk⟩),gammaPDF h*|gammaP k h|^n)=_ at e
  rw [e];linear_combination scaleMoment k n * center_lobe_eq hk (n:ℝ) (Nat.cast_nonneg _)
theorem lobeAbs_monotone {k j n:ℕ}(jk:j+1<k)(hn:2≤n):lobeAbs k n j≤lobeAbs k n (j+1):=by
  have l:=lobe_le_succ jk (n:ℝ) (by exact_mod_cast hn)
  have pair:=mul_le_mul_of_nonneg_left l (mul_nonneg (scaleMoment_pos k n).le (fac_pos k n).le)
  rw [lobeAbs_middle jk]
  cases j with
  | zero=>have e:=lobeAbs_zero (k:=k) (by omega) n;linarith only [pair,e,lobeAbs_nn k n 0]
  | succ i=>rw [lobeAbs_middle (by omega)];exact pair
theorem poly_lobe_sign {k j:ℕ}(jk:j<k){x:ℝ}(hx:x∈Set.Ioc (hcut k j) (hcut k (j+1))):
    gammaP k x=(-1:ℝ)^(k-j)*|gammaP k x|:=by
  let j':Fin k:=⟨j,jk⟩
  have lo(i:Fin k)(ih:i.val<j):gammaRoot k i≤x:=by
    cases j with
    | zero=>omega
    | succ q=>
      have cut:gammaRoot k ⟨q,by omega⟩≤x:=by simpa only [hcut_succ (by omega:q<k)] using hx.1.le
      exact ((gammaRoot_inc k).monotone (show i≤(⟨q,by omega⟩:Fin k) by change i.val≤q;omega)).trans cut
  have hi(i:Fin k)(ih:j≤ i.val):x≤gammaRoot k i:=(by simpa only [hcut_succ jk] using hx.2 : x≤gammaRoot k j').trans
    ((gammaRoot_inc k).monotone ih)
  have eq(i:Fin k):x-gammaRoot k i=(if i<j' then (1:ℝ) else -1)*|x-gammaRoot k i|:=by
    split_ifs with h
    · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (lo i h))]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hi i (le_of_not_gt h)))];ring
  have ss:(Finset.univ.filter (fun i:Fin k=>¬i<j'))=Finset.Ici j':=by ext i;simp
  have sg:(∏ i:Fin k,(if i<j' then (1:ℝ) else -1))=(-1:ℝ)^(k-j):=by
    rw [Finset.prod_ite,ss];simp [Fin.card_Ici,j']
  unfold gammaP
  calc (∏ i:Fin k,(x-gammaRoot k i))=∏ i:Fin k,((if i<j' then (1:ℝ) else -1)*|x-gammaRoot k i|):=Finset.prod_congr rfl (fun i _=>eq i)
       _ = _:=by rw [Finset.prod_mul_distrib,sg,Finset.abs_prod]
theorem lobeSign_lower {k j:ℕ}(hj:j<k) (n:ℕ):
    (if (k-j)%2=1 then lobeAbs k n j else -lobeAbs k n j)≤lobeSign k n j:=by
  split_ifs with hp
  · apply le_of_eq;apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
    have odd:Odd (k-j):=Nat.odd_iff.mpr hp
    have p:=poly_lobe_sign hj hx
    rw [odd.neg_one_pow] at p
    dsimp only;rw [show -(gammaP k x)=|gammaP k x| by linarith only [p]]
  · unfold lobeAbs lobeSign;rw [←integral_neg]
    let f:=gammaP k
    have c:Continuous f:=by unfold f gammaP;fun_prop
    apply setIntegral_mono_on (int_gamma_cont (c.abs.pow n) (hcut_nn k j)).neg (int_gamma_cont (c.neg.pow n) (hcut_nn k j)) measurableSet_Ioc
    intro x _;change -(gammaPDF x*|gammaP k x|^n)≤gammaPDF x*(-gammaP k x)^n;rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_pow] using neg_abs_le ((-gammaP k x)^n)) (gamma_nonneg x)
theorem alternating_sum_nn (a:ℕ→ℝ) (q:ℕ) (nn:∀ j:ℕ,0≤a j)(inc:∀ j:ℕ,j+1<q → a j≤a (j+1)):
    0≤∑ j∈Finset.range q,if (q-j)%2=1 then a j else -a j:=by
  induction q using Nat.twoStepInduction with
  | zero=> simp
  | one=> simpa using nn 0
  | more n ih _=>
    have prev:=ih (fun j hj=>inc j (by omega))
    have eq: (∑ j∈Finset.range n,if (n+2-j)%2=1 then a j else -a j)=∑ j∈Finset.range n,if (n-j)%2=1 then a j else -a j:=by
      apply Finset.sum_congr rfl;intro j hj
      have h:=Finset.mem_range.mp hj
      rw [show (n+2-j)%2=(n-j)%2 by omega]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,eq]
    simp only [show n+2-n=2 by omega,show n+2-(n+1)=1 by omega]
    norm_num;linarith only [prev,inc n (by omega)]
end Wick
end

/-! ### CubicExterior -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
end

/-! ### CubicBase -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem normal_moment (k n:ℕ):
    R_conv k^n*(momentC k n).re=∫ x:ℝ in Set.Ioi 0,gammaPDF x*(gammaP k x)^n := by
  let g:=fun x:ℝ=>(OMA.S_mo_507347.H (2*k) x)^n
  have gi:Integrable g (gaussianReal 0 1):=by
    have co : Continuous g:=((aeval_int_poly_continuous _).div_const _).pow n
    exact (integrable_H_abs_pow k n).mono' co.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_pow])
  have fe(x:ℝ):(gammaP k (hsq x))^n=R_conv k^n*g x:=by rw [←rc_factor,mul_pow]
  let f:=fun h:ℝ=>(gammaP k h)^n
  have hi:Integrable (fun x=>f (hsq x)) (gaussianReal 0 1):=by
    exact (gi.const_mul (R_conv k^n)).congr (ae_of_all _ fun x=>(fe x).symm)
  have hi':= (integrable_gaussianReal_iff_mul_pdf _).mp hi
  have pe(x:ℝ):pdf x=gaussianPDFReal 0 1 x:=by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  have eq:=square_law f (by simpa only [pe] using hi')
  change (∫ x:ℝ,(gammaP k (hsq x))^n ∂gaussianReal 0 1)=_ at eq
  simp_rw [fe] at eq;rw [integral_const_mul] at eq
  exact eq
end Wick
end

/-! ### InnerMoments -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem aligned_compact_moments {k q n:ℕ}(qk:q≤k)(ev:(k-q)%2=0)(hn:2≤n):
  0≤∫ x:ℝ in Set.Ioc 0 (hcut k q),gammaPDF x*(-gammaP k x)^n:=by
  let f:=fun x:ℝ=>gammaPDF x*(-gammaP k x)^n
  have ii(j:ℕ):IntegrableOn f (Set.Ioc 0 (hcut k j)):=int_gamma_cont ((show Continuous (gammaP k) by unfold gammaP;fun_prop).neg.pow n) le_rfl
  have ip(j:ℕ):IntegrableOn f (Set.Ioc (hcut k j) (hcut k (j+1))):=int_gamma_cont ((show Continuous (gammaP k) by unfold gammaP;fun_prop).neg.pow n) (hcut_nn k j)
  have sum(j:ℕ)(jk:j≤k):(∫ x:ℝ in Set.Ioc 0 (hcut k j),f x)=∑ i∈Finset.range j,lobeSign k n i:=by
    induction j with
    | zero=> simp [hcut_zero]
    | succ i ih=>
      have ik:i<k:=by omega
      rw [←Set.Ioc_union_Ioc_eq_Ioc (hcut_nn k i) (hcut_step ik),setIntegral_union
        (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=>hx.1)) measurableSet_Ioc (ii i) (ip i),ih ik.le,Finset.sum_range_succ]
      rfl
  change 0≤∫ x:ℝ in Set.Ioc 0 (hcut k q),f x
  rw [sum q qk]
  apply (alternating_sum_nn (lobeAbs k n) q (lobeAbs_nn _ _) (fun _ hj=>lobeAbs_monotone (lt_of_lt_of_le hj qk) hn)).trans
  apply Finset.sum_le_sum;intro j hj
  have jq:=Finset.mem_range.mp hj
  rw [show (q-j)%2=(k-j)%2 by omega]
  exact lobeSign_lower (jq.trans_le qk) n
end Wick
end

/-! ### HermiteMean -/
noncomputable section
open Real Finset Polynomial Set
namespace Wick
def rootCenter(k:ℕ):ℝ:=(k:ℝ)-1/2
theorem hermite_subleading {k:ℕ}(hk:0< k):(P0 (2*k)).coeff (2*(k-1))= -(k:ℝ)*(2*k-1):=by
  have n:2*1+(2*(k-1))=2*k:=by omega
  have m:2*(k-1)=2*k-2:=by omega
  have e:=Polynomial.coeff_hermite_explicit 1 (2*(k-1))
  rw [n,m,Nat.choose_symm (by omega : 2≤2*k),Nat.choose_two_right] at e
  have d:(2*k)*(2*k-1)/2=k*(2*k-1):=by rw [Nat.mul_assoc];omega
  rw [d] at e
  unfold P0;rw [Polynomial.coeff_map,Int.coe_castRingHom]
  rw [m,e];norm_num;push_cast [Nat.cast_sub (by omega : 1≤2*k)];ring <;> simp
theorem root_sum {k:ℕ}(hk:0< k):∑ i:Fin k,gammaRoot k i=(k:ℝ)*rootCenter k:=by
  classical
  let p:ℝ[X]:=∏ i:Fin k,(X-C ((posroot k i)^2))
  have eq:P0 (2*k)=Polynomial.expand ℝ 2 p:=by
    apply Polynomial.funext;intro x
    have e:=pairprod k x
    let rew := (pr k).orderIsoOfFin (pr_card k)
    rw [←Finset.prod_coe_sort (pr k) (fun z=>x^2-z^2),←Equiv.prod_comp (rew.toEquiv) (fun z:pr k=>x^2-(z:ℝ)^2)] at e
    change (P0 (2*k)).eval x=∏ i:Fin k,(x^2-(posroot k i)^2) at e
    rw [e];simp [p,map_prod,Polynomial.eval_prod]
  have sub:=hermite_subleading hk
  rw [eq,Polynomial.coeff_expand_mul' (by decide:0<2)] at sub
  have cf:=Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ:Finset (Fin k)) (fun i=>(posroot k i)^2) (by simpa using hk)
  simp only [Finset.card_univ,Fintype.card_fin] at cf
  change p.coeff (k-1)=_ at cf
  rw [cf] at sub
  simp only [gammaRoot,←Finset.sum_div];unfold rootCenter;linarith only [sub]
end Wick
end

/-! ### ShellThird -/
section
section
open Complex Real Finset Set
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem modeAngle_le_pi_iff {k:ℕ}[NeZero k](j:Fin k):modeAngle j≤π ↔ 2*j.val+1≤ k:=by
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [modeAngle,div_le_iff₀ kp,mul_le_mul_iff_right₀ Real.pi_pos]
  exact_mod_cast Iff.rfl
set_option maxHeartbeats 650000 in
theorem arm_diff_telescope {k:ℕ}[NeZero k](f:ℕ→ℝ)(fs:∀ i:Fin k,f (k-i.val)=f i.val):
  (∑ j:Fin k,f (j.val+1))-(∑ j:Fin k,f ((positiveArm j).val+1))=f 0-f (k/2):=by
  rw [←Finset.sum_sub_distrib]
  let g:=fun j:Fin k=> f (j.val+1)-f ((positiveArm j).val+1)
  change (∑ j:Fin k,g j)=_
  let e:=Fin.revPerm (n:=k)
  rw [←Equiv.sum_comp e g]
  have id(i:Fin k):g (e i)=(if i.val< k/2 then f i.val-f (i.val+1) else 0):=by
    change f (i.rev.val+1)-f ((positiveArm i.rev).val+1)=_
    by_cases less:i.val< k/2
    · rw [if_pos less,positiveArm,if_neg (fun h=> by have p:2*i.rev.val+1≤ k:=(modeAngle_le_pi_iff _).mp h;rw [Fin.val_rev] at p;omega),Fin.rev_rev]
      have ix:i.rev.val+1=k-i.val:=by rw [Fin.val_rev];omega
      rw [ix,fs]
    · rw [if_neg less,positiveArm,if_pos ((modeAngle_le_pi_iff _).mpr (by rw [Fin.val_rev];omega)),sub_self]
  simp_rw [id]
  rw [Fin.sum_univ_eq_sum_range (f:=fun i:ℕ=>if i< k/2 then f i-f (i+1) else 0)]
  have eq:(∑ i∈Finset.range k,if i< k/2 then f i-f (i+1) else 0)=∑ i∈Finset.range (k/2),(f i-f (i+1)):=by
    rw [←Finset.sum_filter];congr 1;ext i;simp;omega
  rw [eq,Finset.sum_range_sub']
set_option maxHeartbeats 650000 in
theorem real_fold_fun (X θ:ℝ):
  (Complex.exp ((X:ℂ)*cis (2*π-θ))).re=(Complex.exp ((X:ℂ)*cis θ)).re:=by
  have im(t:ℝ):(cis t).im=Real.sin t:=by simp [cis,Complex.exp_im]
  simp [Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re,im,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
set_option maxHeartbeats 650000 in
def foldedValue(k:ℕ)(X:ℝ)(n:ℕ):ℝ:=(Complex.exp ((X:ℂ)*cis (2*π*(n:ℝ)/k))).re
set_option maxHeartbeats 650000 in
theorem last_fold_diff {k:ℕ}[NeZero k](r:Fin k→ℝ)(L h:ℝ)(last:above r h=1):
  ((∑ j:Fin k,(mode r (modeAngle j) L h).re)-
   (∑ j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re))=
   Real.exp (L*ampP r h)-foldedValue k (L*ampP r h) (k/2):=by
  let X:=L*ampP r h
  let f:=foldedValue k X
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have fs(i:Fin k):f (k-i.val)=f i.val:=by
    dsimp [f,foldedValue];rw [Nat.cast_sub i.isLt.le]
    rw [show 2*π*((k:ℝ)-i.val)/k=2*π-2*π*(i.val:ℝ)/k by field_simp [kp.ne'] <;> ring,real_fold_fun]
  have val(j:Fin k):(mode r (modeAngle j) L h).re=f (j.val+1):=by
    rw [mode_eval,last];dsimp only [f,foldedValue,X]
    have eq:modeAngle j+(1:ℕ)*π/k=2*π*((j.val+1:ℕ):ℝ)/k:=by unfold modeAngle;push_cast;ring
    rw [eq]
  simp_rw [val]
  rw [arm_diff_telescope f fs]
  congr 1;simp [f,foldedValue,X,cis,←Complex.ofReal_mul,←Complex.ofReal_exp]
end Wick
end
end
section
open Real Finset
noncomputable section
end
end
section
open Real Finset
noncomputable section
end
end
section
open Real Finset
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem shell_amp_power(k ell:ℕ)(x:ℝ):ampP (gammaRoot k) x ^ ell=|gammaP k x|^((ell:ℝ)/k):=by
  unfold ampP gammaP
  rw [←Finset.abs_prod,Fintype.card_fin,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
  congr 1;ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
end

/-! ### CauchyCap -/
section
section
open Complex Real Set Finset Filter Topology Polynomial Metric
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem factorial_exp_bound(n:ℕ)(hn:0<n):
  (n.factorial:ℝ)≤Real.exp 1*Real.sqrt (n:ℝ)*((n:ℝ)/Real.exp 1)^n:=by
  obtain ⟨j,rfl⟩:∃j:ℕ,n=j+1:=⟨n-1,by omega⟩
  have q:=Stirling.stirlingSeq'_antitone (show 0≤j from Nat.zero_le _)
  change Stirling.stirlingSeq (j+1)≤Stirling.stirlingSeq 1 at q
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq] at q
  have qp:= (div_le_iff₀ (by positivity)).mp q
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ))] at qp
  calc _≤_:=qp
       _=_:=by field_simp
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
end
end
end

/-! ### GeneralPair -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
namespace Wick
def outerPair(m n:ℕ):ℝ:=∫ x:ℝ in Set.Ioc (hcut (m+3) (m+1)) (gRight (m+1)),gammaPDF x*(-gammaP (m+3) x)^n
end Wick
end

/-! ### ShiftedMoment -/
noncomputable section
open Real Set Finset Filter Topology MeasureTheory
end

/-! ### GeneralRadius -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
end

/-! ### QuarticRep -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem tail_fold_at {k : ℕ} [NeZero k] (r : Fin k→ℝ) (W:ℂ→ℂ) {a R L : ℝ}
    (ap : 0<a) (ar : a≤R) (mx : ∀ i,r i ≤ R) (lp:0<L) (ls:L<1) (j : Fin k)
    (rot : (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis (modeAngle (positiveArm j))) (x:ℂ)) =
      W ((L:ℂ)*cis (modeAngle (positiveArm j)))) :
    (∫ x:ℝ in Set.Ioi R,(gammaPDF x:ℂ)*mode r (modeAngle j) L x).re =
       (W ((L:ℂ)*cis (modeAngle (positiveArm j)))/(π:ℂ)-massMode r (modeAngle (positiveArm j)) (Set.Ioc a R) (L:ℂ)).re := by
  let g:=fun (i:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (modeAngle i) L x
  let p:=positiveArm j
  have it(i:Fin k) (a':ℝ) (pa:0≤a') : IntegrableOn (g i) (Set.Ioi a') :=
    (gamma_mode_Ioi r (modeAngle i) lp.le ls).mono_set (Set.Ioi_subset_Ioi pa)
  have eq : (∫ x:ℝ in Set.Ioi R,g j x).re=(∫ x:ℝ in Set.Ioi R,g p x).re := by
    have rp:0≤R:=ap.le.trans ar
    change RCLike.re (∫ x:ℝ in Set.Ioi R,g j x)=RCLike.re (∫ x:ℝ in Set.Ioi R,g p x)
    rw [←integral_re (it j R rp),←integral_re (it p R rp)]
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
    change ((gammaPDF x:ℂ)*_).re=((gammaPDF x:ℂ)*_).re
    rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,mode_fold_re r j L x (fun i=>(mx i).trans (le_of_lt hx))]
  change (∫ x in Set.Ioi R,g j x).re=_
  rw [eq]
  apply congrArg Complex.re
  have ss:=int_split ar (it p a ap.le)
  rw [gamma_tail_eq r _ L a ap] at rot
  rw [massMode_as_integral,←rot]
  change (∫ x in Set.Ioi R,g p x)=(π:ℂ)*(∫ x in Set.Ioi a,g p x)/(π:ℂ)-(∫ x in Set.Ioc a R,g p x)
  rw [mul_div_cancel_left₀ _ (show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero),ss]
  abel
end Wick
end

/-! ### UniformCore -/
section
section
open Real Set Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem mean_exp_large(k:ℕ)(hk:3≤ k):6*Real.sqrt (k:ℝ)< Real.exp ((k:ℝ)-1/2):=by
  induction k,hk using Nat.le_induction with
  | base=>
    have a:27/10≤ Real.exp 1:=Real.exp_one_gt_d9.le.trans' (by norm_num)
    have p:=pow_le_pow_left₀ (by norm_num:0≤(27/10:ℝ)) a 2
    have q:=Real.add_one_le_exp (1/2)
    have t:=mul_le_mul p q (by norm_num:0≤(1/2:ℝ)+1) (by positivity)
    have s:Real.sqrt 3≤7/4:=by exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    norm_num only [Nat.cast_ofNat]
    rw [show (5/2:ℝ)=(2:ℕ)*1+1/2 by norm_num,Real.exp_add,Real.exp_nat_mul];norm_num at t ⊢;linarith only [t,s]
  | succ k hk ih=>
    have kn:3≤(k:ℝ):=by exact_mod_cast hk
    have sq:Real.sqrt ((k:ℝ)+1)≤2*Real.sqrt (k:ℝ):=by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith only [kn,Real.sq_sqrt (by positivity:0≤(k:ℝ))]
    rw [Nat.cast_succ,show (k:ℝ)+1-1/2=((k:ℝ)-1/2)+1 by ring,Real.exp_add]
    have w:=mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos ((k:ℝ)-1/2)).le
    linarith only [w,ih,sq]
set_option maxHeartbeats 650000 in
theorem radius_margin_pos(m:ℕ):0<1-6*Real.sqrt ((m+3:ℕ):ℝ)*Real.exp (-rootCenter (m+3)):=by
  unfold rootCenter;rw [Real.exp_neg,←div_eq_mul_inv];apply sub_pos.mpr
  exact (div_lt_one (Real.exp_pos _)).mpr (mean_exp_large (m+3) (by omega))
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
section
open Real Finset Set
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick.Sector
variable {m:ℕ}
set_option maxHeartbeats 650000 in
def pFull(n:ℕ):ℝ:=∫ x:ℝ in Set.Ioc 0 (gRight (m+1)),gammaPDF x*(-gammaP (m+3:ℕ) x)^n
set_option maxHeartbeats 650000 in
def pFTerm (u:ℝ)(n:ℕ):ℝ:=u^n/(((m+3:ℕ)*n).factorial:ℝ)*pFull (m:=m) n
set_option maxHeartbeats 650000 in
theorem uniform_E_real (L h:ℝ) : ((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=
    ∑' n:ℕ,(L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h))^n/(((m+3:ℕ)*n).factorial:ℝ) := by
  let r:=gammaRoot (m+3:ℕ)
  let w:=windB r (h:ℂ)
  have eq:(E_k (m+3:ℕ) ((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ))=fullMode (m+3:ℕ) r L h:=by
    have rw4:w^(m+3:ℕ)=((gammaP (m+3:ℕ) h:ℝ):ℂ):=by rw [show w^(m+3:ℕ)=P r (h:ℂ) from by simpa only [w,Fintype.card_fin] using windB_real_pow r h,root_P_real];rfl
    have z:((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ)= -(((L:ℂ)*w)^(m+3:ℕ)):=by rw [mul_pow,rw4];push_cast;ring
    rw [z,E_k_neg_pow (by omega:1≤ (m+3:ℕ))]
    congr 1;apply Finset.sum_congr rfl;intro i _
    have a:alpha (m+3:ℕ) i=cis (modeAngle i):=by unfold alpha cis modeAngle;rw [mul_comm I]
    rw [a];unfold mode;congr 1;dsimp only [r,w];ring
  have zz:E_k (m+3:ℕ) ((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ)=((∑' n:ℕ,(L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h))^n/(((m+3:ℕ)*n).factorial:ℝ):ℝ):ℂ):=by
    rw [E_k,Complex.ofReal_tsum];congr 1;ext n;push_cast;rfl
  have e:=congrArg Complex.re (zz.symm.trans eq)
  rw [Complex.ofReal_re] at e
  have g:(↑((m+3:ℕ):ℕ):ℂ)⁻¹=((((m+3:ℕ):ℝ)⁻¹:ℝ):ℂ):=by simp
  simpa only [fullMode,g,Complex.re_ofReal_mul,Complex.re_sum,r] using e.symm
set_option maxHeartbeats 650000 in
theorem uniform_compact_series {L:ℝ} (lp:0≤ L) :
    HasSum (pFTerm (m:=m) (L^(m+3:ℕ))) (((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc 0 (gRight (m+1))) (L:ℂ)).re) := by
  let u:=L^(m+3:ℕ)
  let s:=Set.Ioc (0:ℝ) (gRight (m+1))
  let f:=fun (n:ℕ)(x:ℝ)=> gammaPDF x*(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)
  have ci(n:ℕ):Continuous (fun x:ℝ=>(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)):=by unfold gammaP;fun_prop
  have fi(n:ℕ):IntegrableOn (f n) s:=by
    exact (int_gamma_cont (ci n) le_rfl).congr (ae_of_all _ fun x=> by dsimp [f];ring)
  have gp:Continuous (gammaP (m+3:ℕ)):=by unfold gammaP;fun_prop
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (0:ℝ) (gRight (m+1))) gp.continuousOn
  have h0:0≤ M:= (norm_nonneg _).trans (hM 0 ⟨le_rfl,(gRight_pos _).le⟩)
  have up:0≤ u:=pow_nonneg lp _
  let B:=fun n:ℕ=>(u*M)^n/(n.factorial:ℝ)
  have gi:IntegrableOn gammaPDF s:=gamma_int.mono_set (fun _ hx=> hx.1)
  have dom(n:ℕ)(x:ℝ)(hx:x∈s):‖f n x‖≤ gammaPDF x*B n:=by
    rw [show ‖f n x‖=gammaPDF x*(u*‖gammaP (m+3:ℕ) x‖)^n/(((m+3:ℕ)*n).factorial:ℝ) by
        simp [f,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg (gamma_nonneg x),Real.norm_of_nonneg up]]
    have hv:=pow_le_pow_left₀ (mul_nonneg up (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hM x ⟨hx.1.le,hx.2⟩) up) n
    have hle:n.factorial≤((m+3:ℕ)*n).factorial:=Nat.factorial_le (by nlinarith only [Nat.zero_le (m*n),Nat.zero_le n])
    have dh:=div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg up h0) n) (show 0<(n.factorial:ℝ) by positivity) (show (n.factorial:ℝ)≤(((m+3:ℕ)*n).factorial:ℝ) by exact_mod_cast hle)
    rw [mul_div_assoc];apply mul_le_mul_of_nonneg_left _ (gamma_nonneg x)
    exact (div_le_div_of_nonneg_right hv (by positivity)).trans dh
  have fs:Summable (fun n=>∫ x:ℝ in s, ‖f n x‖):=by
    apply Summable.of_nonneg_of_le (fun n=> integral_nonneg (fun x=> norm_nonneg _)) _ ((Real.summable_pow_div_factorial (u*M)).mul_left (∫ x:ℝ in s,gammaPDF x))
    intro n;rw [←integral_mul_const]
    exact setIntegral_mono_on (fi n).norm (gi.mul_const _) measurableSet_Ioc (dom n)
  have it(n:ℕ):(∫ x:ℝ in s,f n x)=pFTerm (m:=m) u n:=by
    rw [pFTerm,pFull,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc;intro x _
    dsimp [f];rw [mul_pow];ring
  have res:=hasSum_integral_of_summable_integral_norm fi fs
  simp_rw [it] at res
  suffices q:((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc 0 (gRight (m+1))) (L:ℂ)).re=(∫ x:ℝ in s,∑' n:ℕ,f n x) by rw [q];exact res
  rw [integral_compact_sum,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc;intro h _
  dsimp only
  rw [show ((m+3:ℕ):ℝ)⁻¹*(gammaPDF h*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=gammaPDF h*(((m+3:ℕ):ℝ)⁻¹*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re) by ring,
    uniform_E_real (m:=m),←tsum_mul_left]
  congr 1;ext n;dsimp [f,u];ring
set_option maxHeartbeats 650000 in
def pInner (n:ℕ):ℝ:=∫ x:ℝ in Set.Ioc 0 (hcut (m+3:ℕ) (m+1)),gammaPDF x*(-gammaP (m+3:ℕ) x)^n
set_option maxHeartbeats 650000 in
theorem pFull_split(n:ℕ):pFull (m:=m) n=pInner (m:=m) n+outerPair m n:=by
  let f:=fun x:ℝ=> gammaPDF x*(-gammaP (m+3:ℕ) x)^n
  have integ {a b:ℝ}(ha:0≤ a):IntegrableOn f (Set.Ioc a b):=int_gamma_cont ((show Continuous (gammaP (m+3:ℕ)) by unfold gammaP;fun_prop).neg.pow n) ha
  unfold pFull pInner outerPair
  rw [←Set.Ioc_union_Ioc_eq_Ioc (hcut_nn (m+3:ℕ) (m+1)) (by rw [hcut_succ (by omega:m< (m+3:ℕ))];apply gmax),setIntegral_union (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=> hx.1)) measurableSet_Ioc (integ le_rfl) (integ (hcut_nn (m+3:ℕ) (m+1)))]
end Wick.Sector
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick.Sector
variable {m:ℕ}
end Wick.Sector
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
section
open Polynomial Real Set Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem lower_cut (m:ℕ):hcut (m+3) (m+1)≤ gLeft (m+1):=by
  rw [hcut_succ (by omega:m< m+3)]
  exact (gammaRoot_inc (m+3)).monotone (show (⟨m,by omega⟩:Fin (m+3))≤⟨m+1,by omega⟩ from Nat.le_succ m)
end Wick
end
end
section
open Real Complex Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick.Sector
variable {m:ℕ}
end Wick.Sector
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
end

/-! ### GammaODE -/
noncomputable section
open Complex Real Set Finset Filter Topology Polynomial
namespace Wick
def gammaPoly(k:ℕ):ℝ[X]:=∏ i:Fin k,(X-C (gammaRoot k i))
theorem gamma_poly_id(k:ℕ):P0 (2*k)=C ((2:ℝ)^k)*(gammaPoly k).comp (C (1/2:ℝ)*X^2):=by
  apply Polynomial.funext;intro y
  have h:=gammaProd k y
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  simp only [gammaPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [show (1/2:ℝ)*y^2=y^2/2 by ring,←h];field_simp
theorem gamma_residue(k:ℕ)(i:Fin k):
    2*gammaRoot k i*(∑ j∈Finset.univ.erase i,(gammaRoot k i-gammaRoot k j)⁻¹)=gammaRoot k i-1/2:=by
  classical
  let q:=gammaPoly k
  let v:ℝ[X]:=C (1/2:ℝ)*X^2
  let x:=posroot k i
  let r:=gammaRoot k
  let a:=r i
  let s:=Finset.univ.erase i
  let p:ℝ[X]:=∏ j∈s,(X-C (r j))
  have fac:q=(X-C a)*p:=(Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
  have ve:v.eval x=a:=by simp [v,x,a,r,gammaRoot];ring
  have eq:P0 (2*k)=C ((2:ℝ)^k)*q.comp v:=gamma_poly_id k
  have ev0:q.eval a=0:=by rw [fac];simp
  have de1:(derivative q).eval a=p.eval a:=by rw [fac];simp [derivative_mul,derivative_sub]
  have de2:(derivative (derivative q)).eval a=2*(derivative p).eval a:=by
    rw [fac];simp [derivative_mul,derivative_sub];ring
  have ode:=P_equation (2*k) x
  rw [eq] at ode
  simp only [derivative_C_mul,derivative_comp,vn,derivative_mul,derivative_add,derivative_C,derivative_zero,zero_mul,zero_add,derivative_X,one_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,ve,Polynomial.eval_add,ev0,de1,de2,mul_zero,sub_zero] at ode
  let A:=(2:ℝ)^k
  have Ap:A≠0:=by dsimp [A];positivity
  have rx:x^2=2*a:=by dsimp [x,a,r,gammaRoot];ring
  have rad:2*a*(derivative p).eval a=(a-1/2)*p.eval a:=by
    apply mul_left_cancel₀ Ap
    change A*(2*a*(derivative p).eval a)=A*((a-1/2)*p.eval a)
    dsimp [A]
    linear_combination ode/2 + ((2:ℝ)^k)*((p.eval a)/2-(derivative p).eval a)*rx
  have pv:p.eval a=∏ j∈s,(a-r j) :=by simp [p,Polynomial.eval_prod]
  have nz(j:Fin k)(hj:j∈s):a-r j≠0:=sub_ne_zero.mpr (fun h=>Finset.ne_of_mem_erase hj (((gammaRoot_inc k).injective h).symm))
  have non:p.eval a≠0:=pv ▸ Finset.prod_ne_zero_iff.mpr (fun j hj=>nz j hj)
  have dp:(derivative p).eval a=p.eval a*∑ j∈s,(a-r j)⁻¹:=by
    rw [show p=∏ j∈s,(X-C (r j)) from rfl,derivative_prod_finset]
    simp only [Polynomial.eval_finsetSum,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j hj
    rw [←Finset.mul_prod_erase s (fun l=>a-r l) hj];field_simp [nz j hj]
  rw [dp] at rad
  change 2*a*(∑ j∈s,(a-r j)⁻¹)=a-1/2
  apply mul_right_cancel₀ non;linear_combination rad
end Wick
end

/-! ### RootPower -/
noncomputable section
open Real Set Finset Filter Topology
namespace Wick
def rPow (k n:ℕ):ℝ:=∑ i:Fin k,(gammaRoot k i)^n
theorem rPow_recur (k n:ℕ):
  rPow k (n+1)=(1/2-(n+1:ℕ):ℝ)*rPow k n+
    ∑ a∈Finset.range (n+1),rPow k a*rPow k (n-a):=by
  classical
  let r:=gammaRoot k
  let B:=fun i j:Fin k=>(r i)^(n+1)/(r i-r j)
  let G:=fun i j:Fin k=>∑ a∈Finset.range (n+1),(r i)^a*(r j)^(n-a)
  have row(i:Fin k):2*(∑ j:Fin k,B i j)=(r i)^(n+1)-(1/2)*(r i)^n:=by
    have z:=gamma_residue k i
    change 2*r i*(∑ j∈Finset.univ.erase i,(r i-r j)⁻¹)=r i-1/2 at z
    have s:(∑ j∈Finset.univ.erase i,(r i-r j)⁻¹)=∑ j:Fin k,(r i-r j)⁻¹:=by
      simpa only [sub_self,inv_zero,add_zero] using Finset.sum_erase_add Finset.univ (fun j=> (r i-r j)⁻¹) (Finset.mem_univ i)
    rw [s] at z
    unfold B; simp_rw [div_eq_mul_inv,←Finset.mul_sum];rw [pow_succ]
    linear_combination (r i)^n*z
  have rows:2*(∑ i:Fin k,∑ j:Fin k,B i j)=rPow k (n+1)-(1/2)*rPow k n:=by
    rw [Finset.mul_sum];simp_rw [row];rw [Finset.sum_sub_distrib,←Finset.mul_sum];rfl
  have pair(i j:Fin k):B i j+B j i=G i j-(if i=j then (n+1:ℕ)*(r i)^n else 0):=by
    by_cases h:i=j
    · subst j
      have eq(a:ℕ)(ah:a∈Finset.range (n+1)):(r i)^a*(r i)^(n-a)=(r i)^n:=by rw [←pow_add,show a+(n-a)=n by have :=Finset.mem_range.mp ah;omega]
      dsimp only [B,G];rw [Finset.sum_congr rfl eq];simp
    · have ne:r i-r j≠0:=sub_ne_zero.mpr (fun z=>h ((gammaRoot_inc k).injective z))
      have e:=geom_sum₂_mul (r i) (r j) (n+1)
      simp only [Nat.add_sub_cancel] at e
      rw [if_neg h,sub_zero]
      dsimp only [B,G]
      rw [show r j-r i= -(r i-r j) by ring,div_neg,←sub_eq_add_neg,←sub_div]
      exact (div_eq_iff ne).mpr e.symm
  have double:(∑ i:Fin k,∑ j:Fin k,(B i j+B j i))=2*(∑ i:Fin k,∑ j:Fin k,B i j):=by
    simp only [Finset.sum_add_distrib];rw [Finset.sum_comm (f:=fun i j:Fin k=>B j i)];ring
  have diag:(∑ i:Fin k,∑ j:Fin k,if i=j then ((n+1:ℕ):ℝ)*(r i)^n else 0)=((n+1:ℕ):ℝ)*rPow k n:=by
    simp [rPow,Finset.mul_sum,r]
  have across:(∑ i:Fin k,∑ j:Fin k,G i j)=∑ a∈Finset.range (n+1),rPow k a*rPow k (n-a):=by
    dsimp only [G]
    calc
      _=∑ i:Fin k,∑ a∈Finset.range (n+1),∑ j:Fin k,(r i)^a*(r j)^(n-a):=by apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
      _=∑ a∈Finset.range (n+1),∑ i:Fin k,∑ j:Fin k,(r i)^a*(r j)^(n-a):=Finset.sum_comm
      _=_:=by apply Finset.sum_congr rfl;intro a _;simp_rw [←Finset.mul_sum];rw [←Finset.sum_mul];rfl
  simp_rw [pair,Finset.sum_sub_distrib] at double
  rw [across,diag,rows] at double
  linear_combination -double
end Wick
end

/-! ### VerticalGeo -/
noncomputable section
open Complex Real Set Finset Filter Topology
namespace Wick
def vAvg {k:ℕ}(v:Fin k→ℝ):ℝ:=∑ i:Fin k,(k:ℝ)⁻¹*v i
theorem vWeights(k:ℕ)[NeZero k]:(∑ _:Fin k,(k:ℝ)⁻¹)=1:=by
  have kp:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp [kp]
theorem vGeom {k:ℕ}[NeZero k](f:Fin k→ℝ)(fp:∀ i,0≤f i):
    (∏ i:Fin k,(f i)^(k:ℝ)⁻¹)≤vAvg f:=
  Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _=>(k:ℝ)⁻¹) f (fun _ _=>by positivity) (vWeights k) (fun i _=>fp i)
theorem wind_arg_form {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
   (windB r z).im=‖windB r z‖*Real.sin (vAvg (fun i=>(z-(r i:ℂ)).arg)) ∧
   (windB r z).re=‖windB r z‖*Real.cos (vAvg (fun i=>(z-(r i:ℂ)).arg)):=by
  rw [windB_eq r z zp,wind,Complex.exp_im,Complex.exp_re,Complex.norm_exp]
  have eq:(L r z/(Fintype.card (Fin k):ℂ)).im=vAvg (fun i=>(z-(r i:ℂ)).arg):=by
    rw [Fintype.card_fin,show (k:ℂ)=((k:ℝ):ℂ) by simp,Complex.div_ofReal_im]
    unfold L vAvg;simp only [Complex.im_sum,Complex.log_im,←Finset.mul_sum];ring
  rw [eq];exact ⟨rfl,rfl⟩
theorem wind_im_ge {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
   z.im≤(windB r z).im:=by
  let w:=(k:ℝ)⁻¹
  let p:=fun i:Fin k=>z-(r i:ℂ)
  let θ:=fun i:Fin k=>(p i).arg
  have hi(i:Fin k):(p i).im=z.im:=by simp [p]
  have mem(i:Fin k):θ i∈Set.Icc 0 π:=⟨Complex.arg_nonneg_iff.mpr ((hi i).symm ▸ zp.le),Complex.arg_le_pi _⟩
  have sn(i:Fin k):0≤Real.sin (θ i):=Real.sin_nonneg_of_mem_Icc (mem i)
  have j:=strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t:=Finset.univ) (w:=fun _:Fin k=>w) (fun _ _=>by dsimp [w];positivity) (vWeights k) (fun i _=> mem i)
  simp only [smul_eq_mul] at j
  have g:= (vGeom (fun i=>Real.sin (θ i)) sn).trans j
  have kn:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have key:‖windB r z‖*(∏ i:Fin k,(Real.sin (θ i))^w)=z.im:=by
    rw [windB,norm_prod];simp_rw [Complex.norm_cpow_real];rw [←Finset.prod_mul_distrib]
    have eq(i:Fin k):‖z-(r i:ℂ)‖^(Fintype.card (Fin k):ℝ)⁻¹*Real.sin (θ i)^w=z.im^w:=by
      rw [Fintype.card_fin,←Real.mul_rpow (norm_nonneg _) (sn i),show ‖z-(r i:ℂ)‖*Real.sin (θ i)=z.im from (Complex.norm_mul_sin_arg (p i)).trans (hi i)]
    simp_rw [eq];rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_mul_natCast zp.le]
    dsimp [w];rw [inv_mul_cancel₀ kn,Real.rpow_one]
  rw [(wind_arg_form r zp).1,←key]
  exact mul_le_mul_of_nonneg_left g (norm_nonneg _)
theorem wind_norm_sq_avg {k:ℕ}[NeZero k](r:Fin k→ℝ)(z:ℂ):
   ‖windB r z‖^2≤vAvg (fun i=>(z.re-r i)^2+z.im^2):=by
  let p:=fun i:Fin k=>z-(r i:ℂ)
  have g:=vGeom (fun i=>(‖p i‖)^2) (fun i=> sq_nonneg _)
  have eq(i:Fin k):‖p i‖^2=(z.re-r i)^2+z.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];simp only [p,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero];ring
  calc ‖windB r z‖^2=(∏ i:Fin k,(‖p i‖^2)^(k:ℝ)⁻¹):=by
         rw [windB,norm_prod,←Finset.prod_pow];apply Finset.prod_congr rfl;intro i _
         rw [Complex.norm_cpow_real,Fintype.card_fin,←Real.rpow_mul_natCast (norm_nonneg _),←Real.rpow_natCast_mul (norm_nonneg _)];congr 1;ring
       _≤ _:=by simpa only [eq] using g
end Wick
end

/-! ### VerticalUnified -/
section
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem vAvg_mono {k:ℕ}{f g:Fin k→ℝ}(h:∀i,f i≤g i):vAvg f≤vAvg g:=
  Finset.sum_le_sum (fun i _=> mul_le_mul_of_nonneg_left (h i) (by positivity))
set_option maxHeartbeats 650000 in
theorem vAvg_const(k:ℕ)[NeZero k](c:ℝ):vAvg (fun _:Fin k=>c)=c:=by unfold vAvg;rw [←Finset.sum_mul,vWeights,one_mul]
set_option maxHeartbeats 650000 in
theorem vAvg_lin {k:ℕ}[NeZero k](f g:Fin k→ℝ)(a b c:ℝ):
  vAvg (fun i=>a*f i+b*g i+c)=a*vAvg f+b*vAvg g+c:=by
  conv_rhs=>rw [←vAvg_const k c]
  unfold vAvg;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem arg_cot {z:ℂ}(hp:0<z.im):π/2-z.arg=Real.arctan (z.re/z.im):=by
  have nz:z≠0:=by rintro rfl;simp at hp
  have al:0<z.arg:=lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le) (by intro h;have w:=Complex.norm_mul_sin_arg z;rw [←h,Real.sin_zero,mul_zero] at w;linarith)
  have ah:z.arg<π:=Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
  rw [←Real.arctan_tan (x:=π/2-z.arg) (by linarith) (by linarith),Real.tan_pi_div_two_sub,Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg nz,inv_div]
  congr 1;field_simp [hp.ne',(norm_ne_zero_iff.mpr nz)]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem herm_growth (d:ℕ){x:ℝ}(xp:0<x)(xd:4*(d:ℝ)≤x^2):
  0<(P0 d).eval x ∧ x/2*(P0 d).eval x≤(P0 (d+1)).eval x:=by
  induction d with
  | zero=>norm_num [P0,Polynomial.hermite_zero,Polynomial.hermite_one];linarith
  | succ d ih=>
    have l:4*(d:ℝ)≤x^2:=by push_cast at xd;linarith
    obtain ⟨dp,last⟩:=ih l
    have pos:= (mul_pos (by positivity:0<x/2) dp).trans_le last
    have recu: (P0 ((d+1)+1)).eval x=x*(P0 (d+1)).eval x-((d:ℝ)+1)*(P0 d).eval x:=by rw [P_rec (d+1),P_der d];simp
    refine ⟨pos,?_⟩;rw [recu]
    push_cast at xd
    nlinarith only [mul_le_mul_of_nonneg_left last (by positivity:0≤x/2),mul_le_mul_of_nonneg_right xd dp.le]
set_option maxHeartbeats 650000 in
theorem gammaRoot_lt_four(k:ℕ)(i:Fin k):gammaRoot k i<4*(k:ℝ):=by
  let x:=posroot k i
  have xp:0<x:=posroot_pos i
  have e:(P0 (2*k)).eval x=0:=Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (((pr_mem k x).mp ((pr k).orderEmbOfFin_mem _ i)).1))
  by_contra! bad
  have sq:4*((2*k:ℕ):ℝ)≤x^2:=by change 4*(k:ℝ)≤x^2/2 at bad;push_cast;linarith only [bad]
  exact (herm_growth (2*k) xp sq).1.ne' e
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem firstFour(k:ℕ):
   rPow k 0=k ∧ rPow k 1=(k:ℝ)*(2*k-1)/2 ∧
   rPow k 2=(k:ℝ)*(2*k-1)*(4*k-3)/4 ∧
   rPow k 3=(k:ℝ)*(2*k-1)*(20*(k:ℝ)^2-34*k+15)/8 ∧
   rPow k 4=(k:ℝ)*(2*k-1)*(112*(k:ℝ)^3-316*(k:ℝ)^2+310*k-105)/16:=by
  have e0:rPow k 0=k:=by simp [rPow]
  have e1:=rPow_recur k 0
  have e2:=rPow_recur k 1
  have e3:=rPow_recur k 2
  have e4:=rPow_recur k 3
  norm_num [Finset.sum_range_succ,e0] at e1 e2 e3 e4
  refine ⟨e0,?_,?_,?_,?_⟩ <;> simp only [e4,e3,e2,e1] <;> ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem windB_scale {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im){c:ℝ}(cp:0<c):
   windB (fun i=>c*r i) ((c:ℂ)*z)=(c:ℂ)*windB r z:=by
  have zp':0<((c:ℂ)*z).im:=by rw [Complex.im_ofReal_mul];exact mul_pos cp zp
  rw [windB_eq _ _ zp',windB_eq _ _ zp,wind,wind]
  have kn:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have p(i:Fin k):Complex.log ((c:ℂ)*z-(↑(c*r i):ℂ))=(Real.log c:ℂ)+Complex.log (z-(r i:ℂ)):=by
    rw [Complex.ofReal_mul,←mul_sub,Complex.log_ofReal_mul cp]
    intro eq;have h:=congrArg Complex.im eq;simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at h;linarith only [h,zp]
  simp only [L,Fintype.card_fin,p,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ kn,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log cp]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
def wingZ(k:ℕ)(t:ℝ):ℂ:=((2*(k:ℝ):ℝ):ℂ)+(t:ℂ)*Complex.I
set_option maxHeartbeats 650000 in
def vWing(k:ℕ)(L α:ℝ):ℂ:=Complex.I*(∫ y:ℝ in Set.Ioi 0, integrand (gammaRoot k) ((L:ℂ)*cis α) (wingZ k y))
end Wick
end
end
end

/-! ### Wick: Gaussian radial moments and the local continuation identity
A finite, degree-dependent multiplier suffices for the local convergence
argument. Computing Gamma moments avoids the stronger sharp uniform bound.
The remaining power-series interchange is adapted from @longvvy's merged proof.
-/
section
open Complex Real MeasureTheory ProbabilityTheory Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def dGQ:ℕ→ℚ
 | 0=>1
 | n+1=>((n:ℚ)+1/2)*dGQ n
theorem dGammaQ(n:ℕ):Real.Gamma ((n:ℝ)+1/2)=Real.sqrt π*(dGQ n:ℝ):=by
 induction n with
 | zero=>simp only [Nat.cast_zero,zero_add,dGQ,Rat.cast_one,mul_one];exact Real.Gamma_one_half_eq
 | succ n h=>
   rw [Nat.cast_succ,show (n:ℝ)+1+1/2=(n+1/2)+1 by ring,Real.Gamma_add_one (by positivity),h]
   simp only [dGQ,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat];ring
theorem dGammaMO(n:ℕ):
 IntegrableOn (fun x:ℝ=>gammaPDF x*x^n) (Ioi 0) ∧ (∫x:ℝ in Ioi 0,gammaPDF x*x^n)=(dGQ n:ℝ):=by
 let s:ℝ:=(n:ℝ)+1/2
 have sp:0<s:=by dsimp only [s];positivity
 have pp:0<Real.sqrt π:=Real.sqrt_pos.mpr Real.pi_pos
 let f:=fun x:ℝ=>Real.exp (-x)*x^(s-1)
 have e(x:ℝ)(hx:x∈Ioi (0:ℝ)):f x/Real.sqrt π=gammaPDF x*x^n:=by
  have pos:0<x:=hx
  rw [gammaPDF,Real.sqrt_mul Real.pi_pos.le,Real.sqrt_eq_rpow]
  dsimp only [f]
  rw [show s-1=(n:ℝ)-(1/2:ℝ) by dsimp only [s];ring,Real.rpow_sub pos,Real.rpow_natCast,Real.sqrt_eq_rpow x]
  ring
 have inte:IntegrableOn f (Ioi 0):=Real.GammaIntegral_convergent sp
 have eq:(∫x:ℝ in Ioi 0,gammaPDF x*x^n)=∫x:ℝ in Ioi 0,f x/Real.sqrt π:=setIntegral_congr_fun measurableSet_Ioi (fun x hx=>(e x hx).symm)
 refine ⟨(inte.div_const _).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact e x hx),?_⟩
 rw [eq,integral_div,show (∫x:ℝ in Ioi 0,f x)=Real.Gamma s from (Real.Gamma_eq_integral sp).symm,dGammaQ]
 field_simp [pp.ne']


theorem dGQFactor(n:ℕ):(dGQ n:ℝ)≤(n.factorial:ℝ):=by
 induction n with
 | zero=>norm_num [dGQ]
 | succ n ih=>
   rw [dGQ,Nat.factorial_succ,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_mul,Nat.cast_succ]
   exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
theorem dShiftedGamma(C:ℝ)(cn:0≤C)(n:ℕ):
 IntegrableOn (fun h:ℝ=>gammaPDF h*(C+h)^n) (Ioi 0) ∧
 (∫h:ℝ in Ioi 0,gammaPDF h*(C+h)^n)≤(n.factorial:ℝ)*Real.exp C:=by
 let t:=fun (i:ℕ)(h:ℝ)=>((C^i)*(n.choose i:ℝ))*(gammaPDF h*h^(n-i))
 have e(h:ℝ):gammaPDF h*(C+h)^n=∑i∈range (n+1),t i h:=by
  rw [add_pow,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  dsimp only [t];ring
 have it(i:ℕ):IntegrableOn (t i) (Ioi 0):=(dGammaMO _).1.const_mul _
 have eq:(∫h:ℝ in Ioi 0,gammaPDF h*(C+h)^n)=∑i∈range (n+1),(C^i*(n.choose i:ℝ))*(dGQ (n-i):ℝ):=by
  simp_rw [e];rw [integral_finset_sum _ (fun i _=>it i)]
  apply Finset.sum_congr rfl;intro i _;rw [show (∫h:ℝ in Ioi 0,t i h)=_ from integral_const_mul _ _,(dGammaMO _).2]
 refine ⟨?_,?_⟩
 · simp_rw [e];exact integrable_finset_sum _ (fun i _=>it i)
 rw [eq]
 apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg cn (n+1)) (Nat.cast_nonneg n.factorial))
 rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i hi
 have cap:=dGQFactor (n-i)
 have ci:0≤C^i*(n.choose i:ℝ):=mul_nonneg (pow_nonneg cn _) (Nat.cast_nonneg _)
 have nu:i≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 have b:(n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ)=(n.factorial:ℝ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial nu
 apply (mul_le_mul_of_nonneg_left cap ci).trans_eq
 rw [←b];field_simp [(show 0<(i.factorial:ℝ) by positivity).ne'] <;>ring
theorem dCoarseMomentBound(k n:ℕ):
 ∫x:ℝ,|OMA.S_mo_507347.H (2*k) x|^n ∂(gaussianReal 0 1) ≤
 (Real.exp (4*(k:ℝ))*((k*n).factorial:ℝ))/(R_conv k)^n:=by
 let C:ℝ:=4*(k:ℝ);let r:=gammaRoot k;let f:=fun h:ℝ=>|gammaP k h|^n
 have cn:0≤C:=by dsimp [C];positivity
 have cap(h:ℝ)(hp:0≤h):|gammaP k h|^n≤(C+h)^(k*n):=by
  have box(i:Fin k):|h-r i|≤C+h:=by
   have p:=gammaRoot_pos i;have u:=gammaRoot_lt_four k i
   change |h-gammaRoot k i|≤4*(k:ℝ)+h
   apply abs_le.mpr;constructor <;>linarith only [hp,p,u,cn]
  have b:|gammaP k h|≤(C+h)^k:=by
   rw [gammaP,Finset.abs_prod]
   apply le_trans (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>box j)) _
   simp
  rw [pow_mul];exact pow_le_pow_left₀ (abs_nonneg _) b n
 have ef(x:ℝ):f (hsq x)=R_conv k^n*|OMA.S_mo_507347.H (2*k) x|^n:=by
  dsimp only [f];rw [←rc_factor,abs_mul,abs_of_pos (R_conv_pos k),mul_pow]
 have it:=integrable_H_abs_pow k n
 have fi:Integrable (fun x:ℝ=>f (hsq x)) (gaussianReal 0 1):=(it.const_mul _).congr (ae_of_all _ fun x=>(ef x).symm)
 have pdf_eq(x:ℝ):pdf x=gaussianPDFReal 0 1 x:=by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
 have law:=square_law f (by simpa only [pdf_eq] using (integrable_gaussianReal_iff_mul_pdf _).mp fi)
 change (∫x:ℝ,f (hsq x) ∂(gaussianReal 0 1))=∫h:ℝ in Ioi 0,gammaPDF h*f h at law
 simp_rw [ef] at law
 rw [integral_const_mul] at law
 have co:Continuous f:=by dsimp [f,gammaP];fun_prop
 have dom:=dShiftedGamma C cn (k*n)
 have hf:IntegrableOn (fun h:ℝ=>gammaPDF h*f h) (Ioi 0):=dom.1.mono' ((gamma_cont.mul co.continuousOn).aestronglyMeasurable measurableSet_Ioi) (by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hp
  rw [Real.norm_of_nonneg (mul_nonneg (gamma_nonneg _) (pow_nonneg (abs_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left (cap h hp.le) (gamma_nonneg _))
 apply (le_div_iff₀ (pow_pos (R_conv_pos k) n)).mpr
 rw [mul_comm,law]
 exact (setIntegral_mono_on hf dom.1 measurableSet_Ioi (fun h hp=>mul_le_mul_of_nonneg_left (cap h hp.le) (gamma_nonneg _))).trans (dom.2.trans_eq (mul_comm _ _))

lemma dAGammaIntegral {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < R_conv k / 2) :
    A_series k (t : ℂ) =
      ∫ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) ∂(gaussianReal 0 1) := by
  have htR : t < R_conv k := by linarith [R_conv_pos k]
  let f : ℕ → ℝ → ℂ := fun m x =>
    (-(t : ℂ) * H_C k (x : ℂ)) ^ m / ((k * m).factorial : ℂ)
  have hmeas : ∀ m, AEStronglyMeasurable (f m) (gaussianReal 0 1) := fun m => by
    have hcont : Continuous (f m) := by
      dsimp [f]
      refine ((continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal)).pow m).div_const _
    exact hcont.aestronglyMeasurable
  have hnorm_f : ∀ m x, ‖f m x‖ = t ^ m / ((k * m).factorial : ℝ) * |OMA.S_mo_507347.H (2 * k) x| ^ m := by
    intro m x
    dsimp [f]
    rw [H_C_ofReal, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht0, Real.norm_eq_abs, mul_pow, Complex.norm_natCast]
    ring
  have hint_norm : ∀ m, Integrable (fun x => ‖f m x‖) (gaussianReal 0 1) := fun m => by
    simp_rw [hnorm_f]
    exact (integrable_H_abs_pow k m).const_mul _
  have hlint_le : ∀ m, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m) := by
    intro m
    have hfm_int : Integrable (f m) (gaussianReal 0 1) :=
      (hint_norm m).mono' (hmeas m) (Filter.Eventually.of_forall (fun _ => le_rfl))
    have h1 : ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) = ENNReal.ofReal (∫ x, ‖f m x‖ ∂(gaussianReal 0 1)) :=
      (ofReal_integral_norm_eq_lintegral_enorm hfm_int).symm
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hnorm_f]
    rw [integral_const_mul]
    have hmb := dCoarseMomentBound k m
    have hfact_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc t ^ m / ((k * m).factorial : ℝ) * ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1)
        ≤ t ^ m / ((k * m).factorial : ℝ) *
            ((Real.exp (4*(k:ℝ))*((k*m).factorial:ℝ))/(R_conv k)^m) := by
          exact mul_le_mul_of_nonneg_left hmb (by positivity)
      _ = Real.exp (4*(k:ℝ))*(t/R_conv k)^m:=by
          rw [div_pow];field_simp [hfact_pos.ne',(R_conv_pos k).ne'] <;>ring
  have htsum_ne_top : ∑' m : ℕ, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≠ ⊤ := by
    have hq_nonneg : 0 ≤ t / R_conv k := div_nonneg ht0 (R_conv_pos k).le
    have hq_lt : t / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr htR
    have hsum_q : Summable (fun m : ℕ => Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ, Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (Real.exp_pos _).le (pow_nonneg hq_nonneg m)) hsum_q]
    exact ENNReal.tsum_le_tsum hlint_le
  have hswap := MeasureTheory.integral_tsum hmeas htsum_ne_top
  have hEk : ∀ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) = ∑' m : ℕ, f m x := fun _ => rfl
  simp_rw [hEk]
  rw [hswap]
  dsimp [A_series]
  congr 1; ext m
  have hfm : (fun x : ℝ => f m x) = fun x : ℝ =>
      ((-1 : ℂ) ^ m * (t : ℂ) ^ m / ((k * m).factorial : ℂ)) *
        (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) := by
    ext x
    dsimp [f]
    rw [H_C_ofReal]
    push_cast
    rw [show (-(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ)) ^ m =
        (-1 : ℂ) ^ m * (t : ℂ) ^ m * (OMA.S_mo_507347.H (2 * k) x : ℂ) ^ m by
      rw [← mul_pow, ← mul_pow]; congr 1; ring]
    ring
  have hHm_int : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) (gaussianReal 0 1) := by
    have hcont : Continuous (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) :=
      ((aeval_int_poly_continuous _).div_const _).pow m
    refine (integrable_H_abs_pow k m).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_pow]))
  have hofReal : ∫ x : ℝ, (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) ∂(gaussianReal 0 1) =
      momentC k m := Complex.ofRealCLM.integral_comp_comm hHm_int
  rw [hfm, integral_const_mul, hofReal]
  ring
theorem project_series_small {k:ℕ} (hk:3≤k) {L:ℝ} (lp:0<L) (ls:L<1/2) :
    A_series k ((R_conv k*L^k:ℝ):ℂ)=∫ h:ℝ in Set.Ioi 0,gammaPDF h • fullMode k (gammaRoot k) L h := by
  letI : NeZero k:=⟨by omega⟩
  have lpow:L^k≤L:=by simpa using pow_le_pow_of_le_one lp.le (show L≤1 by linarith) (show 1≤k by omega)
  have rp:=R_conv_pos k
  have tl:R_conv k*L^k<R_conv k/2 := by nlinarith only [mul_lt_mul_of_pos_left (lpow.trans_lt ls) rp]
  rw [dAGammaIntegral (by positivity) tl]
  simp_rw [E_real_filter L];exact square_law _ (small_full_integrable _ lp.le ls.le)

end Wick
end
end

/-! ### EdgeTools -/
section
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
def wEnergy (n:ℕ)(t:ℝ):ℝ:=(hermU (n+1) t)^2+(hermV (n+1) t)^2/q n t
set_option maxHeartbeats 650000 in
theorem wEnergy_der(n:ℕ)(t:ℝ)(qt:0<q n t):
   HasDerivAt (wEnergy n) (t/2*(hermV (n+1) t)^2/(q n t)^2) t:=by
  have dq:HasDerivAt (q n) (-(t/2)) t:=by
    apply ((hasDerivAt_const t ((n:ℝ)+1+1/2)).sub ((hasDerivAt_pow 2 t).div_const 4)).congr_deriv;dsimp [q];ring
  have w:=((hermUd (n+1) t).pow 2).add (((hermVd n t).pow 2).div dq qt.ne')
  apply w.congr_deriv
  simp only [Pi.pow_apply];field_simp [qt.ne'];ring
set_option maxHeartbeats 650000 in
theorem wEnergy_mono(n:ℕ){x:ℝ}(xp:0≤x)(qe:0<q n x):wEnergy n 0≤wEnergy n x:=by
  have der(t:ℝ)(ht:t∈Set.Icc 0 x):HasDerivAt (wEnergy n) (t/2*(hermV (n+1) t)^2/(q n t)^2) t:=by
    apply wEnergy_der
    dsimp [q] at qe ⊢
    nlinarith only [qe,(sq_le_sq₀ ht.1 xp).mpr ht.2]
  have mon:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) x)
    (fun t ht=>(der t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(der t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht=>by have tp:0≤t:=(interior_subset ht).1;positivity)
  exact mon ⟨le_rfl,xp⟩ ⟨xp,le_rfl⟩ xp
set_option maxHeartbeats 650000 in
theorem weighted_at_critical(k:ℕ)(hk:0<k){x:ℝ}(xp:0≤x)(xq:x^2≤8*(k:ℝ))
   (d0:(derivative (P0 (2*k))).eval x=0):
   |(P0 (2*k)).eval 0|≤Real.sqrt (1+4*(k:ℝ))*Real.exp (-x^2/4)*|(P0 (2*k)).eval x|:=by
  let n:=2*k-1
  have en:n+1=2*k:=by dsimp [n];omega
  have eq:q n x=2*(k:ℝ)+1/2-x^2/4:=by dsimp [q,n];push_cast [Nat.cast_sub (by omega : 1≤2*k)];ring
  have ql:1/2≤q n x:=by rw [eq];linarith only [xq]
  have qz:0<q n x:=by linarith only [ql]
  have w:=wEnergy_mono n xp qz
  rw [wEnergy,wEnergy,en,hermVzero] at w
  have uz:hermU (2*k) 0=(P0 (2*k)).eval 0:=by simp [hermU]
  have v:hermV (2*k) x= -(x/2)*hermU (2*k) x:=by dsimp [hermV,hermU];rw [d0];ring
  rw [uz,v] at w;simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] at w
  have coeff:(x/2)^2/(q n x)≤4*(k:ℝ):=by
    apply (div_le_iff₀ qz).mpr
    nlinarith only [xq,mul_le_mul_of_nonneg_left ql (show 0≤4*(k:ℝ) by positivity)]
  have v2:(-(x/2)*hermU (2*k) x)^2/(q n x)=(x/2)^2/(q n x)*(hermU (2*k) x)^2:=by ring
  rw [v2] at w
  have r:0≤1+4*(k:ℝ):=by positivity
  have oo:0≤Real.sqrt (1+4*(k:ℝ))*Real.exp (-x^2/4)*|(P0 (2*k)).eval x|:=by positivity
  apply (sq_le_sq₀ (abs_nonneg _) oo).mp
  simp only [mul_pow,Real.sq_sqrt r,sq_abs]
  have u: (hermU (2*k) x)^2=Real.exp (-x^2/4)^2*((P0 (2*k)).eval x)^2:=by simp [hermU,mul_pow]
  have e:=mul_le_mul_of_nonneg_right coeff (sq_nonneg (hermU (2*k) x))
  nlinarith only [w,e,u,congrArg (fun y:ℝ=>(k:ℝ)*y) u]
set_option maxHeartbeats 650000 in
theorem last_peak_weighted(m:ℕ):∃ x∈Set.Ioo (beforeLast m) (lastRoot m),
    (P0 (2*(m+2))).eval x<0 ∧
    (∀ y∈Set.Icc 0 (lastRoot m),|(P0 (2*(m+2))).eval y|≤ -((P0 (2*(m+2))).eval x)) ∧
    |(P0 (2*(m+2))).eval 0|≤Real.sqrt (1+4*((m+2:ℕ):ℝ))*Real.exp (-x^2/4)*|(P0 (2*(m+2))).eval x|:=by
  let k:=m+2
  let d:=2*k
  obtain ⟨x,hx,xn,bd⟩:=dominant_negative_lobe m
  have xp:0<x:=(boundPair m).1.trans hx.1
  have loc:IsLocalMin (fun z:ℝ=>(P0 d).eval z) x:=by
    apply (show IsMinOn (fun z:ℝ=>(P0 d).eval z) (Set.Icc 0 (lastRoot m)) x from (fun y hy=> by
      change (P0 d).eval x≤(P0 d).eval y;have w:=bd y hy;linarith only [w,neg_abs_le ((P0 d).eval y)])).isLocalMin (Icc_mem_nhds xp hx.2)
  have d0:=loc.hasDerivAt_eq_zero (Polynomial.hasDerivAt (P0 d) x)
  have b:=gammaRoot_lt_four k (Fin.last (m+1))
  have eq:(lastRoot m)^2/2<4*(k:ℝ):=b
  have ub:x^2≤8*(k:ℝ):=by nlinarith only [eq,(sq_le_sq₀ xp.le (xp.trans hx.2).le).mpr hx.2.le]
  exact ⟨x,hx,xn,bd,weighted_at_critical k (by dsimp [k];omega) xp.le ub d0⟩
end Wick
end
end
section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem powSum_nn(k n:ℕ):0≤rPow k n:=Finset.sum_nonneg (fun i _=>pow_nonneg (gammaRoot_pos i).le n)
set_option maxHeartbeats 650000 in
theorem Catalan_rec(n:ℕ):(catalan (n+1):ℝ)=∑ a∈Finset.range (n+1),(catalan a:ℝ)*(catalan (n-a):ℝ):=by
  rw [catalan_succ,Fin.sum_univ_eq_sum_range (f:=fun a:ℕ=>catalan a*catalan (n-a))];push_cast;rfl
set_option maxHeartbeats 650000 in
theorem catalan_edge_moments(k M:ℕ)(kh:0<k)(mk:M≤k):
  ∀ n:ℕ,n≤M → (k:ℝ)*((k:ℝ)-(M:ℝ))^n*(catalan n:ℝ)≤rPow k n:=by
  let K:ℝ:=k
  let D:=K-(M:ℝ)
  have kp:0<K:=Nat.cast_pos.mpr kh
  have dp:0≤D:=sub_nonneg.mpr (by dsimp [K];exact_mod_cast mk)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro nm
    cases n with
    | zero=> simp [rPow]
    | succ m=>
      let C:=∑ a∈Finset.range (m+1),rPow k a*rPow k (m-a)
      have R:=rPow_recur k m
      change rPow k (m+1)=(1/2-((m+1:ℕ):ℝ))*rPow k m+C at R
      have endpoint:K*rPow k m≤C:=by
        have t:=Finset.single_le_sum (s:=Finset.range (m+1)) (f:=fun a=>rPow k a*rPow k (m-a)) (fun a _=> mul_nonneg (powSum_nn _ _) (powSum_nn _ _)) (show 0∈Finset.range (m+1) by simp)
        simpa [rPow,K,C] using t
      have pen:((m+1:ℕ):ℝ)-1/2≤(M:ℝ):=by
        have w:((m+1:ℕ):ℝ)≤(M:ℝ):=by exact_mod_cast nm
        linarith only [w]
      have paid:D*C≤K*rPow k (m+1):=by
        rw [R];dsimp [D]
        nlinarith only [mul_le_mul_of_nonneg_left endpoint (show 0≤(M:ℝ) by positivity),mul_le_mul_of_nonneg_right pen (mul_nonneg kp.le (powSum_nn k m))]
      have prod(a:ℕ)(ah:a∈Finset.range (m+1)):
        K^2*D^m*((catalan a:ℝ)*(catalan (m-a):ℝ))≤rPow k a*rPow k (m-a):=by
        have a_le:=Finset.mem_range.mp ah
        have h1:=ih a a_le (by omega)
        have h2:=ih (m-a) (by omega) (by omega)
        change K*D^a*(catalan a:ℝ)≤_ at h1
        change K*D^(m-a)*(catalan (m-a):ℝ)≤_ at h2
        have mul:=mul_le_mul h1 h2 (by positivity) (powSum_nn _ _)
        calc _=(K*D^a*(catalan a:ℝ))*(K*D^(m-a)*(catalan (m-a):ℝ)):=by rw [show D^m=D^a*D^(m-a) by rw [←pow_add,show a+(m-a)=m by omega]];ring
             _≤ _:=mul
      have conv:=Finset.sum_le_sum prod
      rw [←Finset.mul_sum,←Catalan_rec] at conv
      change K^2*D^m*(catalan (m+1):ℝ)≤C at conv
      have bound:K*(K*D^(m+1)*(catalan (m+1):ℝ))≤K*rPow k (m+1):=by
        calc _=D*(K^2*D^m*(catalan (m+1):ℝ)):=by rw [pow_succ];ring
             _≤ D*C:=mul_le_mul_of_nonneg_left conv dp
             _≤ _:=paid
      exact le_of_mul_le_mul_left bound kp
end Wick
end
end
end

/-! ### PeakScale -/
noncomputable section
open Complex Real Set Finset Filter Topology Polynomial
namespace Wick
theorem center_fact(k:ℕ)(hk:0<k):
  ((2*k).factorial:ℝ)=(2:ℝ)^k*(k.factorial:ℝ)*|(P0 (2*k)).eval 0|:=by
  have a:=Nat.factorial_eq_mul_doubleFactorial (2*k-1)
  rw [show 2*k-1+1=2*k by omega,Nat.doubleFactorial_two_mul] at a
  have e:=Polynomial.coeff_hermite_explicit k 0
  simp only [add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at e
  rw [← Polynomial.coeff_zero_eq_eval_zero,P0,Polynomial.coeff_map,e]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast a
theorem center_lower(k:ℕ)(hk:0<k):
    ((k:ℝ)/Real.exp 1)^k≤|(P0 (2*k)).eval 0|/(2:ℝ)^k:=by
  let K:ℝ:=k
  let e:=Real.exp 1
  let s:=(K/e)^k
  let c:=|(P0 (2*k)).eval 0|
  have kp:0<K:=Nat.cast_pos.mpr hk
  have ep:0<e:=Real.exp_pos _
  have sp:0≤ s:=by dsimp [s];positivity
  have f:=center_fact k hk
  have lo:=Stirling.le_factorial_stirling (2*k)
  have hi:=factorial_exp_bound k hk
  push_cast at lo
  have p: e≤2*Real.sqrt π:=by
    have sq:=Real.sq_sqrt Real.pi_pos.le
    have root:3/2≤Real.sqrt π:=by nlinarith only [sq,Real.sqrt_nonneg π,Real.pi_gt_three]
    have eu:=Real.exp_one_lt_d9;dsimp only [e];linarith only [eu,root]
  have pos:0<(4:ℝ)^k*(k.factorial:ℝ):=by positivity
  apply le_of_mul_le_mul_left (a:=(4:ℝ)^k*(k.factorial:ℝ)) _ pos
  change (4:ℝ)^k*(k.factorial:ℝ)*s≤4^k*(k.factorial:ℝ)*(c/2^k)
  have eo:Real.sqrt (2*π*(2*K))=2*Real.sqrt π*Real.sqrt K:=by
    rw [show 2*π*(2*K)=4*π*K by ring,Real.sqrt_mul (mul_nonneg (by norm_num) Real.pi_pos.le),Real.sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
  have po:(2*K/e)^(2*k)=4^k*s^2:=by
    rw [show 2*K/e=2*(K/e) by ring,Nat.mul_comm 2 k,pow_mul,mul_pow]
    dsimp only [s];rw [mul_pow,←pow_mul,show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,Nat.mul_comm k 2];rw [pow_mul 2 2 k]
  change Real.sqrt (2*π*(2*K))*(2*K/e)^(2*k)≤_ at lo
  change (k.factorial:ℝ)≤e*Real.sqrt K*s at hi
  rw [eo,po] at lo
  have z:4^k*(k.factorial:ℝ)*s≤((2*k).factorial:ℝ):=by
    apply le_trans _ lo
    have A:=mul_le_mul_of_nonneg_right hi (mul_nonneg (show 0≤(4:ℝ)^k by positivity) sp)
    have B:=mul_le_mul_of_nonneg_right p (mul_nonneg (mul_nonneg (Real.sqrt_nonneg K) (show 0≤(4:ℝ)^k by positivity)) (sq_nonneg s))
    nlinarith only [A,B]
  apply z.trans_eq;rw [f];change (2:ℝ)^k*↑k.factorial*c=4^k*↑k.factorial*(c/2^k)
  have four:(4:ℝ)^k=((2:ℝ)^k)^2:=by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]
  rw [four];field_simp
end Wick
end

/-! ### RepulsionCheck -/
section
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem gamma_ode_eval(k:ℕ){a:ℝ}(ap:0≤a):
    a*(derivative (derivative (gammaPoly k))).eval a+
      (1/2-a)*(derivative (gammaPoly k)).eval a+(k:ℝ)*(gammaPoly k).eval a=0:=by
  let q:=gammaPoly k
  let v:ℝ[X]:=C (1/2:ℝ)*X^2
  let x:=Real.sqrt (2*a)
  have rx:x^2=2*a:=Real.sq_sqrt (by positivity)
  have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
  have ve:v.eval x=a:=by simp [v,rx] <;> ring
  have eq:P0 (2*k)=C ((2:ℝ)^k)*q.comp v:=gamma_poly_id k
  have h:=P_equation (2*k) x
  rw [eq] at h
  simp only [derivative_C_mul,derivative_comp,vn,derivative_mul,derivative_add,derivative_C,derivative_zero,zero_mul,zero_add,derivative_X,one_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,ve,Polynomial.eval_add] at h
  change a*(derivative (derivative q)).eval a+(1/2-a)*(derivative q).eval a+(k:ℝ)*q.eval a=0
  apply mul_left_cancel₀ (show (2:ℝ)^k≠0 by positivity)
  push_cast at h
  linear_combination h/2 + ((2:ℝ)^k)/2*( (derivative q).eval a-(derivative (derivative q)).eval a)*rx
set_option maxHeartbeats 650000 in
theorem prodEval_first {ι:Type*}[DecidableEq ι](s:Finset ι)(r:ι→ℝ)(x:ℝ)(nz:∀i∈s,x-r i≠0):
   (derivative (∏ i∈s,(X-C (r i)))).eval x=((∏ i∈s,(X-C (r i))):ℝ[X]).eval x* ∑ j∈s,(x-r j)⁻¹:=by
  rw [derivative_prod_finset]
  simp only [Polynomial.eval_finsetSum,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  rw [←Finset.mul_prod_erase s (fun l=>x-r l) hj];field_simp [nz j hj]
set_option maxHeartbeats 650000 in
theorem prodEval_second {ι:Type*}[DecidableEq ι](s:Finset ι)(r:ι→ℝ)(x:ℝ)(nz:∀i∈s,x-r i≠0):
   (derivative (derivative (∏ i∈s,(X-C (r i))))).eval x=
    ((∏ i∈s,(X-C (r i))):ℝ[X]).eval x * ((∑ j∈s,(x-r j)⁻¹)^2-∑ j∈s,(x-r j)⁻¹^2):=by
  let p:ℝ[X]:=∏ i∈s,(X-C (r i))
  let S:=fun y:ℝ=>∑ j∈s,(y-r j)⁻¹
  have ev:∀ᶠ y in 𝓝 x,∀i∈s,y-r i≠0:=by
    apply (Filter.eventually_all_finset s).mpr;intro i hi;exact (continuousAt_id.sub continuousAt_const).eventually_ne (nz i hi)
  have eq:(fun y:ℝ=>(derivative p).eval y)=ᶠ[𝓝 x] (fun y=>p.eval y*S y):=by
    filter_upwards [ev] with y hy;exact prodEval_first s r y hy
  have dS:HasDerivAt S (-(∑ j∈s,(x-r j)⁻¹^2)) x:=by
    have t:=HasDerivAt.fun_sum (u:=s) (fun i hi=>((hasDerivAt_id x).sub_const (r i)).inv (nz i hi))
    apply t.congr_deriv;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro i hi;dsimp;field_simp [nz i hi]
  have one: (derivative p).eval x=p.eval x*S x:=prodEval_first s r x nz
  have d:=(((Polynomial.hasDerivAt p x).mul dS).congr_of_eventuallyEq eq).deriv
  rw [(Polynomial.hasDerivAt (derivative p) x).deriv,one] at d
  change (derivative (derivative p)).eval x=_
  dsimp only [S] at d;linear_combination d
end Wick
end
end
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
end
end
end

/-! ### LocalLobe -/
section
section
open Real Set Finset Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem gamma_crit_spacing(m:ℕ){d:ℝ}(hm:d∈Set.Ioo (gLeft m) (gRight m))
  (crit:(derivative (gammaPoly (m+2))).eval d=0):
  (gRight m-d)*((m:ℝ)+1)≤d ∧ d-gLeft m≤(gRight m-d)*((m:ℝ)+1):=by
  let k:=m+2
  let a:=gLeft m
  let b:=gRight m
  let r:=gammaRoot k
  have dp:0<d:=(gLeft_pos m).trans hm.1
  have db:0<b-d:=sub_pos.mpr hm.2
  have da:0<d-a:=sub_pos.mpr hm.1
  have lb(i:Fin (m+1)):r i.castSucc≤a:=(gammaRoot_inc k).monotone (show i.castSucc≤(⟨m,by dsimp [k];omega⟩:Fin k) by change i.val≤ m;omega)
  have p:(gammaPoly k).eval d=∏ i:Fin k,(d-r i):=by simp [gammaPoly,r,Polynomial.eval_prod]
  have nz(i:Fin k):d-r i≠0:=by
    refine Fin.lastCases ?_ (fun l=>?_) i
    · change d-b≠0;exact (sub_neg.mpr hm.2).ne
    · exact (sub_pos.mpr ((lb l).trans_lt hm.1)).ne'
  have ne:(gammaPoly k).eval d≠0:=by rw [p];exact Finset.prod_ne_zero_iff.mpr (fun i _=>nz i)
  have e:=prodEval_first Finset.univ r d (fun i _=>nz i)
  change (derivative (gammaPoly k)).eval d=(gammaPoly k).eval d*∑ i:Fin k,(d-r i)⁻¹ at e
  rw [crit] at e
  have z:∑ i:Fin k,(d-r i)⁻¹=0:=(mul_eq_zero.mp e.symm).resolve_left ne
  rw [Fin.sum_univ_castSucc] at z
  change (∑ i:Fin (m+1),(d-r i.castSucc)⁻¹)+(d-b)⁻¹=0 at z
  have s:(∑ i:Fin (m+1),(d-r i.castSucc)⁻¹)=(b-d)⁻¹:=by
    rw [show d-b= -(b-d) by ring,inv_neg] at z;linarith
  have small(i:Fin (m+1)):d⁻¹≤(d-r i.castSucc)⁻¹:=by
    apply inv_anti₀ (sub_pos.mpr ((lb i).trans_lt hm.1));linarith only [gammaRoot_pos i.castSucc]
  have large(i:Fin (m+1)):(d-r i.castSucc)⁻¹≤(d-a)⁻¹:=
    inv_anti₀ da (sub_le_sub_left (lb i) _)
  have low:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin (m+1)) _=> small i)
  have hi:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin (m+1)) _=>large i)
  rw [s] at low hi
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at low hi
  change (b-d)*((m:ℝ)+1)≤d ∧ d-a≤(b-d)*((m:ℝ)+1)
  constructor
  · have w:=mul_le_mul_of_nonneg_right low (mul_pos dp db).le
    field_simp [dp.ne',db.ne'] at low
    linarith only [low]
  · field_simp [db,da] at hi;linarith only [hi]
end Wick
end
end
section
open Real Set Finset
noncomputable section
end
end
end

/-! ### CriticalPeakScale -/
noncomputable section
open Complex Real Set Finset Filter Topology Polynomial
namespace Wick
theorem critical_peak_scale (m:ℕ):∃ d∈Set.Ioo (gLeft m) (gRight m),
  let k:=m+2
  (derivative (gammaPoly k)).eval d=0 ∧
  ((k:ℝ)/Real.exp 1)^k*Real.exp (d/2)≤Real.sqrt (1+4*(k:ℝ))*|gammaP k d|:=by
  obtain ⟨x,hx,neg,bd,lo⟩:=last_peak_weighted m
  let k:=m+2
  let v:ℝ[X]:=C (1/2:ℝ)*X^2
  have ap:0<beforeLast m:=(boundPair m).1
  have xp:0<x:=ap.trans hx.1
  have hm:x^2/2∈Set.Ioo (gLeft m) (gRight m):=by
    constructor
    · dsimp [gLeft];nlinarith only [mul_pos (sub_pos.mpr hx.1) (add_pos xp ap)]
    · dsimp [gRight];nlinarith only [mul_pos (sub_pos.mpr hx.2) (add_pos xp (xp.trans hx.2))]
  have loc:IsLocalMin (fun z:ℝ=>(P0 (2*k)).eval z) x:=by
    apply (show IsMinOn (fun z:ℝ=>(P0 (2*k)).eval z) (Set.Icc 0 (lastRoot m)) x from (fun y hy=> by
      change (P0 (2*k)).eval x≤(P0 (2*k)).eval y;have w:=bd y hy;change |(P0 (2*k)).eval y|≤_ at w;linarith only [w,neg_abs_le ((P0 (2*k)).eval y)])).isLocalMin (Icc_mem_nhds xp hx.2)
  have d0:=loc.hasDerivAt_eq_zero (Polynomial.hasDerivAt (P0 (2*k)) x)
  have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
  have ve:v.eval x=x^2/2:=by simp [v];ring
  have eq:P0 (2*k)=C ((2:ℝ)^k)*(gammaPoly k).comp v:=gamma_poly_id k
  rw [eq] at d0
  simp only [derivative_C_mul,derivative_comp,vn,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,ve] at d0
  have dk:(derivative (gammaPoly k)).eval (x^2/2)=0:=(mul_eq_zero.mp ((mul_eq_zero.mp d0).resolve_left (by positivity))).resolve_left xp.ne'
  refine ⟨x^2/2,hm,dk,?_⟩
  rw [show x^2/2/2=x^2/4 by ring]
  have c:=center_lower k (by dsimp [k];omega)
  have p:=mul_le_mul_of_nonneg_right lo (Real.exp_pos (x^2/4)).le
  have ex:Real.exp (-x^2/4)*Real.exp (x^2/4)=1:=by rw [←Real.exp_add,show -x^2/4+x^2/4=0 by ring,Real.exp_zero]
  have o: |(P0 (2*k)).eval 0| *Real.exp (x^2/4)≤Real.sqrt (1+4*(k:ℝ))*|(P0 (2*k)).eval x|:=by
    calc _≤_:=p
         _=Real.sqrt (1+4*(k:ℝ))*|(P0 (2*k)).eval x| *(Real.exp (-x^2/4)*Real.exp (x^2/4)):=by dsimp [k];ring
         _=_:=by rw [ex,mul_one]
  have eq:|gammaP k (x^2/2)|=|(P0 (2*k)).eval x|/(2:ℝ)^k:=by rw [gammaP,←gammaProd,abs_div,abs_of_pos (pow_pos (by norm_num:0<(2:ℝ)) k)]
  rw [eq]
  apply (mul_le_mul_of_nonneg_right c (Real.exp_pos _).le).trans
  have q:=div_le_div_of_nonneg_right o (show 0≤(2:ℝ)^k by positivity)
  change |(P0 (2*k)).eval 0| / 2^k * Real.exp (x^2/4) ≤ Real.sqrt (1+4*(k:ℝ)) * (|(P0 (2*k)).eval x| / 2^k)
  simpa only [div_mul_eq_mul_div, ←mul_div_assoc] using q
end Wick
end

/-! ### SecondEdge -/
noncomputable section
open Real Set Finset Filter Topology
namespace Wick
theorem pair_edge_lower(m N:ℕ)(nh:N≤ m+2){c:ℝ}(cp:0≤c)
   (sep:((m+2:ℕ):ℝ)*c^N+(4*((m+2:ℕ):ℝ))^N<
     ((m+2:ℕ):ℝ)*(((m+2:ℕ):ℝ)-(N:ℝ))^N*(catalan N:ℝ)):
   c<gLeft m:=by
  let k:=m+2
  by_contra! bad
  have cap(i:Fin (m+1)):gammaRoot k i.castSucc≤c:=by
    apply le_trans _ bad
    apply (gammaRoot_inc k).monotone (show i.castSucc≤(⟨m,by dsimp [k];omega⟩:Fin k) by change i.val≤ m;omega)
  have rest:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin (m+1)) _=>pow_le_pow_left₀ (gammaRoot_pos i.castSucc).le (cap i) N)
  have tail: (gammaRoot k (Fin.last (m+1)))^N≤(4*(k:ℝ))^N:=pow_le_pow_left₀ (gammaRoot_pos _).le (gammaRoot_lt_four k _).le N
  have eq:rPow k N=(∑ i:Fin (m+1),(gammaRoot k i.castSucc)^N)+(gammaRoot k (Fin.last (m+1)))^N:=
      Fin.sum_univ_castSucc _
  have low:=catalan_edge_moments k N (by dsimp [k];omega) nh N le_rfl
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rest
  have kk:((m+1:ℕ):ℝ)≤(k:ℝ):=by dsimp [k];push_cast;linarith
  change (k:ℝ)*c^N+(4*(k:ℝ))^N<_ at sep
  linarith only [sep,low,eq,tail,rest,mul_le_mul_of_nonneg_right kk (pow_nonneg cp N)]
theorem cat24_value:catalan 24=1289904147324:=by
  have h0:Nat.centralBinom 0=1:=rfl
  have h1:Nat.centralBinom 1=2:=by have v:=Nat.succ_mul_centralBinom_succ 0;norm_num only [Nat.reduceAdd,Nat.reduceMul,h0] at v;omega
  have h2:Nat.centralBinom 2=6:=by have v:=Nat.succ_mul_centralBinom_succ 1;norm_num only [Nat.reduceAdd,Nat.reduceMul,h1] at v;omega
  have h3:Nat.centralBinom 3=20:=by have v:=Nat.succ_mul_centralBinom_succ 2;norm_num only [Nat.reduceAdd,Nat.reduceMul,h2] at v;omega
  have h4:Nat.centralBinom 4=70:=by have v:=Nat.succ_mul_centralBinom_succ 3;norm_num only [Nat.reduceAdd,Nat.reduceMul,h3] at v;omega
  have h5:Nat.centralBinom 5=252:=by have v:=Nat.succ_mul_centralBinom_succ 4;norm_num only [Nat.reduceAdd,Nat.reduceMul,h4] at v;omega
  have h6:Nat.centralBinom 6=924:=by have v:=Nat.succ_mul_centralBinom_succ 5;norm_num only [Nat.reduceAdd,Nat.reduceMul,h5] at v;omega
  have h7:Nat.centralBinom 7=3432:=by have v:=Nat.succ_mul_centralBinom_succ 6;norm_num only [Nat.reduceAdd,Nat.reduceMul,h6] at v;omega
  have h8:Nat.centralBinom 8=12870:=by have v:=Nat.succ_mul_centralBinom_succ 7;norm_num only [Nat.reduceAdd,Nat.reduceMul,h7] at v;omega
  have h9:Nat.centralBinom 9=48620:=by have v:=Nat.succ_mul_centralBinom_succ 8;norm_num only [Nat.reduceAdd,Nat.reduceMul,h8] at v;omega
  have h10:Nat.centralBinom 10=184756:=by have v:=Nat.succ_mul_centralBinom_succ 9;norm_num only [Nat.reduceAdd,Nat.reduceMul,h9] at v;omega
  have h11:Nat.centralBinom 11=705432:=by have v:=Nat.succ_mul_centralBinom_succ 10;norm_num only [Nat.reduceAdd,Nat.reduceMul,h10] at v;omega
  have h12:Nat.centralBinom 12=2704156:=by have v:=Nat.succ_mul_centralBinom_succ 11;norm_num only [Nat.reduceAdd,Nat.reduceMul,h11] at v;omega
  have h13:Nat.centralBinom 13=10400600:=by have v:=Nat.succ_mul_centralBinom_succ 12;norm_num only [Nat.reduceAdd,Nat.reduceMul,h12] at v;omega
  have h14:Nat.centralBinom 14=40116600:=by have v:=Nat.succ_mul_centralBinom_succ 13;norm_num only [Nat.reduceAdd,Nat.reduceMul,h13] at v;omega
  have h15:Nat.centralBinom 15=155117520:=by have v:=Nat.succ_mul_centralBinom_succ 14;norm_num only [Nat.reduceAdd,Nat.reduceMul,h14] at v;omega
  have h16:Nat.centralBinom 16=601080390:=by have v:=Nat.succ_mul_centralBinom_succ 15;norm_num only [Nat.reduceAdd,Nat.reduceMul,h15] at v;omega
  have h17:Nat.centralBinom 17=2333606220:=by have v:=Nat.succ_mul_centralBinom_succ 16;norm_num only [Nat.reduceAdd,Nat.reduceMul,h16] at v;omega
  have h18:Nat.centralBinom 18=9075135300:=by have v:=Nat.succ_mul_centralBinom_succ 17;norm_num only [Nat.reduceAdd,Nat.reduceMul,h17] at v;omega
  have h19:Nat.centralBinom 19=35345263800:=by have v:=Nat.succ_mul_centralBinom_succ 18;norm_num only [Nat.reduceAdd,Nat.reduceMul,h18] at v;omega
  have h20:Nat.centralBinom 20=137846528820:=by have v:=Nat.succ_mul_centralBinom_succ 19;norm_num only [Nat.reduceAdd,Nat.reduceMul,h19] at v;omega
  have h21:Nat.centralBinom 21=538257874440:=by have v:=Nat.succ_mul_centralBinom_succ 20;norm_num only [Nat.reduceAdd,Nat.reduceMul,h20] at v;omega
  have h22:Nat.centralBinom 22=2104098963720:=by have v:=Nat.succ_mul_centralBinom_succ 21;norm_num only [Nat.reduceAdd,Nat.reduceMul,h21] at v;omega
  have h23:Nat.centralBinom 23=8233430727600:=by have v:=Nat.succ_mul_centralBinom_succ 22;norm_num only [Nat.reduceAdd,Nat.reduceMul,h22] at v;omega
  have h24:Nat.centralBinom 24=32247603683100:=by have v:=Nat.succ_mul_centralBinom_succ 23;norm_num only [Nat.reduceAdd,Nat.reduceMul,h23] at v;omega
  have p:=succ_mul_catalan_eq_centralBinom 24;rw [h24] at p;omega
theorem second_upper_edge(m:ℕ)(hk:1024≤ m+2):3*((m+2:ℕ):ℝ)<gLeft m:=by
  let K:ℝ:=m+2
  have K0:0<K:=by dsimp [K];positivity
  have Kb:1024≤K:=by dsimp [K];exact_mod_cast hk
  apply pair_edge_lower m 24 (by omega) (by positivity)
  push_cast;change K*(3*K)^24+(4*K)^24<K*(K-24)^24*(catalan 24:ℝ)
  have a:125/128*K≤K-24:=by linarith only [Kb]
  have b:=pow_le_pow_left₀ (show 0≤125/128*K by positivity) a 24
  rw [cat24_value];norm_num only [Nat.cast_ofNat]
  rw [mul_pow] at b;rw [mul_pow,mul_pow]
  let C:ℝ:=1289904147324
  have L:(3:ℝ)^24+(4:ℝ)^24/1024 <C*(125/128:ℝ)^24:=by norm_num [C]
  have E:=mul_lt_mul_of_pos_right L (mul_pos K0 (pow_pos K0 24))
  have F:=mul_le_mul_of_nonneg_right Kb (show 0≤K^24*(4:ℝ)^24/1024 by positivity)
  have G:=mul_le_mul_of_nonneg_left b (show 0≤K*C by dsimp [C];positivity)
  change K*((3:ℝ)^24*K^24)+(4:ℝ)^24*K^24<K*(K-24)^24*C
  linarith only [E,F,G]
end Wick
end

/-! ### RectRotation -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem rect_rotate {f:ℂ→ℂ}(fc:ContinuousOn f bankSet)(fd:DifferentiableOn ℂ f bankOpen)
   {a C p q:ℝ}(ap:0<a)(cp:0≤C)(pp:0<p)(qp:0<q)
   (bound:∀ x y:ℝ,a≤x→0≤y→ ‖f ((x:ℂ)+(y:ℂ)*I)‖≤C*Real.exp ((-p)*x+(-q)*y)):
   (∫ x:ℝ in Set.Ioi a, f (x:ℂ))=I*(∫ y:ℝ in Set.Ioi 0,f ((a:ℂ)+(y:ℂ)*I)):=by
  let Z:=fun x y:ℝ=>(x:ℂ)+(y:ℂ)*I
  let B:=fun t:ℝ=>f (t:ℂ)
  let V:=fun t:ℝ=>f (Z a t)
  have bx(x y:ℝ)(hx:a≤x)(hy:0≤y):‖f (Z x y)‖≤C*Real.exp ((-p)*x):=
    (bound x y hx hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr qp.le) hy])) cp)
  have byy(x y:ℝ)(hx:a≤x)(hy:0≤y):‖f (Z x y)‖≤C*Real.exp ((-q)*y):=
    (bound x y hx hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pp.le) (ap.le.trans hx)])) cp)
  have bc:ContinuousOn B (Set.Ioi a):=fc.comp Complex.continuous_ofReal.continuousOn (fun x hx=>⟨ap.trans hx,le_rfl⟩)
  have vc:ContinuousOn V (Set.Ioi 0):=fc.comp (show Continuous (Z a) by unfold Z;fun_prop).continuousOn (fun y hy=>by simpa [bankSet,Z] using And.intro ap hy.le)
  have bi:IntegrableOn B (Set.Ioi a):=by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr pp) a).const_mul C).mono' (bc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;simpa [Z,B] using bx x 0 hx.le le_rfl
  have vi:IntegrableOn V (Set.Ioi 0):=by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr qp) 0).const_mul C).mono' (vc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact byy a y le_rfl hy.le
  let X:=fun n:ℕ=>a+n
  have npos(n:ℕ):0≤(n:ℝ):=by positivity
  have ax(n:ℕ):a≤X n:=by dsimp [X];linarith only [npos n]
  have xn:Tendsto X atTop atTop:=tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have bottom:Tendsto (fun n:ℕ=>horiz f a (X n) 0) atTop (𝓝 (∫ x:ℝ in Set.Ioi a,B x)):=by
    simpa [horiz,B] using intervalIntegral_tendsto_integral_Ioi a bi xn
  have left:Tendsto (fun n:ℕ=>vert f a 0 (n:ℝ)) atTop (𝓝 (I*(∫ y:ℝ in Set.Ioi 0,V y))):=
    (intervalIntegral_tendsto_integral_Ioi 0 vi tendsto_natCast_atTop_atTop).const_mul I
  have dec(c:ℝ)(cp':0<c):Tendsto (fun n:ℕ=>C*Real.exp ((-c)*(n:ℝ))*(n:ℝ)) atTop (𝓝 0):=by
    have h:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c cp').comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_assoc,mul_left_comm,mul_comm] using h
  have top:Tendsto (fun n:ℕ=>horiz f a (X n) (n:ℝ)) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n:ℕ=>C*Real.exp ((-q)*(n:ℝ))*(n:ℝ)) _ (dec q qp)
    intro n
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=X n) (C:=C*Real.exp ((-q)*(n:ℝ))) (f:=fun x:ℝ=>f (Z x (n:ℝ))) (fun x hx=>by rw [Set.uIoc_of_le (ax n)] at hx;exact byy x n hx.1.le (npos n))
    simpa only [horiz,Z,X,add_sub_cancel_left,abs_of_nonneg (npos n)] using h
  have right:Tendsto (fun n:ℕ=>vert f (X n) 0 (n:ℝ)) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n:ℕ=>C*Real.exp ((-p)*(n:ℝ))*(n:ℝ)) _ (dec p pp)
    intro n
    rw [vert,norm_mul,Complex.norm_I,one_mul]
    have xle:(n:ℝ)≤X n:=by dsimp [X];linarith only [ap]
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(n:ℝ)) (C:=C*Real.exp ((-p)*(n:ℝ))) (f:=fun y:ℝ=>f (Z (X n) y)) (fun y hy=>by
      rw [Set.uIoc_of_le (npos n)] at hy
      exact (bx (X n) y (ax n) hy.1.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left xle (neg_nonpos.mpr pp.le))) cp))
    simpa only [Z,sub_zero,abs_of_nonneg (npos n)] using h
  have eq(n:ℕ):horiz f a (X n) 0-horiz f a (X n) (n:ℝ)+vert f (X n) 0 (n:ℝ)-vert f a 0 (n:ℝ)=0:=
    bank_rect fc fd ap (ap.trans_le (ax n)) (npos n)
  have e:=tendsto_nhds_unique (((bottom.sub top).add right).sub left) (tendsto_const_nhds.congr (fun n=>(eq n).symm))
  simpa only [sub_zero,add_zero,sub_eq_zero] using e
end Wick
end

/-! ### WingCheck -/
section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem quadrant_wind(k:ℕ)[NeZero k]{x y:ℝ}(hx:2*(k:ℝ)≤x)(hy:0≤y):
   let z:ℂ:=(x:ℂ)+(y:ℂ)*I
   |(windB (gammaRoot k) z).re|≤x ∧ y≤(windB (gammaRoot k) z).im:=by
  let r:=gammaRoot k
  let z:ℂ:=(x:ℂ)+(y:ℂ)*I
  let V:=windB r z
  have zx:z.re=x:=by simp [z]
  have zy:z.im=y:=by simp [z]
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have xp:0≤x:=by linarith only [kp,hx]
  have yi:y≤V.im:=by
    rcases hy.eq_or_lt with yy|yy
    · have z0:z=(x:ℂ):=by simp [z,←yy]
      change y≤(windB r z).im
      rw [z0,←yy,windB_real,Complex.im_ofReal_mul]
      apply mul_nonneg (show 0≤ampP r x by unfold ampP;positivity)
      rw [show (cis (shellPhase r x)).im=Real.sin (shellPhase r x) by simp [cis,Complex.exp_im]]
      apply Real.sin_nonneg_of_mem_Icc;rw [shellPhase,Fintype.card_fin];constructor
      · positivity
      · have hh:above r x≤k:=by simpa [above] using Finset.card_filter_le Finset.univ (fun i:Fin k=>x<r i)
        have h:((above r x:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast hh
        apply (div_le_iff₀ kp).mpr;nlinarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
    · exact zy ▸ wind_im_ge r (show 0<z.im by rw [zy];exact yy)
  have cap(i:Fin k): (x-r i)^2+y^2≤x^2+y^2:=by
    have n:=gammaRoot_lt_four k i;have p:=gammaRoot_pos i
    have l:0≤2*x-r i:=by linarith only [hx,n,show gammaRoot k i=r i from rfl]
    nlinarith only [mul_nonneg p.le l,show gammaRoot k i=r i from rfl]
  have norm:=wind_norm_sq_avg r z
  simp only [zx,zy] at norm
  have b:= (vAvg_mono cap).trans_eq (vAvg_const k (x^2+y^2))
  change ‖V‖^2≤_ at norm
  rw [Complex.sq_norm,Complex.normSq_apply] at norm
  have re:V.re^2≤x^2:=by linarith only [norm,b,(sq_le_sq₀ hy (hy.trans yi)).mpr yi]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) xp).mp (by simpa only [sq_abs] using re),yi⟩
set_option maxHeartbeats 650000 in
theorem quadrant_integrand(k:ℕ)[NeZero k]{x y L α:ℝ}(hx:2*(k:ℝ)≤x)(hy:0≤y)(lp:0≤L)(sp:0≤Real.sin α):
   ‖integrand (gammaRoot k) ((L:ℂ)*cis α) ((x:ℂ)+(y:ℂ)*I)‖≤
      Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-(1-L)*x+(-(L*Real.sin α))*y):=by
  let z:ℂ:=(x:ℂ)+(y:ℂ)*I
  let V:=windB (gammaRoot k) z
  have h:=quadrant_wind k hx hy
  change |V.re|≤x ∧ y≤V.im at h
  have c:Real.cos α*V.re≤x:=calc
    _≤|Real.cos α| * |V.re|:=(le_abs_self _).trans_eq (abs_mul _ _)
    _≤1*|V.re|:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _≤x:=by simpa only [one_mul] using h.1
  have s:=mul_le_mul_of_nonneg_left h.2 sp
  have re:(((L:ℂ)*cis α)*V).re≤L*x-L*Real.sin α*y:=by
    rw [mul_assoc,Complex.re_ofReal_mul,Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
    nlinarith only [mul_le_mul_of_nonneg_left c lp,mul_le_mul_of_nonneg_left s lp]
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have zx:z.re=x:=by simp [z]
  have rho:=rho_bound (show 0<2*(k:ℝ) by positivity) z (zx.symm ▸ hx)
  rw [integrand,norm_mul,Complex.norm_exp]
  apply (mul_le_mul (Real.exp_le_exp.mpr re) rho (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [zx,←mul_assoc,←Real.exp_add,mul_comm];congr 2;ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem movingLaplace_analytic (v w:ℝ→ℂ) (vc:ContinuousOn v (Set.Ioi 0)) (wc:ContinuousOn w (Set.Ioi 0))
   {C M l a:ℝ}(c0:0≤C)(m0:0≤M)(ap:0<a)(vb:∀ t:ℝ,0<t → ‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t))
   (wb:∀ t:ℝ,0<t → ‖w t‖≤M+2*t):
   AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)) (l:ℂ):=by
  let U:=Metric.ball (l:ℂ) (a/4)
  let f:=fun (z:ℂ)(t:ℝ)=>v t*Complex.exp (z*w t)
  let df:=fun (z:ℂ)(t:ℝ)=>w t*f z t
  let K:=C*Real.exp ((a/4*M))
  let b:=fun t:ℝ=>K*Real.exp (-(a/2)*t)
  have kp:0≤K:=mul_nonneg c0 (Real.exp_pos _).le
  have bi:IntegrableOn b (Set.Ioi 0):=(integrableOn_exp_mul_Ioi (by linarith:-(a/2)<0) 0).const_mul K
  have xi:IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi 0):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=a/2) (by norm_num) one_pos (by positivity)
    simpa using h
  have wi:IntegrableOn (fun t:ℝ=>(M+2*t)*b t) (Set.Ioi 0):=by
    apply ((bi.const_mul M).add (xi.const_mul (2*K))).congr
    exact ae_of_all _ (fun t=>by dsimp [b];ring)
  have fc(z:ℂ):ContinuousOn (f z) (Set.Ioi 0):=vc.mul (continuousOn_const.mul wc).cexp
  have bound(z:ℂ)(zu:z∈U)(t:ℝ)(tp:0<t):‖f z t‖≤b t:=by
    have dz:‖z-(l:ℂ)‖<a/4:=by simpa [U,Metric.mem_ball,dist_eq_norm] using zu
    have diff: ((z-(l:ℂ))*w t).re ≤ a/4*(M+2*t):=(Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul dz.le (wb t tp) (norm_nonneg _) (by positivity))
    have eq:f z t=(v t*Complex.exp ((l:ℂ)*w t))*Complex.exp ((z-(l:ℂ))*w t):=by
      dsimp only [f];rw [mul_assoc,←Complex.exp_add];congr 2;ring
    rw [eq,norm_mul,Complex.norm_exp]
    calc _ ≤ (C*Real.exp (-a*t))*Real.exp (a/4*(M+2*t)):=mul_le_mul (vb t tp) (Real.exp_le_exp.mpr diff) (Real.exp_pos _).le (mul_nonneg c0 (Real.exp_pos _).le)
         _=b t:=by dsimp [b,K];rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add];congr 2;ring
  have D:DifferentiableOn ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi 0,f z t) U:=by
    intro z zu
    have fi:IntegrableOn (f z) (Set.Ioi 0):=bi.mono' ((fc z).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact bound z zu t ht)
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=df) (bound:=fun t=>(M+2*t)*b t) (Metric.isOpen_ball.mem_nhds zu)
      (Eventually.of_forall fun z=>(fc z).aestronglyMeasurable measurableSet_Ioi) fi ((wc.mul (fc z)).aestronglyMeasurable measurableSet_Ioi) _ wi
      (ae_of_all _ fun t z _=>?_)).2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;intro x hx
      dsimp only [df];rw [norm_mul];exact mul_le_mul (wb t ht) (bound x hx t ht) (norm_nonneg _) (by linarith only [m0,show 0<t from ht])
    · simpa [f,df,mul_left_comm,mul_comm,mul_assoc] using (((hasDerivAt_id z).mul_const (w t)).cexp).const_mul (v t)
  exact D.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
def vWingC(k:ℕ)(α:ℝ)(z:ℂ):ℂ:=I*(∫ t:ℝ in Set.Ioi 0, integrand (gammaRoot k) (z*cis α) (wingZ k t))
set_option maxHeartbeats 650000 in
theorem vertical_deformation(k:ℕ)[NeZero k]{L α:ℝ}(lp:0<L)(ls:L<1)(sp:0<Real.sin α):
    (∫ x:ℝ in Set.Ioi (2*(k:ℝ)), integrand (gammaRoot k) ((L:ℂ)*cis α) (x:ℂ))=vWingC k α (L:ℂ):=by
  let r:=gammaRoot k
  let b:=(L:ℂ)*cis α
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  exact rect_rotate (integrand_cont r b) (integrand_diff r b) (show 0<2*(k:ℝ) by positivity)
    (Real.sqrt_nonneg (π/(2*(k:ℝ)))) (sub_pos.mpr ls) (mul_pos lp sp)
    (fun _ _ hx hy=>quadrant_integrand k hx hy lp.le sp.le)
set_option maxHeartbeats 650000 in
theorem vWing_analytic(k:ℕ)[NeZero k]{l α:ℝ}(lp:0<l)(sp:0<Real.sin α):
    AnalyticAt ℂ (vWingC k α) (l:ℂ):=by
  let r:=gammaRoot k
  let x:=2*(k:ℝ)
  let v:=fun t:ℝ=>rho (wingZ k t)
  let w:=fun t:ℝ=>cis α*windB r (wingZ k t)
  let C:=Real.sqrt (π/x)*Real.exp (-(1-l)*x)
  let a:=l*Real.sin α
  let M:=x+∑ i:Fin k,|r i|
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have xp:0<x:=by dsimp [x];positivity
  have zc:Continuous (wingZ k):=by unfold wingZ;fun_prop
  have zr(t:ℝ):(wingZ k t).re=x:=by simp [wingZ,x]
  have zi(t:ℝ):(wingZ k t).im=t:=by simp [wingZ]
  have vc:ContinuousOn v (Set.Ioi 0):=fun t _=>((rho_diff _ ((zr t).symm ▸ xp)).continuousAt.comp zc.continuousAt).continuousWithinAt
  have wc:ContinuousOn w (Set.Ioi 0):=continuousOn_const.mul ((windB_cont r).comp zc.continuousOn (fun t ht=>by simpa only [closedU,Set.mem_setOf_eq,zi] using ht.le))
  have eq(z:ℂ)(t:ℝ):v t*Complex.exp (z*w t)=integrand r (z*cis α) (wingZ k t):=by dsimp only [v,w,integrand];rw [mul_assoc z];ring
  have vb(t:ℝ)(tp:0<t):‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t):=by
    rw [eq];apply (quadrant_integrand k (show 2*(k:ℝ)≤x from le_rfl) tp.le lp.le sp.le).trans_eq
    dsimp [C,a,x];rw [Real.exp_add,mul_assoc]
  have wb(t:ℝ)(tp:0<t):‖w t‖≤M+2*t:=by
    dsimp only [w];rw [norm_mul,cis_norm,one_mul]
    have z:‖wingZ k t‖≤x+t:=by
      apply (norm_add_le _ _).trans_eq
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,Complex.norm_I,mul_one]
    apply (windB_le r _).trans;dsimp [M];linarith only [z,tp]
  have A:=movingLaplace_analytic v w vc wc (show 0≤C by dsimp [C];positivity) (show 0≤M by dsimp [M];positivity) (mul_pos lp sp) vb wb
  have E(z:ℂ):vWingC k α z=I*(∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)):=by unfold vWingC;simp_rw [eq];rfl
  simp_rw [show vWingC k α = fun z:ℂ=>I*(∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)) from funext E]
  exact analyticAt_const.mul A
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem movingLaplace_on {T:ℝ} (T0:0≤T) (v w:ℝ→ℂ) (vc:ContinuousOn v (Set.Ioi T)) (wc:ContinuousOn w (Set.Ioi T))
   {C M l a:ℝ}(c0:0≤C)(m0:0≤M)(ap:0<a)(vb:∀ t:ℝ,T<t → ‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t))
   (wb:∀ t:ℝ,T<t → ‖w t‖≤M+2*t):
   AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi T,v t*Complex.exp (z*w t)) (l:ℂ):=by
  let U:=Metric.ball (l:ℂ) (a/4)
  let f:=fun (z:ℂ)(t:ℝ)=>v t*Complex.exp (z*w t)
  let df:=fun (z:ℂ)(t:ℝ)=>w t*f z t
  let K:=C*Real.exp ((a/4*M))
  let b:=fun t:ℝ=>K*Real.exp (-(a/2)*t)
  have kp:0≤K:=mul_nonneg c0 (Real.exp_pos _).le
  have bi:IntegrableOn b (Set.Ioi T):=(integrableOn_exp_mul_Ioi (by linarith:-(a/2)<0) T).const_mul K
  have xi:IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi T):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=a/2) (by norm_num) one_pos (by positivity)
    exact (show IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi 0) by simpa using h).mono_set (Set.Ioi_subset_Ioi T0)
  have wi:IntegrableOn (fun t:ℝ=>(M+2*t)*b t) (Set.Ioi T):=by
    apply ((bi.const_mul M).add (xi.const_mul (2*K))).congr
    exact ae_of_all _ (fun t=>by dsimp [b];ring)
  have fc(z:ℂ):ContinuousOn (f z) (Set.Ioi T):=vc.mul (continuousOn_const.mul wc).cexp
  have bound(z:ℂ)(zu:z∈U)(t:ℝ)(tp:T<t):‖f z t‖≤b t:=by
    have dz:‖z-(l:ℂ)‖<a/4:=by simpa [U,Metric.mem_ball,dist_eq_norm] using zu
    have diff: ((z-(l:ℂ))*w t).re ≤ a/4*(M+2*t):=(Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul dz.le (wb t tp) (norm_nonneg _) (by positivity))
    have eq:f z t=(v t*Complex.exp ((l:ℂ)*w t))*Complex.exp ((z-(l:ℂ))*w t):=by
      dsimp only [f];rw [mul_assoc,←Complex.exp_add];congr 2;ring
    rw [eq,norm_mul,Complex.norm_exp]
    calc _ ≤ (C*Real.exp (-a*t))*Real.exp (a/4*(M+2*t)):=mul_le_mul (vb t tp) (Real.exp_le_exp.mpr diff) (Real.exp_pos _).le (mul_nonneg c0 (Real.exp_pos _).le)
         _=b t:=by dsimp [b,K];rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add];congr 2;ring
  have D:DifferentiableOn ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi T,f z t) U:=by
    intro z zu
    have fi:IntegrableOn (f z) (Set.Ioi T):=bi.mono' ((fc z).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact bound z zu t ht)
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=df) (bound:=fun t=>(M+2*t)*b t) (Metric.isOpen_ball.mem_nhds zu)
      (Eventually.of_forall fun z=>(fc z).aestronglyMeasurable measurableSet_Ioi) fi ((wc.mul (fc z)).aestronglyMeasurable measurableSet_Ioi) _ wi
      (ae_of_all _ fun t z _=>?_)).2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;intro x hx
      dsimp only [df];rw [norm_mul];exact mul_le_mul (wb t ht) (bound x hx t ht) (norm_nonneg _) (by linarith only [m0,show 0<t from T0.trans_lt ht])
    · simpa [f,df,mul_left_comm,mul_comm,mul_assoc] using (((hasDerivAt_id z).mul_const (w t)).cexp).const_mul (v t)
  exact D.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
end Wick
end
end
end

/-! ### AxisRepresentation -/
section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem positive_real_wind(k:ℕ)[NeZero k]{h:ℝ}(hh:2*(k:ℝ)≤h):
   0≤(windB (gammaRoot k) (h:ℂ)).re:=by
  classical
  let r:=gammaRoot k
  let s:=Finset.univ.filter (fun i:Fin k=>h<r i)
  have kn:0<k:=Nat.pos_of_ne_zero (NeZero.ne k)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr kn
  have ub:(∑ i∈s,r i)≤∑ i:Fin k,r i:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>(gammaRoot_pos i).le)
  have low:=Finset.sum_le_sum (s:=s) (fun i hi=>hh.trans ((Finset.mem_filter.mp hi).2.le))
  simp only [Finset.sum_const,nsmul_eq_mul] at low
  have all:∑ i:Fin k,r i=(k:ℝ)*((k:ℝ)-1/2):=root_sum kn
  have count:2*(s.card:ℝ)≤(k:ℝ):=by
    apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
    linarith only [low,ub,all,kp]
  have ph:shellPhase r h≤π/2:=by
    rw [shellPhase,Fintype.card_fin];apply (div_le_iff₀ kp).mpr
    change (s.card:ℝ)*π≤π/2*(k:ℝ)
    linarith only [mul_le_mul_of_nonneg_right count Real.pi_pos.le]
  have po:0≤ shellPhase r h:=by unfold shellPhase;positivity
  rw [windB_real,Complex.re_ofReal_mul,cis_re]
  exact mul_nonneg (by unfold ampP;positivity) (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [po,Real.pi_pos],ph⟩)
set_option maxHeartbeats 650000 in
def rWingC(k:ℕ)(z:ℂ):ℂ:=∫ t:ℝ in Set.Ioi (2*(k:ℝ)),integrand (gammaRoot k) (z*cis π) (t:ℂ)
set_option maxHeartbeats 650000 in
theorem pi_point(k:ℕ)[NeZero k]{l h:ℝ}(lp:0≤l)(hh:2*(k:ℝ)≤h):
     ‖integrand (gammaRoot k) ((l:ℂ)*cis π) (h:ℂ)‖≤Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-h):=by
  have c:cis π=-1:=by simp [cis,Complex.exp_pi_mul_I]
  have z:=positive_real_wind k hh
  have re:(((l:ℂ)*cis π)*windB (gammaRoot k) (h:ℂ)).re≤0:=by rw [c,mul_neg_one,neg_mul,Complex.neg_re,Complex.re_ofReal_mul];exact neg_nonpos.mpr (mul_nonneg lp z)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have b:=rho_bound (show 0<2*(k:ℝ) by positivity) (h:ℂ) hh
  rw [integrand,norm_mul,Complex.norm_exp]
  calc _≤1*‖rho (h:ℂ)‖:=mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr re) (norm_nonneg _)
       _≤_:=by rw [one_mul,mul_comm];exact b
set_option maxHeartbeats 650000 in
theorem pi_bound(k:ℕ)[NeZero k]{l:ℝ}(lp:0≤l):
    ‖rWingC k (l:ℂ)‖≤Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-2*(k:ℝ)):=by
  let a:=2*(k:ℝ)
  let d:=fun t:ℝ=>Real.exp (-(1:ℝ)*t)
  let C:=Real.sqrt (π/a)
  have it:IntegrableOn d (Set.Ioi a):=integrableOn_exp_mul_Ioi (by norm_num) a
  have w:=norm_integral_le_of_norm_le (it.const_mul C) (f:=fun t:ℝ=>integrand (gammaRoot k) ((l:ℂ)*cis π) (t:ℂ)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;simpa [d,C,a] using pi_point k lp hy.le)
  apply w.trans_eq
  change (∫ x:ℝ in Set.Ioi a,C*Real.exp ((-1)*x))=_
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)];simp [C,a]
set_option maxHeartbeats 650000 in
theorem rWing_analytic(k:ℕ)[NeZero k]{l:ℝ}(lp:0≤l):AnalyticAt ℂ (rWingC k) (l:ℂ):=by
  let a:=2*(k:ℝ)
  let v:=fun t:ℝ=>rho (t:ℂ)
  let w:=fun t:ℝ=>cis π*windB (gammaRoot k) (t:ℂ)
  let M:=∑ i:Fin k,|gammaRoot k i|
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have ap:0<a:=by dsimp [a];positivity
  have vc:ContinuousOn v (Set.Ioi a):=fun t ht=>((rho_diff (t:ℂ) (ap.trans ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have wc:ContinuousOn w (Set.Ioi a):=continuousOn_const.mul ((windB_cont _).comp Complex.continuous_ofReal.continuousOn (fun _ _=>by simp [closedU]))
  have eq(z:ℂ)(t:ℝ):v t*Complex.exp (z*w t)=integrand (gammaRoot k) (z*cis π) (t:ℂ):=by dsimp only [v,w,integrand];rw [mul_assoc z];ring
  have A:=movingLaplace_on ap.le v w vc wc (Real.sqrt_nonneg (π/a)) (show 0≤M by dsimp [M];positivity) (show 0<(1:ℝ) by norm_num) (l:=l)
     (fun t ht=>by rw [eq];simpa only [neg_one_mul] using pi_point k lp ht.le) (fun t ht=>by
       dsimp only [w];rw [norm_mul,cis_norm,one_mul]
       have p:=windB_le (gammaRoot k) (t:ℂ);rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ap.trans ht)] at p
       dsimp only [M];linarith only [p,ap.trans ht])
  change AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi a,integrand (gammaRoot k) (z*cis π) (t:ℂ)) (l:ℂ)
  simpa only [eq] using A
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem largest_above_two(m:ℕ)(hk:5≤ m+2):2*((m+2:ℕ):ℝ)<gRight m:=by
  let k:=m+2
  let K:ℝ:=k
  have K5:5≤K:=by dsimp [K,k];exact_mod_cast hk
  have kp:0<K:=by linarith
  have p:0<4*K^2-22*K+15:=by nlinarith only [mul_nonneg (sub_nonneg.mpr K5) (show 0≤4*K-2 by linarith only [K5])]
  by_contra! bad
  have e(i:Fin k):(gammaRoot k i)^3≤2*K*(gammaRoot k i)^2:=by
    have h:gammaRoot k i≤2*K:=(gmax m i).trans bad
    have t:=mul_le_mul_of_nonneg_right h (sq_nonneg (gammaRoot k i))
    linarith only [t]
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin k) _=>e i)
  rw [←Finset.mul_sum] at s
  change rPow k 3≤2*K*rPow k 2 at s
  obtain ⟨_,_,h2,h3,_⟩:=firstFour k
  rw [h2,h3] at s
  change K*(2*K-1)*(20*K^2-34*K+15)/8≤2*K*(K*(2*K-1)*(4*K-3)/4) at s
  nlinarith only [s,mul_pos (mul_pos kp (show 0<2*K-1 by linarith)) p]
set_option maxHeartbeats 650000 in
def mixedWing(k:ℕ)(α:ℝ)(z:ℂ):ℂ:=if α=π then rWingC k z else vWingC k α z
set_option maxHeartbeats 650000 in
def verticalRep(m:ℕ)(z:ℂ):ℂ:=
   let k:=m+2
   let r:=gammaRoot k
   let a:=2*(k:ℝ)
   let b:=gRight m
   (k:ℂ)⁻¹*∑ j:Fin k, (massMode r (modeAngle j) (Set.Ioc 0 b) z+
      (mixedWing k (modeAngle (positiveArm j)) z/(π:ℂ)-massMode r (modeAngle (positiveArm j)) (Set.Ioc a b) z))
set_option maxHeartbeats 650000 in
theorem arm_dichotomy {k:ℕ}[NeZero k](j:Fin k):
  modeAngle (positiveArm j)=π ∨ 0<Real.sin (modeAngle (positiveArm j)):=by
  rcases (positive_le j).eq_or_lt with h|h
  · exact Or.inl h
  · apply Or.inr;apply Real.sin_pos_of_pos_of_lt_pi _ h
    have h:=arm_lower (positiveArm j)
    have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    exact (div_pos Real.pi_pos kp).trans_le h
set_option maxHeartbeats 650000 in
theorem mix_analytic(k:ℕ)[NeZero k](j:Fin k){L:ℝ}(lp:0<L):
   AnalyticAt ℂ (mixedWing k (modeAngle (positiveArm j))) (L:ℂ):=by
  by_cases h:modeAngle (positiveArm j)=π
  · have eq:mixedWing k (modeAngle (positiveArm j))=rWingC k:=by funext z;simp [mixedWing,h]
    rw [eq];exact rWing_analytic k lp.le
  · have a:0<Real.sin (modeAngle (positiveArm j)):=(arm_dichotomy j).resolve_left h
    have eq:mixedWing k (modeAngle (positiveArm j))=vWingC k (modeAngle (positiveArm j)):=by funext z;simp [mixedWing,h]
    rw [eq];exact vWing_analytic k lp a
set_option maxHeartbeats 650000 in
theorem mixed_rep_analytic(m:ℕ){L:ℝ}(lp:0<L):AnalyticAt ℂ (verticalRep m) (L:ℂ):=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=2*(k:ℝ)
  let b:=gRight m
  have ap:0≤a:=by dsimp [a];positivity
  have d(j:Fin k):AnalyticAt ℂ (massMode r (modeAngle j) (Set.Ioc 0 b)) (L:ℂ):=(massMode_diff r _ measurableSet_Ioc (R:=b) (fun _ h=>h)).analyticAt _
  have e(j:Fin k):AnalyticAt ℂ (massMode r (modeAngle (positiveArm j)) (Set.Ioc a b)) (L:ℂ):=(massMode_diff r _ measurableSet_Ioc (R:=b) (fun _ h=>⟨ap.trans_lt h.1,h.2⟩)).analyticAt _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro j _
  simpa only [div_eq_mul_inv,Pi.mul_def,Pi.sub_def,Pi.add_def] using (d j).add (((mix_analytic k j lp).mul (analyticAt_const (v:=((π:ℂ)⁻¹)))).sub (e j))
set_option maxHeartbeats 650000 in
theorem vertical_split(m:ℕ)(hk:5≤ m+2){L:ℝ}(lp:0<L)(ls:L<1):
  (∫ x:ℝ in Set.Ioi 0,gammaPDF x • fullMode (m+2) (gammaRoot (m+2)) L x).re=(verticalRep m (L:ℂ)).re:=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=2*(k:ℝ)
  let b:=gRight m
  have ap:0<a:=by dsimp [a,k];positivity
  have ab:a≤b:=(largest_above_two m hk).le
  have rot(j:Fin k): (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis (modeAngle (positiveArm j))) (x:ℂ))=mixedWing k (modeAngle (positiveArm j)) (L:ℂ):=by
    by_cases h:modeAngle (positiveArm j)=π
    · simp only [h,mixedWing,if_true,rWingC];rfl
    · rw [mixedWing,if_neg h];exact vertical_deformation k lp ls ((arm_dichotomy j).resolve_left h)
  rw [normed_full r lp.le ls,verticalRep]
  have c:(k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ):=by simp
  change ((k:ℂ)⁻¹*_).re=((k:ℂ)⁻¹*_).re
  rw [c,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_sum,Complex.re_sum]
  congr 1;apply Finset.sum_congr rfl;intro j _
  have tail:=tail_fold_at r (fun _=> mixedWing k (modeAngle (positiveArm j)) (L:ℂ)) ap ab (gmax m) lp ls j (rot j)
  rw [int_split (ap.le.trans ab) (gamma_mode_Ioi r (modeAngle j) lp.le ls),Complex.add_re,Complex.add_re,massMode_as_integral,tail]
set_option maxHeartbeats 650000 in
theorem full_vertical_rep(m:ℕ)(hk:5≤ m+2)(G0:ℝ→ℝ)(ga0:AnalyticOnNhd ℝ G0 (Ici 0))
 (sm0:∀ t:ℝ,0<t → t<R_conv (m+2)/2 → G0 t=(A_series (m+2) (t:ℂ)).re):
 ∀ L:ℝ,0<L → G0 (R_conv (m+2)*L^(m+2))=(verticalRep m (L:ℂ)).re:=by
  let k:=m+2
  let F:=fun L:ℝ=>G0 (R_conv k*L^k)
  let G:=fun L:ℝ=>(verticalRep m (L:ℂ)).re
  have af(L:ℝ):AnalyticAt ℝ (fun x:ℝ=>R_conv k*x^k) L:=by fun_prop
  have fa:AnalyticOnNhd ℝ F (Set.Ioi 0):=fun L hl=>(ga0 _ (show 0≤R_conv k*L^k from mul_nonneg (R_conv_pos k).le (pow_nonneg hl.le _))).comp (f:=fun x:ℝ=>R_conv k*x^k) (x:=L) (af L)
  have ga:AnalyticOnNhd ℝ G (Set.Ioi 0):=fun L hl=>re_analytic_real (mixed_rep_analytic m hl)
  have same(L:ℝ)(lp:0<L)(ls:L<1/2):F L=G L:=by
    have pw:L^k≤L:=by simpa using pow_le_pow_of_le_one lp.le (show L≤1 by linarith) (show 1≤k by dsimp [k];omega)
    have rp:=R_conv_pos k
    have ir:R_conv k*L^k<R_conv k/2:=by nlinarith only [mul_lt_mul_of_pos_left (pw.trans_lt ls) rp]
    change G0 (R_conv k*L^k)=_
    rw [sm0 _ (by positivity) ir,project_series_small (show 3≤k by dsimp [k];omega) lp ls]
    exact vertical_split m hk lp (by linarith)
  apply fa.eqOn_of_preconnected_of_eventuallyEq ga isPreconnected_Ioi (show (1/4:ℝ)∈Set.Ioi 0 by norm_num)
  filter_upwards [Ioo_mem_nhds (by norm_num: (0:ℝ)<1/4) (by norm_num:(1/4:ℝ)<1/2)] with x hx
  exact same x hx.1 hx.2
end Wick
end
end
end

/-! ### LastMassIntegral -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
def lobeExp(m:ℕ)(L:ℝ):ℝ:=∫ h:ℝ in Set.Ioc (gLeft m) (gRight m), gammaPDF h*Real.exp (L*ampP (gammaRoot (m+2)) h)
theorem last_grid_unit(k:ℕ)(kh:2≤k){X:ℝ}(xp:0≤X):|foldedValue k X (k/2)|≤1:=by
  let T:ℝ:=2*π*((k/2:ℕ):ℝ)/k
  have kp:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have left:π/2≤T:=by
    have n:(k:ℝ)≤4*((k/2:ℕ):ℝ):=by exact_mod_cast (show k≤4*(k/2) by omega)
    dsimp only [T];apply (le_div_iff₀ kp).mpr;linarith only [mul_le_mul_of_nonneg_left n Real.pi_pos.le]
  have right:T≤π:=by
    have n:2*((k/2:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast (show 2*(k/2)≤k by omega)
    dsimp only [T];apply (div_le_iff₀ kp).mpr;linarith only [mul_le_mul_of_nonneg_left n Real.pi_pos.le]
  change |(Complex.exp ((X:ℂ)*cis T)).re|≤1
  apply (Complex.abs_re_le_norm _).trans
  rw [Complex.norm_exp,Complex.re_ofReal_mul,cis_re];apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos xp (Real.cos_nonpos_of_pi_div_two_le_of_le left (by linarith only [right,Real.pi_pos]))
end Wick
end

/-! ### PairResum -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
namespace Wick
theorem interval_modes_sum {k : ℕ} [NeZero k] (r:Fin k→ℝ) (α:Fin k→ℝ)(L a R : ℝ)(ap:0≤a) :
    (∑ j:Fin k,massMode r (α j) (Set.Ioc a R) (L:ℂ)).re =
      ∫ x:ℝ in Set.Ioc a R,gammaPDF x*∑ j:Fin k,(mode r (α j) L x).re := by
  let s:=Set.Ioc a R
  let f:=fun (j:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (α j) L x
  have h(j:Fin k):IntegrableOn (f j) s := massMode_int r _ _ measurableSet_Ioc (fun _ h => ⟨ap.trans_lt h.1,h.2⟩)
  simp_rw [massMode_as_integral];rw [←integral_finsetSum Finset.univ (fun j _ => h j)]
  change RCLike.re (∫ x in s,∑ j:Fin k,f j x) = _
  rw [←integral_re (integrable_finsetSum _ (fun j _ => h j))]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x _
  change (∑ j:Fin k,f j x).re=_
  simp [f,Complex.re_sum,Finset.mul_sum]
namespace Sector
variable {m:ℕ}
def otTerm(m:ℕ)(u:ℝ)(n:ℕ):ℝ:=u^n/(((m+3)*n).factorial:ℝ)*outerPair m n
theorem pair_compact_series {L:ℝ} (lp:0≤ L) :
    HasSum (otTerm m (L^(m+3:ℕ))) (((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc (hcut (m+3:ℕ) (m+1)) (gRight (m+1))) (L:ℂ)).re) := by
  let u:=L^(m+3:ℕ)
  let s:=Set.Ioc (hcut (m+3:ℕ) (m+1)) (gRight (m+1))
  let f:=fun (n:ℕ)(x:ℝ)=> gammaPDF x*(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)
  have ci(n:ℕ):Continuous (fun x:ℝ=>(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)):=by unfold gammaP;fun_prop
  have fi(n:ℕ):IntegrableOn (f n) s:=by
    exact (int_gamma_cont (ci n) (hcut_nn _ _)).congr (ae_of_all _ fun x=> by dsimp [f];ring)
  have gp:Continuous (gammaP (m+3:ℕ)):=by unfold gammaP;fun_prop
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (0:ℝ) (gRight (m+1))) gp.continuousOn
  have h0:0≤ M:= (norm_nonneg _).trans (hM 0 ⟨le_rfl,(gRight_pos _).le⟩)
  have up:0≤ u:=pow_nonneg lp _
  let B:=fun n:ℕ=>(u*M)^n/(n.factorial:ℝ)
  have gi:IntegrableOn gammaPDF s:=gamma_int.mono_set (fun _ hx=> (hcut_nn (m+3:ℕ) (m+1)).trans_lt hx.1)
  have dom(n:ℕ)(x:ℝ)(hx:x∈s):‖f n x‖≤ gammaPDF x*B n:=by
    rw [show ‖f n x‖=gammaPDF x*(u*‖gammaP (m+3:ℕ) x‖)^n/(((m+3:ℕ)*n).factorial:ℝ) by
        simp [f,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg (gamma_nonneg x),Real.norm_of_nonneg up]]
    have hv:=pow_le_pow_left₀ (mul_nonneg up (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hM x ⟨(hcut_nn (m+3:ℕ) (m+1)).trans hx.1.le,hx.2⟩) up) n
    have hle:n.factorial≤((m+3:ℕ)*n).factorial:=Nat.factorial_le (by nlinarith only [Nat.zero_le (m*n),Nat.zero_le n])
    have dh:=div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg up h0) n) (show 0<(n.factorial:ℝ) by positivity) (show (n.factorial:ℝ)≤(((m+3:ℕ)*n).factorial:ℝ) by exact_mod_cast hle)
    rw [mul_div_assoc];apply mul_le_mul_of_nonneg_left _ (gamma_nonneg x)
    exact (div_le_div_of_nonneg_right hv (by positivity)).trans dh
  have fs:Summable (fun n=>∫ x:ℝ in s, ‖f n x‖):=by
    apply Summable.of_nonneg_of_le (fun n=> integral_nonneg (fun x=> norm_nonneg _)) _ ((Real.summable_pow_div_factorial (u*M)).mul_left (∫ x:ℝ in s,gammaPDF x))
    intro n;rw [←integral_mul_const]
    exact setIntegral_mono_on (fi n).norm (gi.mul_const _) measurableSet_Ioc (dom n)
  have it(n:ℕ):(∫ x:ℝ in s,f n x)=otTerm m u n:=by
    rw [otTerm,outerPair,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc;intro x _
    dsimp [f];rw [mul_pow];ring
  have res:=hasSum_integral_of_summable_integral_norm fi fs
  simp_rw [it] at res
  suffices q:((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc (hcut (m+3:ℕ) (m+1)) (gRight (m+1))) (L:ℂ)).re=(∫ x:ℝ in s,∑' n:ℕ,f n x) by rw [q];exact res
  rw [interval_modes_sum _ _ _ _ _ (hcut_nn _ _),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc;intro h _
  dsimp only
  rw [show ((m+3:ℕ):ℝ)⁻¹*(gammaPDF h*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=gammaPDF h*(((m+3:ℕ):ℝ)⁻¹*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re) by ring,
    uniform_E_real (m:=m),←tsum_mul_left]
  congr 1;ext n;dsimp [f,u];ring
end Sector
end Wick
end

/-! ### LobeMismatch -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
def modeBlock {k:ℕ}(r:Fin k→ℝ)(α:Fin k→ℝ)(L a b:ℝ):ℝ:=(∑ j:Fin k,massMode r (α j) (Set.Ioc a b) (L:ℂ)).re
def modeDensity {k:ℕ}(r:Fin k→ℝ)(α:Fin k→ℝ)(L h:ℝ):ℝ:=gammaPDF h*∑ j:Fin k,(mode r (α j) L h).re
theorem modeBlock_int {k:ℕ}[NeZero k](r:Fin k→ℝ)(α:Fin k→ℝ)(L a b:ℝ)(ap:0≤ a):
   IntegrableOn (modeDensity r α L) (Set.Ioc a b):=by
  apply int_gamma_cont _ ap
  apply continuous_finsetSum;intro j hj;exact Complex.continuous_re.comp (mode_cont r (α j) L)
theorem modeBlock_split {k:ℕ}[NeZero k](r:Fin k→ℝ)(α:Fin k→ℝ)(L:ℝ){a b c:ℝ}(ap:0≤ a)(ab:a≤ b)(bc:b≤ c):
  modeBlock r α L a c=modeBlock r α L a b+modeBlock r α L b c:=by
  unfold modeBlock;simp only [interval_modes_sum r α L a c ap,interval_modes_sum r α L a b ap,interval_modes_sum r α L b c (ap.trans ab)]
  change (∫ x:ℝ in Set.Ioc a c,modeDensity r α L x)=(∫ x:ℝ in Set.Ioc a b,modeDensity r α L x)+(∫ x:ℝ in Set.Ioc b c,modeDensity r α L x)
  rw [←Set.Ioc_union_Ioc_eq_Ioc ab bc,setIntegral_union (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=>hx.1)) measurableSet_Ioc (modeBlock_int r α L _ _ ap) (modeBlock_int r α L _ _ (ap.trans ab))]
theorem final_lobe_gain(m:ℕ){L:ℝ}(lp:0≤ L):
  let k:=m+2
  let r:=gammaRoot k
  let a:=gLeft m
  let b:=gRight m
  lobeExp m L-mass (Set.Ioc a b)≤ modeBlock r modeAngle L a b-modeBlock r (fun j=> modeAngle (positiveArm j)) L a b:=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=gLeft m
  let b:=gRight m
  let ap:0≤ a:=(gLeft_pos m).le
  let S:=Set.Ioc a b
  let u:=modeDensity r modeAngle L
  let v:=modeDensity r (fun j=> modeAngle (positiveArm j)) L
  let w:=fun h:ℝ=>gammaPDF h*Real.exp (L*ampP r h)
  have iu:IntegrableOn u S:=modeBlock_int _ _ _ _ _ ap
  have iv:IntegrableOn v S:=modeBlock_int _ _ _ _ _ ap
  have iw:IntegrableOn w S:=int_gamma_cont ((continuous_const.mul (ampP_cont _)).rexp) ap
  have ip:IntegrableOn gammaPDF S:=gamma_int.mono_set (fun _ hh=>ap.trans_lt hh.1)
  have h:∀ᵐ x:ℝ ∂volume.restrict S,w x-gammaPDF x≤ u x-v x:=by
    rw [show volume.restrict S=volume.restrict (Set.Ioo a b) from (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have e:=last_fold_diff r L x (gcount m hx)
    have f:=last_grid_unit k (by dsimp [k];omega) (mul_nonneg lp (amp_nonneg r x))
    have c:Real.exp (L*ampP r x)-1≤ (∑ j:Fin k,(mode r (modeAngle j) L x).re)-(∑ j:Fin k,(mode r (modeAngle (positiveArm j)) L x).re):=by linarith only [e,f,le_abs_self (foldedValue k (L*ampP r x) (k/2))]
    have p:=mul_le_mul_of_nonneg_left c (gamma_nonneg x)
    dsimp only [u,v,w,modeDensity];linarith only [p]
  have lo:=integral_mono_ae (iw.sub ip) (iu.sub iv) h
  simp only [Pi.sub_apply] at lo
  rw [integral_sub iw ip,integral_sub iu iv] at lo
  dsimp only
  unfold modeBlock
  rw [interval_modes_sum _ _ _ _ _ ap,interval_modes_sum _ _ _ _ _ ap]
  exact lo
end Wick
end

/-! ### ThirdEdge -/
noncomputable section
open Real Set Finset Filter Topology
namespace Wick
theorem third_edge_lower(m N:ℕ)(nh:N≤ m+3){c:ℝ}(cp:0≤c)
   (sep:((m+3:ℕ):ℝ)*c^N+2*(4*((m+3:ℕ):ℝ))^N<
     ((m+3:ℕ):ℝ)*(((m+3:ℕ):ℝ)-(N:ℝ))^N*(catalan N:ℝ)):
   c<hcut (m+3) (m+1):=by
  let k:=m+3
  by_contra! bad
  rw [hcut_succ (by omega:m< m+3)] at bad
  have cap(i:Fin (m+1)):gammaRoot k i.castSucc.castSucc≤c:=by
    apply le_trans _ bad
    apply (gammaRoot_inc k).monotone (show i.castSucc.castSucc≤(⟨m,by dsimp [k];omega⟩:Fin k) by change i.val≤ m;omega)
  have rest:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin (m+1)) _=>pow_le_pow_left₀ (gammaRoot_pos i.castSucc.castSucc).le (cap i) N)
  have tail(i:Fin k):(gammaRoot k i)^N≤(4*(k:ℝ))^N:=pow_le_pow_left₀ (gammaRoot_pos i).le (gammaRoot_lt_four k i).le N
  have eq:rPow k N=(∑ i:Fin (m+1),(gammaRoot k i.castSucc.castSucc)^N)+(gammaRoot k (Fin.last (m+1)).castSucc)^N+(gammaRoot k (Fin.last (m+2)))^N:=by
    rw [rPow,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have low:=catalan_edge_moments k N (by dsimp [k];omega) nh N le_rfl
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rest
  have kk:((m+1:ℕ):ℝ)≤(k:ℝ):=by dsimp [k];push_cast;linarith
  change (k:ℝ)*c^N+2*(4*(k:ℝ))^N<_ at sep
  linarith only [sep,low,eq,tail (Fin.last (m+1)).castSucc,tail (Fin.last (m+2)),rest,mul_le_mul_of_nonneg_right kk (pow_nonneg cp N)]
end Wick
end

/-! ### HighIdentity -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
def wingTotal(k:ℕ)(L:ℝ):ℝ:=∑ j:Fin k,(mixedWing k (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)).re
end Wick
end

/-! ### PeakCosts -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem pdf_unit_tail {h:ℝ}(hp:1≤ h):gammaPDF h≤ Real.exp (-h):=by
  have sq:1≤ Real.sqrt (π*h):=by
    apply (Real.le_sqrt (by norm_num) (mul_nonneg Real.pi_pos.le (zero_le_one.trans hp))).mpr
    have v:=mul_le_mul Real.pi_gt_three.le hp (by norm_num:0≤ (1:ℝ)) Real.pi_pos.le;linarith only [v]
  exact div_le_self (Real.exp_pos _).le sq
theorem pdf_tail_mass {a:ℝ}(ha:1≤ a):mass (Set.Ioi a)≤ Real.exp (-a):=by
  have ap:0≤ a:=zero_le_one.trans ha
  unfold mass
  calc _≤ ∫ x:ℝ in Set.Ioi a,Real.exp ((-1)*x):=by
          apply setIntegral_mono_on (gamma_int.mono_set (Set.Ioi_subset_Ioi ap)) (integrableOn_exp_mul_Ioi (by norm_num:-(1:ℝ)<0) a) measurableSet_Ioi
          intro x hx;simpa only [neg_one_mul] using pdf_unit_tail (ha.trans hx.le)
       _ = _ :=by rw [integral_exp_mul_Ioi (by norm_num:-(1:ℝ)<0)];ring_nf
end Wick
end

/-! ### InnerLinear -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
namespace Wick
theorem gamma_eval_eq(k:ℕ)(x:ℝ):(gammaPoly k).eval x=gammaP k x:=by simp [gammaPoly,gammaP,Polynomial.eval_prod]
theorem third_deriv_pos(m:ℕ):
   0<(derivative (gammaPoly (m+3))).eval (hcut (m+3) (m+1)):=by
  let k:=m+3
  let r:=gammaRoot k
  let i:Fin k:=(Fin.last m).castSucc.castSucc
  let j:Fin k:=(Fin.last (m+1)).castSucc
  let l:Fin k:=Fin.last (m+2)
  let a:=r i
  let p:ℝ[X]:=∏ t:Fin m,(X-C (r t.castSucc.castSucc.castSucc))
  have eq:gammaPoly k=((p*(X-C (r i)))*(X-C (r j)))*(X-C (r l)):=by
    unfold gammaPoly;rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  have q:hcut k (m+1)=a:=by rw [hcut_succ (by dsimp [k];omega:m<k)];rfl
  have ij:i<j:=by change m< m+1;omega
  have il:i<l:=by change m< m+2;omega
  have xj:a-r j<0:=sub_neg.mpr ((gammaRoot_inc k) ij)
  have xl:a-r l<0:=sub_neg.mpr ((gammaRoot_inc k) il)
  have pp:0<p.eval a:=by
    dsimp only [p];simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_pos (fun t _=> sub_pos.mpr ((gammaRoot_inc k) (show t.castSucc.castSucc.castSucc< i by exact t.isLt)))
  change 0<(derivative (gammaPoly k)).eval (hcut k (m+1));rw [q,eq]
  have d:(derivative (((p*(X-C (r i)))*(X-C (r j)))*(X-C (r l)))).eval a=p.eval a*((a-r j)*(a-r l)):=by
    simp [derivative_mul,derivative_sub,a];ring
  rw [d];exact mul_pos pp (mul_pos_of_neg_of_neg xj xl)
def gammaPrim(k:ℕ)(x:ℝ):ℝ:=Real.sqrt x*Real.exp (-x)*(derivative (gammaPoly k)).eval x/((k:ℝ)*Real.sqrt π)
theorem gammaPrim_der(k:ℕ)(hk:0<k){x:ℝ}(xp:0<x):
  HasDerivAt (gammaPrim k) (gammaPDF x*(-gammaP k x)) x:=by
  let q:=gammaPoly k
  let D:=(k:ℝ)*Real.sqrt π
  let p:=(derivative q).eval x
  let t:=(derivative (derivative q)).eval x
  let E:=Real.exp (-x)
  let Z:=Real.sqrt x
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have zp:0<Z:=Real.sqrt_pos.mpr xp
  have pp:0<Real.sqrt π:=Real.sqrt_pos.mpr Real.pi_pos
  have sz:Z^2=x:=Real.sq_sqrt xp.le
  have da:=(((Real.hasDerivAt_sqrt xp.ne').mul ((hasDerivAt_id x).neg.exp)).mul (Polynomial.hasDerivAt (derivative q) x)).div_const D
  apply da.congr_deriv
  have ode:=gamma_ode_eval k xp.le
  change x*t+(1/2-x)*p+(k:ℝ)*q.eval x=0 at ode
  change ((1/(2*Z)*E+Z*(E*(-1)))*p+Z*E*t)/D=gammaPDF x*(-gammaP k x)
  calc _ = E/(Z*D)*(x*t+(1/2-x)*p) :=by rw [←sz];field_simp [zp.ne',show D≠0 from (mul_pos kp pp).ne'];ring
       _ = E/(Z*D)*(-(k:ℝ)*q.eval x) :=by congr 1;linarith only [ode]
       _ = _ :=by rw [gammaPDF,Real.sqrt_mul Real.pi_pos.le,←gamma_eval_eq];change E/(Z*((k:ℝ)*Real.sqrt π))*(-(k:ℝ)*q.eval x)=E/(Real.sqrt π*Z)*(-q.eval x);field_simp [zp.ne',kp.ne',pp.ne'] <;> ring
theorem integral_gammaP_first(k:ℕ)(hk:0<k){b:ℝ}(bp:0≤b):
 (∫ x:ℝ in Set.Ioc 0 b,gammaPDF x*(-gammaP k x))=gammaPrim k b:=by
  have ci:Continuous (gammaPrim k):=by unfold gammaPrim;fun_prop
  have it:IntegrableOn (fun x=>gammaPDF x*(-gammaP k x)) (Set.Ioc 0 b):=int_gamma_cont ((show Continuous (gammaP k) by unfold gammaP;fun_prop).neg) le_rfl
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le bp ci.continuousOn (fun x hx=>gammaPrim_der k hk hx.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le bp).mpr it)
  rw [intervalIntegral.integral_of_le bp] at q
  simpa [gammaPrim] using q
theorem positive_inner_linear(m:ℕ):0≤ Sector.pInner (m:=m) 1:=by
  let k:=m+3
  let b:=hcut k (m+1)
  have b0:0≤b:=hcut_nn _ _
  have q:=integral_gammaP_first k (by dsimp [k];omega) b0
  unfold Sector.pInner;simp only [pow_one];rw [q,gammaPrim]
  have d:0≤(derivative (gammaPoly k)).eval b:=(third_deriv_pos m).le
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) d) (by positivity)
end Wick
end

/-! ### LogWingLocal -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
namespace Wick
theorem wind_eq_sq_log {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
 ‖windB r z‖^2=Real.exp (vAvg (fun i=>Real.log ((z.re-r i)^2+z.im^2))):=by
  have pos(i:Fin k):0<‖z-(r i:ℂ)‖:=norm_pos_iff.mpr (by intro e;have v:=congrArg Complex.im e;simp at v;linarith only [zp,v])
  have h(i:Fin k):Real.log ((z.re-r i)^2+z.im^2)=2*Real.log ‖z-(r i:ℂ)‖:=by
    rw [show (z.re-r i)^2+z.im^2=‖z-(r i:ℂ)‖^2 by rw [Complex.sq_norm,Complex.normSq_apply];simp [sq],Real.log_pow];norm_num
  have eq:(L r z/(Fintype.card (Fin k):ℂ)).re=vAvg (fun i=>Real.log ‖z-(r i:ℂ)‖):=by
    rw [Fintype.card_fin,show (k:ℂ)=((k:ℝ):ℂ) by simp,Complex.div_ofReal_re]
    unfold L vAvg;simp only [Complex.re_sum,Complex.log_re,←Finset.mul_sum];ring
  rw [windB_eq r z zp,wind,Complex.norm_exp,←Real.exp_nat_mul,eq];congr 1
  simp_rw [h];unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;push_cast;ring
end Wick
end

/-! ### MillionBundle -/
section
section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem polynomial_trial_zero (Y V:ℝ→ℝ)(C a l:ℝ)(ll:0<l)
    (yd:∀x,HasDerivAt Y (V x) x)(vd:∀x,HasDerivAt V (-(C-x^2/4)*Y x) x)
    (energy:10<(C-a^2/4-a*l/4-l^2/14)*l^2):
    ∃s∈Icc 0 l,Y (a+s)=0:=by
  by_contra! nz
  let p:=fun x:ℝ=>V (a+x)/Y (a+x)
  let f:=fun x:ℝ=>x*(l-x)
  let v:=fun x:ℝ=>l-2*x
  let q:=fun x:ℝ=>C-(a+x)^2/4
  let q0:=C-a^2/4
  have pd(x:ℝ)(hx:x∈Icc 0 l):HasDerivAt p (-q x-(p x)^2) x:=by
    have ad:HasDerivAt (fun y:ℝ=>a+y) 1 x:=by simpa using (hasDerivAt_id x).const_add a
    have h:=((vd (a+x)).div (yd (a+x)) (nz x hx)).comp x ad
    apply h.congr_deriv
    dsimp [p,q];field_simp [nz x hx] <;> ring
  have fd(x:ℝ):HasDerivAt f (v x) x:=by
    apply ((hasDerivAt_id x).mul ((hasDerivAt_const x l).sub (hasDerivAt_id x))).congr_deriv
    dsimp [v];ring
  let G:=fun x:ℝ=>(l^2)*x^1+(-2*l)*x^2+((4-q0*l^2)/3)*x^3+((2*q0*l+a*l^2/2)/4)*x^4+((-q0-a*l+l^2/4)/5)*x^5+((a/2-l/2)/6)*x^6+(1/28)*x^7
  have gd(x:ℝ):HasDerivAt G ((v x)^2-q x*(f x)^2) x:=by
    apply ((((((((hasDerivAt_pow 1 x).const_mul (l^2)).add ((hasDerivAt_pow 2 x).const_mul (-2*l))).add ((hasDerivAt_pow 3 x).const_mul ((4-q0*l^2)/3))).add ((hasDerivAt_pow 4 x).const_mul ((2*q0*l+a*l^2/2)/4))).add ((hasDerivAt_pow 5 x).const_mul ((-q0-a*l+l^2/4)/5))).add ((hasDerivAt_pow 6 x).const_mul ((a/2-l/2)/6))).add ((hasDerivAt_pow 7 x).const_mul (1/28))).congr_deriv
    dsimp [v,f,q,q0];ring
  let M:=fun x:ℝ=>G x-p x*(f x)^2
  have md(x:ℝ)(hx:x∈Icc 0 l):HasDerivAt M ((v x-p x*f x)^2) x:=by
    apply ((gd x).sub ((pd x hx).mul ((fd x).pow 2))).congr_deriv;simp only [Pi.pow_apply];ring
  have mon:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 l)
    (fun x hx=>(md x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(md x (interior_subset hx)).hasDerivWithinAt)
    (fun x _=> sq_nonneg (v x-p x*f x))
  have z:=mon (Set.left_mem_Icc.mpr ll.le) (Set.right_mem_Icc.mpr ll.le) ll.le
  have e0:M 0=0:=by simp [M,f,G]
  have e1:M l=l^3/30*(10-(C-a^2/4-a*l/4-l^2/14)*l^2):=by dsimp [M,f,G,q0];ring
  rw [e0,e1] at z
  exact (not_lt_of_ge z) (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr energy))
theorem seven_last_root (m:ℕ)(T:ℝ)(t4:4≤T)(tk:((m+2:ℕ):ℝ)=T^3):
  4*((m+2:ℕ):ℝ)-7*T≤gRight m:=by
  let k:=m+2
  let K:ℝ:=k
  let s:=Real.sqrt T
  let a:=Real.sqrt (8*K-14*T)
  let l:=3/s
  have tp:0<T:=by linarith only [t4]
  have sp:0< s:=Real.sqrt_pos.mpr tp
  have s2:s^2=T:=Real.sq_sqrt tp.le
  have ll:0<l:=div_pos (by norm_num) sp
  have kT:K=T^3:=tk
  have ap0:0<8*K-14*T:=by rw [kT];nlinarith only [mul_nonneg (sub_nonneg.mpr t4) (show 0≤T*(T+4) by positivity),t4]
  have ap:0<a:=Real.sqrt_pos.mpr ap0
  have a2:a^2=8*K-14*T:=Real.sq_sqrt ap0.le
  have ac:a≤3*T*s:=by
    apply (sq_le_sq₀ ap.le (by positivity)).mp
    rw [mul_pow,s2,a2,kT];nlinarith only [pow_nonneg tp.le 3,tp]
  have al:a*l≤9*T:=by
    apply (mul_le_mul_of_nonneg_right ac ll.le).trans_eq
    dsimp only [l];field_simp [sp.ne'] <;> ring
  have ls:l^2*T=9:=by dsimp only [l];rw [←s2];field_simp [sp.ne'] <;> ring
  have l3:l^2≤3:=by
    by_contra! h
    have z:=mul_le_mul_of_nonneg_left t4 (sq_nonneg l)
    linarith only [ls,z,h]
  let C:=2*K+1/2
  have v:7/6*T≤C-a^2/4-a*l/4-l^2/14:=by dsimp only [C];linarith only [a2,al,l3,t4]
  have energy:10<(C-a^2/4-a*l/4-l^2/14)*l^2:=by
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg l),ls]
  have ed:2*k-1+1=2*k:=by dsimp [k];omega
  have eq:((2*k-1:ℕ):ℝ)+1=2*K:=by have e:=congrArg (fun n:ℕ=>(n:ℝ)) ed;push_cast at e;exact e
  have der(x:ℝ):HasDerivAt (hermV (2*k)) (-(C-x^2/4)*hermU (2*k) x) x:=by
    have h:=hermVd (2*k-1) x
    simpa only [ed,q,eq,C] using h
  obtain ⟨u,hu,zero⟩:=polynomial_trial_zero (hermU (2*k)) (hermV (2*k)) C a l ll (hermUd _) der energy
  let x:=a+u
  have ax:a≤x:=by dsimp [x];linarith only [hu.1]
  have xp:0<x:=ap.trans_le ax
  have root:(P0 (2*k)).eval x=0:=(mul_eq_zero.mp zero).resolve_left (Real.exp_ne_zero _)
  have mem:x∈pr k:=(pr_mem k x).mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Pmonic _).ne_zero).mpr root),xp⟩
  obtain ⟨i,hi⟩:=((pr k).orderIsoOfFin (pr_card k)).surjective ⟨x,mem⟩
  have re:posroot k i=x:=congrArg Subtype.val hi
  have high:4*K-7*T≤gammaRoot k i:=by unfold gammaRoot;rw [re];linarith only [pow_le_pow_left₀ ap.le ax 2,a2]
  exact high.trans (gmax m i)
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
end

/-! ### RadauFinal -/
section
section
open Real Finset Filter Topology Set Polynomial
noncomputable section
namespace Wick
def radauX(k:ℕ)(i:Fin k):ℝ:=2-gammaRoot k i/(k:ℝ)
def radauT(k:ℕ)(i:Fin k):ℝ:=(radauX k i)^2
def radauC0(t:ℝ):ℝ:=10-5*t
def radauC1(t:ℝ):ℝ:=5*t^2-50*t+70
def radauC2(t:ℝ):ℝ:=-5*t^3+50*t^2-175*t+150
def radauC3(t:ℝ):ℝ:=5*t^4-50*t^3+175*t^2-250*t+100
theorem radau_five_traces(k:ℕ)(hk:64≤ k):
  0≤ vAvg (fun i:Fin k=> radauC0 (radauT k i)) ∧ 0≤ vAvg (fun i:Fin k=> radauC1 (radauT k i)) ∧ 0≤ vAvg (fun i:Fin k=> radauC2 (radauT k i)) ∧ 0≤ vAvg (fun i:Fin k=> radauC3 (radauT k i)):=by
  let K:ℝ:=k
  have kb:64≤ K:=by dsimp only [K];exact_mod_cast hk
  have kp:0< K:=by linarith only [kb]
  have kt:0≤ K-64:=by linarith only [kb]
  have e1:=rPow_recur k 0
  have e2:=rPow_recur k 1
  have e3:=rPow_recur k 2
  have e4:=rPow_recur k 3
  have e5:=rPow_recur k 4
  have e6:=rPow_recur k 5
  have e7:=rPow_recur k 6
  have e8:=rPow_recur k 7
  have eq0:rPow k 0=K:=by simp [K,rPow]
  norm_num [Finset.sum_range_succ,eq0] at e1 e2 e3 e4 e5 e6 e7 e8
  have eq1:rPow k 1=K^2-K/2:=by rw [e1];ring
  have eq2:rPow k 2=2*K^3-5*K^2/2+3*K/4:=by rw [e2];simp only [eq0,eq1];ring
  have eq3:rPow k 3=5*K^4-11*K^3+8*K^2-15*K/8:=by rw [e3];simp only [eq0,eq1,eq2];ring
  have eq4:rPow k 4=14*K^5-93*K^4/2+117*K^3/2-65*K^2/2+105*K/16:=by rw [e4];simp only [eq0,eq1,eq2,eq3];ring
  have eq5:rPow k 5=42*K^6-193*K^5+725*K^4/2-1375*K^3/4+2589*K^2/16-945*K/32:=by rw [e5];simp only [eq0,eq1,eq2,eq3,eq4];ring
  have eq6:rPow k 6=132*K^7-793*K^6+4089*K^5/2-11475*K^4/4+9125*K^3/4-30669*K^2/32+10395*K/64:=by rw [e6];simp only [eq0,eq1,eq2,eq3,eq4,eq5];ring
  have eq7:rPow k 7=429*K^8-3238*K^7+10850*K^6-83055*K^5/4+48517*K^4/2-136619*K^3/8+52779*K^2/8-135135*K/128:=by rw [e7];simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6];ring
  have eq8:rPow k 8=1430*K^9-26333*K^8/2+55177*K^7-136570*K^6+1731817*K^5/8-1780945*K^4/8+2290809*K^3/16-414585*K^2/8+2027025*K/256:=by rw [e8];simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7];ring
  have m0:K^3*vAvg (fun i:Fin k=> radauC0 (radauT k i))=5*(K-64)^2/2+1265*(K-64)/4+10000:=by
    have unit(j:Fin k):K^3*((k:ℝ)⁻¹*radauC0 (radauT k j))=((-5)*K^0)*((gammaRoot k j)^2)+((20)*K^1)*((gammaRoot k j)^1)+((-10)*K^2)*((gammaRoot k j)^0):=by
      dsimp only [radauC0,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((-5)*K^0)*(rPow k 2)+((20)*K^1)*(rPow k 1)+((-10)*K^2)*(rPow k 0)=_
    simp only [eq0,eq1,eq2];ring
  have pos0:0≤ vAvg (fun i:Fin k=> radauC0 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 3) neg
    have pp:0≤5*(K-64)^2/2+1265*(K-64)/4+10000:=by positivity
    linarith only [m0,pp,w]
  have m1:K^5*vAvg (fun i:Fin k=> radauC1 (radauT k i))=25*(K-64)^4/2+3225*(K-64)^3+623825*(K-64)^2/2+214451725*(K-64)/16+215912500:=by
    have unit(j:Fin k):K^5*((k:ℝ)⁻¹*radauC1 (radauT k j))=((5)*K^0)*((gammaRoot k j)^4)+((-40)*K^1)*((gammaRoot k j)^3)+((70)*K^2)*((gammaRoot k j)^2)+((40)*K^3)*((gammaRoot k j)^1)+((-50)*K^4)*((gammaRoot k j)^0):=by
      dsimp only [radauC1,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((5)*K^0)*(rPow k 4)+((-40)*K^1)*(rPow k 3)+((70)*K^2)*(rPow k 2)+((40)*K^3)*(rPow k 1)+((-50)*K^4)*(rPow k 0)=_
    simp only [eq0,eq1,eq2,eq3,eq4];ring
  have pos1:0≤ vAvg (fun i:Fin k=> radauC1 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 5) neg
    have pp:0≤25*(K-64)^4/2+3225*(K-64)^3+623825*(K-64)^2/2+214451725*(K-64)/16+215912500:=by positivity
    linarith only [m1,pp,w]
  have m2:K^7*vAvg (fun i:Fin k=> radauC2 (radauT k i))=35*(K-64)^6/2+26765*(K-64)^5/4+4268375*(K-64)^4/4+726795695*(K-64)^3/8+139356636805*(K-64)^2/32+7131994470905*(K-64)/64+1189208094585:=by
    have unit(j:Fin k):K^7*((k:ℝ)⁻¹*radauC2 (radauT k j))=((-5)*K^0)*((gammaRoot k j)^6)+((60)*K^1)*((gammaRoot k j)^5)+((-250)*K^2)*((gammaRoot k j)^4)+((400)*K^3)*((gammaRoot k j)^3)+((-175)*K^4)*((gammaRoot k j)^2)+((60)*K^5)*((gammaRoot k j)^1)+((-70)*K^6)*((gammaRoot k j)^0):=by
      dsimp only [radauC2,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((-5)*K^0)*(rPow k 6)+((60)*K^1)*(rPow k 5)+((-250)*K^2)*(rPow k 4)+((400)*K^3)*(rPow k 3)+((-175)*K^4)*(rPow k 2)+((60)*K^5)*(rPow k 1)+((-70)*K^6)*(rPow k 0)=_
    simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6];ring
  have pos2:0≤ vAvg (fun i:Fin k=> radauC2 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 7) neg
    have pp:0≤35*(K-64)^6/2+26765*(K-64)^5/4+4268375*(K-64)^4/4+726795695*(K-64)^3/8+139356636805*(K-64)^2/32+7131994470905*(K-64)/64+1189208094585:=by positivity
    linarith only [m2,pp,w]
  have m3:K^9*vAvg (fun i:Fin k=> radauC3 (radauT k i))=5*(K-64)^8+2780*(K-64)^7+665175*(K-64)^6+1436176345*(K-64)^5/16+119833171895*(K-64)^4/16+12684060030815*(K-64)^3/32+52045165977575*(K-64)^2/4+62067437302515285*(K-64)/256+7860482320504405/4:=by
    have unit(j:Fin k):K^9*((k:ℝ)⁻¹*radauC3 (radauT k j))=((5)*K^0)*((gammaRoot k j)^8)+((-80)*K^1)*((gammaRoot k j)^7)+((510)*K^2)*((gammaRoot k j)^6)+((-1640)*K^3)*((gammaRoot k j)^5)+((2775)*K^4)*((gammaRoot k j)^4)+((-2360)*K^5)*((gammaRoot k j)^3)+((910)*K^6)*((gammaRoot k j)^2)+((-120)*K^7)*((gammaRoot k j)^1)+((-20)*K^8)*((gammaRoot k j)^0):=by
      dsimp only [radauC3,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((5)*K^0)*(rPow k 8)+((-80)*K^1)*(rPow k 7)+((510)*K^2)*(rPow k 6)+((-1640)*K^3)*(rPow k 5)+((2775)*K^4)*(rPow k 4)+((-2360)*K^5)*(rPow k 3)+((910)*K^6)*(rPow k 2)+((-120)*K^7)*(rPow k 1)+((-20)*K^8)*(rPow k 0)=_
    simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8];ring
  have pos3:0≤ vAvg (fun i:Fin k=> radauC3 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 9) neg
    have pp:0≤5*(K-64)^8+2780*(K-64)^7+665175*(K-64)^6+1436176345*(K-64)^5/16+119833171895*(K-64)^4/16+12684060030815*(K-64)^3/32+52045165977575*(K-64)^2/4+62067437302515285*(K-64)/256+7860482320504405/4:=by positivity
    linarith only [m3,pp,w]
  exact ⟨pos0,pos1,pos2,pos3⟩
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem atan_wide_tangent {x y c:ℝ}(yp:0< y)(cp:0< c)(low: -2*c≤ x):
 Real.arctan (x/y)≤ Real.arctan (c/y)+y/(y^2+c^2)*(x-c):=by
  let D:=y^2+c^2
  let p:=y/D
  let r:=y/D^2
  have Dp:0< D:=by dsimp [D];positivity
  have pp:0< p:=div_pos yp Dp
  have rp:0< r:=div_pos yp (sq_pos_of_pos Dp)
  have da(z:ℝ):HasDerivAt (fun t:ℝ=> Real.arctan (t/y)) (y/(y^2+z^2)) z:=by
    have den:0< y^2+z^2:=(sq_pos_of_pos yp).trans_le (le_add_of_nonneg_right (sq_nonneg z))
    apply ((Real.hasDerivAt_arctan _).comp z ((hasDerivAt_id z).div_const y)).congr_deriv
    simp only [id_eq];field_simp [yp.ne',den.ne'] <;> ring
  rcases le_total x c with xc|cx
  · let G:=fun z:ℝ=> Real.arctan (z/y)-p*z-r*(c^2*z-z^3/3)
    let Gd:=fun z:ℝ=> y*(z^2-c^2)^2/((y^2+z^2)*D^2)
    have der(z:ℝ):HasDerivAt G (Gd z) z:=by
      have den:0< y^2+z^2:=(sq_pos_of_pos yp).trans_le (le_add_of_nonneg_right (sq_nonneg z))
      apply (((da z).sub ((hasDerivAt_id z).const_mul p)).sub ((((hasDerivAt_id z).const_mul (c^2)).sub ((hasDerivAt_pow 3 z).div_const 3)).const_mul r)).congr_deriv
      dsimp only [Gd,p,r];field_simp [den.ne',Dp.ne'];dsimp [D];ring
    have inc:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x c)
      (fun z _=>(der z).continuousAt.continuousWithinAt) (fun z _=>(der z).hasDerivWithinAt)
      (fun z _=> show 0≤ Gd z by dsimp [Gd];positivity)
    have v:=inc (left_mem_Icc.mpr xc) (right_mem_Icc.mpr xc) xc
    have n:0≤ r*((c-x)^2*(2*c+x)/3):=mul_nonneg rp.le (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [low])) (by norm_num))
    change Real.arctan (x/y)≤ Real.arctan (c/y)+p*(x-c)
    dsimp only [G] at v;nlinarith only [v,n]
  · let H:=fun z:ℝ=> p*z-Real.arctan (z/y)
    let Hd:=fun z:ℝ=> p-y/(y^2+z^2)
    have der(z:ℝ):HasDerivAt H (Hd z) z:=by
      have v:=(((hasDerivAt_id z).const_mul p).sub (da z))
      apply (v.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=> show H t=(((fun x:ℝ=>p*id x)-(fun s:ℝ=>Real.arctan (s/y))) t) from rfl))).congr_deriv
      dsimp [Hd];ring
    have nn(z:ℝ)(hz:z∈Icc c x):0≤ Hd z:=by
      dsimp only [Hd,p];apply sub_nonneg.mpr;apply div_le_div_of_nonneg_left yp.le Dp
      dsimp [D];linarith only [pow_le_pow_left₀ cp.le hz.1 2]
    have inc:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c x) (fun z _=>(der z).continuousAt.continuousWithinAt)
      (fun z _=>(der z).hasDerivWithinAt) (fun z hz=> nn z (interior_subset hz))
    have v:=inc (left_mem_Icc.mpr cx) (right_mem_Icc.mpr cx) cx
    change Real.arctan (x/y)≤ Real.arctan (c/y)+p*(x-c)
    dsimp only [H] at v;linarith only [v]
theorem vAtan_precise {k:ℕ}[NeZero k](X:Fin k→ℝ){y c:ℝ}(yp:0< y)(cp:0< c)
   (sp:∀i,-2*c≤ X i)(avg:vAvg X≤ c):vAvg (fun i=> Real.arctan (X i/y))≤ Real.arctan (c/y):=by
  let p:=y/(y^2+c^2)
  have pp:0< p:=div_pos yp (by positivity)
  have z:=vAvg_mono (fun i:Fin k=> atan_wide_tangent yp cp (sp i))
  have eq(i:Fin k):Real.arctan (c/y)+p*(X i-c)=p*X i+0*X i+(Real.arctan (c/y)-p*c):=by ring
  change _≤ vAvg (fun i=> Real.arctan (c/y)+p*(X i-c)) at z
  simp_rw [eq] at z
  rw [vAvg_lin] at z;linarith only [z,mul_le_mul_of_nonneg_left avg pp.le]
theorem precise_angle_bound{k:ℕ}[NeZero k](X:Fin k→ℝ){y c:ℝ}(yp:0< y)(cp:0< c)
   (support:∀i,|X i|≤2*c)(mean:|vAvg X|≤ c):
   |Real.sin (vAvg (fun i=> Real.arctan (X i/y)))|^2*(y^2+c^2)≤ c^2:=by
  let T:=vAvg (fun i=> Real.arctan (X i/y))
  let A:=Real.arctan (c/y)
  have ap:0≤ A:=Real.arctan_nonneg.mpr (div_nonneg cp.le yp.le)
  have am:A<π/2:=Real.arctan_lt_pi_div_two _
  have pos:T≤ A:=vAtan_precise X yp cp (fun i=>by simpa only [neg_mul] using (abs_le.mp (support i)).1) (abs_le.mp mean).2
  have neg:-T≤ A:=by
    have mx:vAvg (fun i=> -(X i))≤ c:=by
      simp only [vAvg,mul_neg,Finset.sum_neg_distrib]
      change -(vAvg X)≤ c;linarith only [(abs_le.mp mean).1]
    have q:=vAtan_precise (fun i=> -(X i)) yp cp (fun i=> by linarith only [(abs_le.mp (support i)).2]) mx
    simpa only [T,neg_div,Real.arctan_neg,vAvg,mul_neg,Finset.sum_neg_distrib] using q
  have ss:|Real.sin T|≤ Real.sin A:=by
    apply abs_le.mpr;constructor
    · have w:=Real.sin_le_sin_of_le_of_le_pi_div_two (x:=-T) (by linarith only [pos,am]) am.le neg
      rw [Real.sin_neg] at w;linarith only [w]
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [neg,am]) am.le pos
  have sq:=(sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ss)).mpr ss
  have d:Real.sin A^2=c^2/(y^2+c^2):=by
    rw [show A=Real.arctan (c/y) from rfl,Real.sin_arctan,div_pow,Real.sq_sqrt (by positivity)]
    field_simp [yp.ne'] <;> ring
  rw [d] at sq;exact (le_div_iff₀ (by positivity)).mp sq
end Wick
end
end
section
open Real Finset Filter Topology Set
noncomputable section
namespace Wick
theorem rad_avg_add {k:ℕ}(f g:Fin k→ℝ):vAvg (fun i=> f i+g i)=vAvg f+vAvg g:=by
  unfold vAvg;simp only [mul_add,Finset.sum_add_distrib]
theorem rad_avg_mul {k:ℕ}(c:ℝ)(f:Fin k→ℝ):vAvg (fun i=> c*f i)=c*vAvg f:=by
  unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem radau_support(k:ℕ)(hk:0< k)(i:Fin k):0≤ radauT k i ∧ radauT k i≤4:=by
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr hk
  have cr:gammaRoot k i/K≤4:=(div_le_iff₀ kp).mpr (gammaRoot_lt_four k i).le
  have cl:0≤ gammaRoot k i/K:=div_nonneg (gammaRoot_pos i).le kp.le
  refine ⟨sq_nonneg _,?_⟩;change (2-gammaRoot k i/K)^2≤4
  nlinarith only [mul_nonneg cl (sub_nonneg.mpr cr)]
def radA(q:ℝ):ℝ:=q^2+3*q+1
def radD(q:ℝ):ℝ:=(radA q)^2*(q+4)
def radD1(q:ℝ):ℝ:=2*(radA q)*(2*q+3)*(q+4)+(radA q)^2
theorem radau_resolvent(k:ℕ)(hk:64≤ k){q:ℝ}(qp:0< q):
  radD1 q≤5*(radD q)*vAvg (fun i:Fin k=>(q+radauT k i)⁻¹):=by
  letI:NeZero k:=⟨by omega⟩
  let t:=radauT k
  have loc(i:Fin k):radD1 q+q^3*radauC0 (t i)+q^2*radauC1 (t i)+q*radauC2 (t i)+radauC3 (t i)≤
     (5*radD q)*(q+t i)⁻¹:=by
    have st:=radau_support k (by omega) i
    have tp:0< q+t i:=add_pos_of_pos_of_nonneg qp st.1
    rw [←div_eq_mul_inv];apply (le_div_iff₀ tp).mpr
    have exactId:(5*radD q)-
        (radD1 q+q^3*radauC0 (t i)+q^2*radauC1 (t i)+q*radauC2 (t i)+radauC3 (t i))*(q+t i)=
        5*((t i)^2-3*t i+1)^2*(4-t i):=by dsimp only [radD1,radD,radA,radauC0,radauC1,radauC2,radauC3];ring
    have non:=mul_nonneg (mul_nonneg (by norm_num:0≤(5:ℝ)) (sq_nonneg ((t i)^2-3*t i+1))) (sub_nonneg.mpr st.2)
    linarith only [exactId,non]
  have h:=vAvg_mono loc
  simp only [rad_avg_add,rad_avg_mul,vAvg_const] at h
  obtain ⟨h0,h1,h2,h3⟩:=radau_five_traces k hk
  change 0≤ vAvg (fun i=> radauC3 (t i)) at h3
  linarith only [h,mul_nonneg (pow_nonneg qp.le 3) h0,mul_nonneg (sq_nonneg q) h1,mul_nonneg qp.le h2,h3]
theorem radau_log_potential(k:ℕ)(hk:64≤ k){q:ℝ}(qp:0< q):
  5*vAvg (fun i:Fin k=> Real.log (q+radauT k i))≤2*Real.log (radA q)+Real.log (q+4):=by
  letI:NeZero k:=⟨by omega⟩
  let t:=radauT k
  let F:=fun z:ℝ=>5*vAvg (fun i=> Real.log (z+t i))-2*Real.log (radA z)-Real.log (z+4)
  let D:=fun z:ℝ=>5*vAvg (fun i=>(z+t i)⁻¹)-2*(2*z+3)/radA z-1/(z+4)
  have ap(z:ℝ)(zp:0< z):0< radA z:=by dsimp [radA];positivity
  have der(z:ℝ)(zp:0< z):HasDerivAt F (D z) z:=by
    have dt(i:Fin k):HasDerivAt (fun u:ℝ=> Real.log (u+t i)) ((z+t i)⁻¹) z:=by
      apply (((hasDerivAt_id z).add_const (t i)).log (ne_of_gt (add_pos_of_pos_of_nonneg zp (sq_nonneg _)))).congr_deriv;dsimp;ring
    have av:HasDerivAt (fun u:ℝ=> vAvg (fun i=> Real.log (u+t i))) (vAvg (fun i=>(z+t i)⁻¹)) z:=
      HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(dt i).const_mul (k:ℝ)⁻¹)
    have da:HasDerivAt radA (2*z+3) z:=by apply ((((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul (3:ℝ))).add_const 1)).congr_deriv;ring
    apply (((av.const_mul 5).sub ((da.log (ap z zp).ne').const_mul 2)).sub (((hasDerivAt_id z).add_const 4).log (by positivity))).congr_deriv
    dsimp only [D,id_eq];ring
  have pos(z:ℝ)(zp:0< z):0≤ D z:=by
    have r:=radau_resolvent k hk zp
    let A:=radA z
    have az:0< A:=ap z zp
    have pd:0< A^2*(z+4):=by positivity
    have eq:(A^2*(z+4))*D z=5*radD z*vAvg (fun i:Fin k=>(z+radauT k i)⁻¹)-radD1 z:=by
      dsimp only [D,radD,radD1,t];change A^2*(z+4)*(_-2*(2*z+3)/A-1/(z+4))=_;field_simp [az.ne',show z+4≠0 by positivity];ring
    by_contra! bad;linarith only [r,eq,mul_neg_of_pos_of_neg pd bad]
  have inc {z:ℝ}(qz:q≤ z):F q≤ F z:=by
    have zz(x:ℝ)(hx:x∈Icc q z):0< x:=qp.trans_le hx.1
    exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q z) (fun x hx=>(der x (zz x hx)).continuousAt.continuousWithinAt)
      (fun x hx=>(der x (zz x (interior_subset hx))).hasDerivWithinAt) (fun x hx=> pos x (zz x (interior_subset hx))))
      (left_mem_Icc.mpr qz) (right_mem_Icc.mpr qz) qz
  have ceil(z:ℝ)(zp:0< z):F z≤15/(z+1):=by
    have h:=vAvg_mono (fun i:Fin k=> Real.log_le_log (add_pos_of_pos_of_nonneg zp (sq_nonneg (radauX k i))) (show z+radauX k i^2≤z+4 by have s:= (radau_support k (by omega) i).2;dsimp only [radauT] at s;linarith only [s]))
    rw [vAvg_const] at h
    have p:=Real.log_le_log (show 0<(z+1)^2 by positivity) (show (z+1)^2≤ radA z by dsimp [radA];nlinarith only [zp])
    rw [Real.log_pow] at p;norm_num at p
    have l:=Real.log_le_sub_one_of_pos (show 0<(z+4)/(z+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),show (z+4)/(z+1)-1=3/(z+1) by field_simp [show z+1≠0 by positivity];ring] at l
    change vAvg (fun i=>Real.log (z+t i))≤Real.log (z+4) at h
    calc F z≤4*(Real.log (z+4)-Real.log (z+1)):=by dsimp only [F];linarith only [p,h]
         _≤4*(3/(z+1)):=mul_le_mul_of_nonneg_left l (by norm_num)
         _≤15/(z+1):=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have main:F q≤0:=by
    by_contra! positive
    let M:=max q (16/F q)
    have qM:q≤ M:=le_max_left _ _
    have ub:16/F q≤ M:=le_max_right _ _
    have p:=inc qM
    have c:=ceil M (qp.trans_le qM)
    have iv:=mul_le_mul_of_nonneg_right ub positive.le
    rw [div_mul_cancel₀ _ positive.ne'] at iv
    have k0:0< M+1:=by linarith only [qM,qp]
    have z:=(le_div_iff₀ k0).mp (p.trans c)
    nlinarith only [z,iv,positive]
  dsimp only [F] at main;linarith only [main]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem radau_mean(k:ℕ)(hk:0< k):vAvg (radauX k)=1+1/(2*(k:ℝ)):=by
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr hk
  let r:=gammaRoot k
  let X:=radauX k
  have e1: rPow k 1=K*(2*K-1)/2:=(firstFour k).2.1
  have l1:vAvg X=2- rPow k 1/K^2:=by
    have f(i:Fin k):((k:ℝ)⁻¹)*X i=2/K-(1/K^2)*(r i):=by change K⁻¹*(2-r i/K)=_;field_simp [kp.ne'] <;> ring
    unfold vAvg;simp_rw [f];rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rPow,pow_one]
    dsimp only [K,r] at *;field_simp [kp.ne'] <;> ring
  change vAvg X=1+1/(2*K);rw [l1,e1];field_simp [kp.ne'] <;> ring
theorem radau_scaled_wind(k:ℕ)(hk:64≤ k){y C:ℝ}(yp:0< y)(cp:0≤ C)
    (cost:5*(1+1/(2*(k:ℝ)))^10≤ C^10):
 |(windB (fun i:Fin k=> gammaRoot k i/(k:ℝ)) ((2:ℂ)+(y:ℂ)*I)).re|≤ C:=by
  letI:NeZero k:=⟨by omega⟩
  let K:ℝ:=k
  let c:=1+1/(2*K)
  let r:=fun i:Fin k=> gammaRoot k i/K
  let z:ℂ:=2+(y:ℂ)*I
  let q:=y^2
  let W:=windB r z
  let T:=vAvg (fun i=> Real.arctan (radauX k i/y))
  have k0:0< k:=by omega
  have kp:0< K:=Nat.cast_pos.mpr k0
  have cc:1≤ c:=by dsimp only [c];linarith only [one_div_pos.mpr (show 0<2*K by positivity)]
  have c0:0< c:=zero_lt_one.trans_le cc
  have qp:0< q:=sq_pos_of_pos yp
  have zp:0< z.im:=by simpa [z] using yp
  have sup(i:Fin k):|radauX k i|≤2*c:=by
    have ct:= (radau_support k k0 i).2
    have b:|radauX k i|≤2:=(sq_le_sq₀ (abs_nonneg _) (by norm_num:0≤(2:ℝ))).mp (by rw [sq_abs];change (radauX k i)^2≤4 at ct;linarith only [ct])
    linarith only [b,cc]
  have ag:=precise_angle_bound (radauX k) yp c0 sup (by rw [radau_mean k k0];change |c|≤ c;rw [abs_of_pos c0])
  change |Real.sin T|^2*(q+c^2)≤ c^2 at ag
  have av:|Real.sin T|^2*(q+1)≤ c^2:=by
    have p:=pow_le_pow_left₀ zero_le_one cc 2
    linarith only [ag,mul_le_mul_of_nonneg_left p (sq_nonneg |Real.sin T|)]
  have exactN:‖W‖^2=Real.exp (vAvg (fun i=> Real.log (q+radauT k i))):=by
    have w:=wind_eq_sq_log r zp
    rw [show z.re=2 by simp [z],show z.im=y by simp [z]] at w
    apply w.trans;congr 1;apply congrArg vAvg;funext i
    dsimp only [radauT,radauX,r,K,q];rw [add_comm]
  have pot:=radau_log_potential k hk qp
  have norm:‖W‖^10≤ radD q:=by
    rw [show ‖W‖^10=(‖W‖^2)^5 by ring,exactN,←Real.exp_nat_mul]
    have v:=Real.exp_le_exp.mpr pot
    rw [Real.exp_add,show 2*Real.log (radA q)=(2:ℕ)*Real.log (radA q) by norm_num,Real.exp_nat_mul,
      Real.exp_log (show 0< radA q by dsimp [radA];positivity),Real.exp_log (by positivity)] at v
    simpa only [Nat.cast_ofNat,radD] using v
  have dcap:radD q≤5*(q+1)^5:=by
    dsimp [radD,radA];nlinarith only [pow_nonneg qp.le 5,pow_nonneg qp.le 4,pow_nonneg qp.le 3,sq_nonneg q,qp]
  have nn:=norm.trans dcap
  have q1:0<(q+1)^5:=by positivity
  have high:=pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (by positivity : 0≤ q+1)) av 5
  rw [mul_pow,←pow_mul,←pow_mul] at high
  norm_num only [Nat.reduceMul] at high
  have prod:(‖W‖*|Real.sin T|)^10≤5*c^10:=by
    rw [mul_pow]
    have a:=mul_le_mul_of_nonneg_right nn (pow_nonneg (abs_nonneg (Real.sin T)) 10)
    linarith only [a,high]
  have vec:‖W‖*|Real.sin T|≤ C:=
    (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) cp (by decide:10≠0)).mp (prod.trans cost)
  have arg(i:Fin k):(z-(r i:ℂ)).arg=π/2-Real.arctan (radauX k i/y):=by
    have a:=arg_cot (z:=z-(r i:ℂ)) (by simpa using zp)
    simp [radauX,r,K,z] at a ⊢;linarith only [a]
  have avg:vAvg (fun i:Fin k=>(z-(r i:ℂ)).arg)=π/2-T:=by
    simp_rw [arg];dsimp only [T];unfold vAvg;simp_rw [mul_sub];rw [Finset.sum_sub_distrib]
    congr 1;rw [←Finset.sum_mul,vWeights,one_mul]
  change |W.re|≤ C
  rw [(wind_arg_form r zp).2,avg,Real.cos_pi_div_two_sub,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact vec
theorem radau_hermite_vertical(k:ℕ)(hk:64≤ k){y:ℝ}(yp:0< y):
 |(windB (gammaRoot k) ((2*(k:ℝ):ℝ)+(y:ℂ)*Complex.I)).re|≤19/16*(k:ℝ) ∧
 y≤(windB (gammaRoot k) ((2*(k:ℝ):ℝ)+(y:ℂ)*Complex.I)).im:=by
  letI:NeZero k:=⟨by omega⟩
  let K:ℝ:=k
  have kb:64≤ K:=by dsimp [K];exact_mod_cast hk
  have kp:0< K:=by linarith
  have one:1/(2*K)≤1/128:=(div_le_iff₀ (by positivity)).mpr (by linarith only [kb])
  have cf:=pow_le_pow_left₀ (show 0≤1+1/(2*K) by positivity) (show 1+1/(2*K)≤129/128 by linarith only [one]) 10
  let r:=fun i:Fin k=> gammaRoot k i/K
  let z:ℂ:=(2:ℂ)+(y/K:ℝ)*Complex.I
  let Z:ℂ:=((2*K:ℝ):ℂ)+(y:ℂ)*Complex.I
  have zi:z.im=y/K:=by simp [z]
  have Zm:Z.im=y:=by simp [Z]
  have eq:Z=(K:ℂ)*z:=by dsimp [Z,z];push_cast;field_simp [Complex.ofReal_ne_zero.mpr kp.ne'] <;> ring
  have rr(i:Fin k):K*r i=gammaRoot k i:=by dsimp only [r];field_simp
  have ws:=windB_scale r (z:=z) (zi ▸ div_pos yp kp) kp
  simp_rw [rr] at ws;rw [←eq] at ws
  have s:=radau_scaled_wind k hk (div_pos yp kp) (by norm_num:0≤(19/16:ℝ))
    (by change 5*(1+1/(2*K))^10≤_;linarith only [cf,show 5*(129/128:ℝ)^10≤(19/16:ℝ)^10 by norm_num])
  change |(windB (gammaRoot k) Z).re|≤19/16*K ∧ y≤(windB (gammaRoot k) Z).im
  refine ⟨?_,Zm ▸ wind_im_ge _ (Zm ▸ yp)⟩
  rw [ws,Complex.re_ofReal_mul,abs_mul,abs_of_pos kp,mul_comm (19/16:ℝ)]
  exact mul_le_mul_of_nonneg_left s kp.le
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
def armBarrier {k:ℕ}(j:Fin k):ℕ:=min (2*(positiveArm j).val+1) (k-(2*(positiveArm j).val+1))
theorem armFold_le(k:ℕ)(hk:0< k)(j:Fin k):2*(positiveArm j).val+1≤ k:=by
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr hk
  letI:NeZero k:=⟨hk.ne'⟩
  have al:=positive_le j
  change π*(2*((positiveArm j).val:ℝ)+1)/(k:ℝ)≤π at al
  have q:2*((positiveArm j).val:ℝ)+1≤(k:ℝ):=(mul_le_mul_iff_right₀ Real.pi_pos).mp ((div_le_iff₀ kp).mp al)
  exact_mod_cast q
theorem barrier_multiplicity(k n:ℕ)(hk:0< k):
    (Finset.univ.filter (fun j:Fin k=> armBarrier j=n)).card≤4:=by
  classical
  let s:=Finset.univ.filter (fun j:Fin k=> armBarrier j=n)
  let l:ℕ:=(n-1)/2
  let r:ℕ:=(k-n-1)/2
  let V:Finset ℕ:={l,k-1-l,r,k-1-r}
  have sub:s.image (fun j=> j.val)⊆V:=by
    intro q h;rcases Finset.mem_image.mp h with ⟨j,hj,rfl⟩
    have eq:armBarrier j=n:=(Finset.mem_filter.mp hj).2
    have cap:=armFold_le k hk j
    have ji:=j.isLt
    change j.val∈({l,k-1-l,r,k-1-r}:Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    dsimp only [armBarrier,l,r,positiveArm] at eq cap ⊢
    split_ifs at eq cap with h
    · omega
    · simp only [Fin.val_rev] at eq cap
      omega
  calc s.card=(s.image (fun j=> j.val)).card:=(Finset.card_image_of_injective _ Fin.val_injective).symm
       _≤ V.card:=Finset.card_le_card sub
       _≤4:=Finset.card_le_four
theorem barrier_reciprocals(k:ℕ)(hk:0< k):
   (∑j:Fin k,((armBarrier j:ℕ):ℝ)⁻¹)≤4*(1+Real.log k):=by
  classical
  let V:=Finset.range (k+1)
  have mem(j:Fin k)(_:j∈(Finset.univ:Finset (Fin k))):armBarrier j∈V:=by
    have low:armBarrier j≤2*(positiveArm j).val+1:=min_le_left _ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (low.trans (armFold_le k hk j)))
  have fiber:=Finset.sum_fiberwise_of_maps_to' mem (fun n:ℕ=>(n:ℝ)⁻¹)
  have g(n:ℕ):((Finset.univ.filter (fun j:Fin k=> armBarrier j=n)).card:ℝ)≤4:=by exact_mod_cast barrier_multiplicity k n hk
  have v:=Finset.sum_le_sum (s:=V) (fun n _=> mul_le_mul_of_nonneg_right (g n) (show 0≤(n:ℝ)⁻¹ by positivity))
  simp only [Finset.sum_const,nsmul_eq_mul] at fiber
  rw [←fiber]
  apply v.trans
  rw [←Finset.mul_sum];apply mul_le_mul_of_nonneg_left _ (by norm_num)
  dsimp only [V];rw [Finset.sum_range_succ'];simp only [Nat.cast_zero,inv_zero,add_zero]
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log k
theorem barrier_sine(k:ℕ)(hk:0< k)(j:Fin k)(a:modeAngle (positiveArm j)<π):
  0< armBarrier j ∧ (2*(armBarrier j:ℝ))/(k:ℝ)≤ Real.sin (modeAngle (positiveArm j)):=by
  let m:=2*(positiveArm j).val+1
  let d:=armBarrier j
  let α:=modeAngle (positiveArm j)
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr hk
  have id:α=π*(m:ℝ)/K:=by dsimp [α,K,m,modeAngle];push_cast;ring
  change α<π at a
  have mr:(m:ℝ)< K:=(mul_lt_mul_iff_right₀ Real.pi_pos).mp ((div_lt_iff₀ kp).mp (id ▸ a))
  have mn:m< k:=by dsimp only [K] at mr;exact_mod_cast mr
  have d0:0< d:=by change 0< min m (k-m);dsimp [m] at mn ⊢;omega
  have dr:0<(d:ℝ):=Nat.cast_pos.mpr d0
  have d1:(d:ℝ)≤ m:=by exact_mod_cast (min_le_left m (k-m))
  have d2:(d:ℝ)≤ K-m:=by
    have z:(d:ℝ)≤((k-m:ℕ):ℝ):=by exact_mod_cast (min_le_right m (k-m))
    simpa only [Nat.cast_sub mn.le] using z
  have aa:π*(d:ℝ)/K≤α:=by rw [id];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d1 Real.pi_pos.le) kp.le
  have bb:π*(d:ℝ)/K≤π-α:=by
    rw [id];have p:=mul_le_mul_of_nonneg_left d2 Real.pi_pos.le
    field_simp [kp.ne'];linarith only [p,d2]
  have pos:0≤π*(d:ℝ)/K:=div_nonneg (mul_nonneg Real.pi_pos.le dr.le) kp.le
  have lower(t:ℝ)(lo:π*(d:ℝ)/K≤ t)(hi:t≤π/2):2*(d:ℝ)/K≤ Real.sin t:=by
    calc 2*(d:ℝ)/K=2/π*(π*(d:ℝ)/K):=by field_simp [Real.pi_ne_zero]
         _≤2/π*t:=mul_le_mul_of_nonneg_left lo (by positivity)
         _≤_:=Real.mul_le_sin (pos.trans lo) hi
  refine ⟨d0,?_⟩;change _≤ Real.sin α
  rcases le_or_gt α (π/2) with lt|gt
  · exact lower α aa lt
  · rw [←Real.sin_pi_sub α];apply lower _ bb;linarith only [gt]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem harmonic_wing_total(k:ℕ)(hk:0< k){L c:ℝ}(lp:1≤ L)(cp:0≤ c)
    (wing:∀α:ℝ,0< Real.sin α →
      ‖vWing k L α‖≤ Real.exp ((c*L-2)*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))/(L*Real.sin α)):
  -((3+2*Real.log k)/Real.sqrt k*Real.exp ((c*L-2)*(k:ℝ)))≤(k:ℝ)⁻¹*wingTotal k L:=by
  letI:NeZero k:=⟨hk.ne'⟩
  let K:ℝ:=k
  let E:=Real.exp ((c*L-2)*K)
  let V:=Real.sqrt (π/(2*K))
  let W:=fun j:Fin k=>1+(K/2)*((armBarrier j:ℕ):ℝ)⁻¹
  have kp:0< K:=Nat.cast_pos.mpr hk
  have sq:0< Real.sqrt K:=Real.sqrt_pos.mpr kp
  have ep:0< E:=Real.exp_pos _
  have vp:0< V:=Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  have l0:0< L:=zero_lt_one.trans_le lp
  have w1(j:Fin k):1≤ W j:=by dsimp [W];exact le_add_of_nonneg_right (by positivity)
  have per(j:Fin k):‖mixedWing k (modeAngle (positiveArm j)) (L:ℂ)‖≤ W j*(E*V):=by
    let α:=modeAngle (positiveArm j)
    by_cases eq:α=π
    · change ‖mixedWing k α _‖≤_;rw [mixedWing,if_pos eq]
      have h:=pi_bound k l0.le
      have p:Real.exp (-2*K)≤ E:=Real.exp_le_exp.mpr (by change _≤(c*L-2)*K;linarith only [mul_nonneg (mul_nonneg cp l0.le) kp.le])
      have t:=mul_le_mul_of_nonneg_left p vp.le
      have q:=mul_le_mul_of_nonneg_right (w1 j) (mul_nonneg ep.le vp.le)
      change ‖rWingC k (L:ℂ)‖≤_;apply h.trans;change V*Real.exp (-2*K)≤_;linarith only [t,q]
    · have al:α<π:=lt_of_le_of_ne (positive_le _) eq
      obtain ⟨h0,s⟩:=barrier_sine k hk j al
      let d:ℝ:=armBarrier j
      have dp:0< d:=Nat.cast_pos.mpr h0
      have sg:0< Real.sin α:=(div_pos (mul_pos (by norm_num:0<(2:ℝ)) dp) kp).trans_le s
      have u:2*d≤ K*Real.sin α:=by have z:=(div_le_iff₀ kp).mp s;linarith only [z]
      have lhs:1≤(K/2*d⁻¹)*(L*Real.sin α):=by
        have h:K*Real.sin α≤ K*(L*Real.sin α):=mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right lp sg.le]) kp.le
        have z:=mul_le_mul_of_nonneg_right (u.trans h) (inv_pos.mpr dp).le
        have e:(2*d)*d⁻¹=2:=by field_simp [dp.ne']
        linarith only [z,e]
      change ‖mixedWing k α _‖≤_;rw [mixedWing,if_neg eq]
      apply (wing α sg).trans
      change E*V/(L*Real.sin α)≤ W j*(E*V)
      apply (div_le_iff₀ (mul_pos l0 sg)).mpr
      have q:=mul_le_mul_of_nonneg_left lhs (mul_nonneg ep.le vp.le)
      dsimp only [W];change _≤(1+K/2*d⁻¹)*(E*V)*(L*Real.sin α)
      nlinarith only [q,mul_nonneg (mul_nonneg ep.le vp.le) (mul_nonneg l0.le sg.le)]
  have rat:V/π≤(Real.sqrt K)⁻¹:=by
    have v2:V^2=π/(2*K):=Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity))
    apply (sq_le_sq₀ (div_nonneg vp.le Real.pi_pos.le) (inv_pos.mpr sq).le).mp
    rw [div_pow,v2,inv_pow,Real.sq_sqrt kp.le]
    field_simp [Real.pi_ne_zero,kp.ne'];nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le Real.pi_pos.le,Real.pi_pos]
  have neg(j:Fin k): -(W j*E*(Real.sqrt K)⁻¹)≤(mixedWing k (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)).re:=by
    let z:=mixedWing k (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)
    have w0:0≤ W j*E:=mul_nonneg (zero_le_one.trans (w1 j)) ep.le
    have norm:‖z‖≤ W j*E*(Real.sqrt K)⁻¹:=by
      dsimp [z];rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      calc _≤ W j*(E*V)/π:=div_le_div_of_nonneg_right (per j) Real.pi_pos.le
           _=W j*E*(V/π):=by ring
           _≤_:=mul_le_mul_of_nonneg_left rat w0
    change _≤ z.re;linarith only [norm,Complex.abs_re_le_norm z,neg_abs_le z.re]
  have sumW:(∑j:Fin k,W j)≤ K*(3+2*Real.log K):=by
    dsimp only [W];rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have z:=mul_le_mul_of_nonneg_left (barrier_reciprocals k hk) (show 0≤ K/2 by positivity)
    change _≤ K*(3+2*Real.log k);change K+_≤_;linarith only [z]
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=> neg j)
  rw [Finset.sum_neg_distrib,←Finset.sum_mul,←Finset.sum_mul] at sum
  have lim:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sumW ep.le) (inv_pos.mpr sq).le
  have ans:=mul_le_mul_of_nonneg_left (le_trans (neg_le_neg lim) sum) (inv_pos.mpr kp).le
  change K⁻¹*(-(K*(3+2*Real.log K)*E*(Real.sqrt K)⁻¹))≤ K⁻¹*wingTotal k L at ans
  apply le_trans _ ans;apply le_of_eq;field_simp [kp.ne',sq.ne'] <;> ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem radau_vWing_bound(k:ℕ)(hk:64≤ k){L α:ℝ}(lp:0< L)(sp:0< Real.sin α):
  ‖vWing k L α‖≤ Real.exp ((19/16*L-2)*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))/(L*Real.sin α):=by
  let r:=gammaRoot k
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr (by omega)
  let C:=Real.exp ((19/16*L-2)*K)*Real.sqrt (π/(2*K))
  let a:=L*Real.sin α
  have ap:0< a:=mul_pos lp sp
  let d:=fun y:ℝ=> Real.exp ((-a)*y)
  have it:IntegrableOn d (Set.Ioi 0):=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) 0
  have vl:(∫ t:ℝ in Set.Ioi 0,d t)=1/a:=by have v:=integral_exp_mul_Ioi (neg_lt_zero.mpr ap) 0;simpa [d,one_div] using v
  have dom(y:ℝ)(yp:y∈Set.Ioi 0):‖integrand r ((L:ℂ)*cis α) (wingZ k y)‖≤ C*d y:=by
    let V:=windB r (wingZ k y)
    have h:=radau_hermite_vertical k hk yp
    change |V.re|≤19/16*K ∧ y≤ V.im at h
    have c:Real.cos α*V.re≤19/16*K:=by
      calc _≤(|Real.cos α|) * (|V.re|):=(le_abs_self _).trans_eq (abs_mul _ _)
           _≤1 * (|V.re|):=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
           _≤_:=by rw [one_mul];exact h.1
    have re:(((L:ℂ)*cis α)*V).re≤(19/16*L)*K-a*y:=by
      rw [mul_assoc,Complex.re_ofReal_mul,Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
      have s:=mul_le_mul_of_nonneg_left h.2 sp.le
      dsimp only [a];nlinarith only [mul_le_mul_of_nonneg_left c lp.le,mul_le_mul_of_nonneg_left s lp.le]
    have rho:=rho_bound (by positivity:0<2*K) (wingZ k y) (by simp [wingZ,K])
    rw [integrand,norm_mul,Complex.norm_exp]
    apply le_trans (mul_le_mul (Real.exp_le_exp.mpr re) rho (norm_nonneg _) (Real.exp_pos _).le)
    apply le_of_eq;dsimp [C,d,wingZ,K];simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero];rw [←mul_assoc,←Real.exp_add,mul_right_comm (Real.exp _) (Real.sqrt _) (Real.exp _),←Real.exp_add];congr 2;ring
  rw [vWing,norm_mul,Complex.norm_I,one_mul]
  apply (norm_integral_le_of_norm_le (it.const_mul C) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact dom y hy)).trans
  change (∫ t:ℝ in Set.Ioi 0,C*d t)≤_
  rw [integral_const_mul,vl];dsimp only [C,a,K];ring_nf;exact le_rfl
theorem radau_wing_sum(k:ℕ)(hk:64≤ k){L:ℝ}(lp:1≤ L):
 -((3+2*Real.log k)/Real.sqrt k*Real.exp ((19/16*L-2)*(k:ℝ)))≤(k:ℝ)⁻¹*wingTotal k L:=
 harmonic_wing_total k (by omega) lp (by norm_num:0≤(19/16:ℝ)) (fun α sp=> radau_vWing_bound k hk (zero_lt_one.trans_le lp) sp)
end Wick
end
end
end

/-! ### FoldedHeat -/
noncomputable section
open Real Set Finset
namespace Wick
def shiftedArmDist{k:ℕ}(b:ℕ)(j:Fin k):ℕ:=let u:=2*(positiveArm j).val+1+b; min u (2*k-u)
theorem shiftedArmDist_le {k:ℕ}(b:ℕ)(j:Fin k):shiftedArmDist b j≤ k:=by
 dsimp [shiftedArmDist];omega
theorem shiftedArm_multiplicity(k b n:ℕ)(hk:0< k)(bk:b≤ k):
 (Finset.univ.filter (fun j:Fin k=> shiftedArmDist b j=n)).card≤4:=by
 classical
 let s:=Finset.univ.filter (fun j:Fin k=> shiftedArmDist b j=n)
 let l:=(n-1-b)/2;let r:=(2*k-n-1-b)/2
 let V:Finset ℕ:={l,k-1-l,r,k-1-r}
 have sub:s.image (fun j=> j.val)⊆V:=by
   intro q h;rcases Finset.mem_image.mp h with ⟨j,hj,rfl⟩
   have eq:shiftedArmDist b j=n:=(Finset.mem_filter.mp hj).2
   have cap:=armFold_le k hk j
   have ji:=j.isLt
   change j.val∈({l,k-1-l,r,k-1-r}:Finset ℕ)
   simp only [Finset.mem_insert,Finset.mem_singleton]
   let q:=(positiveArm j).val
   let u:=2*q+1+b
   have ub:u≤2*k:=by dsimp [u,q];omega
   have ed:min u (2*k-u)=n:=eq
   have jj:j.val=q ∨ j.val=k-1-q:=by
     dsimp only [q];unfold positiveArm;split_ifs
     · exact Or.inl rfl
     · simp only [Fin.val_rev];omega
   have qr:q=l ∨ q=r:=by
     by_cases h:u≤2*k-u
     · rw [min_eq_left h] at ed;left;dsimp only [l];rw [←ed];dsimp [u];omega
     · rw [min_eq_right (le_of_not_ge h)] at ed;right
       have v:2*k-n=u:=by omega
       dsimp only [r];rw [v];dsimp [u];omega
   rcases jj with j1|j2 <;> rcases qr with h1|h2 <;> simp_all
 calc s.card=(s.image (fun j=> j.val)).card:=(Finset.card_image_of_injective _ Fin.val_injective).symm
      _≤ V.card:=Finset.card_le_card sub
      _≤4:=Finset.card_le_four
theorem shifted_cos_cap{k:ℕ}[NeZero k](b:ℕ)(bk:b≤ k)(j:Fin k):
 Real.cos (modeAngle (positiveArm j)+(b:ℝ)*π/k)≤1-((shiftedArmDist b j:ℝ)/(k:ℝ))^2:=by
 let u:=2*(positiveArm j).val+1+b
 let n:=shiftedArmDist b j
 have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
 have uu:u≤2*k:=by have t:=armFold_le k (Nat.pos_of_ne_zero (NeZero.ne k)) j;dsimp [u];omega
 have nn:n≤ k:=shiftedArmDist_le _ _
 have p:π*(n:ℝ)/(k:ℝ)≤π:=(div_le_iff₀ kp).mpr (by simpa only [mul_comm π] using mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nn: (n:ℝ)≤ k) Real.pi_pos.le)
 have ang:modeAngle (positiveArm j)+(b:ℝ)*π/k=π*(u:ℝ)/(k:ℝ):=by dsimp [modeAngle,u];push_cast;ring
 have periodic:Real.cos (π*(u:ℝ)/(k:ℝ))=Real.cos (π*(n:ℝ)/(k:ℝ)):=by
   by_cases c:u≤2*k-u
   · exact congrArg (fun z:ℕ=> Real.cos (π*(z:ℝ)/(k:ℝ))) (min_eq_left c).symm
   · have h:n=2*k-u:=min_eq_right (le_of_not_ge c)
     rw [h,Nat.cast_sub uu];push_cast
     rw [show π*(2*(k:ℝ)-(u:ℝ))/(k:ℝ)=2*π-π*u/k by field_simp [kp.ne'] <;> ring,Real.cos_two_pi_sub]
 rw [ang,periodic]
 have ca:=Real.cos_le_one_sub_mul_cos_sq (x:=π*(n:ℝ)/(k:ℝ)) (by rw [abs_of_nonneg (by positivity)];exact p)
 have eq:2/π^2*(π*(n:ℝ)/(k:ℝ))^2=2*((n:ℝ)/(k:ℝ))^2:=by field_simp [Real.pi_ne_zero] <;> ring
 rw [eq] at ca;change _≤1-((n:ℝ)/(k:ℝ))^2;linarith only [ca,sq_nonneg ((n:ℝ)/(k:ℝ))]
theorem shifted_exp_cap{k:ℕ}[NeZero k](b:ℕ)(bk:b≤ k)(j:Fin k){X B:ℝ}(xn:0≤ X)(xb:X≤ B)(kb:(k:ℝ)≤ B):
 Real.exp (X*Real.cos (modeAngle (positiveArm j)+(b:ℝ)*π/k))≤ Real.exp B*Real.exp (-((shiftedArmDist b j:ℝ)^2/k)):=by
 let n:ℝ:=shiftedArmDist b j
 let K:ℝ:=k
 have kp:0< K:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
 have nn:n≤ K:=by dsimp only [n,K];exact_mod_cast shiftedArmDist_le b j
 have lo:0≤ n/K:=by dsimp [n,K];positivity
 have hi:n/K≤1:=(div_le_one kp).mpr nn
 have z:0≤1-(n/K)^2:=by nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi),hi]
 have c:=mul_le_mul_of_nonneg_left (shifted_cos_cap b bk j) xn
 have v:=mul_le_mul_of_nonneg_right xb z
 have y:=mul_le_mul_of_nonneg_right kb (sq_nonneg (n/K))
 rw [←Real.exp_add];apply Real.exp_le_exp.mpr
 change X*_≤ B+-((n^2)/K)
 have e:K*(n/K)^2=n^2/K:=by field_simp [kp.ne'] <;> ring
 change K*(n/K)^2≤ B*(n/K)^2 at y
 rw [e] at y;change X*_≤ X*(1-(n/K)^2) at c
 linarith only [c,v,y]
theorem grid_heat_sum(k N:ℕ)(kp:0< k):
 (∑n∈range (N+1),Real.exp (-((n:ℝ)^2/k)))≤1+3*Real.sqrt k/2:=by
 let K:ℝ:=k;let S:=Real.sqrt K
 let f:=fun n:ℕ=> Real.exp (-2*(n:ℝ)/S)
 have kr:0< K:=Nat.cast_pos.mpr kp
 have sp:0< S:=Real.sqrt_pos.mpr kr
 have sq:S^2=K:=Real.sq_sqrt kr.le
 have ip:0<(2:ℝ)/S:=div_pos (by norm_num) sp
 have e0:=Real.add_one_le_exp (2/S)
 have one:(2:ℝ)/S≤ Real.exp (2/S)-1:=by linarith only [e0]
 have step(n:ℕ):(2/S)*f (n+1)≤ f n-f (n+1):=by
   have z:Real.exp (2/S)*f (n+1)=f n:=by
     dsimp only [f];rw [←Real.exp_add,Nat.cast_succ];congr 1;ring
   linarith only [mul_le_mul_of_nonneg_right one (show 0≤ f (n+1) from (Real.exp_pos _).le),z]
 have a:=Finset.sum_le_sum (s:=range N) (fun n _=> step n)
 rw [←Finset.mul_sum,Finset.sum_range_sub'] at a
 have u:(∑n∈range N,f (n+1))≤ S/2:=by
   have f0:f 0=1:=by simp [f]
   rw [f0] at a
   apply le_of_mul_le_mul_left (a:=(2:ℝ)/S) _ ip
   rw [show (2:ℝ)/S*(S/2)=1 by field_simp [sp.ne']]
   linarith only [a,show 0≤ f N from (Real.exp_pos _).le]
 have term(n:ℕ):Real.exp (-(((n+1:ℕ):ℝ)^2/K))≤ Real.exp 1*f (n+1):=by
   let x:ℝ:=(n+1:ℕ)
   dsimp only [f];rw [←Real.exp_add];apply Real.exp_le_exp.mpr
   change -(x^2/K)≤1+ -2*x/S
   rw [←sq];field_simp [sp.ne'];nlinarith only [sq_nonneg (x-S)]
 rw [Finset.sum_range_succ'];simp only [Nat.cast_zero,zero_pow (by decide:2≠0),zero_div,neg_zero,Real.exp_zero]
 have h:=Finset.sum_le_sum (s:=range N) (fun n _=> term n)
 rw [←Finset.mul_sum] at h
 have v:=mul_le_mul_of_nonneg_left u (Real.exp_pos 1).le
 have w:=mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (div_nonneg sp.le (by norm_num:0≤(2:ℝ)))
 change _≤1+3*S/2
 linarith only [h,v,w]
theorem angular_mode_sum{k:ℕ}[NeZero k](b:ℕ)(bk:b≤ k){X B:ℝ}(xn:0≤ X)(xb:X≤ B)(kb:(k:ℝ)≤ B):
 (∑j:Fin k,Real.exp (X*Real.cos (modeAngle (positiveArm j)+(b:ℝ)*π/k)))≤6*(1+Real.sqrt k)*Real.exp B:=by
 classical
 let f:=fun n:ℕ=> Real.exp (-((n:ℝ)^2/k))
 let V:=range (k+1)
 have maps(j:Fin k)(_:j∈(Finset.univ:Finset (Fin k))):shiftedArmDist b j∈V:=Finset.mem_range.mpr (Nat.lt_succ_of_le (shiftedArmDist_le b j))
 have ff:=Finset.sum_fiberwise_of_maps_to' maps f
 have c(n:ℕ):((Finset.univ.filter (fun j:Fin k=> shiftedArmDist b j=n)).card:ℝ)≤4:=by exact_mod_cast shiftedArm_multiplicity k b n (Nat.pos_of_ne_zero (NeZero.ne k)) bk
 simp only [Finset.sum_const,nsmul_eq_mul] at ff
 have z:=Finset.sum_le_sum (s:=V) (fun n _=> mul_le_mul_of_nonneg_right (c n) (show 0≤ f n from (Real.exp_pos _).le))
 rw [ff,←Finset.mul_sum] at z
 have g:=grid_heat_sum k k (Nat.pos_of_ne_zero (NeZero.ne k))
 have up:(∑j:Fin k,f (shiftedArmDist b j))≤6*(1+Real.sqrt k):=by
   change (∑n∈V,f n)≤1+3*Real.sqrt k/2 at g;linarith only [g,z]
 have t:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=> shifted_exp_cap b bk j xn xb kb)
 rw [←Finset.mul_sum] at t
 exact t.trans (by simpa [f,mul_comm] using mul_le_mul_of_nonneg_left up (Real.exp_pos B).le)
end Wick
end

/-! ### CollarMerged -/
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem exp_profile_chord {K B a b x Z:ℝ}(kp:0<K)(bk:K≤B)(ab:a<b)(ax:a≤x)(xb:x≤b)
 (ca:B-a≤Z)(cb:B*Real.exp ((b-a)/(2*K))-b≤Z):
 B*Real.exp ((x-a)/(2*K))-x≤Z-(x-a)*(b-x)/(8*K):=by
  let T:=fun y:ℝ=>Real.exp ((y-a)/(2*K))
  let J:=fun y:ℝ=>B*T y-y-y^2/(8*K)
  let D:=fun y:ℝ=>B*T y/(2*K)-1-y/(4*K)
  have td(y:ℝ):HasDerivAt T (T y/(2*K)) y:=by
    apply ((((hasDerivAt_id y).sub_const a).div_const (2*K)).exp).congr_deriv;dsimp [T];ring
  have jd(y:ℝ):HasDerivAt J (D y) y:=by
    apply ((((td y).const_mul B).sub (hasDerivAt_id y)).sub ((hasDerivAt_pow 2 y).div_const (8*K))).congr_deriv;dsimp [D];field_simp [kp.ne'] <;> ring
  have dd(y:ℝ):HasDerivAt D ((B*T y-K)/(4*K^2)) y:=by
    apply (((((td y).const_mul B).div_const (2*K)).sub_const 1).sub ((hasDerivAt_id y).div_const (4*K))).congr_deriv;field_simp [kp.ne'] <;> ring
  have de:deriv J=D:=funext (fun y=>(jd y).deriv)
  have cv:ConvexOn ℝ (Icc a b) J:=convexOn_of_deriv2_nonneg' (convex_Icc a b)
    (fun y _=>(jd y).differentiableAt.differentiableWithinAt)
    (by rw [de];exact fun y _=>(dd y).differentiableAt.differentiableWithinAt) (by
      intro y hy;change 0≤deriv (deriv J) y;rw [de,(dd y).deriv];apply div_nonneg _ (by positivity)
      have c:1≤T y:=Real.one_le_exp (div_nonneg (sub_nonneg.mpr hy.1) (by positivity))
      have v:=mul_le_mul_of_nonneg_left c (kp.le.trans bk);linarith only [v,bk])
  let t:=(x-a)/(b-a)
  have tp:0≤t:=div_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr ab.le)
  have tq:t≤1:=(div_le_one (sub_pos.mpr ab)).mpr (by linarith only [xb])
  have xx:(1-t)*a+t*b=x:=by dsimp [t];field_simp [(sub_pos.mpr ab).ne'] <;> ring
  have h:=cv.2 (Set.left_mem_Icc.mpr ab.le) (Set.right_mem_Icc.mpr ab.le) (sub_nonneg.mpr tq) tp (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,xx] at h;dsimp only [J] at h
  have z:T a=1:=by simp [T]
  rw [z,mul_one] at h
  have cap:=add_le_add (mul_le_mul_of_nonneg_left ca (sub_nonneg.mpr tq)) (mul_le_mul_of_nonneg_left cb tp)
  have id:((1-t)*a^2+t*b^2)-x^2=(x-a)*(b-x):=by dsimp [t];field_simp [(sub_pos.mpr ab).ne'] <;> ring
  have e:(1-t)*(B-a-a^2/(8*K))+t*(B*T b-b-b^2/(8*K))=
    (1-t)*(B-a)+t*(B*T b-b)-((x-a)*(b-x)+x^2)/(8*K):=by rw [←id];ring
  change (1-t)*(B-a)+t*(B*T b-b)≤_ at cap
  rw [e] at h
  change B*T x-x≤_
  linarith only [h,cap,show ((x-a)*(b-x)+x^2)/(8*K)=(x-a)*(b-x)/(8*K)+x^2/(8*K) by ring]
def twoCollar (a b x:ℝ):ℝ:=Real.exp (-(x-a)/16)+Real.exp (-(b-x)/16)
theorem exp_profile_collar {K B a b x Z:ℝ}(kp:0<K)(bk:K≤B)(width:K≤b-a)(ax:a≤x)(xb:x≤b)
 (ca:B-a≤Z)(cb:B*Real.exp ((b-a)/(2*K))-b≤Z):
 Real.exp (B*Real.exp ((x-a)/(2*K))-x)≤Real.exp Z*twoCollar a b x:=by
  have ab:a<b:=by linarith only [kp,width]
  have h:=exp_profile_chord kp bk ab ax xb ca cb
  by_cases mid:x-a≤b-x
  · have q:(x-a)/16≤(x-a)*(b-x)/(8*K):=by
      apply (le_div_iff₀ (show 0<8*K by positivity)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr ax) (show 0≤2*(b-x)-K by linarith only [width,mid])]
    have v:=Real.exp_le_exp.mpr (show B*Real.exp ((x-a)/(2*K))-x≤Z+(-(x-a)/16) by linarith only [h,q])
    rw [Real.exp_add] at v;apply v.trans;apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · have q:(b-x)/16≤(x-a)*(b-x)/(8*K):=by
      apply (le_div_iff₀ (show 0<8*K by positivity)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr xb) (show 0≤2*(x-a)-K by linarith only [width,lt_of_not_ge mid])]
    have v:=Real.exp_le_exp.mpr (show B*Real.exp ((x-a)/(2*K))-x≤Z+(-(b-x)/16) by linarith only [h,q])
    rw [Real.exp_add] at v;apply v.trans;apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact le_add_of_nonneg_left (Real.exp_pos _).le
theorem collar_integral(a b:ℝ)(ab:a≤b):(∫x:ℝ in Ioc a b,twoCollar a b x)≤32:=by
  let P:=fun x:ℝ=> -16*Real.exp (-(x-a)/16)+16*Real.exp (-(b-x)/16)
  have d(x:ℝ):HasDerivAt P (twoCollar a b x) x:=by
    have f:=((((hasDerivAt_id x).sub_const a).neg.div_const 16).exp).const_mul (-16)
    have g:=(((((hasDerivAt_id x).const_sub b).neg).div_const 16).exp).const_mul 16
    apply (f.add g).congr_deriv;dsimp [twoCollar];ring
  have c:Continuous (twoCollar a b):=by unfold twoCollar;fun_prop
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (f:=P) (f':=twoCollar a b) (fun x _=>d x) (c.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ab] at e
  rw [e];dsimp only [P];simp only [sub_self,neg_zero,zero_div,Real.exp_zero,mul_one]
  linarith only [(Real.exp_pos (-(b-a)/16)),(Real.exp_pos (-(b-a)/16))]
end Wick
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem angular_collar_gap{k:ℕ}[NeZero k](r:Fin k→ℝ){L a b B Z:ℝ}
 (lp:0≤L)(a2:2*(k:ℝ)≤a)(width:(k:ℝ)≤b-a)(bk:(k:ℝ)≤B)
 (zc:B-a≤Z)(zd:B*Real.exp ((b-a)/(2*(k:ℝ)))-b≤Z)
 (env:∀x∈Icc a b,L*ampP r x≤B*Real.exp ((x-a)/(2*(k:ℝ)))):
 |modeBlock r (fun j=> modeAngle (positiveArm j)) L a b|≤96*(1+Real.sqrt k)/Real.sqrt k*Real.exp Z:=by
  let K:ℝ:=k
  let U:=6*(1+Real.sqrt K)
  let D:=2*Real.sqrt K
  let E:=Real.exp Z
  let s:=Ioc a b
  let f:=fun (j:Fin k) (x:ℝ)=>(gammaPDF x:ℂ)*mode r (modeAngle (positiveArm j)) L x
  have kp:0<K:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have a0:0≤a:=by linarith only [a2,kp]
  have ab:a≤b:=by linarith only [width,kp]
  have sk:0<Real.sqrt K:=Real.sqrt_pos.mpr kp
  have dp:0<D:=mul_pos (by norm_num) sk
  have up:0≤U:=by dsimp only [U];positivity
  have hb(j:Fin k):IntegrableOn (f j) s:=massMode_int r _ _ measurableSet_Ioc (Set.Ioc_subset_Ioc a0 le_rfl)
  have cc:Continuous (twoCollar a b):=by unfold twoCollar;fun_prop
  have cap:IntegrableOn (twoCollar a b) s:=cc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have it:IntegrableOn (fun x:ℝ=>U*E/D*twoCollar a b x) s:=cap.const_mul _
  have dom(x:ℝ)(hx:x∈s):‖∑j:Fin k,f j x‖≤U*E/D*twoCollar a b x:=by
    let T:=B*Real.exp ((x-a)/(2*K))
    have xm:2*K≤x:=a2.trans hx.1.le
    have px:0<x:=(show 0<2*K by positivity).trans_le xm
    have ds:D≤Real.sqrt (π*x):=by
      apply (Real.le_sqrt dp.le (mul_nonneg Real.pi_pos.le px.le)).mpr
      dsimp only [D];rw [mul_pow,Real.sq_sqrt kp.le]
      calc (2:ℝ)^2*K ≤ 3*(2*K) := by linarith only [kp]
           _ ≤ π*(2*K) := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
           _ ≤ π*x := mul_le_mul_of_nonneg_left xm Real.pi_pos.le
    have bkT:K≤T:=bk.trans (le_mul_of_one_le_right (kp.le.trans bk) (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hx.1.le) (by positivity))))
    have cnt:above r x≤k:=by unfold above;exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have aa:=angular_mode_sum (above r x) cnt (mul_nonneg lp (amp_nonneg r x)) (env x ⟨hx.1.le,hx.2⟩) bkT
    have hh(j:Fin k):‖f j x‖=gammaPDF x*Real.exp (L*ampP r x*Real.cos (modeAngle (positiveArm j)+(above r x:ℝ)*π/k)):=by
      dsimp only [f];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _),mode_norm]
    have est:‖∑j:Fin k,f j x‖≤gammaPDF x*(U*Real.exp T):=by
      apply (norm_sum_le _ _).trans; simp_rw [hh]
      rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left aa (gamma_nonneg _)
    have e:=exp_profile_collar kp bk width hx.1.le hx.2 zc zd
    have ne:Real.exp (T-x)/Real.sqrt (π*x)≤E*twoCollar a b x/D:=div_le_div₀ ((Real.exp_pos _).le.trans e) e dp ds
    apply est.trans
    change Real.exp (-x)/Real.sqrt (π*x)*(U*Real.exp T)≤_
    calc _=U*(Real.exp (T-x)/Real.sqrt (π*x)):=by rw [sub_eq_add_neg,Real.exp_add];ring
         _≤U*(E*twoCollar a b x/D):=mul_le_mul_of_nonneg_left ne up
         _=_:=by ring
  have n:=norm_integral_le_of_norm_le (f:=fun x:ℝ=>∑j:Fin k,f j x) it (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact dom x hx)
  have z:=collar_integral a b ab
  rw [integral_const_mul] at n
  have u:=mul_le_mul_of_nonneg_left z (div_nonneg (mul_nonneg up (show 0≤E from (Real.exp_pos Z).le)) dp.le)
  unfold modeBlock
  simp_rw [massMode_as_integral]
  change |(∑j:Fin k,∫x in s,f j x).re|≤_
  rw [←integral_finsetSum Finset.univ (fun j _=>hb j)]
  apply (Complex.abs_re_le_norm _).trans (n.trans (u.trans_eq _))
  dsimp only [U,E,D,K];ring
end Wick
end
end
end

/-! ### ArcCell -/
section
open Real Set
namespace Wick
def piQL:ℚ:=3141592/1000000
def piQU:ℚ:=3141593/1000000
theorem arcPi:(piQL:ℝ)≤π ∧ π≤(piQU:ℝ):=by
 constructor
 · norm_num [piQL];linarith only [Real.pi_gt_d6]
 · norm_num [piQU];linarith only [Real.pi_lt_d6]
end Wick
end

/-! ### ShellFoldCheck -/
noncomputable section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
namespace Wick
def shellValue(X θ:ℝ):ℝ:=(Complex.exp ((X:ℂ)*cis θ)).re
def shellGrid(k n:ℕ)(X:ℝ)(i:ℕ):ℝ:=shellValue X (π*(2*(i:ℝ)+1-(n:ℝ))/(k:ℝ))
theorem sum_shift_edges(g:ℕ→ℝ)(p n:ℕ):
 (∑i∈Finset.range p,(g i-g (i+n)))=(∑i∈Finset.range n,g i)-∑i∈Finset.range n,g (p+i):=by
  have a:=Finset.sum_range_add g p n
  have b:=Finset.sum_range_add g n p
  rw [Nat.add_comm n p] at b
  rw [Finset.sum_sub_distrib]
  simp only [Nat.add_comm n] at b
  linarith only [a,b]
theorem any_shell_fold{k:ℕ}[NeZero k](r:Fin k→ℝ)(L h:ℝ):
 let n:=above r h
 let X:=L*ampP r h
 (∑j:Fin k,(mode r (modeAngle j) L h).re)-(∑j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re)=
  (∑i∈Finset.range n,shellGrid k n X i)-∑i∈Finset.range n,shellGrid k n X (k/2+i):=by
  let n:=above r h
  let X:=L*ampP r h
  let f:=fun j:Fin k=> shellValue X (modeAngle j+(n:ℝ)*π/k)
  let g:=shellGrid k n X
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have val(j:Fin k):(mode r (modeAngle j) L h).re=f j:=by rw [mode_eval];rfl
  have id(i:Fin k):f i.rev-f (positiveArm i.rev)=(if i.val<k/2 then g i.val-g (i.val+n) else 0):=by
    by_cases low:i.val<k/2
    · rw [if_pos low,positiveArm,if_neg (fun h=>by have v:2*i.rev.val+1≤k:=(modeAngle_le_pi_iff _).mp h;rw [Fin.val_rev] at v;omega),Fin.rev_rev]
      dsimp only [f,g,shellGrid]
      rw [arm_rev]
      have e:2*π-modeAngle i+(n:ℝ)*π/k=2*π-(π*(2*(i.val:ℝ)+1-(n:ℝ))/k):=by unfold modeAngle;ring
      have j:modeAngle i+(n:ℝ)*π/k=π*(2*((i.val+n:ℕ):ℝ)+1-(n:ℝ))/k:=by unfold modeAngle;push_cast;ring
      rw [e,j];dsimp [shellValue];rw [real_fold_fun]
    · rw [if_neg low,positiveArm,if_pos ((modeAngle_le_pi_iff _).mpr (by rw [Fin.val_rev];omega)),sub_self]
  dsimp only;simp_rw [val]
  rw [←Finset.sum_sub_distrib,←Equiv.sum_comp Fin.revPerm (fun j:Fin k=>f j-f (positiveArm j))]
  change (∑i:Fin k,(f i.rev-f (positiveArm i.rev)))=_
  simp_rw [id]
  rw [Fin.sum_univ_eq_sum_range (f:=fun i:ℕ=>if i<k/2 then g i-g (i+n) else 0)]
  have eq:(∑ i∈Finset.range k,if i<k/2 then g i-g (i+n) else 0)=∑i∈Finset.range (k/2),(g i-g (i+n)):=by
    rw [←Finset.sum_filter];congr 1;ext i;simp;omega
  rw [eq,sum_shift_edges]
theorem shell_far_unit{k n i:ℕ}[NeZero k](hk:2*n≤k)(hi:i<n){X:ℝ}(xp:0≤X):
 |shellGrid k n X (k/2+i)|≤1:=by
  let j:=k/2+i
  let θ:=π*(2*(j:ℝ)+1-(n:ℝ))/(k:ℝ)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have l:k+2*n≤2*(2*j+1):=by dsimp [j];omega
  have u:2*(2*j+1)≤3*k+2*n:=by dsimp [j];omega
  have lr:(k:ℝ)+2*(n:ℝ)≤2*(2*(j:ℝ)+1):=by exact_mod_cast l
  have ur:2*(2*(j:ℝ)+1)≤3*(k:ℝ)+2*(n:ℝ):=by exact_mod_cast u
  have th1:π/2≤θ:=(le_div_iff₀ kp).mpr (by linarith only [mul_le_mul_of_nonneg_left lr Real.pi_pos.le])
  have th2:θ≤π+π/2:=(div_le_iff₀ kp).mpr (by linarith only [mul_le_mul_of_nonneg_left ur Real.pi_pos.le])
  have ang:=Real.cos_nonpos_of_pi_div_two_le_of_le th1 th2
  have h:=Complex.abs_re_le_norm (Complex.exp ((X:ℂ)*cis θ))
  rw [Complex.norm_exp,Complex.re_ofReal_mul,cis_re] at h
  exact h.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos xp ang))
end Wick
end

/-! ### BoxCertificates -/
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem second_fold_floor{k:ℕ}[NeZero k](k4:4≤k)(r:Fin k→ℝ){L h:ℝ}(lp:0≤L)(n2:above r h=2):
 -(2*Real.exp (L*ampP r h*Real.cos (π/k))+2)≤
  (∑j:Fin k,(mode r (modeAngle j) L h).re)-(∑j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re):=by
  let X:=L*ampP r h
  let g:=shellGrid k 2 X
  have xp:0≤X:=mul_nonneg lp (amp_nonneg r h)
  have bound(θ:ℝ):|shellValue X θ|≤Real.exp (X*Real.cos θ):=by
    have p:=Complex.abs_re_le_norm (Complex.exp ((X:ℂ)*cis θ))
    rwa [Complex.norm_exp,Complex.re_ofReal_mul,cis_re] at p
  have g0:g 0=shellValue X (-(π/k)):=by dsimp [g,shellGrid];congr 1;push_cast;ring
  have g1:g 1=shellValue X (π/k):=by dsimp [g,shellGrid];congr 1;push_cast;ring
  have h0:= (abs_le.mp (bound (-(π/k)))).1
  rw [Real.cos_neg,←g0] at h0
  have h1:= (abs_le.mp (bound (π/k))).1
  rw [←g1] at h1
  have z0:= (abs_le.mp (shell_far_unit (n:=2) (i:=0) k4 (by decide) xp)).2
  have z1:= (abs_le.mp (shell_far_unit (n:=2) (i:=1) k4 (by decide) xp)).2
  rw [any_shell_fold,n2]
  change -(2*Real.exp (X*Real.cos (π/k))+2)≤(∑i∈Finset.range 2,g i)-∑i∈Finset.range 2,g (k/2+i)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero]
  change g (k/2+0)≤1 at z0
  change g (k/2+1)≤1 at z1
  simp only [Nat.add_zero] at z0
  linarith only [h0,h1,z0,z1]
end Wick
end
end
end

/-! ### FiniteAssemblyV3 -/
noncomputable section
open Real Set Finset
end
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem gaussian_exp_slab {v u x L A B Y:ℝ}(up:0<u)(ux:u≤x)(xv:x≤v)(lp:0≤L)(lo:A≤Y)(hi:Y≤B):
 Real.exp (L*A-v)/Real.sqrt (π*v)≤gammaPDF x*Real.exp (L*Y) ∧
 gammaPDF x*Real.exp (L*Y)≤Real.exp (L*B-u)/Real.sqrt (π*u):=by
  have xp:0<x:=up.trans_le ux
  have du:=Real.sqrt_pos.mpr (mul_pos Real.pi_pos up)
  have dx:=Real.sqrt_pos.mpr (mul_pos Real.pi_pos xp)
  have xu:Real.sqrt (π*u)≤Real.sqrt (π*x):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ux Real.pi_pos.le)
  have vx:Real.sqrt (π*x)≤Real.sqrt (π*v):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left xv Real.pi_pos.le)
  have id:gammaPDF x*Real.exp (L*Y)=Real.exp (L*Y-x)/Real.sqrt (π*x):=by
    rw [gammaPDF,show L*Y-x=(-x)+(L*Y) by ring,Real.exp_add];ring
  rw [id]
  constructor
  · exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left lo lp) xv)) dx vx
  · exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left hi lp) ux)) du xu
end Wick
end
open Real Set Finset
noncomputable section
end
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem second_overlap{k:ℕ}[NeZero k](k4:4≤k)(r:Fin k→ℝ){a b L:ℝ}(ap:0≤a)(lp:0≤L)
 (two:∀x∈Ioo a b,above r x=2):
 -(∫x:ℝ in Ioc a b,gammaPDF x*(2*Real.exp (L*ampP r x*Real.cos (π/k))+2))≤
 modeBlock r modeAngle L a b-modeBlock r (fun j=> modeAngle (positiveArm j)) L a b:=by
  let u:=modeDensity r modeAngle L
  let v:=modeDensity r (fun j=> modeAngle (positiveArm j)) L
  let loss:=fun x=>gammaPDF x*(2*Real.exp (L*ampP r x*Real.cos (π/k))+2)
  have c:Continuous (fun x=>2*Real.exp (L*ampP r x*Real.cos (π/k))+2):=by exact (continuous_const.mul ((continuous_const.mul (ampP_cont r)).mul continuous_const).rexp).add continuous_const
  have iw:IntegrableOn loss (Ioc a b):=int_gamma_cont c ap
  have iu:IntegrableOn u (Ioc a b):=modeBlock_int r _ L _ _ ap
  have iv:IntegrableOn v (Ioc a b):=modeBlock_int r _ L _ _ ap
  have hh:∀ᵐ x:ℝ ∂volume.restrict (Ioc a b),-loss x≤u x-v x:=by
    rw [show volume.restrict (Ioc a b)=volume.restrict (Ioo a b) from (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have e:=mul_le_mul_of_nonneg_left (second_fold_floor k4 r lp (two x hx)) (gamma_nonneg x)
    dsimp only [u,v,loss,modeDensity];rw [mul_neg,mul_sub] at e;exact e
  have z:=integral_mono_ae iw.neg (iu.sub iv) hh
  simp only [Pi.neg_apply,Pi.sub_apply] at z
  rw [integral_neg,integral_sub iu iv] at z
  unfold modeBlock
  rw [interval_modes_sum _ _ _ _ _ ap,interval_modes_sum _ _ _ _ _ ap]
  exact z
end Wick
end

/-! ### SparseAnalyticV3 -/
section
section
open Real Set Filter Topology
noncomputable section
namespace Wick
theorem euler_loss_convex(n:ℕ)(s:ℝ):
 ConvexOn ℝ (Ioi 0) (fun x:ℝ=>Real.exp (s*x)/x^n):=by
  constructor
  · exact convex_Ioi 0
  · intro x hx y hy a b ha hb hab
    have l:=strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
    have e:=convexOn_exp.2 (show s*x-(n:ℝ)*Real.log x∈(Set.univ:Set ℝ) by trivial)
      (show s*y-(n:ℝ)*Real.log y∈(Set.univ:Set ℝ) by trivial) ha hb hab
    simp only [smul_eq_mul] at l e ⊢
    have p:0<a*x+b*y:=by
      change 0<x at hx;change 0<y at hy
      rcases eq_or_lt_of_le ha with z|z
      · subst a;simp only [zero_add] at hab;subst b;simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos z hx) (mul_nonneg hb hy.le)
    have id(t:ℝ)(tp:0<t):Real.exp (s*t-(n:ℝ)*Real.log t)=Real.exp (s*t)/t^n:=by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log tp]
    rw [←id _ p,←id _ hx,←id _ hy]
    apply (Real.exp_le_exp.mpr _).trans e
    nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n:0≤(n:ℝ))]
theorem cap_chord{g:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g){u v a b x:ℝ}
    (up:0<u)(uv:u<v)(hx:x∈Icc u v)(lu:g u≤a)(rv:g v≤b):
 g x≤((v-x)*a+(x-u)*b)/(v-u):=by
  let A:=(v-x)/(v-u);let B:=(x-u)/(v-u)
  have d:0<v-u:=sub_pos.mpr uv
  have an:0≤A:=div_nonneg (sub_nonneg.mpr hx.2) d.le
  have bn:0≤B:=div_nonneg (sub_nonneg.mpr hx.1) d.le
  have z:A+B=1:=by dsimp [A,B];field_simp [d.ne'] <;> ring
  have xx:A*u+B*v=x:=by dsimp [A,B];field_simp [d.ne'] <;> ring
  have h:=cv.2 (show u∈Set.Ioi 0 from up) (show v∈Set.Ioi 0 from up.trans uv) an bn z
  simp only [smul_eq_mul,xx] at h
  apply h.trans ((add_le_add (mul_le_mul_of_nonneg_left lu an) (mul_le_mul_of_nonneg_left rv bn)).trans_eq _)
  dsimp [A,B];ring
theorem trap_recovery {F g dF:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g){a b U V:ℝ}
    (ap:0<a)(ab:a<b)(l:g a≤U)(r:g b≤V)
    (der:∀x∈Icc a b,HasDerivAt F (dF x) x)
    (bound:∀x∈Icc a b,-g x≤dF x):
 F a-(b-a)*(U+V)/2≤F b:=by
  let c:=(V-U)/(b-a)
  let Q:=fun x:ℝ=>F x+U*(x-a)+c/2*(x-a)^2
  have h(x:ℝ)(hx:x∈Icc a b):HasDerivAt Q (dF x+U+c*(x-a)) x:=by
    have w:HasDerivAt (fun t:ℝ=>t-a) 1 x:=(hasDerivAt_id x).sub_const a
    apply (((der x hx).add (w.const_mul U)).add ((w.pow 2).const_mul (c/2))).congr_deriv
    ring
  have nn(x:ℝ)(hx:x∈interior (Icc a b)):0≤dF x+U+c*(x-a):=by
    have cl:=cap_chord cv ap ab (interior_subset hx) l r
    have e:((b-x)*U+(x-a)*V)/(b-a)=U+c*(x-a):=by dsimp only [c];field_simp [(sub_pos.mpr ab).ne'] <;> ring
    rw [e] at cl;linarith only [cl,bound x (interior_subset hx)]
  have mon:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx=>(h x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(h x (interior_subset hx)).hasDerivWithinAt) nn
  have q:=mon (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab.le
  dsimp only [Q] at q
  have e:c/2*(b-a)^2=(V-U)*(b-a)/2:=by dsimp only [c];field_simp [(sub_pos.mpr ab).ne'] <;> ring
  rw [e] at q;nlinarith only [q]
end Wick
end
section
open Real Set Filter Topology
noncomputable section
end
section
open Real Set Filter Topology Finset
noncomputable section
namespace Wick
def trapArea(z v:ℕ→ℝ)(i:ℕ):ℝ:=(z (i+1)-z i)*(v i+v (i+1))/2
theorem weighted_euler_der {f:ℝ→ℝ}{k:ℕ}(kp:0<k){x t:ℝ}(xp:0<x)
 (df:HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(t-1)-1)/(x^k)^2) (x^k)):
 HasDerivAt (fun L=>(f (L^k)-1)/(L^k)) (2*(k:ℝ)^2*(t-1)/x^(k+1)) x:=by
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne'
  subst k
  have p:=pow_pos xp (n+1)
  have w:=((hasDerivAt_const (x^(n+1)) (1:ℝ)).div (hasDerivAt_id _) p.ne')
  have pd:HasDerivAt (fun y:ℝ=>y^(n+1)) (((n+1:ℕ):ℝ)*x^n) x:=by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (n+1) x
  have d:=(HasDerivAt.comp (h:=fun y:ℝ=>y^(n+1)) x (df.sub w) pd)
  apply (d.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y=>by
    change (f (y^(n+1))-1)/(y^(n+1))=f (y^(n+1))/(y^(n+1))-1/(y^(n+1))
    rw [sub_div]))).congr_deriv
  simp only [id_eq,zero_mul,one_mul,zero_sub,sub_neg_eq_add,pow_succ]
  field_simp [xp.ne'] <;> ring
end Wick
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem inner_mass_floor_at(m:ℕ){V:ℝ}(he:V=hcut (m+3) (m+1))(hV:1≤V):
 1-Real.exp (-V)≤Sector.pInner (m:=m) 0:=by
  have vp:0≤V:=zero_le_one.trans hV
  have tail:=pdf_tail_mass hV
  have tot:=normal_moment (m+3) 0
  simp [momentC] at tot;change 1=mass (Ioi 0) at tot
  have split:mass (Ioc 0 V)+mass (Ioi V)=mass (Ioi 0):=by
    unfold mass;rw [←setIntegral_union (f:=gammaPDF) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (gamma_int.mono_set (fun _ h=>h.1)) (gamma_int.mono_set (Set.Ioi_subset_Ioi vp)),Set.Ioc_union_Ioi_eq_Ioi vp]
  have eq:Sector.pInner (m:=m) 0=mass (Ioc 0 V):=by simp [Sector.pInner,mass,he]
  rw [eq];linarith only [tot,split,tail]
theorem mass_interval_cap {a b:ℝ}(ha:1≤a):mass (Ioc a b)≤Real.exp (-a):=by
  apply le_trans _ (pdf_tail_mass ha)
  unfold mass
  exact setIntegral_mono_set (gamma_int.mono_set (Set.Ioi_subset_Ioi (zero_le_one.trans ha)))
    (Filter.Eventually.of_forall (fun _=>gamma_nonneg _)) (Filter.Eventually.of_forall (fun _ hx=>hx.1))
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem two_count_generic(m:ℕ){x:ℝ}(xx:x∈Ioo (hcut (m+3) (m+1)) (gLeft (m+1))):
    above (gammaRoot (m+3)) x=2:=by
  let i:Fin (m+3):=⟨m+1,by omega⟩
  let j:Fin (m+3):=⟨m,by omega⟩
  have v:hcut (m+3) (m+1)=gammaRoot (m+3) j:=by simp [hcut,j]
  have lo:gammaRoot (m+3) j<x:=v ▸ xx.1
  have hi:x<gammaRoot (m+3) i:=xx.2
  have e:Finset.univ.filter (fun z:Fin (m+3)=>x<gammaRoot (m+3) z)=Finset.Ici i:=by
    ext z;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ici]
    constructor
    · intro h;by_contra! n
      have q:z≤j:=by change z.val≤ m;change z.val< m+1 at n;omega
      exact (not_lt_of_ge ((gammaRoot_inc _).monotone q |>.trans lo.le)) h
    · intro h;exact hi.trans_le ((gammaRoot_inc _).monotone h)
  rw [above,e,Fin.card_Ici];dsimp [i];omega
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem price_axis_lower{k:ℕ}[NeZero k](r:Fin k→ℝ){u v L p w:ℝ}
 (up:0<u)(uv:u≤v)(lp:0≤L)
 (ga:∀x∈Ioc u v,p≤ampP r x)
 (wc:w≤(v-u)/(k:ℝ)*(Real.exp (-v)/Real.sqrt (π*v))):
 w*Real.exp (p*L)≤(k:ℝ)⁻¹*(∫x:ℝ in Ioc u v,gammaPDF x*Real.exp (L*ampP r x)):=by
  let D:=Real.exp (L*p-v)/Real.sqrt (π*v)
  have dp:IntegrableOn (fun _:ℝ=>D) (Ioc u v):=integrableOn_const (hs:=by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have cc:Continuous (fun x:ℝ=>Real.exp (L*ampP r x)):=(continuous_const.mul (ampP_cont r)).rexp
  have it:=int_gamma_cont cc up.le (b:=v)
  have zz:=setIntegral_mono_on dp it measurableSet_Ioc (fun x hx=>
    (gaussian_exp_slab up hx.1.le hx.2 lp (ga x hx) (show ampP r x≤ampP r x from le_rfl)).1)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le uv] at zz
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  apply le_trans _ (mul_le_mul_of_nonneg_left zz (inv_pos.mpr kp).le)
  apply (mul_le_mul_of_nonneg_right wc (Real.exp_pos _).le).trans_eq
  dsimp only [D];rw [show L*p-v=(-v)+p*L by ring,Real.exp_add];ring
end Wick
end
end
end
end
end
end
end
end

/-! ### FixedPowCheck -/
section
open Real
namespace Wick
def FBand:=ℕ×ℕ
noncomputable def fixedVal(d n:ℕ):ℝ:=(n:ℝ)/(d:ℝ)
def fixedContains(d:ℕ)(B:FBand)(x:ℝ):Prop:=fixedVal d B.1≤x ∧ x≤fixedVal d B.2
def divBand(n d:ℕ):FBand:=(n/d,n/d+1)
theorem divBand_bounds(n d:ℕ)(dp:0<d):
 ((divBand n d).1:ℝ)*(d:ℝ)≤n ∧ (n:ℝ)≤((divBand n d).2:ℝ)*(d:ℝ):=by
  have l:=Nat.div_mul_le_self n d
  have h:n≤(n/d+1)*d:=by
    calc n=n%d+d*(n/d):=(Nat.mod_add_div n d).symm
         _≤d+d*(n/d):=Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt n dp)) _
         _=_:=by ring
  constructor <;> dsimp [divBand] <;> exact_mod_cast (by first | exact l | exact h)
def fixedMul(d:ℕ)(a b:FBand):FBand:=((divBand (a.1*b.1) d).1,(divBand (a.2*b.2) d).2)
theorem fixedMul_sound {d:ℕ}(dp:0<d){A B:FBand}{x y:ℝ}(ax:fixedContains d A x)(by':fixedContains d B y):
 fixedContains d (fixedMul d A B) (x*y):=by
  have D:0<(d:ℝ):=Nat.cast_pos.mpr dp
  have vl:(fixedVal d (fixedMul d A B).1)≤fixedVal d A.1*fixedVal d B.1:=by
    have h:=(divBand_bounds (A.1*B.1) d dp).1
    dsimp [fixedVal,fixedMul] at ⊢;push_cast at h
    apply (div_le_iff₀ D).mpr
    calc _≤(A.1:ℝ)*B.1/(d:ℝ):=(le_div_iff₀ D).mpr h
         _=_:=by field_simp
  have vr:fixedVal d A.2*fixedVal d B.2≤fixedVal d (fixedMul d A B).2:=by
    have h:=(divBand_bounds (A.2*B.2) d dp).2
    dsimp [fixedVal,fixedMul] at ⊢;push_cast at h
    apply (le_div_iff₀ D).2
    calc _=(A.2:ℝ)*B.2/(d:ℝ):=by field_simp
         _≤_:=(div_le_iff₀ D).mpr h
  exact ⟨vl.trans (mul_le_mul ax.1 by'.1 (by unfold fixedVal;positivity) ((show 0≤fixedVal d A.1 by unfold fixedVal;positivity).trans ax.1)),
    (mul_le_mul ax.2 by'.2 ((show 0≤fixedVal d B.1 by unfold fixedVal;positivity).trans by'.1) (by unfold fixedVal;positivity)).trans vr⟩
def bitCount:List Bool→ℕ
 | []=>0
 | b::bs=>2*bitCount bs+(if b then 1 else 0)
def fixedPow(d:ℕ)(A:FBand):List Bool→FBand
 | []=>(d,d)
 | b::bs=>let v:=fixedPow d A bs
          let q:=fixedMul d v v
          if b then fixedMul d q A else q
theorem fixedPow_sound {d:ℕ}(dp:0<d){A:FBand}{x:ℝ}(ax:fixedContains d A x)(bs:List Bool):
 fixedContains d (fixedPow d A bs) (x^(bitCount bs)):=by
  induction bs with
  | nil=> simp [fixedContains,fixedVal,fixedPow,bitCount,(Nat.cast_pos.mpr dp:0<(d:ℝ)).ne']
  | cons b bs ih=>
    have sq:=fixedMul_sound dp ih ih
    cases b with
    | false=> simpa [fixedPow,bitCount,two_mul,pow_add] using sq
    | true=> simpa [fixedPow,bitCount,two_mul,pow_add] using fixedMul_sound dp sq ax
theorem bitCount_bits(n:ℕ):bitCount n.bits=n:=by
  induction n using Nat.binaryRec' with
  | zero=>rfl
  | bit b n hb ih=>
    rw [Nat.bits_append_bit n b hb]
    cases b <;> simp [bitCount,ih,Nat.bit]
theorem exp_bits_sound {d:ℕ}(dp:0<d)(A:FBand){t:ℝ}(h:fixedContains d A (Real.exp t))(n:ℕ):
 fixedContains d (fixedPow d A n.bits) (Real.exp ((n:ℝ)*t)):=by
  rw [Real.exp_nat_mul]
  simpa only [bitCount_bits] using fixedPow_sound dp h n.bits
theorem exp_cell_base {t:ℝ}(p:t<1):
 1+t≤Real.exp t ∧ Real.exp t≤1/(1-t):=by
  constructor
  · linarith only [Real.add_one_le_exp t]
  · have z:=Real.add_one_le_exp (-t)
    rw [Real.exp_neg,←one_div] at z
    apply (le_div_iff₀ (sub_pos.mpr p)).mpr
    have s:1-t≤1/Real.exp t:=by linarith only [z]
    simpa only [mul_comm] using (le_div_iff₀ (Real.exp_pos t)).mp s
end Wick
end

/-! ### CoreRaw14 -/
section
section
open Real Set Finset
noncomputable section
end
section
open Real Set Finset
noncomputable section
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem positive_subinterval (f:ℝ→ℝ){a b u v:ℝ}
 (fu:IntegrableOn f (Ioc a b))(nn:∀x,0≤f x)(left:a≤u)(right:v≤b):
 (∫x:ℝ in Ioc u v,f x)≤(∫x:ℝ in Ioc a b,f x):=by
 apply setIntegral_mono_set fu (ae_of_all _ nn)
 exact Filter.Eventually.of_forall (fun x hx=>⟨left.trans_lt hx.1,hx.2.trans right⟩)
end Wick
end
section
open Real Set Finset
noncomputable section
end
end
end
end
end
end

/-! ### RiccatiExact -/
section
open Real Set Finset
namespace Wick
structure WordCell where
 lo:ℤ
 hi:ℤ
deriving DecidableEq,Repr
def unitQ(D:ℕ)(z:ℤ):ℚ:=(z:ℚ)/(D:ℚ)
def containsQ(D:ℕ)(b:WordCell)(q:ℚ):Prop:=unitQ D b.lo≤q ∧ q≤unitQ D b.hi
def excludesQ(b:WordCell):Bool:=decide (0<b.lo ∨ b.hi<0)
def scaledBox(D:ℕ)(q r:ℚ):WordCell:=⟨⌊q*D⌋,⌈r*D⌉⟩
theorem scaledBox_sound (D:ℕ)(dp:0<D){q t r:ℚ}(qt:q≤t)(tr:t≤r):containsQ D (scaledBox D q r) t:=by
 have p:0<(D:ℚ):=Nat.cast_pos.mpr dp
 exact ⟨((div_le_iff₀ p).mpr (Int.floor_le _)).trans qt,tr.trans ((le_div_iff₀ p).mpr (Int.le_ceil _))⟩
def riccati(A B t:ℚ):ℚ:=A-B/t
theorem riccati_mono {A B x l u:ℚ}(bn:0≤B)(lx:l≤x)(xu:x≤u)(e:0<l ∨ u<0):
 riccati A B l≤riccati A B x ∧ riccati A B x≤riccati A B u:=by
  have m{a b:ℚ}(h:a≤b)(hb:0<a ∨ b<0):riccati A B a≤riccati A B b:=by
    have g:1/b≤1/a:=hb.elim (fun p=>one_div_le_one_div_of_le p h) (fun p=>one_div_le_one_div_of_neg_of_le p h)
    simpa [riccati,div_eq_mul_inv] using sub_le_sub_left (mul_le_mul_of_nonneg_left g bn) A
  exact ⟨m lx (e.imp id (fun v=>xu.trans_lt v)),m xu (e.imp (fun v=>v.trans_le lx) id)⟩
end Wick
end

/-! ### LastLobeWave -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
namespace Wick
theorem gap_wave_lower (f v Q:ℝ→ℝ){a b w:ℝ}(ab:a<b)(wp:0<w)
    (fd:∀x,HasDerivAt f (v x) x)(vd:∀x,HasDerivAt v (-Q x*f x) x)
    (za:f a=0)(zb:f b=0)(fp:∀x∈Ioo a b,0<f x)(cap:∀x∈Icc a b,Q x≤w^2):
    π≤w*(b-a):=by
  by_contra! small
  let mid:=(a+b)/2
  let A:=fun x:ℝ=>w*(x-mid)
  let C:=fun x:ℝ=>Real.cos (A x)
  let B:=fun x:ℝ=> -w*Real.sin (A x)
  let W:=fun x:ℝ=>v x*C x-f x*B x
  let F:=fun x:ℝ=>f x/C x
  let D:=fun x:ℝ=>W x/(C x)^2
  have ad(x:ℝ):HasDerivAt A w x:=by simpa using (((hasDerivAt_id x).sub_const mid).const_mul w)
  have cd(x:ℝ):HasDerivAt C (B x) x:=by apply (ad x).cos.congr_deriv;dsimp [B];ring
  have bd(x:ℝ):HasDerivAt B (-(w^2)*C x) x:=by apply ((ad x).sin.const_mul (-w)).congr_deriv;dsimp [C];ring
  have cp(x:ℝ)(hx:x∈Icc a b):0<C x:=by
    apply Real.cos_pos_of_mem_Ioo
    dsimp [A,mid]
    constructor <;> nlinarith only [small,mul_le_mul_of_nonneg_left hx.1 wp.le,mul_le_mul_of_nonneg_left hx.2 wp.le]
  have wd(x:ℝ):HasDerivAt W ((w^2-Q x)*f x*C x) x:=by
    apply (((vd x).mul (cd x)).sub ((fd x).mul (bd x))).congr_deriv;ring
  have mon:MonotoneOn W (Icc a b):=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _=>(wd x).continuousAt.continuousWithinAt) (fun x _=>(wd x).hasDerivWithinAt)
    (fun x hx=>by
      have hh:x∈Ioo a b:=by simpa only [interior_Icc] using hx
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (cap x (mem_Icc_of_Ioo hh))) (fp x hh).le) (cp x (mem_Icc_of_Ioo hh)).le)
  have der(x:ℝ)(hx:x∈Icc a b):HasDerivAt F (D x) x:=by
    apply ((fd x).div (cd x) (cp x hx).ne').congr_deriv;dsimp [D,W] <;> ring
  have am:a< mid:=by dsimp [mid];linarith only [ab]
  have mb:mid<b:=by dsimp [mid];linarith only [ab]
  have fm:0<F mid:=div_pos (fp _ ⟨am,mb⟩) (cp _ ⟨am.le,mb.le⟩)
  have ea:F a=0:=by simp [F,za]
  have eb:F b=0:=by simp [F,zb]
  obtain ⟨u,hu,eu⟩:=exists_hasDerivAt_eq_slope F D am
    (fun x hx=>(der x ⟨hx.1,hx.2.trans mb.le⟩).continuousAt.continuousWithinAt)
    (fun x hx=>der x ⟨hx.1.le,(hx.2.trans mb).le⟩)
  obtain ⟨t,ht,et⟩:=exists_hasDerivAt_eq_slope F D mb
    (fun x hx=>(der x ⟨am.le.trans hx.1,hx.2⟩).continuousAt.continuousWithinAt)
    (fun x hx=>der x ⟨(am.trans hx.1).le,hx.2.le⟩)
  rw [ea,sub_zero] at eu;rw [eb,zero_sub] at et
  have du:0<D u:=by rw [eu];exact div_pos fm (sub_pos.mpr am)
  have dt:D t<0:=by rw [et];exact div_neg_of_neg_of_pos (neg_neg_of_pos fm) (sub_pos.mpr mb)
  have hu':0<W u:=by
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (C u)))) du
  have ht':W t<0:=by
    by_contra! hn
    exact (not_lt_of_ge (div_nonneg hn (sq_nonneg (C t)))) dt
  exact (not_lt_of_ge (mon ⟨hu.1.le,(hu.2.trans mb).le⟩ ⟨(am.trans ht.1).le,ht.2.le⟩ (hu.2.trans ht.1).le)) (ht'.trans hu')
theorem sturm_last_gap(m:ℕ):4*π^2*gLeft m≤(4*((m+2:ℕ):ℝ)+1-gLeft m)*(gRight m-gLeft m)^2:=by
  let k:=m+2
  let K:ℝ:=k
  let a:=beforeLast m
  let b:=lastRoot m
  let l:=gLeft m
  let r:=gRight m
  let w:=Real.sqrt (2*K+1/2-a^2/4)
  have ap:0<a:=(boundPair m).1
  have ab:a<b:=(boundPair m).2
  have aa:a^2=2*l:=by dsimp [a,l,gLeft];ring
  have bb:b^2=2*r:=by dsimp [b,r,gRight];ring
  have lo:l<4*K:=gammaRoot_lt_four k ⟨m,by dsimp [k];omega⟩
  have pq:0<2*K+1/2-a^2/4:=by linarith only [lo,aa]
  have wp:0<w:=Real.sqrt_pos.mpr pq
  have w2:w^2=2*K+1/2-a^2/4:=Real.sq_sqrt pq.le
  have ed:2*k-1+1=2*k:=by dsimp [k];omega
  have eq:((2*k-1:ℕ):ℝ)+1=2*K:=by have e:=congrArg (fun n:ℕ=>(n:ℝ)) ed;push_cast at e;exact e
  let f:=fun x=> -hermU (2*k) x
  let v:=fun x=> -hermV (2*k) x
  have fd(x:ℝ):HasDerivAt f (v x) x:=(hermUd _ _).neg
  have vd(x:ℝ):HasDerivAt v (-(q (2*k-1) x)*f x) x:=by
    have h:HasDerivAt (hermV (2*k)) (-(q (2*k-1) x)*hermU (2*k) x) x:=by simpa only [ed] using hermVd (2*k-1) x
    apply h.neg.congr_deriv;dsimp [f];ring
  have ea:(P0 (2*k)).eval a=0:=rootEval _
  have eb:(P0 (2*k)).eval b=0:=rootEval _
  have h:=gap_wave_lower f v (q (2*k-1)) ab wp fd vd (by simp [f,hermU,ea]) (by simp [f,hermU,eb])
    (fun x hx=>neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (negative_lobe hx)))
    (fun x hx=>by dsimp only [q];nlinarith only [eq,w2,pow_le_pow_left₀ ap.le hx.1 2])
  have u:=pow_le_pow_left₀ Real.pi_pos.le h 2
  have z:=mul_le_mul_of_nonneg_right u (sq_nonneg (b+a))
  have id:(w*(b-a))^2*(b+a)^2=w^2*(2*(r-l))^2:=by rw [show 2*(r-l)=(b-a)*(b+a) by nlinarith only [aa,bb]];ring
  rw [id,w2] at z
  have a4:(2*a)^2≤(b+a)^2:=pow_le_pow_left₀ (by positivity) (by linarith only [ab]) 2
  have lower:=mul_le_mul_of_nonneg_left a4 (sq_nonneg π)
  change 4*π^2*l≤(4*K+1-l)*(r-l)^2
  rw [aa] at z
  nlinarith only [z,lower,congrArg (fun t:ℝ=>2*π^2*t) aa]
end Wick
end

/-! ### TwentyOnly -/
section
section
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
theorem critical_log_sum(m:ℕ){d:ℝ}(hm:d∈Set.Ioo (gLeft m) (gRight m))
  (crit:(derivative (gammaPoly (m+2))).eval d=0):
  (∑i:Fin (m+1),(d-gammaRoot (m+2) i.castSucc)⁻¹)=(gRight m-d)⁻¹:=by
  let k:=m+2
  let a:=gLeft m
  let b:=gRight m
  let r:=gammaRoot k
  have dp:0<d:=(gLeft_pos m).trans hm.1
  have db:0<b-d:=sub_pos.mpr hm.2
  have da:0<d-a:=sub_pos.mpr hm.1
  have lb(i:Fin (m+1)):r i.castSucc≤a:=(gammaRoot_inc k).monotone (show i.castSucc≤(⟨m,by dsimp [k];omega⟩:Fin k) by change i.val≤ m;omega)
  have p:(gammaPoly k).eval d=∏ i:Fin k,(d-r i):=by simp [gammaPoly,r,Polynomial.eval_prod]
  have nz(i:Fin k):d-r i≠0:=by
    refine Fin.lastCases ?_ (fun l=>?_) i
    · change d-b≠0;exact (sub_neg.mpr hm.2).ne
    · exact (sub_pos.mpr ((lb l).trans_lt hm.1)).ne'
  have ne:(gammaPoly k).eval d≠0:=by rw [p];exact Finset.prod_ne_zero_iff.mpr (fun i _=>nz i)
  have e:=prodEval_first Finset.univ r d (fun i _=>nz i)
  change (derivative (gammaPoly k)).eval d=(gammaPoly k).eval d*∑ i:Fin k,(d-r i)⁻¹ at e
  rw [crit] at e
  have z:∑ i:Fin k,(d-r i)⁻¹=0:=(mul_eq_zero.mp e.symm).resolve_left ne
  rw [Fin.sum_univ_castSucc] at z
  change (∑ i:Fin (m+1),(d-r i.castSucc)⁻¹)+(d-b)⁻¹=0 at z
  have s:(∑ i:Fin (m+1),(d-r i.castSucc)⁻¹)=(b-d)⁻¹:=by
    rw [show d-b= -(b-d) by ring,inv_neg] at z;linarith
  exact s
theorem peak_width_one(m:ℕ){d:ℝ}(hm:d∈Ioo (gLeft m) (gRight m))(wide:4≤gRight m-gLeft m)
    (crit:(derivative (gammaPoly (m+2))).eval d=0):1≤gRight m-d:=by
  let k:=m+2
  let a:=gLeft m
  let b:=gRight m
  let r:=gammaRoot k
  let j:=Fin.last (m+1)
  have bp:0<b:=gRight_pos m
  have u:=gamma_residue k j
  let f:=fun i:Fin k=>(b-r i)⁻¹
  change 2*b*(∑i∈Finset.univ.erase j,f i)=b-1/2 at u
  have deleted:(∑i∈Finset.univ.erase j,f i)=∑i:Fin (m+1),f i.castSucc:=by
    have s:=Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
    have t:(∑i:Fin k,f i)=(∑i:Fin (m+1),f i.castSucc)+f j:=Fin.sum_univ_castSucc f
    linarith only [s,t]
  rw [deleted] at u
  have cap:(∑i:Fin (m+1),f i.castSucc)≤1/2:=by
    by_contra! e;nlinarith only [u,mul_lt_mul_of_pos_left e bp]
  have bR(i:Fin (m+1)):r i.castSucc≤a:=(gammaRoot_inc k).monotone (show i.castSucc≤(⟨m,by dsimp [k];omega⟩:Fin k) from Nat.le_of_lt_succ i.isLt)
  by_contra! near
  change b-d<1 at near
  change 4≤b-a at wide
  have sums:=critical_log_sum m hm crit
  have term(i:Fin (m+1)):(d-r i.castSucc)⁻¹≤(4/3)*f i.castSucc:=by
    have dp:0<d-r i.castSucc:=sub_pos.mpr ((bR i).trans_lt hm.1)
    have bq:0<b-r i.castSucc:=sub_pos.mpr ((bR i).trans_lt (hm.1.trans hm.2))
    dsimp only [f];rw [←one_div,←one_div,mul_one_div]
    apply (div_le_div_iff₀ dp bq).mpr
    linarith only [near,wide,bR i]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>term i)
  rw [←Finset.mul_sum] at z
  change (∑i:Fin (m+1),(d-r i.castSucc)⁻¹)=(b-d)⁻¹ at sums
  rw [sums] at z
  have hi:(b-d)⁻¹≤2/3:=by linarith only [z,cap]
  have v:(1:ℝ)<(b-d)⁻¹:=by rw [←one_div];apply (lt_div_iff₀ (sub_pos.mpr hm.2)).mpr;linarith only [near]
  linarith only [hi,v]
end Wick
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
end
end
section
open Real Finset
noncomputable section
end
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
end

/-! ### FiveOnly -/
section
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
theorem wEnergy_between(n:ℕ){x y:ℝ}(yp:0≤y)(yx:y≤x)(qe:0<q n x):
    wEnergy n y≤wEnergy n x:=by
  have qq(t:ℝ)(ht:t∈Icc y x):0<q n t:=by
    dsimp [q] at qe ⊢
    nlinarith only [qe,pow_le_pow_left₀ (yp.trans ht.1) ht.2 2]
  have der(t:ℝ)(ht:t∈Icc y x):HasDerivAt (wEnergy n) (t/2*(hermV (n+1) t)^2/(q n t)^2) t:=
    wEnergy_der n t (qq t ht)
  have mon:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y x)
    (fun t ht=>(der t ht).continuousAt.continuousWithinAt) (fun t ht=>(der t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht=>by have nn:0≤t:=yp.trans (interior_subset ht).1;positivity)
  exact mon ⟨le_rfl,yx⟩ ⟨yx,le_rfl⟩ yx
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
end
end
end

/-! ### MiddleAnalyticC -/
section
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
theorem local_sonin_ratio(k:ℕ)(hk:0< k){x y:ℝ}(yp:0≤ y)(yx:y≤ x)(cap:x^2≤8*(k:ℝ))
    (crit:(derivative (P0 (2*k))).eval x=0):
   |hermU (2*k) y|≤ Real.sqrt ((4*(k:ℝ)+1)/(4*(k:ℝ)+1-x^2/2))*|hermU (2*k) x|:=by
  let n:=2*k-1
  let K:ℝ:=k
  let T:=4*K+1
  let D:=T-x^2/2
  have en:n+1=2*k:=by dsimp [n];omega
  have eq(t:ℝ):q n t=2*K+1/2-t^2/4:=by dsimp [q,n,K];push_cast [Nat.cast_sub (by omega : 1≤2*k)];ring
  have dp:0< D:=by dsimp [D,T,K];linarith only [cap]
  have tp:0< T:=by dsimp [T,K];positivity
  have ex:q n x=D/2:=by rw [eq];dsimp [D,T];ring
  have qp:0< q n x:=by rw [ex];positivity
  have qy:0< q n y:=by rw [eq] at qp ⊢;nlinarith only [qp,pow_le_pow_left₀ yp yx 2]
  have mon:=wEnergy_between n yp yx qp
  dsimp only [wEnergy] at mon;rw [en] at mon
  have vv:hermV (2*k) x= -(x/2)*hermU (2*k) x:=by dsimp [hermV,hermU];rw [crit];ring
  have v:1+(x/2)^2/(q n x)=T/D:=by rw [ex];field_simp [dp.ne'];dsimp [T,D];ring
  have nn:0≤(hermV (2*k) y)^2/q n y:=div_nonneg (sq_nonneg _) qy.le
  change |hermU (2*k) y|≤ Real.sqrt (T/D)*|hermU (2*k) x|
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (div_nonneg tp.le dp.le),sq_abs,←v,add_mul,one_mul]
  rw [vv,show (-(x/2)*hermU (2*k) x)^2/(q n x)=(x/2)^2/(q n x)*(hermU (2*k) x)^2 by ring] at mon
  linarith only [mon,nn]
end Wick
end
section
open Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem unit_log_floor {x:ℝ}(xl:-(1/2:ℝ)≤ x)(xu:x≤1/2):
 x-x^2≤ Real.log (1+x):=by
 let F:=fun y:ℝ=> Real.log (1+y)-y+y^2
 let v:=fun y:ℝ=> y*(1+2*y)/(1+y)
 have d(y:ℝ)(hy:-(1/2:ℝ)≤ y):HasDerivAt F (v y) y:=by
   have yp:0<1+y:=by linarith only [hy]
   have w:HasDerivAt (fun x:ℝ=>1+x) 1 y:=by simpa using (hasDerivAt_id y).const_add 1
   apply (((w.log yp.ne').sub (hasDerivAt_id y)).add (hasDerivAt_pow 2 y)).congr_deriv
   dsimp [v];field_simp [yp.ne'] <;> ring
 have f0:F 0=0:=by simp [F]
 by_cases p:0≤ x
 · have a(y:ℝ)(hy:y∈Icc 0 x):0≤ v y:=div_nonneg (mul_nonneg hy.1 (by linarith only [hy.1])) (by linarith only [hy.1])
   have m:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
     (fun y hy=>(d y (by linarith only [hy.1])).continuousAt.continuousWithinAt)
     (fun y hy=>(d y (by linarith only [(interior_subset hy).1])).hasDerivWithinAt) (fun y hy=> a y (interior_subset hy))
   have h:=m (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
   rw [f0] at h;change 0≤ Real.log (1+x)-x+x^2 at h;linarith only [h]
 · have xn:=le_of_not_ge p
   have a(y:ℝ)(hy:y∈Icc x 0):v y≤0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy.2 (by linarith only [hy.1,xl])) (by linarith only [hy.1,xl])
   have m:=antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 0)
     (fun y hy=>(d y (xl.trans hy.1)).continuousAt.continuousWithinAt)
     (fun y hy=>(d y (xl.trans (interior_subset hy).1)).hasDerivWithinAt) (fun y hy=> a y (interior_subset hy))
   have h:=m (left_mem_Icc.mpr xn) (right_mem_Icc.mpr xn) xn
   rw [f0] at h;change 0≤ Real.log (1+x)-x+x^2 at h;linarith only [h]
theorem geometric_peak_shelf {k:ℕ}[NeZero k](r:Fin k→ℝ){d t:ℝ}(dp:0< d)
 (nz:∀i,d-r i≠0)(s1:(∑i,(d-r i)⁻¹)=0)(s2:(∑i,(d-r i)⁻¹^2)=(k:ℝ)/d)
 (small:4*t^2*(k:ℝ)≤ d):
 ampP r d*(1-t^2/d)≤ ampP r (d+t):=by
  let z:=fun i=> t*(d-r i)⁻¹
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have sum1:(∑i,z i)=0:=by dsimp only [z];rw [←Finset.mul_sum,s1,mul_zero]
  have sum2:(∑i,(z i)^2)=t^2*(k:ℝ)/d:=by
    dsimp only [z];simp_rw [mul_pow];rw [←Finset.mul_sum,s2];ring
  have sq(i:Fin k):(z i)^2≤1/4:=by
    have v:=Finset.single_le_sum (s:=Finset.univ) (fun j _=> sq_nonneg (z j)) (Finset.mem_univ i)
    rw [sum2] at v
    apply v.trans ((div_le_iff₀ dp).mpr (by linarith only [small]))
  have bd(i:Fin k):-(1/2:ℝ)≤ z i ∧ z i≤1/2:=by
    have u:|z i|≤1/2:=(sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs];linarith only [sq i])
    exact abs_le.mp u
  have pos(i:Fin k):0<1+z i:=by linarith only [(bd i).1]
  have pr(i:Fin k):Real.exp (z i-(z i)^2)≤1+z i:=by
    rw [←Real.exp_log (pos i)]
    exact Real.exp_le_exp.mpr (unit_log_floor (bd i).1 (bd i).2)
  have cp:=Finset.prod_le_prod (s:=Finset.univ) (fun i _=>(Real.exp_pos _).le) (fun i _=> pr i)
  rw [←Real.exp_sum,Finset.sum_sub_distrib,sum1,zero_sub,sum2] at cp
  have leg(i:Fin k):|d+t-r i|=|d-r i| *(1+z i):=by
    rw [show d+t-r i=(d-r i)*(1+z i) by dsimp [z];field_simp [nz i] <;> ring,abs_mul,abs_of_pos (pos i)]
  have ak(y:ℝ):(ampP r y)^k=∏i,|y-r i|:=by
    rw [ampP,Fintype.card_fin,Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _=> abs_nonneg _)) (NeZero.ne k)]
  have lb:ampP r d*Real.exp (-(t^2/d))≤ ampP r (d+t):=by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (amp_nonneg _ _) (Real.exp_pos _).le) (amp_nonneg _ _) (NeZero.ne k)).mp
    rw [mul_pow,ak,ak,←Real.exp_nat_mul]
    simp_rw [leg];rw [Finset.prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _=> abs_nonneg _))
    convert cp using 2 <;> ring
  have tang:=Real.add_one_le_exp (-(t^2/d))
  apply le_trans _ lb;exact mul_le_mul_of_nonneg_left (by linarith only [tang]) (amp_nonneg _ _)
end Wick
end
section
open Finset
end
open Real Set Filter Topology Polynomial
noncomputable section
namespace Wick
theorem bracket_peak(P:ℝ[X]){a b w:ℝ}(ab:a< b)(wc:w∈Icc a b)(wn:P.eval w<0)
 (left:P.derivative.eval a<0)(right:0< P.derivative.eval b):
 ∃d∈Ioo a b,P.derivative.eval d=0 ∧ P.eval d<0 ∧ |P.eval w|≤|P.eval d|:=by
 obtain ⟨d,dc,md⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) P.continuous.continuousOn
 have wd:P.eval d≤P.eval w:=md wc
 have dn:P.eval d<0:=wd.trans_lt wn
 have ad:a< d:=by
   by_contra! v
   have e:d=a:=(le_antisymm dc.1 v).symm
   subst d
   have v:b-a∈posTangentConeAt (Icc a b) a:=sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc ab.le ▸ Subset.rfl)
   have z:=md.localize.hasFDerivWithinAt_nonneg (P.hasDerivAt a).hasDerivWithinAt v
   change 0≤(b-a)*P.derivative.eval a at z
   exact (not_le_of_gt (mul_neg_of_pos_of_neg (sub_pos.mpr ab) left)) z
 have db:d< b:=by
   by_contra! v
   have e:d=b:=le_antisymm dc.2 v
   subst d
   have v:a-b∈posTangentConeAt (Icc a b) b:=sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc ab.le])
   have z:=md.localize.hasFDerivWithinAt_nonneg (P.hasDerivAt b).hasDerivWithinAt v
   change 0≤(a-b)*P.derivative.eval b at z
   exact (not_le_of_gt (mul_neg_of_neg_of_pos (sub_neg.mpr ab) right)) z
 exact ⟨d,⟨ad,db⟩,(md.isLocalMin (Icc_mem_nhds ad db)).hasDerivAt_eq_zero (P.hasDerivAt d),dn,by simpa only [abs_of_neg wn,abs_of_neg dn,neg_le_neg_iff] using wd⟩
end Wick
end
end
end
end
end

/-! ### HighBoxesAndAmp -/
section
open Set Polynomial
noncomputable section
section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem gamma_local_relative(k:ℕ)(hk:0< k){h d:ℝ}(hp:0≤ h)(hd:h≤ d)(db:d≤4*(k:ℝ))
    (cr:(derivative (gammaPoly k)).eval d=0):
    |gammaP k h|≤ Real.sqrt (((4*(k:ℝ)+1)/(4*(k:ℝ)+1-d)))*|gammaP k d| *Real.exp ((h-d)/2):=by
  let x:=Real.sqrt (2*d)
  let y:=Real.sqrt (2*h)
  have xx:x^2=2*d:=Real.sq_sqrt (mul_nonneg (by norm_num) (hp.trans hd))
  have yy:y^2=2*h:=Real.sq_sqrt (by positivity)
  let v:ℝ[X]:=C (1/2:ℝ)*X^2
  have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
  have ve:v.eval x=d:=by simp [v,xx]
  have eq:P0 (2*k)=C ((2:ℝ)^k)*(gammaPoly k).comp v:=gamma_poly_id k
  have crit:(derivative (P0 (2*k))).eval x=0:=by rw [eq,derivative_C_mul,derivative_comp,vn,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_comp,ve,cr];simp
  have p:=local_sonin_ratio k hk (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by norm_num))) (by change x^2≤_;linarith only [xx,db]) crit
  have form(z t:ℝ)(zt:z^2=2*t):|hermU (2*k) z|=Real.exp (-t/2)*((2:ℝ)^k)*|gammaP k t|:=by
    have gg:=gammaProd k z
    rw [zt,show 2*t/2=t by ring] at gg
    have sp:0<(2:ℝ)^k:=pow_pos (by norm_num) _
    have q:|(P0 (2*k)).eval z|=(2:ℝ)^k*|gammaP k t|:=by
      change _ = (2:ℝ)^k * |∏ i:Fin k,(t-gammaRoot k i)|
      rw [←gg,abs_div,abs_of_pos sp];field_simp
    rw [hermU,abs_mul,abs_of_pos (Real.exp_pos _),q,zt,show -(2*t)/4= -t/2 by ring];ring
  change |hermU (2*k) y|≤_*|hermU (2*k) x| at p
  rw [form _ _ yy,form _ _ xx,xx,show 2*d/2=d by ring] at p
  have ord:Real.exp (-h/2)*|gammaP k h|≤ Real.sqrt (((4*(k:ℝ)+1)/(4*(k:ℝ)+1-d)))*|gammaP k d| *Real.exp (-d/2):=by
    apply le_of_mul_le_mul_left (a:=(2:ℝ)^k) _ (pow_pos (by norm_num) _)
    linarith only [p]
  have u:=mul_le_mul_of_nonneg_right ord (Real.exp_pos (h/2)).le
  have e1:Real.exp (-h/2)*Real.exp (h/2)=1:=by rw [←Real.exp_add,show -h/2+h/2=0 by ring,Real.exp_zero]
  have e2:Real.exp (-d/2)*Real.exp (h/2)=Real.exp ((h-d)/2):=by rw [←Real.exp_add];congr 1;ring
  calc _=Real.exp (-h/2)*|gammaP k h| *Real.exp (h/2):=by rw [mul_right_comm,e1,one_mul]
       _≤_:=u
       _=_:=by rw [mul_assoc, e2]
theorem amp_local_relative(k:ℕ)(hk:0< k){h d:ℝ}(hp:0≤ h)(hd:h≤ d)(db:d≤4*(k:ℝ))
    (cr:(derivative (gammaPoly k)).eval d=0):
    ampP (gammaRoot k) h≤ ampP (gammaRoot k) d*
      Real.exp ((h-d+Real.log (((4*(k:ℝ)+1)/(4*(k:ℝ)+1-d))))/(2*(k:ℝ))):=by
  let K:ℝ:=k
  let q:=(4*K+1)/(4*K+1-d)
  have qp:0< q:=by dsimp [q,K];exact div_pos (by positivity) (by linarith only [db])
  have w:=Real.rpow_le_rpow (abs_nonneg _) (gamma_local_relative k hk hp hd db cr) (show 0≤(k:ℝ)⁻¹ by positivity)
  have eq(t:ℝ):ampP (gammaRoot k) t=|gammaP k t|^((k:ℝ)⁻¹):=by simpa only [pow_one,Nat.cast_one,one_div] using shell_amp_power k 1 t
  rw [eq,eq];apply w.trans_eq
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _),←Real.exp_mul,Real.rpow_def_of_pos (Real.sqrt_pos.mpr qp),Real.log_sqrt qp.le]
  rw [mul_right_comm,←Real.exp_add,mul_comm];congr 1
  dsimp [q,K];congr 1 <;> ring
theorem critical_gap_sums(k:ℕ){d:ℝ}(dp:0< d)(root:(gammaPoly k).eval d≠0)
 (critical:(derivative (gammaPoly k)).eval d=0):
 (∀i,d-gammaRoot k i≠0) ∧ (∑i,(d-gammaRoot k i)⁻¹)=0 ∧ (∑i,(d-gammaRoot k i)⁻¹^2)=(k:ℝ)/d:=by
 have nz(i:Fin k):d-gammaRoot k i≠0:=by
   intro z;apply root
   simp only [gammaPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
   exact Finset.prod_eq_zero (Finset.mem_univ i) z
 have one:=prodEval_first Finset.univ (gammaRoot k) d (fun i _=> nz i)
 change (derivative (gammaPoly k)).eval d=(gammaPoly k).eval d*_ at one
 rw [critical] at one
 have s1: (∑i,(d-gammaRoot k i)⁻¹)=0:=(mul_eq_zero.mp one.symm).resolve_left root
 have two:=prodEval_second Finset.univ (gammaRoot k) d (fun i _=> nz i)
 change (derivative (derivative (gammaPoly k))).eval d=(gammaPoly k).eval d*((∑i,(d-gammaRoot k i)⁻¹)^2-∑i,(d-gammaRoot k i)⁻¹^2) at two
 rw [s1,zero_pow (by decide),zero_sub] at two
 have ode:=gamma_ode_eval k dp.le
 rw [critical,two,mul_zero,add_zero] at ode
 refine ⟨nz,s1,(eq_div_iff dp.ne').mpr ?_⟩
 apply mul_left_cancel₀ root
 linear_combination -ode
theorem critical_shelf(k:ℕ)[NeZero k]{d u:ℝ}(dp:0< d)(root:(gammaPoly k).eval d≠0)(critical:(derivative (gammaPoly k)).eval d=0)
 (small:4*u^2*(k:ℝ)≤ d):ampP (gammaRoot k) d*(1-u^2/d)≤ ampP (gammaRoot k) (d+u):=by
 obtain ⟨nz,s1,s2⟩:=critical_gap_sums k dp root critical
 exact geometric_peak_shelf (gammaRoot k) dp nz s1 s2 small
end Wick
end
end
end
end

/-! ### FiniteShelfReady -/
section
namespace Wick
open Set Real
end Wick
section
open Set Real Finset MeasureTheory Polynomial
noncomputable section
namespace Wick
theorem shelf_lobe_lower(m:ℕ){d d₀ d₁ w A L:ℝ}
 (dp:0<d₀)(dl:d₀≤d)(du:d≤d₁)(wn:0≤w)(wnA:0≤A)(ln:0≤L)
 (left:gLeft m≤d-w)(right:d≤gRight m)(small:4*w^2*((m+2:ℕ):ℝ)≤d₀)
 (wSquare:w^2≤d₀)(crit:(derivative (gammaPoly (m+2))).eval d=0)(nz:(gammaPoly (m+2)).eval d≠0)
 (amp:A≤ampP (gammaRoot (m+2)) d):
 w/(((m+2:ℕ):ℝ)*Real.sqrt (π*d₁))*Real.exp (A*(1-w^2/d₀)*L-d₁)≤((m+2:ℕ):ℝ)⁻¹*lobeExp m L:=by
  let k:=m+2;let K:ℝ:=k
  let F:=fun x:ℝ=>gammaPDF x*Real.exp (L*ampP (gammaRoot k) x)
  have kp:0<K:=by dsimp [K,k];positivity
  have dx:0<d:=dp.trans_le dl
  have base:0≤1-w^2/d₀:=sub_nonneg.mpr ((div_le_one dp).mpr wSquare)
  have u:0<d-w:=(gLeft_pos m).trans_le left
  have wpos:0<Real.sqrt (π*d):=Real.sqrt_pos.mpr (mul_pos Real.pi_pos dx)
  have sden:Real.sqrt (π*d)≤Real.sqrt (π*d₁):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left du Real.pi_pos.le)
  have sl(x:ℝ)(hs:x∈Ioc (d-w) d):A*(1-w^2/d₀)≤ampP (gammaRoot k) x:=by
    let t:=x-d
    have tw:t^2≤w^2:=by
      rw [←sq_abs t];apply (sq_le_sq₀ (abs_nonneg t) wn).mpr;apply abs_le.mpr;dsimp [t];constructor <;> linarith only [hs.1,hs.2,wn]
    have r:=critical_shelf k dx nz crit ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tw (by norm_num:0≤(4:ℝ))) kp.le).trans (small.trans dl))
    have ra:t^2/d≤w^2/d₀:= (div_le_div_of_nonneg_right tw dx.le).trans (div_le_div_of_nonneg_left (sq_nonneg w) dp dl)
    have h:=mul_le_mul amp (sub_le_sub_left ra 1) base (amp_nonneg _ _)
    rw [show d+t=x by dsimp [t];ring] at r;exact h.trans r
  let W:=w/(K*Real.sqrt (π*d₁))*Real.exp (-d₁)
  have wb:W≤(d-(d-w))/K*(Real.exp (-d)/Real.sqrt (π*d)):=by
    have q:=div_le_div_of_nonneg_left (Real.exp_pos (-d₁)).le wpos sden
    have e:=div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg du)) wpos.le
    have z:=mul_le_mul_of_nonneg_left (q.trans e) (div_nonneg wn kp.le)
    calc W=w/K*(Real.exp (-d₁)/Real.sqrt (π*d₁)):=by dsimp only [W];ring
         _≤w/K*(Real.exp (-d)/Real.sqrt (π*d)):=z
         _=_:=by rw [show d-(d-w)=w by ring]
  have p:=price_axis_lower (gammaRoot k) u (by linarith only [wn]:d-w≤d) ln sl wb
  have fi:IntegrableOn F (Ioc (gLeft m) (gRight m)):=int_gamma_cont ((continuous_const.mul (ampP_cont _)).rexp) (gLeft_pos _).le
  have si:=positive_subinterval F fi (fun x=> mul_nonneg (gamma_nonneg x) (Real.exp_pos _).le) left right
  have z:=p.trans (mul_le_mul_of_nonneg_left si (inv_nonneg.mpr kp.le))
  change _≤K⁻¹*∫x:ℝ in Ioc (gLeft m) (gRight m),F x
  apply le_trans _ z
  change (w/(K*Real.sqrt (π*d₁)))*Real.exp (A*(1-w^2/d₀)*L-d₁)≤W*Real.exp (A*(1-w^2/d₀)*L)
  apply le_of_eq;dsimp only [W];rw [sub_eq_add_neg,Real.exp_add];ring
end Wick
end
end
end

/-! ### PriceCommonOK -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
namespace Wick
theorem common_collar_price{k:ℕ}[NeZero k](k4:4≤k)(r:Fin k→ℝ){L c v a B Z:ℝ}
 (lp:0≤L)(c2:2*(k:ℝ)≤c)(cv:c≤v)(va:v≤a)(width:(k:ℝ)≤a-c)(bk:(k:ℝ)≤B)
 (zc:B-c≤Z)(za:B*Real.exp ((a-c)/(2*(k:ℝ)))-a≤Z)
 (env:∀x∈Icc v a,L*ampP r x≤B*Real.exp ((x-c)/(2*(k:ℝ))))
 (two:∀x∈Ioo v a,above r x=2):
 -(32/Real.sqrt k*Real.exp Z+2*Real.exp (-c))≤
   modeBlock r modeAngle L v a-modeBlock r (fun j=> modeAngle (positiveArm j)) L v a:=by
 let K:ℝ:=k
 let S:=Real.sqrt K
 let E:=Real.exp Z
 let s:=Ioc v a
 have kp:1≤K:=by dsimp [K];exact_mod_cast (show 1≤k by omega)
 have sk:0<S:=Real.sqrt_pos.mpr (zero_lt_one.trans_le kp)
 have v0:0≤v:=by linarith only [cv,c2,kp]
 have vv:1≤v:=by linarith only [cv,c2,kp]
 have expdom(x:ℝ)(hx:x∈s):gammaPDF x*(2*Real.exp (L*ampP r x*Real.cos (π/k)))≤E/S*twoCollar c a x:=by
   have cx:=cv.trans hx.1.le
   have kx:=c2.trans cx
   have ds:2*S≤Real.sqrt (π*x):=by
     have px:0≤x:=v0.trans hx.1.le
     apply (Real.le_sqrt (by positivity) (mul_nonneg Real.pi_pos.le px)).mpr
     dsimp only [S];rw [mul_pow,Real.sq_sqrt (zero_le_one.trans kp)]
     calc (2:ℝ)^2*K≤3*(2*K):=by linarith only [kp]
          _≤π*(2*K):=mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
          _≤π*x:=mul_le_mul_of_nonneg_left kx Real.pi_pos.le
   have prod:=mul_le_mul_of_nonneg_left (Real.cos_le_one (π/k)) (mul_nonneg lp (amp_nonneg r x))
   have ex:=env x ⟨hx.1.le,hx.2⟩
   have lo:Real.exp (L*ampP r x*Real.cos (π/k)-x)≤Real.exp (B*Real.exp ((x-c)/(2*K))-x):=by
     apply Real.exp_le_exp.mpr;linarith only [prod,ex]
   have co:=exp_profile_collar (zero_lt_one.trans_le kp) bk width cx hx.2 zc za
   have p:=lo.trans co
   have d:=div_le_div₀ ((Real.exp_pos _).le.trans p) p (mul_pos (by norm_num:0<(2:ℝ)) sk) ds
   change Real.exp (-x)/Real.sqrt (π*x)*(2*Real.exp (L*ampP r x*Real.cos (π/k)))≤_
   calc _=2*(Real.exp (L*ampP r x*Real.cos (π/k)-x)/Real.sqrt (π*x)):=by rw [sub_eq_add_neg,Real.exp_add];ring
        _≤2*(E*twoCollar c a x/(2*S)):=mul_le_mul_of_nonneg_left d (by norm_num)
        _=_:=by ring
 let F:=fun x:ℝ=>gammaPDF x*(2*Real.exp (L*ampP r x*Real.cos (π/k))+2)
 have cont:Continuous (fun x:ℝ=>2*Real.exp (L*ampP r x*Real.cos (π/k))+2):=by
   have t : Continuous (fun x:ℝ=>L*ampP r x*Real.cos (π/k)) := (continuous_const.mul (ampP_cont r)).mul continuous_const
   exact (t.rexp.const_mul 2).add continuous_const
 have it:IntegrableOn F s:=int_gamma_cont cont v0
 have cc:Continuous (twoCollar c a):=by unfold twoCollar;fun_prop
 have ii:IntegrableOn (twoCollar c a) (Ioc c a):=cc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
 have sub:s⊆Ioc c a:=Ioc_subset_Ioc cv le_rfl
 have itc:IntegrableOn (fun x:ℝ=>E/S*twoCollar c a x) s:=(ii.mono_set sub).const_mul _
 have ig:IntegrableOn gammaPDF s:=gamma_int.mono_set (fun x hx=>lt_of_le_of_lt v0 hx.1)
 have itg:IntegrableOn (fun x:ℝ=>2*gammaPDF x) s:=ig.const_mul _
 have point:∀ᵐ x:ℝ ∂volume.restrict s,F x≤E/S*twoCollar c a x+2*gammaPDF x:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
   dsimp only [F];rw [mul_add,mul_comm (gammaPDF x) 2];exact add_le_add (expdom x hx) le_rfl
 have iB:=integral_mono_ae it (itc.add itg) point
 simp only [Pi.add_apply] at iB
 rw [integral_add itc itg,integral_const_mul,integral_const_mul] at iB
 have nonneg:∀x:ℝ,0≤twoCollar c a x:=by intro x;unfold twoCollar;positivity
 have shell:∫x in s,twoCollar c a x≤32:=(setIntegral_mono_set ii (ae_of_all _ nonneg) sub.eventuallyLE).trans (collar_integral c a (cv.trans va))
 have pay:=mul_le_mul_of_nonneg_left shell (div_nonneg (show 0≤E from (Real.exp_pos Z).le) sk.le)
 have massb:∫x in s,gammaPDF x≤Real.exp (-c):=(mass_interval_cap (b:=a) vv).trans (Real.exp_le_exp.mpr (neg_le_neg cv))
 have e:=second_overlap k4 r v0 lp two
 change -(∫x in s,F x)≤_ at e
 apply le_trans _ e
 apply neg_le_neg
 calc _≤_:=iB
      _≤E/S*32+2*Real.exp (-c):=add_le_add pay (mul_le_mul_of_nonneg_left massb (by norm_num))
      _=_:=by dsimp only [E,S,K];ring
end Wick
end

/-! ### AnchoredAxis -/
section
open Real Set Finset
noncomputable section
namespace Wick
theorem exp_max_cost(x y:ℝ):Real.exp (max x y) ≤ Real.exp x+Real.exp y:=by
 rcases le_total x y with h|h
 · rw [max_eq_right h];exact le_add_of_nonneg_left (Real.exp_pos _).le
 · rw [max_eq_left h];exact le_add_of_nonneg_right (Real.exp_pos _).le
theorem middle_axis_price(m:ℕ){L B BV BA v₀ a₀:ℝ}
 (hk:5 ≤ m+3)(hl:1 ≤ L)
 (wide:3*((m+3:ℕ):ℝ) ≤ hcut (m+3) (m+1))
 (vlo:v₀ ≤ hcut (m+3) (m+1))(alo:a₀ ≤ gLeft (m+1))(kb:((m+3:ℕ):ℝ) ≤ B)
 (vprice:B*Real.exp ((hcut (m+3) (m+1)-2*((m+3:ℕ):ℝ))/(2*((m+3:ℕ):ℝ))) ≤ BV)
 (aprice:B*Real.exp ((gLeft (m+1)-2*((m+3:ℕ):ℝ))/(2*((m+3:ℕ):ℝ))) ≤ BA)
 (env:∀x∈Icc (2*((m+3:ℕ):ℝ)) (gLeft (m+1)),ampP (gammaRoot (m+3)) x ≤ B*Real.exp ((x-2*((m+3:ℕ):ℝ))/(2*((m+3:ℕ):ℝ)))):
 let k:=m+3;let K:ℝ:=k;let r:=gammaRoot k;let c:=2*K;let S:=Real.sqrt K;let T:=Real.exp (L*B-c);
 -(96*(1+1/S)/K*(T+Real.exp (L*BV-v₀)) + 32/(K*S)*(T+Real.exp (L*BA-a₀)) + Real.exp (-c)) ≤
 K⁻¹*(modeBlock r modeAngle L (hcut k (m+1)) (gLeft (m+1))-modeBlock r (fun j=> modeAngle (positiveArm j)) L c (gLeft (m+1))):=by
 let k:=m+3;let K:ℝ:=k;let c:=2*K;let v:=hcut k (m+1);let a:=gLeft (m+1);let r:=gammaRoot k;let S:=Real.sqrt K
 let T:=Real.exp (L*B-c);let E:=Real.exp (L*BV-v₀);let F:=Real.exp (L*BA-a₀)
 let Zv:=max (L*B-c) (L*BV-v₀);let Za:=max (L*B-c) (L*BA-a₀)
 have kp:2 ≤ K:=by dsimp [K,k];exact_mod_cast (show 2 ≤ m+3 by omega)
 have kn:0 < K:=by linarith only [kp]
 have ks:0 < S:=Real.sqrt_pos.mpr kn
 have cv:c ≤ v:=by change 3*K ≤ v at wide;dsimp only [c];linarith only [kn,wide]
 have va:v ≤ a:=lower_cut m
 have wc:K ≤ v-c:=by change 3*K ≤ v at wide;dsimp only [c];linarith only [wide]
 have wa:K ≤ a-c:=by linarith only [wc,va]
 have lp:0 ≤ L:=zero_le_one.trans hl
 have bk:K ≤ L*B:=kb.trans (le_mul_of_one_le_left (kn.le.trans kb) hl)
 have z'v:L*B*Real.exp ((v-c)/(2*K))-v ≤ Zv:=by
   apply le_trans _ (le_max_right _ _)
   rw [mul_assoc];exact sub_le_sub (mul_le_mul_of_nonneg_left vprice lp) vlo
 have z'a:L*B*Real.exp ((a-c)/(2*K))-a ≤ Za:=by
   apply le_trans _ (le_max_right _ _)
   rw [mul_assoc];exact sub_le_sub (mul_le_mul_of_nonneg_left aprice lp) alo
 have e(x:ℝ)(hx:x∈Icc c a):L*ampP r x ≤ L*B*Real.exp ((x-c)/(2*K)):=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (env x hx) lp
 have h₁:=angular_collar_gap r lp (a:=c) (b:=v) le_rfl wc bk (le_max_left _ _) z'v (fun x hx=>e x ⟨hx.1,hx.2.trans va⟩)
 have h₂:=common_collar_price (k:=k) (by dsimp [k];omega) r lp (c:=c) (v:=v) (a:=a) le_rfl cv va wa bk (le_max_left _ _) z'a (fun x hx=>e x ⟨cv.trans hx.1,hx.2⟩) (fun x hx=>two_count_generic m hx)
 have d₁:modeBlock r (fun j=> modeAngle (positiveArm j)) L c v ≤ 96*(1+S)/S*(T+E):=(le_abs_self _).trans (h₁.trans (mul_le_mul_of_nonneg_left (exp_max_cost _ _) (by positivity)))
 have d₂:-(32/S*(T+F)+2*Real.exp (-c)) ≤ _:=le_trans (neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left (exp_max_cost _ _) (by positivity:0 ≤ 32/S)) le_rfl)) h₂
 have split:=modeBlock_split r (fun j=> modeAngle (positiveArm j)) L (a:=c) (b:=v) (c:=a) (by dsimp [c];positivity) cv va
 have d:-(96*(1+S)/S*(T+E)+32/S*(T+F)+2*Real.exp (-c)) ≤
   modeBlock r modeAngle L v a - modeBlock r (fun j=> modeAngle (positiveArm j)) L c a:=by linarith only [d₁,d₂,split]
 have q:=mul_le_mul_of_nonneg_left d (inv_nonneg.mpr kn.le)
 change -(96*(1+1/S)/K*(T+E)+32/(K*S)*(T+F)+Real.exp (-c)) ≤ _
 apply le_trans _ q
 have mass0:2/K*Real.exp (-c) ≤ Real.exp (-c):=by
   apply (mul_le_mul_of_nonneg_right ((div_le_one kn).mpr kp) (Real.exp_pos _).le).trans_eq;ring
 have id:K⁻¹*(-(96*(1+S)/S*(T+E)+32/S*(T+F)+2*Real.exp (-c)))=-(96*(1+1/S)/K*(T+E)+32/(K*S)*(T+F)+2/K*Real.exp (-c)):=by field_simp [kn.ne',ks.ne']  <;> ring
 rw [id];linarith only [mass0]
end Wick
open Set Real Polynomial
noncomputable section
namespace Wick
theorem anchored_sonin(k:ℕ)(hk:0<k){c d d₀ d₁ A B H:ℝ}
 (dl:d₀≤d)(du:d≤d₁)(d4:d₁≤4*(k:ℝ))(peak:ampP (gammaRoot k) d≤A)
 (hlog:Real.log (((4*(k:ℝ)+1)/(4*(k:ℝ)+1-d₁)))≤H)
 (anchor:A*Real.exp ((c-d₀+H)/(2*(k:ℝ)))≤B)
 (crit:(derivative (gammaPoly k)).eval d=0){x:ℝ}(xp:0≤x)(xe:x≤d):
 ampP (gammaRoot k) x≤B*Real.exp ((x-c)/(2*(k:ℝ))):=by
 let K:ℝ:=k
 have kp:0<K:=Nat.cast_pos.mpr hk
 have bound:=amp_local_relative k hk xp xe (du.trans d4) crit
 have low:0<4*K+1-d₁:=by linarith only [d4]
 have hi:0<4*K+1-d:=by linarith only [dl,du,low]
 have an:0≤A:=(amp_nonneg _ _).trans peak
 have log':Real.log ((4*K+1)/(4*K+1-d))≤H:=by
   apply le_trans _ hlog
   apply Real.log_le_log (div_pos (by positivity) hi)
   exact div_le_div_of_nonneg_left (by positivity) low (by linarith only [du])
 have ex:Real.exp ((x-d+Real.log ((4*K+1)/(4*K+1-d)))/(2*K))≤Real.exp ((x-d₀+H)/(2*K)):=by
   apply Real.exp_le_exp.mpr;apply div_le_div_of_nonneg_right _ (by positivity);linarith only [log',dl]
 have scale:Real.exp ((x-d₀+H)/(2*K))=Real.exp ((c-d₀+H)/(2*K))*Real.exp ((x-c)/(2*K)):=by rw [←Real.exp_add];congr 1;ring
 apply bound.trans
 calc _≤A*Real.exp ((x-d₀+H)/(2*K)):=mul_le_mul peak ex (Real.exp_pos _).le an
      _=A*Real.exp ((c-d₀+H)/(2*K))*Real.exp ((x-c)/(2*K)):=by rw [scale,mul_assoc]
      _≤_:=mul_le_mul_of_nonneg_right anchor (Real.exp_pos _).le
end Wick
end
end
end

/-! ### EnergyAnchor -/
noncomputable section
open Real Set Finset Polynomial
namespace Wick
def energyShelf(k:ℕ)(d:ℝ):ℝ:=(k:ℝ)*Real.exp ((d-2*(k:ℝ)-Real.log (4*(k:ℝ)+1))/(2*(k:ℝ)))
theorem energy_peak_floor(k:ℕ)(kp:0 <  k){d:ℝ}
 (amp:((k:ℝ)/Real.exp 1)^k*Real.exp (d/2) ≤ Real.sqrt (1+4*(k:ℝ))*|gammaP k d|):
 energyShelf k d ≤ ampP (gammaRoot k) d:=by
 let K:ℝ:=k;let Q:=Real.log (4*K+1)/2
 have pos:0 < K:=Nat.cast_pos.mpr kp
 have sq:Real.exp Q=Real.sqrt (1+4*K):=by
   apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
   rw [Real.sq_sqrt (by positivity),←Real.exp_nat_mul,show ((2:ℕ):ℝ)*Q=Real.log (4*K+1) by dsimp [Q];norm_num;ring,Real.exp_log (by positivity)];ring
 have aa:(ampP (gammaRoot k) d)^k=|gammaP k d|:=by dsimp only [ampP];rw [←Finset.abs_prod,Fintype.card_fin,Real.rpow_inv_natCast_pow (abs_nonneg _) kp.ne'];rfl
 have ee:energyShelf k d=K/Real.exp 1*Real.exp ((d/2-Q)/K):=by
   unfold energyShelf;change K*Real.exp _=_
   rw [show (d-2*K-Real.log (4*K+1))/(2*K)=(d/2-Q)/K-1 by dsimp only [Q];field_simp [pos.ne']  <;>ring,Real.exp_sub];ring
 apply (pow_le_pow_iff_left₀ (show 0 ≤ energyShelf k d by unfold energyShelf;positivity) (amp_nonneg _ _) kp.ne').mp
 rw [ee,mul_pow,←Real.exp_nat_mul,show (k:ℝ)*((d/2-Q)/K)=d/2-Q by change K*_=d/2-Q;field_simp [pos.ne'],Real.exp_sub,aa,←mul_div_assoc]
 apply (div_le_iff₀ (Real.exp_pos _)).mpr
 rw [sq,mul_comm (|gammaP k d|)];exact amp
theorem energyShelf_mono(k:ℕ)(kp:0 < k):Monotone (energyShelf k):=by
 intro a b h;unfold energyShelf;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply Real.exp_le_exp.mpr;apply div_le_div_of_nonneg_right _ (by positivity);linarith only [h]
theorem real_energy_peak(m:ℕ):∃d∈Ioo (gLeft m) (gRight m),(derivative (gammaPoly (m+2))).eval d=0 ∧ energyShelf (m+2) d ≤ ampP (gammaRoot (m+2)) d:=by
 obtain ⟨d,hm,cr,lo⟩:=critical_peak_scale m
 exact ⟨d,hm,cr,energy_peak_floor (m+2) (by omega) lo⟩
theorem energy_cut_cancel(k:ℕ)(kp:0 < k){d₀ d₁:ℝ}(d4:d₁ ≤ 4*(k:ℝ)):
 energyShelf k d₀*Real.exp ((2*(k:ℝ)-d₀+Real.log ((4*(k:ℝ)+1)/(4*(k:ℝ)+1-d₁)))/(2*(k:ℝ))) ≤ (k:ℝ):=by
 let K:ℝ:=k
 have p:0 < K:=Nat.cast_pos.mpr kp
 have low:1 ≤ 4*K+1-d₁:=by linarith only [d4]
 have den:0 < 4*K+1-d₁:=zero_lt_one.trans_le low
 have up:0 < 4*K+1:=by positivity
 have tt:=Real.log_div up.ne' den.ne'
 unfold energyShelf;change K*Real.exp _*Real.exp _ ≤ K
 rw [mul_assoc,←Real.exp_add,tt]
 apply le_trans _ (mul_one K).le
 apply mul_le_mul_of_nonneg_left _ p.le
 apply Real.exp_le_one_iff.mpr
 have l:=Real.log_nonneg low
 have id:(d₀-2*K-Real.log (4*K+1))/(2*K)+(2*K-d₀+(Real.log (4*K+1)-Real.log (4*K+1-d₁)))/(2*K)= -Real.log (4*K+1-d₁)/(2*K):=by ring
 rw [id];exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l) (by positivity)
end Wick
end

/-! ### TailCertified -/
section
open Real Set Finset Polynomial
noncomputable section
namespace Wick
theorem third_above_cut(m:ℕ)(hk:512  ≤  m+3):2*((m+3:ℕ):ℝ) < hcut (m+3) (m+1):=by
 let K:ℝ:=((m+3:ℕ):ℝ)
 have p:512 ≤ K:=by dsimp only [K];exact_mod_cast hk
 have kn:0 < K:=by linarith only [p]
 have five:(catalan 5:ℝ)=42:=by norm_num [show catalan 5=42 by decide +kernel]
 apply third_edge_lower m 5 (by omega) (by positivity)
 rw [five];norm_num only [Nat.cast_ofNat];change K*(2*K)^5+2*(4*K)^5 < K*(K-5)^5*42
 have h:0 ≤ K-512:=by linarith only [p]
 have n:(K-5)^5≥((99/100:ℝ)*K)^5:=pow_le_pow_left₀ (by positivity) (by linarith only [p]) 5
 have pn:=mul_le_mul_of_nonneg_left n kn.le
 have f:=mul_le_mul_of_nonneg_right p (pow_nonneg kn.le 5)
 nlinarith only [pn,f,pow_pos kn 6]
theorem coarse_last_gap(m:ℕ){T:ℝ}(large:10 ≤ T)(cube:((m+2:ℕ):ℝ)=T^3):
 (15/4:ℝ)*T ≤ gRight m-gLeft m:=by
 let K:ℝ:=((m+2:ℕ):ℝ);let a:=gLeft m;let b:=gRight m
 have tp:0 < T:=by linarith only [large]
 have kp:0 < K:=by dsimp [K];positivity
 have edge:4*K-7*T ≤ b:=seven_last_root m T (by linarith only [large]) cube
 have ab:a < b:=(gammaRoot_inc (m+2)) (show (⟨m,by omega⟩:Fin (m+2)) < Fin.last (m+1) by change m < m+1;omega)
 have sq:=pow_le_pow_left₀ (by norm_num:0 ≤ (10:ℝ)) large 2
 have rel:100*T ≤ K:=by change K=T^3 at cube;nlinarith only [mul_le_mul_of_nonneg_right sq tp.le,cube]
 have pi2:197/20 ≤ π^2:=by
   have z:3139/1000 ≤ π:=by linarith only [Real.pi_gt_d4]
   nlinarith only [pow_le_pow_left₀ (by norm_num:0 ≤ (3139/1000:ℝ)) z 2]
 by_contra! small
 change b-a < 15/4*T at small
 have up:4*K+1-a ≤ 217/20*T:=by linarith only [edge,small,large]
 have low:389/100*K ≤ a:=by linarith only [edge,small,rel,kp]
 have radial:=sturm_last_gap m
 change 4*π^2*a ≤ (4*K+1-a)*(b-a)^2 at radial
 have upper:=(mul_le_mul_of_nonneg_right up (sq_nonneg (b-a))).trans
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ab.le) small.le 2) (show 0 ≤ 217/20*T by positivity))
 have lower:=mul_le_mul pi2 low (by positivity:0 ≤ 389/100*K) (sq_nonneg π)
 change K=T^3 at cube
 nlinarith only [radial,upper,lower,cube,kp]
theorem coarse_peak_box(m:ℕ){T:ℝ}(large:10 ≤ T)(cube:((m+2:ℕ):ℝ)=T^3):
 ∃d∈Ioo (gLeft m) (gRight m),(derivative (gammaPoly (m+2))).eval d=0 ∧
 gRight m-4 ≤ d ∧ d ≤ gRight m-1 ∧ energyShelf (m+2) (gRight m-4) ≤ ampP (gammaRoot (m+2)) d:=by
 obtain ⟨d,hm,cr,amp⟩:=real_energy_peak m
 have wide:=coarse_last_gap m large cube
 have ub:=peak_width_one m hm (by linarith only [wide,large]) cr
 have space:=(gamma_crit_spacing m hm cr).1
 have root:gRight m < 4*((m:ℝ)+2):=by
   have eb:((m+2:ℕ):ℝ)=(m:ℝ)+2:=by push_cast <;>rfl
   rw [←eb];exact gammaRoot_lt_four (m+2) (Fin.last (m+1))
 have dl:gRight m-4 ≤ d:=by
   by_contra! bad
   have f:=mul_le_mul_of_nonneg_right (show 4 ≤ gRight m-d by linarith only [bad]) (show 0 ≤ (m:ℝ)+1 by positivity)
   nlinarith only [f,space,root,bad]
 exact ⟨d,hm,cr,dl,by linarith only [ub],(energyShelf_mono (m+2) (by omega) dl).trans amp⟩
end Wick
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem folded_subgap{k:ℕ}[NeZero k](r:Fin k→ℝ){L a b w B Z:ℝ}
 (lp:0≤L)(a2:2*(k:ℝ)≤a)(ab:a≤b)(bw:b≤w)(width:(k:ℝ)≤w-a)(bk:(k:ℝ)≤B)
 (zc:B-a≤Z)(zd:B*Real.exp ((w-a)/(2*(k:ℝ)))-w≤Z)
 (env:∀x∈Icc a b,L*ampP r x≤B*Real.exp ((x-a)/(2*(k:ℝ)))):
 |modeBlock r (fun j=> modeAngle (positiveArm j)) L a b|≤96*(1+Real.sqrt k)/Real.sqrt k*Real.exp Z:=by
  let K:ℝ:=k
  let U:=6*(1+Real.sqrt K)
  let D:=2*Real.sqrt K
  let E:=Real.exp Z
  let s:=Ioc a b
  let f:=fun (j:Fin k) (x:ℝ)=>(gammaPDF x:ℂ)*mode r (modeAngle (positiveArm j)) L x
  have kp:0<K:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have a0:0≤a:=by linarith only [a2,kp]
  have sk:0<Real.sqrt K:=Real.sqrt_pos.mpr kp
  have dp:0<D:=mul_pos (by norm_num) sk
  have up:0≤U:=by dsimp only [U];positivity
  have hb(j:Fin k):IntegrableOn (f j) s:=massMode_int r _ _ measurableSet_Ioc (Set.Ioc_subset_Ioc a0 le_rfl)
  have cc:Continuous (twoCollar a w):=by unfold twoCollar;fun_prop
  have big:IntegrableOn (twoCollar a w) (Ioc a w):=cc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have sub:s⊆Ioc a w:=Ioc_subset_Ioc le_rfl bw
  have cap:IntegrableOn (twoCollar a w) s:=big.mono_set sub
  have it:IntegrableOn (fun x:ℝ=>U*E/D*twoCollar a w x) s:=cap.const_mul _
  have dom(x:ℝ)(hx:x∈s):‖∑j:Fin k,f j x‖≤U*E/D*twoCollar a w x:=by
    let T:=B*Real.exp ((x-a)/(2*K))
    have xm:2*K≤x:=a2.trans hx.1.le
    have px:0<x:=(show 0<2*K by positivity).trans_le xm
    have ds:D≤Real.sqrt (π*x):=by
      apply (Real.le_sqrt dp.le (mul_nonneg Real.pi_pos.le px.le)).mpr
      dsimp only [D];rw [mul_pow,Real.sq_sqrt kp.le]
      calc (2:ℝ)^2*K ≤ 3*(2*K) := by linarith only [kp]
           _ ≤ π*(2*K) := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
           _ ≤ π*x := mul_le_mul_of_nonneg_left xm Real.pi_pos.le
    have bkT:K≤T:=bk.trans (le_mul_of_one_le_right (kp.le.trans bk) (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hx.1.le) (by positivity))))
    have cnt:above r x≤k:=by unfold above;exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have aa:=angular_mode_sum (above r x) cnt (mul_nonneg lp (amp_nonneg r x)) (env x ⟨hx.1.le,hx.2⟩) bkT
    have hh(j:Fin k):‖f j x‖=gammaPDF x*Real.exp (L*ampP r x*Real.cos (modeAngle (positiveArm j)+(above r x:ℝ)*π/k)):=by
      dsimp only [f];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _),mode_norm]
    have est:‖∑j:Fin k,f j x‖≤gammaPDF x*(U*Real.exp T):=by
      apply (norm_sum_le _ _).trans; simp_rw [hh]
      rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left aa (gamma_nonneg _)
    have e:=exp_profile_collar kp bk width hx.1.le (hx.2.trans bw) zc zd
    have ne:Real.exp (T-x)/Real.sqrt (π*x)≤E*twoCollar a w x/D:=div_le_div₀ ((Real.exp_pos _).le.trans e) e dp ds
    apply est.trans
    change Real.exp (-x)/Real.sqrt (π*x)*(U*Real.exp T)≤_
    calc _=U*(Real.exp (T-x)/Real.sqrt (π*x)):=by rw [sub_eq_add_neg,Real.exp_add];ring
         _≤U*(E*twoCollar a w x/D):=mul_le_mul_of_nonneg_left ne up
         _=_:=by ring
  have n:=norm_integral_le_of_norm_le (f:=fun x:ℝ=>∑j:Fin k,f j x) it (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact dom x hx)
  have nz(x:ℝ):0≤twoCollar a w x:=by unfold twoCollar;positivity
  have z:∫x in s,twoCollar a w x≤32:=(setIntegral_mono_set big (ae_of_all _ nz) sub.eventuallyLE).trans (collar_integral a w (ab.trans bw))
  rw [integral_const_mul] at n
  have u:=mul_le_mul_of_nonneg_left z (div_nonneg (mul_nonneg up (show 0≤E from (Real.exp_pos Z).le)) dp.le)
  unfold modeBlock
  simp_rw [massMode_as_integral]
  change |(∑j:Fin k,∫x in s,f j x).re|≤_
  rw [←integral_finsetSum Finset.univ (fun j _=>hb j)]
  apply (Complex.abs_re_le_norm _).trans (n.trans (u.trans_eq _))
  dsimp only [U,E,D,K];ring
end Wick
open Real Set Finset
noncomputable section
namespace Wick
theorem exp_neg_quadratic{x:ℝ}(xp:0 ≤ x):Real.exp (-x) ≤ 1-x+x^2/2:=by
 have e:=Real.sum_le_exp_of_nonneg xp 3
 norm_num [Finset.sum_range_succ,Nat.factorial] at e
 have pos:0 ≤ 1-x+x^2/2:=by nlinarith only [sq_nonneg (x-1)]
 have q:=mul_le_mul_of_nonneg_right e pos
 rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
 nlinarith only [q,sq_nonneg (x^2)]
theorem coarse_log_traces{K T:ℝ}(t:10 ≤ T)(cube:K=T^3):
 8 ≤ Real.log (4*K+1) ∧ Real.log (4*K+1) ≤ 42/5+3/10*(T-10) ∧
 0 ≤ Real.log (5*Real.sqrt K) ∧ Real.log (5*Real.sqrt K) ≤ 51/10+3/20*(T-10):=by
 have tp:0 < T:=by linarith only [t]
 have kb:1000 ≤ K:=by rw [cube];exact_mod_cast (show (10:ℝ)^3 ≤ T^3 from pow_le_pow_left₀ (by norm_num) t 3)
 have kp:0 < K:=by linarith only [kb]
 have r10:Real.log 10 ≤ 231/100:=by
   have e:=Real.sum_le_exp_of_nonneg (show 0 ≤ (231/100:ℝ) by norm_num) 12
   norm_num [Finset.sum_range_succ,Nat.factorial] at e
   exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [e])
 have r5:Real.log 5 ≤ 81/50:=by
   have e:=Real.sum_le_exp_of_nonneg (show 0 ≤ (81/50:ℝ) by norm_num) 10
   norm_num [Finset.sum_range_succ,Nat.factorial] at e
   exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [e])
 have r4:Real.log (401/100) ≤ 7/5:=by
   have e:=Real.sum_le_exp_of_nonneg (show 0 ≤ (7/5:ℝ) by norm_num) 10
   norm_num [Finset.sum_range_succ,Nat.factorial] at e
   exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [e])
 have tang:=Real.log_le_sub_one_of_pos (div_pos tp (by norm_num:0 < (10:ℝ)))
 rw [Real.log_div tp.ne' (by norm_num:(10:ℝ)≠0)] at tang
 have lK:Real.log K=3*Real.log T:=by rw [cube,Real.log_pow];norm_num
 have x:Real.log (4*K+1) ≤ Real.log (401/100*K):=Real.log_le_log (by positivity) (by linarith only [kb])
 rw [Real.log_mul (by norm_num) kp.ne'] at x
 have ea:Real.exp 1 ≤ 11/4:=by linarith only [Real.exp_one_lt_d9]
 have z:Real.exp 8 ≤ 4*K+1:=by
   have q:=pow_le_pow_left₀ (Real.exp_pos 1).le ea 8
   rw [←Real.exp_nat_mul] at q
   norm_num at q;linarith only [q,kb]
 have sq:1 ≤ Real.sqrt K:=(Real.one_le_sqrt).mpr (by linarith only [kb])
 have pos:0 ≤ Real.log (5*Real.sqrt K):=Real.log_nonneg (by linarith only [sq])
 refine ⟨(Real.le_log_iff_exp_le (by positivity)).mpr z,?_,pos,?_⟩
 · linarith only [x,tang,lK,r4,r10]
 · rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr kp).ne',Real.log_sqrt kp.le]
   linarith only [r5,tang,lK,r10]
theorem outer_exponent_six {K T b l q:ℝ}(t:10 ≤ T)(cube:K=T^3)
 (blo:4*K-7*T ≤ b)(bhi:b ≤ 4*K)(ll:8 ≤ l)(lu:l ≤ 42/5+3/10*(T-10))
 (qn:0 ≤ q)(qu:q ≤ 51/10+3/20*(T-10)):
 let G:ℝ:=15/4*T
 (b+q)*Real.exp (-(G-4-l)/(2*K))-(b-G) ≤ -6:=by
 let G:ℝ:=15/4*T;let J:=G-4-l
 have tp:0 < T:=by linarith only [t]
 have kp:0 < K:=cube.symm ▸ pow_pos tp _
 have s:=pow_le_pow_left₀ (by norm_num:0 ≤ (10:ℝ)) t 2
 have rel:100*T ≤ K:=by nlinarith only [mul_le_mul_of_nonneg_right s tp.le,cube]
 have b0:0 ≤ b:=by linarith only [blo,rel,t]
 have bq:0 ≤ b+q:=add_nonneg b0 qn
 have max5:b+q ≤ 5*K:=by linarith only [bhi,qu,rel,t]
 have jp:0 ≤ J:=by dsimp [G,J];linarith only [lu,t]
 have ju:J ≤ 15/4*T-12:=by dsimp [G,J];linarith only [ll]
 have corr₁:7*T*J/(2*K) ≤ 9/10:=by
   apply (div_le_iff₀ (by positivity)).mpr
   have z:=mul_le_mul_of_nonneg_left ju (show 0 ≤ 7*T by positivity)
   let x:=T-10
   have xx:0 ≤ x:=sub_nonneg.mpr t
   have nn:0 ≤ x^3:=pow_nonneg xx _
   dsimp only [x] at nn xx
   nlinarith only [z,nn,sq_nonneg (T-10),xx,cube]
 have corr₂:5*J^2/(8*K) ≤ 43/100:=by
   apply (div_le_iff₀ (by positivity)).mpr
   have sq:=pow_le_pow_left₀ jp ju 2
   have nn:0 ≤ (T-10)^3:=pow_nonneg (sub_nonneg.mpr t) 3
   nlinarith only [sq,nn,sq_nonneg (T-10),t,cube]
 have v:=exp_neg_quadratic (div_nonneg jp (show 0 ≤ 2*K by positivity))
 change (b+q)*Real.exp (-J/(2*K))-(b-G) ≤ -6
 rw [neg_div]
 have hb:4*K-7*T ≤ b+q:=by linarith only [blo,qn]
 have m:=mul_le_mul_of_nonneg_right hb (div_nonneg jp (show 0 ≤ 2*K by positivity))
 have a:=mul_le_mul_of_nonneg_right max5 (sq_nonneg (J/(2*K)))
 have exact1:(4*K-7*T)*(J/(2*K))=2*J-7*T*J/(2*K):=by field_simp [kp.ne']  <;>ring
 have exact2:5*K*(J/(2*K))^2/2=5*J^2/(8*K):=by field_simp [kp.ne']  <;>ring
 rw [exact1] at m
 have a':(b+q)*(J/(2*K))^2/2 ≤ 5*J^2/(8*K):=(div_le_div_of_nonneg_right a (by norm_num:0 ≤ (2:ℝ))).trans_eq exact2
 have p:=mul_le_mul_of_nonneg_left v bq
 dsimp only [G,J] at *
 nlinarith only [p,m,a',corr₁,corr₂,lu,qu,t]
end Wick
end
end
end
end

/-! ### AxisAndCash -/
section
open Real Set Finset
noncomputable section
namespace Wick
def qTarget(K:ℝ):ℝ:=Real.log (5*Real.sqrt K)
def airJ(k:ℕ)(b:ℝ):ℝ:=1-(3/4:ℝ)^2/(b-4)
def airP(k:ℕ)(b:ℝ):ℝ:=(b-1+qTarget k)/airJ k b
def airH(k:ℕ)(b:ℝ):ℝ:=airP k b/energyShelf k (b-4)
def airS(k:ℕ)(b T:ℝ):ℝ:=(k:ℝ)*Real.exp ((b-15/4*T-2*(k:ℝ))/(2*(k:ℝ)))
theorem coarse_cash_bounds(k:ℕ){T b:ℝ}(t:10  ≤  T)(cube:(k:ℝ)=T^3)
 (bl:4*(k:ℝ)-7*T ≤ b)(bu:b ≤ 4*(k:ℝ)):
 let K:ℝ:=k
 0 < airJ k b ∧ b-1 ≤ airP k b ∧ airP k b ≤ b+qTarget K ∧ 1 ≤ airH k b ∧ airH k b ≤ 8/5 ∧
 5/2*K ≤ airS k b T ∧ airS k b T*airH k b-(b-15/4*T) ≤ -6:=by
 let K:ℝ:=k;let q:=qTarget K;let l:=Real.log (4*K+1);let G:=15/4*T
 have tp:0 < T:=by linarith only [t]
 have kp:0 < K:=by change K=T^3 at cube;rw [cube];positivity
 have r100:100*T ≤ K:=by
   have p:=pow_le_pow_left₀ (by norm_num:0 ≤ (10:ℝ)) t 2
   change K=T^3 at cube;nlinarith only [cube,mul_le_mul_of_nonneg_right p tp.le]
 have kb:1000 ≤ K:=by linarith only [t,r100]
 have bl':4*K-7*T ≤ b:=bl
 have bu':b ≤ 4*K:=bu
 obtain ⟨l8,lu,q0,qu⟩:=coarse_log_traces t cube
 change 8 ≤ l at l8;change l ≤ _ at lu;change 0 ≤ q at q0;change q ≤ _ at qu
 have b3:7/2*K ≤ b:=by linarith only [r100,bl',t]
 have bp:0 < b-4:=by linarith only [b3,kb]
 have eps:(3/4:ℝ)^2/(b-4) < 1:=by apply (div_lt_one bp).mpr;linarith only [bp,b3,kb]
 have jf:0 < airJ k b:=sub_pos.mpr eps
 have ju:airJ k b ≤ 1:=sub_le_self _ (div_nonneg (sq_nonneg _) bp.le)
 have pn:0 ≤ b-1:=by linarith only [b3,kb]
 have low:b-1 ≤ airP k b:=by apply (le_div_iff₀ jf).mpr;apply (mul_le_mul_of_nonneg_left ju pn).trans;linarith only [q0]
 have ex:(b+q)*(3/4:ℝ)^2/(b-4) ≤ 1:=by
   apply (div_le_one bp).mpr
   linarith only [b3,kb,qu,t,r100]
 have up:airP k b ≤ b+q:=by
   apply (div_le_iff₀ jf).mpr
   change b-1+q ≤ (b+q)*(1-(3/4:ℝ)^2/(b-4))
   calc _ ≤ (b+q)-(b+q)*(3/4:ℝ)^2/(b-4):=by linarith only [ex]
        _=_:=by ring
 have A0:0 < energyShelf k (b-4):=by unfold energyShelf;positivity
 have Amax:energyShelf k (b-4) ≤ 3*K:=by
   change K*Real.exp ((b-4-2*K-l)/(2*K)) ≤ 3*K
   rw [mul_comm (3:ℝ) K]
   apply mul_le_mul_of_nonneg_left _ kp.le
   apply le_trans _ Real.exp_one_lt_three.le
   apply Real.exp_le_exp.mpr;apply (div_le_one (by positivity)).mpr;linarith only [bu',l8]
 have Amin:51/20*K ≤ energyShelf k (b-4):=by
   have z:19/20 ≤ (b-4-2*K-l)/(2*K):=by apply (le_div_iff₀ (by positivity)).mpr;linarith only [bl',lu,t,kb,r100]
   have ne:=Real.sum_le_exp_of_nonneg (show 0 ≤ (19/20:ℝ) by norm_num) 8
   norm_num [Finset.sum_range_succ,Nat.factorial] at ne
   have e:51/20 ≤ Real.exp ((b-4-2*K-l)/(2*K)):=(by linarith only [ne]:51/20 ≤ Real.exp (19/20)).trans (Real.exp_le_exp.mpr z)
   change 51/20*K ≤ K*Real.exp ((b-4-2*K-l)/(2*K))
   rw [mul_comm K];exact mul_le_mul_of_nonneg_right e kp.le
 have hf:1 ≤ airH k b:=by apply (one_le_div A0).mpr;linarith only [Amax,low,b3,kb]
 have hu:airH k b ≤ 8/5:=by apply (div_le_iff₀ A0).mpr;linarith only [up,bu',qu,r100,t,Amin]
 have SLow:5/2*K ≤ airS k b T:=by
   have z:47/50 ≤ (b-G-2*K)/(2*K):=by apply (le_div_iff₀ (by positivity)).mpr;dsimp only [G];linarith only [bl',r100,t]
   have ne:=Real.sum_le_exp_of_nonneg (show 0 ≤ (47/50:ℝ) by norm_num) 8
   norm_num [Finset.sum_range_succ,Nat.factorial] at ne
   have e:5/2 ≤ Real.exp ((b-G-2*K)/(2*K)):=(by linarith only [ne]:5/2 ≤ Real.exp (47/50)).trans (Real.exp_le_exp.mpr z)
   change 5/2*K ≤ K*_;rw [mul_comm K];exact mul_le_mul_of_nonneg_right e kp.le
 let J:=G-4-l
 have id:airS k b T*airH k b=airP k b*Real.exp (-J/(2*K)):=by
   unfold airS airH energyShelf
   change (K*Real.exp ((b-G-2*K)/(2*K)))*(airP k b/(K*Real.exp ((b-4-2*K-l)/(2*K))))=_
   have p:Real.exp (-J/(2*K))=Real.exp ((b-G-2*K)/(2*K))/Real.exp ((b-4-2*K-l)/(2*K)):=by rw [←Real.exp_sub];congr 1;dsimp only [J];ring
   rw [p];field_simp [kp.ne']  <;>ring
 have u:=outer_exponent_six t cube bl bu l8 lu q0 qu
 refine ⟨jf,low,up,hf,hu,SLow,?_⟩
 rw [id];exact (sub_le_sub_right (mul_le_mul_of_nonneg_right up (Real.exp_pos _).le) _).trans u
end Wick
open Real Set Finset
noncomputable section
namespace Wick
theorem one_axis_endpoint(m:ℕ){L Y w:ℝ}(hk:1024 ≤ m+3)(lp:1 ≤ L)(yp:1 ≤ Y)
 (aw:gLeft (m+1) ≤ w)
 (env:∀x∈Icc (2*((m+3:ℕ):ℝ)) (gLeft (m+1)),L*ampP (gammaRoot (m+3)) x ≤ Y*((m+3:ℕ):ℝ)*Real.exp ((x-2*((m+3:ℕ):ℝ))/(2*((m+3:ℕ):ℝ)))):
 let k:=m+3;let K:ℝ:=k;let r:=gammaRoot k;let C:=2*K;let S:=Real.sqrt K;
 let W:=(96+128/S)/K;let E:=Real.exp (Y*K-C)+Real.exp (Y*(K*Real.exp ((w-C)/(2*K)))-w);
 -(W*E+Real.exp (-C)) ≤ K⁻¹*(modeBlock r modeAngle L (hcut k (m+1)) (gLeft (m+1))-modeBlock r (fun j=> modeAngle (positiveArm j)) L C (gLeft (m+1))):=by
 let k:=m+3;let K:ℝ:=k;let r:=gammaRoot k;let C:=2*K;let S:=Real.sqrt K;let a:=gLeft (m+1);let v:=hcut k (m+1)
 let X:=Y*K-C;let U:=Y*(K*Real.exp ((w-C)/(2*K)))-w;let Z:=max X U
 let E:=Real.exp X+Real.exp U;let W:=(96+128/S)/K
 have kp:0 < K:=by dsimp [K,k];positivity
 have k2:2 ≤ K:=by dsimp only [K,k];exact_mod_cast (show 2 ≤ m+3 by omega)
 have sk:0 < S:=Real.sqrt_pos.mpr kp
 have ca:3*K ≤ a:=(second_upper_edge (m+1) hk).le
 have cv:C ≤ v:=(third_above_cut m (by omega)).le
 have va:v ≤ a:=lower_cut m
 have wide:K ≤ a-C:=by dsimp only [C];linarith only [ca]
 have ww:K ≤ w-C:=wide.trans (sub_le_sub_right aw _)
 have cw:C < w:=by linarith only [ww,kp]
 have bk:K ≤ Y*K:=le_mul_of_one_le_left kp.le yp
 have zo:Y*K*Real.exp ((w-C)/(2*K))-w ≤ Z:=by dsimp only [Z,U];rw [mul_assoc];exact le_max_right _ _
 have zc:Y*K-C ≤ Z:=le_max_left _ _
 have zA:Y*K*Real.exp ((a-C)/(2*K))-a ≤ Z:=by
   have q:=exp_profile_chord kp bk cw (cv.trans va) aw zc zo
   have n:=div_nonneg (mul_nonneg (sub_nonneg.mpr (cv.trans va)) (sub_nonneg.mpr aw)) (show 0 ≤ 8*K by positivity)
   linarith only [q,n]
 have left:=folded_subgap r (zero_le_one.trans lp) (a:=C) (b:=v) (w:=w) le_rfl cv (va.trans aw) ww bk zc zo (fun x hx=>env x ⟨hx.1,hx.2.trans va⟩)
 have right:=common_collar_price (k:=k) (by dsimp [k];omega) r (zero_le_one.trans lp) (c:=C) (v:=v) (a:=a)
   le_rfl cv va wide bk zc zA (fun x hx=>env x ⟨cv.trans hx.1,hx.2⟩) (fun x hx=>two_count_generic m hx)
 have e:Real.exp Z ≤ E:=exp_max_cost _ _
 have left':modeBlock r (fun j=> modeAngle (positiveArm j)) L C v ≤ 96*(1+S)/S*E:=(le_abs_self _).trans (left.trans (mul_le_mul_of_nonneg_left e (by positivity)))
 have right':-(32/S*E+2*Real.exp (-C)) ≤ _:=le_trans (neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left e (by positivity:0 ≤ 32/S)) le_rfl)) right
 have split:=modeBlock_split r (fun j=> modeAngle (positiveArm j)) L (a:=C) (b:=v) (c:=a) (by dsimp [C];positivity) cv va
 have z:-(96*(1+S)/S*E+32/S*E+2*Real.exp (-C)) ≤ modeBlock r modeAngle L v a-modeBlock r (fun j=> modeAngle (positiveArm j)) L C a:=by linarith only [left',right',split]
 have q:=mul_le_mul_of_nonneg_left z (inv_nonneg.mpr kp.le)
 have is:(2/K)*Real.exp (-C) ≤ Real.exp (-C):=by apply (mul_le_mul_of_nonneg_right ((div_le_one kp).mpr k2) (Real.exp_pos _).le).trans_eq;ring
 change -(W*E+Real.exp (-C)) ≤ _
 apply le_trans _ q
 have eq:K⁻¹*(-(96*(1+S)/S*E+32/S*E+2*Real.exp (-C)))= -(W*E+2/K*Real.exp (-C)):=by dsimp only [W];field_simp [sk.ne',kp.ne']  <;>ring
 rw [eq];linarith only [is]
end Wick
end
end
end

/-! ### ScaleClips -/
noncomputable section
open Real Set Finset Filter Topology
namespace Wick
theorem trap_subcell {F g dF:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g){a b s x U V:ℝ}
  (ap:0 < a)(ab:a < b)(as_:a ≤ s)(sx:s ≤ x)(xb:x ≤ b)(up:0 ≤ U)(vp:0 ≤ V)
  (l:g a ≤ U)(r:g b ≤ V)(der:∀t∈Icc s x,HasDerivAt F (dF t) t)(lo:∀t∈Icc s x,-g t ≤ dF t):
  F s-(b-a)*(U+V)/2 ≤ F x:=by
 let P:=fun y:ℝ=>((b-y)*U+(y-a)*V)/(b-a)
 have pn(y:ℝ)(hy:y∈Icc a b):0 ≤ P y:=div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) up) (mul_nonneg (sub_nonneg.mpr hy.1) vp)) (sub_pos.mpr ab).le
 have sa:s∈Icc a b:=⟨as_,sx.trans xb⟩
 have xa:x∈Icc a b:=⟨as_.trans sx,xb⟩
 have nonneg:0 ≤ (b-a)*(U+V)/2:=by positivity
 rcases eq_or_lt_of_le sx with h|sx
 · subst x;linarith only [nonneg]
 have part:=trap_recovery cv (ap.trans_le as_) sx (cap_chord cv ap ab sa l r) (cap_chord cv ap ab xa l r) der lo
 change F s-(x-s)*(P s+P x)/2 ≤ F x at part
 have sum:(b-a)*(U+V)/2=(s-a)*(U+P s)/2+(x-s)*(P s+P x)/2+(b-x)*(P x+V)/2:=by
   dsimp only [P];field_simp [(sub_pos.mpr ab).ne']  <;>ring
 have c:0 ≤ (s-a)*(U+P s):=mul_nonneg (sub_nonneg.mpr as_) (add_nonneg up (pn s sa))
 have d:0 ≤ (b-x)*(P x+V):=mul_nonneg (sub_nonneg.mpr xb) (add_nonneg (pn x xa) vp)
 linarith only [sum,part,c,d]
theorem trapezoid_subpath {F g dF:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g)(z v:ℕ→ℝ)(n:ℕ)
 (inc:StrictMono z)(zp:∀i,0 < z i)(vp:∀i,0 ≤ v i)
 (ep:∀i ≤ n,g (z i) ≤ v i){s x:ℝ}(zs:z 0 ≤ s)(sx:s ≤ x)(xn:x ≤ z n)
 (der:∀t∈Icc s x,HasDerivAt F (dF t) t)(lo:∀t∈Icc s x,-g t ≤ dF t):
 F s-∑i∈range n,trapArea z v i ≤ F x:=by
 have hn(i:ℕ):0 ≤ trapArea z v i:=div_nonneg (mul_nonneg (sub_nonneg.mpr (inc.monotone i.le_succ)) (add_nonneg (vp _) (vp _))) (by norm_num)
 induction n generalizing s x with
 | zero=>have q:s=x:=le_antisymm sx (xn.trans zs);simp [q]
 | succ n ih=>
   have up:=inc (Nat.lt_succ_self n)
   rw [sum_range_succ]
   by_cases h:x ≤ z n
   · have p:=ih (fun i hi=>ep i (Nat.le_succ_of_le hi)) zs sx h der lo;linarith only [p,hn n]
   · have xz:=le_of_not_ge h
     by_cases a:z n ≤ s
     · have p:=trap_subcell cv (zp n) up a sx xn (vp n) (vp (n+1)) (ep n n.le_succ) (ep _ le_rfl) der lo
       change F s-trapArea z v n ≤ F x at p
       have pre:0 ≤ ∑i∈range n,trapArea z v i:=Finset.sum_nonneg (fun i _=>hn i)
       linarith only [p,pre]
     · have sz:=le_of_not_ge a
       have p:=ih (fun i hi=>ep i (Nat.le_succ_of_le hi)) zs sz le_rfl (fun t ht=>der t ⟨ht.1,ht.2.trans xz⟩) (fun t ht=>lo t ⟨ht.1,ht.2.trans xz⟩)
       have q:=trap_subcell cv (zp n) up le_rfl xz xn (vp n) (vp (n+1)) (ep n n.le_succ) (ep _ le_rfl)
         (fun t ht=>der t ⟨sz.trans ht.1,ht.2⟩) (fun t ht=>lo t ⟨sz.trans ht.1,ht.2⟩)
       change F (z n)-trapArea z v n ≤ F x at q
       linarith only [p,q]
end Wick
end

/-! ### ScaledTransport -/
noncomputable section
open Real Set Finset Filter Topology
namespace Wick
theorem scaled_weight_der {f:ℝ→ℝ}{k:ℕ}(kp:0 < k){y l t:ℝ}(yp:0 < y)(lp:0 < l)
 (df:HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(t-1)-1)/((y/l)^k)^2) ((y/l)^k)):
 HasDerivAt (fun x:ℝ=>(f ((x/l)^k)-1)/x^k) (2*(k:ℝ)^2*(t-1)/y^(k+1)) y:=by
 let P:=fun w:ℝ=>(f (w^k)-1)/w^k
 have p:=weighted_euler_der kp (div_pos yp lp) df
 have mx:HasDerivAt (fun x:ℝ=>x/l) (1/l) y:=(hasDerivAt_id y).div_const l
 have h:=((p.comp y mx).div_const (l^k))
 apply (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x=>by
   change (f ((x/l)^k)-1)/x^k=((f ((x/l)^k)-1)/(x/l)^k)/l^k
   rw [div_pow];field_simp [lp.ne'] ))).congr_deriv
 rw [div_pow];field_simp [yp.ne',lp.ne']  <;>ring
theorem scaled_budget_super {f S V dV:ℝ→ℝ}{k:ℕ}{l H y D total:ℝ}
 (kp:0 < k)(one:1 ≤ l)(ly:l ≤ y)(yh:y ≤ H)(Dn:0 ≤ D)(start:1-D ≤ f 1)
 (der:∀x∈Icc l y,HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(S ((x/l)^k)-1)-1)/((x/l)^k)^2) ((x/l)^k))
 (vder:∀x∈Icc l y,HasDerivAt V (dV x) x)
 (cover:∀x∈Icc l y,0 ≤ H^k*(2*(k:ℝ)^2*(S ((x/l)^k)-1)/x^(k+1))+dV x)
 (vcap:V y-V l ≤ total)(budget:H^k*D+total < 1):
 0 < f ((y/l)^k):=by
 let F:=fun x:ℝ=>H^k*((f ((x/l)^k)-1)/x^k)+V x
 let d:=fun x:ℝ=>H^k*(2*(k:ℝ)^2*(S ((x/l)^k)-1)/x^(k+1))+dV x
 have lp:0 < l:=zero_lt_one.trans_le one
 have yp:=lp.trans_le ly
 have hp:=yp.trans_le yh
 have ed(x:ℝ)(hx:x∈Icc l y):HasDerivAt F (d x) x:=
   ((scaled_weight_der kp (lp.trans_le hx.1) lp (der x hx)).const_mul (H^k)).add (vder x hx)
 have mon:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l y)
   (fun x hx=>(ed x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(ed x (interior_subset hx)).hasDerivWithinAt)
   (fun x hx=>cover x (interior_subset hx))
 have z:=mon (left_mem_Icc.mpr ly) (right_mem_Icc.mpr ly) ly
 dsimp only [F] at z
 rw [div_self lp.ne',one_pow] at z
 have ll:1 ≤ l^k:=one_le_pow₀ one
 have p0:-D ≤ (f 1-1)/l^k:=by
   apply (le_div_iff₀ (pow_pos lp _)).mpr
   have q:=mul_le_mul_of_nonneg_left ll Dn
   linarith only [start,q]
 have lb:=mul_le_mul_of_nonneg_left p0 (pow_nonneg hp.le k)
 have g:-1 < H^k*((f ((y/l)^k)-1)/y^k):=by linarith only [z,lb,vcap,budget]
 by_contra! nonpos
 have rat:(f ((y/l)^k)-1)/y^k ≤ (-1:ℝ)/y^k:=div_le_div_of_nonneg_right (by linarith only [nonpos]) (pow_nonneg yp.le k)
 have px:=pow_le_pow_left₀ yp.le yh k
 have hi:=mul_le_mul_of_nonneg_left rat (pow_nonneg hp.le k)
 have atMost:H^k*((-1:ℝ)/y^k) ≤ -1:=by rw [←mul_div_assoc];apply (div_le_iff₀ (pow_pos yp k)).mpr;linarith only [px]
 linarith only [g,hi,atMost]
theorem ratio_weight_cap(k:ℕ){t H:ℝ}(lo:1 ≤ t)(hi:t ≤ H):
 H^k/t^(k+1) ≤ Real.exp ((k:ℝ)*(H-t)):=by
 have tp:0 < t:=zero_lt_one.trans_le lo
 have gap:0 ≤ H-t:=sub_nonneg.mpr hi
 have r:H/t ≤ 1+(H-t):=by apply (div_le_iff₀ tp).mpr;nlinarith only [mul_nonneg gap (sub_nonneg.mpr lo)]
 have b:=r.trans (by linarith only [Real.add_one_le_exp (H-t)]:1+(H-t) ≤ Real.exp (H-t))
 have p:=pow_le_pow_left₀ (div_nonneg (tp.le.trans hi) tp.le) b k
 rw [div_pow,←Real.exp_nat_mul] at p
 calc H^k/t^(k+1)=(H^k/t^k)/t:=by rw [pow_succ,div_div]
      _ ≤ H^k/t^k:=div_le_self (div_nonneg (pow_nonneg (tp.le.trans hi) _) (pow_nonneg tp.le _)) lo
      _ ≤ _:=p
theorem weighted_mode_endpoint(k:ℕ){t H s c:ℝ}(lo:1 ≤ t)(hi:t ≤ H):
 H^k/t^(k+1)*Real.exp (s*t-c) ≤ Real.exp (s*H-c)*Real.exp ((s-(k:ℝ))*(t-H)):=by
 have p:=mul_le_mul_of_nonneg_right (ratio_weight_cap k lo hi) (Real.exp_pos (s*t-c)).le
 apply p.trans_eq;rw [←Real.exp_add,←Real.exp_add];congr 1;ring
end Wick
end

/-! ### WeightedCosts -/
noncomputable section
open Real Set Finset
namespace Wick
def normLoss(K A W s w t:ℝ):ℝ:=A*(Real.exp (K*t-2*K)+Real.exp (s*t-w))+W*Real.exp ((19/16*K)*t-2*K)+3*Real.exp (-2*K)
theorem tiny_exp6:Real.exp (-6) ≤ 1/400:=by
 have p:=Real.sum_le_exp_of_nonneg (show 0 ≤ (6:ℝ) by norm_num) 17
 norm_num [Finset.sum_range_succ,Nat.factorial] at p
 rw [Real.exp_neg,←one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith only [p])
theorem hpow_half(k:ℕ){H:ℝ}(hn:0 ≤ H)(hu:H ≤ 8/5):H^k ≤ Real.exp ((k:ℝ)/2):=by
 have e:=Real.sum_le_exp_of_nonneg (show 0 ≤ (1/2:ℝ) by norm_num) 4
 norm_num [Finset.sum_range_succ,Nat.factorial] at e
 have v:=pow_le_pow_left₀ hn (hu.trans (by linarith only [e]:8/5 ≤ Real.exp (1/2))) k
 rwa [←Real.exp_nat_mul,show ((k:ℝ)*(1/2))=(k:ℝ)/2 by ring] at v
end Wick
end

/-! ### FundamentalCash -/
section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def airW(K:ℝ):ℝ:=(96+128/Real.sqrt K)/K
def airWing(K:ℝ):ℝ:=(3+2*Real.log K)/Real.sqrt K
def airEnd(b T:ℝ):ℝ:=b-15/4*T
def airAmp(k:ℕ)(b:ℝ):ℝ:=energyShelf k (b-4)*airJ k b
def airGain(k:ℕ)(b Y:ℝ):ℝ:=(3/4:ℝ)/((k:ℝ)*Real.sqrt (π*(b-1)))*Real.exp (airAmp k b*Y-(b-1))
def airLoss(k:ℕ)(b T Y:ℝ):ℝ:=
 let K:ℝ:=k
 airW K*(Real.exp (Y*K-2*K)+Real.exp (Y*airS k b T-airEnd b T))+
   airWing K*Real.exp ((19/16*Y-2)*K)+3*Real.exp (-2*K)
theorem amplitude_scaled_low(k:ℕ)(kp:0 < k){b d:ℝ}(dl:b-4 ≤ d)(du:d ≤ b-1)(bu:b ≤ 4*(k:ℝ))
 (amp:energyShelf k (b-4) ≤ ampP (gammaRoot k) d)(crit:(Polynomial.derivative (gammaPoly k)).eval d=0):
 let K:ℝ:=k;let r:=gammaRoot k;let A:=ampP r d;let l:=A/energyShelf k (b-4)
 1 ≤ l ∧ ∀x:ℝ,0 ≤ x→x ≤ d→ampP r x ≤ l*K*Real.exp ((x-2*K)/(2*K)):=by
 let K:ℝ:=k;let r:=gammaRoot k;let A:=ampP r d;let a:=energyShelf k (b-4);let l:=A/a
 have Kp:0 < K:=Nat.cast_pos.mpr kp
 have ap:0 < a:=mul_pos Kp (Real.exp_pos _)
 have ll:1 ≤ l:=(one_le_div ap).mpr amp
 have eq:l*a=A:=div_mul_cancel₀ _ ap.ne'
 have d4:b-1 ≤ 4*K:=by linarith only [bu]
 have cash:=energy_cut_cancel k kp (d₀:=b-4) d4
 have ab:=mul_le_mul_of_nonneg_left cash (zero_le_one.trans ll)
 change l*(a*Real.exp _) ≤ l*K at ab
 rw [←mul_assoc,eq] at ab
 exact ⟨ll,fun x xp xd=>anchored_sonin k kp dl du d4 le_rfl le_rfl ab crit xp xd⟩
end Wick
open Real Set Finset Filter Topology
noncomputable section
noncomputable section
namespace Wick
theorem air_to_normal(k:ℕ)(b T y:ℝ):airLoss k b T y=normLoss k (airW k) (airWing k) (airS k b T) (airEnd b T) y:=by
 dsimp only [airLoss,normLoss]
 rw [mul_comm y (k:ℝ),mul_comm y (airS k b T),show (19/16*y-2)*(k:ℝ)=(19/16*(k:ℝ))*y-2*(k:ℝ) by ring]
theorem change_exp{s a H Y w:ℝ}(sa:s ≤ a)(hy:H ≤ Y):
 Real.exp (s*Y-w) ≤ Real.exp (s*H-w)*Real.exp (a*(Y-H)):=by
 rw [←Real.exp_add];apply Real.exp_le_exp.mpr
 nlinarith only [mul_le_mul_of_nonneg_right sa (sub_nonneg.mpr hy)]
theorem normal_growth{K A W s w H Y ap:ℝ}(an:0 ≤ A)(wn:0 ≤ W)(pa:0 ≤ ap)(ka:K ≤ ap)(wa:19/16*K ≤ ap)(sa:s ≤ ap)(hy:H ≤ Y):
 normLoss K A W s w Y ≤ normLoss K A W s w H*Real.exp (ap*(Y-H)):=by
 let e:=Real.exp (ap*(Y-H))
 have a:=change_exp (w:=2*K) ka hy
 have b:=change_exp (w:=w) sa hy
 have c:=change_exp (w:=2*K) wa hy
 have d:Real.exp (-2*K) ≤ Real.exp (-2*K)*e:=le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg pa (sub_nonneg.mpr hy)))
 unfold normLoss
 change _ ≤ _*e
 have h:=mul_le_mul_of_nonneg_left (add_le_add a b) an
 have p:=mul_le_mul_of_nonneg_left c wn
 change A*(_+_) ≤ A*(_*e+_*e) at h
 change W*_ ≤ W*(_*e) at p
 nlinarith only [h,p,d]
theorem cash_at_threshold(k:ℕ){b T:ℝ}(tt:10 ≤ T)(cube:(k:ℝ)=T^3)(bl:4*(k:ℝ)-7*T ≤ b)(bu:b ≤ 4*(k:ℝ)):
 let K:ℝ:=k;let H:=airH k b;let ap:=airAmp k b
 0 < ap ∧ H*ap=b-1+qTarget K ∧ 1/K ≤ airGain k b H ∧ 19/16*K ≤ ap ∧ airS k b T ≤ ap:=by
 let K:ℝ:=k;let H:=airH k b;let ap:=airAmp k b
 have tp:0 < T:=by linarith only [tt]
 have kp:0 < K:=by change K=T^3 at cube;rw [cube];positivity
 have Kb:1000 ≤ K:=by change K=T^3 at cube;rw [cube];exact_mod_cast (pow_le_pow_left₀ (by norm_num:0 ≤ (10:ℝ)) tt 3)
 have r100:100*T ≤ K:=by
   have q:=pow_le_pow_left₀ (by norm_num:0 ≤ (10:ℝ)) tt 2;change K=T^3 at cube;nlinarith only [cube,mul_le_mul_of_nonneg_right q tp.le]
 have b3:7/2*K ≤ b:=by change 4*K-7*T ≤ b at bl;linarith only [bl,r100,tt]
 obtain ⟨jp,_,_,hl,hu,_,ex⟩:=coarse_cash_bounds k tt cube bl bu
 have epos:0 < energyShelf k (b-4):=mul_pos kp (Real.exp_pos _)
 have ap0:0 < ap:=mul_pos epos jp
 have prod:H*ap=b-1+qTarget K:=by dsimp only [H,ap,airAmp,airH,airP];field_simp [epos.ne',jp.ne'] <;>rfl
 have qn:=((coarse_log_traces tt cube).2.2.1)
 change 0 ≤ qTarget K at qn
 have dpos:0 < b-1:=by linarith only [b3,Kb]
 have sk:0 < Real.sqrt K:=Real.sqrt_pos.mpr kp
 have z:0 < Real.sqrt (π*(b-1)):=Real.sqrt_pos.mpr (mul_pos Real.pi_pos dpos)
 have cap:Real.sqrt (π*(b-1)) ≤ 15/4*Real.sqrt K:=by
   apply (Real.sqrt_le_iff).mpr;refine ⟨by positivity,?_⟩
   rw [mul_pow,Real.sq_sqrt kp.le]
   have pu:π ≤ 7/2:=by linarith only [Real.pi_lt_d4]
   have p:=mul_le_mul pu (show b-1 ≤ 4*K by linarith only [bu]) dpos.le (by norm_num:0 ≤ (7/2:ℝ))
   linarith only [p,kp]
 have g:1/K ≤ airGain k b H:=by
   unfold airGain;change 1/K ≤ (3/4:ℝ)/(K*Real.sqrt (π*(b-1)))*Real.exp (ap*H-(b-1))
   rw [mul_comm ap H,prod,show b-1+qTarget K-(b-1)=qTarget K by ring,qTarget,Real.exp_log (by positivity)]
   field_simp [kp.ne',z.ne']  <;> nlinarith only [cap]
 have hp:0 < H:=zero_lt_one.trans_le hl
 have wa:19/16*K ≤ ap:=by
   apply (le_of_mul_le_mul_left (a:=H) _ hp)
   have p:=mul_le_mul_of_nonneg_right hu (show 0 ≤ 19/16*K by positivity)
   nlinarith only [p,b3,Kb,prod,qn]
 have sa:airS k b T ≤ ap:=by apply le_of_mul_le_mul_left (a:=H) _ hp;nlinarith only [prod,ex,qn,tt]
 exact ⟨ap0,prod,g,wa,sa⟩
end Wick
end
end
end
end

/-! ### ThousandVerdict -/
noncomputable section
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
namespace Wick
theorem high_transport_air {f S:ℝ→ℝ}{K H x:ℝ}(kp:0< K)(hp:0< H)(hx:H≤ x)(first:0< f H)
 (dy:∀y,H≤ y→HasDerivAt (fun t=> f t/t) ((2*K*(S y-1)-1)/y^2) y)
 (high:∀y,H≤ y→1+1/(2*K)≤ S y):0< f x:=by
  have k20:0<2*K:=by positivity
  have sg(y:ℝ)(hy:y∈interior (Icc H x)):0≤(2*K*(S y-1)-1)/y^2:=by
    have h:=mul_le_mul_of_nonneg_left (high y (interior_subset hy).1) k20.le
    have id:2*K*(1+1/(2*K))=2*K+1:=by field_simp [k20.ne'] <;> ring
    rw [id] at h;apply div_nonneg _ (sq_nonneg _);linarith only [h]
  have m:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc H x)
    (fun y hy=>(dy y hy.1).continuousAt.continuousWithinAt)
    (fun y hy=>(dy y (interior_subset hy).1).hasDerivWithinAt) sg
  have z:=m (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  exact (div_pos_iff_of_pos_right (hp.trans_le hx)).mp ((div_pos first hp).trans_le z)
end Wick
end

/-! ### FiniteEndPrice -/
section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def fGain(K d0 d1 A Y:ℝ):ℝ:=(3/4:ℝ)/(K*Real.sqrt (π*d1))*Real.exp (Y*(A*(1-(3/4:ℝ)^2/d0))-d1)
def fLoss(K B V A v0 a0 Y:ℝ):ℝ:=
 96*(1+1/Real.sqrt K)/K*(Real.exp (Y*B-2*K)+Real.exp (Y*V-v0))+
 32/(K*Real.sqrt K)*(Real.exp (Y*B-2*K)+Real.exp (Y*A-a0))+
 airWing K*Real.exp ((19/16*Y-2)*K)+3*Real.exp (-2*K)
end Wick
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem clipped_low {f S g:ℝ→ℝ}(k n:ℕ)(z v:ℕ→ℝ){l y H D:ℝ}
 (kp:0<k)(inc:StrictMono z)(one:z 0=1)(last:z n=H)(ll:1 ≤ l)(ly:l ≤ y)(yh:y ≤ H)
 (vp:∀j,0 ≤ v j)(ep:∀j ≤ n,g (z j) ≤ v j)(convex:ConvexOn ℝ (Ioi 0) g)
 (der:∀t∈Icc l y,HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(S ((t/l)^k)-1)-1)/((t/l)^k)^2) ((t/l)^k))
 (cover:∀t∈Icc l y,-g t ≤ H^k*(2*(k:ℝ)^2*(S ((t/l)^k)-1)/t^(k+1)))
 (dn:0 ≤ D)(start:1-D ≤ f 1)(small:H^k*D+∑i∈range n,trapArea z v i<1):0<f ((y/l)^k):=by
 let F:=fun t:ℝ=>H^k*((f ((t/l)^k)-1)/t^k)
 let dF:=fun t:ℝ=>H^k*(2*(k:ℝ)^2*(S ((t/l)^k)-1)/t^(k+1))
 have lp:=zero_lt_one.trans_le ll;have yp:=lp.trans_le ly;have hp:=yp.trans_le yh
 have zd(i:ℕ):0<z i:=by have q:=inc.monotone (Nat.zero_le i);rw [one] at q;exact zero_lt_one.trans_le q
 have fd(t:ℝ)(ht:t∈Icc l y):HasDerivAt F (dF t) t:=
   (scaled_weight_der kp (lp.trans_le ht.1) lp (der t ht)).const_mul _
 have lim:=trapezoid_subpath convex z v n inc zd vp ep (one ▸ ll) ly (last ▸ yh) fd cover
 have sl:-D ≤ (f 1-1)/l^k:=by
   apply (le_div_iff₀ (pow_pos lp k)).mpr
   have powl:=one_le_pow₀ ll (n:=k)
   linarith only [start,mul_le_mul_of_nonneg_left powl dn]
 have fs:-H^k*D ≤ F l:=by
   dsimp only [F];rw [div_self lp.ne',one_pow]
   have q:=mul_le_mul_of_nonneg_left sl (pow_nonneg hp.le k)
   linarith only [q]
 have lc:-1<F y:=by linarith only [small,fs,lim]
 by_contra! no
 have p:=div_le_div_of_nonneg_right (show f ((y/l)^k)-1 ≤ (-1:ℝ) by linarith only [no]) (pow_nonneg yp.le k)
 have e:=mul_le_mul_of_nonneg_left p (pow_nonneg hp.le k)
 have br:H^k*((-1:ℝ)/y^k) ≤  -1:=by
   rw [←mul_div_assoc];apply (div_le_iff₀ (pow_pos yp k)).mpr
   linarith only [pow_le_pow_left₀ yp.le yh k]
 exact (not_le_of_gt lc) (e.trans br)
def weightedMode(k:ℕ)(H w s c t:ℝ):ℝ:=2*(k:ℝ)^2*H^k*w*Real.exp (s*t-c)/t^(k+1)
theorem weightedMode_convex(k:ℕ){H w:ℝ}(hp:0 ≤ H)(wp:0 ≤ w)(s c:ℝ):
 ConvexOn ℝ (Ioi 0) (weightedMode k H w s c):=by
 let A:=2*(k:ℝ)^2*H^k*w*Real.exp (-c)
 have ap:0 ≤ A:=by dsimp only [A];positivity
 apply ((euler_loss_convex (k+1) s).smul ap).congr;intro t ht
 change A*(Real.exp (s*t)/t^(k+1))=_
 unfold weightedMode;rw [sub_eq_add_neg,Real.exp_add];dsimp only [A];ring
end Wick
open Real Set Finset
noncomputable section
namespace Wick
theorem finite_high_growth{K d0 d1 A0 B BV BA v0 a0 H y:ℝ}
 (kp:1 ≤ K)(hy:H ≤ y)
 (bs:B ≤ A0*(1-(3/4:ℝ)^2/d0))(vs:BV ≤ A0*(1-(3/4:ℝ)^2/d0))
 (as_:BA ≤ A0*(1-(3/4:ℝ)^2/d0))(ws:19/16*K ≤ A0*(1-(3/4:ℝ)^2/d0))
 (threshold:1/(2*K) ≤ fGain K d0 d1 A0 H-fLoss K B BV BA v0 a0 H):
 1/(2*K) ≤ fGain K d0 d1 A0 y-fLoss K B BV BA v0 a0 y:=by
 let s:=A0*(1-(3/4:ℝ)^2/d0);let E:=Real.exp (s*(y-H))
 have Kp:=zero_lt_one.trans_le kp
 have one:1 ≤ E:=Real.one_le_exp (mul_nonneg ((show 0 ≤ (19/16:ℝ)*K by positivity).trans ws) (sub_nonneg.mpr hy))
 have gain:fGain K d0 d1 A0 y=fGain K d0 d1 A0 H*E:=by
   unfold fGain;rw [mul_assoc,←Real.exp_add];congr 2;dsimp only [s];ring
 have b:=change_exp (w:=2*K) bs hy;have v:=change_exp (w:=v0) vs hy
 have a:=change_exp (w:=a0) as_ hy;have w:=change_exp (w:=2*K) ws hy
 have h1:=mul_le_mul_of_nonneg_left (add_le_add b v) (show 0 ≤ 96*(1+1/Real.sqrt K)/K by positivity)
 have h2:=mul_le_mul_of_nonneg_left (add_le_add b a) (show 0 ≤ 32/(K*Real.sqrt K) by positivity)
 have wing:0 ≤ airWing K:=div_nonneg (by linarith only [Real.log_nonneg kp]) (Real.sqrt_nonneg _)
 have h3:=mul_le_mul_of_nonneg_left w wing
 have h4:=le_mul_of_one_le_right (Real.exp_pos (-2*K)).le one
 have loss:fLoss K B BV BA v0 a0 y ≤ fLoss K B BV BA v0 a0 H*E:=by
   unfold fLoss;rw [show (19/16*y-2)*K=(19/16*K)*y-2*K by ring,show (19/16*H-2)*K=(19/16*K)*H-2*K by ring,mul_comm y B,mul_comm y BV,mul_comm y BA,mul_comm H B,mul_comm H BV,mul_comm H BA]
   change _ ≤ _*E
   change _ ≤ 96*(1+1/Real.sqrt K)/K*(_*E+_*E) at h1
   change _ ≤ 32/(K*Real.sqrt K)*(_*E+_*E) at h2
   change _ ≤ airWing K*(_*E) at h3
   nlinarith only [h1,h2,h3,h4]
 have t:=mul_le_mul_of_nonneg_right threshold (zero_le_one.trans one)
 have b':1/(2*K) ≤ 1/(2*K)*E:=le_mul_of_one_le_right (by positivity) one
 rw [gain];nlinarith only [b',t,loss]
end Wick
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
noncomputable section
end
end
end
end
end

/-! ### FastPrefix -/
section
namespace Wick
def ifloor(a b:ℤ):ℤ:=if b<0 then (-a)/(-b) else a/b
def iceil(a b:ℤ):ℤ:=-ifloor (-a) b
theorem ifloor_sound(a b:ℤ):ifloor a b=⌊(a:ℚ)/b⌋:=by
  unfold ifloor;split_ifs with bh
  · have hn:0 ≤ -b:=by omega
    obtain ⟨n,hn⟩:=Int.eq_ofNat_of_zero_le hn
    have id:(a:ℚ)/b=((-a:ℤ):ℚ)/(n:ℚ):=by rw [←Int.cast_natCast (R:=ℚ),←hn];push_cast;ring
    rw [id,Rat.floor_intCast_div_natCast];rw [←hn]
  · obtain ⟨n,hn⟩:=Int.eq_ofNat_of_zero_le (not_lt.mp bh)
    subst b;exact (Rat.floor_intCast_div_natCast a n).symm
theorem iceil_sound(a b:ℤ):iceil a b=⌈(a:ℚ)/b⌉:=by
  rw [iceil,ifloor_sound,Int.cast_neg,neg_div,Int.floor_neg,neg_neg]
end Wick
end

/-! ### JacobiVerifiedD -/
section
open Real Finset Set Polynomial
noncomputable section
namespace Wick
theorem H_eval_two(j:ℕ)(y:ℝ):(P0 (j+2)).eval y =
 y*(P0 (j+1)).eval y-((j:ℝ)+1)*(P0 j).eval y:=by
 rw [show j+2=(j+1)+1 by omega,P_rec,P_der]
 simp only [eval_sub,eval_mul,eval_X,eval_add,eval_natCast,eval_one]
theorem H_gamma_eval(k:ℕ){x y:ℝ}(yy:y^2=2*x):
 (P0 (2*k)).eval y=2^k*gammaP k x:=by
 have h:=gammaProd k y
 rw [show y^2/2=x by linarith only [yy]] at h
 change _/(2:ℝ)^k=gammaP k x at h
 exact (div_eq_iff (by positivity)).mp h |>.trans (mul_comm _ _)
theorem gamma_jacobi(n:ℕ){x:ℝ}(xn:0≤x):
 gammaP (n+2) x=(x-(2*(n:ℝ)+5/2))*gammaP (n+1) x-
 ((n:ℝ)+1)*(n+1/2)*gammaP n x:=by
 let y:=Real.sqrt (2*x)
 have yy:y^2=2*x:=Real.sq_sqrt (by positivity)
 let H:=fun j:ℕ=>(P0 j).eval y
 have r(j:ℕ):H (j+2)=y*H (j+1)-((j:ℝ)+1)*H j:=H_eval_two j y
 have r2:=r (2*n)
 have r3:=r (2*n+1)
 have r4:=r (2*n+2)
 push_cast at r2 r3 r4
 have formula:H (2*n+4)=(y^2-(4*(n:ℝ)+5))*H (2*n+2)- (2*(n:ℝ)+2)*(2*n+1)*H (2*n):=by
   linear_combination r4+y*r3+(2*(n:ℝ)+2)*r2
 have he(j:ℕ):H (2*j)=2^j*gammaP j x:=H_gamma_eval j yy
 rw [show 2*n+4=2*(n+2) by omega,show 2*n+2=2*(n+1) by omega,he,he,he,yy,pow_succ,pow_succ] at formula
 apply mul_left_cancel₀ (show (2:ℝ)^n≠0 by positivity)
 linear_combination formula/4
theorem gamma_jacobi_der(n:ℕ){x:ℝ}(xn:0≤x):
 x*(derivative (gammaPoly (n+1))).eval x=
 ((n:ℝ)+1)*gammaP (n+1) x+((n:ℝ)+1)*(n+1/2)*gammaP n x:=by
 let y:=Real.sqrt (2*x)
 have yy:y^2=2*x:=Real.sq_sqrt (by positivity)
 let v:ℝ[X]:=C (1/2:ℝ)*X^2
 have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
 have ve:v.eval y=x:=by simp only [v,eval_mul,eval_C,eval_pow,eval_X,yy];ring
 have even:=H_eval_two (2*n) y
 have dx:=congrArg (fun p:ℝ[X]=>p.eval y) (P_der (2*n+1))
 simp only [eval_mul,eval_add,eval_natCast,eval_one] at dx
 push_cast at dx even
 have pol:P0 (2*(n+1))=C ((2:ℝ)^(n+1))*(gammaPoly (n+1)).comp v:=gamma_poly_id _
 rw [show 2*n+1+1=2*(n+1) by omega,pol] at dx
 simp only [derivative_C_mul,derivative_comp,vn,eval_mul,eval_C,eval_X,eval_comp,ve,pow_succ] at dx
 rw [show 2*n+2=2*(n+1) by omega,H_gamma_eval (n+1) yy,H_gamma_eval n yy,pow_succ] at even
 apply mul_left_cancel₀ (show (2:ℝ)^n≠0 by positivity)
 linear_combination y*dx/4-(n+1:ℝ)*even/2-((2:ℝ)^n)*(derivative (gammaPoly (n+1))).eval x*yy/2
def jacTape(x:ℚ):ℕ→ℚ
 | 0=>1
 | 1=>x-1/2
 | n+2=>(x-(2*(n:ℚ)+5/2))*jacTape x (n+1)-((n:ℚ)+1)*(n+1/2)*jacTape x n
theorem jacTape_real(x:ℚ)(xp:0≤x):∀k:ℕ,(jacTape x k:ℝ)=gammaP k (x:ℝ)
 | 0=>by simp [jacTape,gammaP]
 | 1=>by
    let y:=Real.sqrt (2*(x:ℝ))
    have yy:y^2=2*(x:ℝ):=Real.sq_sqrt (by positivity)
    have even:=H_eval_two 0 y
    rw [show 0+2=2*1 by omega,H_gamma_eval 1 yy] at even
    have v:(P0 1).eval y=y:=by simp [P0,hermite_succ,hermite_zero]
    have u:(P0 0).eval y=1:=by simp [P0,hermite_zero]
    norm_num [v,u] at even
    change (((x-1/2):ℚ):ℝ)=_;push_cast
    nlinarith only [even,yy]
 | n+2=>by
    rw [jacTape,gamma_jacobi n (show 0≤(x:ℝ) by exact_mod_cast xp)]
    push_cast
    rw [jacTape_real x xp (n+1),jacTape_real x xp n]
end Wick
open Real Finset Set Polynomial
noncomputable section
namespace Wick
def jroots(k:ℕ):Finset ℝ:=Finset.univ.image (gammaRoot k)
def jtail(k:ℕ)(x:ℝ):ℕ:=((jroots k).filter (x<·)).card
theorem jroots_card(k:ℕ):(jroots k).card=k:=by
 rw [jroots,Finset.card_image_of_injective _ (gammaRoot_inc k).injective];simp
theorem jroot_iff(k:ℕ)(t:ℝ):t∈jroots k↔gammaP k t=0:=by
 classical
 simp only [jroots,Finset.mem_image,Finset.mem_univ,true_and,gammaP,Finset.prod_eq_zero_iff,sub_eq_zero]
 constructor
 · rintro ⟨i,hi⟩;exact ⟨i,hi.symm⟩
 · rintro ⟨i,hi⟩;exact ⟨i,hi.symm⟩
theorem jroot_pos{k:ℕ}{t:ℝ}(h:t∈jroots k):0<t:=by
 obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact gammaRoot_pos i
theorem jac_between(n:ℕ){a b:ℝ}(ha:a∈jroots (n+1))(hb:b∈jroots (n+1))(ab:a<b):
 ∃z∈jroots n,z∈Ioo a b:=by
 let P:=gammaPoly (n+1);let f:=fun t:ℝ=>P.eval t/t^(n+1)
 let g:=fun t:ℝ=>((derivative P).eval t*t^(n+1)-P.eval t*((n+1:ℕ):ℝ)*t^n)/(t^(n+1))^2
 have fd(u:ℝ)(up:0<u):HasDerivAt f (g u) u:=by
   have h:=(P.hasDerivAt u).div ((hasDerivAt_id u).pow (n+1)) (pow_ne_zero _ up.ne')
   apply h.congr_deriv
   simp only [g,Pi.pow_apply,id_eq,Nat.add_sub_cancel,mul_one];ring
 have ap:=jroot_pos ha
 have aff:P.eval a=0:=by rw [gamma_eval_eq];exact (jroot_iff _ _).mp ha
 have bff:P.eval b=0:=by rw [gamma_eval_eq];exact (jroot_iff _ _).mp hb
 have c:ContinuousOn f (Icc a b):=fun z hz=>(fd z (ap.trans_le hz.1)).continuousAt.continuousWithinAt
 obtain ⟨z,hz,zz⟩:=exists_hasDerivAt_eq_zero ab c (by simp [f,aff,bff])
   (fun z hz=>fd z (ap.trans hz.1))
 have zp:=ap.trans hz.1
 have numer:(derivative P).eval z*z^(n+1)-P.eval z*((n+1:ℕ):ℝ)*z^n=0:=
   (div_eq_zero_iff.mp zz).resolve_right (by positivity)
 have e:z^n*(z*(derivative P).eval z-((n+1:ℕ):ℝ)*P.eval z)=0:=by
   rw [pow_succ] at numer;linear_combination numer
 have dz:=((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ zp.ne'))
 have d:=gamma_jacobi_der n zp.le
 change z*(derivative P).eval z=_ at d
 rw [←gamma_eval_eq (n+1) z] at d
 change z*(derivative P).eval z=((n:ℝ)+1)*P.eval z+_ at d
 push_cast at dz
 have eq:((n:ℝ)+1)*(n+1/2)*gammaP n z=0:=by linarith only [dz,d]
 exact ⟨z,(jroot_iff _ _).mpr ((mul_eq_zero.mp eq).resolve_left (by positivity)),hz⟩
theorem jtail_step_bounds(n:ℕ)(x:ℝ):jtail n x≤jtail (n+1) x ∧ jtail (n+1) x≤jtail n x+1:=by
 classical
 let U:=jroots (n+1);let V:=jroots n
 have top:(U.filter (x<·)).card≤(V.filter (x<·)).card+1:=by
   apply Finset.card_le_of_interleaved;intro a ha b hb ab _
   obtain ⟨z,hz,l,r⟩:=jac_between n (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ab
   exact ⟨z,Finset.mem_filter.mpr ⟨hz,(Finset.mem_filter.mp ha).2.trans l⟩,l,r⟩
 have bot:(U.filter (·≤x)).card≤(V.filter (·≤x)).card+1:=by
   apply Finset.card_le_of_interleaved;intro a ha b hb ab _
   obtain ⟨z,hz,l,r⟩:=jac_between n (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ab
   exact ⟨z,Finset.mem_filter.mpr ⟨hz,r.le.trans (Finset.mem_filter.mp hb).2⟩,l,r⟩
 have sums(k:ℕ):((jroots k).filter (x<·)).card+((jroots k).filter (·≤x)).card=k:=by
   simpa only [not_lt,jroots_card] using (Finset.card_filter_add_card_filter_not (s:=jroots k) (x<·))
 have A:=sums (n+1);have B:=sums n
 change (U.filter (x<·)).card+(U.filter (·≤x)).card=n+1 at A
 change (V.filter (x<·)).card+(V.filter (·≤x)).card=n at B
 change (V.filter (x<·)).card≤(U.filter (x<·)).card ∧ _
 exact ⟨by omega,top⟩
theorem jtail_sign(n:ℕ)(x:ℝ):gammaP n x=(-1:ℝ)^(jtail n x)*|gammaP n x|:=by
 classical
 let S:=jroots n
 have evalprod:gammaP n x=∏r∈S,(x-r):=by
   rw [show S=Finset.univ.image (gammaRoot n) from rfl,Finset.prod_image (fun a _ b _ h=>(gammaRoot_inc n).injective h)];rfl
 have id(r:ℝ):x-r=(if x<r then (-1:ℝ) else 1)*|x-r|:=by
   split_ifs with q
   · rw [abs_of_neg (sub_neg.mpr q)];ring
   · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp q))];ring
 calc gammaP n x=∏r∈S,((if x<r then (-1:ℝ) else 1)*|x-r|):=by
        rw [evalprod];exact Finset.prod_congr rfl fun r _=>id r
      _=(-1:ℝ)^(jtail n x)*|gammaP n x|:=by
        rw [Finset.prod_mul_distrib,evalprod,Finset.abs_prod,Finset.prod_ite];simp [jtail,S]
theorem jtail_change(n:ℕ)(x:ℝ)(p:gammaP n x≠0)(q:gammaP (n+1) x≠0):
 jtail (n+1) x=jtail n x+(if gammaP (n+1) x/gammaP n x<0 then 1 else 0):=by
 let a:=jtail n x;let b:=jtail (n+1) x;let v:=gammaP n x;let w:=gammaP (n+1) x
 have bd:=jtail_step_bounds n x
 have rb:b=a ∨ b=a+1:=by dsimp only [a,b];omega
 have vs:v=(-1:ℝ)^a*|v|:=jtail_sign n x
 have ws:w=(-1:ℝ)^b*|w|:=jtail_sign (n+1) x
 have zero:(-1:ℝ)^a≠0:=pow_ne_zero _ (by norm_num)
 have AP:0 < |v|:=abs_pos.mpr p
 have BP:0 < |w|:=abs_pos.mpr q
 change b=a+(if w/v<0 then 1 else 0)
 rcases rb with eq|eq
 · have rr:w/v=|w|/|v|:=by
     calc w/v=((-1:ℝ)^b*|w|)/((-1:ℝ)^a*|v|):=congrArg₂ HDiv.hDiv ws vs
          _=|w|/|v|:=by rw [eq];field_simp
   simp [rr,not_lt.mpr (div_pos BP AP).le,eq]
 · have rr:w/v=-(|w|/|v|):=by
     calc w/v=((-1:ℝ)^b*|w|)/((-1:ℝ)^a*|v|):=congrArg₂ HDiv.hDiv ws vs
          _=-(|w|/|v|):=by rw [eq,pow_succ];field_simp <;>ring
   simp [rr,neg_lt_zero.mpr (div_pos BP AP),eq]
end Wick
open Real Finset Set
namespace Wick
def jA(x:ℚ)(n:ℕ):ℚ:=x-(2*(n:ℚ)+1/2)
def jB(n:ℕ):ℚ:=(n:ℚ)*(n-1/2)
def jQ(x:ℚ)(n:ℕ):ℚ:=jacTape x (n+1)/jacTape x n
theorem jBnn(n:ℕ):0≤jB n:=by
 cases n with
 | zero=> simp [jB]
 | succ n=>unfold jB;push_cast;apply mul_nonneg (by positivity);linarith only [(show (0:ℚ)≤ n by positivity)]
theorem jQstep(x:ℚ)(n:ℕ)(p:jacTape x n≠0)(q:jacTape x (n+1)≠0):
 jQ x (n+1)=riccati (jA x (n+1)) (jB (n+1)) (jQ x n):=by
 unfold jQ riccati jA jB
 rw [show n+1+1=n+2 by omega,jacTape]
 push_cast;field_simp [p,q] <;>ring
theorem jprefix(x:ℚ)(m:ℕ)(h:4*((m+1:ℕ):ℚ)≤x):
 0<jacTape x m ∧ 0<jacTape x (m+1) ∧ (m+1:ℕ)≤jQ x m ∧ jQ x m≤x-(2*((m+1:ℕ):ℚ)-3/2):=by
 induction m with
 | zero=>
   norm_num [jQ,jacTape] at h ⊢;constructor <;> linarith
 | succ m ih=>
   have hi:=ih (by push_cast at h ⊢;linarith only [h])
   obtain ⟨p,q,l,u⟩:=hi
   have z:jQ x (m+1)=x-(2*((m+1:ℕ):ℚ)+1/2)-jB (m+1)/jQ x m:=jQstep x m p.ne' q.ne'
   have mp:0<((m+1:ℕ):ℚ):=by positivity
   have mn:0≤((m+1:ℕ):ℚ)-1/2:=by push_cast;linarith only [(show (0:ℚ)≤ m by positivity)]
   have c:jB (m+1)/jQ x m≤((m+1:ℕ):ℚ)-1/2:=(div_le_iff₀ (mp.trans_le l)).mpr (by
     unfold jB;rw [mul_comm];exact mul_le_mul_of_nonneg_left l mn)
   have gp:((m+1+1:ℕ):ℚ)≤jQ x (m+1):=by rw [z];push_cast at h c ⊢;linarith only [c,h]
   have zp:0<jQ x (m+1):=(show 0<((m+1+1:ℕ):ℚ) by positivity).trans_le gp
   exact ⟨q,(div_pos_iff_of_pos_right q).mp zp,gp,by rw [z];have fg:=div_nonneg (jBnn (m+1)) (mp.trans_le l).le;push_cast at fg ⊢;linarith only [fg]⟩
def jNum(n D:ℕ)(b c s:ℤ):ℤ:=(D:ℤ)*((2*b-(4*(n:ℤ)+1)*c)*s-(n:ℤ)*(2*n-1)*c*(D:ℤ))
def jDen(c s:ℤ):ℤ:=2*c*s
def jBox(n D:ℕ)(b c:ℤ)(w:WordCell):WordCell:=
 ⟨ifloor (jNum n D b c w.lo) (jDen c w.lo),iceil (jNum n D b c w.hi) (jDen c w.hi)⟩
theorem jFormula(n D:ℕ)(b c s:ℤ)(dp:0<D)(cp:0<c)(sn:s≠0):
 riccati (jA ((b:ℚ)/c) n) (jB n) (unitQ D s)*(D:ℚ)=(jNum n D b c s:ℚ)/(jDen c s:ℚ):=by
 have W:(D:ℚ)≠0:=(Nat.cast_pos.mpr dp).ne'
 have C:(c:ℚ)≠0:=by exact_mod_cast cp.ne'
 have S:(s:ℚ)≠0:=by exact_mod_cast sn
 unfold jNum jDen jA jB riccati unitQ
 push_cast;field_simp [W,C,S] <;>ring
theorem jBox_eq(n D:ℕ)(b c:ℤ)(s:WordCell)(dp:0<D)(cp:0<c)(nl:s.lo≠0)(nh:s.hi≠0):
 jBox n D b c s=scaledBox D (riccati (jA ((b:ℚ)/c) n) (jB n) (unitQ D s.lo)) (riccati (jA ((b:ℚ)/c) n) (jB n) (unitQ D s.hi)):=by
 unfold jBox scaledBox;rw [ifloor_sound,iceil_sound,jFormula n D b c _ dp cp nl,jFormula n D b c _ dp cp nh]
theorem j_enclose {b c:ℤ}{D n:ℕ}{w:WordCell}(dp:0<D)(cp:0<c)(p:jacTape ((b:ℚ)/c) n≠0)
 (q:jacTape ((b:ℚ)/c) (n+1)≠0)(ok:containsQ D w (jQ ((b:ℚ)/c) n))(ex:excludesQ w=true):
 containsQ D (jBox (n+1) D b c w) (jQ ((b:ℚ)/c) (n+1)):=by
 have W:0<(D:ℚ):=Nat.cast_pos.mpr dp
 have order:w.lo≤w.hi:=by
   exact_mod_cast ((div_le_div_iff_of_pos_right W).mp (ok.1.trans ok.2))
 have sg:0<w.lo ∨ w.hi<0:=of_decide_eq_true ex
 have nl:w.lo≠0:=sg.elim (·.ne') (fun t=>(order.trans_lt t).ne)
 have nh:w.hi≠0:=sg.elim (fun t=>(t.trans_le order).ne') (·.ne)
 have sx:0<unitQ D w.lo ∨ unitQ D w.hi<0:=sg.imp (fun u=>div_pos (by exact_mod_cast u) W) (fun v=>div_neg_of_neg_of_pos (by exact_mod_cast v) W)
 obtain ⟨L,U⟩:=riccati_mono (A:=jA ((b:ℚ)/c) (n+1)) (jBnn (n+1)) ok.1 ok.2 sx
 rw [jBox_eq _ _ _ _ _ dp cp nl nh,jQstep _ _ p q]
 exact scaledBox_sound D dp L U
def jSeed(m D:ℕ)(b c:ℤ):WordCell:=
 ⟨(m:ℤ)*D,iceil ((2*b-(4*(m:ℤ)-3)*c)*D) (2*c)⟩
def jWalk(a D:ℕ)(b c:ℤ):ℕ→Option (WordCell×ℕ)
 | 0=> some (jSeed (a+1) D b c,0)
 | h+1=> match jWalk a D b c h with
   | none=>none
   | some (w,t)=>if excludesQ w=false then none else
      let p:=jBox (a+h+1) D b c w
      if 0<p.lo then some (p,t) else if p.hi<0 then some (p,t+1) else none
end Wick
open Real Finset Set
noncomputable section
namespace Wick
theorem jpfx_count(a:ℕ)(x:ℚ)(g:4*((a+1:ℕ):ℚ)≤x):jtail (a+1) (x:ℝ)=0:=by
 classical
 have e:((jroots (a+1)).filter ((x:ℝ)<·))=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro t z
   obtain ⟨v,r⟩:=Finset.mem_filter.mp z
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp v
   have xr:4*((a+1:ℕ):ℝ)≤(x:ℝ):=by exact_mod_cast g
   exact (not_lt.mpr ((gammaRoot_lt_four _ i).le.trans xr)) r
 simp [jtail,e]
theorem jac_seed_enclose(a D:ℕ)(b c:ℤ)(dp:0<D)(cp:0<c)(gate:4*((a+1:ℕ):ℚ)≤(b:ℚ)/c):
 containsQ D (jSeed (a+1) D b c) (jQ ((b:ℚ)/c) a):=by
 let x:ℚ:=(b:ℚ)/c
 obtain ⟨_,_,jl,ju⟩:=jprefix x a gate
 have W:0<(D:ℚ):=Nat.cast_pos.mpr dp
 have C:(c:ℚ)≠0:=by exact_mod_cast cp.ne'
 constructor
 · apply le_trans _ jl
   unfold unitQ jSeed;push_cast;field_simp [W.ne'] <;> norm_num
 · change jQ x a≤(iceil ((2*b-(4*(((a+1:ℕ):ℤ))-3)*c)*D) (2*c):ℚ)/D
   apply (le_div_iff₀ W).mpr
   rw [iceil_sound]
   apply (mul_le_mul_of_nonneg_right ju W.le).trans
   let T:ℤ:=(2*b-(4*((a+1:ℕ):ℤ)-3)*c)*D
   let U:ℤ:=2*c
   have eq:(x-(2*((a+1:ℕ):ℚ)-3/2))*(D:ℚ)=(T:ℚ)/(U:ℚ):=by
     dsimp only [x,T,U];push_cast;field_simp [C] <;>ring
   rw [eq];exact Int.le_ceil _
theorem jac_count_step(x:ℚ)(xp:0≤x)(n:ℕ)(p:jacTape x n≠0)(q:jacTape x (n+1)≠0):
 jtail (n+1) (x:ℝ)=jtail n (x:ℝ)+(if jQ x n<0 then 1 else 0):=by
 have pp:gammaP n (x:ℝ)≠0:=by rw [←jacTape_real x xp];exact_mod_cast p
 have qq:gammaP (n+1) (x:ℝ)≠0:=by rw [←jacTape_real x xp];exact_mod_cast q
 have z:=jtail_change n (x:ℝ) pp qq
 rw [←jacTape_real x xp n,←jacTape_real x xp (n+1),←Rat.cast_div] at z
 by_cases h:jQ x n<0
 · have v:((jacTape x (n+1)/jacTape x n:ℚ):ℝ)<0:=by exact_mod_cast h
   simpa only [v,h,if_true] using z
 · have v:¬(((jacTape x (n+1)/jacTape x n:ℚ):ℝ)<0):=by exact_mod_cast h
   simpa only [v,h,if_false] using z
theorem jWalk_sound(a D:ℕ)(b c:ℤ)(dp:0<D)(cp:0<c)(gate:4*((a+1:ℕ):ℚ)≤(b:ℚ)/c)
 (h:ℕ)(w:WordCell)(t:ℕ)(r:jWalk a D b c h=some (w,t)):
 let x:ℚ:=(b:ℚ)/c;let n:=a+h
 jacTape x n≠0 ∧ jacTape x (n+1)≠0 ∧ containsQ D w (jQ x n) ∧ jtail (n+1) (x:ℝ)=t:=by
 let x:ℚ:=(b:ℚ)/c
 have W:0<(D:ℚ):=Nat.cast_pos.mpr dp
 have xp:0≤x:=(show 0≤4*((a+1:ℕ):ℚ) by positivity).trans gate
 induction h generalizing w t with
 | zero=>
   simp only [jWalk,Option.some.injEq,Prod.mk.injEq] at r
   obtain ⟨rfl,rfl⟩:=r
   obtain ⟨u,v,_,_⟩:=jprefix x a gate
   exact ⟨u.ne',v.ne',jac_seed_enclose a D b c dp cp gate,jpfx_count a x gate⟩
 | succ h ih=>
   let n:=a+h
   simp only [jWalk] at r
   cases z:jWalk a D b c h with
   | none=> simp [z] at r
   | some P=>
     obtain ⟨w0,t0⟩:=P
     obtain ⟨prev,cur,box,count⟩:=ih _ _ z
     change jtail (n+1) (x:ℝ)=t0 at count
     rw [z] at r
     change (if excludesQ w0=false then none else if 0<(jBox (a+h+1) D b c w0).lo then some (jBox (a+h+1) D b c w0,t0) else if (jBox (a+h+1) D b c w0).hi<0 then some (jBox (a+h+1) D b c w0,t0+1) else none)=some (w,t) at r
     split_ifs at r with ex pos neg
     · simp only [Option.some.injEq,Prod.mk.injEq] at r;obtain ⟨rfl,rfl⟩:=r
       have zx:excludesQ w0=true:=by exact Bool.eq_true_of_not_eq_false ex
       have b1:=j_enclose dp cp prev cur box zx
       have good:0<jQ x (n+1):=(div_pos (by exact_mod_cast pos) W).trans_le b1.1
       have nx:jacTape x (n+2)≠0:=by intro s;exact good.ne' (by simp [jQ,s])
       have cc:=jac_count_step x xp (n+1) cur nx
       simp only [not_lt.mpr good.le,if_false,Nat.add_zero,count] at cc
       exact ⟨cur,nx,b1,cc⟩
     · simp only [Option.some.injEq,Prod.mk.injEq] at r;obtain ⟨rfl,rfl⟩:=r
       have zx:excludesQ w0=true:=by exact Bool.eq_true_of_not_eq_false ex
       have b1:=j_enclose dp cp prev cur box zx
       have bad:jQ x (n+1)<0:=b1.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast neg) W)
       have nx:jacTape x (n+2)≠0:=by intro s;exact bad.ne (by simp [jQ,s])
       have cc:=jac_count_step x xp (n+1) cur nx
       simp only [bad,if_true,count] at cc
       exact ⟨cur,nx,b1,cc⟩
end Wick
open Real Finset Set Polynomial
namespace Wick
def jcInt(b c:ℤ):ℕ→ℤ×ℤ
 | 0=>(1,2*b-c)
 | n+1=>let (u,v):=jcInt b c n;let j:ℤ:=(n:ℤ)+1
        (v,(2*b-(4*j+1)*c)*v-2*j*(2*j-1)*c^2*u)
theorem jcInt_eval(b c:ℤ)(cp:0<c)(n:ℕ):
 ((jcInt b c n).1:ℚ)=(2*(c:ℚ))^n*jacTape ((b:ℚ)/c) n ∧
 ((jcInt b c n).2:ℚ)=(2*(c:ℚ))^(n+1)*jacTape ((b:ℚ)/c) (n+1):=by
 have C:(c:ℚ)≠0:=by exact_mod_cast cp.ne'
 induction n with
 | zero=>
   simp only [jcInt,jacTape,pow_zero,one_mul,one_pow,Nat.zero_add,pow_one]
   constructor
   · norm_num
   · push_cast;field_simp [C] <;>ring
 | succ n ih=>
   obtain ⟨lo,hi⟩:=ih
   constructor
   · simpa only [jcInt] using hi
   · change (((2*b-(4*((n:ℤ)+1)+1)*c)*(jcInt b c n).2-2*((n:ℤ)+1)*(2*((n:ℤ)+1)-1)*c^2*(jcInt b c n).1:ℤ):ℚ)=_
     push_cast;rw [lo,hi,show n+1+1=n+2 by omega,jacTape];simp only [pow_succ]
     field_simp [C] <;>ring
def jDSign(b c:ℤ)(n:ℕ):ℤ:=(jcInt b c n).2+(2*(n:ℤ)+1)*c*(jcInt b c n).1
theorem jDSign_real(b c:ℤ)(bp:0<b)(cp:0<c)(n:ℕ):
 let x:ℝ:=(b:ℝ)/c
 (jDSign b c n:ℝ)=((2*(c:ℝ))^(n+1)/(n+1))*x*(derivative (gammaPoly (n+1))).eval x:=by
 let x:ℚ:=(b:ℚ)/c
 have xr:0<x:=div_pos (by exact_mod_cast bp) (by exact_mod_cast cp)
 obtain ⟨a,v⟩:=jcInt_eval b c cp n
 have aa:((jcInt b c n).1:ℝ)=(2*(c:ℝ))^n*gammaP n (x:ℝ):=by rw [←jacTape_real x xr.le];dsimp only [x];exact_mod_cast a
 have vv:((jcInt b c n).2:ℝ)=(2*(c:ℝ))^(n+1)*gammaP (n+1) (x:ℝ):=by rw [←jacTape_real x xr.le];dsimp only [x];exact_mod_cast v
 have dz:=gamma_jacobi_der n (show 0≤(x:ℝ) by exact_mod_cast xr.le)
 have X:(x:ℝ)=(b:ℝ)/c:=by simp [x]
 dsimp only;rw [←X]
 unfold jDSign;push_cast;rw [aa,vv]
 have nr:((n:ℝ)+1)≠0:=by positivity
 field_simp [nr];simp only [pow_succ]
 linear_combination (-(2*(c:ℝ))^n*(2*(c:ℝ)))*dz
theorem jcenter_floor(b c D A:ℤ)(bp:0≤b)(cp:0<c)(dp:0<D)(ap:0≤A)(k:ℕ)(kp:0<k)
 (score:(A*(2*c))^k≤ |(jcInt b c k).1| *D^k):
 (A:ℝ)/D≤ampP (gammaRoot k) ((b:ℝ)/c):=by
 let x:ℚ:=(b:ℚ)/c
 have xp:0≤x:=div_nonneg (by exact_mod_cast bp) (by exact_mod_cast cp.le)
 have a:= (jcInt_eval b c cp k).1
 have aa:((jcInt b c k).1:ℝ)=(2*(c:ℝ))^k*gammaP k (x:ℝ):=by rw [←jacTape_real x xp];dsimp only [x];exact_mod_cast a
 have X:(x:ℝ)=(b:ℝ)/c:=by simp [x]
 have C:0<(c:ℝ):=by exact_mod_cast cp
 have Dp:0<(D:ℝ):=by exact_mod_cast dp
 have Ap:0≤(A:ℝ):=by exact_mod_cast ap
 have s:((A:ℝ)*(2*c))^k≤ |((jcInt b c k).1:ℝ)| *(D:ℝ)^k:=by exact_mod_cast score
 rw [aa,abs_mul,abs_of_pos (pow_pos (by positivity:0<2*(c:ℝ)) _),mul_pow] at s
 have poweq:(ampP (gammaRoot k) (x:ℝ))^k=|gammaP k (x:ℝ)|:=by
   dsimp only [ampP];rw [←Finset.abs_prod,Fintype.card_fin,Real.rpow_inv_natCast_pow (abs_nonneg _) kp.ne'];rfl
 rw [←X]
 apply le_of_not_gt;intro bad
 have v:=(pow_lt_pow_iff_left₀ (amp_nonneg _ _) (div_nonneg Ap Dp.le) kp.ne').mpr bad
 rw [poweq,div_pow] at v
 have u:|gammaP k (x:ℝ)| *(D:ℝ)^k<(A:ℝ)^k:=(lt_div_iff₀ (pow_pos Dp _)).mp v
 have w:=mul_lt_mul_of_pos_right u (pow_pos (show 0<2*(c:ℝ) by positivity) k)
 nlinarith only [w,s]
end Wick
open Finset Set
noncomputable section
namespace Wick
theorem jtail_fin(k:ℕ)(x:ℝ):jtail k x=(Finset.univ.filter fun i:Fin k=>x<gammaRoot k i).card:=by
 classical
 let S:=Finset.univ.filter fun i:Fin k=>x<gammaRoot k i
 have eq:(jroots k).filter (x<·)=S.image (gammaRoot k):=by
   ext z;simp only [Finset.mem_filter,jroots,Finset.mem_image,Finset.mem_univ,true_and,S]
   constructor
   · rintro ⟨⟨i,rfl⟩,hi⟩;exact ⟨i,hi,rfl⟩
   · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,rfl⟩,hi⟩
 rw [jtail,eq,Finset.card_image_of_injective _ (gammaRoot_inc k).injective]
theorem quantile_of_counts{k:ℕ}(i:Fin k){l u:ℝ}
 (lo:k-i.val≤jtail k l)(hi:jtail k u≤k-1-i.val):gammaRoot k i∈Icc l u:=by
 classical
 rw [jtail_fin] at lo hi
 constructor
 · by_contra! f
   have sq:(Finset.univ.filter fun j:Fin k=>l<gammaRoot k j)⊆Finset.Ioi i:=by
     intro j hj
     exact Finset.mem_Ioi.mpr ((gammaRoot_inc k).lt_iff_lt.mp (f.trans (Finset.mem_filter.mp hj).2))
   have cc:=Finset.card_le_card sq;rw [Fin.card_Ioi] at cc;have ii:=i.isLt;omega
 · by_contra! f
   have sq:Finset.Ici i⊆(Finset.univ.filter fun j:Fin k=>u<gammaRoot k j):=by
     intro j hj;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.trans_le ((gammaRoot_inc _).monotone (Finset.mem_Ici.mp hj))⟩
   have cc:=Finset.card_le_card sq;rw [Fin.card_Ici] at cc;have ii:=i.isLt;omega
end Wick
open Set
noncomputable section
end
end
end
end
end
end

/-! ### CenterPacketProof -/
noncomputable section
open Real Set Finset Polynomial
namespace Wick
theorem jc_sign_neg(b c:ℤ)(bp:0<b)(cp:0<c)(n:ℕ)(sg:jDSign b c n<0):
 (derivative (gammaPoly (n+1))).eval ((b:ℝ)/c)<0:=by
 have h:((jDSign b c n):ℝ)<0:=by exact_mod_cast sg
 rw [jDSign_real b c bp cp n] at h
 have xr:0<(b:ℝ)/c:=div_pos (by exact_mod_cast bp) (by exact_mod_cast cp)
 have cc:0<(c:ℝ):=by exact_mod_cast cp
 by_contra! nn
 exact (not_lt.mpr (mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity)) xr.le) nn)) h
theorem jc_sign_pos(b c:ℤ)(bp:0<b)(cp:0<c)(n:ℕ)(sg:0<jDSign b c n):
 0<(derivative (gammaPoly (n+1))).eval ((b:ℝ)/c):=by
 have h:0<((jDSign b c n):ℝ):=by exact_mod_cast sg
 rw [jDSign_real b c bp cp n] at h
 have xr:0<(b:ℝ)/c:=div_pos (by exact_mod_cast bp) (by exact_mod_cast cp)
 have cc:0<(c:ℝ):=by exact_mod_cast cp
 exact (mul_pos_iff_of_pos_left (mul_pos (div_pos (pow_pos (by positivity:0<2*(c:ℝ)) _) (by positivity)) xr)).mp h
theorem exact_center_bundle(n:ℕ)(c w D A:ℤ)(cp:0<c)(wp:1<w)(dp:0<D)(ap:0<A)
 (sl:jDSign (w-1) c n<0)(su:0<jDSign (w+1) c n)(sn:(jcInt w c (n+1)).1<0)
 (size:(A*(2*c))^(n+1) ≤ |(jcInt w c (n+1)).1| *D^(n+1)):
 let lo:=((w-1:ℤ):ℝ)/c;let hi:=((w+1:ℤ):ℝ)/c
 ∃d∈Ioo lo hi,(derivative (gammaPoly (n+1))).eval d=0 ∧ (A:ℝ)/D ≤ ampP (gammaRoot (n+1)) d:=by
 let x:ℚ:=(w:ℚ)/c
 let P:=gammaPoly (n+1)
 have Cr:0<(c:ℝ):=by exact_mod_cast cp
 have xc:0 ≤ x:=div_nonneg (by exact_mod_cast (show (0:ℤ) ≤ w by omega)) (by exact_mod_cast cp.le)
 have X:(x:ℝ)=(w:ℝ)/c:=by simp [x]
 have v:((jcInt w c (n+1)).1:ℚ)<0:=by exact_mod_cast sn
 rw [(jcInt_eval w c cp (n+1)).1] at v
 have sq:jacTape x (n+1)<0:=by
   by_contra! nn
   have qr:0<(c:ℚ):=by exact_mod_cast cp
   exact (not_lt.mpr (mul_nonneg (pow_nonneg (by positivity) _) nn)) v
 have neg:P.eval (x:ℝ)<0:=by rw [gamma_eval_eq,←jacTape_real x xc];exact_mod_cast sq
 have q:=bracket_peak P (a:=((w-1:ℤ):ℝ)/c) (b:=((w+1:ℤ):ℝ)/c) (w:=(x:ℝ))
   ((div_lt_div_iff_of_pos_right Cr).mpr (by push_cast;linarith))
   (by rw [ X ];constructor <;> apply (div_le_div_iff_of_pos_right Cr).mpr <;> push_cast <;> linarith)
   neg (jc_sign_neg (w-1) c (by omega) cp n sl) (jc_sign_pos (w+1) c (by omega) cp n su)
 obtain ⟨d,db,dz,_,ad⟩:=q
 refine ⟨d,db,dz,?_⟩
 have first:=jcenter_floor w c D A (by omega) cp dp ap.le (n+1) (by omega) size
 rw [←X] at first
 apply first.trans
 apply (pow_le_pow_iff_left₀ (amp_nonneg _ _) (amp_nonneg _ _) (by omega:n+1≠0)).mp
 have yy(z:ℝ):(ampP (gammaRoot (n+1)) z)^(n+1)=|P.eval z|:=by
   dsimp only [ampP];rw [←Finset.abs_prod,Fintype.card_fin,Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega:n+1≠0),gamma_eval_eq];rfl
 rw [yy,yy];exact ad
end Wick
end

/-! ### FullMidrange77C -/
section
open Real Set Finset
namespace Wick
def fineD:ℕ:=179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216
theorem fineScale_pos:0<fineD:=by decide +kernel
def fineBaseP:FBand:=(fineD*262145/262144,(fineD*262144+262142)/262143)
def fineBaseN:FBand:=(fineD*262143/262144,(fineD*262144+262144)/262145)
def finePowP(n:ℕ):FBand:=fixedPow fineD fineBaseP n.bits
def finePowN(n:ℕ):FBand:=fixedPow fineD fineBaseN n.bits
noncomputable section
theorem fineBaseP_ok:fixedContains fineD fineBaseP (Real.exp (1/262144)):=by
  have c:=exp_cell_base (t:=1/262144) (by norm_num)
  constructor
  · apply le_trans _ c.1;norm_num [fineBaseP,fixedVal,fineD]
  · apply c.2.trans;norm_num [fineBaseP,fixedVal,fineD]
theorem fineBaseN_ok:fixedContains fineD fineBaseN (Real.exp (-1/262144)):=by
  have c:=exp_cell_base (t:=-1/262144) (by norm_num)
  constructor
  · apply le_trans _ c.1;norm_num [fineBaseN,fixedVal,fineD]
  · apply c.2.trans;norm_num [fineBaseN,fixedVal,fineD]
theorem finePowP_ok(n:ℕ):fixedContains fineD (finePowP n) (Real.exp ((n:ℝ)/262144)):=by
  have h:=exp_bits_sound fineScale_pos fineBaseP fineBaseP_ok n
  simpa only [finePowP,mul_one_div] using h
theorem finePowN_ok(n:ℕ):fixedContains fineD (finePowN n) (Real.exp (-((n:ℝ)/262144))):=by
  have h:=exp_bits_sound fineScale_pos fineBaseN fineBaseN_ok n
  rw [finePowN,show -((n:ℝ)/262144)=(n:ℝ)*(-1/262144) by ring];exact h
def fineSigned:ℤ→FBand
 | .ofNat n=> finePowP n
 | .negSucc n=>finePowN (n+1)
def fineUpper(q:ℚ):ℕ:=(fineSigned ⌈262144*q⌉).2
def fineLower(q:ℚ):ℕ:=(fineSigned ⌊262144*q⌋).1
theorem fineSigned_ok(z:ℤ):fixedContains fineD (fineSigned z) (Real.exp ((z:ℝ)/262144)):=by
 cases z with
 | ofNat n=> simpa only [fineSigned,Int.ofNat_eq_natCast,Int.cast_natCast] using finePowP_ok n
 | negSucc n=>
   have e:=finePowN_ok (n+1)
   have eq:((Int.negSucc n:ℤ):ℝ)/262144=-(((n+1:ℕ):ℝ)/262144):=by push_cast;ring
   rw [eq];exact e
theorem fineLower_ok(q:ℚ):fixedVal fineD (fineLower q)≤Real.exp (q:ℝ):=by
  have v:((⌊262144*q⌋:ℤ):ℝ)≤262144*(q:ℝ):=by exact_mod_cast Int.floor_le (262144*q)
  have u:((⌊262144*q⌋:ℤ):ℝ)/262144≤(q:ℝ):=by linarith only [v]
  exact (fineSigned_ok _).1.trans (Real.exp_le_exp.mpr u)
theorem fineUpper_ok(q:ℚ):Real.exp (q:ℝ)≤fixedVal fineD (fineUpper q):=by
  have v:262144*(q:ℝ)≤((⌈262144*q⌉:ℤ):ℝ):=by exact_mod_cast Int.le_ceil (262144*q)
  have u:(q:ℝ)≤((⌈262144*q⌉:ℤ):ℝ)/262144:=by linarith only [v]
  exact (Real.exp_le_exp.mpr u).trans (fineSigned_ok _).2
end
end Wick
open Real Set Finset
namespace Wick
structure WAtom where
 mass:ℚ
 slope:ℚ
 cost:ℚ
deriving DecidableEq,Repr
def fineHiVal(q:ℚ):ℚ:=(fineUpper q:ℚ)/(fineD:ℚ)
def fineLoVal(q:ℚ):ℚ:=(fineLower q:ℚ)/(fineD:ℚ)
def atomHi(p:WAtom)(t:ℚ):ℚ:=p.mass*fineHiVal (p.slope*t-p.cost)
def atomHiSum(M:List WAtom)(t:ℚ):ℚ:=(M.map (fun p=>atomHi p t)).sum
def ceilPrice(q:ℚ):ℚ:=(⌈q*1073741824⌉:ℤ)/(1073741824:ℚ)
def vertexPrice(M:List WAtom)(k:ℕ)(H t:ℚ):ℚ:=ceilPrice ((H/t)^k/t*atomHiSum M t)
def rationalMesh(H:ℚ)(n i:ℕ):ℚ:=1+(H-1)*i/n
def testedTotal(M:List WAtom)(k n:ℕ)(H D0:ℚ):ℚ:=
 let t:=fun i=>rationalMesh H n i;let z:=fun i=>vertexPrice M k H (t i)
 ceilPrice (H^k*D0)+(k:ℚ)^2*(H-1)/n*((List.range n).map (fun i=>z i+z (i+1))).sum
noncomputable section
def areal(p:WAtom)(t:ℝ):ℝ:=(p.mass:ℝ)*Real.exp ((p.slope:ℝ)*t-(p.cost:ℝ))
def arealSum(M:List WAtom)(t:ℝ):ℝ:=(M.map (fun p=>areal p t)).sum
theorem fineHi_real(q:ℚ):Real.exp (q:ℝ) ≤ (fineHiVal q:ℝ):=by
 simpa only [fineHiVal,Rat.cast_div,Rat.cast_natCast,fixedVal] using fineUpper_ok q
theorem fineLo_real(q:ℚ):(fineLoVal q:ℝ) ≤ Real.exp (q:ℝ):=by
 simpa only [fineLoVal,Rat.cast_div,Rat.cast_natCast,fixedVal] using fineLower_ok q
theorem ceilPrice_ge(q:ℚ):q ≤ ceilPrice q:=by
 apply (le_div_iff₀ (by norm_num:0<(1073741824:ℚ))).mpr;exact Int.le_ceil _
theorem atom_upper(p:WAtom)(pm:0 ≤ p.mass)(t:ℚ):areal p (t:ℝ) ≤ (atomHi p t:ℝ):=by
 have g:=fineHi_real (p.slope*t-p.cost)
 change (p.mass:ℝ)*_ ≤ _
 unfold atomHi;push_cast at g ⊢;exact mul_le_mul_of_nonneg_left g (by exact_mod_cast pm)
theorem atom_sum_upper(M:List WAtom)(pm:∀p∈M,0 ≤ p.mass)(t:ℚ):arealSum M (t:ℝ) ≤ (atomHiSum M t:ℝ):=by
 induction M with
 | nil=> simp [arealSum,atomHiSum]
 | cons p M ih=>
   have h:=atom_upper p (pm p (List.mem_cons_self ..)) t
   have g:=ih (fun z hz=>pm z (List.mem_cons_of_mem _ hz))
   simpa only [arealSum,atomHiSum,List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add h g
theorem fine_weight_convex(M:List WAtom)(k:ℕ){H:ℝ}(hp:0 ≤ H)(posit:∀m∈M,0 ≤ m.mass):
 ConvexOn ℝ (Ioi 0) (fun t:ℝ=>2*(k:ℝ)^2*H^k*arealSum M t/t^(k+1)):=by
 induction M with
 | nil=> simpa [arealSum] using (convexOn_const (0:ℝ) (convex_Ioi (0:ℝ)))
 | cons p M ih=>
   have pv:=posit p (List.mem_cons_self ..)
   have g:=weightedMode_convex k hp (show 0 ≤ (p.mass:ℝ) by exact_mod_cast pv) (p.slope:ℝ) (p.cost:ℝ)
   apply (g.add (ih (fun z hz=>posit z (List.mem_cons_of_mem _ hz)))).congr
   intro t _
   change weightedMode k H (p.mass:ℝ) (p.slope:ℝ) (p.cost:ℝ) t+2*(k:ℝ)^2*H^k*arealSum M t/t^(k+1)=2*(k:ℝ)^2*H^k*(areal p t+arealSum M t)/t^(k+1)
   unfold weightedMode areal;ring
theorem vertex_bound(M:List WAtom)(k:ℕ)(H t:ℚ)(h:0 ≤ H)(p:0<t)(m:∀z∈M,0 ≤ z.mass):
 2*(k:ℝ)^2*(H:ℝ)^k*arealSum M (t:ℝ)/(t:ℝ)^(k+1) ≤ 2*(k:ℝ)^2*(vertexPrice M k H t:ℝ):=by
 have upper:=atom_sum_upper M m t
 have rat:=ceilPrice_ge ((H/t)^k/t*atomHiSum M t)
 have pr:0<(t:ℝ):=by exact_mod_cast p
 have hn:0 ≤ (H:ℝ):=by exact_mod_cast h
 have form:2*(k:ℝ)^2*(H:ℝ)^k*arealSum M (t:ℝ)/(t:ℝ)^(k+1)=2*(k:ℝ)^2*(((H:ℝ)/(t:ℝ))^k/(t:ℝ)*arealSum M (t:ℝ)):=by rw [div_pow,pow_succ];ring
 rw [form];apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply (mul_le_mul_of_nonneg_left upper (div_nonneg (pow_nonneg (div_nonneg hn pr.le) _) pr.le)).trans
 unfold vertexPrice;exact_mod_cast rat
end
end Wick
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem rat_range_cast(v:ℕ→ℚ)(n:ℕ):((((List.range n).map v).sum:ℚ):ℝ)=∑i∈range n,(v i:ℝ):=by
 induction n with
 | zero=> simp
 | succ n ih=> simp [List.range_succ,Finset.sum_range_succ,ih]
theorem arealSum_nonneg(M:List WAtom)(t:ℝ)(p:∀u∈M,0 ≤ u.mass):0 ≤ arealSum M t:=by
 induction M with
 | nil=> simp [arealSum]
 | cons u M ih=>
   have hn:0 ≤ (u.mass:ℝ):=by exact_mod_cast p u (List.mem_cons_self ..)
   exact add_nonneg (mul_nonneg hn (Real.exp_pos _).le) (ih (fun a h=>p a (List.mem_cons_of_mem _ h)))
theorem rational_low(M:List WAtom)(k n:ℕ)(H D0:ℚ){l y:ℝ}{f S:ℝ→ℝ}
 (kp:0<k)(np:0<n)(one:1<H)(dn:0 ≤ D0)(pm:∀p∈M,0 ≤ p.mass)
 (budget:testedTotal M k n H D0<1)(ll:1 ≤ l)(ly:l ≤ y)(yh:y ≤ (H:ℝ))
 (start:1-(D0:ℝ) ≤ f 1)
 (der:∀t∈Icc l y,HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(S ((t/l)^k)-1)-1)/((t/l)^k)^2) ((t/l)^k))
 (cover:∀t∈Icc l y,1-arealSum M t ≤ S ((t/l)^k)):
 0<f ((y/l)^k):=by
 let Z:=rationalMesh H n
 let z:=fun i:ℕ=>(Z i:ℝ)
 let v:=fun i:ℕ=>(vertexPrice M k H (Z i):ℝ)
 let b:=fun i:ℕ=>2*(k:ℝ)^2*v i
 let g:=fun t:ℝ=>2*(k:ℝ)^2*(H:ℝ)^k*arealSum M t/t^(k+1)
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr np
 have hq:0<(n:ℚ):=Nat.cast_pos.mpr np
 have HR:1<(H:ℝ):=by exact_mod_cast one
 have z0:z 0=1:=by simp [z,Z,rationalMesh]
 have zend:z n=(H:ℝ):=by dsimp [z,Z,rationalMesh];push_cast;field_simp [hn.ne'] <;>ring
 have zd(i:ℕ):z (i+1)-z i=((H:ℝ)-1)/n:=by dsimp [z,Z,rationalMesh];push_cast;ring
 have zm:StrictMono z:=strictMono_nat_of_lt_succ (fun i=> sub_pos.mp ((zd i).symm ▸ div_pos (sub_pos.mpr HR) hn))
 have zp(i:ℕ):0<z i:=by have e:=zm.monotone (Nat.zero_le i);rw [z0] at e;exact zero_lt_one.trans_le e
 have ep(i:ℕ):g (z i) ≤ b i:=vertex_bound M k H (Z i) (zero_lt_one.trans one).le (by have q:0<((Z i:ℚ):ℝ):=zp i;exact_mod_cast q) pm
 have bn(i:ℕ):0 ≤ b i:=by
   have a:=arealSum_nonneg M (z i) pm
   exact (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (zero_lt_one.trans HR).le k)) a) (pow_nonneg (zp i).le _)).trans (ep i)
 have area(i:ℕ):trapArea z b i=(k:ℝ)^2*((H:ℝ)-1)/n*(v i+v (i+1)):=by
   unfold trapArea;rw [zd];dsimp only [b];ring
 have sums:∑i∈range n,trapArea z b i=(k:ℝ)^2*((H:ℝ)-1)/n*(∑i∈range n,(v i+v (i+1))):=by
   rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun i _=>area i)
 let V:=fun i:ℕ=>vertexPrice M k H (Z i)
 have rr:((testedTotal M k n H D0:ℚ):ℝ)=((ceilPrice (H^k*D0):ℚ):ℝ)+(k:ℝ)^2*((H:ℝ)-1)/n*(∑i∈range n,(v i+v (i+1))):=by
   change (((ceilPrice (H^k*D0)+(k:ℚ)^2*(H-1)/n*((List.range n).map (fun i=>V i+V (i+1))).sum:ℚ):ℝ))=_
   simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,rat_range_cast];rfl
 have first:(H:ℝ)^k*(D0:ℝ) ≤ ((ceilPrice (H^k*D0):ℚ):ℝ):=by exact_mod_cast ceilPrice_ge (H^k*D0)
 refine clipped_low (S:=S) k n z b kp zm z0 zend ll ly yh bn (fun i _=>ep i) (fine_weight_convex M k (zero_lt_one.trans HR).le pm) der ?_ (by exact_mod_cast dn) start ?_
 · intro t ht
   have h:=cover t ht
   have p:=mul_le_mul_of_nonneg_left (show -arealSum M t ≤ S ((t/l)^k)-1 by linarith only [h]) (show 0 ≤ 2*(k:ℝ)^2*(H:ℝ)^k/t^(k+1) by have tp:0<t:=zero_lt_one.trans_le (ll.trans ht.1);positivity)
   change -(2*(k:ℝ)^2*(H:ℝ)^k*arealSum M t/t^(k+1)) ≤ (H:ℝ)^k*(2*(k:ℝ)^2*(S ((t/l)^k)-1)/t^(k+1))
   calc -(2*(k:ℝ)^2*(H:ℝ)^k*arealSum M t/t^(k+1))=(2*(k:ℝ)^2*(H:ℝ)^k/t^(k+1))*(-arealSum M t):=by ring
        _ ≤ (2*(k:ℝ)^2*(H:ℝ)^k/t^(k+1))*(S ((t/l)^k)-1):=p
        _ = _:=by ring
 · rw [sums];have cap:((testedTotal M k n H D0:ℚ):ℝ)<1:=by exact_mod_cast budget
   linarith only [cap,rr,first]
end Wick
open Real Set Finset
noncomputable section
namespace Wick
theorem fine_log_upper(x h:ℚ)(xp:0<x)(g:x ≤ fineLoVal h):Real.log (x:ℝ) ≤ (h:ℝ):=by
 apply (Real.log_le_iff_le_exp (by exact_mod_cast xp)).mpr
 exact (show (x:ℝ) ≤ (fineLoVal h:ℝ) by exact_mod_cast g).trans (fineLo_real h)
theorem fine_exp_upper(w s B:ℚ)(wp:0 ≤ w)(g:w*fineHiVal s ≤ B){x:ℝ}(xs:x ≤ (s:ℝ)):
 (w:ℝ)*Real.exp x ≤ (B:ℝ):=by
 have z:=(Real.exp_le_exp.mpr xs).trans (fineHi_real s)
 have d:((w*fineHiVal s:ℚ):ℝ) ≤ B:=by exact_mod_cast g
 push_cast at d;exact (mul_le_mul_of_nonneg_left z (by exact_mod_cast wp)).trans d
end Wick
open Real Finset Set
namespace Wick
def pAtoms(k:ℕ)(B BV BA v a wing outer inner:ℚ):List WAtom:=
 [⟨wing,19/16* (k:ℚ),2* (k:ℚ)⟩,⟨outer,B,2* (k:ℚ)⟩,⟨outer,BV,v⟩,⟨inner,B,2* (k:ℚ)⟩,⟨inner,BA,a⟩,⟨3,0,2*(k:ℚ)⟩]
def pAmp(A d:ℚ):ℚ:=A*(1-(3/4:ℚ)^2/d)
noncomputable section
theorem fLoss_price(k:ℕ)(B BV BA v a wing outer inner:ℚ)
 (w:airWing (k:ℝ) ≤ (wing:ℝ))(o:96*(1+1/Real.sqrt k)/(k:ℝ) ≤ (outer:ℝ))(i:32/((k:ℝ)*Real.sqrt k) ≤ (inner:ℝ))(Y:ℝ):
 fLoss (k:ℝ) B BV BA v a Y ≤ arealSum (pAtoms k B BV BA v a wing outer inner) Y:=by
 let K:ℝ:=k
 have x:=mul_le_mul_of_nonneg_right o (add_nonneg (Real.exp_pos (Y*(B:ℝ)-2*K)).le (Real.exp_pos (Y*(BV:ℝ)-(v:ℝ))).le)
 have z:=mul_le_mul_of_nonneg_right i (add_nonneg (Real.exp_pos (Y*(B:ℝ)-2*K)).le (Real.exp_pos (Y*(BA:ℝ)-(a:ℝ))).le)
 have y:=mul_le_mul_of_nonneg_right w (Real.exp_pos ((19/16*Y-2)*K)).le
 unfold fLoss arealSum pAtoms
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,areal,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,mul_zero,zero_mul,zero_sub,add_zero]
 rw [show (19/16*Y-2)*(k:ℝ)=19/16*(k:ℝ)*Y-2*(k:ℝ) by ring] at *
 dsimp only [K] at x z y
 rw [mul_comm (B:ℝ) Y,mul_comm (BV:ℝ) Y,mul_comm (BA:ℝ) Y]
 simp only [neg_mul] at *
 nlinarith only [x,z,y]
theorem fGain_price(k:ℕ)(A d0 d1 P:ℚ)(p:(P:ℝ) ≤ (3/4:ℝ)/((k:ℝ)*Real.sqrt (π*(d1:ℝ))))(Y:ℝ):
 (P:ℝ)*Real.exp ((pAmp A d0:ℝ)*Y-(d1:ℝ)) ≤ fGain k d0 d1 A Y:=by
 unfold pAmp fGain;push_cast;rw [mul_comm Y];exact mul_le_mul_of_nonneg_right p (Real.exp_pos _).le
theorem weight_prices(k:ℕ)(sqL Lg w o i:ℚ)(kp:1 ≤ k)(sl:0< sqL)(ss:sqL^2 ≤ k)(lg:(k:ℚ) ≤ fineLoVal Lg)
 (ww:(3+2*Lg)/sqL ≤ w)(oo:96*(1+1/sqL)/(k:ℚ) ≤ o)(ii:32/((k:ℚ)*sqL) ≤ i):
 airWing (k:ℝ) ≤ (w:ℝ) ∧ 96*(1+1/Real.sqrt k)/(k:ℝ) ≤ (o:ℝ) ∧ 32/((k:ℝ)*Real.sqrt k) ≤ (i:ℝ):=by
 let K:ℝ:=k
 have KR:1 ≤ K:=by dsimp only [K];exact_mod_cast kp
 have Kp:=zero_lt_one.trans_le KR
 have SL:0<(sqL:ℝ):=by exact_mod_cast sl
 have szk:(sqL:ℝ) ≤ Real.sqrt K:=(Real.le_sqrt SL.le Kp.le).mpr (by dsimp only [K];exact_mod_cast ss)
 have lgr:=fine_log_upper (k:ℚ) Lg (by exact_mod_cast (show 0<k by omega)) lg
 simp only [Rat.cast_natCast] at lgr
 have lpos:0 ≤ Real.log K:=Real.log_nonneg KR
 have W:(3+2*(Lg:ℝ))/(sqL:ℝ) ≤ (w:ℝ):=by exact_mod_cast ww
 have O:96*(1+1/(sqL:ℝ))/K ≤ (o:ℝ):=by dsimp only [K];exact_mod_cast oo
 have I:32/(K*(sqL:ℝ)) ≤ (i:ℝ):=by dsimp only [K];exact_mod_cast ii
 constructor
 · change (3+2*Real.log K)/Real.sqrt K ≤ _
   apply le_trans _ W
   exact (div_le_div_of_nonneg_left (by linarith only [lpos]:0 ≤ 3+2*Real.log K) SL szk).trans (div_le_div_of_nonneg_right (by linarith only [lgr]) SL.le)
 constructor
 · apply le_trans _ O;apply div_le_div_of_nonneg_right _ Kp.le
   exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (one_div_le_one_div_of_le SL szk)) (by norm_num)
 · exact (div_le_div_of_nonneg_left (by norm_num:0 ≤ (32:ℝ)) (mul_pos Kp SL) (mul_le_mul_of_nonneg_left szk Kp.le)).trans I
theorem gain_weight(k:ℕ)(d P root:ℚ)(kn:0<k)(dp:0<d)(rp:0<root)
 (sq:piQU*d ≤ root^2)(cap:P*(k:ℚ)*root ≤ 3/4)(pp:0 ≤ P):
 (P:ℝ) ≤ (3/4:ℝ)/((k:ℝ)*Real.sqrt (π*(d:ℝ))):=by
 have dpos:0<(d:ℝ):=by exact_mod_cast dp
 have pk:0<(k:ℝ):=Nat.cast_pos.mpr kn
 have rk:0<(root:ℝ):=by exact_mod_cast rp
 have uu:((piQU:ℝ)*(d:ℝ)) ≤ (root:ℝ)^2:=by exact_mod_cast sq
 have raw:=mul_le_mul_of_nonneg_right arcPi.2 dpos.le
 have rt:Real.sqrt (π*(d:ℝ)) ≤ (root:ℝ):=(Real.sqrt_le_iff).mpr ⟨rk.le,raw.trans uu⟩
 apply (le_div_iff₀ (mul_pos pk (Real.sqrt_pos.mpr (mul_pos Real.pi_pos dpos)))).mpr
 rw [←mul_assoc];apply (mul_le_mul_of_nonneg_left rt (mul_nonneg (by exact_mod_cast pp) pk.le)).trans
 have lift:= (Rat.cast_le (K:=ℝ)).mpr cap
 push_cast at lift;exact lift
end
end Wick
open Real Set Finset
namespace Wick
structure ScalarFrame where
 k:ℕ
 panels:ℕ
 d0:ℚ
 d1:ℚ
 v0:ℚ
 v1:ℚ
 a0:ℚ
 a1:ℚ
 amp:ℚ
 b:ℚ
 bv:ℚ
 ba:ℚ
 logRatio:ℚ
 logK:ℚ
 sqlo:ℚ
 sqhi:ℚ
 denGain:ℚ
 gWeight:ℚ
 wing:ℚ
 outer:ℚ
 inner:ℚ
 H:ℚ
deriving Repr
def valK(p:ScalarFrame):ℚ:=p.k
def fee(p:ScalarFrame):ℚ:=6*p.sqhi*fineHiVal (1/2-valK p)
def pSlope(p:ScalarFrame):ℚ:=p.amp*(1-(3/4:ℚ)^2/p.d0)
def pList(p:ScalarFrame):List WAtom:=
 [⟨p.wing,19/16*valK p,2*valK p⟩,⟨p.outer,p.b,2*valK p⟩,⟨p.outer,p.bv,p.v0⟩,⟨p.inner,p.b,2*valK p⟩,⟨p.inner,p.ba,p.a0⟩,⟨3,0,2*valK p⟩]
def basePrc(p:ScalarFrame):Prop:=
 0<p.k ∧ 0<p.panels ∧ 1<p.H ∧ 0<p.amp ∧ 0<p.sqlo ∧ 0<p.sqhi ∧ 0<p.denGain ∧ 0 ≤ p.gWeight ∧
 p.sqlo^2 ≤ valK p ∧ valK p ≤ p.sqhi^2 ∧ valK p ≤ fineLoVal p.logK ∧
 (3+2*p.logK)/p.sqlo ≤ p.wing ∧ 96*(1+1/p.sqlo)/valK p ≤ p.outer ∧ 32/(valK p*p.sqlo) ≤ p.inner ∧
 piQU*p.d1 ≤ p.denGain^2 ∧ p.gWeight*valK p*p.denGain ≤ 3/4 ∧ 0 ≤ p.wing ∧ 0 ≤ p.outer ∧ 0 ≤ p.inner
def axPrc(p:ScalarFrame):Prop:=
 0<p.d0 ∧ p.d1 ≤ 4*valK p ∧ 4*(3/4:ℚ)^2*valK p ≤ p.d0 ∧ 3*valK p ≤ p.v0 ∧ p.a1 ≤ p.d0-3/4 ∧ valK p ≤ p.b ∧
 (4*valK p+1)/(4*valK p+1-p.d1) ≤ fineLoVal p.logRatio ∧
 p.amp*fineHiVal ((2*valK p-p.d0+p.logRatio)/(2*valK p)) ≤ p.b ∧
 p.b*fineHiVal ((p.v1-2*valK p)/(2*valK p)) ≤ p.bv ∧ p.b*fineHiVal ((p.a1-2*valK p)/(2*valK p)) ≤ p.ba
def highPrc(p:ScalarFrame):Prop:=
 p.b ≤ pSlope p ∧ p.bv ≤ pSlope p ∧ p.ba ≤ pSlope p ∧ 19/16*valK p ≤ pSlope p ∧
 1/(2*valK p) ≤ p.gWeight*fineLoVal (pSlope p*p.H-p.d1)-atomHiSum (pList p) p.H
def lowPrc(p:ScalarFrame):Prop:=testedTotal (pList p) p.k p.panels p.H (fee p)<1
instance (p:ScalarFrame):Decidable (basePrc p):=by unfold basePrc;infer_instance
instance (p:ScalarFrame):Decidable (axPrc p):=by unfold axPrc;infer_instance
instance (p:ScalarFrame):Decidable (highPrc p):=by unfold highPrc;infer_instance
instance (p:ScalarFrame):Decidable (lowPrc p):=by unfold lowPrc;infer_instance
end Wick
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
structure ActualWindow(m:ℕ)(p:ScalarFrame) where
 vlo:(p.v0:ℝ) ≤ hcut (m+3) (m+1)
 vhi:hcut (m+3) (m+1) ≤ (p.v1:ℝ)
 alo:(p.a0:ℝ) ≤ gLeft (m+1)
 ahi:gLeft (m+1) ≤ (p.a1:ℝ)
 d:ℝ
 dm:d∈Ioo (gLeft (m+1)) (gRight (m+1))
 dl:(p.d0:ℝ) ≤ d
 du:d ≤ (p.d1:ℝ)
 der:(Polynomial.derivative (gammaPoly (m+3))).eval d=0
 peak:(p.amp:ℝ) ≤ ampP (gammaRoot (m+3)) d
end Wick
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem pMass_nonneg(p:ScalarFrame)(b:basePrc p):∀z∈pList p,0 ≤ z.mass:=by
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ww,wo,wi⟩:=b
 intro z hz
 simp only [pList,List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
 all_goals first | exact ww | exact wo | exact wi | norm_num
theorem frame_loss_rate(p:ScalarFrame)(base:basePrc p)(t:ℝ):
 fLoss p.k p.b p.bv p.ba p.v0 p.a0 t ≤ arealSum (pList p) t:=by
 obtain ⟨kd,np,hp,amp,sl,sh,dpos,pn,slo,shu,lg,ww,wo,wi,dsq,gg,wn,on,inn⟩:=base
 obtain ⟨w,o,i⟩:=weight_prices p.k p.sqlo p.logK p.wing p.outer p.inner (by omega) sl slo lg ww wo wi
 exact fLoss_price p.k p.b p.bv p.ba p.v0 p.a0 p.wing p.outer p.inner w o i t
theorem frame_gain_positive(p:ScalarFrame)(base:basePrc p)(dp:0<p.d1)(t:ℝ):
 (p.gWeight:ℝ)*Real.exp ((pSlope p:ℝ)*t-(p.d1:ℝ)) ≤ fGain p.k p.d0 p.d1 p.amp t:=by
 obtain ⟨kd,np,hp,amp,sl,sh,dpos,pn,slo,shu,lg,ww,wo,wi,dsq,gg,wn,on,inn⟩:=base
 exact fGain_price p.k p.amp p.d0 p.d1 p.gWeight (gain_weight p.k p.d1 p.gWeight p.denGain kd dp dpos dsq gg pn) t
theorem frame_threshold(p:ScalarFrame)(base:basePrc p)(high:highPrc p)(dp:0<p.d1):
 1/(2*(p.k:ℝ)) ≤ fGain p.k p.d0 p.d1 p.amp (p.H:ℝ)-fLoss p.k p.b p.bv p.ba p.v0 p.a0 (p.H:ℝ):=by
 obtain ⟨_,_,_,_,cap⟩:=high
 have a:=frame_gain_positive p base dp (p.H:ℝ)
 have b:=frame_loss_rate p base (p.H:ℝ)
 have up:=atom_sum_upper (pList p) (pMass_nonneg p base) p.H
 have pr:0 ≤ (p.gWeight:ℝ):=by
   obtain ⟨_,_,_,_,_,_,_,pn,_⟩:=base;exact_mod_cast pn
 have gain:=mul_le_mul_of_nonneg_left (fineLo_real (pSlope p*p.H-p.d1)) pr
 have c:((1/(2*valK p):ℚ):ℝ) ≤ ((p.gWeight*fineLoVal (pSlope p*p.H-p.d1)-atomHiSum (pList p) p.H:ℚ):ℝ):=by exact_mod_cast cap
 simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast,valK] at c gain
 linarith only [a,b,up,gain,c]
theorem frame_high_ray(p:ScalarFrame)(base:basePrc p)(high:highPrc p)(dp:0<p.d1){y:ℝ}(h:(p.H:ℝ) ≤ y):
 1/(2*(p.k:ℝ)) ≤ fGain p.k p.d0 p.d1 p.amp y-fLoss p.k p.b p.bv p.ba p.v0 p.a0 y:=by
 have cap:=frame_threshold p base high dp
 obtain ⟨bs,vs,as_,ws,_⟩:=high
 have kd:=base.1
 have B:=(Rat.cast_le (K:=ℝ)).mpr bs
 have V:=(Rat.cast_le (K:=ℝ)).mpr vs
 have A:=(Rat.cast_le (K:=ℝ)).mpr as_
 have W:=(Rat.cast_le (K:=ℝ)).mpr ws
 dsimp only [pSlope,valK] at B V A W;push_cast at B V A W
 exact finite_high_growth (by exact_mod_cast (show 1 ≤ p.k by omega)) h B V A W cap
end Wick
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem fee_upper(p:ScalarFrame)(base:basePrc p):
 6*Real.sqrt (p.k:ℝ)*Real.exp (-rootCenter p.k) ≤ (fee p:ℝ):=by
 obtain ⟨kd,np,hp,amp,sl,sh,dpos,pn,slo,shu,lg,ww,wo,wi,dsq,gg,wn,on,inn⟩:=base
 have shn:0 ≤ (p.sqhi:ℝ):=by exact_mod_cast sh.le
 have ss:Real.sqrt (p.k:ℝ) ≤ (p.sqhi:ℝ):=(Real.sqrt_le_iff).mpr ⟨shn,by exact_mod_cast shu⟩
 have e:=fineHi_real (1/2-valK p)
 have id:((1/2-valK p:ℚ):ℝ)= -rootCenter p.k:=by dsimp [valK,rootCenter];push_cast;ring
 rw [id] at e
 unfold fee;push_cast;apply mul_le_mul (mul_le_mul_of_nonneg_left ss (by norm_num)) e (Real.exp_pos _).le (by positivity)
end Wick
open Real Set Finset OMA.P_mo_507347_R1_H1
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
end
end
end
end
end
end
end

/-! ### RecordGeometryC -/
noncomputable section
open Real Set Finset Polynomial
namespace Wick
def atQ(z c:ℤ):ℚ:=(z:ℚ)/c
@[simp] theorem atQR(z c:ℤ):((atQ z c:ℚ):ℝ)=(z:ℝ)/c:=by simp [atQ]
theorem verify_energy_base(k:ℕ)(kn:0<k){A d0:ℝ}(ap:0<A)
 (score:(A/(k:ℝ))^(2*k)*(4*(k:ℝ)+1) ≤ Real.exp (d0-2*(k:ℝ))):
 A ≤ energyShelf k d0:=by
 let K:ℝ:=k
 have kp:0<K:=Nat.cast_pos.mpr kn
 have n:2*k≠0:=by omega
 have pos:0<4*K+1:=by positivity
 have eq:(Real.exp ((d0-2*K-Real.log (4*K+1))/(2*K)))^(2*k)=Real.exp (d0-2*K)/(4*K+1):=by
   rw [←Real.exp_nat_mul]
   change Real.exp (((2*k:ℕ):ℝ)*_)=_
   push_cast;change Real.exp ((2*K)*((d0-2*K-Real.log (4*K+1))/(2*K)))=_
   rw [show 2*K*((d0-2*K-Real.log (4*K+1))/(2*K))=d0-2*K-Real.log (4*K+1) by field_simp,Real.exp_sub,Real.exp_log pos]
 have pow:(A/K)^(2*k) ≤ (Real.exp ((d0-2*K-Real.log (4*K+1))/(2*K)))^(2*k):=by
   rw [eq];exact (le_div_iff₀ pos).mpr score
 have ratio: A/K ≤ Real.exp ((d0-2*K-Real.log (4*K+1))/(2*K)):=
   (pow_le_pow_iff_left₀ (div_pos ap kp).le (Real.exp_pos _).le n).mp pow
 exact (div_le_iff₀ kp).mp ratio |>.trans_eq (mul_comm _ _)
theorem coarse_peak_gap(m:ℕ)(wide:4 ≤ gRight m-gLeft m):
 ∃d∈Ioo (gLeft m) (gRight m),(derivative (gammaPoly (m+2))).eval d=0 ∧
 gRight m-4 ≤ d ∧ d ≤ gRight m-1 ∧ energyShelf (m+2) d ≤ ampP (gammaRoot (m+2)) d:=by
 obtain ⟨d,hm,cr,amp⟩:=real_energy_peak m
 have ub:=peak_width_one m hm wide cr
 have space:=(gamma_crit_spacing m hm cr).1
 have root:gRight m < 4*((m:ℝ)+2):=by
   have eb:((m+2:ℕ):ℝ)=(m:ℝ)+2:=by push_cast <;>rfl
   rw [←eb];exact gammaRoot_lt_four (m+2) (Fin.last (m+1))
 have dl:gRight m-4 ≤ d:=by
   by_contra! bad
   have f:=mul_le_mul_of_nonneg_right (show 4 ≤ gRight m-d by linarith only [bad]) (show 0 ≤ (m:ℝ)+1 by positivity)
   nlinarith only [f,space,root,bad]
 exact ⟨d,hm,cr,dl,by linarith only [ub],amp⟩
end Wick
end

/-! ### MidrangePilotA -/
noncomputable section
open Real Set Finset
end

/-! ### AffinePivotCoreB -/
section
open Real Finset
namespace Wick
set_option maxHeartbeats 650000 in
structure ANCell where
 lo:ℚ
 hi:ℚ
deriving Repr
set_option maxHeartbeats 650000 in
def anSep(s:ANCell):Prop:=0< s.lo ∨ s.hi<0
set_option maxHeartbeats 650000 in
def anNeg(s:ANCell):ℕ:=if s.hi<0 then 1 else 0
set_option maxHeartbeats 650000 in
instance(s:ANCell):Decidable (anSep s):=by unfold anSep;infer_instance
set_option maxHeartbeats 650000 in
def anX(K:ℚ)(Y:ℤ):ℚ:=4*K-(Y:ℚ)/16
set_option maxHeartbeats 650000 in
def anMargin(K d:ℚ)(Y:ℤ)(l b:ℚ):ℚ:=
  (2-1/l-b)*K+(-(Y:ℚ)/16+2*d-1/2+(d+1/2)/l+(d-1)*b)
set_option maxHeartbeats 650000 in
theorem anMargin_alt(K d:ℚ)(Y:ℤ)(l b:ℚ):anMargin K d Y l b=
 anX K Y-(2*(K-d)+1/2)-(K-d-1/2)/l-(K-d+1)*b:=by
 unfold anMargin anX;simp only [div_eq_mul_inv];ring
set_option maxHeartbeats 650000 in
theorem an_between(L H k s t:ℚ)(a:L≤k)(b:k≤H):
 min (s*L+t) (s*H+t) ≤ s*k+t ∧ s*k+t ≤ max (s*L+t) (s*H+t):=by
 rcases le_total 0 s with p|p
 · have q₁:s*L+t ≤ s*k+t:=by linarith only [mul_le_mul_of_nonneg_left a p]
   have q₂:s*k+t ≤ s*H+t:=by linarith only [mul_le_mul_of_nonneg_left b p]
   exact ⟨(min_le_left (s*L+t) (s*H+t)).trans q₁,q₂.trans (le_max_right (s*L+t) (s*H+t))⟩
 · have q₁:s*H+t ≤ s*k+t:=by linarith only [mul_le_mul_of_nonpos_left b p]
   have q₂:s*k+t ≤ s*L+t:=by linarith only [mul_le_mul_of_nonpos_left a p]
   exact ⟨(min_le_right (s*L+t) (s*H+t)).trans q₁,q₂.trans (le_max_left (s*L+t) (s*H+t))⟩
set_option maxHeartbeats 650000 in
def anStepOK(L H d:ℚ)(Y:ℤ)(s z:ANCell):Prop:=
 anSep s ∧ anSep z ∧ 0≤anMargin L d Y s.lo z.lo ∧ 0≤anMargin H d Y s.lo z.lo ∧
 anMargin L d Y s.hi z.hi≤0 ∧ anMargin H d Y s.hi z.hi≤0
set_option maxHeartbeats 650000 in
instance(L H d:ℚ)(Y:ℤ)(s z:ANCell):Decidable (anStepOK L H d Y s z):=by unfold anStepOK;infer_instance
set_option maxHeartbeats 650000 in
structure ANState(x:ℚ)(n:ℕ)(s:ANCell)(t:ℕ):Prop where
 prev:jacTape x n≠0
 cur:jacTape x (n+1)≠0
 low:s.lo*((n:ℚ)+1) ≤ jQ x n
 high:jQ x n ≤ s.hi*((n:ℚ)+1)
 count:jtail (n+1) (x:ℝ)=t
set_option maxHeartbeats 650000 in
theorem anAdvance(L H k d:ℚ)(Y:ℤ)(n t:ℕ)(s z:ANCell)(x0:0≤anX k Y)
 (lk:L≤k)(kh:k≤H)(nd:(n:ℚ)+1=k-d)(st:ANState (anX k Y) n s t)(ok:anStepOK L H d Y s z):
 ANState (anX k Y) (n+1) z (t+anNeg z):=by
 let x:=anX k Y
 have p:0<(n:ℚ)+1:=by positivity
 obtain ⟨sp,zp,ll,lh,ul,uh⟩:=ok
 have ml:0≤anMargin k d Y s.lo z.lo:=(le_min ll lh).trans (an_between L H k _ _ lk kh).1
 have mh:anMargin k d Y s.hi z.hi≤0:=(an_between L H k _ _ lk kh).2.trans (max_le ul uh)
 rw [anMargin_alt,←nd] at ml mh
 have iv:=riccati_mono (A:=jA x (n+1)) (jBnn (n+1)) st.low st.high
    (sp.imp (fun h=> mul_pos h p) (fun h=> mul_neg_of_neg_of_pos h p))
 have un(y:ℚ):riccati (jA x (n+1)) (jB (n+1)) (y*((n:ℚ)+1))=
   x-(2*((n:ℚ)+1)+1/2)-((n:ℚ)+1-1/2)/y:=by
   unfold riccati jA jB;push_cast;rw [mul_comm y _,mul_div_mul_left _ _ p.ne']
 have step:=jQstep x n st.prev st.cur
 rw [←step,un,un] at iv
 have low:z.lo*((n:ℚ)+1+1)≤jQ x (n+1):=by dsimp only [x] at iv;linarith only [iv.1,ml]
 have high:jQ x (n+1)≤z.hi*((n:ℚ)+1+1):=by dsimp only [x] at iv;linarith only [iv.2,mh]
 have pp:0<(n:ℚ)+1+1:=by positivity
 have non:jQ x (n+1)≠0:=zp.elim (fun h=>(lt_of_lt_of_le (mul_pos h pp) low).ne') (fun h=>(lt_of_le_of_lt high (mul_neg_of_neg_of_pos h pp)).ne)
 have nxt:jacTape x (n+1+1)≠0:=by intro q;exact non (by simp [jQ,q])
 refine ⟨st.cur,nxt,by simpa using low,by simpa using high,?_⟩
 have cc:=jac_count_step x x0 (n+1) st.cur nxt
 rw [st.count] at cc
 by_cases zh:z.hi<0
 · have q:=high.trans_lt (mul_neg_of_neg_of_pos zh pp);simpa only [anNeg,zh,q,if_true] using cc
 · have q:¬jQ x (n+1)<0:=not_lt.mpr ((mul_pos (zp.resolve_right zh) pp).le.trans low)
   simpa only [anNeg,zh,q,if_false] using cc
end Wick
end

/-! ### AffinePivotPathA -/
section
open Real Finset
namespace Wick
def anSeedMargin(K d:ℚ)(Y:ℤ)(u:ℚ):ℚ:=(u-2)*K+((Y:ℚ)/16-3/2-(2+u)*d)
theorem anSeedAlt(K d:ℚ)(Y:ℤ)(u:ℚ):anSeedMargin K d Y u=u*(K-d)-(anX K Y-(2*(K-d)-3/2)):=by
 unfold anSeedMargin anX;ring
def anSeedOK(L H d:ℚ)(Y:ℤ)(s:ANCell):Prop:=
 s.lo≤1 ∧ (Y:ℚ)≤64*d ∧ 0≤anSeedMargin L d Y s.hi ∧ 0≤anSeedMargin H d Y s.hi
instance(L H d:ℚ)(Y:ℤ)(s:ANCell):Decidable (anSeedOK L H d Y s):=by unfold anSeedOK;infer_instance
theorem anSeedState(L H K d:ℚ)(Y:ℤ)(n:ℕ)(s:ANCell)(lk:L≤K)(kh:K≤H)
 (en:(n:ℚ)+1=K-d)(ok:anSeedOK L H d Y s):0≤anX K Y ∧ ANState (anX K Y) n s 0:=by
 obtain ⟨sl,g,ll,hh⟩:=ok
 have pos:0<(n:ℚ)+1:=by positivity
 have gate:4*((n+1:ℕ):ℚ)≤anX K Y:=by unfold anX;push_cast;linarith only [g,en]
 have seed:=jprefix (anX K Y) n gate
 have sm:0≤anSeedMargin K d Y s.hi:=(le_min ll hh).trans (an_between L H K _ _ lk kh).1
 rw [anSeedAlt,←en] at sm
 have a:=mul_le_mul_of_nonneg_right sl pos.le
 have l:=seed.2.2.1;have h:=seed.2.2.2;push_cast at l h gate
 exact ⟨by linarith only [pos,gate],seed.1.ne',seed.2.1.ne',by linarith only [a,l],by linarith only [sm,h],jpfx_count n _ (by simpa using gate)⟩
def anPathCheck(L H:ℚ)(Y:ℤ):ℕ→ANCell→List ANCell→Bool
 | d,_,[]=>decide (d=0)
 | d,s,z::xs=>decide (0<d ∧ anStepOK L H d Y s z) && anPathCheck L H Y (d-1) z xs
def anHits(xs:List ANCell):ℕ:=(xs.map anNeg).sum
theorem anPathSound(L H:ℕ)(Y:ℤ)(k:ℕ)(lk:L≤k)(kh:k≤H)(xp:0≤anX k Y)(xs:List ANCell)
 (n d t:ℕ)(s:ANCell)(en:n+1+d=k)(st:ANState (anX k Y) n s t)(ok:anPathCheck L H Y d s xs=true):
 jtail k ((anX k Y:ℚ):ℝ)=t+anHits xs:=by
 induction xs generalizing n d t s with
 | nil=>
   have zero:d=0:=of_decide_eq_true ok
   have eq:n+1=k:=by omega
   simpa [eq,anHits] using st.count
 | cons z xs ih=>
   simp only [anPathCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨dp,step⟩,rest⟩:=ok
   have er:(n:ℚ)+1+(d:ℚ)=(k:ℚ):=by exact_mod_cast en
   have nx:=anAdvance (L:ℚ) (H:ℚ) (k:ℚ) (d:ℚ) Y n t s z xp (by exact_mod_cast lk) (by exact_mod_cast kh) (by linarith only [er]) st step
   have q:=ih (n+1) (d-1) (t+anNeg z) z (by omega) nx rest
   simpa [anHits,Nat.add_assoc] using q
structure ANCert where
 d:ℕ
 seed:ANCell
 steps:List ANCell
deriving Repr
def anCertOK(L H:ℕ)(Y:ℤ)(c:ANCert):Bool:=
 decide (c.d<L ∧ anSeedOK L H c.d Y c.seed) && anPathCheck L H Y c.d c.seed c.steps
theorem anCertSound(L H k:ℕ)(Y:ℤ)(c:ANCert)(lk:L≤k)(kh:k≤H)(ok:anCertOK L H Y c=true):
 jtail k ((anX k Y:ℚ):ℝ)=anHits c.steps:=by
 simp only [anCertOK,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨⟨lt,seed⟩,rc⟩:=ok
 let n:=k-c.d-1
 have en:n+1+c.d=k:=by dsimp only [n];omega
 have er:(n:ℚ)+1+(c.d:ℚ)=(k:ℚ):=by exact_mod_cast en
 have s:=anSeedState (L:ℚ) (H:ℚ) (k:ℚ) (c.d:ℚ) Y n c.seed (by exact_mod_cast lk) (by exact_mod_cast kh) (by linarith only [er]) seed
 simpa using anPathSound L H Y k lk kh s.1 c.steps n c.d 0 c.seed en s.2 rc
end Wick
end

/-! ### AffineWordC -/
section
namespace Wick
def awQ(s:ℤ):ℚ:=(s:ℚ)/67108864
def awCell(w:WordCell):ANCell:=⟨awQ w.lo,awQ w.hi⟩
def awM(k d y s z:ℤ):ℤ:=
 s*((67108864:ℤ)*(32*k+32*d-8-y)-16*(k-d+1)*z)-(67108864:ℤ)^2*(16*k-16*d-8)
theorem awMeq(k d y s z:ℤ)(h:s≠0):
 (s*awM k d y s z:ℚ)=16*67108864*(s:ℚ)^2*anMargin k d y (awQ s) (awQ z):=by
 have p:(s:ℚ)≠0:=by exact_mod_cast h
 rw [anMargin_alt];unfold awM awQ anX;push_cast;field_simp [p]  <;> ring
theorem awGE(k d y s z:ℤ)(h:s≠0)(w:0 ≤ s*awM k d y s z):0 ≤ anMargin k d y (awQ s) (awQ z):=by
 have eq:=awMeq k d y s z h
 have v:(0:ℚ) ≤ s*awM k d y s z:=by exact_mod_cast w
 rw [eq] at v
 have p:(s:ℚ)≠0:=by exact_mod_cast h
 have fac:0 < (16:ℚ)*67108864*(s:ℚ)^2:=by positivity
 by_contra! neg;exact (not_lt_of_ge v) (mul_neg_of_pos_of_neg fac neg)
theorem awLE(k d y s z:ℤ)(h:s≠0)(w:s*awM k d y s z ≤ 0):anMargin k d y (awQ s) (awQ z) ≤ 0:=by
 have eq:=awMeq k d y s z h
 have v:(s:ℚ)*awM k d y s z ≤ 0:=by exact_mod_cast w
 rw [eq] at v
 have p:(s:ℚ)≠0:=by exact_mod_cast h
 have fac:0 < (16:ℚ)*67108864*(s:ℚ)^2:=by positivity
 by_contra! pos;exact (not_lt_of_ge v) (mul_pos fac pos)
def awT(L H d:ℕ)(Y:ℤ)(s z:WordCell):Prop:=
 (0 < s.lo ∨ s.hi < 0) ∧ (0 < z.lo ∨ z.hi < 0) ∧ s.lo≠0 ∧ s.hi≠0 ∧
 0 ≤ s.lo*awM L d Y s.lo z.lo ∧ 0 ≤ s.lo*awM H d Y s.lo z.lo ∧
 s.hi*awM L d Y s.hi z.hi ≤ 0 ∧ s.hi*awM H d Y s.hi z.hi ≤ 0
instance(L H d:ℕ)(Y:ℤ)(s z:WordCell):Decidable (awT L H d Y s z):=by unfold awT;infer_instance
theorem awTSound(L H d:ℕ)(Y:ℤ)(s z:WordCell)(ok:awT L H d Y s z):anStepOK L H d Y (awCell s) (awCell z):=by
 obtain ⟨sp,zp,l,h,ll,lh,ul,uh⟩:=ok
 have sep(v:WordCell)(hs:0 < v.lo ∨ v.hi < 0):anSep (awCell v):=
   hs.imp (fun g=>div_pos (by exact_mod_cast g) (by norm_num)) (fun g=>div_neg_of_neg_of_pos (by exact_mod_cast g) (by norm_num))
 refine ⟨sep s sp,sep z zp,?_,?_,?_,?_⟩
 · simpa [awCell] using awGE L d Y _ _ l ll
 · simpa [awCell] using awGE H d Y _ _ l lh
 · simpa [awCell] using awLE L d Y _ _ h ul
 · simpa [awCell] using awLE H d Y _ _ h uh
def awPath(L H:ℕ)(Y:ℤ):ℕ→WordCell→List WordCell→Bool
 | d,_,[]=>decide (d=0)
 | d,s,z::xs=>decide (0 < d ∧ awT L H d Y s z) && awPath L H Y (d-1) z xs
theorem awPSound(L H:ℕ)(Y:ℤ)(d:ℕ)(s:WordCell)(xs:List WordCell)(ok:awPath L H Y d s xs=true):
 anPathCheck L H Y d (awCell s) (xs.map awCell)=true:=by
 induction xs generalizing d s with
 | nil=>exact ok
 | cons z xs ih=>
   simp only [awPath,Bool.and_eq_true,decide_eq_true_eq] at ok
   simp only [List.map_cons,anPathCheck,Bool.and_eq_true,decide_eq_true_eq]
   exact ⟨⟨ok.1.1,awTSound _ _ _ _ _ _ ok.1.2⟩,ih _ _ ok.2⟩
end Wick
end

/-! ### AffineAutoB -/
section
namespace Wick
def awD:ℤ:=67108864
def awFloor(p q:ℤ):ℤ:=if q<0 then (-p)/(-q) else p/q
def awCeil(p q:ℤ):ℤ:= -awFloor (-p) q
def awNum(k d Y s:ℤ):ℤ:=awD*((32*k+32*d-8-Y)*s-awD*(16*k-16*d-8))
def awDen(k d s:ℤ):ℤ:=16*(k-d+1)*s
def awNext(L H d:ℕ)(Y:ℤ)(s:WordCell):WordCell:=
 let lo:=fun k:ℤ=>awFloor (awNum k d Y s.lo) (awDen k d s.lo)
 let hi:=fun k:ℤ=>awCeil (awNum k d Y s.hi) (awDen k d s.hi)
 ⟨min (lo L) (lo H),max (hi L) (hi H)⟩
def awSeed(L H d:ℕ)(Y:ℤ):WordCell:=
 let hi:=fun k:ℤ=>awCeil (awD*(32*(k-d)+64*d-Y+24)) (16*(k-d))
 ⟨awD,max (hi L) (hi H)⟩
def awProg(L H:ℕ)(Y:ℤ):ℕ→WordCell→List WordCell
 | 0,_=>[]
 | d+1,s=>let z:=awNext L H (d+1) Y s;z::awProg L H Y d z
def awAutoCheck(L H:ℕ)(Y:ℤ)(d c:ℕ):Prop:=
 let seed:=awSeed L H d Y
 let xs:=awProg L H Y d seed
 d<L ∧ anSeedOK L H d Y (awCell seed) ∧ awPath L H Y d seed xs=true ∧
 anHits (xs.map awCell)=c
theorem awAutoSound(L H k:ℕ)(Y:ℤ)(d c:ℕ)(lk:L  ≤  k)(kh:k  ≤  H)(ok:awAutoCheck L H Y d c):
 jtail k ((anX k Y:ℚ):ℝ)=c:=by
 let s:=awSeed L H d Y
 let xs:=awProg L H Y d s
 obtain ⟨lt,seed,p,hits⟩:=ok
 let C:ANCert:=⟨d,awCell s,xs.map awCell⟩
 have v:anCertOK L H Y C=true:=by
  change (decide (d<L ∧ anSeedOK L H d Y (awCell s)) && anPathCheck L H Y d (awCell s) (xs.map awCell))=true
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨lt,seed⟩,awPSound _ _ _ _ s xs p⟩
 exact (anCertSound _ _ k _ C lk kh v).trans hits
end Wick
end

/-! ### AffineFrameA -/
noncomputable section
open Real Set Finset Polynomial
namespace Wick
structure ANEdges where
 vl:ℤ
 vu:ℤ
 al:ℤ
 au:ℤ
 bl:ℤ
 bu:ℤ
deriving Repr
def ANFacts(k:ℕ)(e:ANEdges):Prop:=
 jtail k ((anX k e.vl:ℚ):ℝ)=3 ∧ jtail k ((anX k e.vu:ℚ):ℝ)=2 ∧
 jtail k ((anX k e.al:ℚ):ℝ)=2 ∧ jtail k ((anX k e.au:ℚ):ℝ)=1 ∧
 jtail k ((anX k e.bl:ℚ):ℝ)=1 ∧ jtail k ((anX k e.bu:ℚ):ℝ)=0
def anFrameGeom(p:ScalarFrame)(e:ANEdges):Prop:=
 p.v0≤anX p.k e.vl ∧ anX p.k e.vu≤p.v1 ∧ p.a0≤anX p.k e.al ∧ anX p.k e.au≤p.a1 ∧
 4≤anX p.k e.bl-anX p.k e.au ∧ p.d0≤anX p.k e.bl-4 ∧ anX p.k e.bu-1≤p.d1 ∧ 0<p.amp ∧
 (p.amp/(p.k:ℚ))^(2*p.k)*(4*(p.k:ℚ)+1)≤fineLoVal (p.d0-2*(p.k:ℚ))
instance(p:ScalarFrame)(e:ANEdges):Decidable (anFrameGeom p e):=by unfold anFrameGeom;infer_instance
theorem anWindow(m:ℕ)(p:ScalarFrame)(hk:p.k=m+3)(e:ANEdges)(f:ANFacts p.k e)(ok:anFrameGeom p e):Nonempty (ActualWindow m p):=by
 obtain ⟨v0,v1,a0,a1,bl,bu⟩:=f
 obtain ⟨vl,vu,al,au,wide,fl,fu,ap,sc⟩:=ok
 rw [hk] at v0 v1 a0 a1 bl bu
 have v:=quantile_of_counts (k:=m+3) (⟨m,by omega⟩:Fin (m+3)) (l:=((anX (m+3:ℕ) e.vl:ℚ):ℝ)) (u:=((anX (m+3:ℕ) e.vu:ℚ):ℝ)) (by rw [v0];dsimp;omega) (by rw [v1];dsimp;omega)
 have a:=quantile_of_counts (k:=m+3) (⟨m+1,by omega⟩:Fin (m+3)) (l:=((anX (m+3:ℕ) e.al:ℚ):ℝ)) (u:=((anX (m+3:ℕ) e.au:ℚ):ℝ)) (by rw [a0];dsimp;omega) (by rw [a1];dsimp;omega)
 have b:=quantile_of_counts (k:=m+3) (⟨m+2,by omega⟩:Fin (m+3)) (l:=((anX (m+3:ℕ) e.bl:ℚ):ℝ)) (u:=((anX (m+3:ℕ) e.bu:ℚ):ℝ)) (by rw [bl];dsimp;omega) (by rw [bu];dsimp;omega)
 rw [←hcut_succ (k:=m+3) (j:=m) (by omega)] at v
 change gLeft (m+1)∈Set.Icc _ _ at a
 change gRight (m+1)∈Set.Icc _ _ at b
 have castQ{x y:ℚ}(h:x≤y):(x:ℝ)≤(y:ℝ):=by exact_mod_cast h
 rw [hk] at vl vu al au wide fl fu
 have w':=castQ wide;have l':=castQ fl;have u':=castQ fu
 simp only [Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one] at w' l' u'
 have w:4≤gRight (m+1)-gLeft (m+1):=by linarith only [w',b.1,a.2]
 obtain ⟨d,dm,cr,dl,du,amp⟩:=coarse_peak_gap (m+1) w
 have dl':(p.d0:ℝ)≤d:=by linarith only [dl,l',b.1]
 have du':d≤(p.d1:ℝ):=by linarith only [du,u',b.2]
 have sco:=(castQ sc).trans (fineLo_real (p.d0-2*(p.k:ℚ)))
 push_cast at sco;rw [hk] at sco
 have g:=verify_energy_base (m+3) (by omega) (show 0<(p.amp:ℝ) by exact_mod_cast ap) sco
 exact ⟨⟨(castQ vl).trans v.1,v.2.trans (castQ vu),(castQ al).trans a.1,a.2.trans (castQ au),d,dm,dl',du',cr,g.trans ((energyShelf_mono _ (by omega) dl').trans amp)⟩⟩
def anFrameCheck(p:ScalarFrame)(e:ANEdges):Prop:=
 anFrameGeom p e ∧ basePrc p ∧ axPrc p ∧ highPrc p ∧ lowPrc p
instance(p:ScalarFrame)(e:ANEdges):Decidable (anFrameCheck p e):=by unfold anFrameCheck;infer_instance
end Wick
end

/-! ### PivotDerivativeC -/
section
open Real Finset
namespace Wick
def pivotBase(n g:ℕ)(b:ℤ):ℕ:=max 1 ((min (n+1) (b/64).toNat)-g)
def pivotDerSign(n g:ℕ)(b:ℤ)(pos:Bool):Bool:=
 let m:=pivotBase n g b
 match jWalk (m-1) 16777216 b 16 (n+1-m) with
 | none=>false
 | some (w,t)=>decide (64*(m:ℤ) ≤ b ∧ m ≤ n+1 ∧ t=1 ∧ w.hi<0 ∧
   if pos then 0<2*w.lo+(2*(n:ℤ)+1)*16777216 else 2*w.hi+(2*(n:ℤ)+1)*16777216<0)
theorem jDerRatio(n:ℕ)(b:ℤ)(nz:jacTape ((b:ℚ)/16) n≠0):
 (jDSign b 16 n:ℚ)=(32:ℚ)^n*16*jacTape ((b:ℚ)/16) n*(2*jQ ((b:ℚ)/16) n+(2*(n:ℚ)+1)):=by
 have a:=jcInt_eval b 16 (by decide) n
 unfold jDSign;push_cast;rw [a.1,a.2];unfold jQ;push_cast;field_simp [nz];ring
theorem pivotDerSound(n g:ℕ)(b:ℤ)(pos:Bool)(h:pivotDerSign n g b pos=true):
 if pos then 0<jDSign b 16 n else jDSign b 16 n<0:=by
 let m:=pivotBase n g b
 have pm:1 ≤ m:=le_max_left _ _
 unfold pivotDerSign at h
 change (match jWalk (m-1) 16777216 b 16 (n+1-m) with
  | none=>false
  | some (w,t)=>decide (64*(m:ℤ) ≤ b ∧ m ≤ n+1 ∧ t=1 ∧ w.hi<0 ∧
   if pos then 0<2*w.lo+(2*(n:ℤ)+1)*16777216 else 2*w.hi+(2*(n:ℤ)+1)*16777216<0))=true at h
 cases jj:jWalk (m-1) 16777216 b 16 (n+1-m) with
 | none=> simp [jj] at h
 | some s=>
  obtain ⟨w,t⟩:=s;simp only [jj,decide_eq_true_eq] at h
  obtain ⟨bnd,mn,rfl,wh,sg⟩:=h
  let x:ℚ:=(b:ℚ)/16
  have mp:m-1+1=m:=by omega
  have gate:4*((m-1+1:ℕ):ℚ) ≤ (b:ℚ)/16:=by
   rw [mp];apply (le_div_iff₀ (by norm_num:0<(16:ℚ))).mpr
   have r:(64:ℚ)*(m:ℚ) ≤ b:=by exact_mod_cast bnd
   linarith only [r]
  have s:=jWalk_sound (m-1) 16777216 b 16 (by decide) (by decide) gate (n+1-m) w 1 jj
  dsimp only at s
  rw [show m-1+(n+1-m)=n by omega] at s
  obtain ⟨nz,nnz,box,count⟩:=s
  have xp:0 ≤ x:=by dsimp only [x];apply div_nonneg _ (by norm_num);exact_mod_cast (show 0 ≤ b by omega)
  have r:=jtail_sign (n+1) (x:ℝ)
  change jtail (n+1) (x:ℝ)=1 at count
  change jacTape x n≠0 at nz;change jacTape x (n+1)≠0 at nnz;change containsQ 16777216 w (jQ x n) at box
  rw [count,pow_one,←jacTape_real x xp] at r
  have nnzR:((jacTape x (n+1):ℚ):ℝ)≠0:=by exact_mod_cast nnz
  have neg:jacTape x (n+1)<0:=by
   have q:=abs_pos.mpr nnzR
   exact_mod_cast (show ((jacTape x (n+1):ℚ):ℝ)<0 by linarith only [q,r])
  have hq:jQ x n<0:=box.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast wh) (by norm_num))
  have pp:0<jacTape x n:=by
   by_contra! bad;apply (not_le.mpr hq);unfold jQ;rw [←neg_div_neg_eq];exact div_nonneg (neg_nonneg.mpr neg.le) (neg_nonneg.mpr bad)
  have plus:0<(32:ℚ)^n*16*jacTape x n:=by positivity
  have eq:=jDerRatio n b nz
  change (jDSign b 16 n:ℚ)=(32:ℚ)^n*16*jacTape x n*(2*jQ x n+(2*(n:ℚ)+1)) at eq
  have lo:(w.lo:ℚ) ≤ (jQ x n:ℚ)*16777216:=by exact (div_le_iff₀ (by norm_num)).mp box.1
  have hi:(jQ x n:ℚ)*16777216 ≤ w.hi:=by exact (le_div_iff₀ (by norm_num)).mp box.2
  cases pos with
  | false=>
   have sg':(2:ℚ)*w.hi+(2*(n:ℚ)+1)*16777216<0:=by exact_mod_cast sg
   have z:2*jQ x n+(2*(n:ℚ)+1)<0:=by linarith only [sg',hi]
   exact_mod_cast (eq.trans_lt (mul_neg_of_pos_of_neg plus z))
  | true=>
   have sg':(0:ℚ)<2*w.lo+(2*(n:ℚ)+1)*16777216:=by exact_mod_cast sg
   have z:0<2*jQ x n+(2*(n:ℚ)+1):=by linarith only [sg',lo]
   exact_mod_cast ((mul_pos plus z).trans_eq eq.symm)
end Wick
end

/-! ### AffineCenterA -/
noncomputable section
open Real Set Finset Polynomial
namespace Wick
structure ANPoint where
 w:ℤ
 A:ℤ
 D:ℤ
deriving Repr
def anPointGeom(p:ScalarFrame)(e:ANEdges)(s:ANPoint):Prop:=
 p.v0≤anX p.k e.vl ∧ anX p.k e.vu≤p.v1 ∧ p.a0≤anX p.k e.al ∧ anX p.k e.au≤p.a1 ∧
 1< s.w ∧ 0< s.D ∧ 0< s.A ∧ anX p.k e.au≤atQ (s.w-1) 16 ∧ atQ (s.w+1) 16≤anX p.k e.bl ∧
 p.d0≤atQ (s.w-1) 16 ∧ atQ (s.w+1) 16≤p.d1 ∧ p.amp≤atQ s.A s.D ∧
 pivotDerSign (p.k-1) 24 (s.w-1) false=true ∧ pivotDerSign (p.k-1) 24 (s.w+1) true=true ∧
 (s.A*32)^p.k ≤ -(jcInt s.w 16 p.k).1*s.D^p.k
instance(p:ScalarFrame)(e:ANEdges)(s:ANPoint):Decidable (anPointGeom p e s):=by unfold anPointGeom;infer_instance
theorem anPointWindow(m:ℕ)(p:ScalarFrame)(hk:p.k=m+3)(e:ANEdges)(f:ANFacts p.k e)(s:ANPoint)(ok:anPointGeom p e s):Nonempty (ActualWindow m p):=by
 obtain ⟨v0,v1,a0,a1,bl,bu⟩:=f
 obtain ⟨vl,vu,al,au,wp,dp,ap,l,r,fl,fu,fa,d1,d2,amp⟩:=ok
 rw [hk] at v0 v1 a0 a1 bl bu
 have v:=quantile_of_counts (k:=m+3) (⟨m,by omega⟩:Fin (m+3)) (l:=((anX (m+3:ℕ) e.vl:ℚ):ℝ)) (u:=((anX (m+3:ℕ) e.vu:ℚ):ℝ)) (by rw [v0];dsimp;omega) (by rw [v1];dsimp;omega)
 have a:=quantile_of_counts (k:=m+3) (⟨m+1,by omega⟩:Fin (m+3)) (l:=((anX (m+3:ℕ) e.al:ℚ):ℝ)) (u:=((anX (m+3:ℕ) e.au:ℚ):ℝ)) (by rw [a0];dsimp;omega) (by rw [a1];dsimp;omega)
 have b:=quantile_of_counts (k:=m+3) (⟨m+2,by omega⟩:Fin (m+3)) (l:=((anX (m+3:ℕ) e.bl:ℚ):ℝ)) (u:=((anX (m+3:ℕ) e.bu:ℚ):ℝ)) (by rw [bl];dsimp;omega) (by rw [bu];dsimp;omega)
 rw [←hcut_succ (k:=m+3) (j:=m) (by omega)] at v
 change gLeft (m+1)∈Set.Icc _ _ at a
 change gRight (m+1)∈Set.Icc _ _ at b
 have castQ{x y:ℚ}(h:x≤y):(x:ℝ)≤(y:ℝ):=by exact_mod_cast h
 rw [hk] at vl vu al au l r
 have s1:=pivotDerSound _ _ _ false d1
 have s2:=pivotDerSound _ _ _ true d2
 change jDSign (s.w-1) 16 (p.k-1)<0 at s1
 change 0<jDSign (s.w+1) 16 (p.k-1) at s2
 have pos:0<(s.A*32)^p.k:=by positivity
 have nn:(jcInt s.w 16 p.k).1<0:=by
  by_contra! hn
  have bad:=mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (pow_nonneg dp.le p.k)
  exact (not_le.mpr pos) (amp.trans bad)
 rw [←abs_of_neg nn] at amp
 rw [hk,show m+3-1=m+2 by omega] at s1 s2
 rw [hk] at nn amp
 obtain ⟨d,dm,cr,g⟩:=exact_center_bundle (m+2) 16 s.w s.D s.A (by decide) wp dp ap s1 s2 nn amp
 have al':=castQ l;have ub':=castQ r;have fl':=castQ fl;have fu':=castQ fu;have sz':=castQ fa
 simp only [atQR] at al' ub' fl' fu' sz'
 exact ⟨⟨(castQ vl).trans v.1,v.2.trans (castQ vu),(castQ al).trans a.1,a.2.trans (castQ au),d,
  ⟨lt_of_le_of_lt (a.2.trans al') dm.1,lt_of_lt_of_le dm.2 (ub'.trans b.1)⟩,
  fl'.trans dm.1.le,dm.2.le.trans fu',cr,sz'.trans g⟩⟩
def anPointCheck(p:ScalarFrame)(e:ANEdges)(z:ANPoint):Prop:=
 anPointGeom p e z ∧ basePrc p ∧ axPrc p ∧ highPrc p ∧ lowPrc p
instance(p:ScalarFrame)(e:ANEdges)(z:ANPoint):Decidable (anPointCheck p e z):=by unfold anPointCheck;infer_instance
end Wick
end

/-! ### CompactScalarA -/
section
namespace Wick
structure ASmall where
 w:ℤ
 n:ℕ
 amp:ℤ
 logr:ℤ
 logk:ℤ
 h:ℤ
deriving Inhabited,Repr
def asQ(x:ℤ):ℚ:=(x:ℚ)/262144
def asUp(x:ℚ):ℚ:=asQ ⌈x*262144⌉
def asDown(x:ℚ):ℚ:=asQ ⌊x*262144⌋
def asRoot(x:ℚ)(hi:Bool):ℚ:=
 let z:=Nat.sqrt (x.num.toNat*262144^2/x.den)
 let ok:=if hi && decide ((z:ℚ)^2 < x*262144^2) then z+1 else z
 asQ ok
def asFrame(k:ℕ)(e:ANEdges)(t:ASmall):ScalarFrame:=
 let K:ℚ:=k
 let dl:=if t.w=0 then anX K e.bl-4 else ((t.w:ℚ)-1)/16
 let du:=if t.w=0 then anX K e.bu-1 else ((t.w:ℚ)+1)/16
 let V:=anX K e.vu
 let a:=anX K e.au
 let A:=asQ t.amp
 let logR:=asQ t.logr
 let logK:=asQ t.logk
 let sq:=asRoot K false
 let den:=asRoot (piQU*du) true
 let B:=if t.w=0 then K else max K (asUp (A*fineHiVal ((2*K-dl+logR)/(2*K))))
 ⟨k,t.n,dl,du,anX K e.vl,V,anX K e.al,a,A,B,asUp (B*fineHiVal ((V-2*K)/(2*K))),
 asUp (B*fineHiVal ((a-2*K)/(2*K))),logR,logK,sq,asRoot K true,den,asDown ((3/4)/(K*den)),
 asUp ((3+2*logK)/sq),asUp (96*(1+1/sq)/K),asUp (32/(K*sq)),(t.h:ℚ)/8388608⟩
def asPoint(t:ASmall):ANPoint:=⟨t.w,(asQ t.amp).num,(asQ t.amp).den⟩
def asPrc(k:ℕ)(e:ANEdges)(t:ASmall):Prop:=
 if t.w=0 then anFrameCheck (asFrame k e t) e else anPointCheck (asFrame k e t) e (asPoint t)
instance(k:ℕ)(e:ANEdges)(t:ASmall):Decidable (asPrc k e t):=by unfold asPrc;split <;> infer_instance
def asAll(lo:ℕ)(e:ANEdges)(xs:Array ASmall):Bool:=
 (List.range xs.size).all (fun i=>decide (asPrc (lo+i) e (xs.getD i default)))
end Wick
end

/-! ### CompactBinsA -/
section
namespace Wick
def awDepth(Y:ℤ):ℕ:=((Y+63)/64).toNat+20
def cutCheck(L H:ℕ)(Y:ℤ)(c:ℕ):Prop:=awAutoCheck L H Y (awDepth Y) c
def aeCheck(L H:ℕ)(e:ANEdges):Prop:=cutCheck L H e.vl 3 ∧ cutCheck L H e.vu 2 ∧
 cutCheck L H e.al 2 ∧ cutCheck L H e.au 1 ∧ cutCheck L H e.bl 1 ∧ cutCheck L H e.bu 0
theorem aeSound(L H k:ℕ)(e:ANEdges)(lk:L≤k)(kh:k≤H)(h:aeCheck L H e):ANFacts k e:=by
 obtain ⟨a,b,c,d,f,g⟩:=h
 exact ⟨awAutoSound _ _ _ _ _ _ lk kh a,awAutoSound _ _ _ _ _ _ lk kh b,
    awAutoSound _ _ _ _ _ _ lk kh c,awAutoSound _ _ _ _ _ _ lk kh d,
    awAutoSound _ _ _ _ _ _ lk kh f,awAutoSound _ _ _ _ _ _ lk kh g⟩
structure ACompactBin where
 lo:ℕ
 hi:ℕ
 e:ANEdges
 rows:Array ASmall
end Wick
end

/-! ### DensePeakFloorB -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem denseInnerFloor (m:ℕ){L:ℝ}(lp:0≤ L):
 let k:=m+3;let r:=gammaRoot k;let V:=hcut k (m+1);let b:=gRight (m+1)
 Sector.pInner (m:=m) 0≤ (k:ℝ)⁻¹*modeBlock r modeAngle L 0 b-(k:ℝ)⁻¹*modeBlock r modeAngle L V b:=by
 let k:=m+3;let r:=gammaRoot k;let V:=hcut k (m+1);let b:=gRight (m+1)
 let u:=L^k
 let z:=fun n:ℕ=>u^n/((k*n).factorial:ℝ)*Sector.pInner (m:=m) n
 have h:HasSum z ((k:ℝ)⁻¹*modeBlock r modeAngle L 0 b-(k:ℝ)⁻¹*modeBlock r modeAngle L V b):=by
  apply ((Sector.uniform_compact_series (m:=m) lp).sub (Sector.pair_compact_series (m:=m) lp)).congr_fun
  intro n;change z n=_-_;unfold Sector.pFTerm Sector.otTerm z
  rw [Sector.pFull_split];ring
 change Sector.pInner (m:=m) 0≤ _
 rw [←h.tsum_eq]
 have g:=h.summable.sum_le_tsum ({0}:Finset ℕ) (fun n hn=>by
   have pn:0<n:=by simpa only [Finset.mem_singleton,ne_eq,Nat.pos_iff_ne_zero] using hn
   apply mul_nonneg (div_nonneg (pow_nonneg (pow_nonneg lp _) _) (by positivity))
   by_cases e:n=1
   · simpa only [e] using positive_inner_linear m
   · exact aligned_compact_moments (k:=k) (q:=m+1) (n:=n) (by dsimp [k];omega) (by dsimp [k];omega) (by omega))
 simpa [z] using g
end Wick
end

/-! ### DenseSignalEnvelopeB -/
noncomputable section
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
end

/-! ### AirDustAllA -/
noncomputable section
open Real Finset Set Filter Topology
open OMA.P_mo_507347_R1_H1
namespace Wick
def airDust(K:ℝ):ℝ:=Real.exp (-K/10)
theorem airDustBudget{K:ℝ}(hk:1024≤ K):10000*K^2*airDust K≤1:=by
 have Kp:0<K:=by linarith
 have ep:=Real.pow_div_factorial_le_exp (K/10) (by positivity) 8
 norm_num [Nat.factorial] at ep
 have h6:((1024:ℝ)^6)*K^2≤K^8:=by
   calc _≤K^6*K^2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hk 6) (sq_nonneg K)
        _=K^8:=by ring
 have ed:10000*K^2≤Real.exp (K/10):=by nlinarith only [ep,h6,sq_nonneg K]
 unfold airDust
 rw [show -K/10= -(K/10) by ring,Real.exp_neg,←div_eq_mul_inv]
 exact (div_le_one (Real.exp_pos _)).mpr ed
theorem airDustK{K:ℝ}(hk:1024≤ K):10000*K*airDust K≤1:=by
 have c:=airDustBudget hk
 have r:=mul_le_mul_of_nonneg_right (show K≤K^2 by nlinarith only [mul_nonneg (show 0≤K by linarith) (show 0≤K-1 by linarith)]) (Real.exp_pos (-K/10)).le
 change K*airDust K≤K^2*airDust K at r
 nlinarith only [c,r]
theorem airWeightsAll(K:ℝ)(kl:1024≤ K):
 0≤(96+128/Real.sqrt K)/K ∧ (96+128/Real.sqrt K)/K≤100/K ∧
 0≤(3+2*Real.log K)/Real.sqrt K ∧ (3+2*Real.log K)/Real.sqrt K≤1:=by
 let S:=Real.sqrt K
 have kp:0<K:=by linarith
 have sp:0<S:=Real.sqrt_pos.mpr kp
 have S32:32≤ S:=(Real.le_sqrt (by norm_num) kp.le).mpr (by linarith)
 have up:128/S≤4:=(div_le_iff₀ sp).mpr (by linarith)
 have z:=Real.sum_le_exp_of_nonneg (by norm_num:0≤(4:ℝ)) 7
 norm_num [Finset.sum_range_succ,Nat.factorial] at z
 have log32:Real.log 32≤4:=(Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [z])
 have tan:=Real.log_le_sub_one_of_pos (show 0<S/32 by positivity)
 rw [Real.log_div sp.ne' (by norm_num:(32:ℝ)≠0)] at tan
 have lg:Real.log S=Real.log K/2:=Real.log_sqrt kp.le
 have ln:=Real.log_nonneg (show 1≤ K by linarith)
 exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith only [up]) kp.le,by positivity,(div_le_one sp).mpr (by linarith only [lg,tan,log32,S32])⟩
theorem airFenceAll(k:ℕ){H s w t A W:ℝ}(kl:1024 ≤ (k:ℝ))(hu:H ≤ 8/5)
 (sl:5/2*(k:ℝ) ≤ s)(endp:s*H-w ≤ -6)(lo:1 ≤ t)(hi:t ≤ H)(an:0 ≤ A)(au:A ≤ 100/(k:ℝ))(wn:0 ≤ W)(wu:W ≤ 1):
 H^k/t^(k+1)*normLoss (k:ℝ) A W s w t ≤ 5*(airDust (k:ℝ))+1/(4*(k:ℝ))*Real.exp ((s-(k:ℝ))*(t-H)):=by
 let K:ℝ:=k;let D:=H^k/t^(k+1);let F:=Real.exp ((s-K)*(t-H))
 have kp:0 < K:=by linarith only [kl]
 have hp:0 < H:=zero_lt_one.trans_le (lo.trans hi)
 have tp:0 < t:=zero_lt_one.trans_le lo
 have dn:0 ≤ D:=div_nonneg (pow_nonneg hp.le _) (pow_nonneg tp.le _)
 have en:0 ≤ airDust (k:ℝ):=(Real.exp_pos _).le
 have one:A ≤ 1:=au.trans ((div_le_one kp).mpr (by linarith only [kl]))
 have fix0:D*Real.exp (-2*K) ≤ airDust (k:ℝ):=by
   have dd:D ≤ H^k:=div_le_self (pow_nonneg hp.le _) (one_le_pow₀ lo)
   have bound:=mul_le_mul_of_nonneg_right (dd.trans (hpow_half k hp.le hu)) (Real.exp_pos (-2*K)).le
   rw [←Real.exp_add] at bound
   exact bound.trans (Real.exp_le_exp.mpr (by change K/2+-2*K ≤ -K/10;linarith only [kl]))
 have c:D*Real.exp (K*t-2*K) ≤ airDust (k:ℝ):=by
   have p:=weighted_mode_endpoint k (s:=K) (c:=2*K) lo hi
   change D*Real.exp _ ≤ Real.exp _*Real.exp ((K-K)*(t-H)) at p
   rw [sub_self,zero_mul,Real.exp_zero,mul_one] at p
   apply p.trans;apply Real.exp_le_exp.mpr
   have z:=mul_le_mul_of_nonneg_left hu kp.le;linarith only [z,kl]
 have v:D*Real.exp ((19/16*K)*t-2*K) ≤ airDust (k:ℝ):=by
   have p:=weighted_mode_endpoint k (s:=19/16*K) (c:=2*K) lo hi
   have non:Real.exp ((19/16*K-K)*(t-H)) ≤ 1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith only [kp]) (sub_nonpos.mpr hi))
   have hz:Real.exp ((19/16*K)*H-2*K) ≤ airDust (k:ℝ):=by apply Real.exp_le_exp.mpr;nlinarith only [mul_le_mul_of_nonneg_left hu kp.le,kl]
   apply p.trans;simpa only [mul_one] using mul_le_mul hz non (Real.exp_pos _).le en
 have e:D*Real.exp (s*t-w) ≤ (1/400)*F:=by
   apply (weighted_mode_endpoint k lo hi).trans
   exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr endp).trans tiny_exp6) (Real.exp_pos _).le
 have aa:A*airDust (k:ℝ) ≤ airDust (k:ℝ):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right one en
 have ww:W*airDust (k:ℝ) ≤ airDust (k:ℝ):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right wu en
 have pay:A*((1/400)*F) ≤ 1/(4*K)*F:=by
   rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
   apply (mul_le_mul_of_nonneg_right au (by norm_num:0 ≤ (1/400:ℝ))).trans_eq;ring
 change D*normLoss K A W s w t ≤ 5*(airDust (k:ℝ))+1/(4*K)*F
 unfold normLoss
 nlinarith only [mul_le_mul_of_nonneg_left c an,mul_le_mul_of_nonneg_left e an,mul_le_mul_of_nonneg_left v wn,fix0,aa,ww,pay]
theorem airStartDust(k:ℕ){H:ℝ}(kl:1024≤(k:ℝ))(one:1≤ H)(hu:H≤8/5):
 H^k*(6*Real.sqrt k*Real.exp (-rootCenter k))≤1/100:=by
 let K:ℝ:=k
 have kn:0≤ K:=by positivity
 have ks:Real.sqrt K≤K:=(Real.sqrt_le_iff).mpr ⟨kn,by nlinarith only [mul_nonneg kn (show 0≤K-1 by linarith only [kl])]⟩
 have p:=mul_le_mul_of_nonneg_right (hpow_half k (zero_le_one.trans one) hu) (Real.exp_pos (-rootCenter k)).le
 rw [←Real.exp_add] at p
 have q:Real.exp ((k:ℝ)/2+-rootCenter k)≤airDust K:=Real.exp_le_exp.mpr (by dsimp [rootCenter,K];linarith only [kl])
 have v:=mul_le_mul ks (p.trans q) (mul_nonneg (pow_nonneg (zero_le_one.trans one) _) (Real.exp_pos _).le) kn
 have t:=airDustK kl
 change H^k*(6*Real.sqrt K*Real.exp (-rootCenter k))≤1/100
 nlinarith only [v,t]
theorem lowCashAll {f S:ℝ→ℝ}(k:ℕ){H l s w A W y:ℝ}(kl:1024 ≤ (k:ℝ))(hu:H ≤ 8/5)
 (sl:5/2*(k:ℝ) ≤ s)(endp:s*H-w ≤ -6)(ll:1 ≤ l)(ly:l ≤ y)(yh:y ≤ H)(an:0 ≤ A)(au:A ≤ 100/(k:ℝ))(wn:0 ≤ W)(wu:W ≤ 1)
 (start:1-6*Real.sqrt k*Real.exp (-rootCenter k) ≤ f 1)
 (der:∀t∈Icc l y,HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(S ((t/l)^k)-1)-1)/((t/l)^k)^2) ((t/l)^k))
 (lower:∀t∈Icc l y,1-normLoss (k:ℝ) A W s w t ≤ S ((t/l)^k)):0 < f ((y/l)^k):=by
 let K:ℝ:=k;let C:=10*K^2*airDust K;let B:=(K/2)/(s-K)
 let V:=fun t:ℝ=>C*t+B*Real.exp ((s-K)*(t-H))
 let dV:=fun t:ℝ=>C+K/2*Real.exp ((s-K)*(t-H))
 have kp:0 < K:=by linarith only [kl]
 have sk:0 < s-K:=by linarith only [sl,kp]
 have ep:0 ≤ airDust K:=(Real.exp_pos _).le
 have cp:0 ≤ C:=by dsimp only [C];positivity
 have bp:0 ≤ B:=div_nonneg (by positivity) sk.le
 have bu:B ≤ 1/3:=by apply (div_le_iff₀ sk).mpr;linarith only [sl,kp]
 have kn:0 < k:=Nat.cast_pos.mp kp
 have cov(t:ℝ)(ht:t∈Icc l y):0 ≤ H^k*(2*K^2*(S ((t/l)^k)-1)/t^(k+1))+dV t:=by
   have one:=ll.trans ht.1;have ft:=ht.2.trans yh
   have z:=airFenceAll k kl hu sl endp one ft an au wn wu
   have low:=lower t ht
   let D:=H^k/t^(k+1)
   have dn:0 ≤ D:=div_nonneg (pow_nonneg (zero_le_one.trans (one.trans ft)) _) (pow_nonneg (zero_le_one.trans one) _)
   have a:=mul_le_mul_of_nonneg_left (show -normLoss K A W s w t ≤ S ((t/l)^k)-1 by linarith only [low]) (mul_nonneg (show 0 ≤ 2*K^2 by positivity) dn)
   have b:=mul_le_mul_of_nonneg_left z (show 0 ≤ 2*K^2 by positivity)
   have id:2*K^2*(5*(airDust K)+1/(4*K)*Real.exp ((s-K)*(t-H)))=dV t:=by dsimp only [dV,C];field_simp [kp.ne']  <;>ring
   rw [id] at b
   change 2*K^2*(D*normLoss K A W s w t) ≤ dV t at b
   have eq:H^k*(2*K^2*(S ((t/l)^k)-1)/t^(k+1))=(2*K^2*D)*(S ((t/l)^k)-1):=by dsimp only [D];ring
   rw [eq];nlinarith only [a,b]
 have dv(t:ℝ):HasDerivAt V (dV t) t:=by
   have p:=(((hasDerivAt_id t).sub_const H).const_mul (s-K)).exp
   apply (((hasDerivAt_id t).const_mul C).add (p.const_mul B)).congr_deriv
   dsimp only [B,dV,id_eq];field_simp [sk.ne']  <;>ring
 have small:V y-V l ≤ C+1/3:=by
   have ex:Real.exp ((s-K)*(y-H)) ≤ 1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos sk.le (sub_nonpos.mpr yh))
   have endv:=mul_le_mul_of_nonneg_left ex bp
   have first:=mul_nonneg bp (Real.exp_pos ((s-K)*(l-H))).le
   have span:=mul_le_mul_of_nonneg_left (show y-l ≤ 1 by linarith only [hu,yh,ll]) cp
   dsimp only [V];linarith only [endv,first,span,bu]
 have init:=airStartDust k kl (ll.trans (ly.trans yh)) hu
 have cBound:C ≤ 1/100:=by
   dsimp only [C];nlinarith only [airDustBudget kl]
 apply scaled_budget_super kn ll ly yh (by positivity) start der (fun t _=>dv t) cov small
 linarith only [init,cBound]
theorem airCostAll(k:ℕ){H s w A W:ℝ}(kl:1024 ≤ (k:ℝ))(one:1 ≤ H)(hu:H ≤ 8/5)
 (sl:5/2*(k:ℝ) ≤ s)(endp:s*H-w ≤ -6)(an:0 ≤ A)(au:A ≤ 100/(k:ℝ))(wn:0 ≤ W)(wu:W ≤ 1):
 normLoss (k:ℝ) A W s w H ≤ 1/(2*(k:ℝ)):=by
 let K:ℝ:=k
 have kp:0 < K:=by linarith only [kl]
 have hp:0 < H:=zero_lt_one.trans_le one
 have z:=airFenceAll k kl hu sl endp one le_rfl an au wn wu
 rw [sub_self,mul_zero,Real.exp_zero,mul_one,pow_succ,show H^k/(H^k*H)=1/H by field_simp [hp.ne']] at z
 rw [one_div,inv_mul_eq_div,div_le_iff₀ hp] at z
 apply z.trans
 apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ 5*(airDust K)+1/(4*K) by unfold airDust;positivity)).trans
 change (5*(airDust K)+1/(4*K))*(8/5) ≤ 1/(2*K)
 have KK:=airDustK kl
 field_simp [kp.ne'];nlinarith only [KK,kp]
theorem highCashAll(k:ℕ){b T Y:ℝ}(kl:1024 ≤ (k:ℝ))
 (tt:10 ≤ T)(cube:(k:ℝ)=T^3)(bl:4*(k:ℝ)-7*T ≤ b)(bu:b ≤ 4*(k:ℝ))(hy:airH k b ≤ Y):
 1/(2*(k:ℝ)) ≤ airGain k b Y-airLoss k b T Y:=by
 let K:ℝ:=k;let H:=airH k b;let P:=airAmp k b;let E:=Real.exp (P*(Y-H))
 have kp:0 < K:=by linarith only [kl]
 obtain ⟨_,_,_,ho,hu,sl,ep⟩:=coarse_cash_bounds k tt cube bl bu
 obtain ⟨pn,_,atleast,wa,sa⟩:=cash_at_threshold k tt cube bl bu
 obtain ⟨an,au,wn,wu⟩:=airWeightsAll K kl
 have loss:=airCostAll k kl ho hu sl ep an au wn wu
 have growth:=normal_growth an wn pn.le (show K ≤ P by linarith only [wa,kp]) wa sa hy (w:=airEnd b T)
 change normLoss (k:ℝ) (airW k) (airWing k) (airS k b T) (airEnd b T) H ≤ _ at loss
 rw [←air_to_normal k b T H] at loss
 change normLoss (k:ℝ) (airW k) (airWing k) (airS k b T) (airEnd b T) Y ≤ normLoss (k:ℝ) (airW k) (airWing k) (airS k b T) (airEnd b T) H*E at growth
 rw [←air_to_normal k b T Y,←air_to_normal k b T H] at growth
 have go:airGain k b Y=airGain k b H*E:=by unfold airGain;rw [mul_assoc,←Real.exp_add];congr 2;dsimp only [P];ring
 have pos:1 ≤ E:=Real.one_le_exp (mul_nonneg pn.le (sub_nonneg.mpr hy))
 have half:1/(2*K) ≤ airGain k b H-airLoss k b T H:=by
   have eq:1/K=2*(1/(2*K)):=by ring
   linarith only [eq,atleast,loss]
 have a:=mul_le_mul_of_nonneg_right half (zero_le_one.trans pos)
 have b':1/(2*K) ≤ 1/(2*K)*E:=le_mul_of_one_le_right (by positivity) pos
 change airLoss k b T Y ≤ airLoss k b T H*E at growth
 rw [go];nlinarith only [a,b',growth]
end Wick
end

/-! ### DirectAirborneB -/
noncomputable section
open Real Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
end

/-! ### FullCompactPrefixA -/
noncomputable section
open Real Set Finset Filter Polynomial MeasureTheory
open OMA.P_mo_507347_R1_H1
end

/-! ### OddRadiusCashA -/
noncomputable section
open Real Set Finset Filter Topology MeasureTheory
end

/-! ### DirectRadiusCashB -/
noncomputable section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
end

/-! ### DirectAirAllC -/
noncomputable section
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
end

/-! ### DirectMediumSignalA -/
noncomputable section
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
end

/-! ### DirectMediumGateA -/
noncomputable section
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
end

/-! ### DirectMediumBinA -/
section
open Real Set Finset Filter Topology OMA.P_mo_507347_R1_H1
noncomputable section
end
end

namespace Wick
instance(L H:ℕ)(Y:ℤ)(d c:ℕ):Decidable (awAutoCheck L H Y d c):=by unfold awAutoCheck;infer_instance
instance(L H:ℕ)(Y:ℤ)(c:ℕ):Decidable (cutCheck L H Y c):=by unfold cutCheck;infer_instance
instance(L H:ℕ)(e:ANEdges):Decidable (aeCheck L H e):=by unfold aeCheck;infer_instance
def ACompactBin.ok(z:ACompactBin):Prop:=
 64≤z.lo ∧ z.hi<z.lo+z.rows.size ∧ aeCheck z.lo z.hi z.e ∧ asAll z.lo z.e z.rows=true
instance(z:ACompactBin):Decidable z.ok:=by unfold ACompactBin.ok;infer_instance
/-- Each adjoining block proves its geometric enclosure and pointwise budget.
The right endpoint of a strip is exclusive. -/
def dStrip : List ACompactBin → ℕ → ℕ → Bool
 | [],l,u=>decide (l=u)
 | b::bs,l,u=>decide (l=b.lo) && decide b.ok && dStrip bs (b.hi+1) u
/-- Each finite cell carries its independently checked geometry and budget.
Only the adjacent integer endpoints are tested again when forming a strip. -/
structure eMarkedCell where
 value:ACompactBin
 checked:value.ok
def eKeyChain:List eMarkedCell→ℕ→ℕ→Bool
 | [],l,u=>decide (l=u)
 | v::vs,l,u=>decide (l=v.value.lo) && eKeyChain vs (v.value.hi+1) u
theorem eMarkedCover (xs:List eMarkedCell)(l u:ℕ)(ok:eKeyChain xs l u=true):
 dStrip (xs.map eMarkedCell.value) l u=true:=by
 induction xs generalizing l with
 | nil => exact ok
 | cons b bs ih =>
   have h:l=b.value.lo ∧ eKeyChain bs (b.value.hi+1) u=true:=by simpa only [eKeyChain,Bool.and_eq_true,decide_eq_true_eq] using ok
   change (decide (l=b.value.lo) && decide b.value.ok && dStrip (bs.map eMarkedCell.value) (b.value.hi+1) u)=true
   simpa only [Bool.and_eq_true,decide_eq_true_eq] using And.intro (And.intro h.1 b.checked) (ih _ h.2)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup97:List eMarkedCell:=[
 ⟨⟨97,104,⟨1007,965,750,715,430,403⟩,#[⟨5765,16,59736064,684014,1199236,13416547⟩,⟨5828,16,60411904,686124,1201925,13410591⟩,⟨5890,16,61087744,687639,1204586,13403549⟩,⟨5953,16,61765632,689699,1207221,13397663⟩,⟨6015,16,62441472,691168,1209829,13391334⟩,⟨6078,16,63117312,693180,1212412,13386420⟩,⟨6140,32,63795200,694607,1214969,13380487⟩,⟨6203,32,64471040,696573,1217502,13374991⟩]⟩,by decide +kernel⟩,
 ⟨⟨105,108,⟨1013,1000,753,743,429,422⟩,#[⟨6266,1,65148928,698516,1220011,13347825⟩,⟨6328,1,65826816,699879,1222495,13340216⟩,⟨6391,1,66504704,701779,1224957,13334804⟩,⟨6453,1,67182592,703103,1227395,13326858⟩]⟩,by decide +kernel⟩,
 ⟨⟨109,112,⟨1027,1014,763,752,434,427⟩,#[⟨6516,1,67862528,704961,1229812,13320930⟩,⟨6579,1,68540416,706799,1232206,13315900⟩,⟨6641,1,69218304,708066,1234578,13308372⟩,⟨6704,1,69898240,709864,1236929,13303197⟩]⟩,by decide +kernel⟩,
 ⟨⟨113,118,⟨1047,1026,778,761,444,432⟩,#[⟨6766,1,70578176,711097,1239259,13296186⟩,⟨6829,1,71256064,712857,1241569,13290961⟩,⟨6892,1,71936000,714599,1243858,13286143⟩,⟨6954,1,72615936,715780,1246128,13279596⟩,⟨7017,1,73295872,717486,1248378,13274315⟩,⟨7080,1,73977856,719173,1250609,13269463⟩]⟩,by decide +kernel⟩,
 ⟨⟨119,124,⟨1066,1045,792,775,451,440⟩,#[⟨7142,1,74657792,720306,1252821,13261933⟩,⟨7205,1,75337728,721960,1255015,13257635⟩,⟨7268,1,76019712,723596,1257191,13252378⟩,⟨7330,1,76699648,724684,1259348,13246510⟩,⟨7393,1,77381632,726288,1261488,13242157⟩,⟨7456,1,78063616,727876,1263611,13237184⟩]⟩,by decide +kernel⟩,
 ⟨⟨125,132,⟨1090,1064,809,789,461,448⟩,#[⟨7519,1,78743552,729449,1265716,13233006⟩,⟨7581,1,79425536,730478,1267805,13226490⟩,⟨7644,1,80107520,732021,1269878,13222486⟩,⟨7707,1,80789504,733548,1271934,13217848⟩,⟨7770,1,81473536,735060,1273974,13212960⟩,⟨7832,1,82155520,736036,1275998,13207557⟩,⟨7895,1,82837504,737521,1278007,13203167⟩,⟨7958,1,83519488,738991,1280000,13199574⟩]⟩,by decide +kernel⟩,
 ⟨⟨133,138,⟨1109,1086,824,805,471,456⟩,#[⟨8021,1,84203520,740447,1281979,13194553⟩,⟨8083,1,84885504,741373,1283942,13189484⟩,⟨8146,1,85569536,742803,1285891,13185058⟩,⟨8209,1,86253568,744219,1287826,13180703⟩,⟨8272,1,86937600,745623,1289746,13177144⟩,⟨8335,1,87619584,747013,1291653,13173232⟩]⟩,by decide +kernel⟩,
 ⟨⟨139,144,⟨1123,1106,834,820,475,466⟩,#[⟨8397,1,88303616,747881,1293546,13167973⟩,⟨8460,1,88987648,749247,1295425,13163883⟩,⟨8523,1,89671680,750601,1297291,13159856⟩,⟨8586,1,90357760,751943,1299143,13156326⟩,⟨8649,1,91041792,753273,1300983,13152419⟩,⟨8712,1,91725824,754591,1302810,13148573⟩]⟩,by decide +kernel⟩]
def dStrip97:List ACompactBin:=eGroup97.map eMarkedCell.value
theorem dStrip97OK:dStrip dStrip97 97 145=true:=eMarkedCover eGroup97 97 145 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup145:List eMarkedCell:=[
 ⟨⟨145,150,⟨1140,1122,847,832,482,472⟩,#[⟨8774,1,92409856,755393,1304624,13143959⟩,⟨8837,1,93095936,756689,1306426,13139942⟩,⟨8900,1,93779968,757974,1308215,13137022⟩,⟨8963,1,94466048,759247,1309992,13133116⟩,⟨9026,1,95150080,760510,1311758,13129551⟩,⟨9089,1,95836160,761762,1313511,13125758⟩]⟩,by decide +kernel⟩,
 ⟨⟨151,156,⟨1170,1124,872,830,503,465⟩,#[⟨9152,2,96522240,763003,1315253,13123561⟩,⟨9214,2,97206272,763737,1316983,13118811⟩,⟨9277,2,97892352,764958,1318702,13115207⟩,⟨9340,2,98578432,766169,1320410,13112454⟩,⟨9403,2,99264512,767370,1322107,13108954⟩,⟨9466,2,99950592,768561,1323792,13105504⟩]⟩,by decide +kernel⟩,
 ⟨⟨157,172,⟨1203,1148,894,849,512,479⟩,#[⟨9529,1,100636672,769742,1325468,13102216⟩,⟨9592,1,101322752,770913,1327132,13098837⟩,⟨9655,1,102010880,772075,1328786,13095243⟩,⟨9718,1,102696960,773227,1330429,13091961⟩,⟨9781,1,103383040,774370,1332063,13089523⟩,⟨9844,1,104071168,775504,1333686,13086067⟩,⟨9906,2,104757248,776144,1335299,13081644⟩,⟨9969,2,105445376,777261,1336902,13078291⟩,⟨10032,2,106131456,778369,1338496,13076050⟩,⟨10095,2,106819584,779468,1340080,13072783⟩,⟨10158,2,107505664,780559,1341654,13069811⟩,⟨10221,2,108193792,781641,1343219,13066630⟩,⟨10284,2,108881920,782714,1344775,13064324⟩,⟨10347,2,109570048,783780,1346322,13061223⟩,⟨10410,2,110256128,784837,1347859,13058406⟩,⟨10473,2,110944256,785887,1349388,13055388⟩]⟩,by decide +kernel⟩,
 ⟨⟨173,188,⟨1241,1188,922,879,528,496⟩,#[⟨10536,1,111632384,786928,1350908,13052267⟩,⟨10599,1,112320512,787961,1352418,13049287⟩,⟨10662,1,113008640,788987,1353921,13046344⟩,⟨10725,1,113696768,790005,1355414,13043439⟩,⟨10788,1,114384896,791015,1356900,13040569⟩,⟨10851,1,115075072,792018,1358377,13038328⟩,⟨10914,1,115763200,793014,1359845,13035525⟩,⟨10977,1,116451328,794002,1361306,13032757⟩,⟨11040,1,117139456,794983,1362758,13030022⟩,⟨11103,1,117829632,795957,1364202,13027095⟩,⟨11166,1,118517760,796923,1365639,13025267⟩,⟨11229,1,119207936,797883,1367067,13022404⟩,⟨11292,1,119896064,798836,1368488,13019796⟩,⟨11355,1,120586240,799782,1369901,13017000⟩,⟨11418,1,121274368,800721,1371307,13014456⟩,⟨11481,1,121964544,801654,1372705,13011724⟩]⟩,by decide +kernel⟩,
 ⟨⟨189,192,⟨1243,1233,922,914,525,519⟩,#[⟨11544,1,122654720,802580,1374096,13009434⟩,⟨11607,1,123342848,803500,1375479,13006960⟩,⟨11670,1,124033024,804413,1376855,13004299⟩,⟨11733,1,124723200,805320,1378224,13001669⟩]⟩,by decide +kernel⟩,
 ⟨⟨193,196,⟨1252,1242,929,921,529,523⟩,#[⟨11796,1,125413376,806220,1379586,12999065⟩,⟨11859,1,126103552,807115,1380941,12996493⟩,⟨11922,1,126791680,808003,1382288,12995006⟩,⟨11985,1,127481856,808885,1383629,12992485⟩]⟩,by decide +kernel⟩,
 ⟨⟨197,202,⟨1265,1251,938,927,534,526⟩,#[⟨12049,1,128172032,810217,1384963,12991062⟩,⟨12112,1,128862208,811087,1386291,12988589⟩,⟨12175,1,129554432,811950,1387611,12985938⟩,⟨12238,1,130244608,812808,1388925,12983520⟩,⟨12301,1,130934784,813660,1390233,12981990⟩,⟨12364,1,131624960,814506,1391534,12979619⟩]⟩,by decide +kernel⟩,
 ⟨⟨203,210,⟨1284,1264,952,936,542,531⟩,#[⟨12427,1,132315136,815346,1392828,12977272⟩,⟨12490,1,133005312,816181,1394116,12974951⟩,⟨12553,1,133697536,817011,1395398,12972455⟩,⟨12616,1,134387712,817835,1396674,12970183⟩,⟨12679,1,135077888,818654,1397943,12967935⟩,⟨12742,1,135770112,819467,1399207,12966391⟩,⟨12806,1,136460288,820723,1400464,12965192⟩,⟨12869,1,137152512,821525,1401715,12962810⟩]⟩,by decide +kernel⟩]
def dStrip145:List ACompactBin:=eGroup145.map eMarkedCell.value
theorem dStrip145OK:dStrip dStrip145 145 211=true:=eMarkedCover eGroup145 145 211 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup211:List eMarkedCell:=[
 ⟨⟨211,216,⟨1295,1282,961,950,547,539⟩,#[⟨12932,1,137842688,822322,1402961,12960639⟩,⟨12995,1,138534912,823114,1404200,12958304⟩,⟨13058,1,139225088,823900,1405434,12956184⟩,⟨13121,1,139917312,824682,1406662,12953895⟩,⟨13184,1,140609536,825459,1407884,12952524⟩,⟨13247,1,141299712,826231,1409100,12950464⟩]⟩,by decide +kernel⟩,
 ⟨⟨217,228,⟨1321,1294,980,958,558,544⟩,#[⟨13310,1,141991936,826998,1410311,12948239⟩,⟨13374,1,142684160,828201,1411516,12946998⟩,⟨13437,1,143376384,828958,1412716,12944810⟩,⟨13500,1,144066560,829710,1413910,12942828⟩,⟨13563,1,144758784,830457,1415099,12940682⟩,⟨13626,1,145451008,831200,1416283,12938557⟩,⟨13689,1,146143232,831938,1417461,12936452⟩,⟨13752,1,146835456,832672,1418634,12935276⟩,⟨13815,1,147527680,833401,1419801,12933207⟩,⟨13879,1,148219904,834562,1420964,12932085⟩,⟨13942,1,148912128,835282,1422121,12930051⟩,⟨14005,1,149604352,835997,1423274,12928035⟩]⟩,by decide +kernel⟩,
 ⟨⟨229,236,⟨1351,1304,1006,962,579,540⟩,#[⟨14068,1,150296576,836708,1424421,12926060⟩,⟨14131,1,150988800,837414,1425563,12924083⟩,⟨14194,1,151683072,838117,1426700,12921950⟩,⟨14258,1,152375296,839248,1427833,12920911⟩,⟨14321,1,153067520,839941,1428960,12919915⟩,⟨14384,1,153759744,840631,1430083,12918003⟩,⟨14447,1,154454016,841316,1431201,12915937⟩,⟨14510,1,155146240,841997,1432314,12914060⟩]⟩,by decide +kernel⟩,
 ⟨⟨237,244,⟨1352,1335,1002,989,570,562⟩,#[⟨14573,1,155838464,842674,1433422,12912160⟩,⟨14637,1,156530688,843777,1434526,12911193⟩,⟨14700,1,157224960,844445,1435625,12909193⟩,⟨14763,1,157917184,845110,1436720,12907378⟩,⟨14826,1,158611456,845771,1437810,12905413⟩,⟨14889,1,159303680,846428,1438895,12903631⟩,⟨14952,1,159997952,847081,1439976,12902648⟩,⟨15016,1,160690176,848157,1441053,12901749⟩]⟩,by decide +kernel⟩,
 ⟨⟨245,252,⟨1374,1344,1020,994,584,561⟩,#[⟨15079,1,161384448,848802,1442125,12899844⟩,⟨15142,1,162076672,849443,1443193,12898117⟩,⟨15205,1,162770944,850081,1444256,12896242⟩,⟨15268,1,163465216,850716,1445316,12894384⟩,⟨15332,1,164157440,851769,1446370,12893540⟩,⟨15395,1,164851712,852396,1447421,12891710⟩,⟨15458,1,165545984,853019,1448468,12889894⟩,⟨15521,1,166238208,853638,1449510,12888254⟩]⟩,by decide +kernel⟩,
 ⟨⟨253,268,⟨1412,1351,1050,997,604,560⟩,#[⟨15584,1,166932480,854254,1450548,12886484⟩,⟨15648,1,167626752,855287,1451582,12886508⟩,⟨15711,1,168321024,855896,1452612,12884746⟩,⟨15774,1,169015296,856501,1453638,12882998⟩,⟨15837,1,169709568,857103,1454660,12881266⟩,⟨15900,1,170401792,857702,1455678,12879702⟩,⟨15964,1,171096064,858715,1456692,12878799⟩,⟨16027,1,171790336,859306,1457703,12877105⟩,⟨16090,1,172484608,859895,1458709,12875425⟩,⟨16153,1,173178880,860480,1459711,12873758⟩,⟨16217,1,173873152,861477,1460710,12872894⟩,⟨16280,1,174567424,862056,1461705,12871251⟩,⟨16343,1,175261696,862631,1462696,12869622⟩,⟨16406,1,175955968,863203,1463683,12868006⟩,⟨16470,1,176650240,864185,1464667,12868178⟩,⟨16533,1,177346560,864751,1465647,12866432⟩]⟩,by decide +kernel⟩,
 ⟨⟨269,284,⟨1440,1381,1071,1019,616,572⟩,#[⟨16596,1,178040832,865313,1466623,12864821⟩,⟨16659,1,178735104,865872,1467596,12863248⟩,⟨16722,1,179429376,866429,1468565,12861688⟩,⟨16786,1,180123648,867393,1469531,12860902⟩,⟨16849,1,180819968,867943,1470493,12859217⟩,⟨16912,1,181514240,868490,1471451,12857690⟩,⟨16975,1,182208512,869034,1472406,12856176⟩,⟨17039,1,182902784,869985,1473358,12855423⟩,⟨17102,1,183599104,870523,1474306,12853786⟩,⟨17165,1,184293376,871058,1475250,12852303⟩,⟨17228,1,184989696,871591,1476192,12850690⟩,⟨17292,1,185683968,872528,1477130,12849970⟩,⟨17355,1,186378240,873054,1478064,12849547⟩,⟨17418,1,187074560,873578,1478995,12847963⟩,⟨17482,1,187768832,874505,1479923,12847261⟩,⟨17545,1,188465152,875023,1480848,12845697⟩]⟩,by decide +kernel⟩,
 ⟨⟨285,300,⟨1468,1409,1091,1039,628,584⟩,#[⟨17608,1,189159424,875538,1481769,12844271⟩,⟨17671,1,189855744,876050,1482688,12842730⟩,⟨17735,1,190550016,876964,1483603,12842058⟩,⟨17798,1,191246336,877471,1484514,12840536⟩,⟨17861,1,191940608,877975,1485423,12839162⟩,⟨17924,1,192636928,878477,1486329,12837661⟩,⟨17988,1,193333248,879379,1487231,12836882⟩,⟨18051,1,194027520,879875,1488130,12835536⟩,⟨18114,1,194723840,880369,1489027,12834065⟩,⟨18178,1,195420160,881261,1489920,12833308⟩,⟨18241,1,196114432,881749,1490810,12831989⟩,⟨18304,1,196810752,882235,1491697,12830547⟩,⟨18367,1,197507072,882719,1492581,12829114⟩,⟨18431,1,198203392,883599,1493462,12829444⟩,⟨18494,1,198897664,884077,1494340,12828158⟩,⟨18557,1,199593984,884553,1495216,12826750⟩]⟩,by decide +kernel⟩]
def dStrip211:List ACompactBin:=eGroup211.map eMarkedCell.value
theorem dStrip211OK:dStrip dStrip211 211 301=true:=eMarkedCover eGroup211 211 301 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup301:List eMarkedCell:=[
 ⟨⟨301,316,⟨1480,1450,1097,1074,625,609⟩,#[⟨18621,1,200290304,885425,1496088,12826027⟩,⟨18684,1,200986624,885895,1496958,12824635⟩,⟨18747,1,201682944,886364,1497824,12823253⟩,⟨18810,1,202379264,886830,1498688,12821881⟩,⟨18874,1,203073536,887690,1499549,12821325⟩,⟨18937,1,203769856,888151,1500407,12819969⟩,⟨19000,1,204466176,888610,1501262,12818622⟩,⟨19064,1,205162496,889462,1502115,12817954⟩,⟨19127,1,205858816,889916,1502964,12816624⟩,⟨19190,1,206555136,890368,1503811,12815303⟩,⟨19254,1,207251456,891211,1504656,12814653⟩,⟨19317,1,207947776,891658,1505497,12813348⟩,⟨19380,1,208644096,892103,1506336,12812051⟩,⟨19444,1,209340416,892939,1507172,12811419⟩,⟨19507,1,210036736,893379,1508006,12810137⟩,⟨19570,1,210733056,893817,1508837,12808864⟩]⟩,by decide +kernel⟩,
 ⟨⟨317,328,⟨1505,1471,1117,1087,639,614⟩,#[⟨19634,1,211431424,894644,1509665,12809222⟩,⟨19697,1,212127744,895078,1510491,12807960⟩,⟨19760,1,212824064,895509,1511314,12806707⟩,⟨19823,1,213520384,895939,1512134,12805462⟩,⟨19887,1,214216704,896756,1512952,12804867⟩,⟨19950,1,214913024,897181,1513767,12803637⟩,⟨20013,1,215611392,897604,1514580,12802292⟩,⟨20077,1,216307712,898414,1515391,12801714⟩,⟨20140,1,217004032,898832,1516198,12800505⟩,⟨20203,1,217700352,899249,1517004,12799305⟩,⟨20267,1,218398720,900051,1517807,12798621⟩,⟨20330,1,219095040,900464,1518607,12797434⟩]⟩,by decide +kernel⟩,
 ⟨⟨329,336,⟨1511,1497,1119,1108,637,629⟩,#[⟨20393,1,219791360,900874,1519405,12796255⟩,⟨20457,1,220489728,901669,1520201,12795588⟩,⟨20520,1,221186048,902075,1520994,12794422⟩,⟨20583,1,221882368,902480,1521785,12793264⟩,⟨20647,1,222580736,903267,1522573,12792612⟩,⟨20710,1,223277056,903668,1523359,12791467⟩,⟨20773,1,223973376,904066,1524143,12790329⟩,⟨20837,1,224671744,904847,1524924,12789693⟩]⟩,by decide +kernel⟩,
 ⟨⟨337,342,⟨1520,1509,1126,1117,641,635⟩,#[⟨20900,1,225368064,905241,1525703,12788568⟩,⟨20964,1,226066432,906017,1526480,12787942⟩,⟨21027,1,226762752,906408,1527254,12786829⟩,⟨21090,1,227461120,906796,1528027,12786747⟩,⟨21154,1,228157440,907566,1528796,12786247⟩,⟨21217,1,228855808,907950,1529564,12785036⟩]⟩,by decide +kernel⟩,
 ⟨⟨343,354,⟨1539,1518,1141,1123,650,638⟩,#[⟨21280,1,229552128,908333,1530329,12783945⟩,⟨21344,1,230250496,909096,1531093,12783345⟩,⟨21407,1,230946816,909475,1531854,12782267⟩,⟨21470,1,231645184,909852,1532612,12781082⟩,⟨21534,1,232341504,910608,1533369,12780608⟩,⟨21597,1,233039872,910982,1534123,12779436⟩,⟨21660,1,233738240,911354,1534875,12778270⟩,⟨21724,1,234434560,912104,1535625,12777810⟩,⟨21787,1,235132928,912472,1536373,12776656⟩,⟨21851,1,235831296,913217,1537119,12776092⟩,⟨21914,1,236527616,913582,1537863,12775061⟩,⟨21977,1,237225984,913945,1538604,12773926⟩]⟩,by decide +kernel⟩,
 ⟨⟨355,360,⟨1550,1534,1149,1135,655,643⟩,#[⟨22041,1,237924352,914684,1539344,12773376⟩,⟨22104,1,238620672,915043,1540081,12772362⟩,⟨22167,1,239319040,915401,1540817,12771245⟩,⟨22231,1,240017408,916134,1541550,12770707⟩,⟨22294,1,240715776,916488,1542281,12769601⟩,⟨22357,1,241412096,916841,1543010,12768610⟩]⟩,by decide +kernel⟩,
 ⟨⟨361,368,⟨1559,1546,1155,1144,657,650⟩,#[⟨22421,1,242110464,917568,1543737,12768085⟩,⟨22484,1,242808832,917917,1544463,12766997⟩,⟨22548,1,243507200,918640,1545186,12766479⟩,⟨22611,1,244205568,918986,1545907,12765402⟩,⟨22674,1,244901888,919330,1546626,12764437⟩,⟨22738,1,245600256,920047,1547343,12763931⟩,⟨22801,1,246298624,920388,1548059,12762870⟩,⟨22865,1,246996992,921101,1548772,12763561⟩]⟩,by decide +kernel⟩,
 ⟨⟨369,384,⟨1585,1555,1175,1150,670,652⟩,#[⟨22928,1,247695360,921438,1549483,12762508⟩,⟨22991,1,248393728,921775,1550193,12761460⟩,⟨23055,1,249092096,922482,1550900,12760970⟩,⟨23118,1,249790464,922815,1551606,12759933⟩,⟨23181,1,250488832,923147,1552310,12758901⟩,⟨23245,1,251187200,923848,1553012,12758423⟩,⟨23308,1,251885568,924176,1553712,12757401⟩,⟨23372,1,252583936,924874,1554410,12756929⟩,⟨23435,1,253282304,925199,1555106,12755918⟩,⟨23498,1,253980672,925523,1555800,12754912⟩,⟨23562,1,254679040,926216,1556493,12754451⟩,⟨23625,1,255377408,926536,1557184,12753455⟩,⟨23689,1,256075776,927225,1557873,12753000⟩,⟨23752,1,256774144,927543,1558560,12752014⟩,⟨23815,1,257472512,927859,1559245,12751032⟩,⟨23879,1,258170880,928542,1559929,12750588⟩]⟩,by decide +kernel⟩]
def dStrip301:List ACompactBin:=eGroup301.map eMarkedCell.value
theorem dStrip301OK:dStrip dStrip301 301 385=true:=eMarkedCover eGroup301 301 385 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup385:List eMarkedCell:=[
 ⟨⟨385,400,⟨1606,1580,1190,1169,677,664⟩,#[⟨23942,1,258869248,928856,1560610,12749616⟩,⟨24006,1,259567616,929535,1561291,12749179⟩,⟨24069,1,260265984,929846,1561969,12748215⟩,⟨24132,1,260964352,930155,1562645,12747258⟩,⟨24196,1,261664768,930829,1563320,12746730⟩,⟨24259,1,262363136,931135,1563993,12745782⟩,⟨24323,1,263061504,931806,1564664,12745360⟩,⟨24386,1,263759872,932109,1565334,12744420⟩,⟨24449,1,264458240,932412,1566002,12743486⟩,⟨24513,1,265156608,933077,1566668,12743074⟩,⟨24576,1,265857024,933377,1567333,12742049⟩,⟨24640,1,266555392,934039,1567995,12741644⟩,⟨24703,1,267253760,934335,1568656,12740726⟩,⟨24767,1,267952128,934994,1569316,12740326⟩,⟨24830,1,268652544,935288,1569974,12739320⟩,⟨24893,1,269350912,935580,1570630,12738415⟩]⟩,by decide +kernel⟩,
 ⟨⟨401,408,⟨1623,1596,1204,1180,688,667⟩,#[⟨24957,1,270049280,936235,1571285,12738024⟩,⟨25020,1,270749696,936524,1571937,12738284⟩,⟨25084,1,271448064,937175,1572589,12737896⟩,⟨25147,1,272146432,937462,1573238,12737005⟩,⟨25210,1,272844800,937748,1573886,12736118⟩,⟨25274,1,273545216,938394,1574533,12735643⟩,⟨25337,1,274243584,938677,1575178,12734765⟩,⟨25401,1,274944000,939320,1575821,12734296⟩]⟩,by decide +kernel⟩,
 ⟨⟨409,416,⟨1627,1614,1205,1195,686,679⟩,#[⟨25464,1,275642368,939601,1576463,12733425⟩,⟨25528,1,276340736,940240,1577103,12733056⟩,⟨25591,1,277041152,940518,1577742,12732099⟩,⟨25654,1,277739520,940795,1578379,12731241⟩,⟨25718,1,278439936,941430,1579014,12730787⟩,⟨25781,1,279138304,941704,1579648,12729936⟩,⟨25845,1,279836672,942336,1580281,12729581⟩,⟨25908,1,280537088,942608,1580911,12728645⟩]⟩,by decide +kernel⟩,
 ⟨⟨417,432,⟨1663,1610,1235,1188,710,668⟩,#[⟨25972,1,281235456,943237,1581541,12728295⟩,⟨26035,1,281935872,943506,1582169,12727366⟩,⟨26098,1,282634240,943774,1582795,12726535⟩,⟨26162,1,283334656,944399,1583420,12726101⟩,⟨26225,1,284033024,944665,1584043,12725277⟩,⟨26289,1,284733440,945286,1584665,12724848⟩,⟨26352,1,285431808,945549,1585286,12724031⟩,⟨26416,1,286132224,946168,1585905,12723607⟩,⟨26479,1,286832640,946429,1586522,12722706⟩,⟨26543,1,287531008,947044,1587138,12722379⟩,⟨26606,1,288231424,947303,1587753,12721486⟩,⟨26669,1,288929792,947560,1588366,12720687⟩,⟨26733,1,289630208,948172,1588978,12720277⟩,⟨26796,1,290328576,948427,1589588,12719485⟩,⟨26860,1,291028992,949035,1590197,12719079⟩,⟨26923,1,291729408,949288,1590805,12718205⟩]⟩,by decide +kernel⟩,
 ⟨⟨433,438,⟨1659,1643,1229,1215,701,689⟩,#[⟨26987,1,292427776,949894,1591411,12717894⟩,⟨27050,1,293128192,950144,1592016,12717026⟩,⟨27114,1,293828608,950747,1592619,12716631⟩,⟨27177,1,294526976,950995,1593221,12715859⟩,⟨27240,1,295227392,951242,1593822,12715003⟩,⟨27304,1,295927808,951841,1594421,12714615⟩]⟩,by decide +kernel⟩,
 ⟨⟨439,454,⟨1683,1647,1248,1217,714,688⟩,#[⟨27367,1,296626176,952086,1595019,12713854⟩,⟨27431,1,297326592,952682,1595615,12713471⟩,⟨27494,1,298027008,952925,1596210,12712628⟩,⟨27558,1,298727424,953518,1596804,12712250⟩,⟨27621,1,299425792,953759,1597396,12711501⟩,⟨27685,1,300126208,954349,1597987,12711127⟩,⟨27748,1,300826624,954588,1598577,12711632⟩,⟨27812,1,301527040,955176,1599166,12711259⟩,⟨27875,1,302225408,955412,1599753,12710520⟩,⟨27938,1,302925824,955647,1600338,12709698⟩,⟨28002,1,303626240,956231,1600923,12709333⟩,⟨28065,1,304326656,956464,1601506,12708518⟩,⟨28129,1,305027072,957046,1602088,12708157⟩,⟨28192,1,305725440,957277,1602669,12707434⟩,⟨28256,1,306425856,957856,1603248,12707077⟩,⟨28319,1,307126272,958085,1603826,12706275⟩]⟩,by decide +kernel⟩,
 ⟨⟨455,470,⟨1699,1671,1259,1236,718,701⟩,#[⟨28383,1,307826688,958661,1604403,12705922⟩,⟨28446,1,308527104,958888,1604978,12705126⟩,⟨28510,1,309227520,959462,1605553,12704778⟩,⟨28573,1,309925888,959687,1606126,12704072⟩,⟨28637,1,310626304,960258,1606697,12703729⟩,⟨28700,1,311326720,960481,1607268,12702945⟩,⟨28764,1,312027136,961050,1607837,12702605⟩,⟨28827,1,312727552,961271,1608405,12701827⟩,⟨28890,1,313427968,961491,1608972,12701053⟩,⟨28954,1,314128384,962056,1609537,12700720⟩,⟨29017,1,314828800,962274,1610102,12699951⟩,⟨29081,1,315529216,962837,1610665,12699622⟩,⟨29144,1,316229632,963053,1611227,12698860⟩,⟨29208,1,316930048,963613,1611788,12698534⟩,⟨29271,1,317630464,963827,1612347,12697778⟩,⟨29335,1,318330880,964385,1612906,12697456⟩]⟩,by decide +kernel⟩,
 ⟨⟨471,482,⟨1711,1695,1267,1254,721,712⟩,#[⟨0,8,316050517,970520,1613463,12824318⟩,⟨0,8,316761410,971076,1614019,12823289⟩,⟨0,8,317472478,971630,1614573,12822257⟩,⟨0,8,318182505,972183,1615127,12821275⟩,⟨0,8,318893917,972736,1615680,12820240⟩,⟨0,8,319604285,973287,1616231,12819250⟩,⟨0,8,320314821,973837,1616781,12818259⟩,⟨0,8,321025526,974385,1617330,12817265⟩,⟨0,8,321736399,974933,1617878,12816270⟩,⟨0,8,322447441,975479,1618425,12815272⟩,⟨0,8,323157420,976024,1618970,12814322⟩,⟨0,8,323868797,976569,1619515,12813320⟩]⟩,by decide +kernel⟩]
def dStrip385:List ACompactBin:=eGroup385.map eMarkedCell.value
theorem dStrip385OK:dStrip dStrip385 385 483=true:=eMarkedCover eGroup385 385 483 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup483:List eMarkedCell:=[
 ⟨⟨483,490,⟨1724,1706,1277,1262,728,716⟩,#[⟨0,8,324431796,975706,1620058,12816625⟩,⟨0,8,325143186,976248,1620600,12815617⟩,⟨0,8,325853501,976789,1621141,12814662⟩,⟨0,8,326563979,977328,1621681,12813703⟩,⟨0,8,327274621,977867,1622220,12812743⟩,⟨0,8,327985427,978404,1622758,12811777⟩,⟨0,8,328696396,978941,1623294,12810812⟩,⟨0,8,329407529,979476,1623830,12809842⟩]⟩,by decide +kernel⟩,
 ⟨⟨491,494,⟨1726,1719,1278,1272,727,723⟩,#[⟨0,2,330138974,977568,1624364,12804718⟩,⟨0,2,330849216,978101,1624898,12803803⟩,⟨0,2,331560880,978633,1625430,12802836⟩,⟨0,2,332271440,979164,1625961,12801916⟩]⟩,by decide +kernel⟩,
 ⟨⟨495,500,⟨1733,1724,1283,1276,730,725⟩,#[⟨0,2,332918654,979001,1626491,12802618⟩,⟨0,2,333629396,979530,1627020,12801696⟩,⟨0,2,334340295,980057,1627548,12800771⟩,⟨0,2,335051354,980584,1628075,12799844⟩,⟨0,2,335761289,981110,1628601,12798965⟩,⟨0,2,336472662,981634,1629126,12798034⟩]⟩,by decide +kernel⟩,
 ⟨⟨501,506,⟨1740,1731,1288,1281,733,728⟩,#[⟨0,2,337119886,981121,1629650,12798307⟩,⟨0,2,337831439,981643,1630172,12798850⟩,⟨0,2,338541860,982165,1630694,12797962⟩,⟨0,2,339252433,982685,1631215,12797071⟩,⟨0,2,339963160,983204,1631734,12796178⟩,⟨0,2,340674040,983723,1632253,12795282⟩]⟩,by decide +kernel⟩,
 ⟨⟨507,512,⟨1747,1738,1294,1286,736,731⟩,#[⟨0,2,341322569,983207,1632770,12795515⟩,⟨0,2,342032320,983724,1633287,12794668⟩,⟨0,2,342743526,984239,1633802,12793769⟩,⟨0,2,343454885,984753,1634317,12792869⟩,⟨0,2,344165085,985266,1634830,12792015⟩,⟨0,2,344875433,985779,1635343,12791160⟩]⟩,by decide +kernel⟩,
 ⟨⟨513,520,⟨1756,1745,1300,1291,740,734⟩,#[⟨0,2,345502885,985261,1635854,12792191⟩,⟨0,2,346213357,985771,1636365,12791334⟩,⟨0,2,346923978,986281,1636875,12790475⟩,⟨0,2,347634746,986789,1637383,12789614⟩,⟨0,2,348345662,987296,1637891,12788751⟩,⟨0,2,349056726,987803,1638397,12787886⟩,⟨0,2,349767937,988308,1638903,12787019⟩,⟨0,2,350479297,988812,1639407,12786150⟩]⟩,by decide +kernel⟩,
 ⟨⟨521,528,⟨1766,1754,1307,1298,744,738⟩,#[⟨0,2,351105076,987950,1639911,12786819⟩,⟨0,2,351816558,988453,1640414,12785950⟩,⟨0,2,352526843,988954,1640915,12785128⟩,⟨0,2,353237271,989455,1641416,12784304⟩,⟨0,2,353949192,989954,1641916,12783429⟩,⟨0,2,354659908,990453,1642415,12782601⟩,⟨0,2,355370766,990951,1642913,12781772⟩,⟨0,2,356081767,991447,1643410,12780941⟩]⟩,by decide +kernel⟩,
 ⟨⟨529,536,⟨1775,1764,1314,1305,748,742⟩,#[⟨0,2,356708536,990585,1643906,12781576⟩,⟨0,2,357418291,991080,1644401,12780793⟩,⟨0,2,358129549,991574,1644895,12779959⟩,⟨0,2,358840950,992067,1645388,12779123⟩,⟨0,2,359551122,992559,1645880,12778335⟩,⟨0,2,360262806,993050,1646372,12777496⟩,⟨0,2,360973256,993540,1646862,12776704⟩,⟨0,2,361683843,994029,1647352,12775911⟩]⟩,by decide +kernel⟩]
def dStrip483:List ACompactBin:=eGroup483.map eMarkedCell.value
theorem dStrip483OK:dStrip dStrip483 483 537=true:=eMarkedCover eGroup483 483 537 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup537:List eMarkedCell:=[
 ⟨⟨537,552,⟨1793,1773,1327,1312,756,745⟩,#[⟨0,4,362227333,993504,1647840,12779959⟩,⟨0,4,362937867,993991,1648328,12779163⟩,⟨0,4,363648538,994478,1648815,12778366⟩,⟨0,4,364359347,994963,1649301,12777568⟩,⟨0,4,365070293,995448,1649786,12776767⟩,⟨0,4,365781377,995932,1650270,12775964⟩,⟨0,4,366492598,996415,1650753,12775161⟩,⟨0,4,367202555,996897,1651235,12774405⟩,⟨0,4,367914049,997378,1651717,12773598⟩,⟨0,4,368625680,997859,1652197,12772788⟩,⟨0,4,369336039,998338,1652677,12772027⟩,⟨0,4,370046531,998817,1653156,12771264⟩,⟨0,4,370758569,999294,1653634,12770449⟩,⟨0,4,371469327,999771,1654111,12769683⟩,⟨0,4,372180218,1000247,1654587,12768915⟩,⟨0,4,372891241,1000722,1655062,12768146⟩]⟩,by decide +kernel⟩,
 ⟨⟨553,568,⟨1810,1791,1340,1325,763,753⟩,#[⟨0,2,373454208,998511,1655537,12769447⟩,⟨0,2,374165213,998985,1656010,12768680⟩,⟨0,2,374876351,999457,1656483,12767911⟩,⟨0,2,375587621,999929,1656955,12767140⟩,⟨0,2,376297588,1000400,1657426,12766418⟩,⟨0,2,377009119,1000870,1657896,12765644⟩,⟨0,2,377720783,1001339,1658366,12764869⟩,⟨0,2,378431136,1001807,1658834,12764141⟩,⟨0,2,379141616,1002275,1659302,12763412⟩,⟨0,2,379853671,1002741,1659769,12762632⟩,⟨0,2,380564408,1003207,1660235,12761899⟩,⟨0,2,381275271,1003672,1660700,12761165⟩,⟨0,2,381986261,1004136,1661165,12760430⟩,⟨0,2,382697378,1004600,1661628,12759693⟩,⟨0,2,383408623,1005062,1662091,12758955⟩,⟨0,2,384119994,1005524,1662553,12758215⟩]⟩,by decide +kernel⟩,
 ⟨⟨569,576,⟨1818,1809,1346,1339,766,761⟩,#[⟨0,1,384766905,1003327,1663014,12756685⟩,⟨0,1,385478411,1003787,1663474,12755948⟩,⟨0,1,386188571,1004246,1663934,12755258⟩,⟨0,1,386900328,1004705,1664392,12754517⟩,⟨0,1,387610734,1005163,1664850,12753824⟩,⟨0,1,388322743,1005619,1665307,12753081⟩,⟨0,1,389033395,1006076,1665764,12752385⟩,⟨0,1,389744168,1006531,1666219,12751688⟩]⟩,by decide +kernel⟩,
 ⟨⟨577,588,⟨1832,1817,1356,1345,772,764⟩,#[⟨0,1,390328480,1005996,1666674,12754080⟩,⟨0,1,391039266,1006449,1667128,12753382⟩,⟨0,1,391750175,1006902,1667581,12752682⟩,⟨0,1,392461205,1007354,1668033,12751980⟩,⟨0,1,393172357,1007806,1668485,12751277⟩,⟨0,1,393883630,1008256,1668936,12752191⟩,⟨0,1,394595026,1008706,1669386,12751482⟩,⟨0,1,395306543,1009155,1669835,12750772⟩,⟨0,1,396016671,1009604,1670284,12750110⟩,⟨0,1,396728429,1010051,1670731,12749397⟩,⟨0,1,397438793,1010498,1671178,12748732⟩,⟨0,1,398150792,1010944,1671624,12748016⟩]⟩,by decide +kernel⟩,
 ⟨⟨589,604,⟨1849,1830,1369,1354,779,769⟩,#[⟨0,2,398713830,1009748,1672070,12750356⟩,⟨0,2,399424284,1010192,1672515,12749690⟩,⟨0,2,400136379,1010636,1672958,12748973⟩,⟨0,2,400847068,1011079,1673402,12748304⟩,⟨0,2,401557873,1011521,1673844,12747634⟩,⟨0,2,402268795,1011963,1674286,12746962⟩,⟨0,2,402979833,1012404,1674727,12746289⟩,⟨0,2,403690988,1012844,1675167,12745614⟩,⟨0,2,404402259,1013283,1675606,12744939⟩,⟨0,2,405113646,1013721,1676045,12744262⟩,⟨0,2,405825151,1014159,1676483,12743583⟩,⟨0,2,406535221,1014596,1676920,12742953⟩,⟨0,2,407246956,1015033,1677357,12742272⟩,⟨0,2,407958807,1015468,1677793,12741590⟩,⟨0,2,408669216,1015903,1678228,12740956⟩,⟨0,2,409379736,1016337,1678662,12740320⟩]⟩,by decide +kernel⟩,
 ⟨⟨605,620,⟨1868,1844,1384,1364,789,774⟩,#[⟨0,2,409879232,1015140,1679096,12744616⟩,⟨0,2,410591175,1015572,1679529,12743932⟩,⟨0,2,411301666,1016004,1679961,12743294⟩,⟨0,2,412013839,1016436,1680393,12742607⟩,⟨0,2,412724555,1016866,1680823,12741968⟩,⟨0,2,413435382,1017296,1681253,12741328⟩,⟨0,2,414146320,1017726,1681683,12740686⟩,⟨0,2,414857370,1018154,1682112,12740043⟩,⟨0,2,415568531,1018582,1682540,12739398⟩,⟨0,2,416279803,1019009,1682967,12738752⟩,⟨0,2,416991186,1019435,1683393,12738106⟩,⟨0,2,417702681,1019861,1683819,12737457⟩,⟨0,2,418414287,1020286,1684245,12736808⟩,⟨0,2,419124405,1020711,1684669,12736207⟩,⟨0,2,419836231,1021134,1685093,12735555⟩,⟨0,2,420546564,1021557,1685516,12734952⟩]⟩,by decide +kernel⟩,
 ⟨⟨621,636,⟨1882,1863,1393,1379,793,784⟩,#[⟨0,1,421173449,1018747,1685939,12733537⟩,⟨0,1,421885462,1019169,1686360,12732888⟩,⟨0,1,422595975,1019590,1686781,12732286⟩,⟨0,1,423306594,1020010,1687202,12731683⟩,⟨0,1,424018936,1020430,1687622,12731030⟩,⟨0,1,424729769,1020848,1688041,12730425⟩,⟨0,1,425440709,1021267,1688459,12729819⟩,⟨0,1,426151754,1021684,1688877,12729211⟩,⟨0,1,426862905,1022101,1689294,12728603⟩,⟨0,1,427574163,1022517,1689710,12727993⟩,⟨0,1,428285526,1022933,1690126,12727382⟩,⟨0,1,428996996,1023348,1690541,12726770⟩,⟨0,1,429708571,1023762,1690956,12726157⟩,⟨0,1,430420253,1024176,1691370,12725542⟩,⟨0,1,431130396,1024589,1691783,12724976⟩,⟨0,1,431842287,1025001,1692195,12724359⟩]⟩,by decide +kernel⟩,
 ⟨⟨637,648,⟨1894,1880,1402,1391,798,790⟩,#[⟨0,1,432447044,1023493,1692607,12724979⟩,⟨0,1,433158970,1023904,1693018,12724364⟩,⟨0,1,433869348,1024314,1693429,12723796⟩,⟨0,1,434581485,1024724,1693839,12723178⟩,⟨0,1,435292067,1025133,1694248,12722608⟩,⟨0,1,436002749,1025541,1694657,12722036⟩,⟨0,1,436715199,1025949,1695065,12721416⟩,⟨0,1,437426086,1026356,1695472,12720842⟩,⟨0,1,438137073,1026763,1695879,12720268⟩,⟨0,1,438848162,1027169,1696285,12719692⟩,⟨0,1,439559351,1027574,1696690,12719116⟩,⟨0,1,440270641,1027979,1697095,12718538⟩]⟩,by decide +kernel⟩]
def dStrip537:List ACompactBin:=eGroup537.map eMarkedCell.value
theorem dStrip537OK:dStrip dStrip537 537 649=true:=eMarkedCover eGroup537 537 649 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup649:List eMarkedCell:=[
 ⟨⟨649,660,⟨1906,1892,1411,1400,803,796⟩,#[⟨0,1,440876066,1026477,1697500,12719143⟩,⟨0,1,441587386,1026880,1697903,12718566⟩,⟨0,1,442298808,1027283,1698306,12717988⟩,⟨0,1,443010330,1027685,1698709,12717409⟩,⟨0,1,443720260,1028087,1699110,12716878⟩,⟨0,1,444431982,1028488,1699511,12716297⟩,⟨0,1,445143804,1028888,1699912,12715715⟩,⟨0,1,445855727,1029288,1700312,12715132⟩,⟨0,1,446566047,1029687,1700711,12714597⟩,⟨0,1,447278169,1030085,1701110,12714012⟩,⟨0,1,447988683,1030483,1701508,12713475⟩,⟨0,1,448699292,1030881,1701905,12712936⟩]⟩,by decide +kernel⟩,
 ⟨⟨661,672,⟨1925,1897,1427,1402,815,794⟩,#[⟨0,2,449156343,1031911,1702302,12720267⟩,⟨0,2,449868458,1032308,1702699,12719676⟩,⟨0,2,450578956,1032703,1703094,12719133⟩,⟨0,4,451289548,1033098,1703489,12718591⟩,⟨0,4,452001961,1033492,1703884,12717997⟩,⟨0,2,452712747,1033886,1704278,12717451⟩,⟨0,2,453423629,1034279,1704671,12716904⟩,⟨0,2,454136339,1034672,1705064,12716308⟩,⟨0,2,454847415,1035064,1705456,12715760⟩,⟨0,2,455558586,1035455,1705848,12715210⟩,⟨0,2,456269852,1035846,1706239,12714660⟩,⟨0,2,456981214,1036236,1706629,12714108⟩]⟩,by decide +kernel⟩,
 ⟨⟨673,688,⟨1940,1909,1438,1410,822,799⟩,#[⟨0,4,457544290,1035044,1707019,12716201⟩,⟨0,4,458255612,1035433,1707408,12715651⟩,⟨0,4,458965280,1035822,1707797,12715148⟩,⟨0,4,459676791,1036210,1708185,12714595⟩,⟨0,4,460388397,1036597,1708572,12714041⟩,⟨0,4,461100099,1036984,1708959,12713486⟩,⟨0,4,461811897,1037370,1709345,12712930⟩,⟨0,4,462522026,1037756,1709731,12712422⟩,⟨0,4,463234012,1038141,1710116,12711865⟩,⟨0,4,463946093,1038525,1710501,12711306⟩,⟨0,4,464656498,1038909,1710885,12710796⟩,⟨0,4,465368768,1039292,1711269,12710234⟩,⟨0,4,466079356,1039675,1711652,12709722⟩,⟨0,4,466790034,1040058,1712034,12709210⟩,⟨0,4,467502586,1040439,1712416,12708645⟩,⟨0,4,468213447,1040820,1712797,12708131⟩]⟩,by decide +kernel⟩,
 ⟨⟨689,704,⟨1949,1930,1443,1428,822,811⟩,#[⟨0,1,468924398,1037443,1713178,12704001⟩,⟨0,1,469635440,1037823,1713558,12703489⟩,⟨0,1,470348366,1038202,1713938,12702928⟩,⟨0,1,471059591,1038581,1714317,12702415⟩,⟨0,1,471770906,1038960,1714696,12701901⟩,⟨0,1,472482312,1039337,1715074,12701386⟩,⟨0,1,473193807,1039715,1715451,12700871⟩,⟨0,1,473903586,1040092,1715828,12700402⟩,⟨0,1,474615259,1040468,1716204,12699885⟩,⟨0,1,475327023,1040843,1716580,12699367⟩,⟨0,1,476038878,1041219,1716955,12698847⟩,⟨0,1,476749003,1041593,1717330,12698376⟩,⟨0,1,477461036,1041967,1717704,12697855⟩,⟨0,1,478173158,1042341,1718078,12697333⟩,⟨0,1,478883544,1042714,1718451,12696859⟩,⟨0,1,479595845,1043086,1718824,12698199⟩]⟩,by decide +kernel⟩,
 ⟨⟨705,720,⟨1963,1946,1453,1440,827,818⟩,#[⟨0,1,480200147,1041291,1719196,12698521⟩,⟨0,1,480912468,1041662,1719568,12697996⟩,⟨0,1,481623042,1042033,1719939,12697519⟩,⟨0,1,482333701,1042403,1720309,12697041⟩,⟨0,1,483046288,1042773,1720679,12696513⟩,⟨0,1,483757119,1043143,1721049,12696033⟩,⟨0,1,484468036,1043511,1721418,12695553⟩,⟨0,1,485180888,1043880,1721786,12695023⟩,⟨0,1,485891978,1044248,1722154,12694541⟩,⟨0,1,486603152,1044615,1722521,12694058⟩,⟨0,1,487314412,1044982,1722888,12693574⟩,⟨0,1,488025756,1045348,1723255,12693089⟩,⟨0,1,488737185,1045714,1723620,12692604⟩,⟨0,1,489448700,1046079,1723986,12692118⟩,⟨0,1,490160299,1046444,1724351,12691631⟩,⟨0,1,490871984,1046808,1724715,12691143⟩]⟩,by decide +kernel⟩,
 ⟨⟨721,736,⟨1985,1954,1471,1444,841,818⟩,#[⟨0,2,491285681,1047171,1725079,12698406⟩,⟨0,2,491995227,1047535,1725442,12697965⟩,⟨0,2,492706732,1047897,1725805,12697475⟩,⟨0,2,493418322,1048260,1726167,12696984⟩,⟨0,2,494129998,1048621,1726529,12696491⟩,⟨0,2,494841758,1048982,1726891,12695999⟩,⟨0,2,495553604,1049343,1727251,12695505⟩,⟨0,2,496265534,1049703,1727612,12695011⟩,⟨0,2,496975654,1050063,1727972,12694565⟩,⟨0,2,497687752,1050422,1728331,12694068⟩,⟨0,2,498399935,1050781,1728690,12693572⟩,⟨0,2,499110299,1051139,1729048,12693123⟩,⟨0,2,499822649,1051497,1729406,12692625⟩,⟨0,2,500533175,1051854,1729763,12692175⟩,⟨0,2,501245693,1052211,1730120,12691675⟩,⟨0,2,501956381,1052567,1730477,12691224⟩]⟩,by decide +kernel⟩,
 ⟨⟨737,752,⟨2000,1969,1482,1455,847,824⟩,#[⟨0,2,502540609,1051079,1730833,12692312⟩,⟨0,2,503251278,1051435,1731188,12691862⟩,⟨0,2,503962026,1051789,1731543,12691410⟩,⟨0,2,504674779,1052144,1731898,12690909⟩,⟨0,2,505385690,1052498,1732252,12690456⟩,⟨0,2,506096680,1052851,1732605,12690002⟩,⟨0,2,506807750,1053204,1732958,12689547⟩,⟨0,2,507520835,1053557,1733311,12689044⟩,⟨0,2,508232067,1053909,1733663,12688587⟩,⟨0,2,508943379,1054260,1734014,12688131⟩,⟨0,2,509654771,1054611,1734366,12687673⟩,⟨0,2,510366242,1054962,1734716,12687216⟩,⟨0,2,511077793,1055312,1735067,12686757⟩,⟨0,2,511789424,1055661,1735416,12686297⟩,⟨0,2,512501134,1056011,1735766,12685837⟩,⟨0,2,513210967,1056359,1736114,12685425⟩]⟩,by decide +kernel⟩,
 ⟨⟨753,764,⟨2003,1991,1483,1473,844,837⟩,#[⟨0,1,513987534,1052756,1736463,12679852⟩,⟨0,1,514699570,1053104,1736811,12679394⟩,⟨0,1,515409721,1053451,1737158,12678985⟩,⟨0,1,516121915,1053798,1737505,12678526⟩,⟨0,1,516832217,1054145,1737852,12678115⟩,⟨0,1,517544567,1054491,1738198,12677655⟩,⟨0,1,518256998,1054836,1738543,12677194⟩,⟨0,1,518967528,1055181,1738888,12676781⟩,⟨0,1,519680116,1055526,1739233,12676319⟩,⟨0,1,520390798,1055870,1739577,12675905⟩,⟨0,1,521101554,1056214,1739921,12675490⟩,⟨0,1,521814376,1056557,1740265,12675026⟩]⟩,by decide +kernel⟩]
def dStrip649:List ACompactBin:=eGroup649.map eMarkedCell.value
theorem dStrip649OK:dStrip dStrip649 649 765=true:=eMarkedCover eGroup649 649 765 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup765:List eMarkedCell:=[
 ⟨⟨765,776,⟨2017,1998,1494,1478,852,839⟩,#[⟨0,1,522353891,1056297,1740607,12678244⟩,⟨0,1,523066636,1056639,1740950,12677780⟩,⟨0,1,523777462,1056981,1741292,12677363⟩,⟨0,1,524488363,1057323,1741633,12676945⟩,⟨0,1,525201342,1057664,1741975,12676478⟩,⟨0,1,525912395,1058004,1742315,12676059⟩,⟨0,1,526623522,1058344,1742655,12675639⟩,⟨0,1,527334723,1058684,1742995,12675219⟩,⟨0,1,528045999,1059023,1743335,12674798⟩,⟨0,1,528757350,1059362,1743673,12674376⟩,⟨0,1,529468774,1059700,1744012,12673954⟩,⟨0,1,530180274,1060038,1744350,12673531⟩]⟩,by decide +kernel⟩,
 ⟨⟨777,788,⟨2025,2012,1499,1489,853,846⟩,#[⟨0,1,530871596,1058277,1744688,12671775⟩,⟨0,1,531583217,1058615,1745025,12671353⟩,⟨0,1,532294913,1058951,1745361,12670931⟩,⟨0,1,533006683,1059287,1745698,12670508⟩,⟨0,1,533716492,1059623,1746034,12670132⟩,⟨0,1,534428409,1059958,1746369,12669708⟩,⟨0,1,535140400,1060293,1746704,12669283⟩,⟨0,1,535852465,1060628,1747039,12668857⟩,⟨0,1,536562559,1060962,1747373,12668479⟩,⟨0,1,537274771,1061295,1747707,12668053⟩,⟨0,1,537987057,1061629,1748040,12667625⟩,⟨0,1,538697363,1061961,1748373,12667245⟩]⟩,by decide +kernel⟩,
 ⟨⟨789,804,⟨2039,2023,1509,1496,859,851⟩,#[⟨0,1,539282235,1060805,1748705,12668539⟩,⟨0,1,539992514,1061137,1749037,12668159⟩,⟨0,1,540704925,1061469,1749369,12667731⟩,⟨0,1,541415345,1061800,1749700,12667350⟩,⟨0,1,542127902,1062130,1750031,12666921⟩,⟨0,1,542838463,1062461,1750361,12666539⟩,⟨0,1,543551166,1062791,1750691,12666108⟩,⟨0,1,544261868,1063120,1751021,12665725⟩,⟨0,1,544974718,1063449,1751350,12665293⟩,⟨0,1,545685561,1063778,1751679,12664908⟩,⟨0,1,546396473,1064106,1752007,12664524⟩,⟨0,1,547109542,1064434,1752335,12664090⟩,⟨0,1,547820595,1064761,1752662,12663704⟩,⟨0,1,548531717,1065088,1752989,12663317⟩,⟨0,1,549242909,1065414,1753316,12662930⟩,⟨0,1,549954170,1065741,1753642,12662542⟩]⟩,by decide +kernel⟩,
 ⟨⟨805,820,⟨2052,2037,1519,1507,865,857⟩,#[⟨0,1,550537377,1064291,1753968,12663602⟩,⟨0,1,551250713,1064616,1754293,12663167⟩,⟨0,1,551962019,1064941,1754618,12662779⟩,⟨0,1,552673394,1065266,1754943,12662391⟩,⟨0,1,553384838,1065590,1755267,12662002⟩,⟨0,1,554096351,1065914,1755591,12661612⟩,⟨0,1,554807933,1066237,1755915,12661222⟩,⟨0,1,555519585,1066560,1756238,12660831⟩,⟨0,1,556231305,1066883,1756560,12660440⟩,⟨0,1,556943095,1067205,1756883,12660049⟩,⟨0,1,557654955,1067526,1757204,12659656⟩,⟨0,1,558364753,1067848,1757526,12659312⟩,⟨0,1,559076748,1068169,1757847,12658918⟩,⟨0,1,559788812,1068489,1758168,12658524⟩,⟨0,1,560500946,1068810,1758488,12658130⟩,⟨0,1,561211008,1069129,1758808,12657783⟩]⟩,by decide +kernel⟩,
 ⟨⟨821,836,⟨2066,2050,1529,1517,871,862⟩,#[⟨0,1,561794678,1067978,1759127,12659061⟩,⟨0,1,562506854,1068297,1759446,12658666⟩,⟨0,1,563219098,1068616,1759765,12658271⟩,⟨0,1,563929261,1068934,1760083,12657923⟩,⟨0,1,564641642,1069252,1760401,12657527⟩,⟨0,1,565354092,1069570,1760719,12657130⟩,⟨0,1,566064451,1069887,1761036,12656781⟩,⟨0,1,566777037,1070203,1761353,12656383⟩,⟨0,1,567487527,1070520,1761669,12656032⟩,⟨0,1,568200249,1070836,1761985,12655633⟩,⟨0,1,568910870,1071151,1762301,12655282⟩,⟨0,1,569623727,1071466,1762616,12654882⟩,⟨0,1,570334478,1071781,1762931,12654529⟩,⟨0,1,571045293,1072096,1763246,12654176⟩,⟨0,1,571758353,1072410,1763560,12653774⟩,⟨0,1,572469299,1072723,1763873,12653420⟩]⟩,by decide +kernel⟩,
 ⟨⟨837,852,⟨2086,2057,1546,1520,883,861⟩,#[⟨0,1,572924544,1073330,1764187,12658960⟩,⟨0,1,573635300,1073643,1764500,12658604⟩,⟨0,1,574348311,1073955,1764813,12658200⟩,⟨0,1,575059197,1074268,1765125,12657843⟩,⟨0,1,575770147,1074579,1765437,12657486⟩,⟨0,1,576483361,1074891,1765748,12657080⟩,⟨0,1,577194441,1075202,1766059,12656722⟩,⟨0,1,577905586,1075513,1766370,12656363⟩,⟨0,1,578616795,1075823,1766681,12656004⟩,⟨0,1,579328067,1076133,1766991,12655644⟩,⟨0,1,580039403,1076442,1767300,12655284⟩,⟨0,1,580753019,1076752,1767610,12654875⟩,⟨0,1,581464486,1077061,1767919,12654514⟩,⟨0,1,582176017,1077369,1768227,12654152⟩,⟨0,1,582887612,1077677,1768535,12653790⟩,⟨0,1,583599270,1077985,1768843,12653427⟩]⟩,by decide +kernel⟩,
 ⟨⟨853,868,⟨2093,2077,1549,1537,882,874⟩,#[⟨0,1,584331054,1074504,1769151,12649566⟩,⟨0,1,585042865,1074811,1769458,12649207⟩,⟨0,1,585754740,1075117,1769765,12648846⟩,⟨0,1,586466679,1075424,1770071,12648485⟩,⟨0,1,587178682,1075730,1770377,12648124⟩,⟨0,1,587890749,1076035,1770683,12647762⟩,⟨0,1,588600634,1076341,1770988,12647448⟩,⟨0,1,589312826,1076645,1771293,12647085⟩,⟨0,1,590025082,1076950,1771598,12646721⟩,⟨0,1,590737402,1077254,1771902,12646357⟩,⟨0,1,591447530,1077558,1772206,12646041⟩,⟨0,1,592159975,1077862,1772510,12645676⟩,⟨0,1,592872484,1078165,1772813,12645311⟩,⟨0,1,593582793,1078468,1773116,12644993⟩,⟨0,1,594295428,1078770,1773418,12644627⟩,⟨0,1,595005856,1079072,1773720,12644308⟩]⟩,by decide +kernel⟩,
 ⟨⟨869,884,⟨2107,2089,1560,1546,888,878⟩,#[⟨0,1,595589099,1078219,1774022,12645768⟩,⟨0,1,596301768,1078520,1774324,12645401⟩,⟨0,1,597012223,1078821,1774625,12645082⟩,⟨0,1,597725017,1079122,1774926,12644714⟩,⟨0,1,598435592,1079423,1775226,12644394⟩,⟨0,1,599148512,1079723,1775526,12644026⟩,⟨0,1,599859207,1080022,1775826,12643705⟩,⟨0,1,600572252,1080322,1776125,12643335⟩,⟨0,1,601283067,1080621,1776425,12643013⟩,⟨0,1,601993940,1080919,1776723,12642691⟩,⟨0,1,602707172,1081218,1777022,12642320⟩,⟨0,1,603418165,1081515,1777320,12641997⟩,⟨0,1,604129217,1081813,1777617,12641673⟩,⟨0,1,604840328,1082110,1777915,12641349⟩,⟨0,1,605553807,1082407,1778212,12640977⟩,⟨0,1,606265038,1082704,1778509,12640652⟩]⟩,by decide +kernel⟩]
def dStrip765:List ACompactBin:=eGroup765.map eMarkedCell.value
theorem dStrip765OK:dStrip dStrip765 765 885=true:=eMarkedCover eGroup765 765 885 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup885:List eMarkedCell:=[
 ⟨⟨885,900,⟨2119,2103,1568,1556,893,885⟩,#[⟨0,1,606869827,1080992,1778805,12640959⟩,⟨0,1,607581050,1081287,1779101,12640635⟩,⟨0,1,608292332,1081583,1779397,12640310⟩,⟨0,1,609003673,1081878,1779692,12639985⟩,⟨0,1,609715072,1082173,1779987,12639660⟩,⟨0,1,610426529,1082468,1780282,12639334⟩,⟨0,1,611140377,1082762,1780576,12638959⟩,⟨0,1,611851955,1083056,1780870,12638632⟩,⟨0,1,612563591,1083350,1781164,12638305⟩,⟨0,1,613275286,1083643,1781457,12637977⟩,⟨0,1,613987039,1083936,1781750,12637649⟩,⟨0,1,614698852,1084229,1782043,12637320⟩,⟨0,1,615408375,1084521,1782336,12637039⟩,⟨0,1,616120302,1084813,1782628,12636710⟩,⟨0,1,616832287,1085105,1782919,12636380⟩,⟨0,1,617544331,1085396,1783211,12636050⟩]⟩,by decide +kernel⟩,
 ⟨⟨901,916,⟨2131,2116,1578,1566,898,890⟩,#[⟨0,1,618147955,1084262,1783502,12636825⟩,⟨0,1,618859991,1084552,1783793,12636495⟩,⟨0,1,619572087,1084843,1784083,12636164⟩,⟨0,1,620284240,1085133,1784373,12635833⟩,⟨0,1,620996453,1085423,1784663,12635502⟩,⟨0,1,621706353,1085712,1784953,12635218⟩,⟨0,1,622418680,1086001,1785242,12634886⟩,⟨0,1,623131066,1086290,1785531,12634554⟩,⟨0,1,623843510,1086578,1785819,12634221⟩,⟨0,1,624553631,1086867,1786108,12633935⟩,⟨0,1,625266191,1087154,1786395,12633602⟩,⟨0,1,625978809,1087442,1786683,12633267⟩,⟨0,1,626689095,1087729,1786970,12632981⟩,⟨0,1,627401827,1088016,1787257,12632646⟩,⟨0,1,628112223,1088303,1787544,12632358⟩,⟨0,1,628825070,1088589,1787830,12632022⟩]⟩,by decide +kernel⟩,
 ⟨⟨917,932,⟨2144,2129,1587,1575,904,896⟩,#[⟨0,1,629408309,1087174,1788116,12632978⟩,⟨0,1,630118723,1087460,1788402,12632691⟩,⟨0,1,630831597,1087745,1788687,12632355⟩,⟨0,1,631542121,1088030,1788973,12632067⟩,⟨0,1,632255109,1088315,1789257,12634142⟩,⟨0,1,632965742,1088599,1789542,12633850⟩,⟨0,1,633678846,1088884,1789826,12633510⟩,⟨0,1,634389588,1089167,1790110,12633218⟩,⟨0,1,635100383,1089451,1790393,12632925⟩,⟨0,1,635813658,1089734,1790677,12632584⟩,⟨0,1,636524562,1090017,1790960,12632290⟩,⟨0,1,637235520,1090299,1791242,12631996⟩,⟨0,1,637948965,1090582,1791525,12631654⟩,⟨0,1,638660033,1090864,1791807,12631359⟩,⟨0,1,639371154,1091145,1792088,12631064⟩,⟨0,1,640082328,1091427,1792370,12630768⟩]⟩,by decide +kernel⟩,
 ⟨⟨933,948,⟨2156,2142,1596,1584,909,901⟩,#[⟨0,1,640688453,1090299,1792651,12631472⟩,⟨0,1,641399618,1090580,1792932,12631177⟩,⟨0,1,642110835,1090860,1793212,12630881⟩,⟨0,1,642822106,1091140,1793492,12630585⟩,⟨0,1,643535885,1091420,1793772,12630241⟩,⟨0,1,644247265,1091700,1794052,12629944⟩,⟨0,1,644958698,1091979,1794331,12629647⟩,⟨0,1,645670185,1092258,1794610,12629349⟩,⟨0,1,646381725,1092537,1794889,12629051⟩,⟨0,1,647093319,1092815,1795167,12628753⟩,⟨0,1,647804966,1093093,1795446,12628455⟩,⟨0,1,648516666,1093371,1795723,12628156⟩,⟨0,1,649228419,1093648,1796001,12627856⟩,⟨0,1,649940226,1093925,1796278,12627556⟩,⟨0,1,650652087,1094202,1796555,12627256⟩,⟨0,1,651364000,1094479,1796832,12626956⟩]⟩,by decide +kernel⟩,
 ⟨⟨949,956,⟨2163,2154,1601,1594,911,906⟩,#[⟨0,1,652033682,1093354,1797108,12626420⟩,⟨0,1,652745656,1093630,1797384,12626119⟩,⟨0,1,653457684,1093906,1797660,12625819⟩,⟨0,1,654167269,1094181,1797936,12625566⟩,⟨0,1,654879401,1094456,1798211,12625265⟩,⟨0,1,655591586,1094731,1798486,12624963⟩,⟨0,1,656303824,1095006,1798760,12624661⟩,⟨0,1,657016116,1095280,1799035,12624359⟩]⟩,by decide +kernel⟩,
 ⟨⟨957,972,⟨2182,2153,1617,1591,924,902⟩,#[⟨0,1,657447510,1096674,1799309,12630289⟩,⟨0,1,658159604,1096948,1799583,12629985⟩,⟨0,1,658871752,1097222,1799856,12629680⟩,⟨0,1,659583953,1097495,1800129,12629376⟩,⟨0,1,660293688,1097768,1800402,12629119⟩,⟨0,1,661005993,1098040,1800675,12628813⟩,⟨0,1,661718352,1098312,1800947,12628507⟩,⟨0,1,662430764,1098584,1801219,12628201⟩,⟨0,1,663143229,1098856,1801491,12627894⟩,⟨0,1,663853215,1099128,1801763,12627635⟩,⟨0,1,664565784,1099399,1802034,12627328⟩,⟨0,1,665278407,1099670,1802305,12627020⟩,⟨0,1,665988543,1099940,1802575,12626760⟩,⟨0,1,666701269,1100211,1802846,12626452⟩,⟨0,1,667411504,1100481,1803116,12626191⟩,⟨0,1,668124334,1100750,1803386,12625882⟩]⟩,by decide +kernel⟩,
 ⟨⟨973,988,⟨2202,2158,1634,1592,937,899⟩,#[⟨0,2,668556623,1101863,1803655,12631510⟩,⟨0,2,669269261,1102132,1803925,12631199⟩,⟨0,2,669979398,1102401,1804194,12630936⟩,⟨0,2,670692140,1102670,1804462,12630625⟩,⟨0,2,671404937,1102938,1804731,12630313⟩,⟨0,2,672115222,1103207,1804999,12630050⟩,⟨0,2,672828122,1103474,1805267,12629737⟩,⟨0,2,673538507,1103742,1805535,12629473⟩,⟨0,2,674251511,1104009,1805802,12629160⟩,⟨0,2,674961994,1104276,1806069,12628895⟩,⟨0,2,675675102,1104543,1806336,12628581⟩,⟨0,2,676385684,1104809,1806602,12628315⟩,⟨0,2,677098896,1105076,1806869,12628001⟩,⟨0,2,677809577,1105342,1807135,12627735⟩,⟨0,2,678522893,1105607,1807400,12627419⟩,⟨0,2,679233673,1105873,1807666,12627152⟩]⟩,by decide +kernel⟩,
 ⟨⟨989,1004,⟨2200,2184,1628,1615,928,918⟩,#[⟨0,1,680139061,1100842,1807931,12619411⟩,⟨0,1,680850139,1101107,1808196,12619148⟩,⟨0,1,681561266,1101371,1808461,12618884⟩,⟨0,1,682275043,1101636,1808725,12618571⟩,⟨0,1,682986268,1101900,1808989,12618306⟩,⟨0,1,683697542,1102163,1809253,12618041⟩,⟨0,1,684408863,1102427,1809517,12617776⟩,⟨0,1,685120232,1102690,1809780,12617510⟩,⟨0,1,685834266,1102953,1810043,12617196⟩,⟨0,1,686545734,1103216,1810306,12616930⟩,⟨0,1,687257250,1103478,1810568,12616663⟩,⟨0,1,687968815,1103741,1810831,12616396⟩,⟨0,1,688680427,1104003,1811093,12616129⟩,⟨0,1,689392087,1104264,1811354,12615861⟩,⟨0,1,690103796,1104526,1811616,12615593⟩,⟨0,1,690815552,1104787,1811877,12615325⟩]⟩,by decide +kernel⟩]
def dStrip885:List ACompactBin:=eGroup885.map eMarkedCell.value
theorem dStrip885OK:dStrip dStrip885 885 1005=true:=eMarkedCover eGroup885 885 1005 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup1005:List eMarkedCell:=[
 ⟨⟨1005,1020,⟨2212,2196,1637,1624,933,923⟩,#[⟨0,1,691419209,1103672,1812138,12616036⟩,⟨0,1,692130950,1103932,1812399,12615768⟩,⟨0,1,692842740,1104193,1812659,12615499⟩,⟨0,1,693554577,1104453,1812919,12615231⟩,⟨0,1,694266462,1104713,1813179,12614962⟩,⟨0,1,694978396,1104972,1813439,12614693⟩,⟨0,1,695690378,1105232,1813698,12614423⟩,⟨0,1,696402407,1105491,1813958,12614153⟩,⟨0,1,697114485,1105750,1814216,12613883⟩,⟨0,1,697826611,1106008,1814475,12613613⟩,⟨0,1,698538785,1106267,1814734,12613342⟩,⟨0,1,699251007,1106525,1814992,12613071⟩,⟨0,1,699960607,1106782,1815250,12612848⟩,⟨0,1,700672922,1107040,1815507,12612576⟩,⟨0,1,701385285,1107297,1815765,12612304⟩,⟨0,1,702097697,1107554,1816022,12612031⟩]⟩,by decide +kernel⟩,
 ⟨⟨1021,1023,⟨2212,2209,1637,1635,932,930⟩,#[⟨0,1,702831605,1105897,1816279,12610005⟩,⟨0,1,703541451,1106153,1816535,12609781⟩,⟨0,1,704254026,1106410,1816792,12609509⟩]⟩,by decide +kernel⟩]
def dStrip1005:List ACompactBin:=eGroup1005.map eMarkedCell.value
theorem dStrip1005OK:dStrip dStrip1005 1005 1024=true:=eMarkedCover eGroup1005 1005 1024 (by decide +kernel)
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 300000 in
def eGroup77:List eMarkedCell:=[
 ⟨⟨77,77,⟨895,894,666,665,379,378⟩,#[⟨4518,128,46288896,643261,1138705,13620269⟩]⟩,by decide +kernel⟩,
 ⟨⟨78,79,⟨905,898,673,667,384,379⟩,#[⟨4580,32,46956544,645402,1142088,13605380⟩,⟨4642,16,47626240,647506,1145427,13590211⟩]⟩,by decide +kernel⟩,
 ⟨⟨80,81,⟨913,906,680,673,387,383⟩,#[⟨4705,16,48295936,650183,1148725,13577395⟩,⟨4767,16,48967680,652213,1151981,13562810⟩]⟩,by decide +kernel⟩,
 ⟨⟨82,83,⟨921,914,685,680,391,386⟩,#[⟨4829,8,49637376,654209,1155198,13547663⟩,⟨4892,8,50309120,656773,1158375,13537463⟩]⟩,by decide +kernel⟩,
 ⟨⟨84,85,⟨929,922,691,685,394,389⟩,#[⟨4954,8,50978816,658701,1161515,13524923⟩,⟨5016,8,51650560,660597,1164617,13513867⟩]⟩,by decide +kernel⟩,
 ⟨⟨86,87,⟨944,923,704,684,404,386⟩,#[⟨5079,16,52324352,663058,1167683,13512817⟩,⟨5141,16,52996096,664891,1170714,13502726⟩]⟩,by decide +kernel⟩,
 ⟨⟨88,91,⟨953,938,708,697,404,396⟩,#[⟨5203,4,53667840,666695,1173710,13483231⟩,⟨5266,4,54341632,669059,1176672,13475193⟩,⟨5328,4,55015424,670804,1179601,13465114⟩,⟨5391,4,55689216,673107,1182498,13457690⟩]⟩,by decide +kernel⟩,
 ⟨⟨92,96,⟨974,950,725,705,414,399⟩,#[⟨5453,4,56363008,674797,1185363,13449466⟩,⟨5515,4,57036800,676460,1188197,13440488⟩,⟨5578,4,57710592,678677,1191000,13433888⟩,⟨5640,8,58386432,680289,1193774,13425026⟩,⟨5703,8,59062272,682452,1196519,13418421⟩]⟩,by decide +kernel⟩]
def dStrip77:List ACompactBin:=eGroup77.map eMarkedCell.value
theorem dStrip77OK:dStrip dStrip77 77 97=true:=eMarkedCover eGroup77 77 97 (by decide +kernel)
end Wick

/-! ### EulerDataA -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
structure dEulerData(k:ℕ) where
 G:ℝ→ℝ
 f:ℝ→ℝ
 analytic:AnalyticOnNhd ℝ G (Ici 0)
 small:∀t:ℝ,0<t→t<R_conv k/2→G t=(A_series k (t:ℂ)).re
 initial:1-2*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤f 1
 slope:∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>f x/x) ((2*(k:ℝ)*(G (R_conv k*y)-1)-1)/y^2) y
def dEulerPos(k:ℕ):Prop:=∀z:dEulerData k,∀u:ℝ,1≤u→0<z.f u

end Wick
end
end

/-! ### EulerPeakA -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem ePeak(m:ℕ)(hk:5≤ m+3)(ca:2*((m+3:ℕ):ℝ)≤ gLeft (m+1))
 (z:dEulerData (m+3))
 {L:ℝ}(lp:0<L):
 let k:=m+3;let r:=gammaRoot k;let a:=gLeft (m+1);let b:=gRight (m+1);let V:=hcut k (m+1)
 Sector.pInner (m:=m) 0+(k:ℝ)⁻¹*(lobeExp (m+1) L-mass (Ioc a b)+modeBlock r modeAngle L V a-modeBlock r (fun j=>modeAngle (positiveArm j)) L (2*(k:ℝ)) a+wingTotal k L)≤ z.G (R_conv k*L^k):=by
 let k:=m+3;let r:=gammaRoot k;let a:=gLeft (m+1);let b:=gRight (m+1);let V:=hcut k (m+1);let c:=2*(k:ℝ)
 let ph:=fun j:Fin k=>modeAngle (positiveArm j)
 have kp:0<(k:ℝ):=by dsimp [k];positivity
 have k3:3≤ k:=by dsimp [k];omega
 have rep:=full_vertical_rep (m+1) hk z.G z.analytic z.small L lp
 rw [verticalRep,show (↑k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.re_ofReal_mul,Complex.re_sum] at rep
 simp only [Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,Finset.sum_sub_distrib] at rep
 have eq:z.G (R_conv k*L^k)=(k:ℝ)⁻¹*(modeBlock r modeAngle L 0 b+(wingTotal k L-modeBlock r ph L c b)):=by
  simpa only [modeBlock,wingTotal,Complex.re_sum] using rep
 have v:=denseInnerFloor m lp.le
 change Sector.pInner (m:=m) 0≤(k:ℝ)⁻¹*modeBlock r modeAngle L 0 b-(k:ℝ)⁻¹*modeBlock r modeAngle L V b at v
 have va:V≤ a:=lower_cut m
 have ab:a≤ b:=by exact (gammaRoot_inc k).monotone (Fin.le_last (⟨m+1,by dsimp [k];omega⟩:Fin k))
 rw [modeBlock_split r modeAngle L (hcut_nn k (m+1)) va ab] at v
 rw [modeBlock_split r ph L (a:=c) (b:=a) (c:=b) (show 0≤c by dsimp [c];positivity) ca ab] at eq
 have gain:=mul_le_mul_of_nonneg_left (final_lobe_gain (m+1) lp.le) (inv_nonneg.mpr kp.le)
 change (k:ℝ)⁻¹*(lobeExp (m+1) L-mass (Ioc a b))≤(k:ℝ)⁻¹*(modeBlock r modeAngle L a b-modeBlock r ph L a b) at gain
 change Sector.pInner (m:=m) 0+(k:ℝ)⁻¹*(lobeExp (m+1) L-mass (Ioc a b)+modeBlock r modeAngle L V a-modeBlock r ph L c a+wingTotal k L)≤ z.G (R_conv k*L^k)
 rw [eq];linarith only [v,gain]
end Wick
end
end

/-! ### EulerEnvA -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eEnvelope(m:ℕ)(hk:5≤ m+3)(z:dEulerData (m+3)){L h P E W:ℝ}(lp:0<L)
 (va:1≤ hcut (m+3) (m+1))(ca:2*((m+3:ℕ):ℝ)≤ gLeft (m+1))
 (hv:h≤ hcut (m+3) (m+1))(ha:h≤ gLeft (m+1))
 (gain:P≤((m+3:ℕ):ℝ)⁻¹*lobeExp (m+1) L)
 (axis:-E≤((m+3:ℕ):ℝ)⁻¹*(modeBlock (gammaRoot (m+3)) modeAngle L (hcut (m+3) (m+1)) (gLeft (m+1))-
 modeBlock (gammaRoot (m+3)) (fun j=> modeAngle (positiveArm j)) L (2*((m+3:ℕ):ℝ)) (gLeft (m+1))))
 (wing:-W≤((m+3:ℕ):ℝ)⁻¹*wingTotal (m+3) L):
 1+P-E-W-2*Real.exp (-h)≤ z.G (R_conv (m+3)*L^(m+3)):=by
  let k:=m+3
  let K:ℝ:=k
  let V:=hcut k (m+1)
  let a:=gLeft (m+1)
  let b:=gRight (m+1)
  have kp:1≤ K:=by dsimp [k,K];exact_mod_cast (show 1≤ m+3 by omega)
  have kin:0≤ K⁻¹:=inv_nonneg.mpr (zero_le_one.trans kp)
  have kiv:K⁻¹≤1:=inv_le_one_of_one_le₀ kp
  have ap:1≤ a:=va.trans (lower_cut m)
  have iy:=inner_mass_floor_at m (V:=V) rfl va
  have ma:=mass_interval_cap (b:=b) ap
  have aa:Real.exp (-a)≤ Real.exp (-h):=Real.exp_le_exp.mpr (neg_le_neg ha)
  have vv:Real.exp (-V)≤ Real.exp (-h):=Real.exp_le_exp.mpr (neg_le_neg hv)
  have mm:K⁻¹*mass (Ioc a b)≤ Real.exp (-h):=by
    calc _≤ K⁻¹*Real.exp (-h):=mul_le_mul_of_nonneg_left (ma.trans aa) kin
         _≤1*Real.exp (-h):=mul_le_mul_of_nonneg_right kiv (Real.exp_pos _).le
         _=_:=one_mul _
  have bnd:=ePeak m hk ca z lp
  dsimp only at bnd
  dsimp only [K,k,V,a,b] at iy vv mm
  linarith only [iy,vv,mm,bnd,gain,axis,wing]

end Wick
end
end

/-! ### EulerAirA -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eAir(m:ℕ)(hk:1024 ≤ m+3)(z:dEulerData (m+3)){T:ℝ}(tt:10 ≤ T)(cube:((m+3:ℕ):ℝ)=T^3):
 let k:=m+3;let b:=gRight (m+1);∃l:ℝ,1 ≤ l ∧ ∀L:ℝ,1 ≤ L→
 1+airGain k b (l*L)-airLoss k b T (l*L) ≤ z.G (R_conv k*L^k):=by
 let k:=m+3;let K:ℝ:=k;let b:=gRight (m+1);let a:=gLeft (m+1);let v:=hcut k (m+1);let r:=gammaRoot k
 have kp:0 < K:=by dsimp [K,k];positivity
 have k0:0 < k:=by dsimp [k];omega
 have kB:1024 ≤ K:=by dsimp only [K,k];exact_mod_cast hk
 have tp:0 < T:=by linarith only [tt]
 have rel:100*T ≤ K:=by
   have q:=pow_le_pow_left₀ (by norm_num:0 ≤ (10:ℝ)) tt 2
   change K=T^3 at cube;nlinarith only [q,cube,mul_le_mul_of_nonneg_right q tp.le]
 have edge:4*K-7*T ≤ b:=seven_last_root (m+1) T (by linarith only [tt]) cube
 have gap:15/4*T ≤ b-a:=coarse_last_gap (m+1) tt cube
 have alt:a ≤ airEnd b T:=by dsimp [airEnd];linarith only [gap]
 have bu:b ≤ 4*K:=(gammaRoot_lt_four k (Fin.last (m+2))).le
 have ap:0 < energyShelf k (b-4):=mul_pos kp (Real.exp_pos _)
 obtain ⟨d,hm,cr,dl,du,amin⟩:=coarse_peak_box (m+1) tt cube
 let A:=ampP r d;let l:=A/energyShelf k (b-4)
 have eq:l*energyShelf k (b-4)=A:=div_mul_cancel₀ _ ap.ne'
 obtain ⟨ll,env⟩:=amplitude_scaled_low k k0 dl du bu amin cr
 change 1 ≤ l at ll
 have root:(gammaPoly k).eval d≠0:=by
   have p:=pow_pos (ap.trans_le amin) k
   have pw:(ampP r d)^k=|gammaP k d|:=by dsimp only [r,ampP];rw [←Finset.abs_prod,Fintype.card_fin,Real.rpow_inv_natCast_pow (abs_nonneg _) k0.ne'];rfl
   intro n;rw [gamma_eval_eq] at n;rw [pw,n,abs_zero] at p;exact (lt_irrefl _ p)
 refine ⟨l,ll,?_⟩
 intro L lp
 let Y:=l*L
 have L0:0 < L:=zero_lt_one.trans_le lp
 have ym:1 ≤ Y:=one_le_mul_of_one_le_of_one_le ll lp
 have Ly:L ≤ Y:=le_mul_of_one_le_left L0.le ll
 have shel:=shelf_lobe_lower (m+1) (d₀:=b-4) (d₁:=b-1) (w:=3/4) (A:=A) (L:=L) (by linarith only [edge,rel,kB,tt]) dl du
   (by norm_num) (amp_nonneg _ _) L0.le (by change a ≤ d-3/4;linarith only [gap,dl,tt]) hm.2.le
   (by change 4*(3/4:ℝ)^2*K ≤ b-4;linarith only [edge,rel,kB,tt]) (by linarith only [edge,rel,kB,tt]) cr root le_rfl
 have ge:airGain k b Y ≤ K⁻¹*lobeExp (m+1) L:=by
   apply le_trans _ shel;apply le_of_eq;unfold airGain
   congr 2;unfold airAmp airJ;change energyShelf k (b-4)*(1-_)* (l*L)-_=A*(1-_)*L-_
   rw [←eq];ring
 have ax:=one_axis_endpoint m hk lp ym alt (fun x hx=>by
   have xp:0 ≤ x:=(show 0 ≤ 2*K by positivity).trans hx.1
   have zz:=mul_le_mul_of_nonneg_left (env x xp (hx.2.trans hm.1.le)) L0.le
   apply zz.trans_eq;change L*(l*K*_)=Y*K*_;dsimp only [Y];ring)
 have wing:=radau_wing_sum k (by dsimp only [k];omega) lp
 have ww:-(airWing K*Real.exp ((19/16*Y-2)*K)) ≤ K⁻¹*wingTotal k L:=by
   apply le_trans _ wing
   apply neg_le_neg
   apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [Ly]) kp.le)) _
   change 0 ≤ (3+2*Real.log K)/Real.sqrt K;exact div_nonneg (by linarith only [Real.log_nonneg (show 1 ≤ K by linarith only [kB])]) (Real.sqrt_nonneg _)
 have cv:2*K ≤ v:=(third_above_cut m (by omega)).le
 have va:v ≤ a:=lower_cut m
 have sig:=eEnvelope m (by omega) z (h:=2*K) L0 (by change 1 ≤ v;linarith only [cv,kB]) (cv.trans va) cv (cv.trans va) ge ax ww
 change 1+airGain k b Y-airLoss k b T Y ≤ _
 apply le_trans _ sig
 let X:=airW K*(Real.exp (Y*K-2*K)+Real.exp (Y*airS k b T-airEnd b T))
 let W:=airWing K*Real.exp ((19/16*Y-2)*K)
 let g:=airGain k b Y
 change 1+g-(X+W+3*Real.exp (-2*K)) ≤ 1+g-(X+Real.exp (-(2*K)))-W-2*Real.exp (-(2*K))
 rw [neg_mul];apply le_of_eq;ring

end Wick
end
end

/-! ### EulerWindowA -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eAnchor(m:ℕ)(z:dEulerData (m+3))(hk:64 ≤ m+3){d d0 d1 A0 B BV BA v0 a0:ℝ}
 (dm:d∈Ioo (gLeft (m+1)) (gRight (m+1)))(crit:(Polynomial.derivative (gammaPoly (m+3))).eval d=0)
 (dl:d0 ≤ d)(du:d ≤ d1)(d4:d1 ≤ 4*((m+3:ℕ):ℝ))(wide:3*((m+3:ℕ):ℝ) ≤ hcut (m+3) (m+1))
 (enough:4*(3/4:ℝ)^2*((m+3:ℕ):ℝ) ≤ d0)(left:gLeft (m+1) ≤ d-3/4)
 (ap:0<A0)(amp:A0 ≤ ampP (gammaRoot (m+3)) d)(kb:((m+3:ℕ):ℝ) ≤ B)
 (cash:A0*Real.exp ((2*((m+3:ℕ):ℝ)-d0+Real.log ((4*((m+3:ℕ):ℝ)+1)/(4*((m+3:ℕ):ℝ)+1-d1)))/(2*((m+3:ℕ):ℝ))) ≤ B)
 (vl:v0 ≤ hcut (m+3) (m+1))(al:a0 ≤ gLeft (m+1))
 (bv:B*Real.exp ((hcut (m+3) (m+1)-2*((m+3:ℕ):ℝ))/(2*((m+3:ℕ):ℝ))) ≤ BV)
 (ba:B*Real.exp ((gLeft (m+1)-2*((m+3:ℕ):ℝ))/(2*((m+3:ℕ):ℝ))) ≤ BA):
 let k:=m+3;∃l:ℝ,1 ≤ l ∧ ∀L:ℝ,1 ≤ L→1+fGain k d0 d1 A0 (l*L)-fLoss k B BV BA v0 a0 (l*L) ≤ 
 z.G (R_conv k*L^k):=by
 let k:=m+3;let K:ℝ:=k;let r:=gammaRoot k;let b:=gRight (m+1);let a:=gLeft (m+1);let v:=hcut k (m+1)
 let A:=ampP r d;let l:=A/A0
 have k0:0<k:=by dsimp [k];omega
 have kp:0<K:=Nat.cast_pos.mpr k0
 have kr:5 ≤ K:=by dsimp only [K,k];exact_mod_cast (show 5 ≤ m+3 by omega)
 have ll:1 ≤ l:=(one_le_div ap).mpr amp
 have lp:0<l:=zero_lt_one.trans_le ll
 have eq:l*A0=A:=div_mul_cancel₀ _ ap.ne'
 have esc:=mul_le_mul_of_nonneg_left cash lp.le
 rw [←mul_assoc,eq] at esc
 have cv:2*K ≤ v:=by change 3*K ≤ v at wide;linarith only [wide,kp]
 have va:v ≤ a:=lower_cut m
 have root:(gammaPoly k).eval d≠0:=by
   have p:=pow_pos (ap.trans_le amp) k
   have pw:(ampP r d)^k=|gammaP k d|:=by dsimp only [r,ampP];rw [←Finset.abs_prod,Fintype.card_fin,Real.rpow_inv_natCast_pow (abs_nonneg _) k0.ne'];rfl
   intro n;rw [gamma_eval_eq] at n;rw [pw,n,abs_zero] at p;exact (lt_irrefl _ p)
 refine ⟨l,ll,?_⟩;intro L one
 let Y:=l*L
 have L0:=zero_lt_one.trans_le one
 have Ly:L ≤ Y:=le_mul_of_one_le_left L0.le ll
 have ds:0<d0:=by change 4*(3/4:ℝ)^2*K ≤ d0 at enough;linarith only [enough,kp]
 have dc:(3/4:ℝ)^2 ≤ d0:=by change 4*(3/4:ℝ)^2*K ≤ d0 at enough;linarith only [enough,kr]
 have shel:=shelf_lobe_lower (m+1) (d₀:=d0) (d₁:=d1) (w:=3/4) (A:=A) (L:=L) ds dl du (by norm_num)
   (amp_nonneg _ _) L0.le left dm.2.le enough dc crit root le_rfl
 have gain:fGain K d0 d1 A0 Y ≤ K⁻¹*lobeExp (m+1) L:=by
   apply le_trans _ shel;apply le_of_eq;unfold fGain;congr 2
   change l*L*(A0*(1-_))-_ = A*(1-_)*L-_;rw [←eq];ring
 have bv':l*B*Real.exp ((v-2*K)/(2*K)) ≤ l*BV:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left bv lp.le
 have ba':l*B*Real.exp ((a-2*K)/(2*K)) ≤ l*BA:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left ba lp.le
 have ax:=middle_axis_price m (by omega) one wide vl al (kb.trans (le_mul_of_one_le_left (kp.le.trans kb) ll)) bv' ba'
   (fun x hx=>anchored_sonin k k0 dl du d4 le_rfl le_rfl esc crit ((show 0 ≤ 2*K by positivity).trans hx.1) (hx.2.trans dm.1.le))
 have wing:=radau_wing_sum k (by dsimp [k];omega) one
 have ww:-(airWing K*Real.exp ((19/16*Y-2)*K)) ≤ K⁻¹*wingTotal k L:=by
   apply le_trans _ wing;apply neg_le_neg
   apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [Ly]) kp.le)) _
   change 0 ≤ (3+2*Real.log K)/Real.sqrt K;exact div_nonneg (by linarith only [Real.log_nonneg (show 1 ≤ K by linarith only [kr])]) (Real.sqrt_nonneg _)
 have sig:=eEnvelope m (by omega) z (h:=2*K) L0 (by change 1 ≤ v;linarith only [cv,kr]) (cv.trans va) cv (cv.trans va) gain ax ww
 apply le_trans _ sig;unfold fLoss
 simp only [neg_mul]
 change _  ≤  1+fGain K d0 d1 A0 Y-(_*(Real.exp (L*(l*B)-2*K)+Real.exp (L*(l*BV)-v0))+ _*(Real.exp (L*(l*B)-2*K)+Real.exp (L*(l*BA)-a0))+Real.exp (-(2*K)))- _-2*Real.exp (-(2*K))
 rw [show L*(l*B)=Y*B by dsimp only [Y];ring,show L*(l*BV)=Y*BV by dsimp only [Y];ring,show L*(l*BA)=Y*BA by dsimp only [Y];ring]
 apply le_of_eq;ring
theorem eFrameSignal(m:ℕ)(z:dEulerData (m+3))(p:ScalarFrame)(hk:p.k=m+3)(large:64 ≤ m+3)
 (actual:ActualWindow m p)(base:basePrc p)(axis:axPrc p):
 let k:=m+3;∃l:ℝ,1 ≤ l ∧ ∀L:ℝ,1 ≤ L→
 1+fGain k p.d0 p.d1 p.amp (l*L)-fLoss k p.b p.bv p.ba p.v0 p.a0 (l*L) ≤
 z.G (R_conv k*L^k):=by
 let k:=m+3;let K:ℝ:=k
 have PK:((valK p):ℝ)=K:=by simp [valK,K,k,hk]
 have kp:0<K:=by dsimp only [K,k];positivity
 obtain ⟨kd,np,hp,amp,sl,sh,dpos,pn,slo,shu,lg,ww,wo,wi,dsq,gg,wn,on,inn⟩:=base
 obtain ⟨zd,d4,dim,v3,arm,kn,rl,cc,vv,aa⟩:=axis
 have d4r:(p.d1:ℝ) ≤ 4*K:=by rw [←PK];exact_mod_cast d4
 have Kb:K ≤ (p.b:ℝ):=by rw [←PK];exact_mod_cast kn
 have rg:0<(4*valK p+1)/(4*valK p+1-p.d1):=by
   apply div_pos <;> have R:0<valK p:=Nat.cast_pos.mpr kd <;> linarith only [R,d4]
 have logpr:=fine_log_upper _ _ rg rl
 push_cast at logpr
 rw [PK] at logpr
 have cash: (p.amp:ℝ)*Real.exp ((2*K-(p.d0:ℝ)+Real.log ((4*K+1)/(4*K+1-(p.d1:ℝ))))/(2*K)) ≤ (p.b:ℝ):=by
   apply fine_exp_upper _ _ _ amp.le cc
   push_cast;rw [PK];apply div_le_div_of_nonneg_right _ (by positivity);linarith only [logpr]
 have lo:(p.b:ℝ)*Real.exp ((hcut k (m+1)-2*K)/(2*K)) ≤ (p.bv:ℝ):=by
   apply fine_exp_upper _ _ _ ((Nat.cast_nonneg _).trans kn) vv
   push_cast;rw [PK];apply div_le_div_of_nonneg_right _ (by positivity);linarith only [actual.vhi]
 have hi:(p.b:ℝ)*Real.exp ((gLeft (m+1)-2*K)/(2*K)) ≤ (p.ba:ℝ):=by
   apply fine_exp_upper _ _ _ ((Nat.cast_nonneg _).trans kn) aa
   push_cast;rw [PK];apply div_le_div_of_nonneg_right _ (by positivity);linarith only [actual.ahi]
 apply eAnchor m z large actual.dm actual.der actual.dl actual.du d4r ?_ ?_ ?_ (by exact_mod_cast amp) actual.peak Kb cash actual.vlo actual.alo lo hi
 · apply le_trans _ actual.vlo;change 3*K ≤ _;rw [←PK];exact_mod_cast v3
 · change 4*(3/4:ℝ)^2*K ≤ (p.d0:ℝ);rw [←PK];have t:=(Rat.cast_le (K:=ℝ)).mpr dim;push_cast at t;exact t
 · have rr:((p.a1:ℝ)) ≤ (p.d0:ℝ)-3/4:=by have t:=(Rat.cast_le (K:=ℝ)).mpr arm;push_cast at t;exact t
   linarith only [actual.ahi,actual.dl,rr]

end Wick
end
end

/-! ### EulerHighA -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eCash1024(m:ℕ)(hk:1024 ≤ m+3)(z:dEulerData (m+3)){u:ℝ}(uone:1≤u):
 0 < z.f u:=by
 have up:0≤u:=zero_le_one.trans uone
 let k:=m+3;let K:ℝ:=k;let R:=R_conv k
 let f:=z.f;let S:=fun y:ℝ=>z.G (R*y)
 let b:=gRight (m+1);let T:=Real.exp (Real.log K/3);let H:=airH k b;let w:=airEnd b T
 let A:=airW K;let W:=airWing K;let s:=airS k b T
 have kn:0 < k:=by dsimp [k];omega
 have kl:1024 ≤ K:=by dsimp only [K,k];exact_mod_cast hk
 have kp:0 < K:=Nat.cast_pos.mpr kn
 have cube:K=T^3:=by dsimp only [T];rw [←Real.exp_nat_mul,show ((3:ℕ):ℝ)*(Real.log K/3)=Real.log K by norm_num  <;>ring,Real.exp_log kp]
 have tt:10 ≤ T:=by
   apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide:3≠0)).mp
   rw [←cube];linarith only [kl]
 have bl:4*K-7*T ≤ b:=seven_last_root (m+1) T (by linarith only [tt]) cube
 have bu:b ≤ 4*K:=(gammaRoot_lt_four k (Fin.last (m+2))).le
 obtain ⟨l,ll,en⟩:=eAir m hk z tt cube
 have lp:0 < l:=zero_lt_one.trans_le ll
 obtain ⟨_,_,_,ho,hu,sl,ep⟩:=coarse_cash_bounds k tt cube bl bu
 obtain ⟨an,au,wn,wu⟩:=airWeightsAll K kl
 have rp:=R_conv_pos k
 have price:0≤Real.sqrt K*Real.exp (-rootCenter k):=mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
 have ini:1-6*Real.sqrt K*Real.exp (-rootCenter k)≤f 1:=by
  have i:=z.initial;change 1-2*Real.sqrt K*Real.exp (-rootCenter k)≤f 1 at i
  have n:0≤Real.sqrt K*Real.exp (-rootCenter k):=by positivity
  linarith only [i,n]
 have one:0 < f 1:=(radius_margin_pos m).trans_le ini
 have dy(y:ℝ)(yp:0 < y):HasDerivAt (fun t=>f t/t) ((2*K*(S y-1)-1)/y^2) y:=z.slope y yp
 have small(y:ℝ)(ly:l ≤ y)(yh:y ≤ H):0 < f ((y/l)^k):=by
   apply lowCashAll (S:=S) (s:=s) (w:=w) k kl hu sl ep ll ly yh an au wn wu ini
   · intro t ht;exact dy _ (pow_pos (div_pos (lp.trans_le ht.1) lp) _)
   · intro t ht
     have a:=en (t/l) ((one_le_div lp).mpr ht.1)
     rw [show l*(t/l)=t by field_simp [lp.ne']] at a
     have g:0 ≤ airGain k b t:=by unfold airGain;positivity
     change 1+airGain k b t-airLoss k b T t ≤ S ((t/l)^k) at a
     rw [air_to_normal] at a
     change 1+airGain k b t-normLoss K A W s w t ≤ S ((t/l)^k) at a
     change 1-normLoss K A W s w t ≤ S ((t/l)^k)
     linarith only [a,g]
 let p:=max 1 (H/l)
 have p1:1 ≤ p:=le_max_left _ _
 have pp:0 < p:=zero_lt_one.trans_le p1
 have start:0 < f (p^k):=by
   rcases le_total (H/l) 1 with h|h
   · have q:p=1:=max_eq_left h;simpa only [q,one_pow] using one
   · have q:p=H/l:=max_eq_right h;rw [q];exact small H ((one_le_div lp).mp h) le_rfl
 let Z:=fun y:ℝ=>y^(K⁻¹)
 have zz(y:ℝ)(nn:0 ≤ y):(Z y)^k=y:=Real.rpow_inv_natCast_pow nn kn.ne'
 have zp(y:ℝ)(nn:0 ≤ y):0 ≤ Z y:=Real.rpow_nonneg nn _
 have uz:1 ≤ Z u:=(pow_le_pow_iff_left₀ zero_le_one (zp u up) kn.ne').mp (by rw [one_pow,zz u up];exact uone)
 change 0 < f u
 by_cases under:Z u ≤ p
 · rcases le_total (H/l) 1 with h|h
   · have eq:p=1:=max_eq_left h;rw [eq] at under;have v:Z u=1:=le_antisymm under uz;have uu:=zz u up;rw [v,one_pow] at uu;simpa only [←uu] using one
   · have eq:p=H/l:=max_eq_right h
     have x:=small (l*Z u) (le_mul_of_one_le_right lp.le uz) (by rw [eq] at under;exact (mul_comm l (Z u)) ▸ (le_div_iff₀ lp).mp under)
     rwa [mul_div_cancel_left₀ _ lp.ne',zz u up] at x
 have high:p^k ≤ u:=by rw [←zz u up];exact pow_le_pow_left₀ pp.le (le_of_not_ge under) k
 apply high_transport_air (S:=S) (K:=K) (H:=p^k) kp (pow_pos pp _) high start (fun y hy=>dy y ((pow_pos pp _).trans_le hy))
 intro y hy
 have yn:0 ≤ y:=(pow_nonneg pp.le _).trans hy
 have yz:p ≤ Z y:=(pow_le_pow_iff_left₀ pp.le (zp y yn) kn.ne').mp (by rw [zz y yn];exact hy)
 have large:H ≤ l*Z y:=by have g:(H/l) ≤ Z y:=(le_max_right _ _).trans yz;rw [mul_comm];exact (div_le_iff₀ lp).mp g
 have scalar:=highCashAll k kl tt cube bl bu large
 have q:=en (Z y) (p1.trans yz)
 change 1+airGain k b (l*Z y)-airLoss k b T (l*Z y) ≤ S ((Z y)^k) at q
 rw [zz y yn] at q;linarith only [scalar,q]

theorem eHigh1024(k:ℕ)(hk:1024≤k):dEulerPos k:=by
 obtain ⟨m,rfl⟩:∃m:ℕ,k=m+3:=⟨k-3,by omega⟩
 exact fun z u h=>eCash1024 m hk z h
end Wick
end
end

/-! ### EulerGateB -/
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eTransfer(m:ℕ)(z:dEulerData (m+3)){l H:ℝ}{G M:ℝ→ℝ}(ll:1 ≤ l)
 (en:∀L:ℝ,1 ≤ L→1+G (l*L)-M (l*L) ≤ z.G (R_conv (m+3)*L^(m+3)))
 (lo:∀y:ℝ,l ≤ y→y ≤ H→0 < z.f ((y/l)^(m+3)))
 (hi:∀Y:ℝ,H ≤ Y→1/(2*((m+3:ℕ):ℝ)) ≤ G Y-M Y)
 {u:ℝ}(uone:1≤u):0 < z.f u:=by
 have up:0≤u:=zero_le_one.trans uone
 let k:=m+3;let K:ℝ:=k;let R:=R_conv k
 let f:=z.f;let S:=fun y:ℝ=>z.G (R*y)
 have kn:0 < k:=by dsimp [k];omega
 have kp:0 < K:=Nat.cast_pos.mpr kn
 have lp:0 < l:=zero_lt_one.trans_le ll
 have rp:=R_conv_pos k
 have ini:1-6*Real.sqrt K*Real.exp (-rootCenter k)≤f 1:=by
  have i:=z.initial;change 1-2*Real.sqrt K*Real.exp (-rootCenter k)≤f 1 at i
  have n:0≤Real.sqrt K*Real.exp (-rootCenter k):=by positivity
  linarith only [i,n]
 have one:0 < f 1:=(radius_margin_pos m).trans_le ini
 have dy(y:ℝ)(yp:0 < y):HasDerivAt (fun t=>f t/t) ((2*K*(S y-1)-1)/y^2) y:=z.slope y yp
 have small(y:ℝ)(ly:l ≤ y)(yh:y ≤ H):0 < f ((y/l)^k):=lo y ly yh
 let p:=max 1 (H/l)
 have p1:1 ≤ p:=le_max_left _ _
 have pp:0 < p:=zero_lt_one.trans_le p1
 have start:0 < f (p^k):=by
   rcases le_total (H/l) 1 with h|h
   · have q:p=1:=max_eq_left h;simpa only [q,one_pow] using one
   · have q:p=H/l:=max_eq_right h;rw [q];exact small H ((one_le_div lp).mp h) le_rfl
 let Z:=fun y:ℝ=>y^(K⁻¹)
 have zz(y:ℝ)(nn:0 ≤ y):(Z y)^k=y:=Real.rpow_inv_natCast_pow nn kn.ne'
 have zp(y:ℝ)(nn:0 ≤ y):0 ≤ Z y:=Real.rpow_nonneg nn _
 have uz:1 ≤ Z u:=(pow_le_pow_iff_left₀ zero_le_one (zp u up) kn.ne').mp (by rw [one_pow,zz u up];exact uone)
 change 0 < f u
 by_cases under:Z u ≤ p
 · rcases le_total (H/l) 1 with h|h
   · have eq:p=1:=max_eq_left h;rw [eq] at under;have v:Z u=1:=le_antisymm under uz;have uu:=zz u up;rw [v,one_pow] at uu;simpa only [←uu] using one
   · have eq:p=H/l:=max_eq_right h
     have x:=small (l*Z u) (le_mul_of_one_le_right lp.le uz) (by rw [eq] at under;exact (mul_comm l (Z u)) ▸ (le_div_iff₀ lp).mp under)
     rwa [mul_div_cancel_left₀ _ lp.ne',zz u up] at x
 have high:p^k ≤ u:=by rw [←zz u up];exact pow_le_pow_left₀ pp.le (le_of_not_ge under) k
 apply high_transport_air (S:=S) (K:=K) (H:=p^k) kp (pow_pos pp _) high start (fun y hy=>dy y ((pow_pos pp _).trans_le hy))
 intro y hy
 have yn:0 ≤ y:=(pow_nonneg pp.le _).trans hy
 have yz:p ≤ Z y:=(pow_le_pow_iff_left₀ pp.le (zp y yn) kn.ne').mp (by rw [zz y yn];exact hy)
 have large:H ≤ l*Z y:=by have g:(H/l) ≤ Z y:=(le_max_right _ _).trans yz;rw [mul_comm];exact (div_le_iff₀ lp).mp g
 have scalar:=hi _ large
 have q:=en (Z y) (p1.trans yz)
 change 1+G (l*Z y)-M (l*Z y) ≤ S ((Z y)^k) at q
 rw [zz y yn] at q;linarith only [scalar,q]
theorem eFrame(m:ℕ)(z:dEulerData (m+3))(p:ScalarFrame)(hk:p.k=m+3)(kh:64 ≤ m+3)
 (ac:ActualWindow m p)(base:basePrc p)(axis:axPrc p)(high:highPrc p)(low:lowPrc p)
 {u:ℝ}(uone:1≤u):0<z.f u:=by
 have up:0≤u:=zero_le_one.trans uone
 let k:=m+3;let K:ℝ:=k;let R:=R_conv k
 let f:=z.f;let S:=fun y:ℝ=>z.G (R*y)
 have kn:0<k:=by dsimp [k];omega
 have kp:0<K:=Nat.cast_pos.mpr kn
 have rp:=R_conv_pos k
 have dy(y:ℝ)(yp:0<y):HasDerivAt (fun t=>f t/t) ((2*K*(S y-1)-1)/y^2) y:=z.slope y yp
 obtain ⟨l,ll,en⟩:=eFrameSignal m z p hk kh ac base axis
 have lp:=zero_lt_one.trans_le ll
 have dpos:(0:ℝ)<(p.d1:ℝ):=by
   have d0:(0:ℝ)<(p.d0:ℝ):=by exact_mod_cast axis.1
   exact d0.trans_le (ac.dl.trans ac.du)
 apply eTransfer m z (H:=(p.H:ℝ)) ll en ?_ ?_ uone
 · intro y ly yh
   have ff:=fee_upper p base
   rw [hk] at ff
   have ini:1-(fee p:ℝ) ≤ f 1:=by
     have a:=z.initial
     have nn:0≤Real.sqrt K*Real.exp (-rootCenter k):=by positivity
     change 1-2*Real.sqrt K*Real.exp (-rootCenter k)≤f 1 at a
     change 6*Real.sqrt K*Real.exp (-rootCenter k)≤_ at ff
     linarith only [ff,a,nn]
   have nn:0 ≤ fee p:=by unfold fee fineHiVal;have s:=base;obtain ⟨_,_,_,_,_,sh,_⟩:=s;positivity
   have hp:=base.2.2.1
   have np:=base.2.1
   have small:=low
   change testedTotal (pList p) p.k p.panels p.H (fee p)<1 at small
   rw [hk] at small
   apply rational_low (S:=S) (pList p) k p.panels p.H (fee p) kn np hp nn (pMass_nonneg p base) small ll ly yh ini
   · intro t tt;exact dy _ (pow_pos (div_pos (lp.trans_le tt.1) lp) _)
   · intro t tt
     have z:=en (t/l) ((one_le_div lp).mpr tt.1)
     rw [show l*(t/l)=t by field_simp [lp.ne']] at z
     change 1+fGain k p.d0 p.d1 p.amp t-fLoss k p.b p.bv p.ba p.v0 p.a0 t ≤ S ((t/l)^k) at z
     have g:0 ≤ fGain k p.d0 p.d1 p.amp t:=by unfold fGain;positivity
     have b:=frame_loss_rate p base t;rw [hk] at b
     change fLoss k p.b p.bv p.ba p.v0 p.a0 t ≤ arealSum (pList p) t at b
     linarith only [z,g,b]
 · intro Y hy
   have z:=frame_high_ray p base high (by exact_mod_cast dpos) hy
   simpa only [hk] using z

theorem eFullFrame(m:ℕ)(p:ScalarFrame)(hk:p.k=m+3)(kh:64 ≤ m+3)(ac:ActualWindow m p)(b:basePrc p)(a:axPrc p)(hi:highPrc p)(lo:lowPrc p):dEulerPos (m+3):=fun z u hu=>eFrame m z p hk kh ac b a hi lo hu
end Wick
end
end

/-! ### EulerBinA -/
section
namespace Wick
theorem eAnActual(k:ℕ)(p:ScalarFrame)(e:ANEdges)(pk:p.k=k)(khi:64≤k)(f:ANFacts k e)(pr:anFrameCheck p e):dEulerPos k:=by
 let m:=k-3
 have mk:m+3=k:=by dsimp [m];omega
 have pkm:p.k=m+3:=pk.trans mk.symm
 obtain ⟨g,a,b,c,d⟩:=pr
 have w:=Classical.choice (anWindow m p pkm e (pk.symm ▸ f) g)
 rw [←mk]
 exact eFullFrame m p pkm (by omega) w a b c d
theorem eAnPointActual(k:ℕ)(p:ScalarFrame)(e:ANEdges)(z:ANPoint)(pk:p.k=k)(khi:64≤k)(f:ANFacts k e)(pr:anPointCheck p e z):dEulerPos k:=by
 let m:=k-3
 have mk:m+3=k:=by dsimp [m];omega
 have pkm:p.k=m+3:=pk.trans mk.symm
 obtain ⟨g,a,b,c,d⟩:=pr
 have w:=Classical.choice (anPointWindow m p pkm e (pk.symm ▸ f) z g)
 rw [←mk]
 exact eFullFrame m p pkm (by omega) w a b c d
theorem eAsSound(k:ℕ)(e:ANEdges)(t:ASmall)(hk:64≤k)(f:ANFacts k e)(p:asPrc k e t):dEulerPos k:=by
 by_cases w:t.w=0
 · exact eAnActual k _ e rfl hk f (by simpa only [asPrc,if_pos w] using p)
 · exact eAnPointActual k _ e (asPoint t) rfl hk f (by simpa only [asPrc,if_neg w] using p)
theorem eAsAllSound(lo k:ℕ)(e:ANEdges)(xs:Array ASmall)(hk:64≤k)(lk:lo≤k)(kh:k<lo+xs.size)
 (f:ANFacts k e)(h:asAll lo e xs=true):dEulerPos k:=by
 let i:=k-lo
 have ib:i<xs.size:=by dsimp [i];omega
 have eq:lo+i=k:=by dsimp [i];omega
 have p:=of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr ib))
 rw [eq] at p
 exact eAsSound k _ _ hk f p
theorem eCompactBinSound(z:ACompactBin)(h:z.ok)(k:ℕ)(l:z.lo≤k)(u:k≤z.hi):dEulerPos k:=by
 obtain ⟨hl,up,a,b⟩:=h
 exact eAsAllSound z.lo k z.e z.rows (hl.trans l) l (u.trans_lt up) (aeSound _ _ _ _ l u a) b
end Wick
end

/-! ### EulerStripA -/
section
namespace Wick
theorem eStripSound(bs:List ACompactBin){l u k:ℕ}(s:dStrip bs l u=true)(lk:l≤k)(ku:k<u):dEulerPos k:=by
 induction bs generalizing l with
 | nil=>have h:l=u:=of_decide_eq_true s;omega
 | cons b bs ih=>
   obtain ⟨⟨a,h⟩,t⟩:=show (l=b.lo ∧ b.ok) ∧ dStrip bs (b.hi+1) u=true by simpa only [dStrip,Bool.and_eq_true,decide_eq_true_eq] using s
   by_cases e:k≤b.hi
   · exact eCompactBinSound b h k (a ▸ lk) e
   · exact ih t (by omega)
end Wick
end

/-! ### EulerAllA -/
section
namespace Wick
theorem eAll(k:ℕ)(hk:77≤k):dEulerPos k:=by
 by_cases e:k<97
 · exact eStripSound dStrip77 dStrip77OK (by omega) e
 by_cases e:k<145
 · exact eStripSound dStrip97 dStrip97OK (by omega) e
 by_cases e:k<211
 · exact eStripSound dStrip145 dStrip145OK (by omega) e
 by_cases e:k<301
 · exact eStripSound dStrip211 dStrip211OK (by omega) e
 by_cases e:k<385
 · exact eStripSound dStrip301 dStrip301OK (by omega) e
 by_cases e:k<483
 · exact eStripSound dStrip385 dStrip385OK (by omega) e
 by_cases e:k<537
 · exact eStripSound dStrip483 dStrip483OK (by omega) e
 by_cases e:k<649
 · exact eStripSound dStrip537 dStrip537OK (by omega) e
 by_cases e:k<765
 · exact eStripSound dStrip649 dStrip649OK (by omega) e
 by_cases e:k<885
 · exact eStripSound dStrip765 dStrip765OK (by omega) e
 by_cases e:k<1005
 · exact eStripSound dStrip885 dStrip885OK (by omega) e
 by_cases e:k<1024
 · exact eStripSound dStrip1005 dStrip1005OK (by omega) e
 exact eHigh1024 k (by omega)

theorem eUnbounded : OMA.R_mo_507347_R1_H2_R1_H2_R2.H4:=by
 intro k hk r S sa sm f st _ dy y hy
 exact (eAll k hk ⟨S,f,sa,sm,st,dy⟩ y hy).le
end Wick
end


theorem OMA.solution : OMA.R_mo_507347_R1_H2_R1_H2_R2.H4 := Wick.eUnbounded
