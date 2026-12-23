/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @xdaybreakerx (upstream commit 7b39b2b47e0bb9ac585674f44ba294939ebb3bfd).
Proof from @MattGaiser (PR #187673, commit f60475eb7e050722121210b32a03b1020021ab76).
Source: https://github.com/MattGaiser/open-math-agents/blob/f60475eb7e050722121210b32a03b1020021ab76/proofs/arxiv-2409.10266.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2409_10266

namespace OMA.HillProof

open Set Filter OMA.S_arxiv_2409_10266
open scoped Topology

noncomputable def period : ℝ := 2*Real.pi

structure Wave (q : ℝ → ℂ) (energy rho : ℂ) where
  u : ℝ → ℂ
  v : ℝ → ℂ
  nonzero : ∃ x, u x ≠ 0
  du : ∀ x, HasDerivAt u (v x) x
  dv : ∀ x, HasDerivAt v ((q x-energy)*u x) x
  shift : ∀ x, u (x+period) = rho*u x
  shiftv : ∀ x, v (x+period) = rho*v x

def spectrum (q : ℝ → ℂ) : Set ℂ := {e | ∃ rho : ℂ, ‖rho‖ = 1 ∧ Nonempty (Wave q e rho)}

theorem shift_derivative {u v : ℝ → ℂ} {rho : ℂ} (du : ∀ x, HasDerivAt u (v x) x)
    (hf : ∀ x, u (x+period) = rho*u x) (x : ℝ) : v (x+period) = rho*v x := by
  have d1 := (du (x+period)).scomp x ((hasDerivAt_id x).add_const period)
  have d2 := (du x).const_mul rho
  have he : (fun t : ℝ => u (t+period)) = (fun t => rho*u t) := funext hf
  change HasDerivAt (fun t : ℝ => u (t+period)) _ x at d1
  rw [he] at d1
  simpa using d1.unique d2

theorem registered_spectrum (q : ℂ → ℂ) :
    floquetSpectrum q = spectrum (fun t : ℝ => q t) := by
  ext e
  constructor
  · rintro ⟨u,rho,h0,hn,h1,h2,h3,h4⟩
    have d2 (x : ℝ) : HasDerivAt (deriv u) ((q x-e)*u x) x := by
      have h := (h2 x).hasDerivAt
      convert! h using 1
      linear_combination h3 x
    exact ⟨rho,hn,⟨⟨u,deriv u,h0,fun x => (h1 x).hasDerivAt,d2,h4,
      shift_derivative (fun x => (h1 x).hasDerivAt) h4⟩⟩⟩
  · rintro ⟨rho,hr,⟨w⟩⟩
    have he : deriv w.u = w.v := funext fun t => (w.du t).deriv
    refine ⟨w.u,rho,w.nonzero,hr,fun t => (w.du t).differentiableAt,?_,?_,w.shift⟩
    · rw [he]
      exact fun t => (w.dv t).differentiableAt
    · intro t
      rw [he,(w.dv t).deriv]
      ring

noncomputable def partner (w dw : ℝ → ℂ) (e : ℂ) (t : ℝ) := e+w t^2+dw t

noncomputable def transform {w dw : ℝ → ℂ} {e energy rho : ℂ}
    (hw : ∀ t, HasDerivAt w (dw t) t) (hp : Function.Periodic w period)
    (h : Wave (partner w dw e) energy rho)
    (hne : energy ≠ e ∨ ∃ t, -h.v t+w t*h.u t ≠ 0) :
    Wave (partner (-w) (-dw) e) energy rho := by
  let U := fun t => -h.v t+w t*h.u t
  let V := fun t => (energy-e)*h.u t-w t*U t
  have dU t : HasDerivAt U (V t) t := by
    have H := (h.dv t).neg.add ((hw t).mul (h.du t))
    convert! H using 1
    dsimp [U,V,partner]
    ring
  have dV t : HasDerivAt V ((partner (-w) (-dw) e t-energy)*U t) t := by
    have H := ((h.du t).const_mul (energy-e)).sub ((hw t).mul (dU t))
    convert! H using 1
    dsimp [U,V,partner]
    ring
  have hf t : U (t+period) = rho*U t := by
    dsimp [U]
    rw [h.shift,h.shiftv,hp t]
    ring
  refine ⟨U,V,?_,dU,dV,hf,shift_derivative dU hf⟩
  by_contra! h0
  have hn : energy ≠ e := hne.resolve_right fun ⟨t,ht⟩ => ht (h0 t)
  have heq : U = fun _ => 0 := funext h0
  obtain ⟨x,hx⟩ := h.nonzero
  have hh := dU x
  rw [heq] at hh
  have hV := hh.unique (hasDerivAt_const x (0:ℂ))
  change (energy-e)*h.u x-w x*U x = 0 at hV
  rw [h0 x,mul_zero,sub_zero] at hV
  exact (mul_ne_zero (sub_ne_zero.mpr hn) hx) hV

theorem darbouxeq {w dw : ℝ → ℂ} {e energy : ℂ}
    (hw : ∀ t, HasDerivAt w (dw t) t) (hp : Function.Periodic w period)
    (hne : energy ≠ e) :
    energy ∈ spectrum (partner w dw e) ↔ energy ∈ spectrum (partner (-w) (-dw) e) := by
  constructor
  · rintro ⟨rho,hr,⟨h⟩⟩
    exact ⟨rho,hr,⟨transform hw hp h (Or.inl hne)⟩⟩
  · rintro ⟨rho,hr,⟨h⟩⟩
    refine ⟨rho,hr,?_⟩
    have hn : ∀ t, HasDerivAt (-w) ((-dw) t) t := fun t => (hw t).neg
    have hp' : Function.Periodic (-w) period := fun t => congrArg Neg.neg (hp t)
    simpa only [neg_neg] using Nonempty.intro (transform hn hp' h (Or.inl hne))

end OMA.HillProof

namespace OMA.HillProof

open Set Filter MeasureTheory OMA.S_arxiv_2409_10266
open scoped Topology ComplexConjugate

theorem conjugate_square (z : ℂ) : star z*z = (‖z‖^2 : ℝ) := by
  change (starRingEnd ℂ) z*z = _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

theorem free_positive {energy rho : ℂ} (hr : ‖rho‖ = 1)
    (h : Wave (fun _ => 0) energy rho) :
    energy ∈ Complex.ofReal '' Ici (0:ℝ) := by
  obtain ⟨a,ha⟩ := h.nonzero
  let b := a+period
  have hab : a < b := by dsimp [b,period]; linarith [Real.pi_pos]
  let M := fun t => ‖h.u t‖^2
  let K := fun t => ‖h.v t‖^2
  have cu : Continuous h.u := continuous_iff_continuousAt.mpr fun t => (h.du t).continuousAt
  have cv : Continuous h.v := continuous_iff_continuousAt.mpr fun t => (h.dv t).continuousAt
  have cM : Continuous M := cu.norm.pow _
  have cK : Continuous K := cv.norm.pow _
  have dm : 0 < ∫ t in a..b, M t := by
    refine intervalIntegral.integral_pos hab cM.continuousOn (fun t _ => sq_nonneg _) ⟨a,⟨le_rfl,hab.le⟩,?_⟩
    exact pow_pos (norm_pos_iff.mpr ha) _
  have dk : 0 ≤ ∫ t in a..b, K t :=
    intervalIntegral.integral_nonneg_of_forall hab.le fun _ => sq_nonneg _
  have hd (t : ℝ) : HasDerivAt (fun s => star (h.u s)*h.v s) ((K t:ℂ)-energy*(M t:ℂ)) t := by
    convert! (h.du t).star.mul (h.dv t) using 1
    dsimp [K,M]
    rw [← conjugate_square,← conjugate_square]
    change star (h.v t)*h.v t-energy*(star (h.u t)*h.u t) = star (h.v t)*h.v t+star (h.u t)*((0-energy)*h.u t)
    ring
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (_ : t ∈ uIcc a b) => hd t)
    (((Complex.continuous_ofReal.comp cK).sub (continuous_const.mul (Complex.continuous_ofReal.comp cM))).intervalIntegrable a b)
  have er : star rho*rho = 1 := by rw [conjugate_square,hr]; norm_num
  have endeq : star (h.u b)*h.v b = star (h.u a)*h.v a := by
    change star (h.u (a+period))*h.v (a+period) = _
    rw [h.shift,h.shiftv,star_mul]
    calc
      _ = (star rho*rho)*(star (h.u a)*h.v a) := by ring
      _ = _ := by rw [er,one_mul]
  rw [endeq,sub_self,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at d
  · refine ⟨(∫ t in a..b, K t)/(∫ t in a..b, M t),div_nonneg dk dm.le,?_⟩
    rw [Complex.ofReal_div]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr dm.ne')).mpr (sub_eq_zero.mp d)
  · exact (Complex.continuous_ofReal.comp cK).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp cM)).intervalIntegrable _ _

noncomputable def plane (k : ℝ) (t : ℝ) : ℂ := Complex.exp ((k:ℂ)*Complex.I*t)

theorem plane_deriv (k t : ℝ) : HasDerivAt (plane k) ((k:ℂ)*Complex.I*plane k t) t := by
  have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) t := Complex.ofRealCLM.hasDerivAt
  convert! (hr.const_mul ((k:ℂ)*Complex.I)).cexp using 1; simp [plane,mul_comm]

noncomputable def free_wave (k : ℝ) :
    Wave (fun _ => 0) ((k:ℂ)^2) (plane k period) := by
  have hd := plane_deriv k
  have hf t : plane k (t+period) = plane k period*plane k t := by
    simp only [plane,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  refine ⟨plane k,fun t => (k:ℂ)*Complex.I*plane k t,⟨0,Complex.exp_ne_zero _⟩,hd,?_,hf,
    shift_derivative hd hf⟩
  intro t
  convert! (hd t).const_mul ((k:ℂ)*Complex.I) using 1
  linear_combination -(k:ℂ)^2*plane k t*Complex.I_sq

theorem free_spectrum : spectrum (fun _ => 0) = Complex.ofReal '' Ici (0:ℝ) := by
  ext e
  constructor
  · rintro ⟨rho,hr,⟨w⟩⟩
    exact free_positive hr w
  · rintro ⟨r,hr,rfl⟩
    have hk := Real.sq_sqrt hr
    have hk' : (Real.sqrt r : ℂ)^2 = (r:ℂ) := by exact_mod_cast hk
    rw [← hk']
    refine ⟨plane (Real.sqrt r) period,?_,⟨free_wave (Real.sqrt r)⟩⟩
    simp [plane,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

end OMA.HillProof

namespace OMA.HillProof

open Set MeasureTheory Filter Finset
open scoped Topology Interval

abbrev State := ℂ × ℂ

noncomputable def leftOp (q : ℝ → ℂ) (t : ℝ) : State →L[ℂ] State :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (q t • ContinuousLinearMap.fst ℂ ℂ ℂ)

noncomputable def rightOp : State →L[ℂ] State :=
  (0 : State →L[ℂ] ℂ).prod (-(ContinuousLinearMap.fst ℂ ℂ ℂ))

noncomputable def odeOp (q : ℝ → ℂ) (e : ℂ) (t : ℝ) : State →L[ℂ] State :=
  leftOp q t+e • rightOp

theorem op_pair (q e t) (y : State) : odeOp q e t y = (y.2,(q t-e)*y.1) := by
  ext <;> simp [odeOp,leftOp,rightOp,sub_mul]; ring

theorem op_cont {q : ℝ → ℂ} (hc : Continuous q) (e : ℂ) {f : ℝ → State} (hf : Continuous f) :
    Continuous fun t => odeOp q e t (f t) := by
  simp only [op_pair]
  fun_prop

noncomputable def iterFlow (q : ℝ → ℂ) (e : ℂ) (y : State) : ℕ → ℝ → State
  | 0 => fun _ => y
  | n+1 => fun t => ∫ s in (0:ℝ)..t, odeOp q e s (iterFlow q e y n s)

theorem iter_cont {q : ℝ → ℂ} (hc : Continuous q) (e y) (n) : Continuous (iterFlow q e y n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (intervalIntegral.differentiable_integral_of_continuous (op_cont hc e ih)).continuous

theorem iter_diff {q : ℝ → ℂ} (hc : Continuous q) (e y n t) :
    HasDerivAt (iterFlow q e y (n+1)) (odeOp q e t (iterFlow q e y n t)) t := by
  have h := op_cont hc e (iter_cont hc e y n)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem op_bound {q : ℝ → ℂ} {M B : ℝ} (hq : ∀ s, ‖q s‖ ≤ M) {e : ℂ} (he : ‖e‖ ≤ B)
    (t : ℝ) (y : State) : ‖odeOp q e t y‖ ≤ (1+M+B)*‖y‖ := by
  rw [op_pair,Prod.norm_def]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hq t)
  have hB : 0 ≤ B := (norm_nonneg _).trans he
  have hf : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
  have hs : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
  refine max_le (hs.trans ?_) ?_
  · nlinarith [norm_nonneg y,mul_nonneg (add_nonneg hM hB) (norm_nonneg y)]
  · rw [norm_mul]
    apply mul_le_mul ((norm_sub_le _ _).trans (by linarith [hq t,he])) hf (norm_nonneg _) (by linarith)

theorem iter_bound {q : ℝ → ℂ} (hc : Continuous q) {M B : ℝ} (hq : ∀ s, ‖q s‖ ≤ M)
    {e : ℂ} (he : ‖e‖ ≤ B) (y : State) (n : ℕ) (t : ℝ) :
    ‖iterFlow q e y n t‖ ≤ ‖y‖*((1+M+B)*|t|)^n/(n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [iterFlow]
  | succ n ih =>
    let C := 1+M+B
    have hC : 0 ≤ C := by dsimp [C]; linarith [(norm_nonneg _).trans (hq t),(norm_nonneg _).trans he]
    let A := (C*‖y‖*C^n)/(n.factorial:ℝ)
    let g := fun s : ℝ => A*|s-0|^n
    have hle (s : ℝ) : ‖odeOp q e s (iterFlow q e y n s)‖ ≤ g s := by
      calc
        _ ≤ C*‖iterFlow q e y n s‖ := op_bound hq he _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih s) hC
        _ = g s := by dsimp [g,A,C]; rw [sub_zero,mul_pow]; ring
    have H := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun s => odeOp q e s (iterFlow q e y n s)) (a := 0) (b := t) (μ := volume)
    have cg : Continuous g := by dsimp [g]; fun_prop
    refine H.trans ((setIntegral_mono_on ((op_cont hc e (iter_cont hc e y n)).norm.intervalIntegrable 0 t).def'
      (cg.intervalIntegrable 0 t).def' measurableSet_uIoc (fun s _ => hle s)).trans_eq ?_)
    dsimp only [g]
    rw [MeasureTheory.integral_const_mul,integral_pow_abs_sub_uIoc,sub_zero,Nat.factorial_succ]
    push_cast
    dsimp [A,C]
    rw [mul_pow,pow_succ (1+M+B)]
    field_simp

noncomputable def evol (q : ℝ → ℂ) (e : ℂ) (y : State) (t : ℝ) : State := ∑' n : ℕ, iterFlow q e y n t

theorem iter_summable {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ s, ‖q s‖ ≤ M) (e y t) :
    Summable fun n : ℕ => iterFlow q e y n t := by
  have h := (Real.summable_pow_div_factorial ((1+M+‖e‖)*|t|)).mul_left ‖y‖
  exact .of_norm_bounded h fun n => (iter_bound hc hq le_rfl y n t).trans_eq (by ring)

end OMA.HillProof

namespace OMA.HillProof

open Set Filter MeasureTheory Finset
open scoped Topology Interval

noncomputable def primitiveState (f : C(ℝ,State)) : C(ℝ,State) :=
  ⟨fun x => ∫ t in (0:ℝ)..x, f t, (intervalIntegral.differentiable_integral_of_continuous f.continuous).continuous⟩

noncomputable def leftTerm {q : ℝ → ℂ} (hq : Continuous q) (f : C(ℝ,State)) : C(ℝ,State) :=
  ⟨fun t => leftOp q t (f t), f.continuous.snd.prodMk (hq.mul f.continuous.fst)⟩

noncomputable def rightTerm (f : C(ℝ,State)) : C(ℝ,State) :=
  ⟨fun t => rightOp (f t), rightOp.continuous.comp f.continuous⟩

theorem iter_poly {q : ℝ → ℂ} (hc : Continuous q) (y : State) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (powers : ι → ℕ) (terms : ι → C(ℝ,State)),
    ∀ (t : ℝ) (e : ℂ), iterFlow q e y n t = ∑ i, e^(powers i) • terms i t := by
  classical
  induction n with
  | zero =>
    exact ⟨Unit,inferInstance,fun _ => 0,fun _ => ContinuousMap.const _ y,fun t e => by simp [iterFlow]⟩
  | succ n ih =>
    obtain ⟨ι,hi,d,A,hA⟩ := ih
    let := hi
    let B := fun i => leftTerm hc (A i)
    let C := fun i => rightTerm (A i)
    refine ⟨ι ⊕ ι,inferInstance,Sum.elim d (fun i => d i+1),
      Sum.elim (fun i => primitiveState (B i)) (fun i => primitiveState (C i)),?_⟩
    intro t e
    have hsplit (s : ℝ) : odeOp q e s (iterFlow q e y n s) =
        (∑ i, e^(d i) • B i s)+(∑ i, e^(d i+1) • C i s) := by
      simp only [hA,odeOp,add_apply,map_sum,map_smul,
        smul_apply,smul_add,smul_smul,pow_succ,Finset.sum_add_distrib]
      rfl
    have cb (i : ι) : Continuous (fun s => e^(d i) • B i s) := by fun_prop
    have cc (i : ι) : Continuous (fun s => e^(d i+1) • C i s) := by fun_prop
    simp only [iterFlow,hsplit,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    rw [intervalIntegral.integral_add ((continuous_finsetSum _ fun i _ => cb i).intervalIntegrable _ _)
      ((continuous_finsetSum _ fun i _ => cc i).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun i _ => (cb i).intervalIntegrable 0 t),
      intervalIntegral.integral_finsetSum (fun i _ => (cc i).intervalIntegrable 0 t)]
    simp only [intervalIntegral.integral_smul,primitiveState,ContinuousMap.coe_mk]

theorem iter_entire {q : ℝ → ℂ} (hc : Continuous q) (y n t) :
    Differentiable ℂ (fun e => iterFlow q e y n t) := by
  obtain ⟨ι,hi,d,A,h⟩ := iter_poly hc y n
  simp only [h]
  fun_prop

theorem evol_entire {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) (y t) :
    Differentiable ℂ (fun e => evol q e y t) := by
  intro e
  let B := ‖e‖+1
  have hR : e ∈ Metric.ball (0:ℂ) B := by simp [B]
  refine (Complex.differentiableOn_tsum_of_summable_norm
    ((Real.summable_pow_div_factorial ((1+M+B)*|t|)).mul_left ‖y‖)
    (fun n => (iter_entire hc y n t).differentiableOn) Metric.isOpen_ball ?_).differentiableAt
    (Metric.isOpen_ball.mem_nhds hR)
  intro n w hw
  have hp : ‖w‖ ≤ B := le_of_lt (by simpa using hw)
  exact (iter_bound hc hq hp y n t).trans_eq (by ring)

end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology
noncomputable section

theorem evol_zero (q e y) : evol q e y 0=y := by
  unfold evol
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [iterFlow]

set_option maxHeartbeats 800000 in
theorem evol_deriv {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) (e y t) :
    HasDerivAt (evol q e y) (odeOp q e t (evol q e y t)) t := by
  let B := |t|+1
  let C := 1+M+‖e‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (hq t)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have ht : t ∈ Ioo (-B) B := by constructor <;> dsimp [B] <;> linarith [le_abs_self t,neg_le_abs t]
  let u := fun n : ℕ => (C*‖y‖)*((C*B)^n/(n.factorial:ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial _).mul_left _
  have hd n x (_ : x ∈ Ioo (-B) B) := iter_diff hc e y n x
  have hn n x (hx : x ∈ Ioo (-B) B) : ‖odeOp q e x (iterFlow q e y n x)‖ ≤ u n := by
    have h := iter_bound hc hq (le_rfl : ‖e‖ ≤ ‖e‖) y n x
    have hab : |x| ≤ B := (abs_lt.mpr hx).le
    have hs : (C*|x|)^n ≤ (C*B)^n := by gcongr
    calc
      _ ≤ C*‖iterFlow q e y n x‖ := op_bound hq le_rfl _ _
      _ ≤ C*(‖y‖*(C*|x|)^n/(n.factorial:ℝ)) := mul_le_mul_of_nonneg_left h hC
      _ ≤ C*(‖y‖*(C*B)^n/(n.factorial:ℝ)) := by gcongr
      _ = _ := by dsimp [u]; ring
  have hu0 : Summable (fun n : ℕ => iterFlow q e y (n+1) t) := (iter_summable hc hq e y t).comp_injective Nat.succ_injective
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n x => iterFlow q e y (n+1) x) (g' := fun n x => odeOp q e x (iterFlow q e y n x)) hu isOpen_Ioo isPreconnected_Ioo hd hn ht hu0 ht
  have ht0 : evol q e y = fun x => y+∑' n : ℕ, iterFlow q e y (n+1) x :=
    funext fun x => (iter_summable hc hq e y x).tsum_eq_zero_add
  have he := (odeOp q e t).map_tsum (iter_summable hc hq e y t)
  rw [ht0]
  convert! h.const_add y using 1
  rw [← he,← ht0]; rfl

structure Traj (q : ℝ → ℂ) (e : ℂ) where
  f : ℝ → State
  der : ∀ t, HasDerivAt f (odeOp q e t (f t)) t

def traj {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) (e : ℂ) (y : State) : Traj q e :=
  ⟨evol q e y,evol_deriv hc hq e y⟩

def wr (a b : State) := a.1*b.2-a.2*b.1

theorem traj_fst {q e} (p : Traj q e) (x : ℝ) :
    HasDerivAt (fun t => (p.f t).1) (p.f x).2 x := by
  have h := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (p.der x)
  change HasDerivAt (fun t => (p.f t).1) ((odeOp q e x (p.f x)).1) x at h
  rwa [op_pair] at h

theorem traj_snd {q e} (p : Traj q e) (x : ℝ) :
    HasDerivAt (fun t => (p.f t).2) ((q x-e)*(p.f x).1) x := by
  have h := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (p.der x)
  change HasDerivAt (fun t => (p.f t).2) ((odeOp q e x (p.f x)).2) x at h
  rwa [op_pair] at h

theorem wr_const {q e} (a b : Traj q e) (t : ℝ) : wr (a.f t) (b.f t)=wr (a.f 0) (b.f 0) := by
  let f := fun t => wr (a.f t) (b.f t)
  have hd x : HasDerivAt f 0 x := by
    have h := ((traj_fst a x).mul (traj_snd b x)).sub ((traj_snd a x).mul (traj_fst b x))
    convert! h using 1
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0

theorem wr_decomp (a b p : State) : wr p b • a+wr a p • b = wr a b • p := by
  ext <;> simp [wr] <;> ring

theorem fundamental_det {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) (e t) :
    wr (evol q e (1,0) t) (evol q e (0,1) t)=1 := by
  have h := wr_const (traj hc hq e (1,0)) (traj hc hq e (0,1)) t
  simpa [traj,evol_zero,wr] using h

theorem reproduce {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) {e} (p : Traj q e) (t : ℝ) :
    p.f t=(p.f 0).1 • evol q e (1,0) t+(p.f 0).2 • evol q e (0,1) t := by
  let a := traj hc hq e (1,0)
  let b := traj hc hq e (0,1)
  have h := wr_decomp (a.f t) (b.f t) (p.f t)
  rw [wr_const p b,wr_const a p] at h
  have d : wr (a.f t) (b.f t)=1 := fundamental_det hc hq _ _
  rw [d,one_smul] at h
  simpa [a,b,traj,evol_zero,wr] using h.symm

theorem traj_unique {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) {e}
    (p r : Traj q e) (h : p.f 0=r.f 0) : p.f=r.f := by
  ext1 t
  rw [reproduce hc hq p t,reproduce hc hq r t,h]

def traceFlow (q : ℝ → ℂ) (e : ℂ) : ℂ := (evol q e (1,0) period).1+(evol q e (0,1) period).2

theorem trace_holo {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M) :
    Differentiable ℂ (traceFlow q) := (evol_entire hc hq (1,0) period).fst.add (evol_entire hc hq (0,1) period).snd

theorem kernel_two (a b c d r : ℂ) :
    (∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x*a+y*b=r*x ∧ x*c+y*d=r*y) ↔ (a-r)*(d-r)-b*c=0 := by
  constructor
  · rintro ⟨x,y,h,h1,h2⟩
    rcases h with hx|hy
    · apply (mul_eq_zero.mp (show x*((a-r)*(d-r)-b*c)=0 by linear_combination (d-r)*h1-b*h2)).resolve_left hx
    · apply (mul_eq_zero.mp (show y*((a-r)*(d-r)-b*c)=0 by linear_combination (a-r)*h2-c*h1)).resolve_left hy
  · intro h
    by_cases h1 : b=0 ∧ a=r
    · rcases h1 with ⟨rfl,rfl⟩
      by_cases h2 : c=0
      · refine ⟨1,0,Or.inl one_ne_zero,?_,?_⟩ <;> simp [h2]
      · exact ⟨d-a,-c,Or.inr (neg_ne_zero.mpr h2),by ring,by ring⟩
    · refine ⟨b,r-a,?_,by ring,?_⟩
      · by_contra! hh; exact h1 ⟨hh.1,(sub_eq_zero.mp hh.2).symm⟩
      · linear_combination -h

theorem mul_char_forward {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M)
    {e r : ℂ} (w : Wave q e r) : r^2-traceFlow q e*r+1=0 := by
  let p : Traj q e := ⟨fun t => (w.u t,w.v t),fun t => by rw [op_pair]; exact (w.du t).prodMk (w.dv t)⟩
  let a := evol q e (1,0) period
  let b := evol q e (0,1) period
  have h1 := reproduce hc hq p period
  have h2 : p.f period=r • p.f 0 := by ext <;> simp [p,← w.shift,← w.shiftv]
  have h3 : w.u 0 ≠ 0 ∨ w.v 0 ≠ 0 := by
    by_contra! hh
    obtain ⟨t,ht⟩ := w.nonzero
    have H := congrArg Prod.fst (reproduce hc hq p t)
    simp [p,hh.1,hh.2,ht] at H
  have hw : (a.1-r)*(b.2-r)-b.1*a.2=0 := (kernel_two ..).mp
    ⟨w.u 0,w.v 0,h3,by simpa [p,a,b] using congrArg Prod.fst (h1.symm.trans h2),
      by simpa [p,a,b] using congrArg Prod.snd (h1.symm.trans h2)⟩
  have hdet : wr a b=1 := fundamental_det hc hq _ _
  change r^2-(a.1+b.2)*r+1=0
  unfold wr at hdet
  linear_combination hw-hdet

theorem char_wave {q : ℝ → ℂ} (hc : Continuous q) {M : ℝ} (hq : ∀ t, ‖q t‖ ≤ M)
    (hp : Function.Periodic q period) {e r : ℂ} (h : r^2-traceFlow q e*r+1=0) : Nonempty (Wave q e r) := by
  let a := evol q e (1,0) period
  let b := evol q e (0,1) period
  have dh : wr a b=1 := fundamental_det hc hq _ _
  have hm : (a.1-r)*(b.2-r)-b.1*a.2=0 := by
    change r^2-(a.1+b.2)*r+1=0 at h
    unfold wr at dh
    linear_combination h+dh
  obtain ⟨x,y,hn,hx,hy⟩ := (kernel_two ..).mpr hm
  let p := traj hc hq e (x,y)
  have h00 : p.f 0=(x,y) := evol_zero _ _ _
  have hshift : ∀ t : ℝ, p.f (t+period)=r • p.f t := by
    let l : Traj q e := ⟨fun t => p.f (t+period),fun t => by
      have H := (p.der (t+period)).scomp t ((hasDerivAt_id t).add_const period)
      simpa only [op_pair,hp t,one_smul,Function.comp_def,id_eq] using! H⟩
    let v : Traj q e := ⟨fun t => r • p.f t,fun t => by rw [map_smul]; exact (p.der t).const_smul r⟩
    have H := traj_unique hc hq l v (by
      change p.f (0+period)=r • p.f 0
      rw [zero_add,reproduce hc hq p period,h00]
      ext <;> assumption)
    exact fun t => congrFun H t
  have du := traj_fst p
  refine ⟨⟨fun t => (p.f t).1,fun t => (p.f t).2,?_,du,traj_snd p,
    fun t => congrArg Prod.fst (hshift t),fun t => congrArg Prod.snd (hshift t)⟩⟩
  by_contra! hf
  have H := du 0
  rw [show (fun t => (p.f t).1) = fun _ => 0 from funext hf] at H
  have H' := H.unique (hasDerivAt_const 0 (0:ℂ))
  exact hn.elim (fun hx => hx ((congrArg Prod.fst h00).symm.trans (hf 0))) (fun hy => hy ((congrArg Prod.snd h00).symm.trans H'))

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped ENNReal Topology

abbrev One (E : Type) [NormedAddCommGroup E] := lp (fun _ : ℤ => E) 1
noncomputable abbrev Row := lp (fun _ : ℤ => ℂ) ⊤
noncomputable abbrev Coeff := One ℂ
noncomputable abbrev Rows := One Row

theorem series_norm {E : Type} [NormedAddCommGroup E] (f : One E) :
    HasSum (fun j : ℤ => ‖f j‖) ‖f‖ := by
  simpa using lp.hasSum_norm (p := (1:ℝ≥0∞)) (by norm_num) f

noncomputable def oneMk {E : Type} [NormedAddCommGroup E] (f : ℤ → E)
    (h : Summable fun j => ‖f j‖) : One E := ⟨f,memℓp_gen (by simpa using h)⟩

theorem coeff_le {E : Type} [NormedAddCommGroup E] (x : One E) (j : ℤ) :
    ‖x j‖ ≤ ‖x‖ := lp.norm_apply_le_norm one_ne_zero _ _

theorem row_le (x : Row) (j : ℤ) : ‖x j‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _

noncomputable def rowMk (f : ℤ → ℂ) (C : ℝ) (h : ∀ j, ‖f j‖ ≤ C) : Row :=
  ⟨f,memℓp_infty ⟨C, by rintro _ ⟨j,rfl⟩; exact h j⟩⟩

theorem row_le_iff {x : Row} {A : ℝ} (hA : 0 ≤ A) : ‖x‖ ≤ A ↔ ∀ n, ‖x n‖ ≤ A :=
  ⟨fun h _n => (row_le _ _).trans h,lp.norm_le_of_forall_le hA⟩

theorem one_major {E : Type} [NormedAddCommGroup E] {F : Type} [NormedAddCommGroup F]
    {u : One E} {v : One F} {C : ℝ} (h : ∀ j, ‖u j‖ ≤ C*‖v j‖) : ‖u‖ ≤ C*‖v‖ :=
  hasSum_le h (series_norm u) ((series_norm v).mul_left C)

noncomputable def boundedRows (f : ℤ → ℤ → ℂ) (b : ℤ → ℝ) (hb : Summable b)
    (hf : ∀ d n, ‖f d n‖ ≤ b d) : Rows := by
  let H := fun d => rowMk (f d) (b d) (hf d)
  apply oneMk H
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
  exact fun d => (row_le_iff ((norm_nonneg _).trans (hf d 0))).2 (hf d)

theorem boundedRows_apply (f b hb hf d n) : boundedRows f b hb hf d n = f d n := rfl

noncomputable def liftSeq (a : Coeff) : Rows :=
  boundedRows (fun d _ => a d) (fun d => ‖a d‖) (series_norm a).summable (fun _ _ => le_rfl)

theorem lift_le (a : Coeff) : ‖liftSeq a‖ ≤ ‖a‖ := by
  simpa using one_major (C := (1:ℝ)) (u := liftSeq a) (v := a) (fun d =>
    (row_le_iff (by positivity)).2 (fun n => by simp [liftSeq,boundedRows_apply]))

noncomputable def selectSeq (s : ℤ → Bool) (x : Rows) : Coeff := oneMk
  (fun d => if s d then x d (-d) else 0) (by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (series_norm x).summable
    intro d
    split_ifs
    · apply row_le
    · simp)

theorem select_le (s : ℤ → Bool) (x : Rows) : ‖selectSeq s x‖ ≤ ‖x‖ := by
  simpa using one_major (C := (1:ℝ)) (u := selectSeq s x) (v := x) (fun d => by
    change ‖if s d then x d (-d) else 0‖ ≤ _
    split_ifs <;> simp [row_le])

noncomputable def diagMul (g : ℤ → ℤ → ℂ) (K : ℝ) (hg : ∀ d n, ‖g d n‖ ≤ K) (x : Rows) : Rows :=
  boundedRows (fun d n => g d n*x d n) (fun d => K*‖x d‖) ((series_norm x).summable.mul_left K)
    (fun d n => by rw [norm_mul]; exact mul_le_mul (hg d n) (row_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hg d n)))

theorem matrix_major {x y : Rows} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ d n, ‖x d n‖ ≤ K*‖y d‖) : ‖x‖ ≤ K*‖y‖ :=
  one_major fun d => (row_le_iff (mul_nonneg hK (norm_nonneg _))).2 (h d)

theorem diag_le {g : ℤ → ℤ → ℂ} {K : ℝ} (hg : ∀ d n, ‖g d n‖ ≤ K) (x : Rows) :
    ‖diagMul g K hg x‖ ≤ K*‖x‖ := by
  apply matrix_major ((norm_nonneg _).trans (hg 0 0))
  intro d n
  change ‖g d n*x d n‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hg d n) (row_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hg d n))

structure Twist where
  w : ℤ → ℤ → ℂ
  bound : ∀ d k, ‖w d k‖ ≤ 1

noncomputable def twistShift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : Twist) (x : One E)
    (k : ℤ) : One E := oneMk (fun d => g.w d k • x (d-k)) (by
  have H : Summable (fun d : ℤ => ‖x (d-k)‖) := ((Equiv.subRight k).summable_iff).2 (series_norm x).summable
  apply Summable.of_nonneg_of_le (fun d => norm_nonneg _) _ H
  intro d
  rw [norm_smul]
  simpa using mul_le_mul_of_nonneg_right (g.bound d k) (norm_nonneg (x (d-k))))

theorem shift_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : Twist) (x : One E) (k : ℤ) :
    ‖twistShift g x k‖ ≤ ‖x‖ := by
  have H : HasSum (fun d : ℤ => ‖x (d-k)‖) ‖x‖ := ((Equiv.subRight k).hasSum_iff).2 (series_norm x)
  refine hasSum_le (fun d => ?_) (series_norm _) H
  change ‖g.w d k • x (d-k)‖ ≤ _
  rw [norm_smul]
  simpa using mul_le_mul_of_nonneg_right (g.bound d k) (norm_nonneg (x (d-k)))

theorem conv_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (g : Twist)
    (a : Coeff) (x : One E) : Summable fun k : ℤ => a k • twistShift g x k :=
  .of_norm_bounded ((series_norm a).summable.mul_right ‖x‖) fun k => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (shift_le g x k) (norm_nonneg _)

noncomputable def conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (g : Twist)
    (a : Coeff) (x : One E) : One E := ∑' k : ℤ, a k • twistShift g x k

theorem conv_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (g : Twist)
    (a : Coeff) (x : One E) : ‖conv g a x‖ ≤ ‖a‖*‖x‖ := by
  apply HasSum.norm_le_of_bounded (conv_series g a x).hasSum ((series_norm a).mul_right ‖x‖)
  intro k
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (shift_le g x k) (norm_nonneg _)

theorem conv_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (g : Twist)
    (a : Coeff) (x : One E) (d : ℤ) : conv g a x d = ∑' k : ℤ, (a k*g.w d k) • x (d-k) := by
  have h := (lp.evalCLM ℂ (fun _ : ℤ => E) 1 d).map_tsum (conv_series g a x)
  change conv g a x d = ∑' k : ℤ, a k • g.w d k • x (d-k) at h
  simpa only [smul_smul] using h

end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped ENNReal Topology
noncomputable section

theorem lift_sub (a b : Coeff) : liftSeq a - liftSeq b = liftSeq (a-b) := by ext d n; rfl
theorem select_sub (s : ℤ → Bool) (x y : Rows) : selectSeq s x-selectSeq s y = selectSeq s (x-y) := by
  ext d
  change (if s d then x d (-d) else 0) - (if s d then y d (-d) else 0) =
    if s d then x d (-d)-y d (-d) else 0
  split_ifs <;> simp

theorem diag_diff {g h : ℤ → ℤ → ℂ} {K J L : ℝ}
    (hg : ∀ d n, ‖g d n‖ ≤ K) (hh : ∀ d n, ‖h d n‖ ≤ J) (hd : ∀ d n, ‖g d n-h d n‖ ≤ L) (x y : Rows) :
    ‖diagMul g K hg x-diagMul h J hh y‖ ≤ K*‖x-y‖+L*‖y‖ := by
  let b := fun d n => g d n-h d n
  have he : diagMul g K hg x-diagMul h J hh y = diagMul g K hg (x-y)+diagMul b L hd y := by
    ext d n
    change g d n*x d n-h d n*y d n = g d n*(x d n-y d n)+(g d n-h d n)*y d n
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (diag_le hg _) (diag_le hd _))

theorem conv_sub_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : Twist) (a b : Coeff) (x : One E) : conv g (a-b) x = conv g a x-conv g b x := by
  unfold conv
  rw [← (conv_series g a x).tsum_sub (conv_series g b x)]
  exact tsum_congr fun k => sub_smul _ _ _

theorem conv_sub_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : Twist) (a : Coeff) (x y : One E) : conv g a (x-y) = conv g a x-conv g a y := by
  unfold conv
  rw [← (conv_series g a x).tsum_sub (conv_series g a y)]
  apply tsum_congr
  intro k
  have h : twistShift g (x-y) k = twistShift g x k-twistShift g y k := by ext d; exact smul_sub _ _ _
  rw [h,smul_sub]

theorem conv_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : Twist) (a b : Coeff) (x y : One E) :
    ‖conv g a x-conv g b y‖ ≤ ‖a-b‖*‖x‖+‖b‖*‖x-y‖ := by
  have h : conv g a x-conv g b y = conv g (a-b) x+conv g b (x-y) := by
    rw [conv_sub_left,conv_sub_right]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (conv_le g _ _) (conv_le g _ _))

def zeta (C : Rows) (n : ℤ) : ℂ := -(C 0 n)/(n:ℂ)

theorem int_norm_one {n : ℤ} (h : n ≠ 0) : (1:ℝ) ≤ ‖(n:ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h

theorem zeta_le (C : Rows) (n : ℤ) : ‖zeta C n‖ ≤ ‖C‖ := by
  by_cases h : n = 0
  · simp [h,zeta]
  · rw [zeta,norm_div,norm_neg]
    exact (div_le_self (norm_nonneg _) (int_norm_one h)).trans ((row_le _ _).trans (coeff_le _ _))

theorem zeta_diff (C D : Rows) (n : ℤ) : ‖zeta C n-zeta D n‖ ≤ ‖C-D‖ := by
  have he : zeta C n-zeta D n = zeta (C-D) n := by change -_/(_ : ℂ)- -_/_ = -(C 0 n-D 0 n)/_; ring
  rw [he]
  exact zeta_le _ _

def divisor (s : ℤ → Bool) (z : ℤ → ℂ) (d n : ℤ) : ℂ :=
  if s n = true ∧ n ≠ 0 ∧ d ≠ 0 ∧ n+d ≠ 0 ∧ ‖z n‖ ≤ 1/2 then
    -((n+d:ℤ):ℂ)⁻¹*((d:ℂ)+z n)⁻¹ else 0

theorem shift_norm {d : ℤ} (hd : d ≠ 0) {a : ℂ} (ha : ‖a‖ ≤ 1/2) :
    ‖(d:ℂ)‖/2 ≤ ‖(d:ℂ)+a‖ := by
  have h : ‖(d:ℂ)‖ ≤ ‖(d:ℂ)+a‖+‖a‖ := by simpa using norm_sub_le ((d:ℂ)+a) a
  linarith [int_norm_one hd]

theorem divisor_bound (s z d n) : ‖divisor s z d n‖ ≤ 2 := by
  unfold divisor
  split_ifs with h
  · rcases h with ⟨_,_,hd,hj,ha⟩
    have hp : (1:ℝ)/2 ≤ ‖(d:ℂ)+z n‖ := by linarith [shift_norm hd ha,int_norm_one hd]
    rw [norm_mul,norm_neg,norm_inv,norm_inv]
    calc
      _ ≤ 1*(2:ℝ) := mul_le_mul (inv_le_one_of_one_le₀ (int_norm_one hj))
        ((inv_le_comm₀ (by positivity) (by linarith)).1 (by simpa using hp)) (by positivity) (by norm_num)
      _ = _ := by norm_num
  · norm_num

theorem divisor_change (s : ℤ → Bool) {z w : ℤ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1/2) (hw : ∀ n, ‖w n‖ ≤ 1/2)
    {L : ℝ} (hl : ∀ n, ‖z n-w n‖ ≤ L) (d n : ℤ) : ‖divisor s z d n-divisor s w d n‖ ≤ 4*L := by
  simp only [divisor,hz,hw,and_true]
  split_ifs with h
  · rcases h with ⟨_,_,hd,hj⟩
    have hp : 1/2 ≤ ‖(d:ℂ)+z n‖ := by linarith [shift_norm hd (hz n),int_norm_one hd]
    have hq : 1/2 ≤ ‖(d:ℂ)+w n‖ := by linarith [shift_norm hd (hw n),int_norm_one hd]
    have hp' : (d:ℂ)+z n ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hq' : (d:ℂ)+w n ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [← mul_sub,inv_sub_inv hp' hq']
    simp only [norm_mul,norm_neg,norm_inv,norm_div,add_sub_add_left_eq_sub,norm_sub_rev (w n)]
    have D : 1/4 ≤ ‖(d:ℂ)+z n‖*‖(d:ℂ)+w n‖ := by nlinarith [mul_le_mul hp hq (by norm_num) (norm_nonneg _)]
    have hI := inv_le_one_of_one_le₀ (int_norm_one hj)
    calc
      _ ≤ 1*(‖z n-w n‖/(‖(d:ℂ)+z n‖*‖(d:ℂ)+w n‖)) := mul_le_mul_of_nonneg_right hI (by positivity)
      _ ≤ 4*L := by
        rw [one_mul,div_le_iff₀ (by linarith)]
        refine (hl n).trans ?_
        nlinarith only [mul_le_mul_of_nonneg_left D ((norm_nonneg _).trans (hl n))]
  · rw [sub_self,norm_zero]
    linarith [(norm_nonneg _).trans (hl n)]

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology
noncomputable section

theorem fixed_ball {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (f : E → E) {r : ℝ}
    (hr : 0 ≤ r) (hm : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ r)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x-f y‖ ≤ (1/2:ℝ)*‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ f x = x := by
  let A := Metric.closedBall (0:E) r
  have ha (x : E) : x ∈ A ↔ ‖x‖ ≤ r := by simp [A,Metric.mem_closedBall]
  let g : A → A := fun x => ⟨f x, (ha _).2 (hm _ ((ha _).1 x.2))⟩
  have hg : ContractingWith (1/2) g := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simpa [g,Subtype.dist_eq,dist_eq_norm] using hl x y ((ha _).1 x.2) ((ha _).1 y.2)
  let : Nonempty A := ⟨⟨0,(ha _).2 (by simpa using hr)⟩⟩
  let : CompleteSpace A := Metric.isClosed_closedBall.completeSpace_coe
  let x := hg.fixedPoint g
  exact ⟨x.1,(ha _).1 x.2,congrArg Subtype.val hg.fixedPoint_isFixedPt⟩

def plain : Twist := ⟨fun _ _ => 1,by simp⟩

def eps : ℝ := 1/512
abbrev PairSeq := Coeff × Rows

def eight (b : Rows) : Rows := (8:ℂ) • b
def eighth (b : Rows) : Rows := ((8:ℂ)⁻¹) • b

theorem eight_norm (b) : ‖eight b‖ = 8*‖b‖ := by simp [eight,norm_smul]
theorem eighth_norm (b) : ‖eighth b‖ = (1/8)*‖b‖ := by simp [eighth,norm_smul]
theorem eight_sub (a b) : eight a-eight b = eight (a-b) := (smul_sub ..).symm
theorem eighth_sub (a b) : eighth a-eighth b = eighth (a-b) := (smul_sub ..).symm

def rawC (p : PairSeq) : Rows := conv plain p.1 (eight p.2)

def smallStep (base : Coeff) (sel : ℤ → Bool) (p : PairSeq) : PairSeq :=
  let c := rawC p
  let g := divisor (fun _ => true) (zeta c)
  (base-selectSeq sel c,eighth (diagMul g 2 (divisor_bound _ _ ) (liftSeq p.1+c)))

theorem left_norm (p : PairSeq) : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
theorem right_norm (p : PairSeq) : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _

theorem raw_bound (p : PairSeq) (hp : ‖p‖ ≤ eps) : ‖rawC p‖ ≤ 8*eps^2 := by
  have a := (left_norm p).trans hp
  have b := (right_norm p).trans hp
  have hc := conv_le plain p.1 (eight p.2)
  rw [eight_norm] at hc
  calc
    _ ≤ _ := hc
    _ ≤ eps*(8*eps) := mul_le_mul a (by linarith) (by positivity) (by norm_num [eps])
    _ = _ := by ring

theorem raw_change (p q : PairSeq) (hp : ‖p‖ ≤ eps) (hq : ‖q‖ ≤ eps) :
    ‖rawC p-rawC q‖ ≤ (16*eps)*‖p-q‖ := by
  have hc := conv_diff plain p.1 q.1 (eight p.2) (eight q.2)
  rw [eight_sub,eight_norm,eight_norm] at hc
  have x : ‖p.1-q.1‖ ≤ ‖p-q‖ := left_norm (p-q)
  have y : ‖p.2-q.2‖ ≤ ‖p-q‖ := right_norm (p-q)
  have a := (left_norm q).trans hq
  have b := (right_norm p).trans hp
  have h1 := mul_le_mul x (mul_le_mul_of_nonneg_left b (by norm_num : 0 ≤ (8:ℝ))) (by positivity) (norm_nonneg (p-q))
  have h2 := mul_le_mul a (mul_le_mul_of_nonneg_left y (by norm_num : 0 ≤ (8:ℝ))) (by positivity) (by norm_num [eps] : 0 ≤ eps)
  exact (hc.trans (add_le_add h1 h2)).trans_eq (by ring)

theorem small_maps {base : Coeff} (hb : ‖base‖ ≤ eps/2) (sel p) (hp : ‖p‖ ≤ eps) :
    ‖smallStep base sel p‖ ≤ eps := by
  rw [Prod.norm_def]
  have hc := raw_bound p hp
  have hp1 := (left_norm p).trans hp
  refine max_le ((norm_sub_le _ _).trans ?_) ?_
  · exact (add_le_add hb ((select_le sel _).trans hc)).trans (by norm_num [eps])
  · change ‖eighth _‖ ≤ _
    rw [eighth_norm]
    have h := diag_le (divisor_bound (fun _ => true) (zeta (rawC p))) (liftSeq p.1+rawC p)
    have ha := (norm_add_le _ _).trans (add_le_add ((lift_le _).trans hp1) hc)
    dsimp [eps] at *
    linarith

theorem small_lip (base sel p q) (hp : ‖p‖ ≤ eps) (hq : ‖q‖ ≤ eps) :
    ‖smallStep base sel p-smallStep base sel q‖ ≤ (1/2:ℝ)*‖p-q‖ := by
  let D := ‖p-q‖
  let a := rawC p
  let b := rawC q
  let f := liftSeq p.1+a
  let g := liftSeq q.1+b
  have hab : ‖a-b‖ ≤ (16*eps)*D := raw_change p q hp hq
  have hz (n) : ‖zeta a n‖ ≤ 1/2 := (zeta_le _ _).trans ((raw_bound _ hp).trans (by norm_num [eps]))
  have hw (n) : ‖zeta b n‖ ≤ 1/2 := (zeta_le _ _).trans ((raw_bound _ hq).trans (by norm_num [eps]))
  have hd (n) : ‖zeta a n-zeta b n‖ ≤ (16*eps)*D := (zeta_diff _ _ _).trans hab
  have hdf : ‖f-g‖ ≤ (1+16*eps)*D := by
    have he : f-g = (liftSeq p.1-liftSeq q.1)+(a-b) := add_sub_add_comm _ _ _ _
    rw [he,lift_sub]
    exact ((norm_add_le _ _).trans (add_le_add ((lift_le _).trans (left_norm (p-q))) hab)).trans_eq (by ring)
  have hgb : ‖g‖ ≤ eps+8*eps^2 :=
    (norm_add_le _ _).trans (add_le_add ((lift_le _).trans ((left_norm q).trans hq)) (raw_bound q hq))
  have hg := diag_diff (divisor_bound (fun _ => true) (zeta a)) (divisor_bound (fun _ => true) (zeta b))
    (divisor_change (fun _ => true) hz hw hd) f g
  have hn : 0 ≤ D := norm_nonneg _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖(base-selectSeq sel a)-(base-selectSeq sel b)‖ ≤ _
    rw [sub_sub_sub_cancel_left,norm_sub_rev,select_sub]
    exact ((select_le _ _).trans hab).trans (by dsimp [eps,D] at *; linarith)
  · change ‖eighth _-eighth _‖ ≤ _
    rw [eighth_sub,eighth_norm]
    have hgb' := mul_le_mul_of_nonneg_left hgb (by dsimp [eps]; positivity : 0 ≤ 4*((16*eps)*D))
    change _ ≤ (1/2:ℝ)*D
    dsimp only [eps] at *
    linarith

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

structure SmallData (base : Coeff) (sel : ℤ → Bool) where
  q : Coeff
  V : Rows
  nq : ‖q‖ ≤ eps
  nV : ‖V‖ ≤ 8*eps
  rQ : q = base-selectSeq sel (conv plain q V)
  rV : V = diagMul (divisor (fun _ => true) (zeta (conv plain q V))) 2 (divisor_bound _ _)
    (liftSeq q+conv plain q V)

theorem makeData (base : Coeff) (hb : ‖base‖ ≤ eps/2) (sel : ℤ → Bool) :
    Nonempty (SmallData base sel) := by
  obtain ⟨p,hp,he⟩ := fixed_ball (smallStep base sel) (by norm_num [eps] : 0 ≤ eps)
    (small_maps hb sel) (small_lip base sel)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  refine ⟨⟨p.1,eight p.2,(left_norm p).trans hp,?_,h1.symm,?_⟩⟩
  · rw [eight_norm]
    exact mul_le_mul_of_nonneg_left ((right_norm p).trans hp) (by norm_num)
  · change eighth _ = p.2 at h2
    calc
      eight p.2 = eight (eighth _) := congrArg eight h2.symm
      _ = _ := by change (8:ℂ) • (8:ℂ)⁻¹ • _ = _; rw [smul_smul]; norm_num [rawC]

namespace SmallData

variable {base : Coeff} {sel : ℤ → Bool} (A : SmallData base sel)

def correction : Rows := conv plain A.q A.V
def shift (n : ℤ) := zeta A.correction n
def lambda (n : ℤ) : ℂ := n-A.shift n
def F (d n : ℤ) := A.q d+A.correction d n
def col (j n : ℤ) := (if j = n then (1:ℂ) else 0)+A.V (j-n) n
def residue (n : ℤ) := A.F (-n) n

theorem correction_bound : ‖A.correction‖ ≤ 8*eps^2 :=
  (conv_le _ _ _).trans ((mul_le_mul A.nq A.nV (norm_nonneg _) (by norm_num [eps])).trans_eq (by ring))

theorem shift_small (n : ℤ) : ‖A.shift n‖ ≤ 1/2 :=
  (zeta_le _ _).trans (A.correction_bound.trans (by norm_num [eps]))

theorem vcoord (d n : ℤ) : A.V d n = divisor (fun _ => true) A.shift d n*A.F d n := by
  have h := congrArg (fun v : Rows => v d n) A.rV
  exact h

theorem qcoord (d : ℤ) : A.q d = base d-(if sel d then A.correction d (-d) else 0) :=
  congrArg (fun a : Coeff => a d) A.rQ

theorem vzero (d n : ℤ) (h : n=0 ∨ d=0 ∨ n+d=0) : A.V d n = 0 := by
  rw [A.vcoord,divisor]
  split_ifs with ht
  · tauto
  · ring

theorem diagonal (n : ℤ) : A.col n n = 1 := by simp [col,A.vzero 0 n (Or.inr (Or.inl rfl))]
theorem zero_column (j : ℤ) : A.col j 0 = if j=0 then 1 else 0 := by simp [col,A.vzero _ 0 (Or.inl rfl)]
theorem zero_row {n : ℤ} (hn : n ≠ 0) : A.col 0 n = 0 := by
  simp [col,Ne.symm hn,A.vzero (-n) n (Or.inr (Or.inr (by omega)))]

theorem noresidue {n : ℤ} (hs : sel (-n)=true) (hb : base (-n)=0) : A.residue n = 0 := by
  simp [residue,F,A.qcoord (-n),hs,hb]

theorem col_equation {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) (h0 : A.q 0=0) :
    (j:ℂ)*((j:ℂ)-A.lambda n)*A.col j n = -A.F (j-n) n := by
  by_cases he : j = n
  · subst j
    rw [A.diagonal,sub_self]
    simp only [lambda,shift,zeta,F,h0,zero_add,sub_sub_cancel,mul_one]
    field_simp
  · have hd : j-n ≠ 0 := sub_ne_zero.mpr he
    have hj' : n+(j-n) ≠ 0 := by simpa using hj
    have hz : (((j-n:ℤ):ℂ)+A.shift n) ≠ 0 := norm_ne_zero_iff.mp (by
      linarith [shift_norm hd (A.shift_small n),int_norm_one hd])
    have hg : divisor (fun _ => true) A.shift (j-n) n = _ :=
      if_pos ⟨rfl,hn,hd,hj',A.shift_small n⟩
    simp only [col,if_neg he,zero_add,A.vcoord,hg]
    change (j:ℂ)*((j:ℂ)-((n:ℂ)-A.shift n)) *
      (-((n+(j-n):ℤ):ℂ)⁻¹ * (((j-n:ℤ):ℂ)+A.shift n)⁻¹ * A.F (j-n) n) = _
    have hcast : (j:ℂ) ≠ 0 := by exact_mod_cast hj
    have hJ : n+(j-n) = j := by omega
    rw [hJ]
    push_cast at hz ⊢
    field_simp
    ring

end SmallData
end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

structure Weight where
  f : ℤ → ℝ
  pos : ∀ d, 0 < f d
  cap : ℝ
  bound : ∀ d, f d ≤ cap
  submul : ∀ d k, f d ≤ f k*f (d-k)

def scaleSeq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : Weight) (x : One E) : One E :=
  oneMk (fun d => (w.f d:ℂ) • x d) (by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((series_norm x).summable.mul_left w.cap)
    intro d
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (w.pos d)]
    exact mul_le_mul_of_nonneg_right (w.bound d) (norm_nonneg _))

theorem scale_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : Weight) (x : One E) (d : ℤ) :
    ‖scaleSeq w x d‖ = w.f d*‖x d‖ := by
  change ‖(w.f d:ℂ) • x d‖ = _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (w.pos d)]

theorem mass_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : Weight) (x : One E) :
    HasSum (fun d => w.f d*‖x d‖) ‖scaleSeq w x‖ := by simpa only [scale_coord] using series_norm (scaleSeq w x)

def scaleCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : Weight) : One E →L[ℂ] One E :=
  LinearMap.mkContinuous ({ toFun := scaleSeq w
                            map_add' := by intro x y; ext d; exact smul_add ..;
                            map_smul' := by intro r x; ext d; exact smul_comm _ _ _ } : One E →ₗ[ℂ] One E)
    w.cap (fun x => one_major (fun d => (scale_coord w x d).le.trans
      (mul_le_mul_of_nonneg_right (w.bound d) (norm_nonneg _))))

theorem weighted_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : Weight)
    (x : One E) (k : ℤ) : ‖scaleSeq w (twistShift plain x k)‖ ≤ w.f k*‖scaleSeq w x‖ := by
  have H : HasSum (fun d : ℤ => w.f (d-k)*‖x (d-k)‖) ‖scaleSeq w x‖ :=
    ((Equiv.subRight k).hasSum_iff).2 (mass_sum w x)
  refine hasSum_le (fun d => ?_) (mass_sum w _) (H.mul_left (w.f k))
  change w.f d*‖(1:ℂ) • x (d-k)‖ ≤ _
  rw [one_smul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.submul d k) (norm_nonneg _)

theorem weighted_conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (w : Weight) (a : Coeff) (x : One E) :
    ‖scaleSeq w (conv plain a x)‖ ≤ ‖scaleSeq w a‖*‖scaleSeq w x‖ := by
  have h := (scaleCLM w : One E →L[ℂ] One E).hasSum ((conv_series plain a x).hasSum)
  apply HasSum.norm_le_of_bounded h ((mass_sum w a).mul_right ‖scaleSeq w x‖)
  intro k
  rw [map_smul,norm_smul]
  calc
    _ ≤ ‖a k‖*(w.f k*‖scaleSeq w x‖) := mul_le_mul_of_nonneg_left (weighted_shift w x k) (norm_nonneg _)
    _ = _ := by ring

def maskV (s : ℤ → Bool) (_d n : ℤ) : ℂ := if s n then 1 else 0

theorem mask_bound (s d n) : ‖maskV s d n‖ ≤ 1 := by dsimp [maskV]; split_ifs <;> simp

def cutCols (s : ℤ → Bool) (x : Rows) : Rows := diagMul (maskV s) 1 (mask_bound s) x

theorem cutCols_apply (s x d n) : cutCols s x d n = if s n then x d n else 0 := by
  change (if s n then 1 else 0)*x d n = _
  split_ifs <;> simp

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 600000 in
theorem matrix_eval (a : Coeff) (x : Rows) (d n : ℤ) :
    conv plain a x d n = ∑' k, a k * x (d-k) n := by
  let f : Rows →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) ⊤ n).comp (lp.evalCLM ℂ (fun _ : ℤ => Row) 1 d)
  have H := f.map_tsum (conv_series plain a x)
  change conv plain a x d n = ∑' k, a k*((1:ℂ)*x (d-k) n) at H
  simpa only [one_mul] using H

theorem cut_conv (s a x) : cutCols s (conv plain a x) = conv plain a (cutCols s x) := by
  ext d n
  rw [cutCols_apply,matrix_eval,matrix_eval]
  simp only [cutCols_apply]
  split_ifs <;> simp_all

theorem divisor_high {N : ℝ} (hN : 0 < N) (s : ℤ → Bool) (hs : ∀ n, s n=true → N ≤ ‖(n:ℂ)‖)
    (z : ℤ → ℂ) (d n : ℤ) : ‖divisor s z d n‖ ≤ 4/N := by
  unfold divisor
  split_ifs with h
  · rcases h with ⟨hsn,_,hd,hj,ha⟩
    have a := int_norm_one hd
    have b := int_norm_one hj
    have c := shift_norm hd ha
    have hn : ‖(n:ℂ)‖ ≤ ‖((n+d:ℤ):ℂ)‖+‖(d:ℂ)‖ := by
      simpa using norm_sub_le (((n+d:ℤ):ℂ)) (d:ℂ)
    have h : N ≤ 4*(‖((n+d:ℤ):ℂ)‖*‖(d:ℂ)+z n‖) := by
      nlinarith only [hs n hsn,hn,mul_le_mul_of_nonneg_left a (norm_nonneg (((n+d:ℤ):ℂ))),
        mul_le_mul_of_nonneg_right b (norm_nonneg (d:ℂ)),mul_le_mul_of_nonneg_left c (norm_nonneg (((n+d:ℤ):ℂ)))]
    rw [norm_mul,norm_neg,norm_inv,norm_inv,← mul_inv]
    have p1 : 0 < ‖((n+d:ℤ):ℂ)‖ := by linarith
    have p2 : 0 < ‖(d:ℂ)+z n‖ := by linarith
    rw [inv_le_iff_one_le_mul₀ (mul_pos p1 p2)]
    rw [div_mul_eq_mul_div,le_div_iff₀ hN]
    linarith
  · rw [norm_zero]; positivity

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

def orient (s : Bool) (d : ℤ) : ℤ := if s then d else -d

theorem orient_diff (s d k) : orient s (d-k) = orient s d-orient s k := by cases s <;> simp [orient]; ring

theorem orient_norm (s : Bool) (n : ℤ) : (orient s (-n):ℝ) ≤ ‖(n:ℂ)‖ := by
  cases s <;> simp [orient,Complex.norm_intCast,le_abs_self,neg_le_abs]

def truncExponent (s : Bool) (L : ℝ) (d : ℤ) := min L (max 0 (orient s d : ℝ))

theorem trunc_nonneg (s : Bool) {L : ℝ} (hL : 0 ≤ L) (d) : 0 ≤ truncExponent s L d :=
  le_min hL (le_max_left _ _)

theorem trunc_sub (s : Bool) {L : ℝ} (hL : 0 ≤ L) (d k) :
    truncExponent s L d ≤ truncExponent s L k+truncExponent s L (d-k) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (orient_diff s d k)
  push_cast at h
  unfold truncExponent
  rw [h]
  simp only [min_def,max_def]
  split_ifs <;> linarith

def weightAt (s : Bool) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) : Weight where
  f d := Real.exp (t*truncExponent s L d)
  pos _ := Real.exp_pos _
  cap := Real.exp (t*L)
  bound _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
  submul d k := by rw [← Real.exp_add,← mul_add]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (trunc_sub s hL d k) ht)

namespace SmallData

variable {base : Coeff} {sel : ℤ → Bool} (A : SmallData base sel)

theorem column_mass (w : Weight) {N : ℝ} (hN : 0 < N) (on : ℤ → Bool) (ho : ∀ n, on n=true → N ≤ ‖(n:ℂ)‖) :
    ‖scaleSeq w (cutCols on A.V)‖ ≤ (4/N)*(‖scaleSeq w A.q‖+‖scaleSeq w (cutCols on A.correction)‖) := by
  let S := cutCols on A.V
  let C := cutCols on A.correction
  have hk : 0 ≤ 4/N := by positivity
  have hp (d : ℤ) : ‖S d‖ ≤ (4/N)*(‖A.q d‖+‖C d‖) := by
    refine (row_le_iff (by positivity)).2 ?_
    intro n
    change ‖cutCols on A.V d n‖ ≤ _
    rw [cutCols_apply]
    split_ifs with h
    · rw [A.vcoord,norm_mul]
      have hd := divisor_high hN on ho A.shift d n
      have hd' : divisor (fun _ => true) A.shift d n = divisor on A.shift d n := by simp [divisor,h]
      rw [hd']
      apply mul_le_mul hd _ (norm_nonneg _) hk
      have he : C d n = A.correction d n := by simp [C,cutCols_apply,h]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (he ▸ row_le (C d) n))
    · simpa using mul_nonneg hk (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have H := ((mass_sum w A.q).add (mass_sum w C)).mul_left (4/N)
  apply hasSum_le (fun d => ?_) (mass_sum w S) H
  change w.f d*‖S d‖ ≤ (4/N)*(w.f d*‖A.q d‖+w.f d*‖C d‖)
  exact (mul_le_mul_of_nonneg_left (hp d) (w.pos d).le).trans_eq (by ring)

theorem norm_barrier (s : Bool) {M N R L t : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (htR : t ≤ R)
    (gap : ∀ d : ℤ, M < (orient s d : ℝ) → (orient s d : ℝ) ≤ N → A.q d=0)
    (tail : ∀ d : ℤ, N < (orient s d : ℝ) → base d=0)
    (hbig : 128*(2+Real.exp (R*M))^2 ≤ N) :
    ‖scaleSeq (weightAt s hL ht) A.q‖ ≠ 2+Real.exp (R*M) := by
  classical
  let w := weightAt s hL ht
  let on := fun n : ℤ => decide (N < (orient s (-n) : ℝ))
  let C := cutCols on A.correction
  let S := cutCols on A.V
  let B := 2+Real.exp (R*M)
  have hB : 2 ≤ B := by dsimp [B]; linarith [Real.exp_pos (R*M)]
  have hE : 1 ≤ Real.exp (R*M) := Real.one_le_exp (mul_nonneg hR hM)
  have htail : ‖scaleSeq w A.q‖ ≤ Real.exp (R*M)*‖A.q‖+‖scaleSeq w C‖ := by
    apply hasSum_le (fun d => ?_) (mass_sum w A.q) (((series_norm A.q).mul_left (Real.exp (R*M))).add (mass_sum w C))
    change w.f d*‖A.q d‖ ≤ Real.exp (R*M)*‖A.q d‖+w.f d*‖C d‖
    by_cases hlo : (orient s d:ℝ) ≤ M
    · have hw : w.f d ≤ Real.exp (R*M) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul htR ((min_le_right _ _).trans (max_le hM hlo)) (trunc_nonneg s hL d) hR
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg (w.pos _).le (norm_nonneg _)))
    · by_cases hhi : (orient s d:ℝ) ≤ N
      · rw [gap d (lt_of_not_ge hlo) hhi]; simpa only [norm_zero,mul_zero,zero_add] using mul_nonneg (w.pos d).le (norm_nonneg (C d))
      · have hc : C d (-d) = A.correction d (-d) := by simp [C,cutCols_apply,on,lt_of_not_ge hhi]
        have hd : ‖A.q d‖ ≤ ‖C d‖ := by
          rw [A.qcoord,tail _ (lt_of_not_ge hhi),zero_sub,norm_neg]
          split_ifs
          · rw [← hc]; apply row_le
          · simp
        exact (mul_le_mul_of_nonneg_left hd (w.pos _).le).trans (le_add_of_nonneg_left (by positivity))
  have ho n (hn : on n=true) : N ≤ ‖(n:ℂ)‖ := (of_decide_eq_true hn).le.trans (orient_norm _ _)
  have hs := A.column_mass w hN on ho
  have hconv : C = conv plain A.q S := cut_conv on A.q A.V
  have hc : ‖scaleSeq w C‖ ≤ ‖scaleSeq w A.q‖*‖scaleSeq w S‖ := hconv ▸ weighted_conv w A.q S
  intro hbad
  change ‖scaleSeq w A.q‖ = B at hbad
  change ‖scaleSeq w S‖ ≤ (4/N)*(‖scaleSeq w A.q‖+‖scaleSeq w C‖) at hs
  rw [hbad] at hs hc htail
  have hN' : 128*B^2 ≤ N := hbig
  have hSN : N*‖scaleSeq w S‖ ≤ 4*(B+‖scaleSeq w C‖) := by
    have H := (le_div_iff₀ hN).mp (by simpa [div_mul_eq_mul_div] using hs)
    linarith
  have hmult := mul_le_mul_of_nonneg_right hN' (norm_nonneg (scaleSeq w S))
  have hn : 0 ≤ ‖scaleSeq w S‖ := norm_nonneg _
  have hbs : B*‖scaleSeq w S‖ ≤ 1/2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h.le (show 0 ≤ B by linarith)
    nlinarith only [hN',hSN,hc,hmult,hh,hB,mul_nonneg (show 0 ≤ B-1 by linarith) hn,
      mul_nonneg (show 0 ≤ B-1 by linarith) (mul_nonneg (show 0 ≤ B by linarith) hn)]
  have he := mul_le_mul_of_nonneg_left A.nq (Real.exp_pos (R*M)).le
  dsimp [B,eps] at htail hB he
  linarith

end SmallData
end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

def cuts : ℕ → ℕ
  | 0 => 4
  | j+1 => cuts j+1+⌈128*(2+Real.exp (((j:ℝ)+1)*(cuts j:ℝ)))^2⌉₊

theorem cuts_lt (j : ℕ) : cuts j < cuts (j+1) := by rw [cuts]; omega
theorem cuts_mono : StrictMono cuts := strictMono_nat_of_lt_succ cuts_lt
theorem cuts_ge (j : ℕ) : 4+j ≤ cuts j := by
  induction j with
  | zero => decide
  | succ j ih => have := cuts_lt j; omega

def blockOf (m : ℕ) : ℕ := Nat.find (show ∃ j, m ≤ cuts j from ⟨m,by have := cuts_ge m; omega⟩)

theorem blockOf_eq {j m : ℕ} (hm : cuts j < m) (hl : m ≤ cuts (j+1)) : blockOf m = j+1 := by
  have hh0 : blockOf m ≤ j+1 := Nat.find_min' (p := fun i => m ≤ cuts i) _ hl
  apply Nat.le_antisymm hh0
  by_contra! hk
  have hb : m ≤ cuts (blockOf m) := Nat.find_spec (p := fun i => m ≤ cuts i) _
  have hh : blockOf m ≤ j := by omega
  exact (not_lt_of_ge (hb.trans (cuts_mono.monotone hh))) hm

def activeSign (m : ℕ) : Bool := if m = 1 then false else if m = 2 then true else decide (Even (blockOf m))
def selected (d : ℤ) : Bool := if d=0 then false else if 0<d then activeSign d.natAbs else !(activeSign d.natAbs)

theorem sign_pair {n : ℤ} (hn : n ≠ 0) : selected n=true ∨ selected (-n)=true := by
  by_cases h : 0 < n
  · cases e : activeSign n.natAbs <;> simp [selected,hn,h,e,not_lt.mpr h.le]
  · have h' := lt_of_le_of_ne (le_of_not_gt h) hn
    cases e : activeSign n.natAbs <;> simp [selected,hn,h,h',e]

def seed : Coeff := lp.single 1 1 (1/8192:ℂ)+lp.single 1 (-2) (1/8192:ℂ)

theorem seed_small : ‖seed‖ ≤ eps/2 := by
  unfold seed
  refine (norm_add_le _ _).trans ?_
  rw [lp.norm_single (by norm_num),lp.norm_single (by norm_num)]
  norm_num [eps,norm_div]

theorem seed_at (d : ℤ) : seed d = (if d=1 then (1/8192:ℂ) else 0)+(if d=(-2) then (1/8192:ℂ) else 0) := by
  by_cases h : d=1 <;> by_cases k : d= -2 <;> simp [seed,lp.single_apply,h,k,Pi.single_eq_of_ne]

theorem seed_bound_support (d : ℤ) (h : 2 < d.natAbs) : seed d=0 := by
  have hn : d ≠ 1 := by rintro rfl; norm_num at h
  have hm : d ≠ -2 := by rintro rfl; norm_num at h
  simp [seed_at,hn,hm]

theorem base_on_active {d : ℤ} (hd : selected d=true) : seed d=0 := by
  have h1 : d ≠ 1 := by rintro rfl; norm_num [selected,activeSign] at hd
  have h2 : d ≠ -2 := by rintro rfl; norm_num [selected,activeSign] at hd
  simp [seed_at,h1,h2]

def sample : SmallData seed selected := Classical.choice (makeData seed seed_small selected)

theorem prescribed : sample.q 0=0 ∧ sample.q 1=(1/8192:ℂ) ∧ sample.q (-2)=(1/8192:ℂ) := by
  refine ⟨?_,?_,?_⟩ <;> rw [sample.qcoord] <;> norm_num [seed_at,selected,activeSign]

theorem residue_alternative {n : ℤ} (hn : n ≠ 0) : sample.residue n=0 ∨ sample.residue (-n)=0 := by
  rcases sign_pair hn with hp|hm
  · right
    apply sample.noresidue <;> simpa using (by first | exact hp | exact base_on_active hp)
  · exact Or.inl (sample.noresidue hm (base_on_active hm))

theorem strict_block (s : Bool) (R : ℝ) (_hR : 0 ≤ R) :
    ∃ j : ℕ, R ≤ (j:ℝ)+1 ∧
      (∀ d : ℤ, (cuts j:ℝ) < (orient s d:ℝ) → (orient s d:ℝ) ≤ (cuts (j+1):ℝ) → sample.q d=0) ∧
      (∀ d : ℤ, (cuts (j+1):ℝ) < (orient s d:ℝ) → seed d=0) := by
  let j := 2*⌈R⌉₊+(if s then 0 else 1)
  have hR' := Nat.le_ceil R
  refine ⟨j,?_,?_,?_⟩
  · have hj : ⌈R⌉₊ ≤ j := by dsimp [j]; split_ifs <;> omega
    exact hR'.trans ((by exact_mod_cast hj : (⌈R⌉₊:ℝ) ≤ (j:ℝ)).trans (by linarith))
  · intro d hlo hup
    have hM := cuts_ge j
    have hlo' : (cuts j : ℤ) < orient s d := by exact_mod_cast hlo
    have hup' : orient s d ≤ (cuts (j+1) : ℤ) := by exact_mod_cast hup
    have hpos : 0 < orient s d := by omega
    have hn : orient s d = d.natAbs := by
      rw [Int.natCast_natAbs]
      cases s <;> simp [orient] at hpos ⊢
      · rw [abs_of_neg hpos]
      · rw [abs_of_pos hpos]
    have hb : blockOf d.natAbs=j+1 := blockOf_eq (by omega) (by omega)
    have h2 : 2 < d.natAbs := by omega
    have hsel : selected d=false := by
      cases s <;> simp [orient] at hpos
      · have hd : d < 0 := by omega
        simp [selected,hd.ne,not_lt.mpr hd.le,activeSign,show d.natAbs ≠ 1 by omega,
          show d.natAbs ≠ 2 by omega,hb,j,even_iff_two_dvd,Nat.dvd_iff_mod_eq_zero]; omega
      · simp [selected,hpos.ne',hpos,activeSign,show d.natAbs ≠ 1 by omega,
          show d.natAbs ≠ 2 by omega,hb,j,even_iff_two_dvd,Nat.dvd_iff_mod_eq_zero]
    simp [sample.qcoord d,hsel,seed_bound_support d h2]
  · intro d h
    apply seed_bound_support
    have hj := cuts_ge (j+1)
    have h' : (cuts (j+1):ℤ) < orient s d := by exact_mod_cast h
    cases s <;> simp [orient] at h' <;> omega

def cappedMass (s : Bool) (L : ℝ) (t : ℝ) :=
  ∑' d : ℤ, Real.exp (t*truncExponent s L d)*‖sample.q d‖

theorem capped_bound (s : Bool) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ L : ℝ, 0 ≤ L → cappedMass s L R ≤ B := by
  obtain ⟨j,hj,hgap,htail⟩ := strict_block s R hR
  let M : ℝ := cuts j
  let N : ℝ := cuts (j+1)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by have := cuts_ge (j+1); omega : 0 < cuts (j+1))
  let B := 2+Real.exp (R*M)
  have hbig : 128*B^2 ≤ N := by
    have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj hM)
    have hc := Nat.le_ceil (128*(2+Real.exp (((j:ℝ)+1)*M))^2)
    have hN' : (⌈128*(2+Real.exp (((j:ℝ)+1)*M))^2⌉₊:ℝ) ≤ N := by
      dsimp [N,M]; rw [cuts]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (cuts j)]
    refine le_trans ?_ (hc.trans hN')
    dsimp [B]
    gcongr
  refine ⟨B,?_⟩
  intro L hL
  have hx (t : ℝ) (ht : 0 ≤ t) : cappedMass s L t = ‖scaleSeq (weightAt s hL ht) sample.q‖ :=
    (mass_sum (weightAt s hL ht) sample.q).tsum_eq
  have hcont : ContinuousOn (cappedMass s L) (Icc 0 R) := by
    apply continuousOn_tsum (u := fun d => Real.exp (R*L)*‖sample.q d‖)
    · intro d; fun_prop
    · exact (series_norm sample.q).summable.mul_left _
    · intro d t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      gcongr
      · exact trunc_nonneg s hL d
      · exact ht.2
      · exact min_le_left _ _
  by_contra! he
  have h0 : cappedMass s L 0 ≤ B := by
    simp only [cappedMass,zero_mul,Real.exp_zero,one_mul,(series_norm sample.q).tsum_eq,B]
    linarith [sample.nq,show eps ≤ 2 by norm_num [eps],Real.exp_pos (R*M)]
  obtain ⟨t,ht,hh⟩ := intermediate_value_Icc hR hcont (show B ∈ Icc _ _ from ⟨h0,he.le⟩)
  exact sample.norm_barrier s hM hN hR hL ht.1 ht.2 hgap htail hbig ((hx t ht.1).symm.trans hh)

theorem weighted_summable (s : Bool) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun d : ℤ => Real.exp (R*max 0 (orient s d:ℝ))*‖sample.q d‖) := by
  classical
  obtain ⟨B,hB⟩ := capped_bound s hR
  apply summable_of_sum_le (fun _ => by positivity) (c := B)
  intro F
  let L := ∑ d ∈ F, max 0 (orient s d:ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg (fun d _ => le_max_left _ _)
  have hw (d : ℤ) (hd : d ∈ F) : truncExponent s L d=max 0 (orient s d:ℝ) :=
    min_eq_right (Finset.single_le_sum (fun k _ => le_max_left 0 (orient s k:ℝ)) hd)
  calc
    _ = ∑ d ∈ F, (weightAt s hL hR).f d*‖sample.q d‖ := Finset.sum_congr rfl (fun d hd => by simp [weightAt,hw d hd])
    _ ≤ _ := sum_le_hasSum F (fun d _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mass_sum (weightAt s hL hR) sample.q)
    _ = cappedMass s L R := (mass_sum (weightAt s hL hR) sample.q).tsum_eq.symm
    _ ≤ B := hB _ hL

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

theorem conv_scalar (a x : Coeff) (d : ℤ) : conv plain a x d = ∑' k, a k*x (d-k) := by
  simp only [conv_eval,plain,mul_one,smul_eq_mul]

def delta (n : ℤ) : Coeff := lp.single 1 n (1:ℂ)

theorem delta_apply (n j : ℤ) : delta n j = if j=n then 1 else 0 := by by_cases h : j=n <;> simp [delta,lp.single_apply,h,Pi.single_eq_of_ne]
theorem delta_norm (n : ℤ) : ‖delta n‖ = 1 := by simp [delta,lp.norm_single (by norm_num : 0 < (1:ℝ≥0∞))]

theorem sum_translate {f : ℤ → ℝ} {y : ℝ} (h : HasSum f y) (k : ℤ) : HasSum (fun j => f (j-k)) y := ((Equiv.subRight k).hasSum_iff).2 h

def corrColumn (V : Rows) (n : ℤ) : Coeff := oneMk (fun j => V (j-n) n) (by
  have H : Summable fun j : ℤ => ‖V (j-n)‖ := (sum_translate (series_norm V) n).summable
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => row_le _ _) H)

theorem corr_le (V : Rows) (n : ℤ) : ‖corrColumn V n‖ ≤ ‖V‖ := by
  have H : HasSum (fun j : ℤ => ‖V (j-n)‖) ‖V‖ := sum_translate (series_norm V) n
  exact hasSum_le (fun j => row_le (V (j-n)) n) (series_norm _) H

def basisCol (V : Rows) (n : ℤ) : Coeff := delta n+corrColumn V n

theorem basis_eval {b s} (A : SmallData b s) (j n : ℤ) : basisCol A.V n j=A.col j n := by
  change delta n j+_ = _
  rw [delta_apply]; rfl

theorem basis_bound (V n) : ‖basisCol V n‖ ≤ 1+‖V‖ :=
  (norm_add_le _ _).trans (add_le_add (delta_norm _).le (corr_le V n))

theorem weighted_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℤ → E} {B : ℝ} (h : ∀ j, ‖f j‖ ≤ B) (a : Coeff) : Summable fun j => a j • f j :=
  .of_norm_bounded ((series_norm a).summable.mul_right B) (fun j => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _))

def synthesis {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℤ → E) (B : ℝ) (h : ∀ j, ‖f j‖ ≤ B) : Coeff →L[ℂ] E :=
  LinearMap.mkContinuous
    ({toFun := fun a => ∑' j, a j • f j
      map_add' := fun x y => by
        rw [← (weighted_family h x).tsum_add (weighted_family h y)]
        exact tsum_congr (fun _ => add_smul ..)
      map_smul' := fun r x => by
        change (∑' j, (r*x j) • f j) = r • ∑' j, x j • f j
        rw [← (weighted_family h x).tsum_const_smul r]
        exact tsum_congr (fun _ => mul_smul ..)} : Coeff →ₗ[ℂ] E)
    B (fun a => by
      rw [mul_comm]
      apply HasSum.norm_le_of_bounded (weighted_family h a).hasSum ((series_norm a).mul_right B)
      intro j; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _))

theorem synthesis_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℤ → E) (B : ℝ) (h : ∀ j, ‖f j‖ ≤ B) (a : Coeff) : ‖synthesis f B h a‖ ≤ ‖a‖*B := by
  exact HasSum.norm_le_of_bounded (weighted_family h a).hasSum ((series_norm a).mul_right B)
    (fun j => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _))

theorem hasSum_delta (a : Coeff) : HasSum (fun j : ℤ => a j • delta j) a := by
  have h := lp.hasSum_single (by norm_num : (1:ℝ≥0∞) ≠ ⊤) a
  convert! h using 2 with j
  ext d
  change a j*delta j d = _
  simp [delta_apply,lp.single_apply]
  split_ifs <;> simp_all

theorem basis_rep {V : Rows} (hV : ‖V‖ ≤ 1/2) (g : Coeff) :
    ∃ a : Coeff, HasSum (fun n : ℤ => a n • basisCol V n) g := by
  let U := synthesis (corrColumn V) ‖V‖ (corr_le V)
  let F := fun a : Coeff => g-U a
  have hc : ContractingWith (1/2) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    simp only [F,dist_eq_norm,sub_sub_sub_cancel_left,← map_sub]
    exact (synthesis_bound _ _ _ _).trans (by simpa [mul_comm,norm_sub_rev b a] using mul_le_mul_of_nonneg_left hV (norm_nonneg (a-b)))
  let a := hc.fixedPoint F
  have ha : F a=a := hc.fixedPoint_isFixedPt
  have hsum := (hasSum_delta a).add (weighted_family (corr_le V) a).hasSum
  have he : a+U a=g := by dsimp [F] at ha; exact (eq_sub_iff_add_eq.mp ha.symm)
  refine ⟨a,?_⟩
  rw [← he]
  convert! hsum using 2 with n
  exact smul_add .. 

def mirror (a b : Coeff) : ℂ := ∑' j, a j*b (-j)

theorem mirror_sum (a b : Coeff) : Summable fun j : ℤ => a j*b (-j) :=
  .of_norm_bounded ((series_norm a).summable.mul_right ‖b‖) (fun j => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (coeff_le _ _) (norm_nonneg _))

def mirrorCLM (b : Coeff) : Coeff →L[ℂ] ℂ := synthesis (fun j => b (-j)) ‖b‖ (fun _ => coeff_le _ _)

theorem mirror_comm (a b : Coeff) : mirror a b=mirror b a := by
  unfold mirror
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => b j*a (-j))]
  simp [mul_comm]

theorem mirror_shift (a b : Coeff) (k : ℤ) : mirror (twistShift plain a k) b = mirror a (twistShift plain b k) := by
  unfold mirror
  rw [← (Equiv.subRight k).tsum_eq (fun j : ℤ => a j*twistShift plain b k (-j))]
  apply tsum_congr
  intro j
  change ((1:ℂ)*a (j-k))*b (-j) = a (j-k)*(1*b (-(j-k)-k))
  simp

theorem mirror_conv (q a b : Coeff) : mirror (conv plain q a) b = mirror a (conv plain q b) := by
  rw [mirror_comm a]
  have h1 := (mirrorCLM b).map_tsum (conv_series plain q a)
  have h2 := (mirrorCLM a).map_tsum (conv_series plain q b)
  change mirror (conv plain q a) b = _ at h1
  change mirror (conv plain q b) a = _ at h2
  rw [h1,h2]
  apply tsum_congr
  intro k
  rw [map_smul,map_smul]
  change q k • mirror (twistShift plain a k) b = q k • mirror (twistShift plain b k) a
  rw [mirror_shift,mirror_comm]

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

theorem mirror_first {a b c : Coeff} (z : ℂ) :
    mirror (z • a+b-c) c = z*mirror a c+mirror b c-mirror c c := by
  change mirrorCLM c (z • a+b-c) = _
  rw [map_sub,map_add,map_smul]; rfl

theorem mirror_spike (i : ℤ) (z : ℂ) (b : Coeff) :
    mirror (lp.single 1 i z) b=z*b (-i) := by
  unfold mirror
  rw [tsum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j hj; rw [lp.single_apply_ne _ _ _ hj,zero_mul]

theorem mirror_bound (a b : Coeff) : ‖mirror a b‖ ≤ ‖a‖*‖b‖ :=
  synthesis_bound (fun j => b (-j)) ‖b‖ (fun _ => coeff_le _ _) a

namespace SmallData

variable {base : Coeff} {sel : ℤ → Bool} (A : SmallData base sel)

theorem frameConv (j n : ℤ) : conv plain A.q (basisCol A.V n) j = A.F (j-n) n := by
  have hs : Summable (fun k : ℤ => A.q k*A.V (j-k-n) n) :=
    .of_norm_bounded ((series_norm A.q).summable.mul_right ‖A.V‖) (fun k => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((row_le _ _).trans (coeff_le _ _)) (norm_nonneg _))
  let one : ℤ → ℂ := Pi.single (j-n) (A.q (j-n))
  have h1 : HasSum one (A.q (j-n)) := by
    have H := hasSum_single (f := one) (j-n) (fun k hk => Pi.single_eq_of_ne hk _)
    simpa [one] using H
  have he k : A.q k*basisCol A.V n (j-k) = one k+A.q k*A.V (j-k-n) n := by
    rw [basis_eval A,col,mul_add]
    by_cases hk : k=j-n
    · subst k; simp [one]
    · simp [one,Pi.single_eq_of_ne hk,show j-k ≠ n by omega]
  rw [conv_scalar]
  simp_rw [he]
  rw [h1.summable.tsum_add hs,h1.tsum_eq]
  unfold F correction
  rw [matrix_eval]
  congr 1
  apply tsum_congr
  intro k
  rw [show j-k-n=j-n-k by omega]

theorem atzero (n : ℤ) : A.F ((0:ℤ)-n) n=A.residue n :=
  congrArg (fun d : ℤ => A.F d n) (zero_sub n)

theorem jpert_at (n j : ℤ) :
    ‖(j:ℂ)*A.V (j-n) n‖ ≤ 2*(‖A.q (j-n)‖+‖A.correction (j-n)‖) := by
  by_cases hn : n=0
  · rw [A.vzero _ _ (Or.inl hn),mul_zero,norm_zero]; positivity
  by_cases hd : j-n=0
  · rw [A.vzero _ _ (Or.inr (Or.inl hd)),mul_zero,norm_zero]; positivity
  by_cases hj : j=0
  · subst j; simp; positivity
  have hdj : n+(j-n) ≠ 0 := by simpa using hj
  have hg : divisor (fun _ => true) A.shift (j-n) n = _ := if_pos ⟨rfl,hn,hd,hdj,A.shift_small n⟩
  have he : (j:ℂ)*A.V (j-n) n = -(((j-n:ℤ):ℂ)+A.shift n)⁻¹*A.F (j-n) n := by
    rw [A.vcoord,hg,show n+(j-n)=j by omega]
    field_simp [show (j:ℂ) ≠ 0 by exact_mod_cast hj]
  have ht : 1/2 ≤ ‖((j-n:ℤ):ℂ)+A.shift n‖ := by
    linarith [shift_norm hd (A.shift_small n),int_norm_one hd]
  rw [he,norm_mul,norm_neg,norm_inv]
  refine mul_le_mul ((inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)) ?_ (norm_nonneg _) (by norm_num)
  exact (norm_add_le _ _).trans (add_le_add le_rfl (row_le _ _))

def jpert (n : ℤ) : Coeff := oneMk (fun j => (j:ℂ)*A.V (j-n) n) (by
  have S := ((series_norm A.q).add (series_norm A.correction)).mul_left 2
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (A.jpert_at n)
    (((Equiv.subRight n).summable_iff).2 S.summable))

theorem jpert_bound (n : ℤ) : ‖A.jpert n‖ ≤ 2*(‖A.q‖+‖A.correction‖) := by
  have H := ((series_norm A.q).add (series_norm A.correction)).mul_left 2
  exact hasSum_le (A.jpert_at n) (series_norm _) (((Equiv.subRight n).hasSum_iff).2 H)

def firstCol (n : ℤ) : Coeff := (n:ℂ) • delta n+A.jpert n

theorem first_value (n j : ℤ) : A.firstCol n j=(j:ℂ)*A.col j n := by
  change (n:ℂ)*delta n j+(j:ℂ)*A.V (j-n) n = _
  rw [delta_apply,col,mul_add]
  split_ifs with h <;> simp_all

def secondCol (n : ℤ) : Coeff :=
  A.lambda n • A.firstCol n - conv plain A.q (basisCol A.V n)+lp.single 1 0 (A.residue n)

theorem second_value {n : ℤ} (hn : n ≠ 0) (h0 : A.q 0=0) (j : ℤ) :
    A.secondCol n j = (j:ℂ)^2*A.col j n := by
  change A.lambda n*A.firstCol n j-conv plain A.q (basisCol A.V n) j+(lp.single 1 0 (A.residue n) : Coeff) j = _
  rw [A.first_value,A.frameConv,lp.single_apply]
  by_cases hj : j=0
  · subst j
    simp only [Int.cast_zero,mul_zero,zero_mul,zero_sub,zero_pow (by decide : 2 ≠ 0)]
    rw [Pi.single_eq_same]
    linear_combination -(A.atzero n)
  · simp [hj]
    linear_combination -(A.col_equation hj hn h0)

theorem first_flip (n m : ℤ) :
    mirror (A.firstCol n) (basisCol A.V m) = -mirror (A.firstCol m) (basisCol A.V n) := by
  rw [mirror_comm (A.firstCol m),mirror,mirror,← tsum_neg]
  apply tsum_congr
  intro j
  rw [A.first_value,A.first_value,basis_eval A,basis_eval A,Int.cast_neg]
  ring

theorem self_pair {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (h0 : A.q 0=0) :
    (A.lambda n+A.lambda m)*mirror (A.firstCol n) (basisCol A.V m)=0 := by
  have h2 : mirror (A.secondCol n) (basisCol A.V m)=mirror (A.secondCol m) (basisCol A.V n) := by
    rw [mirror_comm (A.secondCol m),mirror,mirror]
    apply tsum_congr
    intro j
    rw [A.second_value hn h0,A.second_value hm h0,basis_eval A,basis_eval A,Int.cast_neg]
    ring
  have h (a b : ℤ) (hb : b ≠ 0) :
      mirror (A.secondCol a) (basisCol A.V b) =
        A.lambda a*mirror (A.firstCol a) (basisCol A.V b)-mirror (conv plain A.q (basisCol A.V a)) (basisCol A.V b) := by
    change (mirrorCLM (basisCol A.V b)) (_-_+_) = _
    rw [map_add,map_sub,map_smul]
    change _+mirror (lp.single 1 0 _) (basisCol A.V b) = _
    rw [mirror_spike,neg_zero,basis_eval A,A.zero_row hb,mul_zero,add_zero]
    rfl
  rw [h n m hm,h m n hn,mirror_conv A.q (basisCol A.V n),mirror_comm (basisCol A.V n) (conv ..),
    A.first_flip m n] at h2
  linear_combination h2

theorem first_pair_orthogonal {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (h0 : A.q 0=0) (h : 0 < |n+m|) :
    mirror (A.firstCol n) (basisCol A.V m)=0 := by
  refine (mul_eq_zero.mp (A.self_pair hn hm h0)).resolve_left ?_
  intro he
  have e : ((n+m:ℤ):ℂ) = A.shift n+A.shift m := by push_cast; unfold lambda at he; linear_combination he
  have hj : n+m ≠ 0 := abs_pos.mp h
  have hb (k : ℤ) : ‖A.shift k‖ ≤ 1/4 := (zeta_le _ _).trans (A.correction_bound.trans (by norm_num [eps]))
  have hl := int_norm_one hj
  rw [e] at hl
  linarith [hb n,hb m,norm_add_le (A.shift n) (A.shift m)]

theorem first_pair_nonzero {n : ℤ} (hn : n ≠ 0) :
    mirror (A.firstCol n) (basisCol A.V (-n)) ≠ 0 := by
  have hx : mirror (A.firstCol n) (basisCol A.V (-n)) =
      (n:ℂ)+mirror (A.jpert n) (basisCol A.V (-n)) := by
    change mirrorCLM _ (_ • _+_) = _
    rw [map_add,map_smul]
    change (n:ℂ)*mirror (lp.single 1 n 1) _+_ = _
    rw [mirror_spike,basis_eval A,A.diagonal,one_mul,mul_one]
    rfl
  intro he
  rw [hx] at he
  have hn' : ‖(n:ℂ)‖ = ‖mirror (A.jpert n) (basisCol A.V (-n))‖ := by
    have H := eq_neg_of_add_eq_zero_left he
    simpa using congrArg norm H
  have hc := mirror_bound (A.jpert n) (basisCol A.V (-n))
  have hJ := (A.jpert_bound n).trans (mul_le_mul_of_nonneg_left (add_le_add A.nq A.correction_bound) (by norm_num))
  have hC := (basis_bound A.V (-n)).trans (add_le_add le_rfl A.nV)
  have H := mul_le_mul hJ hC (norm_nonneg _) (by norm_num [eps])
  have hl := int_norm_one hn
  linarith only [hl,hn',hc,H,show 2*(eps+8*eps^2)*(1+8*eps)<1 by norm_num [eps]]

end SmallData
end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter
open scoped Topology ENNReal
noncomputable section

def source (q : Coeff) : Coeff := oneMk (fun j => q j/(j:ℂ)) (by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (series_norm q).summable
  intro j
  by_cases hj : j=0
  · simp [hj]
  · rw [norm_div]; exact div_le_self (norm_nonneg _) (int_norm_one hj))

def convRow (q : Coeff) (j : ℤ) : Coeff →L[ℂ] ℂ :=
  synthesis (fun k => q (j-k)) ‖q‖ (fun _k => coeff_le _ _)

theorem row_value (q u : Coeff) (j : ℤ) : convRow q j u=conv plain q u j := by
  rw [conv_scalar]
  change (∑' k : ℤ, u k*q (j-k)) = _
  rw [← (Equiv.subLeft j).tsum_eq (fun k : ℤ => q k*u (j-k))]
  simp [mul_comm]

def latticeRow (q : Coeff) (z : ℂ) (j : ℤ) : Coeff →L[ℂ] ℂ :=
  ((j:ℂ)*((j:ℂ)+z)) • lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j+convRow q j

theorem lattice_value (q u z j) : latticeRow q z j u=(j:ℂ)*((j:ℂ)+z)*u j+conv plain q u j := by
  change _+convRow q j u = _
  rw [row_value]; rfl

theorem lattice_delta (q z j) : latticeRow q z j (delta 0)=q j := by
  rw [lattice_value,delta_apply,conv_scalar]
  simp_rw [delta_apply]
  rw [tsum_eq_single j]
  · by_cases hj : j=0 <;> simp [hj]
  · intro k hk; simp [sub_ne_zero.mpr (Ne.symm hk)]

namespace SmallData

variable {base : Coeff} {sel : ℤ → Bool} (A : SmallData base sel)

theorem mirror_source {n : ℤ} (_hn : n ≠ 0) (h0 : A.q 0=0) :
    mirrorCLM (A.firstCol n) (source A.q) = -A.residue n := by
  have he : A.residue n = conv plain A.q (basisCol A.V n) 0 := (A.atzero n).symm.trans (A.frameConv 0 n).symm
  rw [he,conv_scalar,← tsum_neg]
  change (∑' j : ℤ, (A.q j/(j:ℂ))*A.firstCol n (-j)) = _
  apply tsum_congr
  intro j
  rw [A.first_value,basis_eval A,zero_sub,Int.cast_neg]
  by_cases hj : j=0
  · simp [hj,h0]
  · field_simp [show (j:ℂ) ≠ 0 by exact_mod_cast hj]

theorem forcing {a : Coeff}
    (ha : HasSum (fun n : ℤ => a n • basisCol A.V n) (source A.q))
    (h0 : A.q 0=0) (hr : ∀ n : ℤ, n ≠ 0 → A.residue n=0 ∨ A.residue (-n)=0) :
    a 0=0 ∧ ∀ n : ℤ, a n*A.residue n=0 := by
  have hz : a 0=0 := by
    have H := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 0).hasSum ha
    change HasSum (fun n : ℤ => a n*basisCol A.V n 0) ((source A.q) 0) at H
    have h1 := hasSum_single (f := fun n : ℤ => a n*basisCol A.V n 0) 0 (by
      intro n hn
      simp [basis_eval A,A.zero_row hn])
    have e := h1.unique H
    rw [basis_eval A,A.diagonal,mul_one] at e
    exact e.trans (by change A.q 0/((0:ℤ):ℂ)=0; simp)
  refine ⟨hz,?_⟩
  intro n
  by_cases hn : n=0
  · simp [hn,hz]
  rcases hr n hn with hrn|hrm
  · simp [hrn]
  let P := mirrorCLM (A.firstCol (-n))
  have hp (m : ℤ) (hm : m ≠ n) : P (basisCol A.V m)=0 := by
    change mirror (basisCol A.V m) _=0
    rw [mirror_comm]
    by_cases hm' : m=0
    · subst m
      change (∑' j : ℤ, A.firstCol (-n) j*basisCol A.V 0 (-j))=_
      simp only [basis_eval A,A.zero_column]
      rw [tsum_eq_single 0]
      · simp [A.first_value]
      · intro j hj; simp [hj]
    · exact A.first_pair_orthogonal (neg_ne_zero.mpr hn) hm' h0 (abs_pos.mpr (by omega))
  have H := P.hasSum ha
  have HS := hasSum_single (f := fun m : ℤ => P (a m • basisCol A.V m)) n (by
    intro m hm
    rw [map_smul,hp m hm,smul_zero])
  have hnot : P (basisCol A.V n) ≠ 0 := by
    change mirror (basisCol A.V n) (A.firstCol (-n)) ≠ 0
    rw [mirror_comm]
    simpa using A.first_pair_nonzero (neg_ne_zero.mpr hn)
  have hh : a n*P (basisCol A.V n)=0 := by
    have g := HS.unique H
    rw [map_smul] at g
    exact g.trans (by simp [P,A.mirror_source (neg_ne_zero.mpr hn) h0,hrm])
  rw [(mul_eq_zero.mp hh).resolve_right hnot,zero_mul]

theorem dist_pole {z : ℂ} (hz : 1 < z.im) (n : ℤ) : 1/2 ≤ ‖z+A.lambda n‖ := by
  have hi := Complex.im_le_norm (z+A.lambda n)
  have hs := (Complex.im_le_norm (A.shift n)).trans (A.shift_small n)
  simp only [lambda,Complex.add_im,Complex.sub_im,Complex.intCast_im,zero_sub] at hi
  unfold lambda
  linarith

theorem fourier_vector {z : ℂ} (hz : 1 < z.im) (h0 : A.q 0=0)
    (hr : ∀ n : ℤ, n ≠ 0 → A.residue n=0 ∨ A.residue (-n)=0) :
    ∃ c : Coeff, c 0=1 ∧ ∀ j : ℤ, (j:ℂ)*((j:ℂ)+z)*c j+conv plain A.q c j=0 := by
  obtain ⟨a,ha⟩ := basis_rep (A.nV.trans (by norm_num [eps])) (source A.q)
  have hforce := A.forcing ha h0 hr
  let b : Coeff := oneMk (fun n => a n/(z+A.lambda n)) (by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((series_norm a).summable.mul_right 2)
    intro n
    rw [norm_div,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by linarith [A.dist_pole hz n])).2 (by linarith [A.dist_pole hz n])) (norm_nonneg _))
  let v := fun n => basisCol A.V n
  let x := synthesis v (1+‖A.V‖) (basis_bound A.V) b
  have hx : HasSum (fun n => b n • v n) x := (weighted_family (basis_bound A.V) b).hasSum
  refine ⟨delta 0-x,?_,?_⟩
  · have H := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 0).hasSum hx
    have hh : x 0=0 := by
      change HasSum (fun n => b n*v n 0) (x 0) at H
      rw [← H.tsum_eq]
      apply Eq.trans (tsum_congr (g := fun _ : ℤ => (0:ℂ)) ?_) (by simp)
      intro n
      by_cases hn : n=0
      · change a n/(z+A.lambda n)*_ = _; simp [hn,hforce.1]
      · simp [v,basis_eval A,A.zero_row hn]
    change delta 0 0-x 0=1
    simp [delta_apply,hh]
  · intro j
    let L := latticeRow A.q z j
    have hc (n : ℤ) : L (b n • v n)=(j:ℂ)*(a n*v n j) := by
      rw [map_smul]
      change (a n/(z+A.lambda n))*latticeRow A.q z j (basisCol A.V n) = _
      rw [lattice_value,A.frameConv]
      change _=(j:ℂ)*(a n*basisCol A.V n j)
      rw [basis_eval A]
      by_cases hn : n=0
      · simp [hn,hforce.1]
      by_cases hj : j=0
      · subst j
        simp only [Int.cast_zero,zero_add,zero_mul]
        refine (congrArg (fun x : ℂ => a n/(z+A.lambda n)*x) (A.atzero n)).trans ?_
        change a n/(z+A.lambda n)*A.residue n=0
        rw [div_mul_eq_mul_div, hforce.2 n,zero_div]
      have he := A.col_equation hj hn h0
      have hd : z+A.lambda n ≠ 0 := norm_ne_zero_iff.mp (by linarith [A.dist_pole hz n])
      field_simp [hd]
      linear_combination a n*he
    have H := L.hasSum hx
    simp only [hc] at H
    have G := ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j).hasSum ha).mul_left (j:ℂ)
    change HasSum (fun n => (j:ℂ)*(a n*v n j)) ((j:ℂ)*(source A.q) j) at G
    have heq := H.unique G
    have hg : (j:ℂ)*(source A.q) j=A.q j := by
      change (j:ℂ)*(A.q j/(j:ℂ))=A.q j
      by_cases hj : j=0
      · simp [hj,h0]
      · field_simp [show (j:ℂ) ≠ 0 by exact_mod_cast hj]
    rw [← lattice_value,map_sub,lattice_delta,← hg,← heq,sub_self]

end SmallData
end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter TopologicalSpace MeasureTheory OMA.S_arxiv_2409_10266
open scoped Topology ENNReal
noncomputable section

def mode (k z : ℂ) := Complex.exp (k*Complex.I*z)

theorem mode_add (k l z : ℂ) : mode (k+l) z=mode k z*mode l z := by simp [mode,add_mul,Complex.exp_add]
theorem mode_space (k z w : ℂ) : mode k (z+w)=mode k z*mode k w := by simp [mode,mul_add,Complex.exp_add]
theorem mode_period (j : ℤ) : mode j (period:ℂ)=1 := by
  unfold mode period
  push_cast
  convert! Complex.exp_int_mul_two_pi_mul_I j using 2
  ring

theorem mode_real_norm (j : ℤ) (t : ℝ) : ‖mode j t‖=1 := by
  simp [mode,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem mode_real_deriv (k : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => mode k t) (k*Complex.I*mode k t) t := by
  have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) t := Complex.ofRealCLM.hasDerivAt
  convert! (hr.const_mul (k*Complex.I)).cexp using 1; simp [mode,mul_comm]

def signal (a : Coeff) (t : ℝ) : ℂ := ∑' j : ℤ, a j*mode j t
def signalL (t : ℝ) : Coeff →L[ℂ] ℂ := synthesis (fun j => mode j t) 1 (fun j => (mode_real_norm j t).le)
theorem signal_series (a : Coeff) (t : ℝ) : Summable fun j : ℤ => a j*mode j t :=
  weighted_family (fun j => (mode_real_norm j t).le) a

theorem signal_shift (a : Coeff) (t : ℝ) (k : ℤ) :
    signal (twistShift plain a k) t = mode k t*signal a t := by
  unfold signal
  rw [← (signal_series a t).tsum_mul_left,← (Equiv.subRight k).tsum_eq (fun j : ℤ => mode k t*(a j*mode j t))]
  apply tsum_congr
  intro j
  change (1*a (j-k))*mode j t = mode k t*(a (j-k)*mode (↑(j-k:ℤ)) t)
  have he : mode k t*mode (↑(j-k:ℤ)) t=mode j t := by rw [← mode_add]; push_cast; congr 1; ring
  rw [← he]; ring

theorem signal_product (a b : Coeff) (t : ℝ) : signal (conv plain a b) t=signal a t*signal b t := by
  have H := (signalL t).map_tsum (conv_series plain a b)
  change signal (conv plain a b) t=_ at H
  rw [H]
  change _=(∑' k : ℤ, a k*mode k t)*signal b t
  rw [← (signal_series a t).tsum_mul_right]
  apply tsum_congr
  intro k
  rw [map_smul]
  change a k*signal (twistShift plain b k) t=_
  rw [signal_shift]; ring

theorem mode_integral (j : ℤ) : (∫ t in (0:ℝ)..period,mode j t) = if j=0 then (period:ℂ) else 0 := by
  by_cases hj : j=0
  · simp [hj,mode]
  · have hn : (j:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) Complex.I_ne_zero
    have hd (t : ℝ) (_ : t ∈ uIcc 0 period) := mode_real_deriv (j:ℂ) t
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((show Continuous (fun t : ℝ => (j:ℂ)*Complex.I*mode j t) by unfold mode; fun_prop).intervalIntegrable 0 period)
    rw [intervalIntegral.integral_const_mul,mode_period] at H
    simp only [Complex.ofReal_zero,mode,mul_zero,Complex.exp_zero,sub_self] at H
    simpa [hj,mode] using (mul_eq_zero.mp H).resolve_left hn

theorem extract_coeff (a : Coeff) (k : ℤ) :
    (∫ t in (0:ℝ)..period, signal a t*mode (-k) t) = (period:ℂ)*a k := by
  let f (j : ℤ) : C(ℝ,ℂ) := ⟨fun t => a j*mode ((j-k:ℤ):ℂ) t,by unfold mode; fun_prop⟩
  have hs : Summable fun j : ℤ => ‖(f j).restrict (⟨uIcc 0 period,isCompact_uIcc⟩ : Compacts ℝ)‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (series_norm a).summable
    intro j
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    change ‖a j*mode (↑(j-k:ℤ)) (t.1:ℝ)‖ ≤ _
    rw [norm_mul,mode_real_norm,mul_one]
  have he (t : ℝ) : signal a t*mode (-k) t=∑' j, f j t := by
    change (∑' j : ℤ, a j*mode j t)*mode (-k) t=_
    rw [← (signal_series a t).tsum_mul_right]
    apply tsum_congr
    intro j
    change (a j*mode j t)*mode _ t=a j*mode _ t
    rw [mul_assoc,← mode_add,Int.cast_sub]
    congr 2
  simp_rw [he]
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hs,tsum_eq_single k]
  · change (∫ t in (0:ℝ)..period,a k*mode (↑(k-k:ℤ)) t)=_
    rw [intervalIntegral.integral_const_mul,mode_integral,if_pos (sub_self _)]
    ring
  · intro j hj
    change (∫ t in (0:ℝ)..period,a j*mode (↑(j-k:ℤ)) t)=_
    rw [intervalIntegral.integral_const_mul,mode_integral,if_neg (sub_ne_zero.mpr hj),mul_zero]

def potential (z : ℂ) := ∑' j : ℤ, sample.q j*mode j z

theorem potential_real (t : ℝ) : potential t=signal sample.q t := rfl

theorem potential_periodic : Function.Periodic potential (2*(Real.pi:ℂ)) := by
  intro z
  change (∑' j : ℤ, sample.q j*mode j (z+2*(Real.pi:ℂ)))=_
  have hp : 2*(Real.pi:ℂ)=(period:ℂ) := by simp [period]
  simp only [hp,mode_space,mode_period,mul_one,potential]

theorem potential_entire : Differentiable ℂ potential := by
  intro z
  let R := ‖z‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let maj (s : Bool) (j : ℤ) := Real.exp (R*max 0 (orient s j:ℝ))*‖sample.q j‖
  have hs (s : Bool) : Summable (maj s) := weighted_summable s hR
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R]
  refine (Complex.differentiableOn_tsum_of_summable_norm ((hs true).add (hs false))
    (fun j => (show Differentiable ℂ (fun w : ℂ => sample.q j*mode j w) by unfold mode; fun_prop).differentiableOn)
    Metric.isOpen_ball ?_).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  intro j w hw
  have hb : ‖w‖ ≤ R := le_of_lt (by simpa using hw)
  have hn : ‖mode j w‖ ≤ Real.exp (R*|(j:ℝ)|) := by
    rw [mode,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.intCast_re,
      Complex.intCast_im,zero_mul,mul_zero,mul_one,add_zero,zero_sub,sub_zero]
    calc
      _ ≤ |(j:ℝ)*w.im| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul,mul_comm R]; gcongr; exact (Complex.abs_im_le_norm w).trans hb
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans ?_
  by_cases hj : 0 ≤ (j:ℝ)
  · change _ ≤ maj true j+maj false j
    rw [abs_of_nonneg hj,mul_comm]
    have ht : maj true j=Real.exp (R*(j:ℝ))*‖sample.q j‖ := by simp [maj,orient,max_eq_right hj]
    rw [ht]; exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  · change _ ≤ maj true j+maj false j
    rw [abs_of_neg (lt_of_not_ge hj),mul_comm]
    have ht : maj false j=Real.exp (R*(-(j:ℝ)))*‖sample.q j‖ := by simp [maj,orient,max_eq_right (neg_nonneg.mpr (le_of_not_ge hj))]
    rw [ht]; exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

theorem registered_fourier (j : ℤ) : fourierCoeff potential j=sample.q j := by
  change (∫ t in (0:ℝ)..period,signal sample.q t*Complex.exp (-(j:ℂ)*(t:ℂ)*Complex.I))/(2*(Real.pi:ℂ))=_
  have he (t : ℝ) : Complex.exp (-(j:ℂ)*(t:ℂ)*Complex.I)=mode (-j) t := by
    unfold mode; congr 1; ring
  simp_rw [he]
  rw [extract_coeff,div_eq_iff (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  simp [period,mul_comm]

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

def moment (r : ℕ) (a : Coeff) : Prop := Summable (fun j : ℤ => ‖(j:ℂ)‖^r*‖a j‖)

theorem moment_of_equation {q c : Coeff} {z : ℂ}
    (h : ∀ j : ℤ, (j:ℂ)*((j:ℂ)+z)*c j+conv plain q c j=0) : moment 1 c ∧ moment 2 c := by
  have h2 : moment 2 c := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _
      (((series_norm (conv plain q c)).summable.mul_left 2).add ((series_norm c).summable.mul_left (‖z‖^2)))
    intro j
    have H := congrArg norm (eq_neg_of_add_eq_zero_left (h j))
    simp only [norm_mul,norm_neg] at H
    have hx : ‖(j:ℂ)‖ ≤ ‖(j:ℂ)+z‖+‖z‖ := by simpa using norm_sub_le ((j:ℂ)+z) z
    have hsq : ‖(j:ℂ)‖^2 ≤ 2*(‖(j:ℂ)‖*‖(j:ℂ)+z‖)+‖z‖^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hx (norm_nonneg (j:ℂ)),sq_nonneg (‖(j:ℂ)‖-‖z‖)]
    change _ ≤ 2*‖conv plain q c j‖+‖z‖^2*‖c j‖
    rw [← H]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (norm_nonneg (c j))]
  refine ⟨?_,h2⟩
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ ((series_norm c).summable.add h2)
  intro j
  change _ ≤ ‖c j‖+‖(j:ℂ)‖^2*‖c j‖
  have hx : ‖(j:ℂ)‖ ≤ 1+‖(j:ℂ)‖^2 := by nlinarith [sq_nonneg (‖(j:ℂ)‖-1)]
  rw [pow_one]
  nlinarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (c j))]

def derivativeSeq (c : Coeff) (h : moment 1 c) : Coeff := oneMk (fun j => (j:ℂ)*Complex.I*c j) (by
  simpa only [moment,norm_mul,Complex.norm_I,mul_one,pow_one] using h)

theorem signal_deriv (c : Coeff) (h : moment 1 c) (t : ℝ) :
    HasDerivAt (signal c) (signal (derivativeSeq c h) t) t := by
  have dd (j : ℤ) (t : ℝ) : HasDerivAt (fun t : ℝ => c j*mode j t) (derivativeSeq c h j*mode j t) t := by
    convert! (mode_real_deriv (j:ℂ) t).const_mul (c j) using 1
    change (j:ℂ)*Complex.I*c j*mode j t=c j*((j:ℂ)*Complex.I*mode j t)
    ring
  apply hasDerivAt_tsum h dd _ (signal_series c 0) t
  intro j x
  change ‖((j:ℂ)*Complex.I*c j)*mode j x‖ ≤ _
  simp [mode_real_norm]

theorem signal_period (c : Coeff) : Function.Periodic (signal c) period := by
  intro t
  simp [signal,Complex.ofReal_add,mode_space,mode_period]

theorem high_wave (k : ℂ) (hk : 1 < (2*k).im) : Nonempty (Wave (fun t : ℝ => potential t) (k^2) (mode k period)) := by
  obtain ⟨c,hc,he⟩ := sample.fourier_vector hk prescribed.1 (fun n hn => residue_alternative (n := n) hn)
  obtain ⟨h1,h2⟩ := moment_of_equation he
  let d := derivativeSeq c h1
  have hd : moment 1 d := by
    change Summable (fun j : ℤ => ‖(j:ℂ)‖^1*‖(j:ℂ)*Complex.I*c j‖)
    simpa only [moment,norm_mul,Complex.norm_I,mul_one,one_mul,pow_one,sq,mul_assoc] using h2
  let e := derivativeSeq d hd
  have ee : e=conv plain sample.q c-(2*k*Complex.I) • d := by
    ext j
    change (j:ℂ)*Complex.I*((j:ℂ)*Complex.I*c j)=conv plain sample.q c j-2*k*Complex.I*((j:ℂ)*Complex.I*c j)
    linear_combination -(he j)+((j:ℂ)^2+2*k*j)*c j*Complex.I_sq
  have id2 t : signal e t=potential t*signal c t-(2*k*Complex.I)*signal d t := by
    change signalL t e=_
    rw [ee,map_sub,map_smul]
    change signal (conv plain sample.q c) t-_=_
    rw [signal_product]; rfl
  let U := fun t : ℝ => mode k t*signal c t
  let V := fun t : ℝ => mode k t*(k*Complex.I*signal c t+signal d t)
  have dU t : HasDerivAt U (V t) t := by
    convert! (mode_real_deriv k t).mul (signal_deriv c h1 t) using 1
    dsimp [d,U,V]; ring
  have dV (t : ℝ) : HasDerivAt V ((potential t-k^2)*U t) t := by
    have H := (mode_real_deriv k t).mul (((signal_deriv c h1 t).const_mul (k*Complex.I)).add (signal_deriv d hd t))
    convert! H using 1
    change (potential t-k^2)*(mode k t*signal c t) = _*(k*Complex.I*signal c t+signal d t)+mode k t*(k*Complex.I*signal d t+signal e t)
    rw [id2]
    linear_combination -k^2*mode k t*signal c t*Complex.I_sq
  have shiftU t : U (t+period)=mode k period*U t := by
    dsimp [U]; rw [Complex.ofReal_add,mode_space,signal_period]; ring
  refine ⟨⟨U,V,?_,dU,dV,shiftU,shift_derivative dU shiftU⟩⟩
  by_contra! hf
  have hp (t : ℝ) : signal c t=0 := (mul_eq_zero.mp (hf t)).resolve_left (Complex.exp_ne_zero _)
  have H := extract_coeff c 0
  simp [hp,hc,period,Real.pi_ne_zero] at H

def freeMode (k : ℂ) : Wave (fun _ => 0) (k^2) (mode k period) := by
  have hp t : mode k ((t+period:ℝ):ℂ)=mode k period*mode k t := by rw [Complex.ofReal_add,mode_space,mul_comm]
  refine ⟨fun t => mode k t,fun t => k*Complex.I*mode k t,⟨0,Complex.exp_ne_zero _⟩,mode_real_deriv k,?_,hp,
    shift_derivative (mode_real_deriv k) hp⟩
  intro t
  convert! (mode_real_deriv k t).const_mul (k*Complex.I) using 1
  linear_combination -k^2*mode k t*Complex.I_sq

end
end OMA.HillProof

namespace OMA.HillProof

open Set Filter OMA.S_arxiv_2409_10266
open scoped Topology
noncomputable section

theorem trace_same (e : ℂ) : traceFlow (fun t : ℝ => potential t) e=traceFlow (fun _ => 0) e := by
  let q := fun t : ℝ => potential t
  have hq : Continuous q := potential_entire.continuous.comp Complex.continuous_ofReal
  have H t : ‖q t‖ ≤ ‖sample.q‖ := by
    change ‖signalL t sample.q‖ ≤ _
    simpa [signalL] using synthesis_bound (fun j => mode j t) 1 (fun j => (mode_real_norm j t).le) sample.q
  have hz (t : ℝ) : ‖(0:ℂ)‖ ≤ (0:ℝ) := by simp
  let f := fun k : ℂ => traceFlow q (k^2)
  let g := fun k : ℂ => traceFlow (fun _ => 0) (k^2)
  have hf : Differentiable ℂ f := (trace_holo hq H).comp (differentiable_id.pow 2)
  have hg : Differentiable ℂ g := (trace_holo continuous_const hz).comp (differentiable_id.pow 2)
  have hi : {k : ℂ | (1:ℝ) < (2*k).im} ∈ 𝓝 Complex.I := by
    have ho : IsOpen {k : ℂ | (1:ℝ) < (2*k).im} := isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_const.mul continuous_id))
    apply ho.mem_nhds
    norm_num [Complex.mul_im]
  have hfa : AnalyticOnNhd ℂ f univ := fun x _ => hf.analyticAt x
  have hga : AnalyticOnNhd ℂ g univ := fun x _ => hg.analyticAt x
  have he : f = g := hfa.eq_of_eventuallyEq hga (z₀ := Complex.I) (by
    filter_upwards [hi] with k hk
    obtain ⟨w⟩ := high_wave k hk
    have h1 := mul_char_forward hq H w
    have h2 := mul_char_forward continuous_const hz (freeMode k)
    have hd : (f k-g k)*mode k period=0 := by change (traceFlow q (k^2)-traceFlow _ (k^2))*_=0; linear_combination h2-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (Complex.exp_ne_zero _)))
  obtain ⟨k,rfl⟩ := IsAlgClosed.exists_pow_nat_eq e (by decide : 0 < 2)
  exact congrFun he k

theorem sample_spectrum : floquetSpectrum potential=Complex.ofReal '' Ici (0:ℝ) := by
  rw [registered_spectrum,← free_spectrum]
  let q := fun t : ℝ => potential t
  have hq : Continuous q := potential_entire.continuous.comp Complex.continuous_ofReal
  have hp : Function.Periodic q period := by
    intro t; simpa [q,period] using potential_periodic (t:ℂ)
  have hB t : ‖q t‖ ≤ ‖sample.q‖ := by
    change ‖signalL t sample.q‖ ≤ _
    simpa [signalL] using synthesis_bound (fun j => mode j t) 1 (fun j => (mode_real_norm j t).le) sample.q
  have hz (t : ℝ) : ‖(0:ℂ)‖ ≤ (0:ℝ) := by simp
  have zp : Function.Periodic (fun _ : ℝ => (0:ℂ)) period := fun _ => rfl
  ext e
  constructor
  · rintro ⟨r,hr,⟨w⟩⟩
    have hc := mul_char_forward hq hB w
    change r^2-traceFlow (fun t : ℝ => potential t) e*r+1=0 at hc
    rw [trace_same] at hc
    exact ⟨r,hr,char_wave continuous_const hz zp hc⟩
  · rintro ⟨r,hr,⟨w⟩⟩
    have hc := mul_char_forward continuous_const hz w
    rw [← trace_same] at hc
    exact ⟨r,hr,char_wave hq hB hp hc⟩

end
end OMA.HillProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_10266.main) := by
  intro h
  rcases h OMA.HillProof.potential OMA.HillProof.potential_entire OMA.HillProof.potential_periodic
    OMA.HillProof.sample_spectrum with hp|hm
  · have H := hp 1 (by norm_num)
    rw [OMA.HillProof.registered_fourier,OMA.HillProof.prescribed.2.1] at H
    norm_num at H
  · have H := hm (-2) (by norm_num)
    rw [OMA.HillProof.registered_fourier,OMA.HillProof.prescribed.2.2] at H
    norm_num at H
