import OMAStatements.S_mo_389782
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic
open scoped unitInterval
open Complex intervalIntegral
noncomputable section
namespace OMA.S_mo_389782.Sol

abbrev X := ImmersedCirclesComponent
abbrev Pair := C(ℝ, ℂ) × C(ℝ, ℂ)
variable {n : ℤ}

def turn (n : ℤ) := 2 * Real.pi * n

structure Good (n : ℤ) (a : ℝ → ℝ) : Prop where
  cont : Continuous a
  zero : a 0 = 0
  shift : ∀ t, a (t + 1) = a t + turn n
  moves : ∃ t ∈ Set.Icc (0 : ℝ) 1, a t ≠ 0

def ray (z : Circle) (a : ℝ → ℝ) (t : ℝ) : ℂ :=
  ↑(z * Circle.exp (a t))

lemma ray_norm (z : Circle) (a : ℝ → ℝ) (t : ℝ) : ‖ray z a t‖ = 1 :=
  Circle.norm_coe _

lemma ray_ne (z : Circle) (a : ℝ → ℝ) (t : ℝ) : ray z a t ≠ 0 :=
  Circle.coe_ne_zero _

variable {a : ℝ → ℝ}

lemma Good.per (h : Good n a) (z : Circle) (t : ℝ) :
    ray z a (t + 1) = ray z a t := by
  simp [ray, h.shift, Circle.exp_add, turn, mul_comm (2 * Real.pi) (n : ℝ)]

lemma Good.varies (h : Good n a) (z : Circle) (t : ℝ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ray z a r ≠ ray z a t := by
  by_contra! e
  have he : Circle.exp ∘ (fun r : I => a r) = Circle.exp ∘ (fun _ : I => (0 : ℝ)) := by
    funext r
    have eq := (e r r.property).trans (e 0 (by simp)).symm
    rw [ray, ray, h.zero] at eq
    exact mul_left_cancel (Subtype.ext eq : z * Circle.exp (a r) = z * Circle.exp 0)
  have he' := Circle.isCoveringMap_exp.eq_of_comp_eq
    (h.cont.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ Set.Icc 0 1)))
    continuous_const he 0 h.zero
  obtain ⟨r, hr, hne⟩ := h.moves
  exact hne (congrFun he' ⟨r,hr⟩)

lemma strict_re {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) : w.re < 1 := by
  refine lt_of_le_of_ne ((re_le_norm w).trans_eq hw) ?_
  intro e
  have h := Complex.sq_norm w
  rw [hw, normSq_apply, e] at h
  exact hne (Complex.ext e (by simp only [one_im]; nlinarith))

def mean (f : ℝ → ℂ) := ∫ t in (0 : ℝ)..1, f t

lemma corrected {f : ℝ → ℂ} (hf : Continuous f) (hn : ∀ t, ‖f t‖ = 1)
    (t : ℝ) (hv : ∃ r ∈ Set.Icc (0 : ℝ) 1, f r ≠ f t) :
    0 < ((f t - mean f) / f t).re := by
  have ht : f t ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hu (r : ℝ) : ‖f r / f t‖ = 1 := by rw [norm_div, hn, hn, div_one]
  have hc : Continuous (fun r => f r / f t) := hf.div_const _
  obtain ⟨r, hr, he⟩ := hv
  have hi := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (0 : ℝ) < 1 by norm_num) (reCLM.continuous.comp hc).continuousOn
    (continuous_const (y := (1 : ℝ))).continuousOn
    (fun s _ => (re_le_norm _).trans_eq (hu s))
    ⟨r,hr,strict_re (hu r) (mt (div_eq_one_iff_eq ht).mp he)⟩
  simp only [Function.comp_apply] at hi
  rw [reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    integral_div, integral_const, sub_zero, one_smul] at hi
  rw [sub_div, div_self ht, sub_re, one_re]
  exact sub_pos.mpr hi

lemma velocity_periodic (p : Pair) (hp : ∀ t, p.1 (t + 1) = p.1 t)
    (hd : ∀ t, HasDerivAt p.1 (p.2 t) t) (t : ℝ) : p.2 (t + 1) = p.2 t := by
  have h := (hd (t + 1)).comp_add_const t 1
  simp only [hp] at h
  exact h.unique (hd t)

def Aligned (p : Pair) (z : Circle) (a : ℝ → ℝ) :=
  ∀ t, 0 < (p.2 t / ray z a t).re

lemma valid (p : Pair) (hp : ∀ t, p.1 (t + 1) = p.1 t)
    (hd : ∀ t, HasDerivAt p.1 (p.2 t) t) (z : Circle) (h : Good n a)
    (ha : Aligned p z a) : p ∈ ImmersedCircles ∧ HasTurningNumber p n := by
  refine ⟨⟨hp,hd,fun t e => ?_⟩, ?_⟩
  · have := ha t
    simp [e] at this
  let q := fun t => p.2 t / ray z a t
  have hr : Continuous (ray z a) := by have := h.cont; unfold ray; fun_prop
  have hq : Continuous q := p.2.continuous.div hr (ray_ne z a)
  have hc : Continuous (fun t => arg (q t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_arg (x := q t) (mem_slitPlane_iff.mpr (.inl (ha t)))).comp hq.continuousAt
  have hq1 : q 1 = q 0 := by
    simpa [q] using congrArg₂ (· / ·) (velocity_periodic p hp hd 0) (h.per z 0)
  obtain ⟨b,rfl⟩ := Circle.exp_surjective z
  refine ⟨fun t => arg (q t) + (b + a t), hc.add (continuous_const.add h.cont), fun t => ?_, ?_⟩
  · have eq := norm_mul_exp_arg_mul_I (q t)
    have hn : ‖q t‖ = ‖p.2 t‖ := by unfold q; rw [norm_div, ray_norm, div_one]
    rw [hn] at eq
    rw [ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, eq]
    have er : cexp (↑(b + a t) * Complex.I) = ray (Circle.exp b) a t := by
      rw [← Circle.coe_exp, Circle.exp_add]; rfl
    rw [er]
    exact (div_mul_cancel₀ _ (ray_ne _ _ _)).symm
  · have e := h.shift 0
    rw [zero_add] at e
    simp only [hq1, e]
    unfold turn
    ring

def vel (z : Circle) (a : ℝ → ℝ) (t : ℝ) := ray z a t - mean (ray z a)

lemma Good.ray_cont (h : Good n a) (z : Circle) : Continuous (ray z a) := by
  have := h.cont
  unfold ray
  fun_prop

lemma Good.vel_cont (h : Good n a) (z : Circle) : Continuous (vel z a) :=
  (h.ray_cont z).sub continuous_const

def raw (z : Circle) (h : Good n a) : Pair :=
  (⟨fun t => ∫ r in (0 : ℝ)..t, vel z a r, by
    exact continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) => vel z a) ((h.vel_cont z).comp continuous_snd) continuous_id⟩,
    ⟨_, h.vel_cont z⟩)

lemma raw_aligned (z : Circle) (h : Good n a) : Aligned (raw z h) z a :=
  fun t => corrected (h.ray_cont z) (ray_norm z a) t (h.varies z t)

def build (z : Circle) (h : Good n a) : X n := by
  refine ⟨raw z h, valid _ ?_ ?_ z h (raw_aligned z h)⟩
  · intro t
    have hc := h.vel_cont z
    have e : (∫ r in (0 : ℝ)..1, vel z a r) = 0 := by
      unfold vel
      rw [integral_sub ((h.ray_cont z).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), integral_const, sub_zero, one_smul]
      exact sub_self _
    change (∫ r in (0 : ℝ)..t + 1, vel z a r) = ∫ r in (0 : ℝ)..t, vel z a r
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 (t+1)), e, zero_add]
    simpa [vel, h.per z] using (integral_comp_add_right (a := 0) (b := t) (vel z a) 1).symm
  · intro t
    have hc := h.vel_cont z
    exact integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

variable {Y : Type} [TopologicalSpace Y]

lemma cont_family {F : Y → X n}
    (h₁ : Continuous (fun p : Y × ℝ => (F p.1).val.1 p.2))
    (h₂ : Continuous (fun p : Y × ℝ => (F p.1).val.2 p.2)) : Continuous F :=
  Continuous.subtype_mk ((ContinuousMap.curry ⟨_,h₁⟩).continuous.prodMk
    (ContinuousMap.curry ⟨_,h₂⟩).continuous) _

lemma cont_build {z : Y → Circle} {A : Y → ℝ → ℝ} (h : ∀ y, Good n (A y))
    (hz : Continuous z) (ha : Continuous (fun p : Y × ℝ => A p.1 p.2)) :
    Continuous (fun y => build (z y) (h y)) := by
  have hr : Continuous (fun p : Y × ℝ => ray (z p.1) (A p.1) p.2) := by
    exact continuous_subtype_val.comp
      ((hz.comp continuous_fst).mul (Circle.exp.continuous.comp ha))
  have hm : Continuous (fun y => mean (ray (z y) (A y))) :=
    continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y => ray (z y) (A y)) hr 0 1
  have hv : Continuous (fun p : Y × ℝ => vel (z p.1) (A p.1) p.2) :=
    hr.sub (hm.comp continuous_fst)
  exact cont_family (continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : Y × ℝ => vel (z p.1) (A p.1))
    (hv.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd) hv

def unitVec (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / ↑‖w‖, by
    change dist (w / (↑‖w‖ : ℂ)) 0 = 1
    rw [dist_zero_right]
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw)]⟩

lemma cont_unit {f : Y → ℂ} (h : ∀ y, f y ≠ 0) (hf : Continuous f) :
    Continuous (fun y => unitVec (f y) (h y)) :=
  (hf.div (Complex.continuous_ofReal.comp hf.norm) (fun y => ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h y)))).subtype_mk _

def tangent (x : X n) (t : ℝ) := unitVec (x.val.2 t) (x.property.1.2.2 t)

lemma tangent_cont : Continuous (fun p : X n × ℝ => tangent p.1 p.2) := by
  apply cont_unit
  fun_prop

def base (n : ℤ) : C(X n, Circle) :=
  ⟨fun x => tangent x 0, tangent_cont.comp (continuous_id.prodMk continuous_const)⟩

lemma tangent_eq (x : X n) (t : ℝ) :
    x.val.2 t = (↑‖x.val.2 t‖ : ℂ) * ↑(tangent x t) :=
  (mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (x.property.1.2.2 t)))).symm

def sweep (n : ℤ) : C(I × (X n × ℝ), Circle) :=
  ⟨fun p => tangent p.2.1 (p.1.val * p.2.2) / tangent p.2.1 0, by
    exact (tangent_cont.comp (continuous_snd.fst.prodMk
      (continuous_fst.subtype_val.mul continuous_snd.snd))).div'
      ((base n).continuous.comp continuous_snd.fst)⟩

lemma sweep_zero (p : X n × ℝ) :
    sweep n (0,p) = Circle.exp ((0 : C(X n × ℝ, ℝ)) p) := by
  change tangent p.1 ((0 : ℝ) * p.2) / tangent p.1 0 = Circle.exp 0
  simp

def liftSweep (n : ℤ) := Circle.isCoveringMap_exp.liftHomotopy (sweep n) 0 sweep_zero

def angle (x : X n) (t : ℝ) : ℝ := liftSweep n (1,x,t)

lemma angle_cont : Continuous (fun p : X n × ℝ => angle p.1 p.2) :=
  (liftSweep n).continuous.comp (continuous_const.prodMk continuous_id)

lemma angle_spec (x : X n) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, Circle.exp (b t) = tangent x t) ∧
      b 1 - b 0 = turn n ∧ ∀ t, angle x t = b t - b 0 := by
  obtain ⟨b, hb, e, d⟩ := x.property.2
  have he (t : ℝ) : Circle.exp (b t) = tangent x t := by
    apply Subtype.ext
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (x.property.1.2.2 t)))
    rw [Circle.coe_exp, ← e, ← tangent_eq]
  refine ⟨b,hb,he,d,fun t => ?_⟩
  let f := fun s : I => liftSweep n (s,x,t)
  let g := fun s : I => b (s.val * t) - b 0
  have ee : Circle.exp ∘ f = Circle.exp ∘ g := by
    funext s
    change Circle.exp (liftSweep n (s,x,t)) = Circle.exp (b (s.val * t) - b 0)
    rw [Circle.exp_sub, he, he]
    exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (sweep n) 0 sweep_zero) (s,x,t)
  have e0 : f 0 = g 0 := by
    have e' := Circle.isCoveringMap_exp.liftHomotopy_zero (sweep n) 0 sweep_zero (x,t)
    change f 0 = 0 at e'
    simp [e',g]
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq
    (show Continuous f by unfold f; fun_prop) (show Continuous g by unfold g; fun_prop) ee 0 e0
  simpa [f,g,angle] using congrFun eq 1

lemma ray_angle (x : X n) (t : ℝ) : ray (base n x) (angle x) t = ↑(tangent x t) := by
  obtain ⟨b,_,he,_,ha⟩ := angle_spec x
  unfold ray
  rw [ha, Circle.exp_sub, he, he]
  change ((tangent x 0 * (tangent x t / tangent x 0) : Circle) : ℂ) = _
  rw [mul_div_cancel]

lemma angle_aligned (x : X n) : Aligned x.val (base n x) (angle x) := by
  intro t
  rw [ray_angle, div_eq_iff (Circle.coe_ne_zero _) |>.mpr (tangent_eq x t), ofReal_re]
  exact norm_pos_iff.mpr (x.property.1.2.2 t)

lemma angle_good (x : X n) : Good n (angle x) := by
  obtain ⟨b,hb,he,d,ha⟩ := angle_spec x
  have hper (t : ℝ) : tangent x (t+1) = tangent x t := by
    apply Subtype.ext
    change x.val.2 (t+1) / ↑‖x.val.2 (t+1)‖ = x.val.2 t / ↑‖x.val.2 t‖
    rw [velocity_periodic x.val x.property.1.1 x.property.1.2.1]
  refine ⟨by rw [funext ha]; exact hb.sub continuous_const, by simp [ha], ?_, ?_⟩
  · have eq : Circle.exp ∘ (fun t => b (t+1) - b 1) = Circle.exp ∘ (fun t => b t - b 0) := by
      funext t
      simp only [Function.comp_apply, Circle.exp_sub, he, hper]
      rw [show tangent x 1 = tangent x 0 by simpa using hper 0]
    have eq' := Circle.isCoveringMap_exp.eq_of_comp_eq (show Continuous (fun t => b (t+1) - b 1) by fun_prop) (show Continuous (fun t => b t - b 0) by fun_prop) eq 0 (by simp)
    intro t
    rw [ha, ha, ← d]
    have et := congrFun eq' t
    linarith
  · by_contra! h
    let f := fun t => x.val.2 t / (base n x : ℂ)
    have hc : Continuous f := x.val.2.continuous.div_const _
    have hi := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => x.property.1.2.1 t) (x.val.2.continuous.intervalIntegrable _ _)
    have e1 := x.property.1.1 0
    rw [zero_add] at e1
    rw [e1, sub_self] at hi
    have pos : 0 < ∫ t in (0 : ℝ)..1, reCLM (f t) := by
      apply intervalIntegral_pos_of_pos_on ((reCLM.continuous.comp hc).intervalIntegrable _ _)
      · intro t ht
        have hp := angle_aligned x t
        simpa [ray, h t (Set.Ioo_subset_Icc_self ht), f] using hp
      · norm_num
    rw [reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)] at pos
    unfold f at pos
    rw [integral_div, hi, zero_div, map_zero] at pos
    exact lt_irrefl _ pos

def wave (t : ℝ) := Real.sin (t * (2 * Real.pi))

lemma wave_cont : Continuous wave := by unfold wave; fun_prop

lemma wave_per (t : ℝ) : wave (t + 1) = wave t := by
  simp [wave, add_mul, Real.sin_add_two_pi]

lemma wave_zero : wave 0 = 0 := by simp [wave]

def move (s : I) (t : ℝ) := t + s.val * wave t / 4

lemma move_zero (s : I) : move s 0 = 0 := by simp [move, wave_zero]

lemma move_shift (s : I) (t : ℝ) : move s (t+1) = move s t + 1 := by
  unfold move
  rw [wave_per]
  ring

lemma Good.moved (h : Good n a) (s : I) : Good n (fun t => a (move s t)) := by
  have hc : Continuous (move s) := by unfold move wave; fun_prop
  refine ⟨h.cont.comp hc, by rw [move_zero,h.zero], fun t => ?_, ?_⟩
  · rw [move_shift, h.shift]
  · obtain ⟨r, hr, he⟩ := h.moves
    have e1 : move s 1 = 1 := by simpa [move_zero] using move_shift s 0
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hc.continuousOn (show r ∈ Set.Icc (move s 0) (move s 1) by rwa [move_zero, e1])
    exact ⟨t,ht,by rwa [et]⟩

def model (n : ℤ) (t : ℝ) := turn n * move 1 t + wave t

def deform (n : ℤ) (a : ℝ → ℝ) (s : I) (t : ℝ) :=
  (1 - s.val) * a (move 1 t) + s.val * model n t

lemma collision : move 1 (1/4) = move 1 (3/4) ∧ wave (1/4) = 1 ∧ wave (3/4) = -1 := by
  have h₁ : wave (1/4) = 1 := by
    unfold wave
    rw [show (1:ℝ)/4 * (2 * Real.pi) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h₂ : wave (3/4) = -1 := by
    unfold wave
    rw [show (3:ℝ)/4 * (2 * Real.pi) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  exact ⟨by norm_num [move,h₁,h₂],h₁,h₂⟩

lemma deform_moves (n : ℤ) (a : ℝ → ℝ) (s : I) (hs : s.val ≠ 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, deform n a s t ≠ 0 := by
  by_contra! h
  have h₁ := h (1/4) (by norm_num)
  have h₂ := h (3/4) (by norm_num)
  obtain ⟨e,u,v⟩ := collision
  unfold deform model at h₁ h₂
  rw [e,u] at h₁
  rw [v] at h₂
  exact hs (by linarith)

lemma model_good (n : ℤ) : Good n (model n) := by
  refine ⟨by unfold model move wave; fun_prop, by simp [model,move_zero,wave_zero], ?_, ?_⟩
  · intro t
    unfold model
    rw [move_shift,wave_per]
    ring
  · simpa [deform] using deform_moves n (fun _ => 0) 1 (by simp)

lemma Good.deformed (h : Good n a) (s : I) : Good n (deform n a s) := by
  have hm := model_good n
  have hc := (h.moved 1).cont
  have hd := hm.cont
  refine ⟨(continuous_const.mul hc).add (continuous_const.mul hd), ?_, ?_, ?_⟩
  · simp [deform,move_zero,h.zero,hm.zero]
  · intro t
    unfold deform
    rw [move_shift,h.shift,hm.shift]
    ring
  · by_cases e : s.val = 0
    · simpa [deform,e] using (h.moved 1).moves
    exact deform_moves n a s e

def mix (s : I) (v w : ℂ) := (↑(1 - s.val) : ℂ) * v + ↑s.val * w

lemma mix_pos (s : I) {v w u : ℂ} (hv : 0 < (v / u).re) (hw : 0 < (w / u).re) :
    0 < (mix s v w / u).re := by
  unfold mix
  rw [add_div, mul_div_assoc, mul_div_assoc, add_re]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rcases s.property.1.eq_or_lt with he|he
  · simpa [← he] using hv
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.property.2) hv.le)
      (mul_pos he hw)

def blend (s : I) (x y : Pair) : Pair :=
  (↑(1 - s.val) : ℂ) • x + (↑s.val : ℂ) • y

lemma blend_valid (s : I) (x y : X n) (z : Circle) (h : Good n a)
    (hx : Aligned x.val z a) (hy : Aligned y.val z a) :
    blend s x.val y.val ∈ ImmersedCircles ∧ HasTurningNumber (blend s x.val y.val) n := by
  refine valid _ ?_ ?_ z h (fun t => mix_pos s (hx t) (hy t))
  · intro t
    change mix s (x.val.1 (t+1)) (y.val.1 (t+1)) = mix s (x.val.1 t) (y.val.1 t)
    rw [x.property.1.1,y.property.1.1]
  · intro t
    exact ((x.property.1.2.1 t).const_mul (↑(1 - s.val) : ℂ)).add
      ((y.property.1.2.1 t).const_mul (↑s.val : ℂ))

def first (n : ℤ) : C(X n, X n) :=
  ⟨fun x => build (base n x) (angle_good x),
    cont_build (A := angle) angle_good (base n).continuous angle_cont⟩

lemma hom_first (n : ℤ) : (ContinuousMap.id (X n)).Homotopic (first n) := by
  let F : I × X n → X n := fun p =>
    ⟨_, blend_valid p.1 p.2 (first n p.2) (base n p.2) (angle_good p.2)
      (angle_aligned p.2) (raw_aligned _ (angle_good p.2))⟩
  have hc : Continuous F := by
    apply Continuous.subtype_mk
    exact (Continuous.smul (by fun_prop : Continuous (fun p : I × X n => (↑(1 - p.1.val) : ℂ)))
      continuous_snd.subtype_val).add (Continuous.smul
        (by fun_prop : Continuous (fun p : I × X n => (↑p.1.val : ℂ)))
        ((first n).continuous.comp continuous_snd).subtype_val)
  refine ⟨⟨⟨F,hc⟩,fun x => Subtype.ext ?_,fun x => Subtype.ext ?_⟩⟩
  · change blend 0 x.val (first n x).val = x.val
    apply Prod.ext <;> apply ContinuousMap.ext <;> intro t <;> simp [blend]
  · change blend 1 x.val (first n x).val = (first n x).val
    apply Prod.ext <;> apply ContinuousMap.ext <;> intro t <;> simp [blend]

def inverse (n : ℤ) : C(Circle, X n) :=
  ⟨fun z => build z (model_good n), cont_build (A := fun _ => model n)
    (fun _ => model_good n) continuous_id ((model_good n).cont.comp continuous_snd)⟩

lemma angle_eval {x : Y → X n} {u : Y → ℝ} (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun p => angle (x p) (u p)) := by
  change Continuous ((fun q : X n × ℝ => angle q.1 q.2) ∘ (fun p => (x p, u p)))
  exact Continuous.comp (angle_cont (n := n)) (hx.prodMk hu)

lemma hom_left (n : ℤ) :
    ((inverse n).comp (base n)).Homotopic (ContinuousMap.id (X n)) := by
  let G : I × X n → X n := fun p => build (base n p.2) ((angle_good p.2).moved p.1)
  have hc : Continuous G := by
    refine cont_build (Y := I × X n) (n := n) (z := fun p => base n p.2) (A := fun p t => angle p.2 (move p.1 t))
      (fun p => (angle_good p.2).moved p.1) ((base n).continuous.comp continuous_snd) ?_
    exact angle_eval (Y := (I × X n) × ℝ) (x := fun p => p.1.2) continuous_fst.snd
      (show Continuous (fun p : (I × X n) × ℝ => move p.1.1 p.2) by unfold move wave; fun_prop)
  let mid : C(X n, X n) := ⟨fun x => G (1,x), hc.comp (continuous_const.prodMk continuous_id)⟩
  have h₁ : (first n).Homotopic mid := by
    refine ⟨⟨⟨G,hc⟩,fun x => ?_,fun _ => rfl⟩⟩
    change build (base n x) ((angle_good x).moved 0) = build (base n x) (angle_good x)
    congr 1
    funext t
    simp [move]
  let H : I × X n → X n := fun p => build (base n p.2) ((angle_good p.2).deformed p.1)
  have hd : Continuous H := by
    refine cont_build (Y := I × X n) (n := n) (z := fun p => base n p.2) (A := fun p => deform n (angle p.2) p.1)
      (fun p => (angle_good p.2).deformed p.1) ((base n).continuous.comp continuous_snd) ?_
    have hm : Continuous (fun p : (I × X n) × ℝ => angle p.1.2 (move 1 p.2)) :=
      angle_eval (Y := (I × X n) × ℝ) (x := fun p => p.1.2) continuous_fst.snd
        (show Continuous (fun p : (I × X n) × ℝ => move 1 p.2) by unfold move wave; fun_prop)
    have ht := (model_good n).cont
    unfold deform
    exact ((continuous_const.sub continuous_fst.fst.subtype_val).mul hm).add
      (continuous_fst.fst.subtype_val.mul (ht.comp continuous_snd))
  have h₂ : mid.Homotopic ((inverse n).comp (base n)) := by
    refine ⟨⟨⟨H,hd⟩,fun x => ?_,fun x => ?_⟩⟩
    · change build (base n x) ((angle_good x).deformed 0) =
        build (base n x) ((angle_good x).moved 1)
      congr 1
      funext t
      simp [deform]
    · change build (base n x) ((angle_good x).deformed 1) =
        build (base n x) (model_good n)
      congr 1
      funext t
      simp [deform]
  exact ((hom_first n).trans (h₁.trans h₂)).symm

lemma hom_right (n : ℤ) :
    ((base n).comp (inverse n)).Homotopic (ContinuousMap.id Circle) := by
  let V := fun p : I × Circle => mix p.1 ((inverse n p.2).val.2 0) p.2
  have hv : ∀ p, V p ≠ 0 := by
    rintro ⟨s,z⟩
    have e : 0 < (((inverse n z).val.2 0) / (z : ℂ)).re := by
      have h := raw_aligned z (model_good n) 0
      rw [show ray z (model n) 0 = (z : ℂ) by simp [ray,(model_good n).zero]] at h
      exact h
    have h := mix_pos s e (w := (z : ℂ)) (by rw [div_self (Circle.coe_ne_zero z)]; simp)
    intro he
    change mix s ((inverse n z).val.2 0) z = 0 at he
    simp [he] at h
  have hc : Continuous V := by
    have hi : Continuous (fun p : I × Circle => (inverse n p.2).val.2 0) :=
      (((inverse n).continuous.comp continuous_snd).subtype_val.snd).eval continuous_const
    unfold V mix
    fun_prop
  refine ⟨⟨⟨_,cont_unit hv hc⟩,fun z => Subtype.ext ?_,fun z => Subtype.ext ?_⟩⟩
  · change V (0,z) / ↑‖V (0,z)‖ = (inverse n z).val.2 0 / ↑‖(inverse n z).val.2 0‖
    simp [V,mix]
  · change V (1,z) / ↑‖V (1,z)‖ = (z : ℂ)
    simp [V,mix,Circle.norm_coe]

end OMA.S_mo_389782.Sol

open OMA.S_mo_389782.Sol

theorem OMA.solution : type_of% @OMA.S_mo_389782.main := by
  intro n
  exact ⟨⟨base n, OMA.S_mo_389782.Sol.inverse n, hom_left n, hom_right n⟩⟩
