import OMAStatements.S_mo_214502
import Mathlib

open Real MeasureTheory

namespace OMA_Helpers
open OMA.S_mo_214502

lemma part1 (lam : ℝ) (h : 0 ≤ lam) :
    waveMode lam 0 = 0 ∧ deriv (waveMode lam) 0 = 1 ∧
      (∀ t : ℝ, deriv (deriv (waveMode lam)) t + lam * waveMode lam t = 0) ∧
      (∀ t : ℝ, |waveMode lam t| ≤ |t|) := by
  rcases h.eq_or_lt with h | h
  · subst h
    have e : waveMode 0 = fun t => t := by funext t; simp [waveMode]
    rw [e]; simp
  · have hw : 0 < √lam := Real.sqrt_pos.2 h
    have hs : √lam * √lam = lam := Real.mul_self_sqrt h.le
    have e : waveMode lam = fun t => Real.sin (t * √lam) / √lam := by
      funext t; simp [waveMode, h.ne']
    have d1 : deriv (waveMode lam) = fun t => Real.cos (t * √lam) := by
      funext t
      rw [e]
      have := (((hasDerivAt_id t).mul_const (√lam)).sin).div_const (√lam)
      refine this.deriv.trans ?_
      simp only [id]
      field_simp
    have d2 : ∀ t, deriv (deriv (waveMode lam)) t = -Real.sin (t * √lam) * √lam := by
      intro t
      rw [d1]
      have := ((hasDerivAt_id t).mul_const (√lam)).cos
      refine this.deriv.trans ?_
      simp only [id]
      ring
    refine ⟨by simp [e], by simp [d1], fun t => ?_, fun t => ?_⟩
    · rw [d2, e]
      simp only
      rw [← hs]
      simp only [Real.sqrt_mul_self hw.le]
      field_simp
      ring
    · rw [e]
      simp only
      rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
      have := Real.abs_sin_le_abs (x := t * √lam)
      rwa [abs_mul, abs_of_pos hw] at this

lemma ftc {f : ℝ → ℝ} (hf : Continuous f) (c x : ℝ) :
    HasDerivAt (fun x => ∫ y in c..x, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma dal_eq {f : ℝ → ℝ} (hf : Continuous f) (t x : ℝ) :
    dalembert f t x = (1/2) * ((∫ y in (0:ℝ)..(x+t), f y) - ∫ y in (0:ℝ)..(x-t), f y) := by
  rw [dalembert, intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma dal_t {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    deriv (fun s => dalembert f s x) = fun t => (1/2) * (f (x+t) + f (x-t)) := by
  funext t
  simp only [dal_eq hf]
  have h1 := (ftc hf 0 (x+t)).comp t ((hasDerivAt_id t).const_add x)
  have h2 := (ftc hf 0 (x-t)).comp t ((hasDerivAt_id t).const_sub x)
  refine ((h1.sub h2).const_mul (1/2)).deriv.trans ?_
  ring

lemma dal_x {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    deriv (fun x => dalembert f t x) = fun x => (1/2) * (f (x+t) - f (x-t)) := by
  funext x
  simp only [dal_eq hf]
  have h1 := (ftc hf 0 (x+t)).comp x ((hasDerivAt_id x).add_const t)
  have h2 := (ftc hf 0 (x-t)).comp x ((hasDerivAt_id x).sub_const t)
  refine ((h1.sub h2).const_mul (1/2)).deriv.trans ?_
  ring

lemma part2 (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∀ x : ℝ, dalembert f 0 x = 0) ∧
      (∀ x : ℝ, deriv (fun s => dalembert f s x) 0 = f x) ∧
      (∀ t x : ℝ,
        deriv (fun s => deriv (fun r => dalembert f r x) s) t =
        deriv (fun z => deriv (fun w => dalembert f t w) z) x) := by
  have hc := hf.continuous
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by norm_num) x).hasDerivAt
  refine ⟨fun x => by simp [dalembert], fun x => ?_, fun t x => ?_⟩
  · rw [dal_t hc]; simp; ring
  · rw [dal_t hc, dal_x hc]
    have h1 := (hd (x+t)).comp t ((hasDerivAt_id t).const_add x)
    have h2 := (hd (x-t)).comp t ((hasDerivAt_id t).const_sub x)
    have h3 := (hd (x+t)).comp x ((hasDerivAt_id x).add_const t)
    have h4 := (hd (x-t)).comp x ((hasDerivAt_id x).sub_const t)
    refine ((h1.add h2).const_mul (1/2)).deriv.trans
      (Eq.trans ?_ ((h3.sub h4).const_mul (1/2)).deriv.symm)
    ring

lemma odd_int {f : ℝ → ℝ} (ho : ∀ x : ℝ, f (-x) = -f x) (a : ℝ) :
    ∫ y in (-a)..a, f y = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  simp only [ho, intervalIntegral.integral_neg, neg_neg] at h
  linarith

section wave
variable {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
include hu

lemma du (p : ℝ × ℝ) : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) p) p :=
  (hu.differentiable (by norm_num) p).hasFDerivAt

lemma ddu (p : ℝ × ℝ) : HasFDerivAt (fderiv ℝ (Function.uncurry u))
    (fderiv ℝ (fderiv ℝ (Function.uncurry u)) p) p :=
  (((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p).hasFDerivAt

lemma dt (t x : ℝ) : HasDerivAt (fun s => u s x) (fderiv ℝ (Function.uncurry u) (t,x) (1,0)) t :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t (du hu (t,x))
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

lemma dx (t x : ℝ) : HasDerivAt (fun z => u t z) (fderiv ℝ (Function.uncurry u) (t,x) (0,1)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) x (du hu (t,x))
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- derivative of a component of the gradient along a line -/
lemma dline (v w : ℝ × ℝ) (q : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (Function.uncurry u) (q + s • w) v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q + s • w) w v) s := by
  have hl : HasDerivAt (fun s : ℝ => q + s • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add q
  have h := (ddu hu (q + s • w)).comp_hasDerivAt s hl
  simpa using h.clm_apply (hasDerivAt_const s v)

variable (hw : ∀ t x : ℝ,
        deriv (fun s => deriv (fun r => u r x) s) t =
        deriv (fun z => deriv (fun w => u t w) z) x)
include hw

lemma wave2 (p : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1,0) (1,0) =
    fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (0,1) (0,1) := by
  obtain ⟨t, x⟩ := p
  have h := hw t x
  simp only [fun a b => (dt hu a b).deriv, fun a b => (dx hu a b).deriv] at h
  have h1 := dline hu (1,0) (1,0) (0,x) t
  have h2 := dline hu (0,1) (0,1) (t,0) x
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
    at h1 h2
  rw [h1.deriv, h2.deriv] at h
  exact h

omit hw in
lemma symm2 (p v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (Function.uncurry u)) p v w =
    fderiv ℝ (fderiv ℝ (Function.uncurry u)) p w v :=
  (hu.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- Riemann invariants are constant along characteristics. -/
lemma char (e : ℝ) (he : e * e = 1) (t x : ℝ) :
    fderiv ℝ (Function.uncurry u) (t, x + e * t) (1, -e) =
    fderiv ℝ (Function.uncurry u) (0, x) (1, -e) := by
  have hd : ∀ s, HasDerivAt
      (fun s : ℝ => fderiv ℝ (Function.uncurry u) ((0,x) + s • (1,e)) (1,-e)) 0 s := by
    intro s
    have h := dline hu (1,-e) (1,e) (0,x) s
    convert h using 1
    generalize ((0:ℝ),x) + s • ((1:ℝ),e) = p
    have e1 : ((1:ℝ),e) = (1,0) + e • ((0:ℝ),(1:ℝ)) := by simp
    have e2 : ((1:ℝ),-e) = (1,0) - e • ((0:ℝ),(1:ℝ)) := by simp
    rw [e1, e2]
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [wave2 hu hw p, symm2 hu p (0,1) (1,0)]
    linear_combination (fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (0,1) (0,1)) * he
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [mul_comm] using this

lemma inv1 (t x : ℝ) : deriv (fun s => u s x) t - deriv (fun z => u t z) x =
    fderiv ℝ (Function.uncurry u) (0, x - t) (1, -1) := by
  have h := char hu hw 1 (by norm_num) t (x - t)
  rw [show x - t + 1 * t = x by ring] at h
  rw [← h, (dt hu t x).deriv, (dx hu t x).deriv, ← map_sub]
  simp

lemma inv2 (t x : ℝ) : deriv (fun s => u s x) t + deriv (fun z => u t z) x =
    fderiv ℝ (Function.uncurry u) (0, x + t) (1, 1) := by
  have h := char hu hw (-1) (by norm_num) t (x + t)
  rw [show x + t + -1 * t = x by ring, neg_neg] at h
  rw [← h, (dt hu t x).deriv, (dx hu t x).deriv, ← map_add]
  simp

lemma energy (x0 T t : ℝ) : HasDerivAt (coneEnergy u x0 T)
        (-(1 / 2 : ℝ) *
          ((deriv (fun s => u s (x0 + (T - t))) t -
              deriv (fun z => u t z) (x0 + (T - t))) ^ 2 +
           (deriv (fun s => u s (x0 - (T - t))) t +
              deriv (fun z => u t z) (x0 - (T - t))) ^ 2)) t := by
  have hc : Continuous (fderiv ℝ (Function.uncurry u)) := hu.continuous_fderiv (by norm_num)
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun y => (fderiv ℝ (Function.uncurry u) (0, y) (1, -1))^2 :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun y => (fderiv ℝ (Function.uncurry u) (0, y) (1, 1))^2 :=
    ⟨_, rfl⟩
  have cP : Continuous P := by rw [hP]; fun_prop
  have cQ : Continuous Q := by rw [hQ]; fun_prop
  have hE : coneEnergy u x0 T = fun t => (1/4) * ((∫ y in (x0-T)..(x0+T-2*t), P y) -
      ∫ y in (x0+T)..(x0-T+2*t), Q y) := by
    funext t
    have h1 : ∀ y, (deriv (fun s => u s y) t) ^ 2 + (deriv (fun z => u t z) y) ^ 2 =
        (1/2) * (P (y - t) + Q (y + t)) := by
      intro y
      simp only [hP, hQ, ← inv1 hu hw, ← inv2 hu hw]
      ring
    have c1 : Continuous fun y => P (y - t) := by fun_prop
    have c2 : Continuous fun y => Q (y + t) := by fun_prop
    simp only [coneEnergy, h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right P, intervalIntegral.integral_comp_add_right Q,
      intervalIntegral.integral_symm (x0 - T + 2*t) (x0+T)]
    rw [show x0 - (T - t) - t = x0 - T by ring, show x0 + (T - t) - t = x0 + T - 2*t by ring,
      show x0 - (T - t) + t = x0 - T + 2*t by ring, show x0 + (T - t) + t = x0 + T by ring]
    ring
  rw [hE, inv1 hu hw, inv2 hu hw]
  have h1 := (ftc cP (x0-T) (x0+T-2*t)).comp t (((hasDerivAt_id t).const_mul 2).const_sub (x0+T))
  have h2 := (ftc cQ (x0+T) (x0-T+2*t)).comp t (((hasDerivAt_id t).const_mul 2).const_add (x0-T))
  refine ((h1.sub h2).const_mul (1/4)).congr_deriv ?_
  rw [show x0 + (T - t) - t = x0 + T - 2*t by ring, show x0 - (T - t) + t = x0 - T + 2*t by ring]
  simp only [hP, hQ]
  ring

lemma uniq (x0 T : ℝ) (hT : 0 < T)
    (h0 : ∀ y ∈ Set.Icc (x0 - T) (x0 + T), u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0) :
    u T x0 = 0 := by
  have hz : ∀ y ∈ Set.Ioo (x0 - T) (x0 + T), deriv (fun s => u s y) 0 = 0 ∧
      deriv (fun z => u 0 z) y = 0 := by
    intro y hy
    refine ⟨(h0 y (Set.Ioo_subset_Icc_self hy)).2, ?_⟩
    have : (fun z => u 0 z) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact (h0 z (Set.Ioo_subset_Icc_self hz)).1
    rw [this.deriv_eq]; simp
  have hd : ∀ t ∈ Set.Ico 0 T, deriv (fun s => u s x0) t = 0 := by
    rintro t ⟨ht, ht'⟩
    have a := inv1 hu hw t x0
    have b := inv2 hu hw t x0
    have a' := inv1 hu hw 0 (x0 - t)
    have b' := inv2 hu hw 0 (x0 + t)
    have za := hz (x0 - t) ⟨by linarith, by linarith⟩
    have zb := hz (x0 + t) ⟨by linarith, by linarith⟩
    rw [za.1, za.2, sub_zero (x0 - t)] at a'
    rw [zb.1, zb.2, add_zero (x0 + t)] at b'
    linarith
  have hh := constant_of_has_deriv_right_zero (f := fun s => u s x0) (a := 0) (b := T)
    (fun s _ => (dt hu s x0).continuousAt.continuousWithinAt)
    (fun s hs => by
      have := (dt hu s x0).hasDerivWithinAt (s := Set.Ici s)
      rwa [← (dt hu s x0).deriv, hd s hs] at this) T ⟨hT.le, le_rfl⟩
  exact hh.trans (h0 x0 ⟨by linarith, by linarith⟩).1

end wave
end OMA_Helpers

open OMA_Helpers OMA.S_mo_214502 in
theorem OMA.solution : type_of% @OMA.S_mo_214502.main := by
  refine ⟨part1, ?_, part2, ?_, ?_, ?_⟩
  · intro t x y ht h
    have : |x - y| ≤ t := by
      by_contra hc
      exact h (by simp [riesz1D, hc])
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  · intro t x y ht hx hy
    refine ⟨by simp [rieszHalf1D, riesz1D, abs_of_nonneg hy], fun h => ?_⟩
    have : |x - y| ≤ t := by
      by_contra hc
      have h2 : ¬ (x + y ≤ t) := fun h3 => hc (abs_le.2 ⟨by linarith, by linarith⟩)
      exact h (by simp [rieszHalf1D, riesz1D, hc, h2])
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  · intro f hf _ ho
    refine ⟨fun t => ?_, (part2 f hf).1, (part2 f hf).2.1, fun t x => ⟨rfl, fun _ _ => ?_⟩⟩
    · simp [dalembert, odd_int ho]
    · rcases le_total 0 (x - t) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        have hc := hf.continuous
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := -(x - t))
          (hc.intervalIntegrable (x - t) _) (hc.intervalIntegrable _ (x + t))]
        have := odd_int ho (-(x - t))
        rw [neg_neg] at this
        rw [this, zero_add]
  · intro u x0 T hT hu hw
    exact ⟨fun t _ => energy hu hw x0 T t, uniq hu hw x0 T hT⟩
