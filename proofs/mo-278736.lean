/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit deef59c4b1db32971fcfeee71a4951aa2118c784).
Proof from @apullin (PR #215921, commit d9656a2d9a91a1ce1952afb1c0453a3c443fbcf9).
Source: https://github.com/apullin/open-math-agents/blob/d9656a2d9a91a1ce1952afb1c0453a3c443fbcf9/proofs/mo-278736.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_278736

-- Problem: Square lying on moving chord of a simple closed curve
-- Upstream: formal-conjectures statements/mo-278736.lean (OMA.S_mo_278736.main)
-- Credit: @apullin

open Complex
open scoped unitInterval

namespace MovingSquare

private abbrev T := unitInterval

private instance : ContractibleSpace T :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

private instance : LocallyPathConnectedSpace T :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace


private theorem log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p : X) (f : X → ℂ) (hc : Continuous f)
    (hn : ∀ x, f x ≠ 0) (z : ℂ) (hz : exp z = f p) :
    ∃! g : C(X, ℂ), g p = z ∧ ∀ x, exp (g x) = f x := by
  simpa [funext_iff, Function.comp_apply] using
    (isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hc⟩ hz (by simpa using hn))

private theorem log_exists {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p : X) {f : X → ℂ} (hc : Continuous f)
    (hn : ∀ x, f x ≠ 0) : ∃ g : C(X, ℂ), ∀ x, exp (g x) = f x := by
  obtain ⟨g, hg, _⟩ := log_lift p f hc hn _ (exp_log (hn p))
  exact ⟨g, hg.2⟩

private theorem logs_diff {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (p q : X) (g h : C(X, ℂ))
    (he : ∀ x, exp (g x) = exp (h x)) : g q - g p = h q - h p := by
  let h' : C(X, ℂ) := ⟨fun x => h x + (g p - h p), by fun_prop⟩
  have hhp : h' p = g p := by change h p + (g p - h p) = g p; ring
  have hhe : ∀ x, exp (h' x) = exp (g x) := by
    intro x
    change exp (h x + (g p - h p)) = _
    rw [exp_add, exp_sub, he p, div_self (exp_ne_zero _), mul_one, he x]
  obtain ⟨_, _, hu⟩ := log_lift p (fun x => exp (g x)) (by fun_prop) (fun _ => exp_ne_zero _) _ rfl
  have hgh : g = h' := (hu g ⟨rfl, fun _ => rfl⟩).trans (hu h' ⟨hhp, hhe⟩).symm
  have hhq : g q = h q + (g p - h p) := congrArg (fun k : C(X, ℂ) => k q) hgh
  rw [hhq]
  ring

private def Inc (f : T → ℂ) (z : ℂ) : Prop :=
  ∃ g : C(T, ℂ), (∀ t, exp (g t) = f t) ∧ g 1 - g 0 = z

private theorem Inc.exists {f : T → ℂ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ z, Inc f z := by
  obtain ⟨g, hg⟩ := log_exists (0 : T) hc hn
  exact ⟨_, g, hg, rfl⟩

private theorem Inc.unique {f : T → ℂ} {x y : ℂ} (hx : Inc f x) (hy : Inc f y) :
    x = y := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨h, hh, rfl⟩ := hy
  exact logs_diff 0 1 g h fun t => (hg t).trans (hh t).symm

private theorem Inc.exp {f : T → ℂ} {x : ℂ} (hx : Inc f x) :
    exp x = f 1 / f 0 := by
  obtain ⟨g, hg, rfl⟩ := hx
  rw [exp_sub, hg, hg]

private theorem Inc.mul {f g : T → ℂ} {x y : ℂ} (hx : Inc f x) (hy : Inc g y) :
    Inc (fun t => f t * g t) (x+y) := by
  obtain ⟨F, hF, rfl⟩ := hx
  obtain ⟨G, hG, rfl⟩ := hy
  refine ⟨⟨fun t => F t + G t, by fun_prop⟩, ?_, ?_⟩
  · intro t
    change Complex.exp (F t + G t) = _
    rw [exp_add, hF, hG]
  · change F 1 + G 1 - (F 0 + G 0) = _
    ring

private theorem Inc.div {f g : T → ℂ} {x y : ℂ} (hx : Inc f x) (hy : Inc g y) :
    Inc (fun t => f t / g t) (x-y) := by
  obtain ⟨F, hF, rfl⟩ := hx
  obtain ⟨G, hG, rfl⟩ := hy
  refine ⟨⟨fun t => F t - G t, by fun_prop⟩, ?_, ?_⟩
  · intro t
    change Complex.exp (F t - G t) = _
    rw [exp_sub, hF, hG]
  · change F 1 - G 1 - (F 0 - G 0) = _
    ring

private theorem Inc.const {c : ℂ} (hc : c ≠ 0) : Inc (fun _ => c) 0 :=
  ⟨ContinuousMap.const _ (log c), fun _ => exp_log hc, sub_self _⟩

private theorem Inc.congr {f g : T → ℂ} {x y : ℂ} (hx : Inc f x)
    (hfg : ∀ t, f t = g t) (hxy : x = y) : Inc g y := by
  rwa [← hxy, ← funext hfg]

private theorem Inc.sq {f : T → ℂ} {x : ℂ} (hx : Inc f x) :
    Inc (fun t => f t ^ 2) (2*x) :=
  (hx.mul hx).congr (fun t => (pow_two (f t)).symm) (by ring)

private theorem exp_lift_half (z : ℂ) : exp (z / 2) ^ 2 = exp z := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem Inc.exp_half {f : C(T, ℂ)} (h : f 1 - f 0 = 0) :
    Inc (fun t => Complex.exp (f t / 2)) 0 := by
  refine ⟨⟨fun t => f t / 2, by fun_prop⟩, fun _ => rfl, ?_⟩
  change f 1 / 2 - f 0 / 2 = 0
  linear_combination h / 2

private theorem Inc.homotopy {H : C(T × T, ℂ)} (hn : ∀ p, H p ≠ 0)
    (h0 : ∀ s, H (s, 0) = H (0, 0)) (h1 : ∀ s, H (s, 1) = H (0, 1))
    {z : ℂ} (hz : Inc (fun t => H (0, t)) z) : Inc (fun t => H (1, t)) z := by
  obtain ⟨l, hl⟩ := log_exists ((0, 0) : T × T) H.continuous hn
  have he (u : T) (hu : ∀ s, H (s, u) = H (0, u)) : l (1,u) = l (0,u) := by
    let g : C(T, ℂ) := ⟨fun s => l (s, u), by fun_prop⟩
    have h := logs_diff 0 1 g (ContinuousMap.const _ (l (0,u))) (fun s => by
      simpa [g, hl] using hu s)
    change l (1,u) - l (0,u) = l (0,u) - l (0,u) at h
    exact sub_eq_zero.mp (h.trans (sub_self _))
  have hbase : Inc (fun t => H (0,t)) (l (0,1) - l (0,0)) :=
    ⟨⟨fun t => l (0,t), by fun_prop⟩, fun t => hl (0,t), rfl⟩
  exact ⟨⟨fun t => l (1,t), by fun_prop⟩, fun t => hl (1,t), by
    change l (1,1) - l (1,0) = z
    rw [he 0 h0, he 1 h1, hbase.unique hz]⟩

private theorem section_const (l : C(T × T, ℂ)) (t : T)
    (h : ∀ s, exp (l (s,t)) = exp (l (0,t))) (s : T) : l (s,t) = l (0,t) := by
  let g : C(T,ℂ) := ⟨fun x => l (x,t), by fun_prop⟩
  have he := logs_diff 0 s g (ContinuousMap.const _ (l (0,t))) h
  exact sub_eq_zero.mp (he.trans (sub_self _))

-- The logarithms on opposite edges are reflections about the initial logarithm.
private theorem reciprocal_log (H : C(T × T, ℂ)) (hn : ∀ p, H p ≠ 0) (b : ℂ)
    (hb : b ≠ 0) (h0 : ∀ s, H (s,0) = b) (h1 : ∀ s, H (s,1) = H (0,1))
    (hr : ∀ t, H (1,t) = b^2 / H (0,t)) :
    ∃ l : C(T × T, ℂ), (∀ p, exp (l p) = H p) ∧
      l (0,0) = log b ∧ l (0,1) = log b ∧
      ∀ t, l (1,t) = 2*log b - l (0,t) := by
  obtain ⟨l, ⟨hl0, hl⟩, _⟩ := log_lift ((0,0) : T×T) H H.continuous hn (log b)
    ((exp_log hb).trans (h0 0).symm)
  have hel : l (1,0) = log b := (section_const l 0 (by simp [hl, h0]) 1).trans hl0
  have her : ∀ t, l (1,t) = 2*log b - l (0,t) := by
    intro t
    let f : C(T,ℂ) := ⟨fun x => l (1,x), by fun_prop⟩
    let g : C(T,ℂ) := ⟨fun x => 2*log b - l (0,x), by fun_prop⟩
    have he : ∀ x, exp (f x) = exp (g x) := by
      intro x
      change exp (l (1,x)) = exp (2*log b - l (0,x))
      rw [exp_sub, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, exp_nat_mul, exp_log hb, hl, hl, hr]
    have h := logs_diff 0 t f g he
    change l (1,t) - l (1,0) = (2*log b-l (0,t)) - (2*log b-l (0,0)) at h
    rw [hel, hl0] at h
    linear_combination h
  have hh : l (1,1) = l (0,1) := section_const l 1 (by simpa only [hl] using h1) 1
  refine ⟨l, hl, hl0, ?_, her⟩
  linear_combination (hh - her 1) / (-2)

private theorem I_sq_ne_one : Complex.I ^ 2 ≠ (1 : ℂ) := by rw [pow_two, I_mul_I]; norm_num

private theorem I_ne_one' : Complex.I ≠ (1 : ℂ) := by
  intro h
  exact I_sq_ne_one (by simp [h])

private theorem I_ne_neg_one' : Complex.I ≠ (-1 : ℂ) := by
  intro h
  exact I_sq_ne_one (by norm_num [h])

private theorem I_ne_neg_I' : Complex.I ≠ -Complex.I := by
  intro e
  exact I_ne_zero (by linear_combination e / 2)

-- Lift Z to W = Z + sqrt (Z² - 1). Along the left edge the increment of W
-- vanishes by reciprocal symmetry, and Z - 1 = (W - 1)² / (2W).
private theorem base_parity {Z : C(T×T,ℂ)} (hn : ∀ p, Z p ≠ 1 ∧ Z p ≠ -1)
    (h0 : ∀ s, Z (s,0) = 0) (h1 : ∀ s, Z (s,1) = 0)
    (hr : ∀ t, Z (1,t) = -Z (0,t)) :
    ∃ δ, Inc (fun t => Z (0,t)-1) δ ∧ exp (δ/2) = 1 := by
  let K : C(T×T,ℂ) := ⟨fun p => Z p ^ 2 - 1, by fun_prop⟩
  have hKn (p : T×T) : K p ≠ 0 := by
    change Z p ^ 2 - 1 ≠ 0
    rw [show Z p ^ 2 - 1 = (Z p-1)*(Z p+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (hn p).1) (by simpa [eq_neg_iff_add_eq_zero] using (hn p).2)
  obtain ⟨l, ⟨hl0, hl⟩, _⟩ := log_lift ((0,0) : T×T) K K.continuous hKn (2*log Complex.I) (by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, exp_nat_mul, exp_log I_ne_zero]
    change Complex.I ^ 2 = Z (0,0)^2 - 1
    simp [h0, pow_two, I_mul_I])
  have he0 (s : T) : l (s,0) = 2*log Complex.I :=
    (section_const l 0 (by simp [hl, K, h0]) s).trans hl0
  let v : C(T×T,ℂ) := ⟨fun p => exp (l p/2), by fun_prop⟩
  have hv (p : T×T) : v p ^ 2 = Z p ^ 2 - 1 :=
    (exp_lift_half _).trans (hl p)
  have hv0 (s : T) : v (s,0) = Complex.I := by
    change exp (l (s,0)/2) = Complex.I
    rw [he0, show 2*log Complex.I/2 = log Complex.I by ring, exp_log I_ne_zero]
  have hv1 (s : T) : v (s,1) = v (0,1) := by
    have he := section_const l 1 (by simp [hl, K, h1]) s
    simp [v, he]
  have hvr (t : T) : v (1,t) = v (0,t) := by
    let l0 : C(T,ℂ) := ⟨fun x => l (0,x), by fun_prop⟩
    let l1 : C(T,ℂ) := ⟨fun x => l (1,x), by fun_prop⟩
    have he := logs_diff 0 t l1 l0 (by intro x; simp [l1, l0, hl, K, hr])
    change l (1,t) - l (1,0) = l (0,t) - l (0,0) at he
    rw [he0, hl0, sub_left_inj] at he
    simp [v, he]
  let W : C(T×T,ℂ) := ⟨fun p => Z p + v p, by fun_prop⟩
  have hwprod (p : T×T) : W p * (Z p - v p) = 1 := by
    change (Z p + v p)*(Z p-v p) = 1
    linear_combination -(hv p)
  have hwn (p : T×T) : W p ≠ 0 := by
    intro h
    simpa [h] using hwprod p
  have hw0 (s : T) : W (s,0) = Complex.I := by simp [W, h0, hv0]
  have hw1 (s : T) : W (s,1) = W (0,1) := by simp [W, h1, hv1]
  have hwr (t : T) : W (1,t) = Complex.I^2 / W (0,t) := by
    apply (eq_div_iff (hwn _)).2
    have hp := hwprod (0,t)
    change (Z (1,t)+v (1,t))*(Z (0,t)+v (0,t)) = Complex.I^2
    rw [hr, hvr, pow_two, I_mul_I]
    change (Z (0,t)+v (0,t))*(Z (0,t)-v (0,t)) = 1 at hp
    linear_combination -hp
  obtain ⟨w, hwexp, hwlog0, hwlog1, _⟩ := reciprocal_log W hwn Complex.I I_ne_zero hw0 hw1 hwr
  have hwinc : Inc (fun t => W (0,t)) 0 :=
    ⟨⟨fun t => w (0,t), by fun_prop⟩, fun t => hwexp _, by simp [hwlog0, hwlog1]⟩
  have hw1n (t : T) : W (0,t) - 1 ≠ 0 := by
    intro h
    have heq : W (0,t) = 1 := sub_eq_zero.mp h
    have hV := hwprod (0,t)
    rw [heq, one_mul] at hV
    change Z (0,t) + v (0,t) = 1 at heq
    exact (hn (0,t)).1 (by linear_combination (heq+hV)/2)
  obtain ⟨δ, hδ⟩ := Inc.exists (f := fun t => W (0,t)-1) (by fun_prop) hw1n
  have hwloop : W (0,1) = W (0,0) := by rw [← hwexp, ← hwexp, hwlog1, hwlog0]
  refine ⟨2*δ, ?_, by rw [show 2*δ/2=δ by ring, hδ.exp, hwloop, div_self (hw1n 0)]⟩
  refine (hδ.sq.div ((Inc.const two_ne_zero).mul hwinc)).congr (fun t => ?_) (by ring)
  apply (div_eq_iff (mul_ne_zero two_ne_zero (hwn _))).2
  have hp := hwprod (0,t)
  change (Z (0,t) + v (0,t))*(Z (0,t)-v (0,t)) = 1 at hp
  change (Z (0,t)+v (0,t)-1)^2 = (Z (0,t)-1)*(2*(Z (0,t)+v (0,t)))
  linear_combination -hp

-- First lift the reciprocal symmetry through a square root. The two factors
-- of q + I then have the same total increment as the two factors of Z - 1.
private theorem quarter_parity {H : C(T×T,ℂ)}
    (hn : ∀ p, H p ≠ 0 ∧ H p ≠ Complex.I ∧ H p ≠ -Complex.I)
    (h0 : ∀ s, H (s,0) = -1) (h1 : ∀ s, H (s,1) = -1)
    (hr : ∀ t, H (1,t) = (H (0,t))⁻¹) :
    ∃ δ, Inc (fun t => H (0,t)+Complex.I) δ ∧ exp (δ/2) = 1 := by
  obtain ⟨l, hl, hl0, hl1, hlr⟩ := reciprocal_log H (fun p => (hn p).1) (-1)
    (by norm_num) h0 (by simp [h1]) (by simpa [one_div] using hr)
  let u : C(T×T,ℂ) := ⟨fun p => exp (l p / 2), by fun_prop⟩
  have hu (p : T×T) : u p ^ 2 = H p := (exp_lift_half _).trans (hl p)
  have hun (p : T×T) : u p ≠ 0 := exp_ne_zero _
  have hu0 (s : T) : u (s,0) ^ 2 = -1 := (hu _).trans (h0 s)
  have hu1 (s : T) : u (s,1) ^ 2 = -1 := (hu _).trans (h1 s)
  have hur (t : T) : u (1,t) = -1 / u (0,t) := by
    change exp (l (1,t)/2) = -1 / exp (l (0,t)/2)
    rw [hlr, show (2*log (-1) - l (0,t))/2 = log (-1) - l (0,t)/2 by ring,
      exp_sub, exp_log (by norm_num : (-1 : ℂ) ≠ 0)]
  have huinc : Inc (fun t => u (0,t)) 0 :=
    Inc.exp_half (f := ⟨fun t => l (0,t), by fun_prop⟩) (by
      change l (0,1) - l (0,0) = 0
      rw [hl1, hl0, sub_self])
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-Complex.I) (n := 2) (by decide)
  have hζn : ζ ≠ 0 := by
    rintro rfl
    exact (neg_ne_zero.mpr I_ne_zero) (by simpa using hζ.symm)
  have hζi : (ζ⁻¹)^2 = Complex.I := by
    rw [inv_pow, hζ, inv_neg, Complex.inv_I, neg_neg]
  let r : ℂ := ζ + ζ⁻¹
  have hrn : r ≠ 0 := by
    intro he
    have hc := congrArg (· * ζ) he
    change (ζ + ζ⁻¹) * ζ = 0 * ζ at hc
    rw [add_mul, inv_mul_cancel₀ hζn, ← pow_two, hζ, zero_mul] at hc
    exact I_ne_one' (neg_inj.mp (eq_neg_iff_add_eq_zero.mpr hc))
  have hm (p : T×T) : u p - ζ ≠ 0 := by
    intro he
    exact (hn p).2.2 ((hu p).symm.trans (by rw [sub_eq_zero.mp he, hζ]))
  have hi (p : T×T) : u p - ζ⁻¹ ≠ 0 := by
    intro he
    exact (hn p).2.1 ((hu p).symm.trans (by rw [sub_eq_zero.mp he, hζi]))
  have hp (p : T×T) : u p + ζ ≠ 0 := by
    intro he
    exact (hn p).2.2 ((hu p).symm.trans (by rw [eq_neg_iff_add_eq_zero.mpr he, neg_sq, hζ]))
  have hpi (p : T×T) : u p + ζ⁻¹ ≠ 0 := by
    intro he
    exact (hn p).2.1 ((hu p).symm.trans (by rw [eq_neg_iff_add_eq_zero.mpr he, neg_sq, hζi]))
  let Z : C(T×T,ℂ) := ⟨fun p => (u p + (u p)⁻¹) / r,
    (u.continuous.add (u.continuous.inv₀ hun)).div_const r⟩
  have hfac (p : T×T) : (u p - ζ) * (u p - ζ⁻¹) = (Z p - 1)*(r*u p) := by
    change (u p - ζ) * (u p - ζ⁻¹) = ((u p + (u p)⁻¹)/r - 1)*(r*u p)
    rw [sub_mul ((u p + (u p)⁻¹)/r), ← mul_assoc _ r, div_mul_cancel₀ _ hrn,
      add_mul (u p) ((u p)⁻¹) (u p), inv_mul_cancel₀ (hun p), one_mul]
    calc
      _ = u p * u p + ζ * ζ⁻¹ - r * u p := by dsimp [r]; ring
      _ = _ := by rw [mul_inv_cancel₀ hζn]
  have hfac' (p : T×T) : (u p + ζ) * (u p + ζ⁻¹) = (Z p + 1)*(r*u p) := by
    change (u p + ζ) * (u p + ζ⁻¹) = ((u p + (u p)⁻¹)/r + 1)*(r*u p)
    rw [add_mul ((u p + (u p)⁻¹)/r), ← mul_assoc _ r, div_mul_cancel₀ _ hrn,
      add_mul (u p) ((u p)⁻¹) (u p), inv_mul_cancel₀ (hun p), one_mul]
    calc
      _ = u p * u p + ζ * ζ⁻¹ + r * u p := by dsimp [r]; ring
      _ = _ := by rw [mul_inv_cancel₀ hζn]
  have hZn (p : T×T) : Z p ≠ 1 ∧ Z p ≠ -1 := by
    constructor
    · intro h
      exact mul_ne_zero (hm p) (hi p) (by simp [hfac, h])
    · intro h
      exact mul_ne_zero (hp p) (hpi p) (by simp [hfac', h])
  have hZzero (p : T×T) (hs : u p ^ 2 = -1) : Z p = 0 := by
    change (u p + (u p)⁻¹)/r = 0
    apply div_eq_zero_iff.mpr
    left
    apply (mul_right_cancel₀ (hun p))
    rw [add_mul, inv_mul_cancel₀ (hun p), ← pow_two, hs]
    norm_num
  have hZr (t : T) : Z (1,t) = -Z (0,t) := by
    change (u (1,t) + (u (1,t))⁻¹) / r = -((u (0,t) + (u (0,t))⁻¹) / r)
    rw [hur]
    simp only [neg_div, one_div, inv_neg, inv_inv]
    ring
  obtain ⟨δ, hδ, he⟩ := base_parity hZn (fun s => hZzero _ (hu0 s))
    (fun s => hZzero _ (hu1 s)) hZr
  obtain ⟨A, hA⟩ := Inc.exists (f := fun t => u (0,t)-ζ) (by fun_prop) (fun t => hm _)
  obtain ⟨B, hB⟩ := Inc.exists (f := fun t => u (0,t)-ζ⁻¹) (by fun_prop) (fun t => hi _)
  obtain ⟨C, hC⟩ := Inc.exists (f := fun t => u (0,t)+ζ) (by fun_prop) (fun t => hp _)
  have hBC : B = C := by
    let G : C(T×T,ℂ) := ⟨fun p => u p - ζ⁻¹, by fun_prop⟩
    have hG : Inc (fun t => G (1,t)) B := Inc.homotopy (H := G) hi
      (fun s => by
        change u (s,0) - ζ⁻¹ = u (0,0) - ζ⁻¹
        have h := section_const l 0 (by simp [hl, h0]) s
        simp [u, h])
      (fun s => by
        change u (s,1) - ζ⁻¹ = u (0,1) - ζ⁻¹
        have h := section_const l 1 (by simp [hl, h1]) s
        simp [u, h]) hB
    refine hG.unique (((Inc.const (neg_ne_zero.mpr (inv_ne_zero hζn))).mul hC).div huinc |>.congr (fun t => ?_) (by ring))
    change (-ζ⁻¹)*(u (0,t)+ζ)/u (0,t) = u (1,t)-ζ⁻¹
    rw [hur]
    field_simp [hun (0,t), hζn]
    ring
  have hAB : Inc (fun t => Z (0,t) - 1) (A+B) := by
    refine ((hA.mul hB).div ((Inc.const hrn).mul huinc)).congr (fun t => ?_) (by ring)
    exact (div_eq_iff (mul_ne_zero hrn (hun _))).2 (hfac _)
  have hAC : Inc (fun t => H (0,t) + Complex.I) (A+C) := by
    refine (hA.mul hC).congr (fun t => ?_) rfl
    linear_combination hu (0,t) - hζ
  refine ⟨A+C, hAC, ?_⟩
  rwa [← hBC, hAB.unique hδ]

private def mapLoop {X : Type*} [TopologicalSpace X] {x : X} (f : C(X,X))
    (hf : f x = x) (p : Path x x) : Path x x :=
  (p.map f.continuous).cast hf.symm hf.symm

-- The left edge followed by its rotated image contracts across the diagonal.
-- Thus rotation sends the loop class to its inverse and rotation squared fixes it.
private theorem edge_homotopy {X : Type*} [TopologicalSpace X] {x : X}
    (R : C(X,X)) (hR : R x = x) (F : C(T×T,X)) (hd : ∀ t : T, F (t,t) = x)
    (ht : ∀ t : T, F (t,1) = R (F (0,t))) :
    ∃ p : Path x x, (∀ t, p t = F (0,t)) ∧
      p.Homotopic (mapLoop R hR (mapLoop R hR p)) := by
  have hf01 : F (0,1) = x := (ht 0).trans ((congrArg R (hd 0)).trans hR)
  let p : Path x x := ⟨⟨fun t => F (0,t), by fun_prop⟩, hd 0, hf01⟩
  let u : Path ((0,0) : T×T) (0,1) := ⟨⟨fun t => (0,t), by fun_prop⟩, rfl, rfl⟩
  let v : Path ((0,1) : T×T) (1,1) := ⟨⟨fun t => (t,1), by fun_prop⟩, rfl, rfl⟩
  let d : Path ((0,0) : T×T) (1,1) := ⟨⟨fun t => (t,t), by fun_prop⟩, rfl, rfl⟩
  have hp : (p.trans (mapLoop R hR p)).Homotopic (Path.refl x) := by
    have hh := ((SimplyConnectedSpace.paths_homotopic (u.trans v) d).map F).pathCast
      (hd 0).symm (hd 1).symm
    have hleft : ((u.trans v).map F.continuous).cast (hd 0).symm (hd 1).symm =
        p.trans (mapLoop R hR p) := by
      apply Path.ext
      funext t
      rw [Path.cast_coe, Path.map_coe]
      simp only [Function.comp_apply, Path.trans_apply]
      split
      · rfl
      · exact ht _
    have hright : (d.map F.continuous).cast (hd 0).symm (hd 1).symm = Path.refl x := by
      apply Path.ext
      exact funext hd
    rwa [hleft, hright] at hh
  let K (q : Path x x) : FundamentalGroup X x := Path.Homotopic.Quotient.mk q
  let r := FundamentalGroup.mapOfEq R hR
  have hK (q : Path x x) : r (K q) = K (mapLoop R hR q) := by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  have hv : r (K p) * K p = (1 : FundamentalGroup X x) := by
    rw [hK, FundamentalGroup.mul_def, FundamentalGroup.one_def]
    exact Path.Homotopic.Quotient.eq.mpr hp
  have hInv : r (K p) = (K p : FundamentalGroup X x)⁻¹ := eq_inv_of_mul_eq_one_left hv
  have hOpp : r (r (K p)) = K p := by
    calc
      r (r (K p)) = r ((K p : FundamentalGroup X x)⁻¹) := congrArg r hInv
      _ = K p := by rw [map_inv, hInv, inv_inv]
  refine ⟨p, fun _ => rfl, Path.Homotopic.Quotient.eq.mp ?_⟩
  change K p = K (mapLoop R hR (mapLoop R hR p))
  rw [← hK, ← hK, hOpp]

private abbrev S := {z : ℂ // z ≠ 0 ∧ z ≠ Complex.I ∧ z ≠ -Complex.I}

private def origin : S := ⟨-1, by norm_num [ne_comm, I_ne_neg_one', neg_inj, I_ne_one']⟩

private noncomputable def rot (z : ℂ) : ℂ := (Complex.I * z + 1) / (z + Complex.I)

private theorem rot_minus {z : ℂ} (h : z + Complex.I ≠ 0) :
    rot z - Complex.I = 2 / (z + Complex.I) := by
  apply (eq_div_iff h).2
  rw [rot, sub_mul, div_mul_cancel₀ _ h]
  linear_combination -Complex.I_mul_I

private theorem rot_plus {z : ℂ} (h : z + Complex.I ≠ 0) :
    rot z + Complex.I = (2*Complex.I*z) / (z + Complex.I) := by
  apply (eq_div_iff h).2
  rw [rot, add_mul, div_mul_cancel₀ _ h]
  linear_combination Complex.I_mul_I

private theorem rot_factor {z : ℂ} : rot z = Complex.I * (z - Complex.I) / (z + Complex.I) := by
  unfold rot
  congr 1
  linear_combination Complex.I_mul_I

private theorem rot_den (z : S) : (z : ℂ) + Complex.I ≠ 0 := by
  exact fun h => z.2.2.2 (eq_neg_iff_add_eq_zero.mpr h)

private theorem rot_mem (z : S) : rot z ≠ 0 ∧ rot z ≠ Complex.I ∧ rot z ≠ -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rot_factor]
    exact div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr z.2.2.1)) (rot_den z)
  · apply sub_ne_zero.mp
    rw [rot_minus (rot_den z)]
    exact div_ne_zero two_ne_zero (rot_den z)
  · intro h
    have he : rot z + Complex.I = 0 := eq_neg_iff_add_eq_zero.mp h
    rw [rot_plus (rot_den z)] at he
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) z.2.1) (rot_den z) he

private noncomputable def rotate : C(S,S) := by
  have hc : Continuous (fun z : S => rot z) :=
    ((continuous_const.mul continuous_subtype_val).add continuous_const).div
      (continuous_subtype_val.add continuous_const) rot_den
  exact ⟨fun z => ⟨rot z, rot_mem z⟩, hc.subtype_mk rot_mem⟩

private theorem rotate_origin : rotate origin = origin := by
  apply Subtype.ext
  change rot (-1) = -1
  unfold rot
  have hn : (-1 : ℂ) + Complex.I ≠ 0 := rot_den origin
  apply (div_eq_iff hn).2
  ring

private theorem rotate_rotate (z : S) : ((rotate (rotate z) : S) : ℂ) = (z : ℂ)⁻¹ := by
  change rot (rot z) = (z : ℂ)⁻¹
  rw [rot_factor (z := rot z), rot_minus (rot_den z), rot_plus (rot_den z)]
  have hn := rot_den z
  have hz := z.2.1
  field_simp [hn, hz, I_ne_zero]

private noncomputable def ratio (x y : ℂ) : ℂ :=
  (x + Complex.I*y) / (x - Complex.I*y)

private theorem ratio_minus {x y : ℂ} (h : x - Complex.I*y ≠ 0) :
    ratio x y - Complex.I = (1-Complex.I)*(x-y)/(x-Complex.I*y) := by
  apply (eq_div_iff h).2
  rw [ratio, sub_mul, div_mul_cancel₀ _ h]
  linear_combination Complex.I_mul_I * y

private theorem ratio_plus {x y : ℂ} (h : x - Complex.I*y ≠ 0) :
    ratio x y + Complex.I = (1+Complex.I)*(x+y)/(x-Complex.I*y) := by
  apply (eq_div_iff h).2
  rw [ratio, add_mul, div_mul_cancel₀ _ h]
  linear_combination -Complex.I_mul_I * y

private theorem one_sub_I_ne : (1 : ℂ) - Complex.I ≠ 0 := sub_ne_zero.mpr I_ne_one'.symm

private theorem one_add_I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
  intro h
  apply I_ne_neg_one'
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h)

private theorem ratio_mem {x y : ℂ} (ha : x + y ≠ 0) (hb : x - y ≠ 0)
    (hc : x + Complex.I*y ≠ 0) (hd : x - Complex.I*y ≠ 0) :
    ratio x y ≠ 0 ∧ ratio x y ≠ Complex.I ∧ ratio x y ≠ -Complex.I := by
  refine ⟨div_ne_zero hc hd, ?_, ?_⟩
  · apply sub_ne_zero.mp
    rw [ratio_minus hd]
    exact div_ne_zero (mul_ne_zero one_sub_I_ne hb) hd
  · intro h
    have he := eq_neg_iff_add_eq_zero.mp h
    rw [ratio_plus hd] at he
    exact div_ne_zero (mul_ne_zero one_add_I_ne ha) hd he

private theorem rot_ratio {x y : ℂ} (ha : x + y ≠ 0) (hd : x - Complex.I*y ≠ 0) :
    rot (ratio x y) = (x-y)/(x+y) := by
  rw [rot_factor, ratio_minus hd, ratio_plus hd]
  have he : Complex.I * (1 - Complex.I) = 1 + Complex.I := by
    linear_combination -Complex.I_mul_I
  rw [← mul_div_assoc, ← mul_assoc, he]
  field_simp [ha, hd, one_add_I_ne]

private theorem ratio_zero {y : ℂ} (hy : y ≠ 0) : ratio 0 y = -1 := by
  simp [ratio, mul_ne_zero I_ne_zero hy]

private theorem ratio_turn (x y : ℂ) :
    ratio (-x) (-Complex.I*y) = (x-y)/(x+y) := by
  have hplus : -x + Complex.I * (-Complex.I*y) = -(x-y) := by
    linear_combination -Complex.I_mul_I * y
  have hminus : -x - Complex.I * (-Complex.I*y) = -(x+y) := by
    linear_combination Complex.I_mul_I * y
  rw [ratio, hplus, hminus, neg_div_neg_eq]


private def Separated (m d : C(T,ℂ)) : Prop :=
  ∀ (s t : T) (e f : Bool),
    m s + (if e then d s else -d s) ≠ m t + Complex.I * (if f then d t else -d t)

-- The exchange at the endpoints prescribes a quarter turn for the half logarithmic increment.
private theorem forced_quarter (m d : C(T,ℂ)) (hm : m 1 = m 0) (hd : d 1 = -d 0)
    (hdn : ∀ t, d t ≠ 0) (hs : Separated m d) {z : ℂ} (hz : Inc d z) :
    exp (z/2) = -Complex.I := by
  let D : C(T×T,ℂ) := ⟨fun p => m p.1 - m p.2, by fun_prop⟩
  let P : C(T×T,ℂ) := ⟨fun p => d p.1 + Complex.I*d p.2, by fun_prop⟩
  have hn (p : T×T) : D p + P p ≠ 0 ∧ D p - P p ≠ 0 ∧
      D p + Complex.I*P p ≠ 0 ∧ D p - Complex.I*P p ≠ 0 := by
    rcases p with ⟨s,t⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he
      apply hs s t true false
      change m s + d s = m t + Complex.I * -d t
      change m s - m t + (d s + Complex.I*d t) = 0 at he
      linear_combination he
    · intro he
      apply hs s t false true
      change m s + -d s = m t + Complex.I * d t
      change m s - m t - (d s + Complex.I*d t) = 0 at he
      linear_combination he
    · intro he
      apply hs t s true true
      change m t + d t = m s + Complex.I * d s
      change m s - m t + Complex.I*(d s + Complex.I*d t) = 0 at he
      linear_combination -he + Complex.I_mul_I * d t
    · intro he
      apply hs t s false false
      change m t + -d t = m s + Complex.I * -d s
      change m s - m t - Complex.I*(d s + Complex.I*d t) = 0 at he
      linear_combination -he - Complex.I_mul_I * d t
  have hDdiag (t : T) : D (t,t) = 0 := sub_self _
  have hPdiag (t : T) : P (t,t) = (1+Complex.I)*d t := by
    change d t + Complex.I*d t = _
    ring
  have hDt (t : T) : D (t,1) = -D (0,t) := by
    change m t - m 1 = -(m 0 - m t)
    rw [hm, neg_sub]
  have hPt (t : T) : P (t,1) = -Complex.I*P (0,t) := by
    change d t + Complex.I*d 1 = -Complex.I*(d 0 + Complex.I*d t)
    rw [hd]
    linear_combination Complex.I_mul_I * d t
  have hfmem (p : T×T) := ratio_mem (hn p).1 (hn p).2.1 (hn p).2.2.1 (hn p).2.2.2
  let F : C(T×T,S) := by
    have hc : Continuous (fun p : T×T => ratio (D p) (P p)) :=
      (D.continuous.add (continuous_const.mul P.continuous)).div
        (D.continuous.sub (continuous_const.mul P.continuous)) (fun p => (hn p).2.2.2)
    exact ⟨fun p => ⟨ratio (D p) (P p), hfmem p⟩, hc.subtype_mk hfmem⟩
  have hdiag (t : T) : F (t,t) = origin := by
    apply Subtype.ext
    change ratio (D (t,t)) (P (t,t)) = -1
    rw [hDdiag, hPdiag, ratio_zero (mul_ne_zero one_add_I_ne (hdn t))]
  have htop (t : T) : F (t,1) = rotate (F (0,t)) := by
    apply Subtype.ext
    change ratio (D (t,1)) (P (t,1)) = rot (ratio (D (0,t)) (P (0,t)))
    rw [hDt, hPt, ratio_turn, rot_ratio (hn (0,t)).1 (hn (0,t)).2.2.2]
  obtain ⟨p, hp, ⟨H⟩⟩ := edge_homotopy rotate rotate_origin F hdiag htop
  let K : C(T×T,ℂ) := ⟨fun q => (H q : S).val, continuous_subtype_val.comp H.continuous⟩
  have hK0 (s : T) : K (s,0) = -1 := congrArg Subtype.val (H.source s)
  have hK1 (s : T) : K (s,1) = -1 := congrArg Subtype.val (H.target s)
  have hKl (t : T) : K (0,t) = ratio (D (0,t)) (P (0,t)) :=
    congrArg Subtype.val ((H.apply_zero t).trans (hp t))
  have hKr (t : T) : K (1,t) = (K (0,t))⁻¹ := by
    change (H (1,t) : S).val = ((H (0,t) : S).val)⁻¹
    have h₀ := congrArg Subtype.val (H.apply_zero t)
    have h₁ := congrArg Subtype.val (H.apply_one t)
    change (H (0,t) : S).val = (p t).val at h₀
    change (H (1,t) : S).val = (rotate (rotate (p t))).val at h₁
    rw [h₀, h₁, rotate_rotate]
  obtain ⟨δ, hδ, hpar⟩ := quarter_parity (H := K) (fun q => (H q : S).2) hK0 hK1 hKr
  let A : C(T×T,ℂ) := ⟨fun q => D q + P q, by fun_prop⟩
  let B : C(T×T,ℂ) := ⟨fun q => D q - Complex.I*P q, by fun_prop⟩
  have hAn (q : T×T) : A q ≠ 0 := (hn q).1
  have hBn (q : T×T) : B q ≠ 0 := (hn q).2.2.2
  obtain ⟨x, hx⟩ := Inc.exists (f := fun t => A (0,t)) (by fun_prop) (fun t => hAn _)
  obtain ⟨y, hy⟩ := Inc.exists (f := fun t => B (0,t)) (by fun_prop) (fun t => hBn _)
  have hpar' : exp ((x-y)/2) = 1 := by
    have he : Inc (fun t => K (0,t)+Complex.I) (x-y) := by
      refine (((Inc.const one_add_I_ne).mul hx).div hy).congr (fun t => ?_) (by ring)
      rw [hKl, ratio_plus (hBn (0,t))]
      rfl
    exact (he.unique hδ).symm ▸ hpar
  have hBtop (t : T) : B (t,1) = -A (0,t) := by
    change D (t,1) - Complex.I*P (t,1) = -(D (0,t) + P (0,t))
    rw [hDt, hPt]
    linear_combination Complex.I_mul_I * P (0,t)
  have hBe : exp y = -Complex.I := by
    rw [hy.exp]
    apply (div_eq_iff (hBn (0,0))).2
    rw [hBtop]
    change -(D (0,0) + P (0,0)) = -Complex.I * (D (0,0) - Complex.I*P (0,0))
    rw [hDdiag]
    linear_combination -Complex.I_mul_I * P (0,0)
  obtain ⟨l, hl⟩ := log_exists ((0,0) : T×T) B.continuous hBn
  have eL := (show Inc (fun t => B (0,t)) (l (0,1) - l (0,0)) from
    ⟨⟨fun t => l (0,t), by fun_prop⟩, fun t => hl _, rfl⟩).unique hy
  have hTi : Inc (fun t => B (t,1)) x :=
    ((Inc.const (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))).mul hx).congr
      (fun t => by rw [hBtop, neg_one_mul]) (zero_add _)
  have eT := (show Inc (fun t => B (t,1)) (l (1,1) - l (0,1)) from
    ⟨⟨fun t => l (t,1), by fun_prop⟩, fun t => hl _, rfl⟩).unique hTi
  have hDi : Inc (fun t => B (t,t)) z := by
    refine ((Inc.const (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) one_add_I_ne)).mul hz).congr
      (fun t => ?_) (zero_add _)
    change -Complex.I * (1+Complex.I)*d t = D (t,t) - Complex.I*P (t,t)
    rw [hDdiag, hPdiag]
    ring
  have eD := (show Inc (fun t => B (t,t)) (l (1,1) - l (0,0)) from
    ⟨⟨fun t => l (t,t), by fun_prop⟩, fun t => hl _, rfl⟩).unique hDi
  have he : z / 2 = (x-y)/2 + y := by linear_combination (-eD + eT + eL)/2
  rw [he, exp_add, hpar', one_mul, hBe]

private def reverseTime : C(T,T) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private theorem Inc.reverse {f : T → ℂ} {z : ℂ} (hz : Inc f z) :
    Inc (fun t => f (reverseTime t)) (-z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨g.comp reverseTime, fun t => hg _, ?_⟩
  change g (unitInterval.symm 1) - g (unitInterval.symm 0) = -(g 1 - g 0)
  rw [unitInterval.symm_one, unitInterval.symm_zero, neg_sub]

private theorem not_separated (m d : C(T,ℂ)) (hm : m 1 = m 0) (hd : d 1 = -d 0)
    (hdn : ∀ t, d t ≠ 0) : ¬ Separated m d := by
  intro hs
  obtain ⟨z, hz⟩ := Inc.exists d.continuous hdn
  have hf := forced_quarter m d hm hd hdn hs hz
  let mr := m.comp reverseTime
  let dr := d.comp reverseTime
  have hmr : mr 1 = mr 0 := by
    change m (unitInterval.symm 1) = m (unitInterval.symm 0)
    rw [unitInterval.symm_one, unitInterval.symm_zero, hm]
  have hdr : dr 1 = -dr 0 := by
    change d (unitInterval.symm 1) = -d (unitInterval.symm 0)
    rw [unitInterval.symm_one, unitInterval.symm_zero, hd, neg_neg]
  have hrev := forced_quarter mr dr hmr hdr (fun t => hdn _) (fun s t e f => hs _ _ e f) hz.reverse
  rw [neg_div, exp_neg, hf, inv_neg, Complex.inv_I, neg_neg] at hrev
  exact I_ne_neg_I' hrev

end MovingSquare

open OMA.S_mo_278736 in
open MovingSquare in
theorem OMA.solution : type_of% @OMA.S_mo_278736.main := by
  intro γ _ _ _ a b ha hb hmem hab hba
  by_contra! hmiss
  let a' : C(T,ℂ) := ⟨fun t => a t, continuousOn_iff_continuous_domRestrict.mp ha⟩
  let b' : C(T,ℂ) := ⟨fun t => b t, continuousOn_iff_continuous_domRestrict.mp hb⟩
  let m : C(T,ℂ) := ⟨fun t => (a' t+b' t)/2, by fun_prop⟩
  let d : C(T,ℂ) := ⟨fun t => (a' t-b' t)/2, by fun_prop⟩
  have hm : m 1 = m 0 := by
    change (a 1+b 1)/2 = (a 0+b 0)/2
    rw [hab, hba, add_comm]
  have hd : d 1 = -d 0 := by
    change (a 1-b 1)/2 = -((a 0-b 0)/2)
    rw [hab, hba]
    ring
  have hdn (t : T) : d t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hmem t t.2).2.2) two_ne_zero
  apply not_separated m d hm hd hdn
  intro s t e f h
  have hleft : m s + (if e then d s else -d s) ∈ Set.range γ := by
    cases e
    · have he : m s + -d s = b s := by
        change (a s + b s)/2 + -((a s - b s)/2) = b s
        ring
      exact he ▸ (hmem s s.2).2.1
    · have he : m s + d s = a s := by
        change (a s + b s)/2 + (a s - b s)/2 = a s
        ring
      exact he ▸ (hmem s s.2).1
  have hright : m t + Complex.I * (if f then d t else -d t) ∉ Set.range γ := by
    cases f
    · have he : m t + Complex.I * -d t = c₁ (a t) (b t) := by
        change (a t + b t)/2 + Complex.I * -((a t - b t)/2) = c₁ (a t) (b t)
        unfold c₁
        ring
      exact he ▸ (hmiss t t.2).1
    · have he : m t + Complex.I * d t = c₂ (a t) (b t) := by
        change (a t + b t)/2 + Complex.I * ((a t - b t)/2) = c₂ (a t) (b t)
        unfold c₂
        ring
      exact he ▸ (hmiss t t.2).2
  exact hright (h ▸ hleft)
