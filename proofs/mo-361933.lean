import OMAStatements.S_mo_361933
import Mathlib

/-!
# Sharp total curvature in the disk
Credit: @Cameron-Lyons
Source: https://mathoverflow.net/questions/361933

The lower bound uses coordinates in the moving tangent frame. For zero winding
and for sufficiently large reverse turn, compare the loss of length with the
cost of passing between the extreme normal coordinates. For small reverse
turn and winding one, compare tangent angles at the contact times of two
monotone envelopes. Project each intervening excursion onto its middle direction.

For sharpness take either two oppositely oriented arcs and two diameters, or a
long arc and an inward notch. Construct smooth paths with stops first, then
remove the stops by an exactly closing perturbation of speed. The strict length
margin allows the final scaling to keep the curve in the disk.
-/

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Tangential and normal coordinates relative to the center of the disk. -/

lemma int_primitive {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun u => ∫ t in a..u, f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma ftc {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) (a b : ℝ) :
    (∫ t in a..b, g t) = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)

lemma in_period {T : ℝ} (hT : 0 < T) (a t : ℝ) :
    ∃ u ∈ Icc a (a + T), ∃ z : ℤ, t = u + z • T := by
  obtain ⟨hu, hz⟩ := (toIcoMod_eq_iff hT).mp (rfl : toIcoMod hT a t = _)
  exact ⟨_, Ico_subset_Icc_self hu, hz⟩

lemma whole_period {T : ℝ} {f : ℝ → ℝ} (hf : Periodic f T) (a : ℝ) :
    (∫ t in a..a+T, f t) = ∫ t in (0:ℝ)..T, f t := by
  simpa only [zero_add] using hf.intervalIntegral_add_eq a 0

lemma integral_strict {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Icc a b, f x ≤ g x) (hlt : ∃ x ∈ Icc a b, f x < g x) :
    (∫ x in a..b, f x) < ∫ x in a..b, g x :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab hf.continuousOn hg.continuousOn (fun x hx => hle x (Ioc_subset_Icc_self hx)) hlt

namespace Curve

variable (c : Curve)

def x (t : ℝ) : ℝ := c.X t * cos (c.θ t) + c.Y t * sin (c.θ t)
def h (t : ℝ) : ℝ := c.X t * sin (c.θ t) - c.Y t * cos (c.θ t)
def rad (t : ℝ) : ℝ := (c.X t)^2 + (c.Y t)^2
def κ (t : ℝ) : ℝ := deriv c.θ t
def up (t : ℝ) : ℝ := max (c.κ t) 0
def dn (t : ℝ) : ℝ := max (-c.κ t) 0
def P : ℝ := ∫ t in (0:ℝ)..c.T, c.up t
def Q : ℝ := ∫ t in (0:ℝ)..c.T, c.dn t

lemma up0 (t : ℝ) : 0 ≤ c.up t := le_max_right _ _
lemma dn0 (t : ℝ) : 0 ≤ c.dn t := le_max_right _ _
lemma diff (t : ℝ) : c.up t - c.dn t = c.κ t := by
  unfold up dn
  grind
lemma plus (t : ℝ) : c.up t + c.dn t = |c.κ t| := by
  unfold up dn
  rw [abs_eq_max_neg]
  grind
lemma dθ (t : ℝ) : HasDerivAt c.θ (c.κ t) t :=
  (c.smoothθ.differentiable (by simp) t).hasDerivAt
lemma cθ : Continuous c.θ := c.smoothθ.continuous
lemma cv : Continuous c.v := c.smoothV.continuous
lemma cκ : Continuous c.κ := c.smoothθ.continuous_deriv (by simp)
lemma cup : Continuous c.up := c.cκ.max continuous_const
lemma cdn : Continuous c.dn := c.cκ.neg.max continuous_const
lemma cX : Continuous c.X := continuous_iff_continuousAt.2 fun t => (c.velX t).continuousAt
lemma cY : Continuous c.Y := continuous_iff_continuousAt.2 fun t => (c.velY t).continuousAt

lemma perκ : Periodic c.κ c.T := by
  intro t
  have he : (fun x => c.θ (x + c.T)) = fun x => c.θ x + 2 * π * c.turn := funext c.angle
  unfold κ
  rw [← deriv_comp_add_const, he, deriv_add_const]

lemma perUp : Periodic c.up c.T := fun t => by unfold up; rw [c.perκ t]
lemma perDn : Periodic c.dn c.T := fun t => by unfold dn; rw [c.perκ t]
lemma perCos (t : ℝ) : cos (c.θ (t+c.T)) = cos (c.θ t) := by
  rw [c.angle, mul_comm (2 * π) _, cos_add_int_mul_two_pi]
lemma perSin (t : ℝ) : sin (c.θ (t+c.T)) = sin (c.θ t) := by
  rw [c.angle, mul_comm (2 * π) _, sin_add_int_mul_two_pi]
lemma perx : Periodic c.x c.T := fun t => by
  unfold x; rw [c.perX t, c.perY t, c.perCos, c.perSin]
lemma perh : Periodic c.h c.T := fun t => by
  unfold h; rw [c.perX t, c.perY t, c.perCos, c.perSin]

lemma dx (t : ℝ) : HasDerivAt c.x (c.v t - c.h t * c.κ t) t := by
  convert ((c.velX t).mul (c.dθ t).cos).add ((c.velY t).mul (c.dθ t).sin) using 1 <;> try rfl
  unfold h
  linear_combination -c.v t * sin_sq_add_cos_sq (c.θ t)

lemma dh (t : ℝ) : HasDerivAt c.h (c.x t * c.κ t) t := by
  convert ((c.velX t).mul (c.dθ t).sin).sub ((c.velY t).mul (c.dθ t).cos) using 1 <;> try rfl
  unfold x
  ring

lemma dr (t : ℝ) : HasDerivAt c.rad (2 * c.v t * c.x t) t := by
  convert ((c.velX t).pow 2).add ((c.velY t).pow 2) using 1 <;> try rfl
  unfold x
  norm_num
  ring

lemma ch : Continuous c.h := continuous_iff_continuousAt.2 fun t => (c.dh t).continuousAt
lemma cx : Continuous c.x := continuous_iff_continuousAt.2 fun t => (c.dx t).continuousAt
lemma cr : Continuous c.rad := continuous_iff_continuousAt.2 fun t => (c.dr t).continuousAt

lemma frame (t : ℝ) : c.x t ^ 2 + c.h t ^ 2 = c.rad t := by
  unfold x h rad
  linear_combination (c.X t ^ 2 + c.Y t ^ 2) * sin_sq_add_cos_sq (c.θ t)
lemma inside (t : ℝ) : c.x t ^ 2 + c.h t ^ 2 ≤ 1 := (c.frame t).le.trans (c.disk t)
lemma xb (t : ℝ) : |c.x t| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [c.inside t, sq_nonneg (c.h t)]
lemma hb (t : ℝ) : |c.h t| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [c.inside t, sq_nonneg (c.x t)]
lemma strict (t : ℝ) (hx : c.x t ≠ 0) : c.x t ^ 2 + c.h t ^ 2 < 1 := by
  rw [c.frame]
  refine (show c.rad t ≤ 1 from c.disk t).lt_of_ne ?_
  intro h
  have hm : IsLocalMax c.rad t := Filter.Eventually.of_forall fun s => (c.disk s).trans h.ge
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (c.speed_pos t).ne') hx)
    (hm.hasDerivAt_eq_zero (c.dr t))

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- A primitive normalized at zero. -/
def acc (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, f u

theorem dacc {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) : HasDerivAt (acc f) (f t) t :=
  int_primitive hf 0 t

theorem cacc {f : ℝ → ℝ} (hf : Continuous f) : Continuous (acc f) :=
  continuous_iff_continuousAt.2 fun t => (dacc hf t).continuousAt

theorem acc_diff {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    acc f b - acc f a = ∫ t in a..b, f t := (ftc (dacc hf) hf a b).symm

theorem acc_per {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f) (hp : Periodic f T) (a : ℝ) :
    acc f (a + T) - acc f a = ∫ t in (0:ℝ)..T, f t := by
  rw [acc_diff hf, whole_period hp]

theorem acc_mono {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0 ≤ f t) : Monotone (acc f) := by
  intro a b hab
  rw [← sub_nonneg, acc_diff hf]
  exact intervalIntegral.integral_nonneg hab (fun t _ => h t)

theorem zero_of_period {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f) (hp : Periodic f T)
    (hT : 0 < T) (h : ∀ t, 0 ≤ f t) (hI : (∫ t in (0:ℝ)..T, f t) = 0) (t : ℝ) : f t = 0 := by
  by_contra hn
  have hs := integral_strict (show t < t + T by linarith) continuous_const hf
    (fun x _ => h x) ⟨t, left_mem_Icc.2 (by linarith), lt_of_le_of_ne (h t) (Ne.symm hn)⟩
  rw [whole_period hp, hI, intervalIntegral.integral_zero] at hs
  exact lt_irrefl _ hs

theorem period_max {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f) (hp : Periodic f T)
    (hT : 0 < T) (a : ℝ) : ∃ b ∈ Icc a (a + T), ∀ t, f t ≤ f b := by
  obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show a ≤ a + T by linarith)) hf.continuousOn
  refine ⟨b,hb,fun t => ?_⟩
  obtain ⟨u,hu,z,rfl⟩ := in_period hT a t
  rw [hp.zsmul z u]
  exact hm hu

namespace Curve

variable (c : Curve)

lemma P0 : 0 ≤ c.P := intervalIntegral.integral_nonneg c.period_pos.le (fun t _ => c.up0 t)
lemma Q0 : 0 ≤ c.Q := intervalIntegral.integral_nonneg c.period_pos.le (fun t _ => c.dn0 t)
lemma vper (a : ℝ) : acc c.v (a + c.T) - acc c.v a = c.L := acc_per c.cv c.perV a
lemma upPer (a : ℝ) : acc c.up (a + c.T) - acc c.up a = c.P := acc_per c.cup c.perUp a
lemma dnPer (a : ℝ) : acc c.dn (a + c.T) - acc c.dn a = c.Q := acc_per c.cdn c.perDn a
lemma upMono : Monotone (acc c.up) := acc_mono c.cup c.up0
lemma dnMono : Monotone (acc c.dn) := acc_mono c.cdn c.dn0

theorem signed (a b : ℝ) :
    acc c.up b - acc c.up a - (acc c.dn b - acc c.dn a) = c.θ b - c.θ a := by
  rw [acc_diff c.cup, acc_diff c.cdn,
    ← intervalIntegral.integral_sub (c.cup.intervalIntegrable _ _) (c.cdn.intervalIntegrable _ _)]
  simp_rw [c.diff]
  exact ftc c.dθ c.cκ a b

theorem total_signed : c.P - c.Q = 2 * π * c.turn := by
  have h := c.signed 0 (0+c.T)
  rw [c.upPer, c.dnPer, c.angle] at h
  linarith

theorem total_abs : c.P + c.Q = c.K := by
  unfold P Q
  rw [← intervalIntegral.integral_add (c.cup.intervalIntegrable _ _)
    (c.cdn.intervalIntegrable _ _)]
  simp_rw [c.plus]
  rfl

theorem no_dn : c.Q = 0 ↔ ∀ t, 0 ≤ deriv c.θ t := by
  constructor
  · intro h t
    have ht := zero_of_period c.cdn c.perDn c.period_pos c.dn0 h t
    change 0 ≤ c.κ t
    linarith [(le_max_left (-c.κ t) 0).trans_eq ht]
  · intro h
    have hz : c.dn = fun _ => 0 := funext fun t => max_eq_right (neg_nonpos.2 <| h t)
    simp [Q,hz]

theorem no_up : c.P = 0 ↔ ∀ t, deriv c.θ t ≤ 0 := by
  constructor
  · intro h t
    have ht := zero_of_period c.cup c.perUp c.period_pos c.up0 h t
    exact (le_max_left (c.κ t) 0).trans_eq ht
  · intro h
    have hz : c.up = fun _ => 0 := funext fun t => max_eq_right (h t)
    simp [P,hz]

/-- The cost on a path is the integral of a nonnegative weighted turn. -/
def cost (A r t : ℝ) : ℝ := A * acc c.up t + r * acc c.dn t - acc c.v t + c.x t
def dens (A r t : ℝ) : ℝ := (A - c.h t) * c.up t + (r + c.h t) * c.dn t

lemma dcost (A r t : ℝ) : HasDerivAt (c.cost A r) (c.dens A r t) t := by
  convert ((((dacc c.cup t).const_mul A).add ((dacc c.cdn t).const_mul r)).sub
    (dacc c.cv t)).add (c.dx t) using 1 <;> try rfl
  unfold dens
  rw [← c.diff]
  ring

lemma ccost (A r : ℝ) : Continuous (c.cost A r) :=
  continuous_iff_continuousAt.2 fun t => (c.dcost A r t).continuousAt

lemma cost_per (A r a : ℝ) :
    c.cost A r (a + c.T) - c.cost A r a = A*c.P + r*c.Q - c.L := by
  unfold cost
  rw [c.perx a, ← c.upPer a, ← c.dnPer a, ← c.vper a]
  ring

lemma dens0 {A r t : ℝ} (h₁ : c.h t ≤ A) (h₂ : -r ≤ c.h t) : 0 ≤ c.dens A r t :=
  add_nonneg (mul_nonneg (sub_nonneg.2 h₁) (c.up0 t))
    (mul_nonneg (by linarith) (c.dn0 t))

lemma cost_mono {A r : ℝ} (h₁ : ∀ t, c.h t ≤ A) (h₂ : ∀ t, -r ≤ c.h t) :
    Monotone (c.cost A r) := by
  intro a b hab
  rw [← sub_nonneg, ← ftc (c.dcost A r) (show Continuous (c.dens A r) from
    ((continuous_const.sub c.ch).mul c.cup).add ((continuous_const.add c.ch).mul c.cdn))]
  exact intervalIntegral.integral_nonneg hab (fun t _ => c.dens0 (h₁ t) (h₂ t))

lemma cost0 {A r : ℝ} (h₁ : ∀ t, c.h t ≤ A) (h₂ : ∀ t, -r ≤ c.h t) :
    c.L ≤ A*c.P + r*c.Q := by
  have hn := sub_nonneg.2 (c.cost_mono h₁ h₂ (show 0 ≤ 0 + c.T by linarith [c.period_pos]))
  rw [cost_per] at hn
  exact sub_nonneg.1 hn

theorem length_le : c.L ≤ c.K := by
  have h := c.cost0 (fun t => (abs_le.1 (c.hb t)).2) (fun t => (abs_le.1 (c.hb t)).1)
  linarith [c.total_abs]

lemma extrema : ∃ a b : ℝ, a ≤ b ∧ b ≤ a + c.T ∧
    (∀ t, c.h t ≤ c.h a) ∧ (∀ t, c.h b ≤ c.h t) := by
  obtain ⟨a,_,ha⟩ := period_max c.ch c.perh c.period_pos 0
  obtain ⟨b,hb,hb'⟩ := period_max c.ch.neg (fun t => congrArg Neg.neg (c.perh t)) c.period_pos a
  exact ⟨a,b,hb.1,hb.2,ha,fun t => neg_le_neg_iff.1 (hb' t)⟩

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Curve

variable (c : Curve)

/-- Reverse the direction of traversal and reflect simultaneously.
This preserves the normal coordinate, the sign of the turn and all the costs. -/
def back : Curve where
  T := c.T
  turn := c.turn
  X t := -c.X (-t)
  Y t := c.Y (-t)
  v t := c.v (-t)
  θ t := -c.θ (-t)
  period_pos := c.period_pos
  speed_pos t := c.speed_pos (-t)
  smoothV := c.smoothV.comp contDiff_id.neg
  smoothθ := (c.smoothθ.comp contDiff_id.neg).neg
  perX t := by dsimp only; rw [neg_add, ← sub_eq_add_neg, c.perX.sub_eq]
  perY t := by dsimp only; rw [neg_add, ← sub_eq_add_neg, c.perY.sub_eq]
  perV t := by dsimp only; rw [neg_add, ← sub_eq_add_neg, c.perV.sub_eq]
  angle t := by
    have h := c.angle (-(t + c.T))
    rw [show -(t+c.T)+c.T = -t by ring] at h
    linarith
  velX t := by
    convert ((c.velX (-t)).comp t (hasDerivAt_id' t).neg).neg using 1 <;> try rfl
    rw [cos_neg]
    ring
  velY t := by
    convert (c.velY (-t)).comp t (hasDerivAt_id' t).neg using 1 <;> try rfl
    rw [sin_neg]
    ring
  disk t := by rw [neg_sq]; exact c.disk _

lemma back_h (t : ℝ) : c.back.h t = c.h (-t) := by
  simp only [h, back, cos_neg, sin_neg]; ring
lemma back_x (t : ℝ) : c.back.x t = -c.x (-t) := by
  simp only [x, back, cos_neg, sin_neg]; ring
lemma back_κ (t : ℝ) : c.back.κ t = c.κ (-t) := by
  unfold κ
  convert (((c.dθ (-t)).comp t (hasDerivAt_id' t).neg).neg).deriv using 1 <;> try rfl
  unfold κ
  ring
lemma back_cost (A r t : ℝ) : c.back.cost A r t = -c.cost A r (-t) := by
  have hu : acc c.back.up t = -acc c.up (-t) := by
    unfold acc
    have he : c.back.up = fun u => c.up (-u) := funext fun u => by unfold up; rw [back_κ]
    rw [he, intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have hd : acc c.back.dn t = -acc c.dn (-t) := by
    unfold acc
    have he : c.back.dn = fun u => c.dn (-u) := funext fun u => by unfold dn; rw [back_κ]
    rw [he, intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have hv : acc c.back.v t = -acc c.v (-t) := by
    unfold acc
    change (∫ u in (0:ℝ)..t, c.v (-u)) = _
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  unfold cost
  rw [hu,hd,hv,back_x]
  ring

/-- Reflection alone changes the sign of the winding number. -/
def mirror : Curve where
  T := c.T
  turn := -c.turn
  X := c.X
  Y t := -c.Y t
  v := c.v
  θ t := -c.θ t
  period_pos := c.period_pos
  speed_pos := c.speed_pos
  smoothV := c.smoothV
  smoothθ := c.smoothθ.neg
  perX := c.perX
  perY t := by dsimp only; rw [c.perY t]
  perV := c.perV
  angle t := by rw [c.angle, Int.cast_neg]; ring
  velX t := by rw [cos_neg]; exact c.velX t
  velY t := by rw [sin_neg, mul_neg]; exact (c.velY t).neg
  disk t := by rw [neg_sq]; exact c.disk _

lemma mirror_L : c.mirror.L = c.L := rfl
lemma mirror_K : c.mirror.K = c.K := by
  simp only [K, mirror, deriv.fun_neg, abs_neg]

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Comparisons along the part of a continuous path crossing between two levels.
Only interior derivatives of the comparison functions are needed. -/

theorem mono_Icc {f : ℝ → ℝ} {a b : ℝ} (hc : Continuous f)
    (h : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d,hd,_⟩ := h t ht
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d,hd,hd0⟩ := h t ht
    exact hd.deriv.symm ▸ hd0

theorem weak_rise {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : Continuous f)
    (h : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) : f a ≤ f b :=
  mono_Icc hc h (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

theorem strict_rise {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous f)
    (hd : Differentiable ℝ g) (hne : g b ≠ g a)
    (h : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d ∧ (deriv g t ≠ 0 → 0 < d)) :
    f a < f b := by
  have hm := mono_Icc (a := a) (b := b) hc (fun t ht => by
    obtain ⟨d,h₁,h₂,_⟩ := h t ht
    exact ⟨d,h₁,h₂⟩)
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  refine (hm ha hb hab.le).lt_of_ne ?_
  intro he
  obtain ⟨t,ht,hg⟩ := exists_deriv_eq_slope g hab hd.continuous.continuousOn hd.differentiableOn
  obtain ⟨d,h₁,_,h₃⟩ := h t ht
  have hn := h₃ (hg.symm ▸ div_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hab.ne'))
  have heq : f =ᶠ[𝓝 t] fun _ => f a := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact le_antisymm ((hm (Ioo_subset_Icc_self hu) hb hu.2.le).trans_eq he.symm)
      (hm ha (Ioo_subset_Icc_self hu) hu.1.le)
  exact hn.ne' (h₁.unique ((hasDerivAt_const t (f a)).congr_of_eventuallyEq heq))

theorem last_point {S : Set ℝ} (hS : IsClosed S) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ S) :
    ∃ u ∈ Icc a b, u ∈ S ∧ ∀ t ∈ Icc a b, t ∈ S → t ≤ u := by
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc.inter_right hS).exists_isMaxOn
    ⟨a,left_mem_Icc.2 hab,ha⟩ continuous_id.continuousOn
  exact ⟨u,hu.1,hu.2,fun _ ht ht' => hm ⟨ht,ht'⟩⟩

theorem first_point {S : Set ℝ} (hS : IsClosed S) {a b : ℝ} (hab : a ≤ b) (hb : b ∈ S) :
    ∃ u ∈ Icc a b, u ∈ S ∧ ∀ t ∈ Icc a b, t ∈ S → u ≤ t := by
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc.inter_right hS).exists_isMinOn
    ⟨b,right_mem_Icc.2 hab,hb⟩ continuous_id.continuousOn
  exact ⟨u,hu.1,hu.2,fun _ ht ht' => hm ⟨ht,ht'⟩⟩

theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {a b H B : ℝ} (hab : a ≤ b)
    (ha : f a = H) (hb : f b = B) (h : B < H) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ f u = H ∧ f v = B ∧
      ∀ t ∈ Ioo u v, f t ∈ Ioo B H := by
  obtain ⟨u,hu,hu₀,hmax⟩ := last_point (isClosed_le continuous_const hf)
    hab (show H ≤ f a from ha.ge)
  obtain ⟨v,hv,hv₀,hmin⟩ := first_point (isClosed_le hf continuous_const)
    hu.2 (show f b ≤ B from hb.le)
  change H ≤ f u at hu₀
  change f v ≤ B at hv₀
  have hlt := hv.1.lt_of_ne (fun he => by subst v; linarith)
  have h₁ : f u = H := by
    obtain ⟨t,ht,het⟩ := intermediate_value_Icc' hv.1 hf.continuousOn
      (show H ∈ Icc (f v) (f u) from ⟨by linarith,hu₀⟩)
    have htu := hmax t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩ het.ge
    rwa [← le_antisymm htu ht.1]
  have h₂ : f v = B := by
    obtain ⟨t,ht,het⟩ := intermediate_value_Icc' hv.1 hf.continuousOn
      (show B ∈ Icc (f v) (f u) from ⟨hv₀,by linarith⟩)
    have hvt := hmin t ⟨ht.1,ht.2.trans hv.2⟩ het.le
    rwa [le_antisymm hvt ht.2]
  refine ⟨u,v,hu.1,hlt,hv.2,h₁,h₂,fun t ht => ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun ht' => ht.2.not_ge (hmin t ⟨ht.1.le,ht.2.le.trans hv.2⟩ ht')
  · exact lt_of_not_ge fun ht' => ht.1.not_ge
      (hmax t ⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩ ht')

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Potentials for the costs of moving between two levels of the normal coordinate. -/

def cap (A t : ℝ) : ℝ := A * arcsin t + √(1-t^2)
def G (t : ℝ) : ℝ := cap t t

lemma ccap (A : ℝ) : Continuous (cap A) := by unfold cap; fun_prop
lemma cG : Continuous G := by unfold G cap; fun_prop
lemma G_neg (t : ℝ) : G (-t) = G t := by unfold G cap; rw [neg_sq, arcsin_neg]; ring
lemma G_one : G 1 = π/2 := by simp [G,cap]
lemma G_zero : G 0 = 1 := by simp [G,cap]
lemma cap_zero (A : ℝ) : cap A 0 = 1 := by simp [cap]

lemma pos_rad {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < 1 - t^2 := by
  nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 ht.1)]

lemma dcap (A : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (cap A) ((A-t)/√(1-t^2)) t := by
  have ha := hasDerivAt_arcsin ht.1.ne' ht.2.ne
  have hs := (((hasDerivAt_id' t).pow 2).const_sub (1:ℝ)).sqrt (pos_rad ht).ne'
  convert (ha.const_mul A).add hs using 1 <;> try rfl
  norm_num
  field_simp [(sqrt_pos.2 (pos_rad ht)).ne']
  ring

lemma dG {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt G (arcsin t) t := by
  have ha := hasDerivAt_arcsin ht.1.ne' ht.2.ne
  have hs := (((hasDerivAt_id' t).pow 2).const_sub (1:ℝ)).sqrt (pos_rad ht).ne'
  convert ((hasDerivAt_id' t).mul ha).add hs using 1 <;> try rfl
  norm_num
  field_simp [(sqrt_pos.2 (pos_rad ht)).ne']
  ring

lemma G_lower {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) : π/2*t ≤ G t := by
  have h := weak_rise (f := fun x => π/2*x - G x) hu
    ((continuous_const.mul continuous_id).sub cG) (by
      intro u h
      refine ⟨_, ((hasDerivAt_id' u).const_mul (π/2)).sub
        (dG ⟨hl.trans_lt h.1,h.2⟩),?_⟩
      linarith [arcsin_le_pi_div_two u])
  rw [G_one] at h
  linarith

lemma asin_range {t y : ℝ} (ht : t ≤ 1) (hy : -1 ≤ y) :
    arcsin t - arcsin ((t+y)/2) ≤ π/2 := by
  by_cases h : t ≤ 0
  · linarith [arcsin_nonpos.2 h, neg_pi_div_two_le_arcsin ((t+y)/2)]
  have hp := arcsin_nonneg.2 (le_of_not_ge h)
  have hsq := Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)
  have hle : 1 - t ≤ √(1-t^2) := by nlinarith [sqrt_nonneg (1-t^2)]
  have hsin : sin (arcsin t - π/2) ≤ (t+y)/2 := by
    rw [sin_sub,cos_pi_div_two,sin_pi_div_two,cos_arcsin]
    linarith
  have ha := arcsin_le_arcsin hsin
  rw [arcsin_sin (by linarith) (by linarith [arcsin_le_pi_div_two t,pi_pos])] at ha
  linarith

lemma G_step {t y : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    G 1 - G t - 2 * (G ((1+y)/2) - G ((t+y)/2)) ≤ π/2 * (1-t) := by
  have h := weak_rise (f := fun x => π/2*x - G x + 2*G ((x+y)/2)) hu
    (by have := cG; fun_prop) (by
      intro u h
      have hj : (u+y)/2 ∈ Ioo (-1:ℝ) 1 :=
        ⟨by linarith [h.1,hy.1],by linarith [h.2,hy.2]⟩
      have hcomp := (dG hj).comp u (((hasDerivAt_id' u).add_const y).div_const 2)
      refine ⟨_, (((hasDerivAt_id' u).const_mul (π/2)).sub
        (dG ⟨hl.trans_lt h.1,h.2⟩)).add
          (hcomp.const_mul 2),?_⟩
      linarith [asin_range h.2.le hy.1])
  linarith

lemma tent_lower {H B : ℝ} (hH : H ∈ Icc (-1:ℝ) 1) (hB : B ∈ Icc (-1:ℝ) 1) :
    π/2*(H-B) - 2 ≤ G H + G B - 2 * G ((H+B)/2) := by
  have h₁ := G_step hH.1 hH.2 hB
  have h₂ := G_step (t := -B) (y := -1) (by linarith [hB.2]) (by linarith [hB.1])
    ⟨le_rfl,by norm_num⟩
  rw [show ((1:ℝ)+ -1)/2 = 0 by norm_num, G_zero, show (-B + -1)/2 = -((1+B)/2) by ring,
    G_neg, G_neg, G_one] at h₂
  rw [G_one] at h₁
  linarith

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Curve

variable (c : Curve)

lemma dens_lb {A r w t : ℝ} (ha : w ≤ A - c.h t) (hr : w ≤ r + c.h t) :
    w * |c.κ t| ≤ c.dens A r t := by
  unfold dens
  rw [← c.plus, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (c.up0 _)) (mul_le_mul_of_nonneg_right hr (c.dn0 _))

lemma x_strict {t : ℝ} (h : c.h t ∈ Ioo (-1:ℝ) 1) :
    |c.x t| < √(1 - c.h t ^ 2) := by
  by_cases hx : c.x t = 0
  · rw [hx,abs_zero]
    exact sqrt_pos.2 (pos_rad h)
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [c.strict t hx])

lemma charge_bound {A r w t : ℝ} (h : c.h t ∈ Ioo (-1:ℝ) 1) (hw : 0 < w)
    (hd : w * |c.κ t| ≤ c.dens A r t) :
    let d := c.dens A r t + w / √(1 - c.h t ^ 2) * (c.x t * c.κ t)
    0 ≤ d ∧ (deriv c.h t ≠ 0 → 0 < d) := by
  dsimp
  rw [(c.dh t).deriv]
  by_cases hk : c.κ t = 0
  · simp only [hk,abs_zero,mul_zero,add_zero] at hd ⊢
    exact ⟨hd,fun h => (h trivial).elim⟩
  have hp := sqrt_pos.2 (pos_rad h)
  have hb : |w / √(1 - c.h t ^ 2) * (c.x t * c.κ t)| < w * |c.κ t| := by
    rw [abs_mul, abs_of_pos (div_pos hw hp), abs_mul, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (abs_pos.2 hk)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left (c.x_strict h) hw
  have hn := (abs_lt.mp (hb.trans_le hd)).1
  exact ⟨by linarith, fun _ => by linarith⟩

/-- Even with arbitrary oscillations, traversing these levels costs strictly
more than the difference of the two values of the potential. -/
lemma charge {A r a b H B : ℝ} (hm : Monotone (c.cost A r))
    (hab : a ≤ b) (ha : c.h a = H) (hb : c.h b = B) (h : B < H)
    {F : ℝ → ℝ} (hc : Continuous F)
    (hf : ∀ t, c.h t ∈ Ioo B H → ∃ w : ℝ, 0 < w ∧
      HasDerivAt F (w/√(1 - c.h t ^ 2)) (c.h t) ∧ w * |c.κ t| ≤ c.dens A r t) :
    F H - F B < c.cost A r b - c.cost A r a := by
  obtain ⟨u,v,hau,huv,hvb,hu,hv,hi⟩ := crossing c.ch hab ha hb h
  have hl : -1 ≤ B := hb ▸ (abs_le.mp (c.hb b)).1
  have hr : H ≤ 1 := ha ▸ (abs_le.mp (c.hb a)).2
  have hd : Differentiable ℝ c.h := fun t => (c.dh t).differentiableAt
  have hh := strict_rise (f := fun s => c.cost A r s + F (c.h s)) huv
    ((c.ccost _ _).add (hc.comp c.ch)) hd (by rw [hu,hv]; exact h.ne) (by
      intro t ht
      have hI := hi t ht
      obtain ⟨w,hw,hF,hD⟩ := hf t hI
      have hcomp := hF.comp t (c.dh t)
      exact ⟨_,(c.dcost _ _ _).add hcomp,
        c.charge_bound ⟨hl.trans_lt hI.1,hI.2.trans_le hr⟩ hw hD⟩)
  rw [hu,hv] at hh
  linarith [hm hau,hm hvb]

lemma tent_down {a b H B : ℝ} (hab : a ≤ b) (ha : c.h a = H) (hb : c.h b = B)
    (hH : ∀ t, c.h t ≤ H) (hB : ∀ t, B ≤ c.h t) (h : B < H) :
    π/2*(H-B) - 2 < c.cost H (-B) b - c.cost H (-B) a := by
  have hm := c.cost_mono hH (r := -B) (by simpa using hB)
  let M := (H+B)/2
  obtain ⟨u,hu,hM⟩ := intermediate_value_Icc' hab c.ch.continuousOn
    (show M ∈ Icc (c.h b) (c.h a) by rw [ha,hb]; unfold M; constructor <;> linarith)
  have hH' : H ∈ Icc (-1:ℝ) 1 := ha ▸ abs_le.mp (c.hb a)
  have hB' : B ∈ Icc (-1:ℝ) 1 := hb ▸ abs_le.mp (c.hb b)
  have h₁ := c.charge hm hu.1 ha hM (show M < H by unfold M; linarith) (ccap H)
    (by
      intro t ht
      obtain ⟨hl,hr⟩ := ht
      unfold M at hl
      exact ⟨H-c.h t,by linarith,dcap _ ⟨by linarith [hB'.1],hr.trans_le hH'.2⟩,
        c.dens_lb le_rfl (by linarith)⟩)
  have h₂ := c.charge hm hu.2 hM hb (show B < M by unfold M; linarith)
    (F := fun t => -cap (-B) (-t)) ((ccap (-B)).comp continuous_id.neg).neg
    (by
      intro t ht
      obtain ⟨hl,hr⟩ := ht
      unfold M at hr
      refine ⟨-B+c.h t,by linarith,?_,c.dens_lb (by linarith) le_rfl⟩
      have Ht : -c.h t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hH'.2],by linarith [hB'.1]⟩
      have hd := ((dcap (-B) Ht).comp (c.h t) (hasDerivAt_id' _).neg).neg
      convert hd using 1 <;> try rfl
      rw [neg_sq]
      ring)
  have he : cap H M + cap (-B) (-M) = 2 * G M := by
    unfold G cap M
    rw [arcsin_neg,neg_sq]
    ring
  have hn : cap (-B) (-B) = G B := G_neg B
  have hl : π/2*(H-B)-2 ≤ cap H H + G B - 2*G M := tent_lower hH' hB'
  linarith

theorem tent {a b H B : ℝ} (hab : a ≤ b) (hba : b ≤ a + c.T)
    (ha : c.h a = H) (hb : c.h b = B) (hH : ∀ t, c.h t ≤ H) (hB : ∀ t, B ≤ c.h t)
    (h : B < H) : π*(H-B) - 4 < H*c.P - B*c.Q - c.L := by
  have h₁ := c.tent_down hab ha hb hH hB h
  have h₂ := c.back.tent_down (neg_le_neg hba)
    (show c.back.h (-(a+c.T)) = H by rw [back_h,neg_neg,c.perh a,ha])
    (show c.back.h (-b) = B by rw [back_h,neg_neg,hb])
    (fun t => by rw [back_h]; exact hH _) (fun t => by rw [back_h]; exact hB _) h
  rw [back_cost,back_cost,neg_neg,neg_neg] at h₂
  linarith [c.cost_per H (-B) a]

theorem zero_index (h0 : c.turn = 0) (hL : 2*π < c.L) : c.L < 4 + c.K - 2*π := by
  obtain ⟨a,b,hab,hba,ha,hb⟩ := c.extrema
  have hs := c.total_signed
  rw [h0,Int.cast_zero,mul_zero] at hs
  have hp : π < c.P := by linarith [c.total_abs,c.length_le]
  have hh : c.h b < c.h a := by
    have hu := c.cost0 ha (r := -c.h b) (by simpa using hb)
    by_contra! hn
    have he := le_antisymm hn (ha b)
    rw [he,sub_eq_zero.mp hs] at hu
    linarith [pi_pos]
  have he := c.tent hab hba rfl rfl ha hb hh
  rw [← sub_eq_zero.mp hs] at he
  have h2 : c.h a - c.h b ≤ 2 := by linarith [(abs_le.mp (c.hb a)).2,(abs_le.mp (c.hb b)).1]
  nlinarith [c.total_abs,mul_nonneg (sub_nonneg.2 hp.le) (sub_nonneg.2 h2)]

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Curve

variable (c : Curve)

/-! On the part of the curve where the normal coordinate is negative, the
radial derivative controls which turns can be used to go farther in. -/

lemma rad_cap {t b r : ℝ} (htb : t ≤ b) (h₁ : 0 < c.x t) (h₂ : c.x b ≤ 0)
    (hh : ∀ s ∈ Icc t b, |c.h s| ≤ r) : c.x t ^ 2 + c.h t ^ 2 ≤ r^2 := by
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' htb c.cx.continuousOn
    (show 0 ∈ Icc (c.x b) (c.x t) from ⟨h₂,h₁.le⟩)
  obtain ⟨u,hu,hu',hmin⟩ := first_point (isClosed_eq c.cx continuous_const) hz.1 hz'
  change c.x u = 0 at hu'
  have hru := weak_rise hu.1 c.cr (by
    intro s hs
    refine ⟨_,c.dr s,mul_nonneg (by have := c.speed_pos s; positivity) ?_⟩
    by_contra! hx
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hs.1.le c.cx.continuousOn
      (show 0 ∈ Icc (c.x s) (c.x t) from ⟨hx.le,h₁.le⟩)
    exact hs.2.not_ge ((hmin v ⟨hv.1,hv.2.trans (hs.2.le.trans hu.2)⟩ hv').trans hv.2))
  rw [c.frame]
  apply hru.trans
  rw [← c.frame,hu']
  have h := hh u ⟨hu.1,hu.2.trans hz.2⟩
  nlinarith [sq_abs (c.h u),abs_nonneg (c.h u)]

lemma x_negative {t b r : ℝ} (htb : t ≤ b) (hx : c.x b < 0)
    (hb : c.h b = -r) (hh : ∀ s ∈ Icc t b, |c.h s| ≤ r) : c.x t < 0 := by
  by_contra! hn
  have h₁ : 0 < c.back.x (-b) := by rw [back_x,neg_neg]; linarith
  have h₂ : c.back.x (-t) ≤ 0 := by rw [back_x,neg_neg]; linarith
  have he := c.back.rad_cap (r := r) (neg_le_neg htb) h₁ h₂ (by
    intro s hs
    rw [back_h]
    exact hh _ ⟨by linarith [hs.2],by linarith [hs.1]⟩)
  rw [back_h,back_x,neg_neg,hb] at he
  nlinarith [sq_pos_of_neg hx]

lemma directional {A r w t : ℝ} (hl : -r ≤ c.h t) (hx : c.x t ≤ 0) (hw : 0 ≤ w)
    (hw' : w ≤ A - c.h t) : 0 ≤ c.dens A r t + w * (c.x t * c.κ t) := by
  have hb : -1 ≤ c.x t := (abs_le.mp (c.xb _)).1
  have h₁ : 0 ≤ A - c.h t + w * c.x t := by nlinarith
  have h₂ : 0 ≤ r + c.h t - w * c.x t := by nlinarith
  unfold dens
  rw [← c.diff t]
  linarith [mul_nonneg h₁ (c.up0 t),mul_nonneg h₂ (c.dn0 t)]

lemma two_sided {A r w t : ℝ} (hw : 0 ≤ w)
    (hw' : w * |c.x t| ≤ r + c.h t) (hw'' : w * |c.x t| ≤ A - c.h t) :
    0 ≤ c.dens A r t + w * (c.x t * c.κ t) := by
  have he := mul_le_mul_of_nonneg_right (c.dens_lb hw'' hw') (show (0:ℝ) ≤ 1 by norm_num)
  have ha := neg_abs_le (w * (c.x t * c.κ t))
  rw [abs_mul,abs_of_nonneg hw,abs_mul,← mul_assoc] at ha
  linarith

lemma negative_end {a b H r : ℝ} (hab : a ≤ b) (ha : c.h a = H)
    (hb : c.h b = -r) (hr : 0 < r) (hH : 0 < H) (hmin : ∀ t, -r ≤ c.h t) :
    ∃ u ∈ Icc a b, c.h u = 0 ∧ ∀ t ∈ Icc u b, |c.h t| ≤ r := by
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hab c.ch.continuousOn
    (show 0 ∈ Icc (c.h b) (c.h a) by rw [ha,hb]; constructor <;> linarith)
  obtain ⟨u,hu,hu',hmax⟩ := last_point (isClosed_eq c.ch continuous_const) hz.2 hz'
  refine ⟨u,⟨hz.1.trans hu.1,hu.2⟩,hu',fun t ht => abs_le.2 ⟨hmin _,?_⟩⟩
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' ht.2 c.ch.continuousOn
    (show 0 ∈ Icc (c.h b) (c.h t) by rw [hb]; constructor <;> linarith)
  have hw₀ := hmax _ ⟨hu.1.trans (ht.1.trans hw.1),hw.2⟩ hw'
  have he := le_antisymm ht.1 (hw.1.trans hw₀)
  change c.h u = 0 at hu'
  rw [← he,hu'] at hn
  linarith

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

def innerCap (H r t : ℝ) := -(H*r*cap 1 (-t/r))
lemma innerCap_cont (H r : ℝ) : Continuous (innerCap H r) := by
  unfold innerCap
  have := ccap 1
  fun_prop

lemma innerCap_deriv {H r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (-r) 0) :
    ∃ w : ℝ, HasDerivAt (innerCap H r) w t ∧
      (0 < H → 0 ≤ w ∧ w ≤ H ∧
        ∀ x : ℝ, x^2+t^2 ≤ r^2 → w * |x| ≤ H*(r+t)) := by
  let y := -t/r
  have h₀ : 0 < y := div_pos (neg_pos.2 ht.2) hr
  have h₁ : y < 1 := (div_lt_one hr).2 (by linarith [ht.1])
  have he : r*y = -t := mul_div_cancel₀ _ hr.ne'
  have hy : y ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,h₁⟩
  have hs := sqrt_pos.2 (pos_rad hy)
  have hs' := Real.sq_sqrt (pos_rad hy).le
  have hle : 1 - y ≤ √(1-y^2) := by nlinarith [mul_pos h₀ (sub_pos.2 h₁)]
  let w := H*(1-y)/√(1-y^2)
  refine ⟨w,?_,fun hp => ?_⟩
  · have hd := ((dcap 1 hy).comp t ((hasDerivAt_id' t).neg.div_const r))
    convert (hd.const_mul (H*r)).neg using 1 <;> try rfl
    unfold w
    field_simp
  have hw : 0 ≤ w := (div_nonneg (mul_nonneg hp.le (sub_nonneg.2 h₁.le)) hs.le)
  refine ⟨hw,(div_le_iff₀ hs).2 (mul_le_mul_of_nonneg_left hle hp.le),fun x hx => ?_⟩
  have hb : |x| ≤ r*√(1-y^2) := by
    have hrr : (r*√(1-y^2))^2 = r^2-t^2 := by
      rw [mul_pow,hs',mul_sub,mul_one,← mul_pow,he,neg_sq]
    nlinarith [sq_abs x,abs_nonneg x,mul_pos hr hs]
  refine (mul_le_mul_of_nonneg_left hb hw).trans_eq ?_
  unfold w
  field_simp
  nlinarith

namespace Curve
variable (c : Curve)

lemma neg_weak {u b A H r : ℝ} (hub : u ≤ b) (hu : c.h u = 0) (hb : c.h b = -r)
    (hx : c.x b ≤ 0) (hh : ∀ t ∈ Icc u b, |c.h t| ≤ r)
    (hH : 0 < H) (hH' : H ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (hA : H ≤ A)
    (hm : Monotone (c.cost A r)) :
    H*r*(π/2-1) ≤ c.cost A r b - c.cost A r u := by
  obtain ⟨p,q,hup,hpq,hqb,hp,hq,hi⟩ := crossing c.ch hub hu hb (neg_lt_zero.mpr hr)
  have he := weak_rise (f := fun t => c.cost A r t + innerCap H r (c.h t)) hpq.le
    ((c.ccost _ _).add ((innerCap_cont _ _).comp c.ch)) (by
      intro t ht
      have h := hi t ht
      obtain ⟨w,hw,hbnd⟩ := innerCap_deriv (H := H) hr h
      obtain ⟨hw₀,hw₁,hw₂⟩ := hbnd hH
      have hcomp := hw.comp t (c.dh t)
      refine ⟨_,(c.dcost _ _ _).add hcomp,?_⟩
      by_cases hxt : c.x t ≤ 0
      · exact c.directional h.1.le hxt hw₀ (by linarith [h.2])
      have he := c.rad_cap (r := r) (ht.2.le.trans hqb) (lt_of_not_ge hxt) hx
        (fun s hs => hh s ⟨hup.trans (ht.1.le.trans hs.1),hs.2⟩)
      have hwx := hw₂ _ he
      exact c.two_sided hw₀ (by nlinarith [h.1])
        (hwx.trans (by nlinarith [h.2])))
  rw [hp,hq,innerCap,innerCap,neg_zero,zero_div,cap_zero,neg_neg,div_self hr.ne',
    show cap 1 1 = π/2 from G_one] at he
  linarith [hm hup,hm hqb]

lemma neg_strong {u b A H r : ℝ} (hub : u ≤ b) (hu : c.h u = 0) (hb : c.h b = -r)
    (hx : c.x b < 0) (hh : ∀ t ∈ Icc u b, |c.h t| ≤ r)
    (hH : 0 < H) (hr : 0 < r) (hA : H ≤ A) (hm : Monotone (c.cost A r)) :
    H*r+r^2/2 ≤ c.cost A r b - c.cost A r u := by
  obtain ⟨p,q,hup,hpq,hqb,hp,hq,hi⟩ := crossing c.ch hub hu hb (neg_lt_zero.mpr hr)
  have he := weak_rise (f := fun t => c.cost A r t + (H*c.h t - c.h t^2/2)) hpq.le
    ((c.ccost _ _).add ((continuous_const.mul c.ch).sub ((c.ch.pow 2).div_const 2))) (by
      intro t ht
      have h := hi t ht
      have hxt := c.x_negative (ht.2.le.trans hqb) hx hb
        (fun s hs => hh s ⟨hup.trans (ht.1.le.trans hs.1),hs.2⟩)
      refine ⟨_,(c.dcost _ _ _).add (((c.dh t).const_mul H).sub
        (((c.dh t).pow 2).div_const 2)),?_⟩
      convert c.directional (A := A) (w := H - c.h t) h.1.le hxt.le
        (by linarith [h.2]) (by linarith) using 1
      norm_num
      ring)
  rw [hp,hq] at he
  linarith [hm hup,hm hqb]

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- Extra length loss from a descent ending at the most negative support. -/
def bonus (H r x : ℝ) : ℝ :=
  if x < 0 then H*r+r^2/2 else if 0 < x then 0 else H*r*(π/2-1)

lemma bonus_pair {H r x : ℝ} :
    bonus H r x + bonus H r (-x) = if x = 0 then H*r*(π-2) else H*r+r^2/2 := by
  unfold bonus
  rcases lt_trichotomy x 0 with h|h|h
  · rw [if_pos h,if_neg (by linarith : ¬-x < 0), if_pos (by linarith : 0 < -x), if_neg h.ne]
    ring
  · subst x; simp; ring
  · rw [if_neg h.not_gt,if_pos h,if_pos (by linarith : -x < 0),if_neg h.ne']
    ring

lemma loss_algebra {H r P Q L x : ℝ}
    (hp : 2*π ≤ P) (hq : 7/3 ≤ Q) (hH : H ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (h : r*(π*H-2) + bonus H r x + bonus H r (-x) <
      (1-r*(1-H))*P + r*Q - L) : L < 4 + (P+Q) - 2*π := by
  rw [add_assoc,bonus_pair] at h
  have h₁ := mul_le_mul_of_nonneg_left hp (mul_nonneg hr.le (sub_nonneg.2 hH))
  have h₂ := mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hr')
  have h₃ := mul_nonneg hr.le (sub_nonneg.2 hH)
  have hπ : π < 22/7 := by linarith [Real.pi_lt_d2,Real.pi_lt_d4]
  split at h
  · have h₄ := mul_nonneg (sub_nonneg.2 hr') (show 0 ≤ 7/3 - (2*π-4) by linarith)
    linarith
  · have h₄ := mul_nonneg h₃ (show 0 ≤ π-1 by linarith [Real.pi_gt_three])
    have h₅ := mul_nonneg hr.le (show 0 ≤ π - 47/15 by linarith [Real.pi_gt_d2])
    linarith [sq_nonneg (r-1/5)]

namespace Curve

variable (c : Curve)

lemma outer_leg {a b H r : ℝ} (hab : a ≤ b) (ha : c.h a = H) (hb : c.h b = -r)
    (hmax : ∀ t, c.h t ≤ H) (hmin : ∀ t, -r ≤ c.h t)
    (hH : 0 < H) (hH' : H ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    r*(π/2*H-1) + bonus H r (c.x b) <
      c.cost (1-r*(1-H)) r b - c.cost (1-r*(1-H)) r a := by
  let A := 1-r*(1-H)
  have hA : H ≤ A := by unfold A; nlinarith
  have hm := c.cost_mono (fun t => (hmax t).trans hA) hmin
  obtain ⟨u,hu,hu',hh⟩ := c.negative_end hab ha hb hr hH hmin
  have h₁ : r*(π/2*H-1) < c.cost A r u - c.cost A r a := by
    have h := c.charge hm hu.1 ha hu' hH (F := fun t => r*cap H t)
      (continuous_const.mul (ccap H)) (by
        intro t ht
        obtain ⟨hp,hq⟩ := ht
        refine ⟨r*(H-c.h t),mul_pos hr (sub_pos.2 hq),?_,c.dens_lb ?_ ?_⟩
        · rw [mul_div_assoc]
          exact (dcap H ⟨by linarith,hq.trans_le hH'⟩).const_mul r
        · unfold A
          nlinarith
        · nlinarith)
    rw [cap_zero] at h
    have hG : π/2*H ≤ cap H H := G_lower (by linarith) hH'
    linarith [mul_le_mul_of_nonneg_left hG hr.le]
  have h₂ : bonus H r (c.x b) ≤ c.cost A r b - c.cost A r u := by
    unfold bonus
    split
    · next hx => exact c.neg_strong hu.2 hu' hb hx hh hH hr hA hm
    · next hx =>
        split
        · exact sub_nonneg.2 (hm hu.2)
        · next hx' => exact c.neg_weak hu.2 hu' hb (le_of_not_gt hx') hh hH hH' hr hr' hA hm
  exact (add_lt_add_of_lt_of_le h₁ h₂).trans_eq (by unfold A; ring)

theorem outer {a b H r : ℝ} (hab : a ≤ b) (hba : b ≤ a+c.T)
    (ha : c.h a = H) (hb : c.h b = -r)
    (hmax : ∀ t, c.h t ≤ H) (hmin : ∀ t, -r ≤ c.h t)
    (hH : 0 < H) (hH' : H ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : 2*π ≤ c.P) (hq : 7/3 ≤ c.Q) : c.L < 4 + c.K - 2*π := by
  rw [← c.total_abs]
  apply loss_algebra (x := c.x b) hp hq hH' hr hr'
  have h₁ := c.outer_leg hab ha hb hmax hmin hH hH' hr hr'
  have h₂ := c.back.outer_leg (neg_le_neg hba)
    (show c.back.h (-(a+c.T)) = H by rw [back_h,neg_neg,c.perh a,ha])
    (show c.back.h (-b) = -r by rw [back_h,neg_neg,hb])
    (fun t => by rw [back_h]; exact hmax _) (fun t => by rw [back_h]; exact hmin _) hH hH' hr hr'
  rw [back_cost,back_cost,back_x,neg_neg,neg_neg] at h₂
  linarith [c.cost_per (1-r*(1-H)) r a]

theorem large_reverse (h1 : c.turn = 1) (hL : 2*π < c.L) (hK : c.K ≤ 4*π)
    (hq : 7/3 ≤ c.Q) : c.L < 4 + c.K - 2*π := by
  have hs := c.total_signed
  rw [h1,Int.cast_one,mul_one] at hs
  obtain ⟨a,b,hab,hba,ha,hb⟩ := c.extrema
  have hm : 0 < c.h a := by
    by_contra! hn
    have hu := c.cost0 (fun t => (ha t).trans hn) (fun t => (abs_le.mp (c.hb t)).1)
    linarith [c.total_abs,pi_pos]
  by_cases hb' : 0 ≤ c.h b
  · have hu := c.cost0 (fun t => (abs_le.mp (c.hb t)).2)
      (r := 0) (fun t => by rw [neg_zero]; exact hb'.trans (hb t))
    linarith [c.total_abs,pi_lt_d4]
  exact c.outer (r := -c.h b) hab hba rfl (by rw [neg_neg]) ha
    (by simpa using hb) hm (abs_le.mp (c.hb a)).2 (by linarith)
    (by linarith [(abs_le.mp (c.hb b)).1]) (by linarith) hq

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! The previous maximum and the following minimum of the tangent angle. -/

theorem continuous_squeeze_inc {f g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ a b, a ≤ b → f a ≤ f b ∧ f b - f a ≤ g b - g a) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ)))
    (tendsto_iff_dist_tendsto_zero.mp (hg.tendsto t)) (fun _ => dist_nonneg)
  intro u
  simp only [Real.dist_eq]
  rcases le_total t u with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr (h _ _ ht).1)]
    exact (h _ _ ht).2.trans (le_abs_self _)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h _ _ ht).1), abs_sub_comm (g u)]
    exact (h _ _ ht).2.trans (le_abs_self _)

lemma right_propagate {F : ℝ → ℝ} {a b : ℝ} (hf : Continuous F) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ∃ v ∈ Ioc t b, F v ≤ F t) : F b ≤ F a := by
  rcases hab.eq_or_lt with he|hl
  · rw [he]
  have hs : Ioo a b ⊆ {t | F b ≤ F t} := by
    intro t ht
    obtain ⟨u,hu,h₁,hmax⟩ := last_point (isClosed_le hf continuous_const)
      ht.2.le (show F t ≤ F t from le_rfl)
    change F u ≤ F t at h₁
    rcases hu.2.eq_or_lt with he|hu'
    · exact he ▸ h₁
    obtain ⟨v,hv,hv'⟩ := h u ⟨ht.1.trans_le hu.1,hu'⟩
    exact (hv.1.not_ge (hmax _ ⟨hu.1.trans hv.1.le,hv.2⟩ (hv'.trans h₁))).elim
  have hi := closure_minimal hs (isClosed_le continuous_const hf)
  rw [closure_Ioo hl.ne] at hi
  exact hi (left_mem_Icc.2 hab)

namespace Curve
variable (c : Curve)

lemma angle_int (t : ℝ) (z : ℤ) :
    c.θ (t + z • c.T) = c.θ t + (z:ℝ) * (2*π*c.turn) := by
  let f : ℝ → ℝ := fun u => c.θ u - (2*π*c.turn) / c.T * u
  have hT := c.period_pos.ne'
  have hf : Periodic f c.T := by
    intro u
    unfold f
    rw [c.angle]
    field_simp
    ring
  have h := hf.zsmul z t
  change c.θ _ - _ = c.θ _ - _ at h
  rw [zsmul_eq_mul] at h ⊢
  field_simp at h
  apply (mul_right_cancel₀ hT)
  linarith

lemma past_max (h1 : c.turn = 1) (t : ℝ) :
    ∃ u, u ≤ t ∧ ∀ s, s ≤ t → c.θ s ≤ c.θ u := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show t - c.T ≤ t by linarith [c.period_pos])) c.cθ.continuousOn
  refine ⟨u,hu.2,fun s hs => ?_⟩
  rcases hs.eq_or_lt with he|hl
  · subst s
    exact hmax (right_mem_Icc.2 (by linarith [c.period_pos]))
  obtain ⟨w,hw,z,he⟩ := in_period c.period_pos (t-c.T) s
  rw [sub_add_cancel] at hw
  have h₀ : z ≤ 0 := by
    by_contra! hn
    have hz : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
    rw [zsmul_eq_mul] at he
    nlinarith [hw.1,c.period_pos]
  rw [he,c.angle_int,h1,Int.cast_one,mul_one]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast h₀) (by positivity))).trans (hmax hw)

structure Envelopes where
  M : ℝ → ℝ
  m : ℝ → ℝ
  past : ∀ t, ∃ s ≤ t, M t = c.θ s
  future : ∀ t, ∃ s ≥ t, m t = c.θ s
  upper : ∀ {s t}, s ≤ t → c.θ s ≤ M t
  lower : ∀ {s t}, t ≤ s → m t ≤ c.θ s

lemma hasEnvelopes (h1 : c.turn = 1) : Nonempty c.Envelopes := by
  choose u hu hu' using c.past_max h1
  choose v hv hv' using c.back.past_max h1
  exact ⟨⟨fun t => c.θ (u t), fun t => c.θ (-v (-t)),
    fun t => ⟨_,hu t,rfl⟩,fun t => ⟨_,by linarith [hv (-t)],rfl⟩,
    fun {s t} h => hu' t s h, fun {s t} h => by
      have he := hv' (-t) (-s) (neg_le_neg h)
      change -c.θ (- -s) ≤ -c.θ (-v (-t)) at he
      rw [neg_neg] at he
      exact neg_le_neg_iff.1 he⟩⟩

lemma theta_inc {s t : ℝ} (h : s ≤ t) : c.θ t - c.θ s ≤ acc c.up t - acc c.up s := by
  linarith [c.signed s t,c.dnMono h]

namespace Envelopes
variable {c : Curve} (e : c.Envelopes)

lemma M_inc (s t : ℝ) (h : s ≤ t) : e.M s ≤ e.M t ∧
    e.M t - e.M s ≤ acc c.up t - acc c.up s := by
  obtain ⟨u,hu,hu'⟩ := e.past s
  obtain ⟨v,hv,hv'⟩ := e.past t
  refine ⟨hu'.trans_le (e.upper (hu.trans h)),?_⟩
  rw [hv']
  rcases le_total v s with hvs|hsv
  · linarith [e.upper hvs,c.upMono h]
  · linarith [e.upper (le_refl s),c.theta_inc hsv,c.upMono hv]

lemma m_inc (s t : ℝ) (h : s ≤ t) : e.m s ≤ e.m t ∧
    e.m t - e.m s ≤ acc c.up t - acc c.up s := by
  obtain ⟨u,hu,hu'⟩ := e.future s
  obtain ⟨v,hv,hv'⟩ := e.future t
  refine ⟨(e.lower (h.trans hv)).trans_eq hv'.symm,?_⟩
  rw [hu']
  rcases le_total t u with htu|hut
  · linarith [e.lower htu,c.upMono h]
  · linarith [e.lower (le_refl t),c.theta_inc hut,c.upMono hu]

lemma cM : Continuous e.M := continuous_squeeze_inc (cacc c.cup) e.M_inc
lemma cm : Continuous e.m := continuous_squeeze_inc (cacc c.cup) e.m_inc

lemma perM (t : ℝ) : e.M (t+c.T) = e.M t + 2*π*c.turn := by
  obtain ⟨u,hu,hu'⟩ := e.past t
  obtain ⟨v,hv,hv'⟩ := e.past (t+c.T)
  have h₁ := e.upper (show u+c.T ≤ t+c.T by linarith)
  have h₂ := e.upper (show v-c.T ≤ t by linarith)
  have h₃ := c.angle (v-c.T)
  rw [sub_add_cancel] at h₃
  rw [c.angle] at h₁
  linarith

lemma perm (t : ℝ) : e.m (t+c.T) = e.m t + 2*π*c.turn := by
  obtain ⟨u,hu,hu'⟩ := e.future t
  obtain ⟨v,hv,hv'⟩ := e.future (t+c.T)
  have h₁ := e.lower (show t+c.T ≤ u+c.T by linarith)
  have h₂ := e.lower (show t ≤ v-c.T by linarith)
  have h₃ := c.angle (v-c.T)
  rw [sub_add_cancel] at h₃
  rw [c.angle] at h₁
  linarith

end Envelopes

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Curve.Envelopes

variable {c : Curve} (e : c.Envelopes)

def good : Set ℝ := {t | e.M t = c.θ t ∧ e.m t = c.θ t}

lemma closed_good : IsClosed e.good :=
  (isClosed_eq e.cM c.cθ).inter (isClosed_eq e.cm c.cθ)
lemma shift_good {t : ℝ} (ht : t ∈ e.good) : t+c.T ∈ e.good := by
  change e.M (t+c.T) = _ ∧ e.m (t+c.T) = _
  rw [e.perM,e.perm,c.angle,ht.1,ht.2]
  exact ⟨rfl,rfl⟩

lemma between {a b : ℝ} (ha : a ∈ e.good) (hb : b ∈ e.good) {t : ℝ}
    (ht : t ∈ Icc a b) : c.θ t ∈ Icc (c.θ a) (c.θ b) :=
  ⟨ha.2.ge.trans (e.lower ht.1), (e.upper ht.2).trans_eq hb.1⟩

lemma bad_rise {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, t ∉ e.good) :
    e.M b + e.m b - acc c.up b ≤ e.M a + e.m a - acc c.up a := by
  apply right_propagate (F := fun t => e.M t + e.m t - acc c.up t)
    ((e.cM.add e.cm).sub (cacc c.cup)) hab
  intro t ht
  by_cases hm : e.m t = c.θ t
  · have hM : c.θ t < e.M t := (e.upper (le_refl t)).lt_of_ne
      (fun he => h t ht ⟨he.symm,hm⟩)
    obtain ⟨δ,hδ,hlo⟩ := Metric.eventually_nhds_iff.mp (c.cθ.continuousAt.eventually
      (gt_mem_nhds hM))
    let v := min b (t+δ/2)
    have hv : t < v := lt_min ht.2 (by linarith)
    refine ⟨v,⟨hv,min_le_left _ _⟩,?_⟩
    obtain ⟨u,hu,hu'⟩ := e.past v
    have hu₀ : u ≤ t := by
      by_contra! hu₁
      have hd : dist u t < δ := by
        rw [Real.dist_eq,abs_of_pos (sub_pos.2 hu₁)]
        linarith [hu.trans (min_le_right b (t+δ/2))]
      have hθ : c.θ u < e.M t := hlo hd
      linarith [(e.M_inc _ _ hv.le).1]
    linarith [(e.m_inc _ _ hv.le).2,e.upper hu₀]
  · obtain ⟨u,hu,hu'⟩ := e.future t
    have ht' : t < u := hu.lt_of_ne (fun htu => by subst u; exact hm hu')
    let v := min b u
    have hv : t < v := lt_min ht.2 ht'
    refine ⟨v,⟨hv,min_le_left _ _⟩,?_⟩
    have h₁ := e.lower (show v ≤ u from min_le_right _ _)
    linarith [(e.M_inc _ _ hv.le).2]

lemma good_exists (h1 : c.turn = 1) (hq : c.Q < 2*π) :
    ∃ a, a ∈ e.good := by
  by_contra! hn
  have he := e.bad_rise (show 0 ≤ 0+c.T by linarith [c.period_pos]) (fun t _ => hn t)
  rw [e.perM,e.perm,h1,Int.cast_one,mul_one] at he
  have hs := c.total_signed
  rw [h1,Int.cast_one,mul_one] at hs
  linarith [c.upPer 0]

lemma gap_width {a b : ℝ} (ha : a ∈ e.good) (hb : b ∈ e.good) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, t ∉ e.good) : c.θ b - c.θ a ≤ acc c.dn b - acc c.dn a := by
  have he := e.bad_rise hab h
  rw [ha.1,ha.2,hb.1,hb.2] at he
  linarith [c.signed a b]

end Curve.Envelopes

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Trigonometric bounds for the excursions between contact times. -/

lemma cutoff_lt : (7:ℝ)/6 < π/2 := by linarith [pi_gt_three]

lemma cos_cutoff {x : ℝ} (h : x ∈ Icc (0:ℝ) (7/6)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos], h.2.trans_lt cutoff_lt⟩

lemma tan_conv : ConvexOn ℝ (Icc (0:ℝ) (7/6)) tan := by
  have hd : DifferentiableOn ℝ tan (Icc (0:ℝ) (7/6)) := fun _ h =>
    (hasDerivAt_tan (cos_cutoff h).ne').differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hd.continuousOn (hd.mono interior_subset)
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  have hc := cos_le_cos_of_nonneg_of_le_pi hx'.1 (by linarith [hy'.2,pi_gt_three]) hxy
  rw [(hasDerivAt_tan (cos_cutoff hx').ne').deriv, (hasDerivAt_tan (cos_cutoff hy').ne').deriv]
  exact one_div_le_one_div_of_le (pow_pos (cos_cutoff hy') 2)
    (pow_le_pow_left₀ (cos_cutoff hy').le hc 2)

lemma tan_linear {x y z d m : ℝ} (hx : 0 ≤ x) (hy : y ≤ 7/6)
    (hxz : x ≤ z) (hzy : z ≤ y) (h₁ : tan x ≤ d+m*x) (h₂ : tan y ≤ d+m*y) :
    tan z ≤ d+m*z := by
  rcases (hxz.trans hzy).eq_or_lt with he|hl
  · rwa [show z = x by linarith]
  let a := (y-z)/(y-x)
  let b := (z-x)/(y-x)
  have hp := sub_pos.2 hl
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hzy) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hxz) hp.le
  have hsum : a+b=1 := by unfold a b; field_simp; ring
  have hz : a*x+b*y=z := by unfold a b; field_simp; ring
  have hh := tan_conv.2 (show x ∈ Icc (0:ℝ) (7/6) from ⟨hx,hl.le.trans hy⟩)
    (show y ∈ Icc (0:ℝ) (7/6) from ⟨hx.trans hl.le,hy⟩) ha hb hsum
  simp only [smul_eq_mul,hz] at hh
  exact (hh.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
    (mul_le_mul_of_nonneg_left h₂ hb))).trans_eq (by
      linear_combination d*hsum + m*hz)

lemma tan_cutoff : tan ((7:ℝ)/6) ≤ 47/20 := by
  let x := 7/6 - π/3
  have hx : 0 ≤ x := by unfold x; linarith [pi_lt_d4]
  have hx' : x ≤ 3/25 := by unfold x; linarith [pi_gt_d2]
  have hsin := (sin_le hx).trans hx'
  have hcos : (124:ℝ)/125 ≤ cos x := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hs : √3 ≤ (1733:ℝ)/1000 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]
  have h₁ := mul_le_mul_of_nonneg_right
    (show (1234:ℝ)/100 ≤ 47 - 20*√3 by linarith) (show 0 ≤ cos x by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hsin (show (0:ℝ) ≤ 20+47*√3 by positivity)
  rw [tan_eq_sin_div_cos, div_le_iff₀ (cos_cutoff ⟨by norm_num,le_rfl⟩),
    show (7:ℝ)/6 = π/3+x by unfold x; ring, sin_add,cos_add,sin_pi_div_three,cos_pi_div_three]
  linarith

lemma small_cut {b : ℝ} (hl : π/2 ≤ b) (hu : b ≤ 7/3) :
    2*π-b+2*tan (b/2) ≤ 4+2*b := by
  have h := tan_linear (x := π/4) (y := 7/6) (z := b/2) (d := 2-π) (m := 3)
    (by positivity) le_rfl (by linarith) (by linarith)
    (by rw [tan_pi_div_four]; linarith [pi_lt_d4]) (by linarith [pi_lt_d4,tan_cutoff])
  linarith

def extra (b : ℝ) := 2*tan (b/2)/b - 1

lemma extra_eq {b : ℝ} (hb : 0 < b) : extra b * b = 2*tan (b/2)-b := by
  unfold extra
  rw [sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]

lemma extra_pos {b : ℝ} (hb : 0 < b) (hu : b ≤ 7/3) : 0 ≤ extra b := by
  have ht := le_tan (show 0 ≤ b/2 by positivity) (by linarith [cutoff_lt])
  unfold extra
  rw [sub_nonneg,le_div_iff₀ hb]
  linarith

lemma extra_gap {b d q : ℝ} (hb : 0 < b) (hu : b ≤ 7/3) (hd : 0 ≤ d)
    (hdq : d ≤ q) (hqb : q ≤ b) : 2*tan (d/2) ≤ d + extra b*q := by
  have hh := tan_linear (x := 0) (y := b/2) (z := d/2) (d := 0) (m := extra b+1)
    le_rfl (by linarith) (by linarith) (by linarith) (by simp)
    (by linarith [extra_eq hb])
  linarith [mul_le_mul_of_nonneg_left hdq (extra_pos hb hu)]

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Comparison on a closed set. A strictly decreasing comparison on the
complementary intervals suffices, even for infinitely many intervals. -/

lemma right_drop {F : ℝ → ℝ} {t d : ℝ} (hd : HasDerivAt F d t) (hn : d < 0) :
    ∃ v > t, ∀ s ∈ Ioo t v, F s < F t := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t)
  obtain ⟨v,hv,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h (gt_mem_nhds hn))
  refine ⟨v,hv,fun s hs => ?_⟩
  have h₁ : slope F t s < 0 := h' hs
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hs.1)] at h₁
  linarith

theorem contact_le {S : Set ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hS : IsClosed S) (hF : Continuous F)
    (hd : ∀ t ∈ S, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0)
    (hab : a ≤ b) (ha : a ∈ S) (hb : b ∈ S)
    (hg : ∀ u v, a ≤ u → v ≤ b → u < v → u ∈ S → v ∈ S →
      (∀ t ∈ Ioo u v, t ∉ S) → F v < F u) : F b ≤ F a := by
  by_contra! h
  have hab' := hab.lt_of_ne (by rintro rfl; exact lt_irrefl _ h)
  let ε := (F b - F a)/(2*(b-a))
  have hε : 0 < ε := div_pos (sub_pos.2 h) (by linarith)
  let G := fun t => F t - ε*t
  have hG : Continuous G := hF.sub (continuous_const.mul continuous_id)
  obtain ⟨u,hu,hmin⟩ := (isCompact_Icc.inter_right hS).exists_isMinOn
    ⟨a,left_mem_Icc.2 hab,ha⟩ hG.continuousOn
  have h₀ : G u ≤ G a := hmin ⟨left_mem_Icc.2 hab,ha⟩
  have hub : u < b := hu.1.2.lt_of_ne (by
    intro he
    have hmul : ε*(2*(b-a)) = F b - F a :=
      div_mul_cancel₀ _ (by linarith : (2*(b-a)) ≠ 0)
    rw [he] at h₀
    unfold G at h₀
    linarith)
  obtain ⟨d,hd',hd0⟩ := hd u hu.2
  obtain ⟨v,hv,hv'⟩ := right_drop (F := G)
    (hd'.sub ((hasDerivAt_id' u).const_mul ε)) (by linarith)
  obtain ⟨w,hw,hw',hfirst⟩ := first_point hS (min_le_left b ((u+v)/2)) hb
  have hu' : u < min b ((u+v)/2) := lt_min hub (by linarith)
  have huw := hu'.trans_le hw.1
  have hw₀ : G u ≤ G w := hmin ⟨⟨hu.1.1.trans huw.le,hw.2⟩,hw'⟩
  have hgap : ∀ t ∈ Ioo u w, t ∉ S := by
    intro t ht ht'
    by_cases htv : t < v
    · have h₁ : G u ≤ G t := hmin
        ⟨⟨hu.1.1.trans ht.1.le,ht.2.le.trans hw.2⟩,ht'⟩
      exact (hv' t ⟨ht.1,htv⟩).not_ge h₁
    exact ht.2.not_ge (hfirst _ ⟨(min_le_right _ _).trans (by linarith),
      ht.2.le.trans hw.2⟩ ht')
  have hlt := hg u w hu.1.1 hw.2 huw hu.2 hw' hgap
  unfold G at hw₀
  linarith [mul_lt_mul_of_pos_left huw hε]

theorem contact_lt {S : Set ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hS : IsClosed S) (hF : Continuous F)
    (hd : ∀ t ∈ S, ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0)
    (_hab : a ≤ b) (ha : a ∈ S) (hb : b ∈ S)
    (hg : ∀ u v, a ≤ u → v ≤ b → u < v → u ∈ S → v ∈ S →
      (∀ t ∈ Ioo u v, t ∉ S) → F v < F u)
    (hex : ∃ t ∈ Icc a b, t ∉ S) : F b < F a := by
  obtain ⟨t,ht,ht'⟩ := hex
  obtain ⟨u,hu,hu',hmax⟩ := last_point hS ht.1 ha
  obtain ⟨v,hv,hv',hmin⟩ := first_point hS ht.2 hb
  have huv := (hu.2.lt_of_ne (by rintro rfl; contradiction)).trans_le hv.1
  have h₁ := contact_le hS hF hd hu.1 ha hu' (fun x y hx hy =>
    hg x y hx (hy.trans (hu.2.trans ht.2)))
  have h₂ := contact_le hS hF hd hv.2 hv' hb (fun x y hx hy =>
    hg x y ((ht.1.trans hv.1).trans hx) hy)
  have h₃ := hg u v hu.1 hv.2 huv hu' hv' (by
    intro s hs hs'
    rcases le_total s t with h|h
    · exact hs.1.not_ge (hmax _ ⟨hu.1.trans hs.1.le,h⟩ hs')
    · exact hs.2.not_ge (hmin _ ⟨h,hs.2.le.trans hv.2⟩ hs'))
  exact h₂.trans_lt (h₃.trans_le h₁)

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Curve

variable (c : Curve)

/-! Project onto the direction halfway between two contact angles. -/
def projection (w t : ℝ) := c.X t * cos w + c.Y t * sin w

lemma proj_frame (w t : ℝ) :
    c.projection w t = c.x t * cos (c.θ t-w) + c.h t * sin (c.θ t-w) := by
  unfold projection x h
  rw [cos_sub,sin_sub]
  linear_combination -(c.X t * cos w + c.Y t * sin w) * sin_sq_add_cos_sq (c.θ t)

lemma dproj (w t : ℝ) : HasDerivAt (c.projection w) (c.v t * cos (c.θ t-w)) t := by
  convert ((c.velX t).mul_const (cos w)).add ((c.velY t).mul_const (sin w)) using 1 <;> try rfl
  rw [cos_sub]
  ring

lemma proj_gap {a b w d : ℝ} (hab : a < b) (ha : c.θ a = w-d) (hb : c.θ b = w+d)
    (hi : ∀ t ∈ Icc a b, c.θ t ∈ Icc (w-d) (w+d))
    (hd : 0 < d) (hu : d < π/2) :
    acc c.v b - acc c.v a < c.x b - c.x a + 2*tan d := by
  have hd' : d ≤ π := by linarith [pi_pos]
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hab.le c.cθ.continuousOn
    (show w ∈ Icc (c.θ a) (c.θ b) by rw [ha,hb]; constructor <;> linarith)
  have hc : Continuous (fun t => c.v t * cos (c.θ t - w)) :=
    c.cv.mul (continuous_cos.comp (c.cθ.sub continuous_const))
  have hle (t : ℝ) (ht : t ∈ Icc a b) : cos d * c.v t ≤ c.v t * cos (c.θ t-w) := by
    obtain ⟨h₀,h₁⟩ := hi t ht
    have hh := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (c.θ t-w)) hd'
      (abs_le.2 ⟨by linarith,by linarith⟩)
    rw [cos_abs] at hh
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hh (c.speed_pos t).le
  have hlt : cos d*c.v s < c.v s*cos (c.θ s-w) := by
    rw [hs',sub_self,mul_comm]
    exact mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi le_rfl hd' hd) (c.speed_pos s)
  have he := integral_strict (f := fun t => cos d * c.v t) hab (continuous_const.mul c.cv) hc hle ⟨s,hs,hlt⟩
  rw [intervalIntegral.integral_const_mul,← acc_diff c.cv,ftc (c.dproj w) hc,
    c.proj_frame w b,c.proj_frame w a,ha,hb, add_sub_cancel_left,
    show w-d-w = -d by ring, cos_neg,sin_neg] at he
  have hcos : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hu⟩
  have hsin := sin_nonneg_of_nonneg_of_le_pi hd.le hd'
  have htan : tan d * cos d = sin d := by
    rw [tan_eq_sin_div_cos,div_mul_cancel₀ _ hcos.ne']
  apply lt_of_mul_lt_mul_left _ hcos.le
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp (c.hb a)).2 hsin,
    mul_le_mul_of_nonneg_right (abs_le.mp (c.hb b)).2 hsin]

namespace Envelopes

variable {c : Curve} (e : c.Envelopes)

lemma good_deriv {t : ℝ} (ht : t ∈ e.good) : 0 ≤ c.κ t := by
  by_contra! hn
  obtain ⟨v,hv,hv'⟩ := right_drop (c.dθ t) hn
  obtain ⟨s,hs₁,hs₂⟩ := exists_between hv
  have hu := e.lower hs₁.le
  rw [ht.2] at hu
  exact (hv' _ ⟨hs₁,hs₂⟩).not_ge hu

lemma gap_pos {a b : ℝ} (ha : a ∈ e.good) (hb : b ∈ e.good) (hab : a < b)
    (hg : ∀ t ∈ Ioo a b, t ∉ e.good) : c.θ a < c.θ b := by
  obtain ⟨t,h₁,h₂⟩ := exists_between hab
  by_contra! hn
  have hθ := e.between ha hb (show t ∈ Icc a b from ⟨h₁.le,h₂.le⟩)
  apply hg t ⟨h₁,h₂⟩
  have hM := (e.M_inc _ _ h₂.le).1
  have hm := (e.m_inc _ _ h₁.le).1
  rw [hb.1] at hM
  rw [ha.2] at hm
  exact ⟨le_antisymm (by linarith [hθ.1]) (e.upper le_rfl),
    le_antisymm (e.lower le_rfl) (by linarith [hθ.2])⟩

end Envelopes

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Curve

variable (c : Curve)

def saving (t : ℝ) := acc c.v t - c.x t - c.θ t - extra c.Q * acc c.dn t

lemma csaving : Continuous c.saving :=
  (((cacc c.cv).sub c.cx).sub c.cθ).sub (continuous_const.mul (cacc c.cdn))

lemma dsaving {t : ℝ} (ht : 0 ≤ c.κ t) :
    ∃ d : ℝ, HasDerivAt c.saving d t ∧ d ≤ 0 := by
  refine ⟨_,(((dacc c.cv t).sub (c.dx t)).sub (c.dθ t)).sub
    ((dacc c.cdn t).const_mul (extra c.Q)),?_⟩
  rw [show c.dn t = 0 from max_eq_right (neg_nonpos.2 ht)]
  nlinarith [(abs_le.mp (c.hb t)).2]

lemma gap_saving (e : c.Envelopes) {u v : ℝ} (hu : u ∈ e.good) (hv : v ∈ e.good)
    (huv : u < v) (hg : ∀ t ∈ Ioo u v, t ∉ e.good)
    (hq : 0 < c.Q) (hq' : c.Q ≤ 7/3) (hw : v ≤ u + c.T) : c.saving v < c.saving u := by
  let d := (c.θ v - c.θ u)/2
  let w := (c.θ v + c.θ u)/2
  have h₀ := e.gap_pos hu hv huv hg
  have h₁ := e.gap_width hu hv huv.le hg
  have h₂ : acc c.dn v - acc c.dn u ≤ c.Q := by linarith [c.dnMono hw,c.dnPer u]
  have h₃ := extra_gap hq hq' (by linarith) h₁ h₂
  have ha : c.θ u = w-d := by unfold w d; ring
  have hb : c.θ v = w+d := by unfold w d; ring
  have hp := c.proj_gap huv ha hb (fun t ht => by rw [← ha,← hb]; exact e.between hu hv ht)
    (by unfold d; linarith) (by unfold d; linarith [cutoff_lt])
  unfold saving
  unfold d at hp
  linarith

theorem small_reverse (h1 : c.turn = 1) (hq : 0 < c.Q) (hq' : c.Q ≤ 7/3) :
    c.L < 2*π - c.Q + 2*tan (c.Q/2) := by
  obtain ⟨e⟩ := c.hasEnvelopes h1
  obtain ⟨a,ha⟩ := e.good_exists h1 (by linarith [pi_gt_three])
  have hex : ∃ t ∈ Icc a (a+c.T), t ∉ e.good := by
    by_contra! hn
    have hzero : (∫ t in a..a+c.T, c.dn t) = 0 := by
      calc
        _ = ∫ _t in a..a+c.T, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (show a ≤ a+c.T by linarith [c.period_pos])] at ht
          exact max_eq_right (neg_nonpos.mpr (e.good_deriv (hn t ht)))
        _ = 0 := intervalIntegral.integral_zero
    rw [whole_period c.perDn] at hzero
    exact hq.ne' hzero
  have h := contact_lt e.closed_good c.csaving (fun _ ht => c.dsaving (e.good_deriv ht))
    (by linarith [c.period_pos] : a ≤ a+c.T) ha (e.shift_good ha)
    (fun u v hu hv huv h₁ h₂ hg => c.gap_saving e h₁ h₂ huv hg hq hq' (by linarith)) hex
  unfold saving at h
  rw [c.perx a,c.angle,h1,Int.cast_one] at h
  have he : extra c.Q * acc c.dn (a+c.T) - extra c.Q * acc c.dn a =
      2*tan (c.Q/2)-c.Q := by
    rw [← mul_sub,c.dnPer,extra_eq hq]
  linarith [c.vper a]

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- Length condition for an amount b of additional turning. -/
def fits (L b : ℝ) := L < 4 + 2*b ∨ (b < π/2 ∧ L < 2*π-b+2*tan (b/2))

def twice (c : Curve) :=
  (c.turn = 2 ∧ ∀ t, 0 ≤ deriv c.θ t) ∨ (c.turn = -2 ∧ ∀ t, deriv c.θ t ≤ 0)

lemma twice_total {c : Curve} (ht : twice c) : c.K = 4*π := by
  have hs := c.total_signed
  rcases ht with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [h] at hs
    norm_num at hs
    linarith [c.total_abs,c.no_dn.2 h']
  · rw [h] at hs
    norm_num at hs
    linarith [c.total_abs,c.no_up.2 h']

namespace Curve
variable (c : Curve)

lemma one_index (h1 : c.turn = 1) (hL : 2*π < c.L) (hK : c.K ≤ 4*π) :
    fits c.L ((c.K-2*π)/2) := by
  have hs := c.total_signed
  rw [h1,Int.cast_one] at hs
  have hq : 0 < c.Q := by linarith [c.total_abs,c.length_le]
  rw [show (c.K-2*π)/2 = c.Q by linarith [c.total_abs]]
  rcases le_total c.Q (7/3) with hq'|hq'
  · have h := c.small_reverse h1 hq hq'
    rcases lt_or_ge c.Q (π/2) with hlt|hle
    · exact Or.inr ⟨hlt,h⟩
    · exact Or.inl (h.trans_le (small_cut hle hq'))
  · exact Or.inl (by linarith [c.large_reverse h1 hL hK hq', c.total_abs])

theorem classify (hL : 2*π < c.L) (hK : c.K ≤ 4*π) :
    twice c ∨ ∃ b : ℝ, 0 < b ∧ b ≤ π ∧ c.K = 2*π+2*b ∧ fits c.L b := by
  have hs := c.total_signed
  have h₁ : (-2:ℝ) ≤ c.turn := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*π by positivity)
    linarith [c.total_abs,c.P0]
  have h₂ : (c.turn : ℝ) ≤ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*π by positivity)
    linarith [c.total_abs,c.Q0]
  have h₃ : -2 ≤ c.turn := by exact_mod_cast h₁
  have h₄ : c.turn ≤ 2 := by exact_mod_cast h₂
  by_cases hp : c.turn = 2
  · rw [hp] at hs
    norm_num at hs
    exact Or.inl (Or.inl ⟨hp,c.no_dn.1 (by linarith [c.Q0,c.total_abs])⟩)
  by_cases hn : c.turn = -2
  · rw [hn] at hs
    norm_num at hs
    exact Or.inl (Or.inr ⟨hn,c.no_up.1 (by linarith [c.P0,c.total_abs])⟩)
  refine Or.inr ⟨(c.K-2*π)/2, by linarith [c.length_le], by linarith, by ring,?_⟩
  rcases (show c.turn = -1 ∨ c.turn = 0 ∨ c.turn = 1 by omega) with ht|ht|ht
  · rw [← c.mirror_L,← c.mirror_K]
    exact c.mirror.one_index (by change -c.turn = 1; omega) (by rwa [mirror_L])
      (by rwa [mirror_K])
  · exact Or.inl (by linarith [c.zero_index ht hL])
  · exact c.one_index ht hL hK

end Curve

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## Realization

First work with paths that can stop. Each path has a constant state near its
endpoints. Concatenating these paths keeps the parametrization smooth. -/

structure Pose where
  x : ℝ
  y : ℝ
  φ : ℝ

structure Trip (A B : Pose) (L K : ℝ) where
  T : ℝ
  tpos : 0 < T
  X : ℝ → ℝ
  Y : ℝ → ℝ
  θ : ℝ → ℝ
  v : ℝ → ℝ
  aSmooth : ContDiff ℝ ∞ θ
  vSmooth : ContDiff ℝ ∞ v
  vNonneg : ∀ t, 0 ≤ v t
  velX : ∀ t, HasDerivAt X (v t * cos (θ t)) t
  velY : ∀ t, HasDerivAt Y (v t * sin (θ t)) t
  disk : ∀ t, X t ^ 2 + Y t ^ 2 ≤ 1
  start : ∀ t, t < 1 → X t = A.x ∧ Y t = A.y ∧ θ t = A.φ ∧ v t = 0
  finish : ∀ t, T-1 < t → X t = B.x ∧ Y t = B.y ∧ θ t = B.φ ∧ v t = 0
  len : (∫ t in (0:ℝ)..T, v t) = L
  turn : (∫ t in (0:ℝ)..T, |deriv θ t|) = K

def splice (T : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t ≤ T then f t else g (t-T)

structure JoinAt (T : ℝ) (f g : ℝ → ℝ) : Prop where
  glue : ∀ s, T-1 < s → s < T+1 → f s = g (s-T)

namespace JoinAt
variable {T : ℝ} {f g : ℝ → ℝ} (h : JoinAt T f g)
include h

lemma left {t : ℝ} (ht : t ≤ T) : splice T f g =ᶠ[𝓝 t] f := by
  filter_upwards [gt_mem_nhds (show t < T+1 by linarith)] with s hs
  change s < T+1 at hs
  unfold splice
  split
  · rfl
  · next hn => exact (h.glue _ (by linarith) hs).symm

lemma right {t : ℝ} (ht : T ≤ t) : splice T f g =ᶠ[𝓝 t] fun s => g (s-T) := by
  filter_upwards [lt_mem_nhds (show T-1 < t by linarith)] with s hs
  change T-1 < s at hs
  unfold splice
  split
  · next hn => exact h.glue _ hs (by linarith)
  · rfl

lemma smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (splice T f g) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases le_total t T with ht | ht
  · exact hf.contDiffAt.congr_of_eventuallyEq (h.left ht)
  · have hc : ContDiff ℝ ∞ (fun x : ℝ => g (x-T)) :=
      hg.comp (contDiff_id.sub contDiff_const)
    exact hc.contDiffAt.congr_of_eventuallyEq (h.right ht)

lemma dleft {t : ℝ} (ht : t ≤ T) : deriv (splice T f g) t = deriv f t :=
  (h.left ht).deriv_eq

lemma dright {t : ℝ} (ht : T ≤ t) : deriv (splice T f g) t = deriv g (t-T) := by
  rw [(h.right ht).deriv_eq,deriv_comp_sub_const]

end JoinAt

lemma split_int {T S : ℝ} {f g h : ℝ → ℝ} (hT : 0 < T) (hS : 0 < S)
    (hf : Continuous f) (hl : ∀ t, t ≤ T → f t = g t) (hr : ∀ t, T ≤ t → f t = h (t-T)) :
    (∫ t in (0:ℝ)..T+S, f t) = (∫ t in (0:ℝ)..T, g t) + ∫ t in (0:ℝ)..S, h t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T (T+S))]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun t ht => hl _ ht.2
  · calc
      _ = ∫ t in T..T+S, h (t-T) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by linarith : T ≤ T+S)]
        exact fun t ht => hr _ ht.1
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left]

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Trip

variable {A B C : Pose} {L K M N : ℝ}

def Live (p : Trip A B L K) := ∃ t ∈ Ioo 0 p.T, 0 < p.v t ∧ deriv p.θ t ≠ 0

variable (p : Trip A B L K) (q : Trip B C M N)

lemma jX : JoinAt p.T p.X q.X := ⟨fun s hl hr =>
  (p.finish s hl).1.trans (q.start _ (by linarith : s-p.T < 1)).1.symm⟩
lemma jY : JoinAt p.T p.Y q.Y := ⟨fun s hl hr =>
  (p.finish s hl).2.1.trans (q.start _ (by linarith : s-p.T < 1)).2.1.symm⟩
lemma jθ : JoinAt p.T p.θ q.θ := ⟨fun s hl hr =>
  (p.finish s hl).2.2.1.trans (q.start _ (by linarith : s-p.T < 1)).2.2.1.symm⟩
lemma jv : JoinAt p.T p.v q.v := ⟨fun s hl hr =>
  (p.finish s hl).2.2.2.trans (q.start _ (by linarith : s-p.T < 1)).2.2.2.symm⟩

/-- Duration, length, and absolute turning are additive. -/
def append : Trip A C (L+M) (K+N) where
  T := p.T + q.T
  tpos := add_pos p.tpos q.tpos
  X := splice p.T p.X q.X
  Y := splice p.T p.Y q.Y
  θ := splice p.T p.θ q.θ
  v := splice p.T p.v q.v
  aSmooth := (p.jθ q).smooth p.aSmooth q.aSmooth
  vSmooth := (p.jv q).smooth p.vSmooth q.vSmooth
  vNonneg t := by
    unfold splice
    split
    · exact p.vNonneg _
    · exact q.vNonneg _
  velX t := by
    rcases le_total t p.T with h|h
    · rw [((p.jv q).left h).eq_of_nhds,((p.jθ q).left h).eq_of_nhds]
      exact (p.velX t).congr_of_eventuallyEq ((p.jX q).left h)
    · rw [((p.jv q).right h).eq_of_nhds,((p.jθ q).right h).eq_of_nhds]
      exact ((q.velX (t-p.T)).comp_sub_const t p.T).congr_of_eventuallyEq ((p.jX q).right h)
  velY t := by
    rcases le_total t p.T with h|h
    · rw [((p.jv q).left h).eq_of_nhds,((p.jθ q).left h).eq_of_nhds]
      exact (p.velY t).congr_of_eventuallyEq ((p.jY q).left h)
    · rw [((p.jv q).right h).eq_of_nhds,((p.jθ q).right h).eq_of_nhds]
      exact ((q.velY (t-p.T)).comp_sub_const t p.T).congr_of_eventuallyEq ((p.jY q).right h)
  disk t := by
    unfold splice
    split
    · exact p.disk _
    · exact q.disk _
  start t ht := by
    have ht₀ := p.start t ht
    by_cases h : t ≤ p.T
    · simpa only [splice,if_pos h] using ht₀
    · have h' : p.T-1 < t := by linarith
      simp only [splice,if_neg h]
      rw [← (p.jX q).glue t h' (by linarith [p.tpos]),← (p.jY q).glue t h' (by linarith [p.tpos]),
        ← (p.jθ q).glue t h' (by linarith [p.tpos]),← (p.jv q).glue t h' (by linarith [p.tpos])]
      exact p.start _ ht
  finish t ht := by
    have hh := q.finish (t-p.T) (by linarith)
    by_cases h : t ≤ p.T
    · have h' : p.T-1 < t := by linarith [q.tpos]
      simp only [splice,if_pos h]
      rw [(p.jX q).glue t h' (by linarith),(p.jY q).glue t h' (by linarith),
        (p.jθ q).glue t h' (by linarith),(p.jv q).glue t h' (by linarith)]
      exact hh
    · simpa only [splice,if_neg h] using hh
  len := by
    refine (split_int p.tpos q.tpos ((p.jv q).smooth p.vSmooth q.vSmooth).continuous
      (g := p.v) (h := q.v) (fun _ ht => ((p.jv q).left ht).eq_of_nhds)
      (fun _ ht => ((p.jv q).right ht).eq_of_nhds)).trans ?_
    rw [p.len,q.len]
  turn := by
    refine (split_int p.tpos q.tpos
      (((p.jθ q).smooth p.aSmooth q.aSmooth).continuous_deriv (by simp)).abs
      (g := fun t => |deriv p.θ t|) (h := fun t => |deriv q.θ t|)
      (fun _ ht => congrArg abs ((p.jθ q).dleft ht))
      (fun _ ht => congrArg abs ((p.jθ q).dright ht))).trans ?_
    rw [p.turn,q.turn]

lemma live_left (h : p.Live) : (p.append q).Live := by
  obtain ⟨t,ht,hv,hd⟩ := h
  refine ⟨t,⟨ht.1,show t < p.T+q.T by linarith [ht.2,q.tpos]⟩,?_,?_⟩
  · exact lt_of_lt_of_eq hv (((p.jv q).left ht.2.le).eq_of_nhds.symm)
  · exact ((p.jθ q).dleft ht.2.le).trans_ne hd

lemma live_right (h : q.Live) : (p.append q).Live := by
  obtain ⟨t,ht,hv,hd⟩ := h
  have hp : p.T ≤ p.T+t := by linarith [ht.1]
  refine ⟨p.T+t,⟨by linarith [p.tpos],show p.T+t < p.T+q.T by linarith [ht.2]⟩,?_,?_⟩
  · change 0 < splice p.T p.v q.v (p.T+t)
    rw [((p.jv q).right hp).eq_of_nhds,add_sub_cancel_left]
    exact hv
  · change deriv (splice p.T p.θ q.θ) (p.T+t) ≠ 0
    rw [(p.jθ q).dright hp,add_sub_cancel_left]
    exact hd

end Trip

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- A smooth unit step with a constant interval of length one at either end. -/
def pulse (t : ℝ) : ℝ := smoothTransition (t-1)

lemma pulse_smooth : ContDiff ℝ ∞ pulse :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
lemma pulse_diff (t : ℝ) : HasDerivAt pulse (deriv pulse t) t :=
  ((contDiff_infty_iff_deriv.mp pulse_smooth).1 t).hasDerivAt
lemma pulse'_smooth : ContDiff ℝ ∞ (deriv pulse) :=
  (contDiff_infty_iff_deriv.mp pulse_smooth).2
lemma pulse_mono : Monotone pulse := fun _ _ h => smoothTransition.monotone (sub_le_sub_right h 1)
lemma pulse_bounds (t : ℝ) : pulse t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
lemma pulse_start {t : ℝ} (ht : t < 1) : pulse t = 0 ∧ deriv pulse t = 0 := by
  have h : pulse =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with u hu
    exact smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt hu))
  exact ⟨h.eq_of_nhds,((hasDerivAt_const t 0).congr_of_eventuallyEq h).deriv⟩
lemma pulse_end {t : ℝ} (ht : 2 < t) : pulse t = 1 ∧ deriv pulse t = 0 := by
  have h : pulse =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    change 2 < u at hu
    exact smoothTransition.one_of_one_le (by linarith)
  exact ⟨h.eq_of_nhds,((hasDerivAt_const t 1).congr_of_eventuallyEq h).deriv⟩

lemma pulse_integral : (∫ t in (0:ℝ)..3, deriv pulse t) = 1 := by
  rw [ftc pulse_diff pulse'_smooth.continuous,(pulse_start (by norm_num : (0:ℝ) < 1)).1,
    (pulse_end (by norm_num : (2:ℝ) < 3)).1,sub_zero]

lemma pulse_moves : ∃ t ∈ Ioo (0:ℝ) 3, 0 < deriv pulse t := by
  obtain ⟨t,ht,hd⟩ := exists_deriv_eq_slope pulse (by norm_num : (0:ℝ) < 3)
    pulse_smooth.continuous.continuousOn (contDiff_infty_iff_deriv.mp pulse_smooth).1.differentiableOn
  rw [(pulse_start (by norm_num : (0:ℝ) < 1)).1,(pulse_end (by norm_num : (2:ℝ) < 3)).1] at hd
  exact ⟨t,ht,by linarith⟩

def phase (a b t : ℝ) := a + (b-a)*pulse t
lemma phase_d (a b t : ℝ) :
    HasDerivAt (phase a b) ((b-a)*deriv pulse t) t :=
  ((pulse_diff _).const_mul _).const_add _

/-- An elementary motion, run at a speed that vanishes near both endpoints. -/
def stroke {A B : Pose} {L : ℝ} (hl : 0 ≤ L) (X Y : ℝ → ℝ)
    (hx : ∀ u, HasDerivAt X (L*cos (A.φ+(B.φ-A.φ)*u)) u)
    (hy : ∀ u, HasDerivAt Y (L*sin (A.φ+(B.φ-A.φ)*u)) u)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, X u^2+Y u^2 ≤ 1)
    (ha : X 0 = A.x ∧ Y 0 = A.y) (hb : X 1 = B.x ∧ Y 1 = B.y) :
    Trip A B L |B.φ-A.φ| where
  T := 3
  tpos := by norm_num
  X t := X (pulse t)
  Y t := Y (pulse t)
  θ := phase A.φ B.φ
  v t := L * deriv pulse t
  aSmooth := contDiff_const.add (contDiff_const.mul pulse_smooth)
  vSmooth := contDiff_const.mul pulse'_smooth
  vNonneg t := mul_nonneg hl pulse_mono.deriv_nonneg
  velX t := by
    convert (hx _).comp t (pulse_diff t) using 1 <;> try rfl
    unfold phase
    ring
  velY t := by
    convert (hy _).comp t (pulse_diff t) using 1 <;> try rfl
    unfold phase
    ring
  disk t := hd _ (pulse_bounds _)
  start t ht := by simp [phase,(pulse_start ht).1,(pulse_start ht).2,ha.1,ha.2]
  finish t ht := by
    obtain ⟨h₁,h₂⟩ := pulse_end (show 2 < t by linarith)
    simp [phase,h₁,h₂,hb.1,hb.2]
  len := by rw [intervalIntegral.integral_const_mul,pulse_integral,mul_one]
  turn := by
    have he : (fun t => |deriv (phase A.φ B.φ) t|) =
        fun t => |B.φ-A.φ| * deriv pulse t := by
      ext t
      rw [(phase_d _ _ _).deriv,abs_mul,abs_of_nonneg pulse_mono.deriv_nonneg]
    rw [he,intervalIntegral.integral_const_mul,pulse_integral,mul_one]

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

def Pose.inside (A : Pose) : Prop := A.x^2 + A.y^2 ≤ 1
def Pose.face (A : Pose) (φ : ℝ) : Pose := ⟨A.x,A.y,φ⟩
def rim (s a : ℝ) : Pose := ⟨s*sin a,-s*cos a,a⟩

lemma rim_inside {s : ℝ} (hs : s^2 = 1) (a : ℝ) : (rim s a).inside := by
  simp only [Pose.inside,rim,mul_pow,neg_sq,hs,one_mul,sin_sq_add_cos_sq,le_refl]

lemma spin (A : Pose) (b : ℝ) (hA : A.inside) :
    Nonempty (Trip A (A.face b) 0 |b-A.φ|) := by
  refine ⟨stroke le_rfl (fun _ => A.x) (fun _ => A.y) ?_ ?_ (fun _ _ => hA)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩⟩
  · intro u; rw [zero_mul]; exact hasDerivAt_const _ _
  · intro u; rw [zero_mul]; exact hasDerivAt_const _ _

lemma line {A B : Pose} {L : ℝ} (hA : A.inside) (hB : B.inside)
    (hl : 0 ≤ L) (hφ : B.φ = A.φ)
    (hx : B.x-A.x = L*cos A.φ) (hy : B.y-A.y = L*sin A.φ) :
    Nonempty (Trip A B L 0) := by
  suffices h : Nonempty (Trip A B L |B.φ-A.φ|) by simpa [hφ] using h
  refine ⟨stroke hl (fun u => A.x+(B.x-A.x)*u) (fun u => A.y+(B.y-A.y)*u)
    ?_ ?_ ?_ (by simp) (by simp)⟩
  · intro u
    simpa only [hφ,sub_self,zero_mul,add_zero,← hx,mul_one] using
      (((hasDerivAt_id' u).const_mul (B.x-A.x)).const_add A.x)
  · intro u
    simpa only [hφ,sub_self,zero_mul,add_zero,← hy,mul_one] using
      (((hasDerivAt_id' u).const_mul (B.y-A.y)).const_add A.y)
  · intro u hu
    have h₀ := sub_nonneg.2 hu.2
    have ha := mul_le_mul_of_nonneg_left (show A.x^2+A.y^2 ≤ 1 from hA) h₀
    have hb := mul_le_mul_of_nonneg_left (show B.x^2+B.y^2 ≤ 1 from hB) hu.1
    have hh := mul_nonneg (mul_nonneg hu.1 h₀)
      (add_nonneg (sq_nonneg (B.x-A.x)) (sq_nonneg (B.y-A.y)))
    linarith

lemma arc {s a b L : ℝ} (hs : s^2 = 1) (hl : 0 < L)
    (hl' : s*(b-a) = L) (ha : |b-a| = L) :
    ∃ p : Trip (rim s a) (rim s b) L L, p.Live := by
  suffices h : ∃ p : Trip (rim s a) (rim s b) L |b-a|, p.Live by rwa [ha] at h
  let X := fun u => s*sin (a+(b-a)*u)
  let Y := fun u => -s*cos (a+(b-a)*u)
  have hd (u : ℝ) : HasDerivAt (fun t => a+(b-a)*t) (b-a) u := by
    simpa using (((hasDerivAt_id' u).const_mul (b-a)).const_add a)
  have hx (u : ℝ) : HasDerivAt X (L*cos (a+(b-a)*u)) u := by
    convert (hd u).sin.const_mul s using 1 <;> try rfl
    rw [← hl']
    ring
  have hy (u : ℝ) : HasDerivAt Y (L*sin (a+(b-a)*u)) u := by
    convert (hd u).cos.const_mul (-s) using 1 <;> try rfl
    rw [← hl']
    ring
  have he (u : ℝ) (_ : u ∈ Icc (0:ℝ) 1) : X u^2 + Y u^2 ≤ 1 :=
    rim_inside hs (a+(b-a)*u)
  refine ⟨stroke (A := rim s a) (B := rim s b) hl.le X Y hx hy he
    (by simp [rim,X,Y]) (by simp [rim,X,Y]),?_⟩
  obtain ⟨t,ht,hpt⟩ := pulse_moves
  refine ⟨t,ht,mul_pos hl hpt,?_⟩
  change deriv (phase a b) t ≠ 0
  rw [(phase_d _ _ _).deriv]
  exact mul_ne_zero (abs_pos.1 (ha.trans_gt hl)) hpt.ne'

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

def Model (L K : ℝ) := ∃ (A B : Pose) (p : Trip A B L K) (m : ℤ),
  B.x = A.x ∧ B.y = A.y ∧ B.φ = A.φ + 2*π*(m:ℝ) ∧ p.Live

lemma model_of_trip {A B : Pose} {L K L' K' : ℝ} (p : Trip A B L K) (m : ℤ)
    (hx : B.x = A.x) (hy : B.y = A.y) (ha : B.φ = A.φ + 2*π*(m:ℝ)) (hp : p.Live)
    (hl : L = L') (hk : K = K') : Model L' K' := by
  subst L' K'
  exact ⟨A,B,p,m,hx,hy,ha,hp⟩

lemma diameter_out (φ : ℝ) :
    Nonempty (Trip ((rim 1 φ).face (φ+π/2)) ((rim (-1) φ).face (φ+π/2)) 2 0) := by
  apply line (A := (rim 1 φ).face (φ+π/2)) (B := (rim (-1) φ).face (φ+π/2))
    (rim_inside (s := 1) (by norm_num) φ) (rim_inside (s := -1) (by norm_num) φ)
    (by norm_num) rfl
  · simp only [Pose.face,rim,cos_add_pi_div_two]; ring
  · simp only [Pose.face,rim,sin_add_pi_div_two]; ring

lemma diameter_back :
    Nonempty (Trip ((rim (-1) (π/2)).face 0) ((rim 1 (π/2)).face 0) 2 0) := by
  apply line (A := (rim (-1) (π/2)).face 0) (B := (rim 1 (π/2)).face 0)
    (rim_inside (s := -1) (by norm_num) (π/2)) (rim_inside (s := 1) (by norm_num) (π/2))
    (by norm_num) rfl
  · norm_num [Pose.face,rim]
  · norm_num [Pose.face,rim]

/-- Two arcs with opposite orientations, linked by diameters. -/
lemma figure_model {b : ℝ} (hb : 0 < b) : Model (4+2*b) (2*π+2*b) := by
  let φ := π/2+b
  have hd : φ-π/2 = b := by unfold φ; ring
  have hA := rim_inside (s := 1) (by norm_num) (π/2)
  have hB := rim_inside (s := 1) (by norm_num) φ
  have hC := rim_inside (s := -1) (by norm_num) φ
  have hD := rim_inside (s := -1) (by norm_num) (π/2)
  obtain ⟨p,hp⟩ := arc (s := 1) (a := π/2) (b := φ) (by norm_num) hb
    (by rw [hd,one_mul]) (by rw [hd,abs_of_pos hb])
  obtain ⟨q⟩ := spin (rim 1 φ) (φ+π/2) hB
  obtain ⟨r⟩ := diameter_out φ
  obtain ⟨s⟩ := spin ((rim (-1) φ).face (φ+π/2)) φ hC
  obtain ⟨t,_⟩ := arc (s := -1) (a := φ) (b := π/2) (by norm_num) hb
    (by linarith) (by rw [abs_sub_comm,hd,abs_of_pos hb])
  obtain ⟨u⟩ := spin (rim (-1) (π/2)) 0 hD
  obtain ⟨v⟩ := diameter_back
  obtain ⟨w⟩ := spin ((rim 1 (π/2)).face 0) (π/2) hA
  let tail := ((((((q.append r).append s).append t).append u).append v).append w)
  refine model_of_trip (p.append tail) 0 rfl rfl (by simp [rim,Pose.face])
    (p.live_left _ hp) (by ring) ?_
  simp only [Pose.face,rim,add_sub_cancel_left,show φ-(φ+π/2) = -(π/2) by ring,
    sub_zero,zero_sub, abs_neg,abs_of_pos (show 0 < π/2 by positivity)]
  ring

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

def vertex (a φ : ℝ) : Pose := ⟨cos a-tan a*sin a,0,φ⟩

lemma vertex_inside {a : ℝ} (ha : 0 < a) (ha' : a < π/4) (φ : ℝ) :
    (vertex a φ).inside := by
  have ht := strictMonoOn_tan (show a ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith [pi_pos])
    (show π/4 ∈ Ioo (-(π/2)) (π/2) by constructor <;> linarith [pi_pos]) ha'
  rw [tan_pi_div_four] at ht
  have hc := cos_pos_of_mem_Ioo (show a ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith [pi_pos])
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have htan := tan_pos_of_pos_of_lt_pi_div_two ha (by linarith [pi_pos])
  have hu : cos a-tan a*sin a ≤ 1 := by nlinarith [cos_le_one a]
  have hl : -1 ≤ cos a-tan a*sin a := by nlinarith [sin_le_one a]
  simp only [Pose.inside,vertex]
  nlinarith

/-- A long circular arc closed by two inward tangent-length segments. -/
lemma notch_model {b : ℝ} (hb : 0 < b) (hb' : b < π/2) :
    Model (2*π-b+2*tan (b/2)) (2*π+2*b) := by
  let a := b/2
  let φ := π/2 - a
  let ψ := a + π/2
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < π/4 := by unfold a; linarith
  have hφ : ψ - φ = b := by unfold ψ φ a; ring
  have hc := cos_pos_of_mem_Ioo (show a ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith [pi_pos])
  have htan := tan_pos_of_pos_of_lt_pi_div_two ha (by linarith [pi_pos])
  have he : tan a*cos a = sin a := by rw [tan_eq_sin_div_cos,div_mul_cancel₀ _ hc.ne']
  have hA := rim_inside (s := 1) (by norm_num) φ
  have hB := rim_inside (s := 1) (by norm_num) ψ
  have hV := vertex_inside ha ha' ψ
  obtain ⟨p⟩ := spin (rim 1 φ) ψ hA
  obtain ⟨q⟩ := line (A := (rim 1 φ).face ψ) (B := vertex a ψ) hA hV htan.le rfl
    (by simp only [vertex,rim,Pose.face,φ,ψ,sin_pi_div_two_sub,cos_add_pi_div_two]; ring)
    (by simp only [vertex,rim,Pose.face,φ,ψ,cos_pi_div_two_sub,sin_add_pi_div_two]; linarith)
  obtain ⟨r⟩ := spin (vertex a ψ) φ hV
  obtain ⟨s⟩ := line (A := (vertex a ψ).face φ) (B := (rim 1 ψ).face φ)
    hV hB htan.le rfl
    (by simp only [vertex,rim,Pose.face,φ,ψ,cos_pi_div_two_sub,sin_add_pi_div_two]; ring)
    (by simp only [vertex,rim,Pose.face,φ,ψ,sin_pi_div_two_sub,cos_add_pi_div_two]; linarith)
  obtain ⟨t⟩ := spin ((rim 1 ψ).face φ) ψ hB
  obtain ⟨u,hu⟩ := arc (s := 1) (a := ψ) (b := φ+2*π) (L := 2*π-b)
    (by norm_num) (by linarith [pi_pos]) (by linarith)
    (by rw [abs_of_pos (by linarith [pi_pos] : 0 < φ+2*π-ψ)]; linarith)
  let front := (((p.append q).append r).append s).append t
  refine model_of_trip (front.append u) 1 (by simp [rim]) (by simp [rim])
    (by simp [rim]) (front.live_right _ hu) (by unfold a; ring) ?_
  simp only [Pose.face,rim,vertex,abs_sub_comm φ ψ,hφ,abs_of_pos hb]
  ring

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## Removing the stops

A perturbation of the speed by ε(1 + v(a cos θ + b sin θ)) can be made
to have zero displacement. The two equations have an invertible Gram matrix
because a moving part of the path has nonzero turning rate. -/

def lin (a b : ℝ) (f g : ℝ → ℝ) (t : ℝ) := a*f t + b*g t
def pair (T : ℝ) (f g : ℝ → ℝ) := ∫ t in (0:ℝ)..T, f t * g t

lemma clin {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    Continuous (lin a b f g) := (continuous_const.mul hf).add (continuous_const.mul hg)

lemma pair_swap (T : ℝ) (f g : ℝ → ℝ) : pair T f g = pair T g f := by
  unfold pair
  simp_rw [mul_comm]

lemma pair_lin {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (T a b : ℝ) :
    pair T (lin a b f g) h = a*pair T f h + b*pair T g h := by
  unfold pair lin
  simp_rw [add_mul,mul_assoc]
  rw [intervalIntegral.integral_add (f := fun t => a*(f t * h t)) (g := fun t => b*(g t * h t))
    ((continuous_const.mul (hf.mul hh)).intervalIntegrable _ _)
    ((continuous_const.mul (hg.mul hh)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

lemma pair_eq {f g v : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hv : Continuous v) (T a b : ℝ) :
    pair T (lin a b (v*f) (v*g)) (lin a b f g) =
      a*(a*pair T (v*f) f + b*pair T (v*f) g) +
      b*(a*pair T (v*f) g + b*pair T (v*g) g) := by
  have hxy : pair T (v*g) f = pair T (v*f) g := by
    unfold pair
    congr 1
    ext t
    simp only [Pi.mul_apply]
    ring
  rw [pair_lin (hv.mul hf) (hv.mul hg) (clin hf hg _ _),
    pair_swap T (v*f), pair_swap T (v*g),
    pair_lin hf hg (hv.mul hf), pair_lin hf hg (hv.mul hg),
    pair_swap T f (v*f),pair_swap T g (v*f),pair_swap T f (v*g),pair_swap T g (v*g),hxy]

lemma solve_pair {X Y Z : ℝ} (h : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    0 < a*(a*X+b*Y)+b*(a*Y+b*Z)) (u v : ℝ) :
    ∃ a b : ℝ, u + (a*X+b*Y) = 0 ∧ v + (a*Y+b*Z) = 0 := by
  have hx : 0 < X := by simpa using h 1 0 (Or.inl one_ne_zero)
  have hd : X*Z-Y^2 ≠ 0 := by
    have he := h (-Y) X (Or.inr hx.ne')
    intro hh
    have hzero : -Y*(-Y*X+X*Y)+X*(-Y*Y+X*Z) = 0 := by linear_combination X*hh
    exact he.ne' hzero
  refine ⟨(v*Y-u*Z)/(X*Z-Y^2),(u*Y-v*X)/(X*Z-Y^2),?_,?_⟩ <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← neg_eq_iff_add_eq_zero,eq_div_iff hd] <;> ring

lemma moving_direction {θ v : ℝ → ℝ} {T a b : ℝ} (hv : Continuous v)
    (hθ : Differentiable ℝ θ) (h : ∃ t ∈ Ioo 0 T, 0 < v t ∧ deriv θ t ≠ 0)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ t ∈ Icc 0 T, 0 < v t ∧ a*cos (θ t) + b*sin (θ t) ≠ 0 := by
  by_contra! hn
  obtain ⟨t,ht,hvt,hdt⟩ := h
  let f := fun s => a*cos (θ s) + b*sin (θ s)
  have he : f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hv.continuousAt.eventually (lt_mem_nhds hvt)]
      with s hs hs'
    exact hn s (Ioo_subset_Icc_self hs) hs'
  have h₁ := hn t (Ioo_subset_Icc_self ht) hvt
  have hd := (hθ t).hasDerivAt
  have h₂ : -a*sin (θ t) + b*cos (θ t) = 0 := by
    apply mul_right_cancel₀ hdt
    have he' := ((hd.cos.const_mul a).add (hd.sin.const_mul b)).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq he)
    linarith
  have h₃ := sin_sq_add_cos_sq (θ t)
  have ha : a = 0 := by
    linear_combination cos (θ t)*h₁ - sin (θ t)*h₂ - a*h₃
  have hb : b = 0 := by
    linear_combination sin (θ t)*h₁ + cos (θ t)*h₂ - b*h₃
  exact hne.elim (fun h => h ha) (fun h => h hb)

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

lemma gram_pos {θ v : ℝ → ℝ} {T a b : ℝ} (hT : 0 < T) (hv : Continuous v)
    (hθ : Differentiable ℝ θ) (hv0 : ∀ t, 0 ≤ v t)
    (h : ∃ t ∈ Ioo 0 T, 0 < v t ∧ deriv θ t ≠ 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    let f := cos ∘ θ
    let g := sin ∘ θ
    0 < a*(a*pair T (v*f) f+b*pair T (v*f) g)+b*(a*pair T (v*f) g+b*pair T (v*g) g) := by
  let f := cos ∘ θ
  let g := sin ∘ θ
  have hf := continuous_cos.comp hθ.continuous
  have hg := continuous_sin.comp hθ.continuous
  have he (t : ℝ) : lin a b (v*f) (v*g) t * lin a b f g t = v t * lin a b f g t ^ 2 := by
    simp only [lin,Pi.mul_apply]
    ring
  obtain ⟨t,ht,ht',hn⟩ := moving_direction hv hθ h hne
  have hi := integral_strict (f := fun _ => 0)
    (g := fun t => lin a b (v*f) (v*g) t * lin a b f g t) hT continuous_const
    ((clin (hv.mul hf) (hv.mul hg) a b).mul (clin hf hg a b))
    (fun u _ => by rw [he]; exact mul_nonneg (hv0 _) (sq_nonneg _))
    ⟨t,ht,by rw [he]; exact mul_pos ht' (sq_pos_of_ne_zero hn)⟩
  rw [intervalIntegral.integral_zero] at hi
  exact hi.trans_eq (pair_eq hf hg hv T a b)

def repair (a b : ℝ) (θ v : ℝ → ℝ) (t : ℝ) :=
  1 + v t * (a * cos (θ t) + b * sin (θ t))

lemma repair_pair {θ v f : ℝ → ℝ} (hθ : Continuous θ) (hv : Continuous v) (hf : Continuous f)
    (T a b : ℝ) : pair T (repair a b θ v) f =
    pair T (fun _ => 1) f + (a*pair T (v*(cos ∘ θ)) f + b*pair T (v*(sin ∘ θ)) f) := by
  have hc := hv.mul (continuous_cos.comp hθ)
  have hs := hv.mul (continuous_sin.comp hθ)
  have he : repair a b θ v = lin 1 1 (fun _ => 1)
      (lin a b (v*(cos ∘ θ)) (v*(sin ∘ θ))) := by
    funext t
    simp only [repair,lin,Pi.mul_apply,Function.comp_apply]
    ring
  rw [he,pair_lin continuous_const (clin hc hs _ _) hf,pair_lin hc hs hf,one_mul,one_mul]

namespace Trip

variable {A B : Pose} {L K : ℝ} (p : Trip A B L K)

lemma balance (hp : p.Live) :
    ∃ a b, pair p.T (repair a b p.θ p.v) (cos ∘ p.θ) = 0 ∧
      pair p.T (repair a b p.θ p.v) (sin ∘ p.θ) = 0 := by
  have ht := p.aSmooth.continuous
  have hv := p.vSmooth.continuous
  let f := cos ∘ p.θ
  let g := sin ∘ p.θ
  have hxy : pair p.T (p.v*g) f = pair p.T (p.v*f) g := by
    unfold pair
    congr 1
    ext t
    simp only [Pi.mul_apply]
    ring
  obtain ⟨a,b,ha,hb⟩ := solve_pair (X := pair p.T (p.v*f) f)
    (Y := pair p.T (p.v*f) g) (Z := pair p.T (p.v*g) g)
    (fun _ _ hne => gram_pos p.tpos hv (p.aSmooth.differentiable (by simp)) p.vNonneg hp hne)
    (pair p.T (fun _ => 1) f) (pair p.T (fun _ => 1) g)
  refine ⟨a,b,?_,?_⟩
  · rw [repair_pair ht hv (continuous_cos.comp ht)]
    rw [← hxy] at ha
    exact ha
  · rw [repair_pair ht hv (continuous_sin.comp ht)]
    exact hb

end Trip

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- Extend by translation, with the prescribed drift over one period. -/
def loop {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (d t : ℝ) :=
  let u := toIcoMod hT 0 t
  f u + (t-u)*d/T

lemma loop_per {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (d t : ℝ) :
    loop hT f d (t+T) = loop hT f d t + d := by
  unfold loop
  rw [toIcoMod_add_right]
  dsimp only
  field_simp
  ring

lemma loop_base {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (d : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    loop hT f d t = f t := by
  have hu := (toIcoMod_eq_self hT (a := (0:ℝ)) (b := t)).mpr (by rwa [zero_add])
  simp [loop,hu]

def matchEnds (T : ℝ) (f : ℝ → ℝ) (d : ℝ) :=
  ∀ s ∈ Ioo (-1:ℝ) 1, f (s+T) = f s+d

lemma loop_near {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {d : ℝ} (h : matchEnds T f d)
    {t : ℝ} (ht : t ∈ Icc 0 T) : loop hT f d =ᶠ[𝓝 t] f := by
  have hl : max (-1) (-T) < t := max_lt (by linarith [ht.1]) (by linarith [ht.1])
  have hu : t < min (T+1) (T+T) := lt_min (by linarith [ht.2]) (by linarith [ht.2])
  filter_upwards [Ioo_mem_nhds hl hu] with s hs
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs.1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hs.2
  rcases lt_or_ge s 0 with hv|hv
  · have h₅ := loop_per hT f d s
    rw [loop_base hT f d (t := s+T) ⟨by linarith,by linarith⟩,
      h s ⟨h₁,by linarith⟩] at h₅
    linarith
  rcases lt_or_ge s T with hw|hw
  · exact loop_base hT f d ⟨hv,hw⟩
  · have h₅ := loop_per hT f d (s-T)
    have h₆ := h (s-T) ⟨by linarith,by linarith⟩
    rw [sub_add_cancel] at h₅ h₆
    rw [h₅,h₆,loop_base hT f d (t := s-T) ⟨by linarith,by linarith⟩]

lemma loop_smooth {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {d : ℝ}
    (hf : ContDiff ℝ ∞ f) (h : matchEnds T f d) : ContDiff ℝ ∞ (loop hT f d) := by
  let g := fun s => loop hT f d s - s*d/T
  have hg : Periodic g T := by
    intro s
    unfold g
    rw [loop_per]
    field_simp
    ring
  have h₀ : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨u,hu,z,he⟩ := in_period hT 0 t
    rw [zero_add] at hu
    have hc : ContDiffAt ℝ ∞ (loop hT f d) u := hf.contDiffAt.congr_of_eventuallyEq
      (loop_near hT h hu)
    have hd : ContDiffAt ℝ ∞ g u := hc.sub
      ((contDiffAt_id.mul contDiffAt_const).div_const T)
    have hgu : ContDiffAt ℝ ∞ g (t-z • T) := by rwa [he,add_sub_cancel_right]
    have heq : g = g ∘ (fun s => s-z • T) := funext fun s => ((hg.zsmul z).sub_eq s).symm
    exact (hgu.comp t (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq heq)
  have heq : loop hT f d = fun t => g t + t*d/T := by funext t; unfold g; ring
  rw [heq]
  exact h₀.add ((contDiff_id.mul contDiff_const).div_const T)

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

lemma extend_coord {T : ℝ} (hT : 0 < T) {X f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : Periodic g T)
    (he : EqOn g f (Icc 0 T)) (hv : ∀ t, HasDerivAt X (f t) t) (hx : X T = X 0) :
    ∃ Y : ℝ → ℝ, (∀ t, HasDerivAt Y (g t) t) ∧ Periodic Y T ∧ EqOn Y X (Icc 0 T) := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ s in (0:ℝ)..t, g s) = X t - X 0 := by
    rw [← ftc hv hf]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact he.mono (Icc_subset_Icc_right ht.2)
  refine ⟨fun t => X 0+acc g t,fun t => (dacc hg t).const_add _,?_,?_⟩
  · intro t
    have h := acc_per hg hp t
    rw [hi _ (right_mem_Icc.mpr hT.le),hx,sub_self] at h
    exact congrArg (X 0 + ·) (sub_eq_zero.mp h)
  · intro t ht
    change X 0 + (∫ s in (0:ℝ)..t, g s) = X t
    rw [hi t ht]
    ring

lemma realize {T L K : ℝ} (hT : 0 < T) (m : ℤ) (θ v X Y : ℝ → ℝ)
    (hs : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v)
    (ha : matchEnds T θ (2*π*m)) (hw : matchEnds T v 0)
    (hp : ∀ t ∈ Icc 0 T, 0 < v t)
    (hx : ∀ t, HasDerivAt X (v t*cos (θ t)) t)
    (hy : ∀ t, HasDerivAt Y (v t*sin (θ t)) t)
    (hx' : X T = X 0) (hy' : Y T = Y 0)
    (hd : ∀ t ∈ Icc 0 T, X t^2 + Y t^2 ≤ 1)
    (hl : (∫ t in (0:ℝ)..T, v t) = L) (hk : (∫ t in (0:ℝ)..T, |deriv θ t|) = K) :
    ∃ c : Curve, c.L = L ∧ c.K = K := by
  let α := loop hT θ (2*π*m)
  let w := loop hT v 0
  have hα : ContDiff ℝ ∞ α := loop_smooth hT hs ha
  have hw' : ContDiff ℝ ∞ w := loop_smooth hT hv hw
  have hαp (t : ℝ) : α (t+T) = α t + 2*π*m := loop_per hT θ _ _
  have hwp : Periodic w T := fun t => (loop_per hT v 0 t).trans (add_zero _)
  have hw₀ : EqOn w v (Icc 0 T) := fun _ ht => (loop_near hT hw ht).eq_of_nhds
  have hα₀ : EqOn α θ (Icc 0 T) := fun _ ht => (loop_near hT ha ht).eq_of_nhds
  have hpx : Periodic (fun t => w t*cos (α t)) T := by
    intro t
    dsimp only
    rw [hwp t,hαp,mul_comm (2*π) _,cos_add_int_mul_two_pi]
  have hpy : Periodic (fun t => w t*sin (α t)) T := by
    intro t
    dsimp only
    rw [hwp t,hαp,mul_comm (2*π) _,sin_add_int_mul_two_pi]
  obtain ⟨U,hU,hUp,hUe⟩ := extend_coord hT
    (f := fun t => v t*cos (θ t)) (hv.continuous.mul (continuous_cos.comp hs.continuous))
    (hw'.continuous.mul (continuous_cos.comp hα.continuous)) hpx
    (fun t ht => by simp only [Pi.mul_apply,Function.comp_apply]; rw [hw₀ ht,hα₀ ht]) hx hx'
  obtain ⟨V,hV,hVp,hVe⟩ := extend_coord hT
    (f := fun t => v t*sin (θ t)) (hv.continuous.mul (continuous_sin.comp hs.continuous))
    (hw'.continuous.mul (continuous_sin.comp hα.continuous)) hpy
    (fun t ht => by simp only [Pi.mul_apply,Function.comp_apply]; rw [hw₀ ht,hα₀ ht]) hy hy'
  have hwpos (t : ℝ) : 0 < w t := by
    obtain ⟨u,hu,z,rfl⟩ := in_period hT 0 t
    rw [zero_add] at hu
    rw [hwp.zsmul z u,hw₀ hu]
    exact hp _ hu
  have hD (t : ℝ) : U t^2+V t^2 ≤ 1 := by
    obtain ⟨u,hu,z,rfl⟩ := in_period hT 0 t
    rw [zero_add] at hu
    rw [hUp.zsmul z u,hVp.zsmul z u,hUe hu,hVe hu]
    exact hd u hu
  refine ⟨⟨T,m,U,V,w,α,hT,hwpos,hw',hα,hUp,hVp,hwp,hαp,hU,hV,hD⟩,?_,?_⟩
  · change (∫ t in (0:ℝ)..T, w t) = L
    rw [← hl]
    exact intervalIntegral.integral_congr (by rwa [uIcc_of_le hT.le])
  · change (∫ t in (0:ℝ)..T, |deriv α t|) = K
    rw [← hk]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun _ ht => congrArg abs (loop_near hT ha ht).deriv_eq

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

lemma choose_scale {L S : ℝ} (hl : 0 < L) (hs : L < S) (I B C : ℝ) :
    ∃ ε k : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < k ∧ k*(S+ε*I) = L ∧
      0 < 1-ε*B ∧ k^2*(1+ε*C) ≤ 1 := by
  have hS := hl.trans hs
  let f := fun e => L/(S+e*I)
  have hf : ContinuousAt f 0 := continuousAt_const.div
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simpa using hS.ne')
  have h₁ : 0 < f 0 := by simpa [f] using div_pos hl hS
  have h₂ : f 0 < 1 := by simpa [f] using (div_lt_one hS).2 hs
  have h₃ : ContinuousAt (fun e => f e ^ 2 * (1+e*C)) 0 :=
    (hf.pow 2).mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
  have h₄ : ContinuousAt (fun e => 1-e*B) 0 := continuousAt_const.sub
    (continuousAt_id.mul continuousAt_const)
  have h₅ : ContinuousAt (fun e => S+e*I) 0 := continuousAt_const.add
    (continuousAt_id.mul continuousAt_const)
  have h : ∀ᶠ e in 𝓝 (0:ℝ), e < 1 ∧ 0 < f e ∧ 0 < S+e*I ∧
      0 < 1-e*B ∧ f e ^ 2 * (1+e*C) < 1 := by
    exact (eventually_lt_nhds zero_lt_one).and ((hf.eventually (lt_mem_nhds h₁)).and
      ((h₅.eventually (lt_mem_nhds (by simpa using hS))).and
        ((h₄.eventually (lt_mem_nhds (by simp))).and
          (h₃.eventually (gt_mem_nhds (by simp only [zero_mul,add_zero,mul_one]; nlinarith))))))
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨ε,hε,h₆,h₇,h₈,h₉,h₁₀⟩ := (hpos.and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,f ε,hε,h₆,h₇,div_mul_cancel₀ _ h₈.ne',h₉,h₁₀.le⟩

lemma disk_perturb {x y u v C ε k : ℝ} (hd : x^2+y^2 ≤ 1)
    (hC : 2*(x*u + y*v) + (u^2+v^2) ≤ C) (hε : 0 < ε) (hε' : ε < 1)
    (hk : k^2*(1+ε*C) ≤ 1) :
    (k*(x+ε*u))^2 + (k*(y+ε*v))^2 ≤ 1 := by
  have h₁ := mul_le_mul_of_nonneg_left hC hε.le
  have h₂ := mul_nonneg (mul_nonneg hε.le (sub_nonneg.2 hε'.le))
    (add_nonneg (sq_nonneg u) (sq_nonneg v))
  have h₃ : (x+ε*u)^2+(y+ε*v)^2 ≤ 1+ε*C := by linarith
  rw [mul_pow k,mul_pow k,← mul_add]
  exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans hk

lemma speed_perturb {v z B ε k : ℝ} (hv : 0 ≤ v) (hb : |z| ≤ B)
    (hε : 0 < ε) (hk : 0 < k) (he : 0 < 1-ε*B) :
    0 < k*(v+ε*(1+v*z)) := by
  have h₁ : 0 < 1+ε*z := by nlinarith [(abs_le.1 hb).1]
  exact mul_pos hk (by linarith [mul_nonneg hv h₁.le])

lemma len_perturb {v r : ℝ → ℝ} (hv : Continuous v) (hr : Continuous r) (T ε k : ℝ) :
    (∫ t in (0:ℝ)..T, k*(v t+ε*r t)) =
      k*((∫ t in (0:ℝ)..T, v t)+ε*∫ t in (0:ℝ)..T, r t) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (g := fun t => ε*r t)
      (hv.intervalIntegrable _ _) ((continuous_const.mul hr).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

lemma perturb_coord {X v r f : ℝ → ℝ} (hr : Continuous r) (hf : Continuous f)
    (hx : ∀ t, HasDerivAt X (v t*f t) t) (ε k t : ℝ) :
    HasDerivAt (fun s => k*(X s+ε*acc (r*f) s)) (k*(v t+ε*r t)*f t) t := by
  convert ((hx t).add ((dacc (hr.mul hf) t).const_mul ε)).const_mul k using 1 <;> try rfl
  simp only [Pi.mul_apply]
  ring

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

theorem smooth_model {L S K : ℝ} (hl : 0 < L) (hs : L < S) (h : Model S K) :
    ∃ c : Curve, c.L = L ∧ c.K = K := by
  obtain ⟨A,B,p,m,hx,hy,hφ,hp⟩ := h
  obtain ⟨a,b,h₁,h₂⟩ := p.balance hp
  let f := cos ∘ p.θ
  let g := sin ∘ p.θ
  let z := fun t => a*f t + b*g t
  let r := repair a b p.θ p.v
  let U := acc (r*f)
  let V := acc (r*g)
  have hf : Continuous f := continuous_cos.comp p.aSmooth.continuous
  have hg : Continuous g := continuous_sin.comp p.aSmooth.continuous
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (p.vSmooth.mul
    ((contDiff_const.mul p.aSmooth.cos).add (contDiff_const.mul p.aSmooth.sin)))
  have hz : Continuous z := clin hf hg a b
  have cU : Continuous U := cacc (hr.continuous.mul hf)
  have cV : Continuous V := cacc (hr.continuous.mul hg)
  have cX : Continuous p.X := continuous_iff_continuousAt.2 fun t => (p.velX t).continuousAt
  have cY : Continuous p.Y := continuous_iff_continuousAt.2 fun t => (p.velY t).continuousAt
  have cD : Continuous (fun t => 2*(p.X t*U t+p.Y t*V t)+(U t^2+V t^2)) := by fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := p.T)).exists_bound_of_continuousOn cD.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := 0) (b := p.T)).exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨ε,k,hε,hε',hk,hk',hkD,hkC⟩ := choose_scale hl hs (∫ t in (0:ℝ)..p.T, r t) D C
  let w := fun t => k*(p.v t+ε*r t)
  let X := fun t => k*(p.X t+ε*U t)
  let Y := fun t => k*(p.Y t+ε*V t)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (p.vSmooth.add (contDiff_const.mul hr))
  have hp₀ := p.start 0 (by norm_num)
  have hpT := p.finish p.T (by linarith)
  have hu : U p.T = 0 := h₁
  have hv : V p.T = 0 := h₂
  have hu₀ : U 0 = 0 := by simp [U,acc]
  have hv₀ : V 0 = 0 := by simp [V,acc]
  refine realize p.tpos m p.θ w X Y p.aSmooth hw ?_ ?_ ?_
    (perturb_coord (f := f) hr.continuous hf p.velX ε k)
    (perturb_coord (f := g) hr.continuous hg p.velY ε k)
    ?_ ?_ ?_ ?_ p.turn
  · intro t ht
    rw [(p.finish (t+p.T) (by linarith [ht.1])).2.2.1,(p.start t ht.2).2.2.1,hφ]
  · intro t ht
    unfold w r repair
    rw [(p.finish (t+p.T) (by linarith [ht.1])).2.2.2,(p.start t ht.2).2.2.2]
    ring
  · intro t ht
    exact speed_perturb (p.vNonneg _) (show |z t| ≤ D by simpa using hD t ht) hε hk hkD
  · unfold X
    rw [hpT.1,hp₀.1,hx,hu,hu₀]
  · unfold Y
    rw [hpT.2.1,hp₀.2.1,hy,hv,hv₀]
  · intro t ht
    have hC' := hC t ht
    rw [Real.norm_eq_abs] at hC'
    exact disk_perturb (p.disk t) (le_trans (le_abs_self _) hC') hε hε' hkC
  · unfold w
    rw [len_perturb p.vSmooth.continuous hr.continuous,p.len,hk']

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- The endpoint 4π is always attained by traversing a circle twice. -/
lemma double_circle {L : ℝ} (hL : 0 < L) (hu : L < 4*π) :
    ∃ c : Curve, c.L = L ∧ c.K = 4*π := by
  let r := L/(4*π)
  have hr : 0 < r := by unfold r; positivity
  have h₁ : r < 1 := (div_lt_one (by positivity : 0 < 4*π)).2 hu
  have h₂ : 4*π = 2*π + 2*π := by ring
  let c : Curve :=
    { T := 4*π
      turn := 2
      X := fun t => r*sin t
      Y := fun t => -r*cos t
      v := fun _ => r
      θ := id
      period_pos := by positivity
      speed_pos := fun _ => hr
      smoothV := contDiff_const
      smoothθ := contDiff_id
      perX := by
        intro t
        dsimp only
        rw [h₂,← add_assoc,sin_add_two_pi,sin_add_two_pi]
      perY := by
        intro t
        dsimp only
        rw [h₂,← add_assoc,cos_add_two_pi,cos_add_two_pi]
      perV := fun _ => rfl
      angle := by intro t; simp only [id_eq,Int.cast_ofNat]; ring
      velX := fun t => (hasDerivAt_sin t).const_mul r
      velY := fun t => by
        convert (hasDerivAt_cos t).const_mul (-r) using 1 <;> try rfl
        simp
      disk := fun t => by
        rw [mul_pow,mul_pow,neg_sq,← mul_add,sin_sq_add_cos_sq]
        nlinarith }
  refine ⟨c,?_,?_⟩
  · change (∫ _ in (0:ℝ)..4*π, r) = L
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact mul_div_cancel₀ _ (by positivity)
  · change (∫ t in (0:ℝ)..4*π, |deriv (id : ℝ → ℝ) t|) = _
    simp

lemma attained {L b : ℝ} (hl : 0 < L) (hb : 0 < b) (hf : fits L b) :
    ∃ c : Curve, c.L = L ∧ c.K = 2*π+2*b := by
  rcases hf with h|⟨h₁,h₂⟩
  · exact smooth_model hl h (figure_model hb)
  · exact smooth_model hl h₂ (notch_model hb h₁)

end

end OMA.S_mo_361933

namespace OMA.S_mo_361933

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## Attainment and minimizers -/

lemma decrease {L b : ℝ} (hb : 0 < b) (h : fits L b) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ fits L a := by
  have he : ∀ᶠ a in 𝓝 b, 0 < a ∧ fits L a := by
    refine (eventually_gt_nhds hb).and ?_
    rcases h with h|⟨h₁,h₂⟩
    · have hc : ContinuousAt (fun a : ℝ => 4+2*a) b := by fun_prop
      exact (hc.eventually (lt_mem_nhds h)).mono fun _ ha => Or.inl ha
    · have hcos : 0 < cos (b/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      have ht : ContinuousAt (fun a : ℝ => tan (a/2)) b :=
        (continuousAt_tan.mpr hcos.ne').comp (f := fun a : ℝ => a/2) (continuousAt_id.div_const 2)
      have hc : ContinuousAt (fun a : ℝ => 2*π-a+2*tan (a/2)) b :=
        (continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul ht)
      exact ((eventually_lt_nhds h₁).and (hc.eventually (lt_mem_nhds h₂))).mono
        fun _ ha => Or.inr ha
  have hlt : ∀ᶠ a in 𝓝[<] b, a < b := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',hf⟩ := (hlt.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,ha',ha,hf⟩

lemma fits_short {L b : ℝ} (hb : 0 < b) (hb' : b ≤ π) (hf : fits L b) :
    L < 2*π+4 := by
  rcases hf with h|⟨h₁,h₂⟩
  · linarith
  · have ht := strictMonoOn_tan (show b/2 ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
      (show π/4 ∈ Ioo (-(π/2)) (π/2) by constructor <;> linarith [pi_pos]) (by linarith)
    rw [tan_pi_div_four] at ht
    linarith

lemma range_iff {L K : ℝ} (hL : 2*π < L) (hu : L < 4*π) (hk : K ≤ 4*π) :
    (∃ c : Curve, c.L = L ∧ c.K = K) ↔
      K = 4*π ∨ ∃ b : ℝ, 0 < b ∧ b < π ∧ K = 2*π+2*b ∧ fits L b := by
  have hl : 0 < L := by linarith [pi_pos]
  constructor
  · rintro ⟨c,rfl,rfl⟩
    rcases hk.eq_or_lt with he|he
    · exact Or.inl he
    rcases c.classify hL hk with ht|⟨b,hb,_,he',hf⟩
    · exact Or.inl (twice_total ht)
    exact Or.inr ⟨b,hb,by linarith,he',hf⟩
  · rintro (rfl|⟨b,hb,_,rfl,hf⟩)
    · exact double_circle hl hu
    · exact attained hl hb hf

lemma minimum_iff {L : ℝ} (hL : 2*π < L) (hu : L < 4*π)
    (c : Curve) (hc : c.L = L) :
    (∀ d : Curve, d.L = L → c.K ≤ d.K) ↔ 2*π+4 ≤ L ∧ twice c := by
  have hl : 0 < L := by linarith [pi_pos]
  constructor
  · intro hm
    obtain ⟨d,hd,hd'⟩ := double_circle hl hu
    have hk := (hm d hd).trans_eq hd'
    have hnot (b : ℝ) (hb : 0 < b) (he : c.K = 2*π+2*b) (hf : fits L b) : False := by
      obtain ⟨a,ha,ha',hf'⟩ := decrease hb hf
      obtain ⟨p,hp,hp'⟩ := attained hl ha hf'
      linarith [hm p hp]
    rcases c.classify (by rwa [hc]) hk with ht|⟨b,hb,_,he,hf⟩
    · refine ⟨?_,ht⟩
      by_contra! hn
      exact hnot π pi_pos (by rw [twice_total ht]; ring) (Or.inl (by linarith))
    · exact (hnot b hb he (by rwa [← hc])).elim
  · rintro ⟨hcut,ht⟩ d hd
    rw [twice_total ht]
    by_contra! hk
    rcases d.classify (by rwa [hd]) hk.le with ht'|⟨b,hb,hb',_,hf⟩
    · exact hk.ne (twice_total ht')
    · linarith [fits_short hb hb' hf]

end

end OMA.S_mo_361933

theorem OMA.solution : type_of% @OMA.S_mo_361933.main := by
  intro L hl hu
  exact ⟨fun _ hk => OMA.S_mo_361933.range_iff hl hu hk,
    OMA.S_mo_361933.minimum_iff hl hu⟩

