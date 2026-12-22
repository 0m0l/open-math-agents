import OMAStatements.S_mo_123415
import Mathlib

/-!
# Optimal state for a vanishing control penalty
Credit: @Cameron-Lyons
Source: https://mathoverflow.net/questions/123415/optimal-control

Use the coordinates z,w in which z' = w and the input enters w' with unit gain.
Completing a square gives a storage identity for arbitrary locally absolutely
continuous trajectories. An auxiliary scalar estimate controls storage along
every finite-cost competitor, without any boundary condition at infinity.
Equality forces the same closed-loop motion for every optimizer.

Construct that motion for each positive penalty, including repeated and nonreal
roots. In the unobservable case, retain the unpenalized mode even when it grows.
Finally, separate a fast and a finite rate when q ≠ 0. When q = 0 both components
vanish at every positive time by exponential damping.
-/

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-! ## A coordinate with relative degree two

Here p,q are the entries of the input column. Controllability makes
the change from (x,y) to (z,w) invertible, with z' = w. -/

def τ := s.a + s.d
def δ := s.a*s.d - s.b*s.c
def e := s.c*s.p - s.a*s.q
def f := s.b*s.q - s.d*s.p
def Z (x y : ℝ) := (s.p*y - s.q*x)/s.D
def W (x y : ℝ) := (s.e*x - s.f*y)/s.D
def z₀ := s.Z s.x₀ s.y₀
def w₀ := s.W s.x₀ s.y₀
def z (r : Path) (t : ℝ) := s.Z (r.x t) (r.y t)
def w (r : Path) (t : ℝ) := s.W (r.x t) (r.y t)

lemma det_id : s.p*s.e - s.q*s.f = s.D := by unfold e f D; ring
lemma det_out : s.c*s.D = s.e^2 + s.τ*s.q*s.e + s.δ*s.q^2 := by
  unfold e D τ δ
  ring

lemma back_x (hs : s.D ≠ 0) (x y : ℝ) : s.p*s.W x y + s.f*s.Z x y = x := by
  unfold Z W
  field_simp
  linear_combination x*s.det_id

lemma back_y (hs : s.D ≠ 0) (x y : ℝ) : s.q*s.W x y + s.e*s.Z x y = y := by
  unfold Z W
  field_simp
  linear_combination y*s.det_id

lemma back_z (hs : s.D ≠ 0) (z w : ℝ) : s.Z (s.p*w+s.f*z) (s.q*w+s.e*z) = z := by
  unfold Z
  rw [div_eq_iff hs]
  linear_combination z*s.det_id

lemma back_w (hs : s.D ≠ 0) (z w : ℝ) : s.W (s.p*w+s.f*z) (s.q*w+s.e*z) = w := by
  unfold W
  rw [div_eq_iff hs]
  linear_combination w*s.det_id

lemma z_deriv {x y : ℝ → ℝ} {t u : ℝ}
    (hx : HasDerivAt x (s.a*x t + s.b*y t + s.p*u) t)
    (hy : HasDerivAt y (s.c*x t + s.d*y t + s.q*u) t) :
    HasDerivAt (fun a => s.Z (x a) (y a)) (s.W (x t) (y t)) t := by
  convert (((hy.const_mul s.p).sub (hx.const_mul s.q)).div_const s.D) using 1 <;> try rfl
  unfold W e f
  ring

lemma w_deriv (hs : s.D ≠ 0) {x y : ℝ → ℝ} {t u : ℝ}
    (hx : HasDerivAt x (s.a*x t + s.b*y t + s.p*u) t)
    (hy : HasDerivAt y (s.c*x t + s.d*y t + s.q*u) t) :
    HasDerivAt (fun a => s.W (x a) (y a))
      (-s.δ*s.Z (x t) (y t) + s.τ*s.W (x t) (y t) + u) t := by
  convert (((hx.const_mul s.e).sub (hy.const_mul s.f)).div_const s.D) using 1 <;> try rfl
  unfold W Z
  field_simp
  unfold e f D τ δ
  ring

lemma rebuild_x (z w u : ℝ) :
    s.p*(-s.δ*z+s.τ*w+u)+s.f*w =
      s.a*(s.p*w+s.f*z)+s.b*(s.q*w+s.e*z)+s.p*u := by unfold e f δ τ; ring
lemma rebuild_y (z w u : ℝ) :
    s.q*(-s.δ*z+s.τ*w+u)+s.e*w =
      s.c*(s.p*w+s.f*z)+s.d*(s.q*w+s.e*z)+s.q*u := by unfold e f δ τ; ring

lemma init_z {r : Path} (hr : s.admissible r) : s.z r 0 = s.z₀ := by
  unfold z z₀
  rw [hr.1,hr.2.1]
lemma init_w {r : Path} (hr : s.admissible r) : s.w r 0 = s.w₀ := by
  unfold w w₀
  rw [hr.1,hr.2.1]

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Almost-everywhere differential inequalities on finite intervals. -/

abbrev AC (f : ℝ → ℝ) (T : ℝ) := AbsolutelyContinuousOnInterval f 0 T

lemma ac_sq {f : ℝ → ℝ} {T : ℝ} (hf : AC f T) : AC (fun t => f t ^ 2) T := by
  simp only [sq]
  exact hf.mul hf

lemma ac_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (T : ℝ) : AC f T :=
  hf.contDiffOn.absolutelyContinuousOnInterval

lemma slope_lower {F : ℝ → ℝ} {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : AC F b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 b), a ≤ t → k ≤ deriv F t) :
    k*(b-a) ≤ F b - F a := by
  have hf : AbsolutelyContinuousOnInterval F a b := hc.mono (by
    rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha)
  have hp : (fun _ => k) ≤ᵐ[volume.restrict (Icc a b)] deriv F := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha) hd,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t h ht
    exact h ht.1
  have h := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const (c := k)) hf.intervalIntegrable_deriv hp
  rw [hf.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h
  exact h

lemma ac_le {F : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : AC F b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ deriv F t) : F a ≤ F b := by
  have h := slope_lower (k := 0) ha hab hc (hd.mono fun _ ht _ => ht)
  linarith

lemma ac_ge {F : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : AC F b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 b), deriv F t ≤ 0) : F b ≤ F a := by
  have h := ac_le ha hab hc.neg (by
    filter_upwards [hd] with t h
    change 0 ≤ deriv (fun x => -F x) t
    simpa only [deriv.fun_neg,neg_nonneg] using h)
  exact neg_le_neg_iff.1 h

lemma ac_eq {F : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : AC F b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 b), deriv F t = 0) : F b = F a :=
  le_antisymm (ac_ge ha hab hc (hd.mono fun _ ht => ht.le))
    (ac_le ha hab hc (hd.mono fun _ ht => ht.ge))

namespace System
variable {s : System} {r : Path} {T : ℝ}

lemma density_integrable (hr : s.admissible r) (hT : 0 < T) (ε : ℝ) :
    IntervalIntegrable (fun t => r.y t ^ 2 + ε*r.u t ^ 2) volume 0 T := by
  obtain ⟨_,hy,_,hu,_⟩ := hr.2.2 T hT
  exact ((ac_sq hy).continuousOn.intervalIntegrable).add (hu.const_mul ε)

lemma ac_cost (hr : s.admissible r) (hT : 0 < T) (ε : ℝ) : AC (r.cost ε) T :=
  (density_integrable hr hT ε).absolutelyContinuousOnInterval_intervalIntegral (by simp)

lemma dcost (hr : s.admissible r) (hT : 0 < T) (ε : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (r.cost ε) (r.y t ^ 2 + ε*r.u t ^ 2) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(density_integrable hr hT ε).ae_hasDerivAt_integral] with t h ht
  exact h (by rwa [uIcc_of_le hT.le]) 0 (by simp)

lemma cost_mono (hr : s.admissible r) {ε : ℝ} (he : 0 < ε) {a b : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) (hb' : 0 < b) : r.cost ε a ≤ r.cost ε b := by
  refine ac_le ha hb (ac_cost hr hb' ε) ?_
  filter_upwards [dcost hr hb' ε] with t ht
  rw [ht.deriv]
  positivity

lemma cost_zero (r : Path) (ε : ℝ) : r.cost ε 0 = 0 := by simp [Path.cost]

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-! ## Completing the square

The residual squared is exactly the rate of increase of the cost so far plus
a quadratic function of the current state. The parameters α and β are chosen
later to make the residual equation solvable with the desired asymptotics. -/

def form (ε α β z w : ℝ) :=
  (ε*(α+s.τ))*w^2 + (2*ε*(β-s.δ))*(w*z) + (ε*(α*β+s.τ*s.δ)-s.q*s.e)*z^2

def store (ε α β : ℝ) (r : Path) (t : ℝ) := s.form ε α β (s.z r t) (s.w r t)
def total (ε α β : ℝ) (r : Path) (t : ℝ) := r.cost ε t + s.store ε α β r t
def residual (α β : ℝ) (r : Path) (t : ℝ) :=
  r.u t + (α+s.τ)*s.w r t + (β-s.δ)*s.z r t

structure Factors (ε α β : ℝ) : Prop where
  pos : 0 < ε
  alpha : ε*(α^2-s.τ^2-2*(β-s.δ)) = s.q^2
  beta : ε*(β^2-s.δ^2) = s.e^2
  hidden : s.c = 0 → ∃ μ : ℝ, 0 < μ ∧ ε*(μ^2-s.d^2) = s.q^2 ∧
    α = μ-s.a ∧ β = -s.a*μ

lemma init_total {r : Path} (hr : s.admissible r) (ε α β : ℝ) :
    s.total ε α β r 0 = s.form ε α β s.z₀ s.w₀ := by
  rw [total,store,cost_zero,zero_add,s.init_z hr,s.init_w hr]

lemma ac_state {r : Path} (hr : s.admissible r) {T : ℝ} (hT : 0 < T) :
    AC (s.z r) T ∧ AC (s.w r) T := by
  obtain ⟨hx,hy,_⟩ := hr.2.2 T hT
  unfold z w Z W
  simp only [div_eq_inv_mul]
  exact ⟨(((hy.const_mul s.p).sub (hx.const_mul s.q)).const_mul _),
    (((hx.const_mul s.e).sub (hy.const_mul s.f)).const_mul _)⟩

lemma ac_total {r : Path} (hr : s.admissible r) {T : ℝ} (hT : 0 < T) (ε α β : ℝ) :
    AC (s.total ε α β r) T := by
  obtain ⟨hz,hw⟩ := s.ac_state hr hT
  exact (ac_cost hr hT ε).fun_add
    ((((ac_sq hw).const_mul _).fun_add ((hw.fun_mul hz).const_mul _)).fun_add
      ((ac_sq hz).const_mul _))

lemma state_deriv (hs : s.D ≠ 0) {r : Path} (hr : s.admissible r) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (s.z r) (s.w r t) t ∧
      HasDerivAt (s.w r) (-s.δ*s.z r t + s.τ*s.w r t + r.u t) t := by
  filter_upwards [(hr.2.2 T hT).2.2.2.2] with t ht
  exact ⟨s.z_deriv ht.1 ht.2, s.w_deriv hs ht.1 ht.2⟩

lemma total_deriv (hs : s.D ≠ 0) {r : Path} (hr : s.admissible r) {T : ℝ} (hT : 0 < T)
    {ε α β : ℝ} (hf : s.Factors ε α β) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (s.total ε α β r) (ε*(s.residual α β r t)^2) t := by
  filter_upwards [s.state_deriv hs hr hT,dcost hr hT ε] with t ht h
  obtain ⟨hz,hw⟩ := ht
  have hd := h.add (((((hw.pow 2).const_mul (ε*(α+s.τ))).add
    ((hw.mul hz).const_mul (2*ε*(β-s.δ))))).add
      ((hz.pow 2).const_mul (ε*(α*β+s.τ*s.δ)-s.q*s.e)))
  convert hd using 1 <;> try rfl
  unfold residual
  have hy : r.y t = s.q*s.w r t + s.e*s.z r t := (s.back_y hs _ _).symm
  rw [hy]
  norm_num
  linear_combination (s.w r t)^2*hf.alpha + (s.z r t)^2*hf.beta

lemma total_mono (hs : s.D ≠ 0) {r : Path} (hr : s.admissible r)
    {ε α β : ℝ} (hf : s.Factors ε α β) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    s.total ε α β r a ≤ s.total ε α β r b := by
  apply ac_le ha hab (s.ac_total hr hb _ _ _)
  filter_upwards [s.total_deriv hs hr hb hf] with t ht
  rw [ht.deriv]
  exact mul_nonneg hf.pos.le (sq_nonneg _)

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! Controlling the state terms at large times. We use an output injection
to obtain a dissipative scalar equation, without any terminal assumption. -/

lemma quad_bound (A B C z w : ℝ) :
    A*w^2+B*(w*z)+C*z^2 ≤ (|A|+|B|+|C|)*(z^2+w^2) := by
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg w)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg z)
  have h₃ : |w*z| ≤ z^2+w^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w-z),sq_nonneg (w+z)]
  have h₄ := (le_abs_self (B*(w*z))).trans_eq (abs_mul B (w*z))
  linarith [mul_le_mul_of_nonneg_left h₃ (abs_nonneg B),mul_nonneg (abs_nonneg A) (sq_nonneg z),
    mul_nonneg (abs_nonneg C) (sq_nonneg w)]

lemma lin_bound (a b x y : ℝ) : (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (a*y-b*x)]

namespace System
variable (s : System)

def obs (x y : ℝ) := s.c*x-(s.a+1)*y
def gainY := s.c*s.b-(s.a+1)*(s.d+1)
def gainU := s.c*s.p-(s.a+1)*s.q

lemma hidden_factor {ε μ : ℝ} (hc : s.c = 0) (hμ : ε*(μ^2-s.d^2) = s.q^2) (z w : ℝ) :
    s.form ε (μ-s.a) (-s.a*μ) z w = ε*(μ+s.d)*(w-s.a*z)^2 := by
  unfold form τ δ e
  rw [hc]
  linear_combination -s.a*z^2*hμ

lemma coord_bound (hc : s.c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, s.Z x y ^ 2 + s.W x y ^ 2 ≤ C*(s.obs x y ^ 2+y^2) := by
  let A := (-s.q/s.D)^2 + (s.p/s.D)^2
  let B := (s.e/s.D)^2 + (-s.f/s.D)^2
  let C := (1/s.c)^2+((s.a+1)/s.c)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨(A+B)*(C+1),by positivity,fun x y => ?_⟩
  have hx : x = 1/s.c*s.obs x y+(s.a+1)/s.c*y := by
    unfold obs
    field_simp
    ring
  have h₁ : s.Z x y ^ 2 ≤ A*(x^2+y^2) := by
    rw [show s.Z x y = -s.q/s.D*x + s.p/s.D*y by unfold Z; ring]
    exact lin_bound _ _ _ _
  have h₂ : s.W x y ^ 2 ≤ B*(x^2+y^2) := by
    rw [show s.W x y = s.e/s.D*x + -s.f/s.D*y by unfold W; ring]
    exact lin_bound _ _ _ _
  have h₃ : x^2 ≤ C*(s.obs x y ^ 2+y^2) := by
    have h := lin_bound (1/s.c) ((s.a+1)/s.c) (s.obs x y) y
    rw [← hx] at h
    exact h
  rw [mul_assoc (A+B)]
  exact (show s.Z x y ^ 2 + s.W x y ^ 2 ≤ (A+B)*(x^2+y^2) by linarith).trans
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (s.obs x y)]) (add_nonneg hA hB))

lemma q_ne (hs : s.D ≠ 0) (hc : s.c = 0) : s.q ≠ 0 := by
  intro hq
  exact hs (by simp [D,hq,hc])

lemma form_bound (hs : s.D ≠ 0) {ε α β : ℝ} (hf : s.Factors ε α β) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x y, s.form ε α β (s.Z x y) (s.W x y) ≤ k*(s.obs x y ^ 2+y^2) := by
  by_cases hc : s.c = 0
  · obtain ⟨μ,_,hμ,rfl,rfl⟩ := hf.hidden hc
    have hq := s.q_ne hs hc
    refine ⟨|ε*(μ+s.d)/s.q^2|,abs_nonneg _,fun x y => ?_⟩
    have hy : y = s.q*(s.W x y-s.a*s.Z x y) := by
      have h := s.back_y hs x y
      unfold e at h
      rw [hc] at h
      linarith
    rw [s.hidden_factor hc hμ]
    have he : ε*(μ+s.d)*(s.W x y-s.a*s.Z x y)^2 = ε*(μ+s.d)/s.q^2*y^2 := by
      conv => rhs; rw [hy]
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg y)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))
  obtain ⟨C,hC,hb⟩ := s.coord_bound hc
  let A := ε*(α+s.τ)
  let B := 2*ε*(β-s.δ)
  let D := ε*(α*β+s.τ*s.δ)-s.q*s.e
  refine ⟨(|A|+|B|+|D|)*C, by positivity,fun x y => ?_⟩
  rw [mul_assoc]
  exact (quad_bound A B D _ _).trans (mul_le_mul_of_nonneg_left (hb x y) (by positivity))

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

lemma dissipation {k ε S z y u h l : ℝ} (hk : 0 ≤ k) (he : 0 < ε)
    (hb : S ≤ k*(z^2+y^2)) :
    S ≤ k*(1+2*h^2+2*l^2/ε)*(y^2+ε*u^2) - k*(2*z*(-z+h*y+l*u)) := by
  have h₁ : 0 ≤ 2*((h*y)^2+(l*u)^2)-2*z*(h*y+l*u)+z^2 := by
    nlinarith [sq_nonneg (z-h*y-l*u),sq_nonneg (h*y-l*u)]
  have h₂ : 0 ≤ (1+2*h^2)*ε*u^2 := by positivity
  have h₃ : 0 ≤ 2*l^2/ε*y^2 := by positivity
  have h₄ : 2*l^2/ε*ε = 2*l^2 := div_mul_cancel₀ _ he.ne'
  apply hb.trans
  rw [mul_assoc,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk
  linarith [congrArg (· * u^2) h₄]

namespace System
variable (s : System)

def V (r : Path) (t : ℝ) := s.obs (r.x t) (r.y t) ^ 2

lemma acV {r : Path} (hr : s.admissible r) {T : ℝ} (hT : 0 < T) :
    AC (s.V r) T := by
  obtain ⟨hx,hy,_⟩ := hr.2.2 T hT
  exact ac_sq ((hx.const_mul s.c).fun_sub (hy.const_mul (s.a+1)))

lemma derV {r : Path} (hr : s.admissible r) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
    let z := s.obs (r.x t) (r.y t)
    HasDerivAt (s.V r) (2*z*(-z+s.gainY*r.y t+s.gainU*r.u t)) t := by
  filter_upwards [(hr.2.2 T hT).2.2.2.2] with t ht
  dsimp only
  convert (((ht.1.const_mul s.c).sub (ht.2.const_mul (s.a+1))).pow 2) using 1 <;> try rfl
  unfold obs gainY gainU
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply]
  ring

/-- A bound on the cost over all finite horizons also bounds the total
with the quadratic endpoint term. No state limit at infinity is assumed. -/
lemma total_le (hs : s.D ≠ 0) {r : Path} (hr : s.admissible r)
    {ε α β : ℝ} (hf : s.Factors ε α β) {J : ℝ}
    (hJ : ∀ T : ℝ, 0 < T → r.cost ε T ≤ J) {a : ℝ} (ha : 0 ≤ a) :
    s.total ε α β r a ≤ J := by
  obtain ⟨k,hk,hB⟩ := s.form_bound hs hf
  let M := k*(1+2*s.gainY^2+2*s.gainU^2/ε)
  let F := fun t => M*r.cost ε t - k*s.V r t
  have hε := hf.pos
  have hM : 0 ≤ M := by unfold M; positivity
  by_contra! hn
  let η := s.total ε α β r a - J
  have hη : 0 < η := sub_pos.2 hn
  obtain ⟨b,hb₁,hb₂⟩ := exists_gt (max a (a+(M*J-F a)/η)) |>.imp
    (fun _ h => max_lt_iff.mp h)
  have hb := ha.trans_lt hb₁
  have hbound : F b ≤ M*J := (sub_le_self _ (mul_nonneg hk (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hJ b hb) hM)
  have hc : AC F b := ((ac_cost hr hb ε).const_mul M).fun_sub ((s.acV hr hb).const_mul k)
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 b), a ≤ t → η ≤ deriv F t := by
    filter_upwards [s.derV hr hb,dcost hr hb ε,ae_restrict_mem measurableSet_Icc]
      with t hV hC ht hat
    have ht₀ : s.total ε α β r a ≤ s.total ε α β r t := by
      rcases ht.1.eq_or_lt with he|ht'
      · rw [show a=t by linarith]
      · exact s.total_mono hs hr hf ha hat ht'
    have hct : r.cost ε t ≤ J := (cost_mono hr hε ht.1 ht.2 hb).trans (hJ b hb)
    have hle : η ≤ s.store ε α β r t := by
      unfold η
      change s.total ε α β r a ≤ r.cost ε t + s.store ε α β r t at ht₀
      linarith
    have hder := (hC.const_mul M).sub (hV.const_mul k)
    exact (hle.trans (dissipation (h := s.gainY) (l := s.gainU) (u := r.u t) hk hε
      (hB (r.x t) (r.y t)))).trans_eq hder.deriv.symm
  have hit := slope_lower ha hb₁.le hc hd
  have hgt : (M*J-F a)/η < b-a := by linarith
  linarith [(div_lt_iff₀ hη).mp hgt]

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-! The exact optimum follows by comparison with one path whose residual
vanishes and whose terminal storage tends to zero. -/

structure Candidate (ε α β : ℝ) (r : Path) : Prop where
  adm : s.admissible r
  zero : ∀ t, s.residual α β r t = 0
  terminal : Tendsto (s.store ε α β r) atTop (𝓝 0)

variable {s : System} {r v : Path} {ε α β : ℝ}

lemma Candidate.bound (h : s.Candidate ε α β r) (hs : s.D ≠ 0) (hf : s.Factors ε α β) :
    ∀ a : ℝ, 0 < a → r.cost ε a ≤ s.form ε α β s.z₀ s.w₀ := by
  intro a ha
  have he := (tendsto_const_nhds (x := r.cost ε a) (f := atTop)).add h.terminal
  rw [add_zero] at he
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop a] with b hb
  have hb' := ha.trans_le hb
  have h₀ : s.total ε α β r b = s.total ε α β r 0 := by
    apply ac_eq le_rfl hb'.le (s.ac_total h.adm hb' _ _ _)
    filter_upwards [s.total_deriv hs h.adm hb' hf] with t ht
    rw [ht.deriv,h.zero]
    ring
  rw [s.init_total h.adm] at h₀
  exact (add_le_add_left (cost_mono h.adm hf.pos ha.le hb hb') (s.store ε α β r b)).trans_eq h₀

lemma Candidate.opt (h : s.Candidate ε α β r) (hs : s.D ≠ 0) (hf : s.Factors ε α β) :
    s.optimal ε r := by
  refine ⟨h.adm,_,h.bound hs hf,fun v J hv hJ => ?_⟩
  rw [← s.init_total hv]
  exact s.total_le hs hv hf hJ le_rfl

lemma Candidate.equal (h : s.Candidate ε α β r) (hs : s.D ≠ 0) (hf : s.Factors ε α β)
    (hv : s.optimal ε v) {t : ℝ} (ht : 0 ≤ t) :
    s.total ε α β v t = s.form ε α β s.z₀ s.w₀ := by
  obtain ⟨ha,J,hJ,hmin⟩ := hv
  apply le_antisymm ((s.total_le hs ha hf hJ ht).trans (hmin _ _ h.adm (h.bound hs hf)))
  rw [← s.init_total ha]
  rcases ht.eq_or_lt with h₁|h₁
  · rw [← h₁]
  exact s.total_mono hs ha hf le_rfl ht h₁

lemma Candidate.opt_feedback (h : s.Candidate ε α β r) (hs : s.D ≠ 0)
    (hf : s.Factors ε α β) (hv : s.optimal ε v) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), s.residual α β v t = 0 := by
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [s.total_deriv hs hv.1 hT hf,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hn] with t hd ht ht'
  have hp := ht.1.lt_of_ne ht'.symm
  have he : s.total ε α β v =ᶠ[𝓝 t] fun _ => s.form ε α β s.z₀ s.w₀ := by
    filter_upwards [lt_mem_nhds hp] with u hu
    exact h.equal hs hf hv (le_of_lt hu)
  have hz := hd.unique ((hasDerivAt_const t _).congr_of_eventuallyEq he)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hf.pos.ne')

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- Uniqueness for the homogeneous closed-loop system in the locally
absolutely continuous class. -/
lemma ode_zero {z w : ℝ → ℝ} {α β T : ℝ} (hT : 0 < T) (hz : AC z T) (hw : AC w T)
    (hz₀ : z 0 = 0) (hw₀ : w 0 = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt z (w t) t ∧ HasDerivAt w (-β*z t-α*w t) t) :
    z T = 0 ∧ w T = 0 := by
  let k := |-2*α|+|2-2*β|+|(0:ℝ)|
  let E := fun t => exp (-k*t)*(z t ^ 2 + w t ^ 2)
  have hg : ContDiff ℝ 1 (fun t => exp (-k*t)) := (contDiff_const.mul contDiff_id).exp
  have hE : AC E T := (ac_of_smooth hg T).fun_mul ((ac_sq hz).fun_add (ac_sq hw))
  have hdec : E T ≤ E 0 := by
    refine ac_ge le_rfl hT.le hE ?_
    filter_upwards [hd] with t ht
    have he := ((hasDerivAt_id' t).const_mul (-k)).exp
    have hu : HasDerivAt E _ t := he.mul ((ht.1.pow 2).add (ht.2.pow 2))
    rw [hu.deriv]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    have hb : 2*z t*w t + 2*w t*(-β*z t-α*w t) ≤ k*(z t^2+w t^2) := by
      unfold k
      linarith [quad_bound (-2*α) (2-2*β) 0 (z t) (w t)]
    linarith [mul_le_mul_of_nonneg_left hb (exp_pos (-k*t)).le]
  simp only [E,hz₀,hw₀,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,mul_zero] at hdec
  have hsq : z T ^ 2 + w T ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hdec (exp_pos _)
  constructor <;> nlinarith [sq_nonneg (z T),sq_nonneg (w T)]

namespace System
variable {s : System} {ε α β : ℝ} {r v : Path}

lemma closed_deriv (hs : s.D ≠ 0) (hr : s.admissible r) {T : ℝ} (hT : 0 < T)
    (hz : ∀ᵐ t ∂volume.restrict (Icc 0 T), s.residual α β r t = 0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (s.z r) (s.w r t) t ∧
      HasDerivAt (s.w r) (-β*s.z r t-α*s.w r t) t := by
  filter_upwards [s.state_deriv hs hr hT,hz] with t ht he
  unfold residual at he
  refine ⟨ht.1,?_⟩
  convert ht.2 using 1
  linarith

lemma Candidate.unique (h : s.Candidate ε α β r) (hs : s.D ≠ 0)
    (hf : s.Factors ε α β) (hv : s.optimal ε v) {T : ℝ} (hT : 0 < T) :
    (v.x T,v.y T) = (r.x T,r.y T) := by
  obtain ⟨hz,hw⟩ := s.ac_state hv.1 hT
  obtain ⟨hz',hw'⟩ := s.ac_state h.adm hT
  have he := ode_zero (α := α) (β := β) hT (hz.fun_sub hz') (hw.fun_sub hw')
    (by rw [s.init_z hv.1,s.init_z h.adm,sub_self]) (by rw [s.init_w hv.1,s.init_w h.adm,sub_self])
    (by
      filter_upwards [closed_deriv hs hv.1 hT (h.opt_feedback hs hf hv hT),
        closed_deriv (α := α) (β := β) hs h.adm hT (Eventually.of_forall h.zero)]
        with t h₁ h₂
      refine ⟨h₁.1.sub h₂.1,?_⟩
      convert h₁.2.sub h₂.2 using 1 <;> try rfl
      ring)
  have hx (p : Path) : p.x T = s.p*s.w p T + s.f*s.z p T := (s.back_x hs _ _).symm
  have hy (p : Path) : p.y T = s.q*s.w p T + s.e*s.z p T := (s.back_y hs _ _).symm
  rw [hx v,hy v,hx r,hy r,sub_eq_zero.mp he.1,sub_eq_zero.mp he.2]

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-! A smooth solution of the feedback equation supplies the optimizer
once its quadratic endpoint term tends to zero. -/

structure Motion (α β : ℝ) (z w : ℝ → ℝ) : Prop where
  z0 : z 0 = s.z₀
  w0 : w 0 = s.w₀
  dz : ∀ t, HasDerivAt z (w t) t
  dw : ∀ t, HasDerivAt w (-β*z t-α*w t) t

def run (α β : ℝ) (z w : ℝ → ℝ) : Path where
  x t := s.p*w t+s.f*z t
  y t := s.q*w t+s.e*z t
  u t := -((α+s.τ)*w t+(β-s.δ)*z t)

def Represents (ε : ℝ) (z w : ℝ → ℝ) : Prop :=
  (∃ r, s.optimal ε r) ∧ ∀ r, s.optimal ε r → ∀ t : ℝ, 0 < t →
    (r.x t,r.y t) = (s.p*w t+s.f*z t,s.q*w t+s.e*z t)

variable {s : System} {z w : ℝ → ℝ} {ε α β : ℝ}

lemma Motion.admissible (h : s.Motion α β z w) (hs : s.D ≠ 0) :
    s.admissible (s.run α β z w) := by
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.dz t).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (h.dw t).continuousAt
  have dz : ContDiff ℝ 1 z := contDiff_one_iff_deriv.mpr
    ⟨fun t => (h.dz t).differentiableAt,by rwa [show deriv z = w from funext fun t => (h.dz t).deriv]⟩
  have dw : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr
    ⟨fun t => (h.dw t).differentiableAt,by
      rw [show deriv w = fun t => -β*z t-α*w t from funext fun t => (h.dw t).deriv]
      fun_prop⟩
  have cx : ContDiff ℝ 1 (s.run α β z w).x := by simp only [run]; fun_prop
  have cy : ContDiff ℝ 1 (s.run α β z w).y := by simp only [run]; fun_prop
  have cu : Continuous (s.run α β z w).u := by simp only [run]; fun_prop
  refine ⟨?_,?_,fun T _ => ⟨ac_of_smooth cx T,ac_of_smooth cy T,cu.intervalIntegrable _ _,
    (cu.pow 2).intervalIntegrable _ _,Eventually.of_forall (fun t => ?_)⟩⟩
  · simp only [run,h.z0,h.w0,z₀,w₀,s.back_x hs]
  · simp only [run,h.z0,h.w0,z₀,w₀,s.back_y hs]
  · have hv : -β*z t-α*w t = -s.δ*z t+s.τ*w t+(s.run α β z w).u t := by
      simp only [run]
      ring
    have hx := ((h.dw t).const_mul s.p).add ((h.dz t).const_mul s.f)
    have hy := ((h.dw t).const_mul s.q).add ((h.dz t).const_mul s.e)
    rw [hv,s.rebuild_x] at hx
    rw [hv,s.rebuild_y] at hy
    exact ⟨hx,hy⟩

lemma Motion.rep (h : s.Motion α β z w) (hs : s.D ≠ 0) (hf : s.Factors ε α β)
    (hend : Tendsto (fun t => s.form ε α β (z t) (w t)) atTop (𝓝 0)) :
    s.Represents ε z w := by
  have hz : s.z (s.run α β z w) = z := funext fun t => s.back_z hs (z t) (w t)
  have hw : s.w (s.run α β z w) = w := funext fun t => s.back_w hs (z t) (w t)
  have hc : s.Candidate ε α β (s.run α β z w) := by
    refine ⟨h.admissible hs,?_,?_⟩
    · intro t
      rw [residual,hz,hw]
      simp only [run]
      ring
    · unfold store
      rw [hz,hw]
      exact hend
  exact ⟨⟨_,hc.opt hs hf⟩,fun _ hv _ ht => hc.unique hs hf hv ht⟩

lemma Motion.stable (h : s.Motion α β z w) (hs : s.D ≠ 0) (hf : s.Factors ε α β)
    (hz : Tendsto z atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) : s.Represents ε z w := by
  apply h.rep hs hf
  have hc : Continuous (fun p : ℝ × ℝ => s.form ε α β p.1 p.2) := by unfold form; fun_prop
  simpa [Function.comp_def,form] using
    (hc.tendsto (0,0)).comp (hz.prodMk_nhds hw)

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## Real characteristic roots, including a repeated root -/

def fade (l t : ℝ) := exp (-(l*t))

lemma dfade (l t : ℝ) : HasDerivAt (fade l) (-l*fade l t) t := by
  convert ((hasDerivAt_id' t).const_mul l).neg.exp using 1 <;> try rfl
  simp only [fade,Pi.neg_apply]
  ring

lemma fade_zero (l : ℝ) : fade l 0 = 1 := by simp [fade]

lemma fade_limit {l : ℝ} (hl : 0 < l) : Tendsto (fade l) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)

lemma poly_fade {l : ℝ} (hl : 0 < l) (n : ℕ) :
    Tendsto (fun t => t^n*fade l t) atTop (𝓝 0) := by
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hl)
  have h := he.div_const (l^n)
  rw [zero_div] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [comp_apply,id_eq,mul_pow,fade]
  rw [div_eq_iff (pow_ne_zero n hl.ne')]
  ring

def kernel (l m t : ℝ) :=
  if l = m then t*fade l t else (fade l t - fade m t)/(m-l)

lemma kernel_zero (l m : ℝ) : kernel l m 0 = 0 := by simp [kernel,fade_zero]
lemma kernel_d (l m t : ℝ) :
    HasDerivAt (kernel l m) (-l*kernel l m t + fade m t) t := by
  by_cases h : l = m
  · subst m
    unfold kernel
    simp only [if_true]
    convert (hasDerivAt_id' t).mul (dfade l t) using 1 <;> try rfl
    ring
  · unfold kernel
    simp only [if_neg h]
    convert ((dfade l t).sub (dfade m t)).div_const (m-l) using 1 <;> try rfl
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    ring

lemma kernel_limit {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    Tendsto (kernel l m) atTop (𝓝 0) := by
  by_cases h : l = m
  · unfold kernel
    simpa [h] using poly_fade hm 1
  · unfold kernel
    simpa [h] using ((fade_limit hl).sub (fade_limit hm)).div_const (m-l)

namespace System
variable (s : System)

def realZ (l m t : ℝ) := s.z₀*fade l t + (s.w₀+l*s.z₀)*kernel l m t
def realW (l m t : ℝ) := -l*s.realZ l m t+(s.w₀+l*s.z₀)*fade m t

lemma real_motion (l m : ℝ) :
    s.Motion (l+m) (l*m) (s.realZ l m) (s.realW l m) := by
  have hd (t : ℝ) : HasDerivAt (s.realZ l m) (s.realW l m t) t := by
    convert ((dfade l t).const_mul s.z₀).add
      ((kernel_d l m t).const_mul (s.w₀+l*s.z₀)) using 1 <;> try rfl
    unfold realW realZ
    ring
  refine ⟨by simp [realZ,fade_zero,kernel_zero],?_,hd,fun t => ?_⟩
  · simp only [realW,realZ,fade_zero,kernel_zero]
    ring
  · convert ((hd t).const_mul (-l)).add
      ((dfade m t).const_mul (s.w₀+l*s.z₀)) using 1 <;> try rfl
    unfold realW
    ring

lemma real_stable (hs : s.D ≠ 0) {ε l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hf : s.Factors ε (l+m) (l*m)) : s.Represents ε (s.realZ l m) (s.realW l m) := by
  have hz : Tendsto (s.realZ l m) atTop (𝓝 0) := by
    unfold realZ
    simpa only [mul_zero,add_zero] using ((fade_limit hl).const_mul s.z₀).add
      ((kernel_limit hl hm).const_mul (s.w₀+l*s.z₀))
  apply (s.real_motion l m).stable hs hf hz
  unfold realW
  simpa only [mul_zero,add_zero] using (hz.const_mul (-l)).add ((fade_limit hm).const_mul (s.w₀+l*s.z₀))

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-- When c vanishes, only the scalar y dynamics enter the cost. In
particular we must retain a possibly growing unobservable solution. -/
def speed (ε : ℝ) := √(s.d^2+s.q^2/ε)

lemma speed_pos (hq : s.q ≠ 0) {ε : ℝ} (he : 0 < ε) : 0 < s.speed ε :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (sq_pos_of_ne_zero hq) he))

lemma speed_eq {ε : ℝ} (he : 0 < ε) : ε*((s.speed ε)^2-s.d^2) = s.q^2 := by
  rw [speed,sq_sqrt (by positivity),add_sub_cancel_left,mul_div_cancel₀ _ he.ne']

lemma hidden_motion (hs : s.D ≠ 0) (hc : s.c = 0) {ε : ℝ} (he : 0 < ε) :
    s.Represents ε (s.realZ (-s.a) (s.speed ε)) (s.realW (-s.a) (s.speed ε)) := by
  let m := s.speed ε
  have hm : 0 < m := s.speed_pos (s.q_ne hs hc) he
  have hm' : ε*(m^2-s.d^2) = s.q^2 := s.speed_eq he
  have hf : s.Factors ε (-s.a+m) (-s.a*m) := by
    refine ⟨he,?_,?_,fun _ => ⟨m,hm,hm',by ring,rfl⟩⟩
    · unfold τ δ
      rw [hc]
      linear_combination hm'
    · unfold δ e
      rw [hc]
      linear_combination s.a^2*hm'
  apply (s.real_motion (-s.a) m).rep hs hf
  have hz (t : ℝ) : s.realW (-s.a) m t-s.a*s.realZ (-s.a) m t =
      (s.w₀+ -s.a*s.z₀)*fade m t := by
    unfold realW
    ring
  simp_rw [show -s.a+m = m-s.a by ring,s.hidden_factor hc hm',hz]
  simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] using
    (((fade_limit hm).const_mul (s.w₀+ -s.a*s.z₀)).pow 2).const_mul (ε*(m+s.d))

/-- The two coefficients of the stable spectral factor in the observable case. -/
def bcoef (ε : ℝ) := √(s.δ^2+s.e^2/ε)
def acoef (ε : ℝ) := √(s.τ^2 + 2*(s.bcoef ε-s.δ) + s.q^2/ε)

lemma b_sq {ε : ℝ} (he : 0 < ε) : (s.bcoef ε)^2 = s.δ^2+s.e^2/ε := sq_sqrt (by positivity)
lemma d_le_b {ε : ℝ} (he : 0 < ε) : s.δ ≤ s.bcoef ε := by
  have hd : 0 ≤ s.bcoef ε := sqrt_nonneg _
  nlinarith [s.b_sq he,div_nonneg (sq_nonneg s.e) he.le]
lemma a_sq {ε : ℝ} (he : 0 < ε) :
    (s.acoef ε)^2 = s.τ^2 + 2*(s.bcoef ε-s.δ) + s.q^2/ε := by
  have := sub_nonneg.2 (s.d_le_b he)
  exact sq_sqrt (by positivity)

lemma b_pos (hs : s.D ≠ 0) (hc : s.c ≠ 0) {ε : ℝ} (he : 0 < ε) : 0 < s.bcoef ε := by
  apply sqrt_pos.mpr
  by_cases h : s.e = 0
  · have hd : s.δ ≠ 0 := by
      intro hd
      have h₀ := s.det_out
      rw [h,hd] at h₀
      exact mul_ne_zero hc hs (by linarith)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (div_nonneg (sq_nonneg _) he.le)
  exact add_pos_of_nonneg_of_pos (sq_nonneg s.δ) (div_pos (sq_pos_of_ne_zero h) he)

lemma e_ne (hs : s.D ≠ 0) (hq : s.q = 0) : s.e ≠ 0 := by
  intro he
  exact hs (by rw [← s.det_id,he,hq]; ring)

lemma a_pos (hs : s.D ≠ 0) {ε : ℝ} (he : 0 < ε) : 0 < s.acoef ε := by
  apply sqrt_pos.mpr
  have hd := sub_nonneg.2 (s.d_le_b he)
  by_cases hq : s.q = 0
  · have hlt : s.δ < s.bcoef ε := by
      have h' := div_pos (sq_pos_of_ne_zero (s.e_ne hs hq)) he
      nlinarith [s.b_sq he,show 0 ≤ s.bcoef ε from sqrt_nonneg _]
    have := sub_pos.2 hlt
    positivity
  exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (sq_pos_of_ne_zero hq) he)

lemma factors (hc : s.c ≠ 0) {ε : ℝ} (he : 0 < ε) : s.Factors ε (s.acoef ε) (s.bcoef ε) := by
  refine ⟨he,?_,?_,fun h => (hc h).elim⟩
  · rw [s.a_sq he]
    linarith [mul_div_cancel₀ (s.q^2) he.ne']
  · rw [s.b_sq he,add_sub_cancel_left,mul_div_cancel₀ _ he.ne']

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## A conjugate pair of characteristic roots -/

lemma small_times_trig {u v : ℝ → ℝ} {F : Filter ℝ} (hu : Tendsto u F (𝓝 0))
    (hv : ∀ t, |v t| ≤ 1) : Tendsto (fun t => u t*v t) F (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_zero_iff_abs_tendsto_zero _).mp hu) (fun t => abs_nonneg _) (fun t => ?_)
  simp only [comp_apply,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv t)

namespace System
variable (s : System)

def oscZ (ρ ν t : ℝ) :=
  fade ρ t*(s.z₀*cos (ν*t)+(s.w₀+ρ*s.z₀)/ν*sin (ν*t))
def oscW (ρ ν t : ℝ) :=
  fade ρ t*(s.w₀*cos (ν*t)-(ρ*s.w₀+(ρ^2+ν^2)*s.z₀)/ν*sin (ν*t))

lemma osc_motion (ρ : ℝ) {ν : ℝ} (ho : 0 < ν) :
    s.Motion (2*ρ) (ρ^2+ν^2) (s.oscZ ρ ν) (s.oscW ρ ν) := by
  refine ⟨by simp [oscZ,fade_zero],by simp [oscW,fade_zero],fun t => ?_,fun t => ?_⟩
  · have h := (hasDerivAt_id' t).const_mul ν
    convert (dfade ρ t).mul ((h.cos.const_mul s.z₀).add
      (h.sin.const_mul ((s.w₀+ρ*s.z₀)/ν))) using 1 <;> try rfl
    simp only [oscW,Pi.add_apply]
    field_simp
    ring
  · have h := (hasDerivAt_id' t).const_mul ν
    convert (dfade ρ t).mul ((h.cos.const_mul s.w₀).sub
      (h.sin.const_mul ((ρ*s.w₀+(ρ^2+ν^2)*s.z₀)/ν))) using 1 <;> try rfl
    simp only [oscZ,oscW,Pi.sub_apply]
    field_simp
    ring

lemma osc_stable (hs : s.D ≠ 0) {ε ρ ν : ℝ} (hr : 0 < ρ) (ho : 0 < ν)
    (hf : s.Factors ε (2*ρ) (ρ^2+ν^2)) : s.Represents ε (s.oscZ ρ ν) (s.oscW ρ ν) := by
  have hc := small_times_trig (v := fun t => cos (ν*t)) (fade_limit hr)
    (fun _ => abs_cos_le_one _)
  have hn := small_times_trig (v := fun t => sin (ν*t)) (fade_limit hr)
    (fun _ => abs_sin_le_one _)
  apply (s.osc_motion ρ ho).stable hs hf
  · have h := (hc.const_mul s.z₀).add (hn.const_mul ((s.w₀+ρ*s.z₀)/ν))
    simp only [mul_zero,add_zero] at h
    exact h.congr' (Eventually.of_forall fun t => by unfold oscZ; ring)
  · have h := (hc.const_mul s.w₀).sub (hn.const_mul ((ρ*s.w₀+(ρ^2+ν^2)*s.z₀)/ν))
    simp only [mul_zero,sub_zero] at h
    exact h.congr' (Eventually.of_forall fun t => by unfold oscW; ring)

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-! ## An optimizer exists at every positive penalty -/

def disc (ε : ℝ) := (s.acoef ε)^2-4*s.bcoef ε
def fast (ε : ℝ) := (s.acoef ε + √(s.disc ε))/2
def slow (ε : ℝ) := s.bcoef ε/s.fast ε
def damp (ε : ℝ) := s.acoef ε/2
def freq (ε : ℝ) := √(s.bcoef ε-(s.damp ε)^2)

lemma real_rep (hs : s.D ≠ 0) (hc : s.c ≠ 0) {ε : ℝ} (he : 0 < ε)
    (hd : 0 ≤ s.disc ε) :
    s.Represents ε (s.realZ (s.slow ε) (s.fast ε)) (s.realW (s.slow ε) (s.fast ε)) := by
  have hm : 0 < s.fast ε := half_pos (add_pos_of_pos_of_nonneg (s.a_pos hs he) (sqrt_nonneg _))
  have hl : 0 < s.slow ε := div_pos (s.b_pos hs hc he) hm
  have hsum : s.slow ε+s.fast ε = s.acoef ε := by
    rw [slow,← eq_sub_iff_add_eq,div_eq_iff hm.ne']
    unfold fast
    have h := sq_sqrt hd
    unfold disc at *
    linarith
  apply s.real_stable hs hl hm
  rw [hsum,slow,div_mul_cancel₀ _ hm.ne']
  exact s.factors hc he

lemma osc_rep (hs : s.D ≠ 0) (hc : s.c ≠ 0) {ε : ℝ} (he : 0 < ε)
    (hd : s.disc ε < 0) :
    s.Represents ε (s.oscZ (s.damp ε) (s.freq ε)) (s.oscW (s.damp ε) (s.freq ε)) := by
  have h : 0 < s.bcoef ε-(s.damp ε)^2 := by
    unfold disc at hd
    unfold damp
    linarith
  apply s.osc_stable hs (half_pos (s.a_pos hs he)) (sqrt_pos.mpr h)
  rw [sq_sqrt h.le,damp,add_sub_cancel,mul_div_cancel₀ _ two_ne_zero]
  exact s.factors hc he

lemma optimizer (hs : s.D ≠ 0) (ε : ℝ) (he : 0 < ε) : ∃ r : Path, s.optimal ε r := by
  by_cases hc : s.c = 0
  · exact (s.hidden_motion hs hc he).1
  rcases le_or_gt 0 (s.disc ε) with hd|hd
  · exact (s.real_rep hs hc he hd).1
  exact (s.osc_rep hs hc he hd).1

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## Passing to the limit along a real root and a diverging positive root -/

lemma fast_fades {m : ℝ → ℝ} (hm : Tendsto m (𝓝[>] 0) atTop)
    {t : ℝ} (ht : 0 < t) : Tendsto (fun ε => fade (m ε) t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (hm.atTop_mul_const ht)

lemma split_limit {l m : ℝ → ℝ} {k : ℝ} (hl : Tendsto l (𝓝[>] 0) (𝓝 k))
    (hm : Tendsto m (𝓝[>] 0) atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => kernel (l ε) (m ε) t) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun ε => m ε-l ε) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using hm.atTop_add hl.neg
  refine ((((hl.mul_const t).neg.rexp).sub (fast_fades hm ht)).div_atTop hd).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with ε h
  rw [kernel,if_neg (sub_pos.mp h).ne]
  rfl

namespace System
variable (s : System)

lemma state_limit {R : ℝ → Path} (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.optimal ε (R ε))
    {t : ℝ} (ht : 0 < t) {z w : ℝ → ℝ → ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.Represents ε (z ε) (w ε)) {Z W : ℝ}
    (hz : Tendsto (fun ε => z ε t) (𝓝[>] 0) (𝓝 Z))
    (hw : Tendsto (fun ε => w ε t) (𝓝[>] 0) (𝓝 W)) :
    Tendsto (fun ε => ((R ε).x t,(R ε).y t)) (𝓝[>] 0)
      (𝓝 (s.p*W+s.f*Z,s.q*W+s.e*Z)) := by
  refine (((hw.const_mul s.p).add (hz.const_mul s.f)).prodMk_nhds
    ((hw.const_mul s.q).add (hz.const_mul s.e))).congr' ?_
  filter_upwards [h,hR] with ε he hr
  exact (he.2 _ hr t ht).symm

lemma real_limit {R : ℝ → Path} (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.optimal ε (R ε))
    {t : ℝ} (ht : 0 < t) {l m : ℝ → ℝ} {k : ℝ} (hl : Tendsto l (𝓝[>] 0) (𝓝 k))
    (hm : Tendsto m (𝓝[>] 0) atTop)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.Represents ε (s.realZ (l ε) (m ε)) (s.realW (l ε) (m ε))) :
    Tendsto (fun ε => ((R ε).x t,(R ε).y t)) (𝓝[>] 0)
      (𝓝 ((s.f-s.p*k)*(s.z₀*fade k t),(s.e-s.q*k)*(s.z₀*fade k t))) := by
  have hc := (hl.mul_const s.z₀).const_add s.w₀
  have hz : Tendsto (fun ε => s.realZ (l ε) (m ε) t) (𝓝[>] 0) (𝓝 (s.z₀*fade k t)) := by
    simpa only [realZ,fade,mul_zero,add_zero] using
      (((hl.mul_const t).neg.rexp).const_mul s.z₀).add (hc.mul (split_limit hl hm ht))
  have hw : Tendsto (fun ε => s.realW (l ε) (m ε) t) (𝓝[>] 0) (𝓝 (-k*(s.z₀*fade k t))) := by
    simpa only [realW,mul_zero,add_zero] using (hl.neg.mul hz).add (hc.mul (fast_fades hm ht))
  convert s.state_limit hR ht (z := fun ε => s.realZ (l ε) (m ε))
    (w := fun ε => s.realW (l ε) (m ε)) h hz hw using 2
  congr 2 <;> ring

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-! ## Root asymptotics -/

lemma small_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin

lemma small_id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma small_sqrt : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
  simpa using small_id.sqrt

lemma large_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => x/ε) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hx

lemma large_of_scale {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (h : Tendsto (fun ε => √ε*f ε) (𝓝[>] 0) (𝓝 x)) : Tendsto f (𝓝[>] 0) atTop := by
  have h' : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small_sqrt,small_pos.mono fun _ he => sqrt_pos.mpr he⟩
  refine (h'.inv_tendsto_nhdsGT_zero.atTop_mul_pos hx h).congr' ?_
  filter_upwards [small_pos] with ε he
  change (√ε)⁻¹*(√ε*f ε) = f ε
  rw [inv_mul_cancel_left₀ (sqrt_pos.mpr he).ne']

namespace System
variable (s : System)

lemma scaled_b : Tendsto (fun ε => √ε*s.bcoef ε) (𝓝[>] 0) (𝓝 |s.e|) := by
  have h := ((small_id.mul_const (s.δ^2)).add_const (s.e^2)).sqrt
  rw [zero_mul,zero_add,sqrt_sq_eq_abs] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with ε he
  rw [bcoef,← sqrt_mul he.le,mul_add,mul_div_cancel₀ _ he.ne']

lemma small_b : Tendsto (fun ε => ε*s.bcoef ε) (𝓝[>] 0) (𝓝 0) := by
  have h := small_sqrt.mul s.scaled_b
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with ε he
  rw [← mul_assoc,mul_self_sqrt he.le]

lemma scaled_a_sq : Tendsto (fun ε => ε*(s.acoef ε)^2) (𝓝[>] 0) (𝓝 (s.q^2)) := by
  have h := ((small_id.mul_const (s.τ^2-2*s.δ)).add (s.small_b.const_mul 2)).add_const (s.q^2)
  simp only [zero_mul,mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with ε he
  rw [s.a_sq he]
  linarith [mul_div_cancel₀ (s.q^2) he.ne']

lemma scaled_a : Tendsto (fun ε => √ε*s.acoef ε) (𝓝[>] 0) (𝓝 |s.q|) := by
  have h := s.scaled_a_sq.sqrt
  rw [sqrt_sq_eq_abs] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with ε he
  rw [sqrt_mul he.le,sqrt_sq (show 0 ≤ s.acoef ε from sqrt_nonneg _)]

lemma scaled_disc : Tendsto (fun ε => ε*s.disc ε) (𝓝[>] 0) (𝓝 (s.q^2)) := by
  have h := s.scaled_a_sq.sub (s.small_b.const_mul 4)
  simp only [mul_zero,sub_zero] at h
  exact h.congr' (Eventually.of_forall fun ε => by unfold disc; ring)

lemma scaled_fast : Tendsto (fun ε => √ε*s.fast ε) (𝓝[>] 0) (𝓝 |s.q|) := by
  have h := (s.scaled_a.add s.scaled_disc.sqrt).div_const 2
  rw [sqrt_sq_eq_abs,add_self_div_two] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with ε he
  rw [fast,sqrt_mul he.le,mul_div_assoc',mul_add]

lemma slow_lim (hq : s.q ≠ 0) : Tendsto s.slow (𝓝[>] 0) (𝓝 |s.e/s.q|) := by
  rw [abs_div]
  refine (s.scaled_b.div s.scaled_fast (abs_pos.mpr hq).ne').congr' ?_
  filter_upwards [small_pos] with ε he
  rw [slow,Pi.div_apply,mul_div_mul_left _ _ (sqrt_pos.mpr he).ne']

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

lemma nonzero_q_limit (hs : s.D ≠ 0) (hq : s.q ≠ 0)
    {R : ℝ → Path} (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.optimal ε (R ε))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => ((R ε).x t,(R ε).y t)) (𝓝[>] 0) (𝓝 (s.limitState t)) := by
  simp only [limitState,if_neg ht.ne',if_neg hq]
  by_cases hc : s.c = 0
  · simp only [if_pos hc]
    have hm : Tendsto s.speed (𝓝[>] 0) atTop :=
      tendsto_sqrt_atTop.comp
        ((tendsto_const_nhds (x := s.d^2)).add_atTop (large_div (sq_pos_of_ne_zero hq)))
    have h := s.real_limit hR ht (l := fun _ => -s.a) tendsto_const_nhds hm
      (small_pos.mono fun _ he => s.hidden_motion hs hc he)
    simpa only [fade,neg_mul,z₀,Z,e,f] using h
  · simp only [if_neg hc]
    have hm := large_of_scale (abs_pos.mpr hq) s.scaled_fast
    have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ s.disc ε := by
      filter_upwards [small_pos,s.scaled_disc.eventually_const_lt
        (sq_pos_of_ne_zero hq)] with ε he h
      exact (pos_of_mul_pos_right h he.le).le
    have h := s.real_limit hR ht (s.slow_lim hq) hm
      ((small_pos.and hd).mono fun _ he => s.real_rep hs hc he.1 he.2)
    simpa only [fade,neg_mul,z₀,Z,e,f] using h

lemma damp_sq (hq : s.q = 0) {ε : ℝ} (he : 0 < ε) :
    (s.damp ε)^2 = s.bcoef ε/2 + (s.τ^2-2*s.δ)/4 := by
  rw [damp,div_pow,s.a_sq he,hq]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div]
  ring

lemma diverge (hs : s.D ≠ 0) (hq : s.q = 0) :
    Tendsto s.damp (𝓝[>] 0) atTop ∧ Tendsto s.freq (𝓝[>] 0) atTop ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.disc ε < 0 := by
  have hβ := large_of_scale (abs_pos.mpr (s.e_ne hs hq)) s.scaled_b
  have hh := hβ.atTop_mul_const (show (0:ℝ) < 1/2 by norm_num)
  have hd : Tendsto (fun ε => (s.damp ε)^2) (𝓝[>] 0) atTop := by
    refine (hh.atTop_add (tendsto_const_nhds (x := (s.τ^2-2*s.δ)/4))).congr' ?_
    filter_upwards [small_pos] with ε he
    rw [s.damp_sq hq he]
    ring
  have hf : Tendsto (fun ε => s.bcoef ε-(s.damp ε)^2) (𝓝[>] 0) atTop := by
    refine (hh.atTop_add (tendsto_const_nhds (x := -((s.τ^2-2*s.δ)/4)))).congr' ?_
    filter_upwards [small_pos] with ε he
    rw [s.damp_sq hq he]
    ring
  refine ⟨(tendsto_sqrt_atTop.comp hd).congr' ?_,tendsto_sqrt_atTop.comp hf,?_⟩
  · filter_upwards [small_pos] with ε he
    exact sqrt_sq (half_pos (s.a_pos hs he)).le
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with ε h
    unfold damp at h
    unfold disc
    linarith

lemma freq_sq {ε : ℝ} (hd : s.disc ε < 0) :
    (s.damp ε)^2+(s.freq ε)^2 = s.bcoef ε := by
  have h : 0 < s.bcoef ε-(s.damp ε)^2 := by
    unfold disc at hd
    unfold damp
    linarith
  rw [freq,sq_sqrt h.le,add_sub_cancel]

end System

end

end OMA.S_mo_123415

namespace OMA.S_mo_123415

open Real Function Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace System

variable (s : System)

/-- At each *fixed* positive time, exponential damping beats the
polynomial factors in both state components. -/
lemma zero_q_limit (hs : s.D ≠ 0) (hq : s.q = 0)
    {R : ℝ → Path} (hR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s.optimal ε (R ε))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => ((R ε).x t,(R ε).y t)) (𝓝[>] 0) (𝓝 (s.limitState t)) := by
  have hc : s.c ≠ 0 := fun h => s.q_ne hs h hq
  obtain ⟨hr,hf,hd⟩ := s.diverge hs hq
  have hrep : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      s.Represents ε (s.oscZ (s.damp ε) (s.freq ε)) (s.oscW (s.damp ε) (s.freq ε)) :=
    (small_pos.and hd).mono fun _ h => s.osc_rep hs hc h.1 h.2
  have h0 := fast_fades hr ht
  have hp (n : ℕ) : Tendsto (fun ε => (s.damp ε)^n*fade (s.damp ε) t) (𝓝[>] 0) (𝓝 0) := by
    refine ((poly_fade ht n).comp hr).congr' (Eventually.of_forall fun ε => ?_)
    simp only [comp_apply,fade,mul_comm t]
  have h1 : Tendsto (fun ε => s.damp ε*fade (s.damp ε) t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pow_one] using hp 1
  have h2 : Tendsto
      (fun ε => ((s.damp ε)^2+(s.freq ε)^2)*fade (s.damp ε) t) (𝓝[>] 0) (𝓝 0) := by
    have h := ((hp 2).const_mul 2).sub (h0.const_mul ((s.τ^2-2*s.δ)/2))
    simp only [mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hd,small_pos] with ε he he'
    rw [s.freq_sq he,s.damp_sq hq he']
    ring
  have hcos := small_times_trig (v := fun ε => cos (s.freq ε*t)) h0
    (fun _ => abs_cos_le_one _)
  have hsin (u : ℝ → ℝ) (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) :=
    small_times_trig (v := fun ε => sin (s.freq ε*t)) (hu.div_atTop hf)
      (fun _ => abs_sin_le_one _)
  have hz : Tendsto (fun ε => s.oscZ (s.damp ε) (s.freq ε) t) (𝓝[>] 0) (𝓝 0) := by
    have ha := (h0.const_mul s.w₀).add (h1.const_mul s.z₀)
    simp only [mul_zero,add_zero] at ha
    have h := (hcos.const_mul s.z₀).add (hsin _ ha)
    simp only [mul_zero,add_zero] at h
    exact h.congr' (Eventually.of_forall fun ε => by unfold oscZ; ring)
  have hw : Tendsto (fun ε => s.oscW (s.damp ε) (s.freq ε) t) (𝓝[>] 0) (𝓝 0) := by
    have ha := (h1.const_mul s.w₀).add (h2.const_mul s.z₀)
    simp only [mul_zero,add_zero] at ha
    have h := (hcos.const_mul s.w₀).sub (hsin _ ha)
    simp only [mul_zero,sub_zero] at h
    exact h.congr' (Eventually.of_forall fun ε => by unfold oscW; ring)
  have h := s.state_limit hR ht (z := fun ε => s.oscZ (s.damp ε) (s.freq ε))
    (w := fun ε => s.oscW (s.damp ε) (s.freq ε)) hrep hz hw
  simpa only [limitState,if_neg ht.ne',if_pos hq,mul_zero,add_zero] using h

end System

end

end OMA.S_mo_123415

open OMA.S_mo_123415 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_123415.main := by
  intro s hs
  refine ⟨s.optimizer hs,?_⟩
  intro R hR t ht
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [System.limitState,if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR] with ε he
    exact Prod.ext he.1.1.symm he.1.2.1.symm
  by_cases hq : s.q = 0
  · exact s.zero_q_limit hs hq hR h
  exact s.nonzero_q_limit hs hq hR h

