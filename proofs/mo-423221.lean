import OMAStatements.S_mo_423221
import Mathlib

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

noncomputable def Kc (d : ℕ) (t : ℝ) : ℝ := exp (-(d:ℝ)/2 * log (4*π*t))

lemma kernel_eq (b : E d → E d) (t : ℝ) (x u : E d) :
    kernel b t x u = Kc d t * exp (-‖x - u + t • b u‖^2/(4*t)) := by
  unfold kernel Kc; rw [← exp_add]; congr 1; ring

lemma Kc_pos (t : ℝ) : 0 < Kc d t := exp_pos _

lemma Kc_anti {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) : Kc d t ≤ Kc d a := by
  unfold Kc; apply exp_le_exp.mpr
  have : log (4*π*a) ≤ log (4*π*t) := log_le_log (by positivity) (by nlinarith [pi_pos])
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

noncomputable def Phi (a : ℝ) (z : E d) : ℝ := exp (-a * ‖z‖^2) * (1 + ‖z‖^2)^2

lemma Phi_nonneg (a : ℝ) (z : E d) : 0 ≤ Phi a z := by unfold Phi; positivity

lemma gauss_int {a : ℝ} (ha : 0 < a) : Integrable (fun z : E d => exp (-a * ‖z‖^2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  exact (rpow_pos_of_pos (by positivity) _).ne'

lemma one_add_sq_le_exp {w : ℝ} (hw : 0 ≤ w) : (1 + w)^2 ≤ 2 * exp w := by
  have := quadratic_le_exp_of_nonneg hw
  nlinarith

lemma Phi_le {a : ℝ} (ha : 0 < a) (z : E d) :
    Phi a z ≤ 2*(1+2/a)^2 * exp (-(a/2) * ‖z‖^2) := by
  unfold Phi
  set y := ‖z‖^2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : 1 + y ≤ (1 + 2/a) * (1 + a/2*y) := by
    have : (1 + 2/a) * (1 + a/2*y) = 1 + y + 2/a + a/2*y := by field_simp; ring
    rw [this]; have : 0 ≤ 2/a := by positivity
    nlinarith [mul_nonneg ha.le hy0]
  have h2 : (1 + y)^2 ≤ (1+2/a)^2 * (2 * exp (a/2*y)) := by
    have h3 := one_add_sq_le_exp (w := a/2*y) (by positivity)
    calc (1+y)^2 ≤ ((1 + 2/a) * (1 + a/2*y))^2 := by gcongr
      _ = (1+2/a)^2 * (1 + a/2*y)^2 := by ring
      _ ≤ (1+2/a)^2 * (2 * exp (a/2*y)) := by gcongr
  have he : exp (-a*y) * exp (a/2*y) = exp (-(a/2)*y) := by rw [← exp_add]; congr 1; ring
  calc exp (-a*y) * (1+y)^2 ≤ exp (-a*y) * ((1+2/a)^2 * (2 * exp (a/2*y))) := by gcongr
    _ = 2*(1+2/a)^2 * (exp (-a*y) * exp (a/2*y)) := by ring
    _ = 2*(1+2/a)^2 * exp (-(a/2)*y) := by rw [he]

lemma Phi_cont (a : ℝ) : Continuous (Phi (d := d) a) := by
  unfold Phi; fun_prop

lemma Phi_int {a : ℝ} (ha : 0 < a) : Integrable (Phi (d := d) a) := by
  refine ((gauss_int (d := d) (a := a/2) (by positivity)).const_mul (2*(1+2/a)^2)).mono'
    (Phi_cont a).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Phi_nonneg a z)]
  exact Phi_le ha z

lemma Phi_int_sub {a : ℝ} (ha : 0 < a) (c : E d) : Integrable (fun x => Phi a (x - c)) :=
  (Phi_int ha).comp_sub_right c

lemma Phi_integral_sub (a : ℝ) (c : E d) : ∫ x, Phi a (x - c) = ∫ z, Phi (d := d) a z :=
  integral_sub_right_eq_self (fun z => Phi a z) c

/-- integrability on a product from a Gaussian bound in the first variable -/
lemma prod_gauss {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : E d × α → ℝ} (hf : Measurable f) {a : ℝ} (ha : 0 < a)
    {A : α → ℝ} (hA : Integrable A ν) (c : α → E d)
    (hb : ∀ᵐ y ∂ν, ∀ x, ‖f (x, y)‖ ≤ A y * Phi a (x - c y)) :
    Integrable f (volume.prod ν) := by
  rw [integrable_prod_iff' hf.aestronglyMeasurable]
  constructor
  · filter_upwards [hb] with y hy
    exact ((Phi_int_sub ha (c y)).const_mul (A y)).mono'
      (hf.comp measurable_prodMk_right).aestronglyMeasurable (Filter.Eventually.of_forall hy)
  · refine (hA.mul_const (∫ z, Phi (d := d) a z)).mono'
      (hf.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable ?_
    filter_upwards [hb] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc ∫ x, ‖f (x, y)‖ ≤ ∫ x, A y * Phi a (x - c y) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
            ((Phi_int_sub ha (c y)).const_mul (A y)) (Filter.Eventually.of_forall hy)
      _ = A y * ∫ z, Phi (d := d) a z := by rw [integral_const_mul, Phi_integral_sub]

lemma integral_norm_le_gauss {f : E d → ℝ} {a : ℝ} (ha : 0 < a) {A : ℝ} {c : E d}
    (hb : ∀ x, ‖f x‖ ≤ A * Phi a (x - c)) :
    ∫ x, ‖f x‖ ≤ A * ∫ z, Phi (d := d) a z := by
  calc ∫ x, ‖f x‖ ≤ ∫ x, A * Phi a (x - c) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
            ((Phi_int_sub ha c).const_mul A) (Filter.Eventually.of_forall hb)
      _ = A * ∫ z, Phi (d := d) a z := by rw [integral_const_mul, Phi_integral_sub]

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

lemma mul_exp_neg_le {y : ℝ} (_hy : 0 ≤ y) : y * exp (-y) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos y)]
  linarith [add_one_le_exp y]

lemma sq_mul_gauss_le {s : ℝ} (hs : 0 < s) (r : ℝ) : r^2 * exp (-r^2/(4*s)) ≤ 4*s := by
  have h := mul_exp_neg_le (y := r^2/(4*s)) (by positivity)
  have e : r^2 * exp (-r^2/(4*s)) = 4*s*((r^2/(4*s)) * exp (-(r^2/(4*s)))) := by
    rw [neg_div]; field_simp
  rw [e]; nlinarith

lemma le_one_add_sq (r : ℝ) : r ≤ 1 + r^2 := by nlinarith [sq_nonneg (r - 1/2)]

lemma hasDerivAt_kernel (b : E d → E d) (x u : E d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => kernel b s x u) (speed b s x u) s := by
  have h1 : HasDerivAt (fun s : ℝ => x - u + s • b u) (b u) s := by
    simpa using ((hasDerivAt_id s).smul_const (b u)).const_add (x - u)
  have h2 := h1.norm_sq
  have h3 : HasDerivAt (fun s : ℝ => log (4*π*s)) (1/s) s := by
    have := ((hasDerivAt_id' s).const_mul (4*π)).log (by positivity)
    convert this using 1; field_simp
  have h4 : HasDerivAt (fun s : ℝ => 4*s) 4 s := by simpa using (hasDerivAt_id s).const_mul 4
  have h6 : HasDerivAt (fun s => -(d:ℝ)/2 * log (4*π*s) - ‖x - u + s • b u‖^2/(4*s))
      (-(d:ℝ)/2 * (1/s) - (2 * ⟪x - u + s • b u, b u⟫ * (4*s) - ‖x - u + s • b u‖^2 * 4)
        / (4*s)^2) s :=
    (h3.const_mul (-(d:ℝ)/2)).sub (h2.div h4 (by positivity))
  have h7 := h6.exp
  have e : speed b s x u = exp (-(d:ℝ)/2 * log (4*π*s) - ‖x - u + s • b u‖^2/(4*s)) *
      (-(d:ℝ)/2 * (1/s) - (2 * ⟪x - u + s • b u, b u⟫ * (4*s) - ‖x - u + s • b u‖^2 * 4)
        / (4*s)^2) := by
    simp only [speed, kernel]; field_simp; ring
  rw [e]; exact h7

lemma meas_kernel3 {b : E d → E d} (hb : Measurable b) :
    Measurable (fun q : (ℝ × E d) × E d => kernel b q.1.1 q.1.2 q.2) := by
  unfold kernel; fun_prop

lemma meas_speed3 {b : E d → E d} (hb : Measurable b) :
    Measurable (fun q : (ℝ × E d) × E d => speed b q.1.1 q.1.2 q.2) := by
  simp only [speed, kernel]; fun_prop

lemma meas_kernel_u {b : E d → E d} (hb : Measurable b) (t : ℝ) (x : E d) :
    Measurable (fun u => kernel b t x u) :=
  (meas_kernel3 hb).comp ((measurable_const (a := (t, x))).prodMk measurable_id)

lemma meas_speed_u {b : E d → E d} (hb : Measurable b) (t : ℝ) (x : E d) :
    Measurable (fun u => speed b t x u) :=
  (meas_speed3 hb).comp ((measurable_const (a := (t, x))).prodMk measurable_id)

lemma kernel_pos (b : E d → E d) (t : ℝ) (x u : E d) : 0 < kernel b t x u := exp_pos _

lemma kernel_le {b : E d → E d} {a s T : ℝ} (ha : 0 < a) (has : a ≤ s) (hsT : s ≤ T)
    (x u : E d) : kernel b s x u ≤ Kc d a * exp (-‖x - u + s • b u‖^2/(4*T)) := by
  rw [kernel_eq]
  apply mul_le_mul (Kc_anti ha has) _ (exp_pos _).le (Kc_pos _).le
  apply exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

lemma kernel_le_Kc (b : E d → E d) {s : ℝ} (hs : 0 < s) (x u : E d) :
    kernel b s x u ≤ Kc d s := by
  calc kernel b s x u ≤ Kc d s * exp (-‖x - u + s • b u‖^2/(4*s)) :=
        kernel_le hs le_rfl le_rfl x u
    _ ≤ Kc d s * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Kc_pos _).le
        apply exp_le_one_iff.mpr
        have : 0 ≤ ‖x - u + s • b u‖^2/(4*s) := by positivity
        rw [neg_div]; linarith
    _ = Kc d s := mul_one _

lemma speed_abs_le (b : E d → E d) {s : ℝ} (hs : 0 < s) (x u : E d) :
    |speed b s x u| ≤ kernel b s x u * ((d:ℝ)/(2*s) + ‖x - u + s • b u‖*‖b u‖/(2*s)
      + ‖x - u + s • b u‖^2/(4*s^2)) := by
  simp only [speed]
  rw [abs_mul, abs_of_pos (kernel_pos b s x u)]
  apply mul_le_mul_of_nonneg_left _ (kernel_pos b s x u).le
  set z := x - u + s • b u
  have h1 : |⟪z, b u⟫| ≤ ‖z‖ * ‖b u‖ := abs_real_inner_le_norm _ _
  have h2 : |-(d:ℝ)/(2*s) - ⟪z, b u⟫/(2*s) + ‖z‖^2/(4*s^2)|
      ≤ |-(d:ℝ)/(2*s)| + |⟪z, b u⟫/(2*s)| + |‖z‖^2/(4*s^2)| := by
    calc _ ≤ |-(d:ℝ)/(2*s) - ⟪z, b u⟫/(2*s)| + |‖z‖^2/(4*s^2)| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_sub _ _
  have e1 : |-(d:ℝ)/(2*s)| = (d:ℝ)/(2*s) := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have e2 : |⟪z, b u⟫/(2*s)| ≤ ‖z‖*‖b u‖/(2*s) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*s)]; gcongr
  have e3 : |‖z‖^2/(4*s^2)| = ‖z‖^2/(4*s^2) := abs_of_nonneg (by positivity)
  linarith

/-- uniform bound for s in [t/2, 2t] -/
lemma speed_unif {b : E d → E d} {t s : ℝ} (ht : 0 < t) (hs1 : t/2 ≤ s) (_hs2 : s ≤ 2*t)
    (x u : E d) :
    |speed b s x u| ≤ Kc d (t/2) * (((d:ℝ)+2)/t + (1/t+2)*‖b u‖) := by
  have hs : 0 < s := by linarith
  set z := x - u + s • b u with hz
  set E := exp (-‖z‖^2/(4*s)) with hE
  have hk : kernel b s x u ≤ Kc d (t/2) * E := kernel_le (by positivity) hs1 le_rfl x u
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by
    apply exp_le_one_iff.mpr
    have : 0 ≤ ‖z‖^2/(4*s) := by positivity
    rw [neg_div]; linarith
  have hE2 : ‖z‖^2 * E ≤ 4*s := sq_mul_gauss_le hs ‖z‖
  have hE3 : ‖z‖ * E ≤ 1 + 4*s := by
    have := le_one_add_sq ‖z‖
    nlinarith
  have hK : 0 < Kc d (t/2) := Kc_pos _
  have hb0 : 0 ≤ ‖b u‖ := norm_nonneg _
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hQ : 0 ≤ (d:ℝ)/(2*s) + ‖z‖*‖b u‖/(2*s) + ‖z‖^2/(4*s^2) := by positivity
  calc |speed b s x u| ≤ kernel b s x u * ((d:ℝ)/(2*s) + ‖z‖*‖b u‖/(2*s)
          + ‖z‖^2/(4*s^2)) := speed_abs_le b hs x u
    _ ≤ Kc d (t/2) * E * ((d:ℝ)/(2*s) + ‖z‖*‖b u‖/(2*s) + ‖z‖^2/(4*s^2)) := by gcongr
    _ = Kc d (t/2) * ((d:ℝ)/(2*s) * E + ‖b u‖/(2*s) * (‖z‖ * E) + (‖z‖^2 * E)/(4*s^2)) := by
        ring
    _ ≤ Kc d (t/2) * ((d:ℝ)/(2*s) * 1 + ‖b u‖/(2*s) * (1 + 4*s) + (4*s)/(4*s^2)) := by
        gcongr
    _ ≤ Kc d (t/2) * (((d:ℝ)+2)/t + (1/t+2)*‖b u‖) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        have i1 : 1/s ≤ 2/t := by rw [div_le_div_iff₀ hs ht]; linarith
        have e1 : (d:ℝ)/(2*s) * 1 = (d/2) * (1/s) := by field_simp
        have e2 : ‖b u‖/(2*s) * (1 + 4*s) = ‖b u‖ * (1/2 * (1/s)) + 2*‖b u‖ := by
          field_simp; ring
        have e3 : (4*s)/(4*s^2) = 1/s := by field_simp
        have e4 : ((d:ℝ)+2)/t + (1/t+2)*‖b u‖ = (d/2) * (2/t) + 2/t + ‖b u‖ * (1/2*(2/t))
          + 2*‖b u‖ := by field_simp; ring
        rw [e1, e2, e3, e4]
        have := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ d/2)
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i1 (by norm_num : (0:ℝ) ≤ 1/2)) hb0
        linarith

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

section PW
variable {P : Measure (E d)} [IsProbabilityMeasure P] {b : E d → E d}

lemma kernel_int (hb : Measurable b) {t : ℝ} (ht : 0 < t) (x : E d) :
    Integrable (fun u => kernel b t x u) P :=
  Integrable.of_bound (meas_kernel_u hb t x).aestronglyMeasurable (Kc d t)
    (Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_of_nonneg (kernel_pos b t x u).le]; exact kernel_le_Kc b ht x u))

lemma rho_pos (hb : Measurable b) {t : ℝ} (ht : 0 < t) (x : E d) : 0 < rho P b t x := by
  unfold rho; exact integral_exp_pos (kernel_int hb ht x)

lemma dspeed_hasDerivAt (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) {t : ℝ}
    (ht : 0 < t) (x : E d) :
    Integrable (speed b t x) P ∧ HasDerivAt (fun s => rho P b s x) (∫ u, speed b t x u ∂P) t := by
  have hs : Set.Icc (t/2) (2*t) ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun u => Kc d (t/2) * (((d:ℝ)+2)/t + (1/t+2)*‖b u‖)) hs
    (Filter.Eventually.of_forall (fun s => (meas_kernel_u hb s x).aestronglyMeasurable))
    (kernel_int hb ht x) (meas_speed_u hb t x).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u s hs => by
      rw [Real.norm_eq_abs]; exact speed_unif ht hs.1 hs.2 x u))
    (((integrable_const _).add (hb1.const_mul _)).const_mul _)
    (Filter.Eventually.of_forall (fun u s hs => hasDerivAt_kernel b x u (by linarith [hs.1])))

theorem pointwise (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) (V : E d → ℝ)
    {t : ℝ} (ht : 0 < t) (x : E d) :
    0 < rho P b t x ∧ Integrable (speed b t x) P ∧
      HasDerivAt (fun s => rho P b s x) (∫ u, speed b t x u ∂P) t ∧
      HasDerivAt (fun s => integrand P b V s x) (rate P b V t x) t := by
  obtain ⟨hi, hd⟩ := dspeed_hasDerivAt hb hb1 ht x
  have hp := rho_pos (P := P) hb ht x
  refine ⟨hp, hi, hd, ?_⟩
  have h2 := hd.mul ((hd.log hp.ne').add_const (V x))
  have e : rate P b V t x = (∫ u, speed b t x u ∂P) * (log (rho P b t x) + V x)
      + rho P b t x * ((∫ u, speed b t x u ∂P) / rho P b t x) := by
    unfold rate; field_simp; ring
  rw [e]; exact h2

lemma speed_contAt_r (b : E d → E d) (x u : E d) {r0 : ℝ} (hr0 : 0 < r0) :
    ContinuousAt (fun r => speed b r x u) r0 := by
  have hk := (hasDerivAt_kernel b x u hr0).continuousAt
  simp only [speed]
  apply hk.mul
  fun_prop (disch := simp [hr0.ne'])

lemma dspeed_cont (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) {r0 : ℝ}
    (hr0 : 0 < r0) (x : E d) : ContinuousAt (fun r => ∫ u, speed b r x u ∂P) r0 := by
  have hs : Set.Icc (r0/2) (2*r0) ∈ nhds r0 := Icc_mem_nhds (by linarith) (by linarith)
  exact continuousAt_of_dominated
    (bound := fun u => Kc d (r0/2) * (((d:ℝ)+2)/r0 + (1/r0+2)*‖b u‖))
    (Filter.Eventually.of_forall (fun r => (meas_speed_u hb r x).aestronglyMeasurable))
    (Filter.eventually_of_mem hs (fun r hr => Filter.Eventually.of_forall (fun u => by
      show ‖speed b r x u‖ ≤ _
      rw [Real.norm_eq_abs]; exact speed_unif hr0 hr.1 hr.2 x u)))
    (((integrable_const _).add (hb1.const_mul _)).const_mul _)
    (Filter.Eventually.of_forall (fun u => speed_contAt_r b x u hr0))

lemma rho_contAt (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) {r0 : ℝ}
    (hr0 : 0 < r0) (x : E d) : ContinuousAt (fun r => rho P b r x) r0 :=
  (dspeed_hasDerivAt hb hb1 hr0 x).2.continuousAt

lemma rate_contAt (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) (V : E d → ℝ)
    {r0 : ℝ} (hr0 : 0 < r0) (x : E d) : ContinuousAt (fun r => rate P b V r x) r0 := by
  unfold rate
  exact (dspeed_cont hb hb1 hr0 x).mul ((continuousAt_const.add
    ((rho_contAt hb hb1 hr0 x).log (rho_pos hb hr0 x).ne')).add continuousAt_const)

lemma meas_rho2 (hb : Measurable b) : Measurable (fun p : ℝ × E d => rho P b p.1 p.2) :=
  ((meas_kernel3 hb).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma meas_dspeed2 (hb : Measurable b) :
    Measurable (fun p : ℝ × E d => ∫ u, speed b p.1 p.2 u ∂P) :=
  ((meas_speed3 hb).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma meas_rho_x (hb : Measurable b) (t : ℝ) : Measurable (fun x => rho P b t x) :=
  (meas_rho2 hb).comp ((measurable_const (a := t)).prodMk measurable_id)

lemma meas_rate2 (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) :
    Measurable (fun p : ℝ × E d => rate P b V p.1 p.2) := by
  unfold rate
  exact (meas_dspeed2 hb).mul ((measurable_const.add (meas_rho2 hb).log).add (hV.comp measurable_snd))

lemma meas_integrand_x (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) (t : ℝ) :
    Measurable (fun x => integrand P b V t x) := by
  unfold integrand
  exact (meas_rho_x hb t).mul ((meas_rho_x hb t).log.add hV)

lemma meas_rate_x (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) (t : ℝ) :
    Measurable (fun x => rate P b V t x) :=
  (meas_rate2 hb hV).comp ((measurable_const (a := t)).prodMk measurable_id)

end PW

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

lemma jensen_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hef : Integrable (fun u => exp (f u)) μ) :
    exp (∫ u, f u ∂μ) ≤ ∫ u, exp (f u) ∂μ := by
  set m := ∫ u, f u ∂μ with hm
  have hi : Integrable (fun u => exp m * (1 + (f u - m))) μ :=
    ((integrable_const _).add (hf.sub (integrable_const _))).const_mul _
  have h : ∀ u, exp m * (1 + (f u - m)) ≤ exp (f u) := by
    intro u
    have h1 := add_one_le_exp (f u - m)
    calc exp m * (1 + (f u - m)) ≤ exp m * exp (f u - m) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (exp_pos m).le
      _ = exp (f u) := by rw [← exp_add]; ring_nf
  have h1 : Integrable (fun u => f u - m) μ := hf.sub (integrable_const m)
  have e : ∫ u, (1 + (f u - m)) ∂μ = 1 := by
    rw [integral_add (integrable_const (1:ℝ)) h1, integral_sub hf (integrable_const m)]
    simp [← hm]
  calc exp m = ∫ u, exp m * (1 + (f u - m)) ∂μ := by
        rw [integral_const_mul, e, mul_one]
    _ ≤ ∫ u, exp (f u) ∂μ := integral_mono hi hef h

lemma sq_norm_add_le (a c : E d) : ‖a + c‖^2 ≤ 2*‖a‖^2 + 2*‖c‖^2 := by
  have h := norm_add_le a c
  have h0 := norm_nonneg (a + c)
  nlinarith [sq_nonneg (‖a‖ - ‖c‖), norm_nonneg a, norm_nonneg c]

lemma sq_norm_sub_le (a c : E d) : ‖a - c‖^2 ≤ 2*‖a‖^2 + 2*‖c‖^2 := by
  rw [sub_eq_add_neg]; simpa using sq_norm_add_le a (-c)

lemma sq_norm_smul (t : ℝ) (v : E d) : ‖t • v‖^2 = t^2 * ‖v‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma sq3 (x u v : E d) (r : ℝ) :
    ‖x - u + r • v‖^2 ≤ 3*‖x‖^2 + 3*‖u‖^2 + 3*r^2*‖v‖^2 := by
  have h : ‖x - u + r • v‖ ≤ ‖x‖ + ‖u‖ + ‖r • v‖ := by
    calc ‖x - u + r • v‖ ≤ ‖x - u‖ + ‖r • v‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖u‖ + ‖r • v‖ := by gcongr; exact norm_sub_le _ _
  have h0 := norm_nonneg (x - u + r • v)
  have e := sq_norm_smul r v
  nlinarith [sq_nonneg (‖x‖ - ‖u‖), sq_nonneg (‖x‖ - ‖r • v‖), sq_nonneg (‖u‖ - ‖r • v‖),
    norm_nonneg x, norm_nonneg u, norm_nonneg (r • v)]

lemma center_eq (x u v : E d) (r : ℝ) : x - (u - r • v) = x - u + r • v := by abel

lemma poly_x_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x c : E d) :
    α + β * ‖x‖^2 ≤ (α + 2*β + 2*β*‖c‖^2) * (1 + ‖x - c‖^2) := by
  have h : ‖x‖^2 ≤ 2*‖x - c‖^2 + 2*‖c‖^2 := by
    have := sq_norm_add_le (x - c) c; simpa using this
  have h0 : 0 ≤ ‖x - c‖^2 := by positivity
  have h1 : 0 ≤ ‖c‖^2 := by positivity
  nlinarith [mul_nonneg hβ h0, mul_nonneg (mul_nonneg hβ h1) h0, mul_nonneg hα h0]

lemma sq_center_le (u v : E d) {r a2 : ℝ} (hr : 0 ≤ r) (h2 : r ≤ a2) :
    ‖u - r • v‖^2 ≤ 2*‖u‖^2 + 2*a2^2*‖v‖^2 := by
  have h := sq_norm_sub_le u (r • v)
  rw [sq_norm_smul] at h
  have : r^2 ≤ a2^2 := by nlinarith
  nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)]

/-- the x-polynomial bound in terms of u and b u -/
lemma poly_x_le2 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x u v : E d) {r a2 : ℝ} (hr : 0 ≤ r)
    (h2 : r ≤ a2) :
    α + β * ‖x‖^2 ≤ (α + 6*β + 4*β*a2^2) * (1 + ‖u‖^2 + ‖v‖^2)
      * (1 + ‖x - (u - r • v)‖^2) := by
  have h1 := poly_x_le hα hβ x (u - r • v)
  have h3 := sq_center_le u v hr h2
  have hz : 0 ≤ 1 + ‖x - (u - r • v)‖^2 := by positivity
  have h4 : α + 2*β + 2*β*‖u - r • v‖^2 ≤ (α + 6*β + 4*β*a2^2) * (1 + ‖u‖^2 + ‖v‖^2) := by
    have hu : 0 ≤ ‖u‖^2 := by positivity
    have hv : 0 ≤ ‖v‖^2 := by positivity
    have ha2 : 0 ≤ a2^2 := by positivity
    nlinarith [mul_nonneg hβ hu, mul_nonneg hβ hv, mul_nonneg (mul_nonneg hβ ha2) hv,
      mul_nonneg (mul_nonneg hβ ha2) hu, mul_nonneg hα hu, mul_nonneg hα hv,
      mul_nonneg hβ ha2]
  calc α + β * ‖x‖^2 ≤ (α + 2*β + 2*β*‖u - r • v‖^2) * (1 + ‖x - (u - r • v)‖^2) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hz

lemma one_add_le_sq {y : ℝ} (hy : 0 ≤ y) : 1 + y ≤ (1 + y)^2 := by nlinarith

lemma kernel_le_phi (b : E d → E d) {a1 r a2 : ℝ} (ha1 : 0 < a1) (h1 : a1 ≤ r) (h2 : r ≤ a2)
    (x u : E d) :
    kernel b r x u ≤ Kc d a1 * exp (-(1/(4*a2)) * ‖x - (u - r • b u)‖^2) := by
  rw [center_eq]
  have := kernel_le (b := b) ha1 h1 h2 x u
  convert this using 3; ring

/-- BOUNDK -/
lemma kernel_poly_le (b : E d → E d) {a1 r a2 α β : ℝ} (ha1 : 0 < a1) (h1 : a1 ≤ r) (h2 : r ≤ a2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (x u : E d) :
    kernel b r x u * (α + β * ‖x‖^2) ≤ (Kc d a1 * (α + 6*β + 4*β*a2^2))
      * (1 + ‖u‖^2 + ‖b u‖^2) * Phi (1/(4*a2)) (x - (u - r • b u)) := by
  have hr : 0 ≤ r := by linarith
  have hk := kernel_le_phi b ha1 h1 h2 x u
  have hp := poly_x_le2 hα hβ x u (b u) hr h2
  set z := x - (u - r • b u)
  have hz := one_add_le_sq (sq_nonneg ‖z‖)
  have hK := (Kc_pos (d := d) a1).le
  have hE := (exp_pos (-(1/(4*a2)) * ‖z‖^2)).le
  have hc : 0 ≤ (α + 6*β + 4*β*a2^2) * (1 + ‖u‖^2 + ‖b u‖^2) := by positivity
  have hpos : 0 ≤ α + β * ‖x‖^2 := by positivity
  unfold Phi
  calc kernel b r x u * (α + β * ‖x‖^2)
      ≤ (Kc d a1 * exp (-(1/(4*a2)) * ‖z‖^2)) * ((α + 6*β + 4*β*a2^2) * (1 + ‖u‖^2 + ‖b u‖^2)
          * (1 + ‖z‖^2)) := mul_le_mul hk hp hpos (by positivity)
    _ ≤ (Kc d a1 * exp (-(1/(4*a2)) * ‖z‖^2)) * ((α + 6*β + 4*β*a2^2) * (1 + ‖u‖^2 + ‖b u‖^2)
          * (1 + ‖z‖^2)^2) := by gcongr
    _ = _ := by ring

/-- BOUND -/
lemma speed_poly_le (b : E d → E d) {a1 r a2 α β : ℝ} (ha1 : 0 < a1) (h1 : a1 ≤ r) (h2 : r ≤ a2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (x u : E d) :
    |speed b r x u| * (α + β * ‖x‖^2) ≤ (Kc d a1 * ((d:ℝ)/(2*a1) + 1/(2*a1) + 1/(4*a1^2))
      * (α + 6*β + 4*β*a2^2)) * weight b u * Phi (1/(4*a2)) (x - (u - r • b u)) := by
  have hr : 0 < r := by linarith
  have hs := speed_abs_le b hr x u
  rw [← center_eq] at hs
  set z := x - (u - r • b u)
  have hk := kernel_le_phi b ha1 h1 h2 x u
  have hp := poly_x_le2 hα hβ x u (b u) hr.le h2
  have hz := one_add_le_sq (sq_nonneg ‖z‖)
  have hK := (Kc_pos (d := d) a1).le
  have hE := (exp_pos (-(1/(4*a2)) * ‖z‖^2)).le
  have hpos : 0 ≤ α + β * ‖x‖^2 := by positivity
  set D := (d:ℝ)/(2*a1) + 1/(2*a1) + 1/(4*a1^2)
  have hQ : (d:ℝ)/(2*r) + ‖z‖*‖b u‖/(2*r) + ‖z‖^2/(4*r^2) ≤ D * (1 + ‖b u‖) * (1 + ‖z‖^2) := by
    have p1 : 1/(2*r) ≤ 1/(2*a1) := by gcongr
    have q1 : 1/(4*r^2) ≤ 1/(4*a1^2) := by gcongr
    have hz1 := le_one_add_sq ‖z‖
    have hb0 := norm_nonneg (b u)
    have hz0 := norm_nonneg z
    have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have e1 : (d:ℝ)/(2*r) = d * (1/(2*r)) := by ring
    have e2 : ‖z‖*‖b u‖/(2*r) = ‖z‖*‖b u‖ * (1/(2*r)) := by ring
    have e3 : ‖z‖^2/(4*r^2) = ‖z‖^2 * (1/(4*r^2)) := by ring
    have e4 : D * (1 + ‖b u‖) * (1 + ‖z‖^2) = (d * (1/(2*a1)) + 1/(2*a1) + 1/(4*a1^2))
        * (1 + ‖b u‖) * (1 + ‖z‖^2) := by simp only [D]; ring
    rw [e1, e2, e3, e4]
    have hp1 : 0 ≤ 1/(2*r) := by positivity
    have hq1 : 0 ≤ 1/(4*r^2) := by positivity
    have hza : ‖z‖ * ‖b u‖ ≤ (1 + ‖z‖^2) * ‖b u‖ := mul_le_mul_of_nonneg_right hz1 hb0
    have hzz : 0 ≤ ‖z‖^2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left p1 hd, mul_le_mul_of_nonneg_left p1 (mul_nonneg hz0 hb0),
      mul_le_mul_of_nonneg_left q1 hzz, mul_nonneg hd hzz, mul_nonneg hb0 hzz,
      mul_nonneg (mul_nonneg hd hzz) hb0, mul_nonneg hd hb0,
      mul_le_mul_of_nonneg_right hza (by positivity : (0:ℝ) ≤ 1/(2*a1)),
      mul_nonneg (by positivity : (0:ℝ) ≤ 1/(2*a1)) hzz,
      mul_nonneg (by positivity : (0:ℝ) ≤ 1/(4*a1^2)) hzz,
      mul_nonneg (by positivity : (0:ℝ) ≤ 1/(4*a1^2)) hb0,
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1/(4*a1^2)) hzz) hb0,
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1/(2*a1)) hzz) hb0,
      mul_nonneg (by positivity : (0:ℝ) ≤ 1/(2*a1)) hb0]
  have hD : 0 ≤ D := by positivity
  unfold Phi weight
  calc |speed b r x u| * (α + β * ‖x‖^2)
      ≤ (kernel b r x u * ((d:ℝ)/(2*r) + ‖z‖*‖b u‖/(2*r) + ‖z‖^2/(4*r^2)))
        * (α + β * ‖x‖^2) := mul_le_mul_of_nonneg_right hs hpos
    _ ≤ ((Kc d a1 * exp (-(1/(4*a2)) * ‖z‖^2)) * (D * (1 + ‖b u‖) * (1 + ‖z‖^2)))
        * ((α + 6*β + 4*β*a2^2) * (1 + ‖u‖^2 + ‖b u‖^2) * (1 + ‖z‖^2)) := by
        apply mul_le_mul _ hp hpos (by positivity)
        exact mul_le_mul hk hQ (by positivity) (by positivity)
    _ = _ := by ring

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

lemma meas_kernel2 {b : E d → E d} (hb : Measurable b) (t : ℝ) :
    Measurable (fun p : E d × E d => kernel b t p.1 p.2) :=
  (meas_kernel3 hb).comp (((measurable_const (a := t)).prodMk measurable_fst).prodMk measurable_snd)

lemma meas_speed2 {b : E d → E d} (hb : Measurable b) (t : ℝ) :
    Measurable (fun p : E d × E d => speed b t p.1 p.2) :=
  (meas_speed3 hb).comp (((measurable_const (a := t)).prodMk measurable_fst).prodMk measurable_snd)

noncomputable def LB (P : Measure (E d)) (b : E d → E d) (a1 a2 : ℝ) : ℝ :=
  |(d:ℝ)/2 * log (4*π*a1)| + |(d:ℝ)/2 * log (4*π*a2)|
    + (3*(∫ u, ‖u‖^2 ∂P) + 3*a2^2*(∫ u, ‖b u‖^2 ∂P))/(4*a1)

section B5
variable {P : Measure (E d)} [IsProbabilityMeasure P] {b : E d → E d}

omit [IsProbabilityMeasure P] in
lemma LB_nonneg {a1 : ℝ} (a2 : ℝ) (ha1 : 0 < a1) : 0 ≤ LB P b a1 a2 := by
  unfold LB
  have : 0 ≤ ∫ u, ‖u‖^2 ∂P := integral_nonneg (fun _ => by positivity)
  have : 0 ≤ ∫ u, ‖b u‖^2 ∂P := integral_nonneg (fun _ => by positivity)
  positivity

lemma log_rho_le (hb : Measurable b) {a1 r : ℝ} (ha1 : 0 < a1) (hr : a1 ≤ r) (x : E d) :
    log (rho P b r x) ≤ -(d:ℝ)/2 * log (4*π*a1) := by
  have hr0 : 0 < r := lt_of_lt_of_le ha1 hr
  have h1 : rho P b r x ≤ Kc d a1 := by
    unfold rho
    calc ∫ u, kernel b r x u ∂P ≤ ∫ u, Kc d r ∂P :=
          integral_mono (kernel_int hb hr0 x) (integrable_const _)
            (fun u => kernel_le_Kc b hr0 x u)
      _ = Kc d r := by simp
      _ ≤ Kc d a1 := Kc_anti ha1 hr
  calc log (rho P b r x) ≤ log (Kc d a1) := log_le_log (rho_pos hb hr0 x) h1
    _ = _ := by unfold Kc; rw [log_exp]

lemma log_rho_ge (hb : Measurable b) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {r : ℝ} (hr : 0 < r) (x : E d) :
    -(d:ℝ)/2 * log (4*π*r) - (3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*r^2*(∫ u, ‖b u‖^2 ∂P))/(4*r)
      ≤ log (rho P b r x) := by
  have hsqm : Measurable (fun u => ‖x - u + r • b u‖^2) := by fun_prop
  have hI : Integrable (fun u => 3*‖x‖^2 + 3*‖u‖^2 + 3*r^2*‖b u‖^2) P :=
    ((integrable_const _).add (hu2.const_mul 3)).add (hb2.const_mul (3*r^2))
  have hsq : Integrable (fun u => ‖x - u + r • b u‖^2) P := by
    refine hI.mono' hsqm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (by positivity)]
    exact sq3 x u (b u) r
  have hf : Integrable (fun u => -(d:ℝ)/2 * log (4*π*r) - ‖x - u + r • b u‖^2/(4*r)) P :=
    (integrable_const _).sub (hsq.div_const _)
  have hj := jensen_exp hf (kernel_int hb hr x)
  have hval : ∫ u, (-(d:ℝ)/2 * log (4*π*r) - ‖x - u + r • b u‖^2/(4*r)) ∂P
      = -(d:ℝ)/2 * log (4*π*r) - (∫ u, ‖x - u + r • b u‖^2 ∂P)/(4*r) := by
    rw [integral_sub (integrable_const _) (hsq.div_const _), integral_div]; simp
  have hle : ∫ u, ‖x - u + r • b u‖^2 ∂P
      ≤ 3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*r^2*(∫ u, ‖b u‖^2 ∂P) := by
    calc ∫ u, ‖x - u + r • b u‖^2 ∂P ≤ ∫ u, (3*‖x‖^2 + 3*‖u‖^2 + 3*r^2*‖b u‖^2) ∂P :=
          integral_mono hsq hI (fun u => sq3 x u (b u) r)
      _ = _ := by
          have i1 : Integrable (fun u => 3*‖x‖^2 + 3*‖u‖^2) P :=
            (integrable_const _).add (hu2.const_mul 3)
          have i2 : Integrable (fun u => 3*r^2*‖b u‖^2) P := hb2.const_mul _
          have i3 : Integrable (fun u => 3*‖u‖^2) P := hu2.const_mul 3
          rw [integral_add i1 i2, integral_add (integrable_const _) i3, integral_const_mul,
            integral_const_mul]
          simp [integral_const_mul]
  have h1 : -(d:ℝ)/2 * log (4*π*r) - (∫ u, ‖x - u + r • b u‖^2 ∂P)/(4*r)
      ≤ log (rho P b r x) := by
    rw [← hval]; exact (le_log_iff_exp_le (rho_pos hb hr x)).mpr hj
  have h2 : (∫ u, ‖x - u + r • b u‖^2 ∂P)/(4*r)
      ≤ (3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*r^2*(∫ u, ‖b u‖^2 ∂P))/(4*r) :=
    div_le_div_of_nonneg_right hle (by positivity)
  linarith

lemma log_rho_abs (hb : Measurable b) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {a1 a2 r : ℝ} (ha1 : 0 < a1) (h1 : a1 ≤ r)
    (h2 : r ≤ a2) (x : E d) :
    |log (rho P b r x)| ≤ LB P b a1 a2 + 3/(4*a1) * ‖x‖^2 := by
  have hr : 0 < r := by linarith
  have hU := log_rho_le (P := P) hb ha1 h1 x
  have hL := log_rho_ge hb hu2 hb2 hr x
  have Mu : 0 ≤ ∫ u, ‖u‖^2 ∂P := integral_nonneg (fun _ => by positivity)
  have Mb : 0 ≤ ∫ u, ‖b u‖^2 ∂P := integral_nonneg (fun _ => by positivity)
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have l1 : log (4*π*r) ≤ log (4*π*a2) := log_le_log (by positivity) (by nlinarith [pi_pos])
  have k1 : -(d:ℝ)/2 * log (4*π*a2) ≤ -(d:ℝ)/2 * log (4*π*r) := by nlinarith
  have k2 : (3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*r^2*(∫ u, ‖b u‖^2 ∂P))/(4*r)
      ≤ 3/(4*a1) * ‖x‖^2 + (3*(∫ u, ‖u‖^2 ∂P) + 3*a2^2*(∫ u, ‖b u‖^2 ∂P))/(4*a1) := by
    have : 3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*r^2*(∫ u, ‖b u‖^2 ∂P)
        ≤ 3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*a2^2*(∫ u, ‖b u‖^2 ∂P) := by
      have : r^2 ≤ a2^2 := by nlinarith
      nlinarith
    calc _ ≤ (3*‖x‖^2 + 3*(∫ u, ‖u‖^2 ∂P) + 3*a2^2*(∫ u, ‖b u‖^2 ∂P))/(4*a1) :=
          div_le_div₀ (by positivity) this (by positivity) (by linarith)
      _ = _ := by ring
  have a1' := le_abs_self ((d:ℝ)/2 * log (4*π*a1))
  have a1'' := neg_abs_le ((d:ℝ)/2 * log (4*π*a1))
  have a2' := neg_abs_le ((d:ℝ)/2 * log (4*π*a2))
  have a2'' := le_abs_self ((d:ℝ)/2 * log (4*π*a2))
  have hx : 0 ≤ 3/(4*a1) * ‖x‖^2 := by positivity
  have hq : 0 ≤ (3*(∫ u, ‖u‖^2 ∂P) + 3*a2^2*(∫ u, ‖b u‖^2 ∂P))/(4*a1) := by positivity
  have e1 : -(d:ℝ)/2 * log (4*π*a2) = -((d:ℝ)/2 * log (4*π*a2)) := by ring
  have e2 : -(d:ℝ)/2 * log (4*π*a1) = -((d:ℝ)/2 * log (4*π*a1)) := by ring
  rw [abs_le]; unfold LB
  constructor
  · nlinarith [abs_nonneg ((d:ℝ)/2 * log (4*π*a1))]
  · nlinarith [abs_nonneg ((d:ℝ)/2 * log (4*π*a2))]

lemma h_bound (hb : Measurable b) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {V : E d → ℝ} {C : ℝ}
    (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {a1 a2 r : ℝ} (ha1 : 0 < a1) (h1 : a1 ≤ r)
    (h2 : r ≤ a2) (x : E d) :
    |1 + log (rho P b r x) + V x| ≤ (1 + LB P b a1 a2 + C) + (3/(4*a1) + C) * ‖x‖^2 ∧
    |log (rho P b r x) + V x| ≤ (1 + LB P b a1 a2 + C) + (3/(4*a1) + C) * ‖x‖^2 := by
  have hl := log_rho_abs hb hu2 hb2 ha1 h1 h2 x
  have hv := hC x
  have t1 := abs_add_le (1 + log (rho P b r x)) (V x)
  have t2 := abs_add_le (1:ℝ) (log (rho P b r x))
  have t3 := abs_add_le (log (rho P b r x)) (V x)
  rw [abs_one] at t2
  constructor <;> nlinarith

theorem integrand_int (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V)
    (hu2 : Integrable (fun u => ‖u‖^2) P) (hb2 : Integrable (fun u => ‖b u‖^2) P)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {t : ℝ} (ht : 0 < t) :
    Integrable (integrand P b V t) := by
  set α := 1 + LB P b t t + C with hαdef
  set β := 3/(4*t) + C with hβdef
  have hα : 0 ≤ α := by have := LB_nonneg (P := P) (b := b) t ht; positivity
  have hβ : 0 ≤ β := by positivity
  have hfm : Measurable (fun p : E d × E d => kernel b t p.1 p.2 * (α + β * ‖p.1‖^2)) :=
    (meas_kernel2 hb t).mul (by fun_prop)
  have hA : Integrable (fun u => (Kc d t * (α + 6*β + 4*β*t^2)) * (1 + ‖u‖^2 + ‖b u‖^2)) P :=
    (((integrable_const 1).add hu2).add hb2).const_mul _
  have hint := prod_gauss (ν := P) hfm (a := 1/(4*t)) (by positivity) hA (fun u => u - t • b u)
    (Filter.Eventually.of_forall (fun u x => by
      rw [Real.norm_of_nonneg (mul_nonneg (kernel_pos b t x u).le (by positivity))]
      exact kernel_poly_le b ht le_rfl le_rfl hα hβ x u))
  refine hint.integral_prod_left.mono' (meas_integrand_x hb hV t).aestronglyMeasurable ?_
  filter_upwards with x
  rw [integral_mul_const]
  have hp := rho_pos (P := P) hb ht x
  have hh := (h_bound hb hu2 hb2 hC ht le_rfl le_rfl x).2
  unfold integrand
  rw [norm_mul, Real.norm_of_nonneg hp.le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hh hp.le

theorem rate_int (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V)
    (hw : Integrable (weight b) P)
    (hu2 : Integrable (fun u => ‖u‖^2) P) (hb2 : Integrable (fun u => ‖b u‖^2) P)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {t : ℝ} (ht : 0 < t) :
    Integrable (rate P b V t) := by
  set α := 1 + LB P b t t + C with hαdef
  set β := 3/(4*t) + C with hβdef
  have hα : 0 ≤ α := by have := LB_nonneg (P := P) (b := b) t ht; positivity
  have hβ : 0 ≤ β := by positivity
  have hfm : Measurable (fun p : E d × E d => |speed b t p.1 p.2| * (α + β * ‖p.1‖^2)) :=
    (meas_speed2 hb t).abs.mul (by fun_prop)
  have hA : Integrable (fun u => (Kc d t * ((d:ℝ)/(2*t) + 1/(2*t) + 1/(4*t^2))
      * (α + 6*β + 4*β*t^2)) * weight b u) P := hw.const_mul _
  have hint := prod_gauss (ν := P) hfm (a := 1/(4*t)) (by positivity) hA (fun u => u - t • b u)
    (Filter.Eventually.of_forall (fun u x => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
      have := speed_poly_le b ht le_rfl le_rfl hα hβ x u
      linarith))
  refine hint.integral_prod_left.mono' (meas_rate_x hb hV t).aestronglyMeasurable ?_
  filter_upwards with x
  rw [integral_mul_const]
  have hh := (h_bound hb hu2 hb2 hC ht le_rfl le_rfl x).1
  unfold rate
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul abs_integral_le_integral_abs hh (abs_nonneg _)
    (integral_nonneg (fun _ => abs_nonneg _))

end B5

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

noncomputable def hfun (P : Measure (E d)) (b : E d → E d) (V : E d → ℝ) (r : ℝ) (x : E d) : ℝ :=
  1 + log (rho P b r x) + V x

noncomputable def Mc (P : Measure (E d)) (b : E d → E d) (C a1 a2 : ℝ) : ℝ :=
  Kc d a1 * ((d:ℝ)/(2*a1) + 1/(2*a1) + 1/(4*a1^2)) *
    ((1 + LB P b a1 a2 + C) + 6*(3/(4*a1) + C) + 4*(3/(4*a1) + C)*a2^2)

lemma weight_nonneg (b : E d → E d) (u : E d) : 0 ≤ weight b u := by unfold weight; positivity

lemma Mc_nonneg (P : Measure (E d)) (b : E d → E d) {C a1 : ℝ} (a2 : ℝ) (hC : 0 ≤ C)
    (ha1 : 0 < a1) : 0 ≤ Mc P b C a1 a2 := by
  have := LB_nonneg (P := P) (b := b) a2 ha1
  have := Kc_pos (d := d) a1
  unfold Mc; positivity

lemma Phi_shift {a : ℝ} (ha : 0 < a) (w v : E d) :
    Phi a (w + v) ≤ exp (a * ‖v‖^2) * (2 + 2*‖v‖^2)^2 * Phi (a/2) w := by
  unfold Phi
  have h1 : ‖w‖^2 ≤ 2*‖w + v‖^2 + 2*‖v‖^2 := by
    have := sq_norm_add_le (w + v) (-v); simpa using this
  have h2 : ‖w + v‖^2 ≤ 2*‖w‖^2 + 2*‖v‖^2 := sq_norm_add_le w v
  have e1 : exp (-a * ‖w + v‖^2) ≤ exp (a * ‖v‖^2) * exp (-(a/2) * ‖w‖^2) := by
    rw [← exp_add]; apply exp_le_exp.mpr; nlinarith
  have e2 : (1 + ‖w + v‖^2)^2 ≤ (2 + 2*‖v‖^2)^2 * (1 + ‖w‖^2)^2 := by
    have : 1 + ‖w + v‖^2 ≤ (2 + 2*‖v‖^2) * (1 + ‖w‖^2) := by
      nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖v‖)]
    calc (1 + ‖w + v‖^2)^2 ≤ ((2 + 2*‖v‖^2) * (1 + ‖w‖^2))^2 := by gcongr
      _ = _ := by ring
  calc exp (-a * ‖w + v‖^2) * (1 + ‖w + v‖^2)^2
      ≤ (exp (a * ‖v‖^2) * exp (-(a/2) * ‖w‖^2)) * ((2 + 2*‖v‖^2)^2 * (1 + ‖w‖^2)^2) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

section C6
variable {P : Measure (E d)} [IsProbabilityMeasure P] {b : E d → E d}

lemma sh_bound (hb : Measurable b) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {V : E d → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {a1 a2 r : ℝ} (ha1 : 0 < a1) (h1 : a1 ≤ r)
    (h2 : r ≤ a2) (x u : E d) :
    ‖speed b r x u * hfun P b V r x‖
      ≤ Mc P b C a1 a2 * weight b u * Phi (1/(4*a2)) (x - (u - r • b u)) := by
  have hα : 0 ≤ 1 + LB P b a1 a2 + C := by
    have := LB_nonneg (P := P) (b := b) a2 ha1; positivity
  have hβ : 0 ≤ 3/(4*a1) + C := by positivity
  have hh := (h_bound hb hu2 hb2 hC ha1 h1 h2 x).1
  have hs := speed_poly_le b ha1 h1 h2 hα hβ x u
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold hfun Mc
  calc |speed b r x u| * |1 + log (rho P b r x) + V x|
      ≤ |speed b r x u| * ((1 + LB P b a1 a2 + C) + (3/(4*a1) + C) * ‖x‖^2) :=
        mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ ≤ _ := hs

lemma meas_hfun_x (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) (r : ℝ) :
    Measurable (fun x => hfun P b V r x) := by
  unfold hfun; exact (measurable_const.add (meas_rho_x hb r).log).add hV

lemma meas_sh (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) (r : ℝ) :
    Measurable (fun p : E d × E d => speed b r p.1 p.2 * hfun P b V r p.1) :=
  (meas_speed2 hb r).mul ((meas_hfun_x hb hV r).comp measurable_fst)

lemma sh_int (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) (hw : Integrable (weight b) P)
    (hu2 : Integrable (fun u => ‖u‖^2) P) (hb2 : Integrable (fun u => ‖b u‖^2) P) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : E d × E d => speed b r p.1 p.2 * hfun P b V r p.1) (volume.prod P) :=
  prod_gauss (meas_sh hb hV r) (a := 1/(4*r)) (by positivity) (hw.const_mul (Mc P b C r r))
    (fun u => u - r • b u)
    (Filter.Eventually.of_forall (fun u x => sh_bound hb hu2 hb2 hC0 hC hr le_rfl le_rfl x u))

lemma G_eq (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V) (hw : Integrable (weight b) P)
    (hu2 : Integrable (fun u => ‖u‖^2) P) (hb2 : Integrable (fun u => ‖b u‖^2) P) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {r : ℝ} (hr : 0 < r) :
    ∫ x, rate P b V r x = ∫ u, ∫ x, speed b r x u * hfun P b V r x ∂volume ∂P := by
  have h1 : ∀ x, rate P b V r x = ∫ u, speed b r x u * hfun P b V r x ∂P := fun x => by
    rw [integral_mul_const]; rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
  exact integral_integral_swap (f := fun x u => speed b r x u * hfun P b V r x)
    (sh_int hb hV hw hu2 hb2 hC0 hC hr)

lemma H_contAt (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) {V : E d → ℝ}
    (hV : Measurable V) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {r0 : ℝ} (hr0 : 0 < r0) (u : E d) :
    ContinuousAt (fun r => ∫ x, speed b r x u * hfun P b V r x) r0 := by
  set a1 := r0/2 with ha1
  set a2 := 2*r0 with ha2
  set a := 1/(4*a2) with ha
  have hapos : 0 < a := by positivity
  set Bu := Mc P b C a1 a2 * weight b u * (exp (a * (r0^2 * ‖b u‖^2)) * (2 + 2*(r0^2*‖b u‖^2))^2)
  have hs : Set.Icc a1 a2 ∈ nhds r0 := Icc_mem_nhds (by linarith) (by linarith)
  have hMw : 0 ≤ Mc P b C a1 a2 * weight b u :=
    mul_nonneg (Mc_nonneg P b a2 hC0 (by positivity)) (weight_nonneg b u)
  apply continuousAt_of_dominated (bound := fun x => Bu * Phi (a/2) (x - (u - r0 • b u)))
  · filter_upwards with r
    exact ((meas_sh hb hV r).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [hs] with r hr
    filter_upwards with x
    have hb' := sh_bound hb hu2 hb2 hC0 hC (a1 := a1) (a2 := a2) (by positivity) hr.1 hr.2 x u
    have e : x - (u - r • b u) = (x - (u - r0 • b u)) + (r - r0) • b u := by
      rw [sub_smul]; abel
    rw [e] at hb'
    have hsh := Phi_shift hapos (x - (u - r0 • b u)) ((r - r0) • b u)
    have hv : ‖(r - r0) • b u‖^2 ≤ r0^2 * ‖b u‖^2 := by
      rw [sq_norm_smul]
      have : (r - r0)^2 ≤ r0^2 := by nlinarith [hr.1, hr.2]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hm1 : exp (a * ‖(r - r0) • b u‖^2) * (2 + 2*‖(r - r0) • b u‖^2)^2
        ≤ exp (a * (r0^2 * ‖b u‖^2)) * (2 + 2*(r0^2*‖b u‖^2))^2 := by
      gcongr
    have hP := Phi_nonneg (a/2) (x - (u - r0 • b u))
    calc ‖speed b r x u * hfun P b V r x‖
        ≤ Mc P b C a1 a2 * weight b u * Phi a ((x - (u - r0 • b u)) + (r - r0) • b u) := hb'
      _ ≤ Mc P b C a1 a2 * weight b u * (exp (a * ‖(r - r0) • b u‖^2)
            * (2 + 2*‖(r - r0) • b u‖^2)^2 * Phi (a/2) (x - (u - r0 • b u))) :=
          mul_le_mul_of_nonneg_left hsh hMw
      _ ≤ Mc P b C a1 a2 * weight b u * (exp (a * (r0^2 * ‖b u‖^2))
            * (2 + 2*(r0^2*‖b u‖^2))^2 * Phi (a/2) (x - (u - r0 • b u))) := by
          apply mul_le_mul_of_nonneg_left _ hMw
          exact mul_le_mul_of_nonneg_right hm1 hP
      _ = Bu * Phi (a/2) (x - (u - r0 • b u)) := by ring
  · exact (Phi_int_sub (by positivity) _).const_mul _
  · filter_upwards with x
    exact (speed_contAt_r b x u hr0).mul (by
      unfold hfun
      exact (continuousAt_const.add ((rho_contAt hb hb1 hr0 x).log
        (rho_pos hb hr0 x).ne')).add continuousAt_const)

lemma G_contAt (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) {V : E d → ℝ}
    (hV : Measurable V) (hw : Integrable (weight b) P) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {r0 : ℝ} (hr0 : 0 < r0) :
    ContinuousAt (fun r => ∫ x, rate P b V r x) r0 := by
  set a1 := r0/2 with ha1
  set a2 := 2*r0 with ha2
  have hs : Set.Icc a1 a2 ∈ nhds r0 := Icc_mem_nhds (by linarith) (by linarith)
  have heq : (fun r => ∫ u, ∫ x, speed b r x u * hfun P b V r x ∂volume ∂P)
      =ᶠ[nhds r0] (fun r => ∫ x, rate P b V r x) := by
    filter_upwards [Ioi_mem_nhds hr0] with r hr
    exact (G_eq hb hV hw hu2 hb2 hC0 hC hr).symm
  refine ContinuousAt.congr ?_ heq
  apply continuousAt_of_dominated
    (bound := fun u => Mc P b C a1 a2 * weight b u * ∫ z, Phi (d := d) (1/(4*a2)) z)
  · filter_upwards with r
    exact ((meas_sh hb hV r).stronglyMeasurable.integral_prod_left'
      (μ := volume)).aestronglyMeasurable
  · filter_upwards [hs] with r hr
    filter_upwards with u
    calc ‖∫ x, speed b r x u * hfun P b V r x‖ ≤ ∫ x, ‖speed b r x u * hfun P b V r x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ Mc P b C a1 a2 * weight b u * ∫ z, Phi (d := d) (1/(4*a2)) z :=
          integral_norm_le_gauss (by positivity)
            (fun x => sh_bound hb hu2 hb2 hC0 hC (by positivity) hr.1 hr.2 x u)
  · exact (hw.const_mul _).mul_const _
  · filter_upwards with u
    exact H_contAt hb hb1 hV hu2 hb2 hC0 hC hr0 u

end C6

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

variable {d : ℕ}

section C7
variable {P : Measure (E d)} [IsProbabilityMeasure P] {b : E d → E d}

lemma rate_joint_int (hb : Measurable b) {V : E d → ℝ}
    (hV : Measurable V) (hw : Integrable (weight b) P) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable (Function.uncurry (fun r x => rate P b V r x))
      ((volume.restrict (Set.uIoc t s)).prod volume) := by
  set a1 := min t s with ha1def
  set a2 := max t s with ha2def
  have ha1 : 0 < a1 := lt_min ht hs
  set I := Set.uIoc t s with hI
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 (by
    simp [I, Set.uIoc])
  set α := 1 + LB P b a1 a2 + C with hαdef
  set β := 3/(4*a1) + C with hβdef
  have hα : 0 ≤ α := by have := LB_nonneg (P := P) (b := b) a2 ha1; positivity
  have hβ : 0 ≤ β := by positivity
  set R := volume.restrict I with hR
  set Mk := Kc d a1 * ((d:ℝ)/(2*a1) + 1/(2*a1) + 1/(4*a1^2)) * (α + 6*β + 4*β*a2^2) with hMk
  let g : E d × (ℝ × E d) → ℝ := fun q => |speed b q.2.1 q.1 q.2.2| * (α + β * ‖q.1‖^2)
  have hgm : Measurable g :=
    ((meas_speed3 hb).comp ((measurable_snd.fst.prodMk measurable_fst).prodMk
      measurable_snd.snd)).abs.mul (by fun_prop)
  have hmemI : ∀ r ∈ I, r ∈ Set.Icc a1 a2 := fun r hr => Set.uIoc_subset_uIcc hr
  have hIa : ∀ᵐ y ∂(R.prod P), y.1 ∈ Set.Icc a1 a2 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := R) (ν := P)).ae
      (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [this] with y hy
    exact hmemI _ hy
  have hA : Integrable (fun y : ℝ × E d => Mk * weight b y.2) (R.prod P) :=
    (hw.const_mul Mk).comp_snd R
  have hg : Integrable g (volume.prod (R.prod P)) :=
    prod_gauss hgm (a := 1/(4*a2)) (by have : 0 < a2 := lt_of_lt_of_le ha1 min_le_max; positivity)
      hA (fun y => y.2 - y.1 • b y.2) (by
        filter_upwards [hIa] with y hy x
        simp only [g]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
        exact speed_poly_le b ha1 hy.1 hy.2 hα hβ x y.2)
  have hg2 : Integrable (fun q : (E d × ℝ) × E d => g (q.1.1, (q.1.2, q.2)))
      ((volume.prod R).prod P) :=
    (measurePreserving_prodAssoc volume R P).integrable_comp_of_integrable hg
  have hD := hg2.integral_prod_left.swap
  refine hD.mono' (meas_rate2 hb hV).aestronglyMeasurable ?_
  have hIa2 : ∀ᵐ p ∂(R.prod (volume : Measure (E d))), p.1 ∈ Set.Icc a1 a2 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := R) (ν := (volume : Measure (E d)))).ae
      (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [this] with y hy
    exact hmemI _ hy
  filter_upwards [hIa2] with p hp
  simp only [Function.comp, Prod.swap, g, Function.uncurry]
  rw [integral_mul_const]
  have hh := (h_bound hb hu2 hb2 hC ha1 hp.1 hp.2 p.2).1
  unfold rate
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul abs_integral_le_integral_abs hh (abs_nonneg _)
    (integral_nonneg (fun _ => abs_nonneg _))

lemma F_diff (hb : Measurable b) (hb1 : Integrable (fun u => ‖b u‖) P) {V : E d → ℝ}
    (hV : Measurable V) (hw : Integrable (weight b) P) (hu2 : Integrable (fun u => ‖u‖^2) P)
    (hb2 : Integrable (fun u => ‖b u‖^2) P) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫ x, integrand P b V s x) - ∫ x, integrand P b V t x
      = ∫ r in t..s, ∫ x, rate P b V r x := by
  rw [← integral_sub (integrand_int hb hV hu2 hb2 hC0 hC hs) (integrand_int hb hV hu2 hb2 hC0 hC ht)]
  have hmin : 0 < t ⊓ s := lt_inf_iff.mpr ⟨ht, hs⟩
  have hpt : ∀ x, integrand P b V s x - integrand P b V t x = ∫ r in t..s, rate P b V r x := by
    intro x
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r hr
      exact (pointwise hb hb1 V (hmin.trans_le hr.1) x).2.2.2
    · apply ContinuousOn.intervalIntegrable
      intro r hr
      exact (rate_contAt hb hb1 V (hmin.trans_le hr.1) x).continuousWithinAt
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact (intervalIntegral_integral_swap (rate_joint_int hb hV hw hu2 hb2 hC0 hC ht hs)).symm

theorem partA_core (hb : Measurable b) {V : E d → ℝ} (hV : Measurable V)
    (hw : Integrable (weight b) P) (hC' : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |V x| ≤ C * (1 + ‖x‖^2))
    {t : ℝ} (ht : 0 < t) :
    (∀ x, 0 < rho P b t x ∧ Integrable (speed b t x) P ∧
        HasDerivAt (fun s => rho P b s x) (∫ u, speed b t x u ∂P) t ∧
        HasDerivAt (fun s => integrand P b V s x) (rate P b V t x) t) ∧
      Integrable (integrand P b V t) ∧ Integrable (rate P b V t) ∧
      HasDerivAt (fun s => ∫ x, integrand P b V s x) (∫ x, rate P b V t x) t := by
  obtain ⟨C, hC0, hC⟩ := hC'
  have hwm : ∀ u, ‖b u‖ ≤ weight b u ∧ ‖u‖^2 ≤ weight b u ∧ ‖b u‖^2 ≤ weight b u := by
    intro u
    unfold weight
    have h0 := norm_nonneg (b u)
    have h1 := sq_nonneg ‖u‖
    have h2 := sq_nonneg ‖b u‖
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hb1 : Integrable (fun u => ‖b u‖) P :=
    hw.mono' hb.norm.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hwm u).1))
  have hu2 : Integrable (fun u => ‖u‖^2) P :=
    hw.mono' (by fun_prop : Measurable (fun u : E d => ‖u‖^2)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hwm u).2.1))
  have hb2 : Integrable (fun u => ‖b u‖^2) P :=
    hw.mono' (hb.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hwm u).2.2))
  refine ⟨fun x => pointwise hb hb1 V ht x, integrand_int hb hV hu2 hb2 hC0 hC ht,
    rate_int hb hV hw hu2 hb2 hC0 hC ht, ?_⟩
  have hG : ContinuousOn (fun r => ∫ x, rate P b V r x) (Set.Ioi 0) := fun r hr =>
    (G_contAt hb hb1 hV hw hu2 hb2 hC0 hC hr).continuousWithinAt
  have hd := (intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
    (hG.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (G_contAt hb hb1 hV hw hu2 hb2 hC0 hC ht)).const_add (∫ x, integrand P b V t x)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have := F_diff hb hb1 hV hw hu2 hb2 hC0 hC ht hs
  linarith

end C7

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

noncomputable def e1 : E 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma e1_apply (x : E 1) : e1 x = x 0 := rfl

lemma e1_mp : MeasurePreserving e1 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

lemma norm_E1 (x : E 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

lemma sq_norm_E1 (x : E 1) : ‖x‖^2 = (x 0)^2 := by rw [norm_E1, sq_abs]

lemma inner_E1 (x y : E 1) : ⟪x, y⟫ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

lemma vol_e1_preimage (s : Set ℝ) (hs : MeasurableSet s) : volume (e1 ⁻¹' s) = volume s :=
  e1_mp.measure_preimage hs.nullMeasurableSet

lemma speed_lin (x u : E 1) :
    speed linear 1 x u = kernel linear 1 x u * (((x 0 - u 0/2)^2 - (x 0 - u 0/2) * u 0 - 2)/4) := by
  simp only [speed]
  congr 1
  simp only [linear]
  rw [inner_E1, sq_norm_E1]
  simp
  ring

lemma kernel_lin (x u : E 1) :
    kernel linear 1 x u = exp (-(1/2) * log (4*π) - (x 0 - u 0/2)^2/4) := by
  simp only [kernel, linear]
  rw [sq_norm_E1]
  congr 1
  simp
  ring

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

noncomputable def Rn (n : ℕ) : ℝ := 64 * 4^n
noncomputable def wn (n : ℕ) : ℝ := 63/64 * (1/64)^n
def Sn (n : ℕ) : Set (E 1) := e1 ⁻¹' Set.Icc (Rn n) (Rn n + 1)
noncomputable def PB : Measure (E 1) :=
  Measure.sum (fun n => ENNReal.ofReal (wn n) • volume.restrict (Sn n))
noncomputable def κ0 : ℝ := exp (-(1/2) * log (4*π) - 25/16)

lemma Rn_ge (n : ℕ) : 64 ≤ Rn n := by
  unfold Rn; have : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num); linarith

lemma Rn_lt {m n : ℕ} (h : m < n) : 4 * Rn m ≤ Rn n := by
  unfold Rn
  have : (4:ℝ)^(m+1) ≤ 4^n := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at this; nlinarith

lemma Rn_ge1 {n : ℕ} (hn : 1 ≤ n) : 256 ≤ Rn n := by
  have := Rn_lt (show 0 < n by omega)
  have h0 : Rn 0 = 64 := by simp [Rn]
  linarith

lemma wn_pos (n : ℕ) : 0 < wn n := by unfold wn; positivity

lemma Sn_meas (n : ℕ) : MeasurableSet (Sn n) := e1.measurable measurableSet_Icc

lemma vol_Sn (n : ℕ) : volume (Sn n) = 1 := by
  unfold Sn; rw [vol_e1_preimage _ measurableSet_Icc, Real.volume_Icc]; simp

lemma summable_wn : Summable wn :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma sum_wn : ∑' n, wn n = 1 := by
  unfold wn; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma PB_prob : IsProbabilityMeasure PB := by
  constructor
  unfold PB
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    vol_Sn, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (wn_pos n).le) summable_wn, sum_wn,
    ENNReal.ofReal_one]

lemma PB_ac : PB ≪ volume :=
  Measure.absolutelyContinuous_sum_left (fun _ =>
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _)

lemma mem_Sn {n : ℕ} {u : E 1} (hu : u ∈ Sn n) : Rn n ≤ u 0 ∧ u 0 ≤ Rn n + 1 := hu

lemma PB_int_sq : Integrable (fun u : E 1 => ‖u‖^2) PB := by
  refine ⟨(by fun_prop : Measurable (fun u : E 1 => ‖u‖^2)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral PB
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure]
  have hb : ∀ n, ENNReal.ofReal (wn n) * ∫⁻ u in Sn n, ‖‖u‖^2‖ₑ
      ≤ ENNReal.ofReal (63/64 * 65^2 * (1/4)^n) := by
    intro n
    have h1 : ∫⁻ u in Sn n, ‖‖u‖^2‖ₑ ≤ ∫⁻ u in Sn n, ENNReal.ofReal ((Rn n + 1)^2) := by
      apply setLIntegral_mono' (Sn_meas n)
      intro u hu
      rw [Real.enorm_of_nonneg (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [sq_norm_E1]
      have := mem_Sn hu
      have := Rn_ge n
      nlinarith
    rw [setLIntegral_const, vol_Sn, mul_one] at h1
    have h2 : wn n * (Rn n + 1)^2 ≤ 63/64 * 65^2 * (1/4)^n := by
      unfold wn Rn
      have h4 : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
      have h5 : (64 * 4^n + 1 : ℝ)^2 ≤ (65 * 4^n)^2 := by gcongr; linarith
      have h6 : (1/64 : ℝ)^n * (65 * 4^n)^2 = 65^2 * (1/4)^n := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        rw [show (1/64:ℝ)^n * (65^2 * (4^2)^n) = 65^2 * ((1/64) * 4^2)^n by rw [mul_pow]; ring]
        norm_num
      calc (63:ℝ) / 64 * (1 / 64) ^ n * (64 * 4 ^ n + 1) ^ 2
          ≤ (63:ℝ) / 64 * (1 / 64) ^ n * (65 * 4 ^ n) ^ 2 := by gcongr
        _ = (63:ℝ)/64 * ((1 / 64) ^ n * (65 * 4 ^ n) ^ 2) := by ring
        _ = 63/64 * 65^2 * (1/4)^n := by rw [h6]; ring
    calc ENNReal.ofReal (wn n) * ∫⁻ u in Sn n, ‖‖u‖^2‖ₑ
        ≤ ENNReal.ofReal (wn n) * ENNReal.ofReal ((Rn n + 1)^2) := by gcongr
      _ = ENNReal.ofReal (wn n * (Rn n + 1)^2) := (ENNReal.ofReal_mul (wn_pos n).le).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h2
  have hs : Summable (fun n : ℕ => (63/64 * 65^2 * (1/4:ℝ)^n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' n, ENNReal.ofReal (wn n) * ∫⁻ u in Sn n, ‖‖u‖^2‖ₑ
      ≤ ∑' n, ENNReal.ofReal (63/64 * 65^2 * (1/4:ℝ)^n) := ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal (∑' n, 63/64 * 65^2 * (1/4:ℝ)^n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma norm_linear (u : E 1) : ‖linear u‖ = 1/2 * ‖u‖ := by
  unfold linear; rw [norm_smul]; norm_num

lemma linear_meas : Measurable linear := by unfold linear; fun_prop

lemma quadratic_meas : Measurable quadratic := by unfold quadratic; fun_prop

lemma lin_int1 : Integrable (fun u => ‖linear u‖) PB := by
  have : IsProbabilityMeasure PB := PB_prob
  refine ((integrable_const (1:ℝ)).add PB_int_sq).mono' linear_meas.norm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_linear]
  have := le_one_add_sq ‖u‖
  have := norm_nonneg u
  simp only [Pi.add_apply]
  linarith

lemma lin_int2 : Integrable (fun u => ‖linear u‖^2) PB := by
  refine (PB_int_sq.div_const 4).congr (Filter.Eventually.of_forall (fun u => ?_))
  simp only [norm_linear]; ring

lemma quad_bound : ∀ x : E 1, |quadratic x| ≤ (1/4 + log (4*π)/2) * (1 + ‖x‖^2) := by
  intro x
  have hl : 0 < log (4*π) := log_pos (by nlinarith [pi_gt_three])
  have hq : 0 ≤ quadratic x := by unfold quadratic; positivity
  rw [abs_of_nonneg hq]; unfold quadratic
  nlinarith [sq_nonneg ‖x‖]

lemma poly_nonneg {n m : ℕ} (hn : 1 ≤ n) {x0 u0 : ℝ} (hx1 : Rn n/2 - 2 ≤ x0)
    (hx2 : x0 ≤ Rn n/2 - 1) (hu1 : Rn m ≤ u0) (hu2 : u0 ≤ Rn m + 1) :
    0 ≤ (x0 - u0/2)^2 - (x0 - u0/2)*u0 - 2 := by
  have h256 := Rn_ge1 hn
  have hm := Rn_ge m
  rcases lt_trichotomy m n with h | h | h
  · have := Rn_lt h
    have hZ : 3 ≤ x0 - u0/2 := by linarith
    have hZ2 : 1 ≤ x0 - u0/2 - u0 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hZ) (sub_nonneg.2 hZ2)]
  · subst h
    have hZ : x0 - u0/2 ≤ -1 := by linarith
    have hu : 0 ≤ u0 := by linarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -1 - (x0 - u0/2)) hu, sq_nonneg (x0 - u0/2)]
  · have := Rn_lt h
    have hZ : x0 - u0/2 ≤ -1 := by linarith
    have hu : 2 ≤ u0 := by linarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -1 - (x0 - u0/2)) (by linarith : (0:ℝ) ≤ u0),
      sq_nonneg (x0 - u0/2)]

lemma poly_main {n : ℕ} {x0 u0 : ℝ} (hx1 : Rn n/2 - 2 ≤ x0)
    (hx2 : x0 ≤ Rn n/2 - 1) (hu1 : Rn n ≤ u0) (hu2 : u0 ≤ Rn n + 1) :
    Rn n - 1 ≤ (x0 - u0/2)^2 - (x0 - u0/2)*u0 - 2 ∧ |x0 - u0/2| ≤ 5/2 := by
  have hm := Rn_ge n
  have hZ : x0 - u0/2 ≤ -1 := by linarith
  have hZ' : -5/2 ≤ x0 - u0/2 := by linarith
  refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -1 - (x0 - u0/2)) (by linarith : (0:ℝ) ≤ u0)]

lemma kernel_ge (x u : E 1) (h : |x 0 - u 0 / 2| ≤ 5/2) : κ0 ≤ kernel linear 1 x u := by
  rw [kernel_lin]; unfold κ0; apply exp_le_exp.mpr
  have : (x 0 - u 0/2)^2 ≤ 25/4 := by
    have := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2; linarith
  linarith

end OMA.W3023

namespace OMA.W3023
open MeasureTheory Real
open scoped RealInnerProductSpace
open OMA.S_mo_423221

instance PB_inst : IsProbabilityMeasure PB := PB_prob

lemma speed_lin_ge {n : ℕ} {x u : E 1} (hx1 : Rn n/2 - 2 ≤ x 0) (hx2 : x 0 ≤ Rn n/2 - 1)
    (hu : u ∈ Sn n) : κ0 * (Rn n - 1)/4 ≤ speed linear 1 x u := by
  rw [speed_lin]
  obtain ⟨h1, h2⟩ := poly_main hx1 hx2 (mem_Sn hu).1 (mem_Sn hu).2
  have hk := kernel_ge x u h2
  have hκ : 0 < κ0 := exp_pos _
  have hR := Rn_ge n
  calc κ0 * (Rn n - 1)/4 = κ0 * ((Rn n - 1)/4) := by ring
    _ ≤ kernel linear 1 x u * (((x 0 - u 0/2)^2 - (x 0 - u 0/2) * u 0 - 2)/4) :=
        mul_le_mul hk (by linarith) (by linarith) (kernel_pos _ _ _ _).le

lemma speed_nonneg_ae {n : ℕ} (hn : 1 ≤ n) {x : E 1} (hx1 : Rn n/2 - 2 ≤ x 0)
    (hx2 : x 0 ≤ Rn n/2 - 1) : 0 ≤ᵐ[PB] (fun u => speed linear 1 x u) := by
  unfold PB
  rw [Filter.EventuallyLE, Measure.ae_sum_eq, Filter.eventually_iSup]
  intro m
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (Sn_meas m)] with u hu
  rw [speed_lin]
  apply mul_nonneg (kernel_pos _ _ _ _).le
  have := poly_nonneg hn hx1 hx2 (mem_Sn hu).1 (mem_Sn hu).2
  positivity

lemma vol_real_Sn (n : ℕ) : volume.real (Sn n) = 1 := by simp [Measure.real, vol_Sn]

lemma Sn_finite (n : ℕ) : volume (Sn n) < ⊤ := by rw [vol_Sn]; simp

lemma speed_intOn (n : ℕ) (x : E 1) : IntegrableOn (fun u => speed linear 1 x u) (Sn n) volume := by
  refine IntegrableOn.of_bound (Sn_finite n)
    (meas_speed_u linear_meas 1 x).aestronglyMeasurable
    (Kc 1 (1/2) * ((((1:ℕ):ℝ)+2)/1 + (1/1+2)*((Rn n + 1)/2))) ?_
  filter_upwards [ae_restrict_mem (Sn_meas n)] with u hu
  rw [Real.norm_eq_abs]
  refine (speed_unif (d := 1) (b := linear) (t := 1) (s := 1) one_pos (by norm_num) (by norm_num)
    x u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Kc_pos _).le
  have : ‖linear u‖ ≤ (Rn n + 1)/2 := by
    rw [norm_linear, norm_E1]
    have := mem_Sn hu; have := Rn_ge n
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

lemma kernel_intOn (n : ℕ) (x : E 1) :
    IntegrableOn (fun u => kernel linear 1 x u) (Sn n) volume :=
  IntegrableOn.of_bound (Sn_finite n) (meas_kernel_u linear_meas 1 x).aestronglyMeasurable
    (Kc 1 1) (Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_of_nonneg (kernel_pos _ _ _ _).le]; exact kernel_le_Kc _ one_pos x u))

lemma dspeed_ge {n : ℕ} (hn : 1 ≤ n) {x : E 1} (hx1 : Rn n/2 - 2 ≤ x 0)
    (hx2 : x 0 ≤ Rn n/2 - 1) :
    wn n * (κ0 * (Rn n - 1)/4) ≤ ∫ u, speed linear 1 x u ∂PB := by
  have hint : Integrable (speed linear 1 x) PB :=
    (pointwise linear_meas lin_int1 quadratic one_pos x).2.1
  have hle : ENNReal.ofReal (wn n) • volume.restrict (Sn n) ≤ PB :=
    Measure.le_sum (fun n => ENNReal.ofReal (wn n) • volume.restrict (Sn n)) n
  calc wn n * (κ0 * (Rn n - 1)/4) ≤ wn n * ∫ u in Sn n, speed linear 1 x u := by
        apply mul_le_mul_of_nonneg_left _ (wn_pos n).le
        have := setIntegral_ge_of_const_le_real (Sn_meas n) (Sn_finite n).ne
          (fun u hu => speed_lin_ge hx1 hx2 hu) (speed_intOn n x)
        rw [vol_real_Sn, mul_one] at this
        exact this
    _ = ∫ u, speed linear 1 x u ∂(ENNReal.ofReal (wn n) • volume.restrict (Sn n)) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (wn_pos n).le, smul_eq_mul]
    _ ≤ ∫ u, speed linear 1 x u ∂PB := integral_mono_measure hle (speed_nonneg_ae hn hx1 hx2) hint

lemma rho_ge {n : ℕ} {x : E 1} (hx1 : Rn n/2 - 2 ≤ x 0) (hx2 : x 0 ≤ Rn n/2 - 1) :
    wn n * κ0 ≤ rho PB linear 1 x := by
  have hint := kernel_int (P := PB) linear_meas one_pos x
  have hle : ENNReal.ofReal (wn n) • volume.restrict (Sn n) ≤ PB :=
    Measure.le_sum (fun n => ENNReal.ofReal (wn n) • volume.restrict (Sn n)) n
  calc wn n * κ0 ≤ wn n * ∫ u in Sn n, kernel linear 1 x u := by
        apply mul_le_mul_of_nonneg_left _ (wn_pos n).le
        have := setIntegral_ge_of_const_le_real (Sn_meas n) (Sn_finite n).ne
          (fun u hu => kernel_ge x u (poly_main hx1 hx2 (mem_Sn hu).1 (mem_Sn hu).2).2)
          (kernel_intOn n x)
        rw [vol_real_Sn, mul_one] at this
        exact this
    _ = ∫ u, kernel linear 1 x u ∂(ENNReal.ofReal (wn n) • volume.restrict (Sn n)) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (wn_pos n).le, smul_eq_mul]
    _ ≤ ∫ u, kernel linear 1 x u ∂PB := integral_mono_measure hle
        (Filter.Eventually.of_forall (fun u => (kernel_pos _ _ _ _).le)) hint

lemma h_ge {n : ℕ} (_hn : 1 ≤ n) {x : E 1} (hx1 : Rn n/2 - 2 ≤ x 0) (hx2 : x 0 ≤ Rn n/2 - 1) :
    Rn n^2/128 ≤ 1 + log (rho PB linear 1 x) + quadratic x := by
  have hρ := rho_ge hx1 hx2
  have hκ : 0 < κ0 := exp_pos _
  have hw := wn_pos n
  have hlog : log (wn n * κ0) ≤ log (rho PB linear 1 x) := log_le_log (by positivity) hρ
  rw [log_mul hw.ne' hκ.ne'] at hlog
  have hlk : log κ0 = -(1/2) * log (4*π) - 25/16 := by unfold κ0; rw [log_exp]
  have hlw : -1 - 63 * (n:ℝ) ≤ log (wn n) := by
    unfold wn
    rw [log_mul (by norm_num) (by positivity), log_pow]
    have a1 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 63/64 by norm_num)
    have a2 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 1/64 by norm_num)
    norm_num at a1 a2
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hq : quadratic x = (x 0)^2/4 + log (4*π)/2 := by unfold quadratic; rw [sq_norm_E1]
  have hR := Rn_ge n
  have hx0 : Rn n / 4 ≤ x 0 := by linarith
  have hx0sq : Rn n^2/16 ≤ (x 0)^2 := by nlinarith
  have hbern : (1:ℝ) + n*15 ≤ 16^n := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ 15 by norm_num) n
    norm_num at this ⊢; linarith
  have hR2 : Rn n^2 = 4096 * 16^n := by
    unfold Rn; rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [hq]
  nlinarith

lemma rate_ge {n : ℕ} (hn : 1 ≤ n) {x : E 1} (hx1 : Rn n/2 - 2 ≤ x 0)
    (hx2 : x 0 ≤ Rn n/2 - 1) : 252 * κ0 ≤ rate PB linear quadratic 1 x := by
  have hd := dspeed_ge hn hx1 hx2
  have hh := h_ge hn hx1 hx2
  have hR := Rn_ge n
  have hw := wn_pos n
  have hκ : 0 < κ0 := exp_pos _
  have hwR : wn n * Rn n^3 = 258048 := by
    unfold wn Rn
    have h1 : ((4:ℝ)^n)^3 = 64^n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : (1/64:ℝ)^n * 64^n = 1 := by rw [← mul_pow]; norm_num
    calc 63/64 * (1/64:ℝ)^n * (64 * 4^n)^3 = 63/64 * 64^3 * ((1/64)^n * ((4:ℝ)^n)^3) := by ring
      _ = 258048 := by rw [h1, h2]; norm_num
  have e : (wn n * (κ0 * (Rn n / 2)/4)) * (Rn n^2/128) = κ0 * (wn n * Rn n^3) / 1024 := by ring
  unfold rate
  calc 252 * κ0 = (wn n * (κ0 * (Rn n / 2)/4)) * (Rn n^2/128) := by rw [e, hwR]; ring
    _ ≤ (wn n * (κ0 * (Rn n - 1)/4)) * (Rn n^2/128) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hw.le
        have : Rn n / 2 ≤ Rn n - 1 := by linarith
        have := mul_le_mul_of_nonneg_left this hκ.le
        linarith
    _ ≤ (∫ u, speed linear 1 x u ∂PB) * (1 + log (rho PB linear 1 x) + quadratic x) := by
        apply mul_le_mul hd hh (by positivity)
        have : 0 ≤ wn n * (κ0 * (Rn n - 1)/4) := by
          have : 0 ≤ Rn n - 1 := by linarith
          positivity
        linarith

def Tn (n : ℕ) : Set (E 1) := e1 ⁻¹' Set.Icc (Rn (n+1)/2 - 2) (Rn (n+1)/2 - 1)

lemma not_int : ¬ Integrable (rate PB linear quadratic 1) := by
  intro hf
  have hfin := hf.hasFiniteIntegral
  unfold HasFiniteIntegral at hfin
  have hc : 0 < 252 * κ0 := by have : 0 < κ0 := exp_pos _; positivity
  have hTm : ∀ n, MeasurableSet (Tn n) := fun n => e1.measurable measurableSet_Icc
  have hvol : ∀ n, volume (Tn n) = 1 := by
    intro n; unfold Tn; rw [vol_e1_preimage _ measurableSet_Icc, Real.volume_Icc]
    rw [show Rn (n+1)/2 - 1 - (Rn (n+1)/2 - 2) = 1 by ring]; simp
  have hdisj : Pairwise (Function.onFun Disjoint Tn) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    have hm : Rn (m+1)/2 - 2 ≤ x 0 ∧ x 0 ≤ Rn (m+1)/2 - 1 := hxm
    have hn' : Rn (n+1)/2 - 2 ≤ x 0 ∧ x 0 ≤ Rn (n+1)/2 - 1 := hxn
    rcases lt_or_gt_of_ne hmn with h | h
    · have := Rn_lt (show m+1 < n+1 by omega); have := Rn_ge (m+1); linarith
    · have := Rn_lt (show n+1 < m+1 by omega); have := Rn_ge (n+1); linarith
  have hlow : ∀ n, ENNReal.ofReal (252 * κ0) ≤ ∫⁻ x in Tn n, ‖rate PB linear quadratic 1 x‖ₑ := by
    intro n
    calc ENNReal.ofReal (252 * κ0) = ∫⁻ x in Tn n, ENNReal.ofReal (252 * κ0) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ _ := by
        apply setLIntegral_mono' (hTm n)
        intro x hx
        have hx' : Rn (n+1)/2 - 2 ≤ x 0 ∧ x 0 ≤ Rn (n+1)/2 - 1 := hx
        have := rate_ge (show 1 ≤ n+1 by omega) hx'.1 hx'.2
        rw [Real.enorm_of_nonneg (by linarith)]
        exact ENNReal.ofReal_le_ofReal this
  have htop : ∫⁻ x, ‖rate PB linear quadratic 1 x‖ₑ = ⊤ := by
    apply eq_top_iff.mpr
    calc (⊤ : ENNReal) = ∑' n : ℕ, ENNReal.ofReal (252 * κ0) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne').symm
      _ ≤ ∑' n, ∫⁻ x in Tn n, ‖rate PB linear quadratic 1 x‖ₑ := ENNReal.tsum_le_tsum hlow
      _ = ∫⁻ x in ⋃ n, Tn n, ‖rate PB linear quadratic 1 x‖ₑ := (lintegral_iUnion hTm hdisj _).symm
      _ ≤ ∫⁻ x, ‖rate PB linear quadratic 1 x‖ₑ := setLIntegral_le_lintegral _ _
  rw [htop] at hfin
  exact lt_irrefl _ hfin

theorem partB : ∃ P : Measure (E 1), IsProbabilityMeasure P ∧ P ≪ volume ∧
      Integrable (fun u => ‖u‖^2) P ∧
      (∀ t > 0, Integrable (integrand P linear quadratic t)) ∧
      (∀ x, HasDerivAt (fun t => integrand P linear quadratic t x)
        (rate P linear quadratic 1 x) 1) ∧
      ¬ Integrable (rate P linear quadratic 1) := by
  have hl : 0 < log (4*π) := log_pos (by nlinarith [pi_gt_three])
  refine ⟨PB, PB_prob, PB_ac, PB_int_sq, fun t ht => ?_, fun x => ?_, not_int⟩
  · exact integrand_int linear_meas quadratic_meas PB_int_sq lin_int2 (by positivity) quad_bound ht
  · exact (pointwise linear_meas lin_int1 quadratic one_pos x).2.2.2

end OMA.W3023

theorem OMA.solution : type_of% @OMA.S_mo_423221.main := by
  refine ⟨?_, OMA.W3023.partB⟩
  intro d P _ b V hb hV hw hC t ht
  exact OMA.W3023.partA_core hb hV hw hC ht
