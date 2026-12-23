import OMAStatements.S_mo_496171
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace MO496171
open MeasureTheory Set Filter Topology Real
open scoped ContDiff BigOperators InnerProductSpace
open OMA.S_mo_496171
noncomputable section
open Metric
private abbrev Q := ℝ
private abbrev W := Space
private abbrev V {α : Type*} [MeasureSpace α] : Measure α := volume
private abbrev rp0 {x : Q} (hx : 0 ≤ x) (y : Q) := Real.rpow_nonneg hx y
private abbrev rpp {x : Q} (hx : 0 < x) (y : Q) := Real.rpow_pos_of_pos hx y
private abbrev rpa {x : Q} (hx : 0 < x) (y z : Q) := Real.rpow_add hx y z
private abbrev rpnp {x y z : Q} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) := Real.rpow_le_rpow_of_nonpos hx hxy hz
private abbrev rpm {x : Q} (hx : 0 ≤ x) (y z : Q) := Real.rpow_mul hx y z
private abbrev rpn {x : Q} (hx : 0 ≤ x) (y : Q) := Real.rpow_neg hx y
private abbrev nab (x : Q) := Real.norm_eq_abs x
private abbrev nnn {x : Q} (hx : 0 ≤ x) := Real.norm_of_nonneg hx
private abbrev mdr {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : Q) := Real.div_rpow hx hy z
private abbrev mIoo {a b : Q} : MeasurableSet (Ioo a b) := measurableSet_Ioo
private abbrev aem {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {p : α -> Prop} (hs : MeasurableSet s) (h : ∀ x ∈ s, p x) := ae_restrict_of_forall_mem (μ := μ) hs h
private abbrev sIc {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace Q E] {μ : Measure α} {s : Set α} {f g : α -> E} (hs : MeasurableSet s) (h : EqOn f g s) := setIntegral_congr_fun (μ := μ) hs h
private abbrev aN {a : Q} (h : 0 ≤ a) := abs_of_nonneg h
private abbrev aP {a : Q} (h : 0 < a) := abs_of_pos h
private abbrev icm {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : Q) (f : α -> Q) := integral_const_mul (μ := μ) c f
def q0 (n:ℕ) (s:Q):Q :=
 Gamma ((n:Q) / 2) /
  ((2:Q)^(2*s)*Real.pi^((n:Q) / 2)*Gamma s^2)
def q1 (n:ℕ) (s:Q):Q :=
 Gamma ((n:Q) / 2)*sin (Real.pi*s) / Real.pi^((n:Q) / 2+1)
def q2 (n:ℕ) (s:Q):Q :=
 (2:Q)^(2*s)*Gamma (s+1)*Gamma ((n:Q) / 2+s) /
  Gamma ((n:Q) / 2)
def q3 (n:ℕ):Q :=
 2*Real.pi^((n:Q) / 2) / Gamma ((n:Q) / 2)
def q4 (n:ℕ) (s:Q):Q :=
 Real.pi^((n:Q) / 2)*Gamma s / Gamma ((n:Q) / 2+s)
lemma q5 {n:ℕ} (hn:1 ≤ n):0 < Gamma ((n:Q) / 2) := by
 apply Gamma_pos_of_pos
 have:(1:Q) ≤ (n:Q) := by exact_mod_cast hn
 linarith
lemma q6 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs:0 < s) :
  0 < Gamma ((n:Q) / 2+s) := by
 apply Gamma_pos_of_pos
 have:(1:Q) ≤ (n:Q) := by exact_mod_cast hn
 linarith
lemma q7 {s:Q} (hs0:0 < s) (hs1:s < 1):0 < sin (Real.pi*s) := by
 apply Real.sin_pos_of_pos_of_lt_pi
 · positivity
 · nlinarith [pi_pos]
lemma q8 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  0 < normalization n s := by
 unfold normalization
 have h1:0 < Gamma ((n:Q) / 2+s) := q6 hn hs0
 have h2:0 < Gamma (1 - s) := Gamma_pos_of_pos (by linarith)
 have h3:0 < (2:Q)^(2*s) := rpp (by norm_num) _
 have h4:0 < Real.pi^((n:Q) / 2) := rpp pi_pos _
 positivity
lemma q9 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s):0 < q0 n s := by
 unfold q0
 have h1 := q5 hn
 have h2:0 < Gamma s := Gamma_pos_of_pos hs0
 have h3:0 < (2:Q)^(2*s) := rpp (by norm_num) _
 have h4:0 < Real.pi^((n:Q) / 2) := rpp pi_pos _
 positivity
lemma q10 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  0 < q1 n s := by
 unfold q1
 have h1 := q5 hn
 have h2 := q7 hs0 hs1
 have h3:0 < Real.pi^((n:Q) / 2+1) := rpp pi_pos _
 positivity
lemma q11 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) :
  0 < q4 n s := by
 unfold q4
 have h1:0 < Real.pi^((n:Q) / 2) := rpp pi_pos _
 have h2:0 < Gamma s := Gamma_pos_of_pos hs0
 have h3 := q6 hn hs0
 positivity
lemma q12 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  normalization n s*q0 n s*q4 n s / s = q1 n s := by
 unfold normalization q0 q4 q1
 have h13 := Real.Gamma_mul_Gamma_one_sub s
 have hsin:sin (Real.pi*s) ≠ 0 := (q7 hs0 hs1).ne'
 have hpi:Real.pi ≠ 0 := pi_pos.ne'
 have hGs:Gamma s ≠ 0 := (Gamma_pos_of_pos hs0).ne'
 have hG1s:Gamma (1 - s) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
 have hGns:Gamma ((n:Q) / 2+s) ≠ 0 := (q6 hn hs0).ne'
 have h2s:(2:Q)^(2*s) ≠ 0 := (rpp (by norm_num) _).ne'
 have hpin:Real.pi^((n:Q) / 2) ≠ 0 := (rpp pi_pos _).ne'
 have h12:Real.pi^((n:Q) / 2+1) = Real.pi^((n:Q) / 2)*Real.pi := by
  rw [rpa pi_pos,rpow_one]
 rw [h12]
 have hs0':s ≠ 0 := hs0.ne'
 have h11:Gamma (1 - s) = Real.pi / (sin (Real.pi*s)*Gamma s) := by
  rw [eq_div_iff (mul_ne_zero hsin hGs)]
  have h1 := congr_arg (fun t => t*sin (Real.pi*s)) h13
  rw [div_mul_cancel₀ _ hsin] at h1
  linarith [h1]
 rw [h11]
 field_simp [hsin,hpi,hGs,hGns,h2s,hpin,hs0']
lemma q13 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  normalization n s*q3 n*(Real.pi / (2*sin (Real.pi*s))) =
   q2 n s := by
 unfold normalization q3 q2
 have h12 := Real.Gamma_mul_Gamma_one_sub s
 have hsin:sin (Real.pi*s) ≠ 0 := (q7 hs0 hs1).ne'
 have hpi:Real.pi ≠ 0 := pi_pos.ne'
 have hGs:Gamma s ≠ 0 := (Gamma_pos_of_pos hs0).ne'
 have hG1s:Gamma (1 - s) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
 have hGn:Gamma ((n:Q) / 2) ≠ 0 := (q5 hn).ne'
 have hpin:Real.pi^((n:Q) / 2) ≠ 0 := (rpp pi_pos _).ne'
 have hGs1:Gamma (s+1) = s*Gamma s := Real.Gamma_add_one hs0.ne'
 rw [hGs1]
 have h11:Gamma (1 - s) = Real.pi / (sin (Real.pi*s)*Gamma s) := by
  rw [eq_div_iff (mul_ne_zero hsin hGs)]
  have h1 := congr_arg (fun t => t*sin (Real.pi*s)) h12
  rw [div_mul_cancel₀ _ hsin] at h1
  linarith [h1]
 rw [h11]
 field_simp [hsin,hpi,hGs,hGn,hpin]
 exact div_self (by rwa [mul_comm])
lemma q14 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  s*normalization n s*q4 n s *
   (Gamma ((n:Q) / 2+s)*Gamma (1 - s) / (s*Gamma ((n:Q) / 2))) =
   q2 n s := by
 unfold normalization q4 q2
 have hGs1:Gamma (s+1) = s*Gamma s := Real.Gamma_add_one hs0.ne'
 rw [hGs1]
 have hG1s:Gamma (1 - s) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
 have hGn:Gamma ((n:Q) / 2) ≠ 0 := (q5 hn).ne'
 have hGns:Gamma ((n:Q) / 2+s) ≠ 0 := (q6 hn hs0).ne'
 have hpin:Real.pi^((n:Q) / 2) ≠ 0 := (rpp pi_pos _).ne'
 have hs0':s ≠ 0 := hs0.ne'
 field_simp [hG1s,hGn,hGns,hpin,hs0']
lemma q15 {a b:Q} (ha:0 < a) (hb:0 < b) :
  ∫ x in (0:Q)..1,x^(a - 1)*(1 - x)^(b - 1) =
   Gamma a*Gamma b / Gamma (a+b) := by
 have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a:ℂ)) (t := (b:ℂ))
  (by simpa using ha) (by simpa using hb)
 have h11:Complex.betaIntegral (a:ℂ) (b:ℂ) =
   ((∫ x in (0:Q)..1,x^(a - 1)*(1 - x)^(b - 1):Q):ℂ) := by
  unfold Complex.betaIntegral
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with x hx
  rw [uIoc_of_le (by norm_num:(0:Q) ≤ 1)] at hx
  have hx0:0 ≤ x := le_of_lt hx.1
  have hx1:0 ≤ 1 - x := sub_nonneg.mpr hx.2
  push_cast
  rw [Complex.ofReal_cpow hx0,Complex.ofReal_cpow hx1]
  simp
 rw [h11,Complex.Gamma_ofReal,Complex.Gamma_ofReal,← Complex.ofReal_add,
  Complex.Gamma_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul] at hC
 have hR:Gamma a*Gamma b =
   Gamma (a+b)*∫ x in (0:Q)..1,x^(a - 1)*(1 - x)^(b - 1) := by
  exact_mod_cast hC
 have hGab:Gamma (a+b) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
 field_simp [hGab]
 linarith
lemma q16 {a b:Q} (ha:0 < a) (hb:0 < b) :
  IntegrableOn (fun x:Q => x^(a - 1)*(1 - x)^(b - 1)) (Ioo 0 1) V := by
 have hC := Complex.betaIntegral_convergent (u := (a:ℂ)) (v := (b:ℂ))
  (by simpa using ha) (by simpa using hb)
 rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hC
 have hre:IntegrableOn (fun x:Q =>
   ((x:ℂ)^((a:ℂ) - 1)*(1 - (x:ℂ))^((b:ℂ) - 1)).re) (Ioo 0 1) V :=
  Complex.reCLM.integrable_comp hC
 refine hre.congr_fun (fun x hx => ?_) mIoo
 have hx0:0 ≤ x := hx.1.le
 have hx1:0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
 have h11:((x:ℂ)^((a:ℂ) - 1)*(1 - (x:ℂ))^((b:ℂ) - 1)) =
   (((x^(a - 1)*(1 - x)^(b - 1):Q)):ℂ) := by
  push_cast
  rw [Complex.ofReal_cpow hx0,Complex.ofReal_cpow hx1]
  simp
 dsimp only
 rw [h11,Complex.ofReal_re]
lemma q17 {a b:Q} (ha:0 < a) (hb:0 < b) :
  ∫ x in Ioo (0:Q) 1,x^(a - 1)*(1 - x)^(b - 1) =
   Gamma a*Gamma b / Gamma (a+b) := by
 rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num)]
 exact q15 ha hb
lemma q18 {n:ℕ} (hn:1 ≤ n) :
  (V:Measure (W n)).real (unitBall n) =
   Real.pi^((n:Q) / 2) / Gamma ((n:Q) / 2+1) := by
 have:Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
 unfold unitBall
 rw [Measure.real,EuclideanSpace.volume_ball]
 simp only [Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
 have hpos:0 ≤ √Real.pi^n / Gamma ((n:Q) / 2+1) := by
  have:0 < Gamma ((n:Q) / 2+1) := by
   apply Gamma_pos_of_pos
   have:(1:Q) ≤ (n:Q) := by exact_mod_cast hn
   linarith
  positivity
 rw [ENNReal.toReal_ofReal hpos]
 congr 1
 rw [Real.sqrt_eq_rpow,← rpow_natCast,← rpm pi_pos.le]
 ring_nf
lemma q19 (n:ℕ):Module.finrank Q (W n) = n := by
 simp [W]
lemma q20 {n:ℕ} (hn:1 ≤ n) :
  (n:Q)*(V:Measure (W n)).real (unitBall n) = q3 n := by
 rw [q18 hn]
 unfold q3
 have hn0:((n:Q) / 2) ≠ 0 := by
  have:(1:Q) ≤ (n:Q) := by exact_mod_cast hn
  linarith
 rw [Real.Gamma_add_one hn0]
 have hGn:Gamma ((n:Q) / 2) ≠ 0 := (q5 hn).ne'
 field_simp [hGn]
lemma q21 {n:ℕ} (hn:1 ≤ n) (f:Q -> Q) :
  ∫ x:W n,f ‖x‖ =
   q3 n*∫ r in Ioi (0:Q),r^(n - 1)*f r := by
 have:Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
 have:Nontrivial (W n) := by
  refine ⟨⟨0,EuclideanSpace.single ⟨0,by omega⟩ (1:Q),?_⟩⟩
  intro h
  have h0 := congr_arg (fun v:W n => v ⟨0,by omega⟩) h
  simp at h0
 rw [integral_fun_norm_addHaar (μ := (V:Measure (W n))) f]
 simp only [q19,smul_eq_mul,nsmul_eq_mul]
 rw [← mul_assoc]
 have h11:(V:Measure (W n)).real (ball (0:W n) 1) =
   (V:Measure (W n)).real (unitBall n) := rfl
 rw [h11,q20 hn]
lemma q22 {n:ℕ} (hn:1 ≤ n) (f:Q -> Q) :
  ∫ x in unitBall n,f ‖x‖ =
   q3 n*∫ r in Ioo (0:Q) 1,r^(n - 1)*f r := by
 have h1:∫ x in unitBall n,f ‖x‖ =
   ∫ x:W n,(if ‖x‖ < 1 then f ‖x‖ else 0) := by
  rw [← integral_indicator (by exact isOpen_ball.measurableSet)]
  congr 1; ext x
  simp [unitBall,Set.indicator,mem_ball]
 rw [h1,q21 hn (fun r => if r < 1 then f r else 0)]
 congr 1
 rw [← integral_indicator mIoo]
 rw [← integral_indicator measurableSet_Ioi]
 congr 1; ext r
 by_cases hr0:0 < r <;> by_cases hr1:r < 1 <;> simp [Set.indicator,hr0,hr1]
lemma q23 {n:ℕ} (hn:1 ≤ n) (f:Q -> Q) :
  ∫ x in {y:W n | 1 < ‖y‖},f ‖x‖ =
   q3 n*∫ r in Ioi (1:Q),r^(n - 1)*f r := by
 have h11:MeasurableSet {y:W n | 1 < ‖y‖} :=
  isOpen_lt continuous_const continuous_norm |>.measurableSet
 have h1:∫ x in {y:W n | 1 < ‖y‖},f ‖x‖ =
   ∫ x:W n,(if 1 < ‖x‖ then f ‖x‖ else 0) := by
  rw [← integral_indicator h11]
  rfl
 rw [h1,q21 hn (fun r => if 1 < r then f r else 0)]
 congr 1
 conv_lhs => rw [← integral_indicator measurableSet_Ioi]
 conv_rhs => rw [← integral_indicator measurableSet_Ioi]
 congr 1; ext r
 by_cases hr1:1 < r
 ·
  have hr0:0 < r := by linarith
  simp [Set.indicator,hr0,hr1]
 · simp [Set.indicator,hr1]
lemma q24 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) :
  ∫ r in Ioo (0:Q) 1,r^(n - 1)*(1 - r^2)^(s - 1) =
   (1 / 2:Q)*(Gamma ((n:Q) / 2)*Gamma s / Gamma ((n:Q) / 2+s)) := by
 have hsub:∫ u in Ioo (0:Q) 1,u^((n:Q) / 2 - 1)*(1 - u)^(s - 1) =
   ∫ r in Ioo (0:Q) 1,|2*r| * ((r^2)^((n:Q) / 2 - 1)*(1 - r^2)^(s - 1)) := by
  have himg:(fun r:Q => r^2) '' Ioo (0:Q) 1 = Ioo (0:Q) 1 := by
   ext u; constructor
   ·
    rintro ⟨r,⟨hr0,hr1⟩,rfl⟩
    exact ⟨sq_pos_of_pos hr0,by nlinarith⟩
   ·
    rintro ⟨hu0,hu1⟩
    refine ⟨sqrt u,⟨Real.sqrt_pos.mpr hu0,?_⟩,sq_sqrt hu0.le⟩
    have := Real.sqrt_lt_sqrt hu0.le hu1
    simpa using this
  conv_lhs => rw [← himg]
  have h11:∀ r ∈ Ioo (0:Q) 1,HasDerivWithinAt (fun x:Q => x^2) (2*r) (Ioo 0 1) r := by
   intro r _
   simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hinj:InjOn (fun r:Q => r^2) (Ioo (0:Q) 1) := by
   intro x hx y hy hxy
   have hx0:0 ≤ x := hx.1.le
   have hy0:0 ≤ y := hy.1.le
   nlinarith [sq_nonneg (x - y)]
  simpa [smul_eq_mul] using
   integral_image_eq_integral_abs_deriv_smul mIoo h11 hinj
    (fun u:Q => u^((n:Q) / 2 - 1)*(1 - u)^(s - 1))
 have h13:0 < (n:Q) / 2 := by
  have hn':(1:Q) ≤ (n:Q) := by exact_mod_cast hn
  linarith
 have hβ := q17 (a := (n:Q) / 2) (b := s) h13 hs0
 rw [hsub] at hβ
 have heq:∫ r in Ioo (0:Q) 1,|2*r| * ((r^2)^((n:Q) / 2 - 1)*(1 - r^2)^(s - 1)) =
   2*∫ r in Ioo (0:Q) 1,r^(n - 1)*(1 - r^2)^(s - 1) := by
  rw [← icm]
  refine sIc mIoo fun r hr => ?_
  have hr0:0 < r := hr.1
  rw [aP (by positivity)]
  have hpow:r*(r^2)^((n:Q) / 2 - 1) = r^(n - 1) := by
   rw [show r^2 = r^(2:Q) by norm_cast,← rpm hr0.le]
   have hexp:(2:Q)*((n:Q) / 2 - 1) = (n:Q) - 2 := by ring
   rw [hexp]
   conv_lhs => arg 1; rw [← rpow_one r]
   rw [← rpa hr0]
   have h12:(1:Q)+((n:Q) - 2) = ((n - 1:ℕ):Q) := by
    rw [Nat.cast_sub hn]; simp; ring
   rw [h12,rpow_natCast]
  calc
   2*r*((r^2)^((n:Q) / 2 - 1)*(1 - r^2)^(s - 1))
    = 2*(r*(r^2)^((n:Q) / 2 - 1)*(1 - r^2)^(s - 1)) := by ring
   _ = 2*(r^(n - 1)*(1 - r^2)^(s - 1)) := by rw [hpow]
 rw [heq] at hβ
 linarith
lemma q25 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) :
  ∫ w in unitBall n,(1 - ‖w‖^2)^(s - 1) = q4 n s := by
 rw [q22 hn (fun r => (1 - r^2)^(s - 1)),
  q24 hn hs0]
 unfold q3 q4
 have hGn:Gamma ((n:Q) / 2) ≠ 0 := (q5 hn).ne'
 field_simp [hGn]
lemma q26 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  ∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y = 1 := by
 have hpf:∀ y:W n,poisson s 0 y =
   q1 n s*((‖y‖^2 - 1)^s*‖y‖^n)⁻¹ := by
  intro y
  unfold poisson q1
  simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,mul_one,
   zero_sub,norm_neg,div_eq_mul_inv]
 calc
  ∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y
   = ∫ y in {y:W n | 1 < ‖y‖},
     q1 n s*((‖y‖^2 - 1)^s*‖y‖^n)⁻¹ := by
    refine sIc
     (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ => hpf y
  _ = q1 n s*∫ y in {y:W n | 1 < ‖y‖},
     ((‖y‖^2 - 1)^s*‖y‖^n)⁻¹ := icm _ _
  _ = q1 n s*(q3 n *
     ∫ r in Ioi (1:Q),r^(n - 1)*((r^2 - 1)^s*r^n)⁻¹) := by
    rw [q23 hn (fun r => ((r^2 - 1)^s*r^n)⁻¹)]
  _ = q1 n s*(q3 n*((1 / 2:Q)*(Real.pi / sin (Real.pi*s)))) := by
    congr 2
    have hsub:∫ u in Ioo (0:Q) 1,u^(s - 1)*(1 - u)^(-s) =
      ∫ r in Ioi (1:Q),|(-2:Q)*r^(-3:ℤ)| *
       ((r^(-2:ℤ))^(s - 1)*(1 - r^(-2:ℤ))^(-s)) := by
     have himg:(fun r:Q => r^(-2:ℤ)) '' Ioi (1:Q) = Ioo (0:Q) 1 := by
      ext u; constructor
      ·
       rintro ⟨r,hr,rfl⟩
       dsimp only
       have hr0:0 < r := by linarith [mem_Ioi.mp hr]
       have h1:1 < r^2 := by nlinarith [mem_Ioi.mp hr]
       rw [zpow_neg,zpow_ofNat]
       exact ⟨inv_pos.mpr (by positivity),inv_lt_one_of_one_lt₀ h1⟩
      ·
       rintro ⟨hu0,hu1⟩
       refine ⟨(sqrt u)⁻¹,?_,?_⟩
       ·
        rw [mem_Ioi]
        have hsu:sqrt u < 1 := by
         have := Real.sqrt_lt_sqrt hu0.le hu1; simpa using this
        exact one_lt_inv₀ (Real.sqrt_pos.mpr hu0) |>.mpr hsu
       ·
        dsimp only
        rw [zpow_neg,zpow_ofNat,inv_pow,inv_inv,sq_sqrt hu0.le]
     conv_lhs => rw [← himg]
     have h11:∀ r ∈ Ioi (1:Q),
       HasDerivWithinAt (fun x:Q => x^(-2:ℤ)) ((-2:Q)*r^(-3:ℤ)) (Ioi 1) r := by
      intro r hr
      have hr0:r ≠ 0 := by linarith [mem_Ioi.mp hr]
      simpa [sub_eq_add_neg] using (hasDerivAt_zpow (-2) r (Or.inl hr0)).hasDerivWithinAt
     have hinj:InjOn (fun r:Q => r^(-2:ℤ)) (Ioi (1:Q)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx1:1 < x := hx
      have hy1:1 < y := hy
      rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat,inv_inj] at hxy
      nlinarith [sq_nonneg (x - y)]
     simpa [smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h11 hinj
       (fun u:Q => u^(s - 1)*(1 - u)^(-s))
    have hβ := q17 (a := s) (b := 1 - s) hs0 (by linarith)
    rw [show s+(1 - s) = 1 by ring,Real.Gamma_one,div_one,
     Real.Gamma_mul_Gamma_one_sub] at hβ
    rw [show (1 - s - 1:Q) = -s by ring] at hβ
    rw [hsub] at hβ
    have heq:∫ r in Ioi (1:Q),|(-2:Q)*r^(-3:ℤ)| *
       ((r^(-2:ℤ))^(s - 1)*(1 - r^(-2:ℤ))^(-s)) =
      2*∫ r in Ioi (1:Q),r^(n - 1)*((r^2 - 1)^s*r^n)⁻¹ := by
     rw [← icm]
     refine sIc measurableSet_Ioi fun r hr => ?_
     have hr1:1 < r := hr
     have hr0:0 < r := by linarith
     have hr2:0 < r^2 - 1 := by nlinarith
     have habs : |(-2:Q)*r^(-3:ℤ)| = 2*r^(-3:ℤ) := by
      rw [abs_mul,abs_neg,aP (by norm_num),aP (zpow_pos hr0 _)]
     rw [habs]
     have h1:(r^(-2:ℤ))^(s - 1) = r^(2 - 2*s) := by
      rw [show r^(-2:ℤ) = r^(-2:Q) by norm_cast,← rpm hr0.le]
      congr 1; ring
     have h2:(1 - r^(-2:ℤ))^(-s) = (r^2 - 1)^(-s)*r^(2*s) := by
      have h13:1 - r^(-2:ℤ) = (r^2 - 1)*(r^2)⁻¹ := by
       rw [zpow_neg,zpow_ofNat]; field_simp [hr0.ne']
      rw [h13,mul_rpow hr2.le (by positivity)]
      congr 1
      rw [inv_rpow (by positivity),show r^2 = r^(2:Q) by norm_cast,
       ← rpm hr0.le,← rpn hr0.le]
      congr 1; ring
     rw [h1,h2]
     have h3:r^(-3:ℤ)*(r^(2 - 2*s)*((r^2 - 1)^(-s)*r^(2*s))) =
       r⁻¹*(r^2 - 1)^(-s) := by
      have hz:r^(-3:ℤ) = r^(-3:Q) := by norm_cast
      rw [hz]
      calc
       r^(-3:Q)*(r^(2 - 2*s)*((r^2 - 1)^(-s)*r^(2*s)))
        = (r^(-3:Q)*r^(2 - 2*s)*r^(2*s))*(r^2 - 1)^(-s) := by ring
       _ = r^(-3+(2 - 2*s)+2*s)*(r^2 - 1)^(-s) := by
         rw [← rpa hr0,← rpa hr0]
       _ = r⁻¹*(r^2 - 1)^(-s) := by
         rw [show (-3:Q)+(2 - 2*s)+2*s = -1 by ring,Real.rpow_neg_one]
     have h4:r^(n - 1)*((r^2 - 1)^s*r^n)⁻¹ = r⁻¹*(r^2 - 1)^(-s) := by
      rw [rpn hr2.le]
      have hpow:r^n = r^(n - 1)*r := by
       conv_lhs => rw [show n = n - 1+1 by omega,pow_succ]
      rw [hpow,mul_inv,mul_inv]
      have hne:r^(n - 1) ≠ 0 := pow_ne_zero _ hr0.ne'
      field_simp [hne,hr0.ne']
     rw [h4,mul_assoc,h3]
    rw [heq] at hβ
    linarith
  _ = 1 := by
    unfold q1 q3
    have hGn:Gamma ((n:Q) / 2) ≠ 0 := (q5 hn).ne'
    have hsin:sin (Real.pi*s) ≠ 0 := (q7 hs0 hs1).ne'
    have hpi:Real.pi ≠ 0 := pi_pos.ne'
    have hpin:Real.pi^((n:Q) / 2) ≠ 0 := (rpp pi_pos _).ne'
    have h12:Real.pi^((n:Q) / 2+1) = Real.pi^((n:Q) / 2)*Real.pi := by
     rw [rpa pi_pos,rpow_one]
    rw [h12]
    field_simp [hGn,hsin,hpi,hpin]
lemma q27 {p s:Q} (hp:0 < p) (hs0:0 < s) (hs1:s < 1) :
  ∫ u in Ioo (0:Q) 1,(1 - u^p)*u^(s - 1) / (1 - u)^(s+1) =
   Gamma (p+s)*Gamma (1 - s) / (s*Gamma p) := by
 have h17:∀ v ∈ Ioo (0:Q) 1,
   ∫ u in Ioo (0:Q) v,u^(s - 1) / (1 - u)^(s+1) =
    s⁻¹*(v / (1 - v))^s := by
  intro v hv
  have hv0:0 < v := hv.1
  have hv1:v < 1 := hv.2
  have h16:∀ u ∈ Ioo (0:Q) v,
    HasDerivAt (fun x:Q => s⁻¹*(x / (1 - x))^s)
     (u^(s - 1) / (1 - u)^(s+1)) u := by
   intro u hu
   have hu0:0 < u := hu.1
   have hu1:0 < 1 - u := by linarith [hu.2]
   have hdiv:HasDerivAt (fun x:Q => x / (1 - x)) (1 / (1 - u)^2) u := by
    have h := (hasDerivAt_id u).div ((hasDerivAt_const u (1:Q)).sub (hasDerivAt_id u)) hu1.ne'
    have h':HasDerivAt (fun x:Q => x / (1 - x))
      ((1*(1 - u) - u*(0 - 1)) / (1 - u)^2) u := h
    have heq:(1*(1 - u) - u*(0 - 1)) / (1 - u)^2 = 1 / (1 - u)^2 := by ring
    rwa [heq] at h'
   have hrp := (hdiv.rpow_const (p := s) (Or.inl (div_pos hu0 hu1).ne')).const_mul s⁻¹
   have heq:s⁻¹*(1 / (1 - u)^2*s*(u / (1 - u))^(s - 1)) =
     u^(s - 1) / (1 - u)^(s+1) := by
    rw [mdr hu0.le hu1.le]
    have h1u:(1 - u)^(s - 1)*(1 - u)^2 = (1 - u)^(s+1) := by
     rw [show (1 - u)^2 = (1 - u)^(2:Q) by norm_cast,← rpa hu1]
     congr 1; ring
    have hs0':s ≠ 0 := hs0.ne'
    field_simp [hs0',hu1.ne']
    rw [← h1u]; ring
   rwa [heq] at hrp
  have h15:ContinuousOn (fun x:Q => s⁻¹*(x / (1 - x))^s) (Icc 0 v) := by
   refine ContinuousOn.mul continuousOn_const ?_
   refine ContinuousOn.rpow_const ?_ (fun x _ => Or.inr hs0.le)
   refine continuousOn_id.div (continuousOn_const.sub continuousOn_id) ?_
   intro x hx; linarith [hx.2]
  have hint:IntervalIntegrable (fun u:Q => u^(s - 1) / (1 - u)^(s+1)) V 0 v := by
   rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv0.le]
   have hdom:IntegrableOn (fun u:Q => u^(s - 1)*(1 - v)^(-(s+1))) (Ioo 0 v) V := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hv0.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
   refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with u hu
   have hu0:0 < u := hu.1
   have h1u:0 < 1 - u := by linarith [hu.2]
   have h1v:0 < 1 - v := by linarith
   rw [nnn (div_nonneg (rp0 hu0.le _) (rp0 h1u.le _)),
    div_eq_mul_inv,rpn h1v.le]
   have hle:(1 - v)^(s+1) ≤ (1 - u)^(s+1) :=
    rpow_le_rpow h1v.le (by linarith [hu.2]) (by linarith)
   gcongr
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hv0.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv0.le h15
   (fun u hu => h16 u hu) hint
  rw [hftc]
  simp [zero_rpow hs0.ne']
 have h26:∫ v in Ioo (0:Q) 1,p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s) =
   Gamma (p+s)*Gamma (1 - s) / (s*Gamma p) := by
  have heq:∫ v in Ioo (0:Q) 1,p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s) =
    (p / s)*∫ v in Ioo (0:Q) 1,v^(p+s - 1)*(1 - v)^((1 - s) - 1) := by
   rw [← icm]
   refine sIc mIoo fun v hv => ?_
   have hv0:0 < v := hv.1
   have h1v:0 < 1 - v := by linarith [hv.2]
   rw [mdr hv0.le h1v.le,show (1 - s - 1:Q) = -s by ring,
    rpn h1v.le]
   have hvp:v^(p - 1)*v^s = v^(p+s - 1) := by
    rw [← rpa hv0]; congr 1; ring
   calc
    p*v^(p - 1)*(s⁻¹*(v^s / (1 - v)^s))
     = (p / s)*((v^(p - 1)*v^s)*((1 - v)^s)⁻¹) := by ring
    _ = (p / s)*(v^(p+s - 1)*((1 - v)^s)⁻¹) := by rw [hvp]
  rw [heq,q17 (by linarith) (by linarith)]
  rw [show p+s+(1 - s) = p+1 by ring,Real.Gamma_add_one hp.ne']
  have hp0:p ≠ 0 := hp.ne'
  have hs0':s ≠ 0 := hs0.ne'
  have hGp:Gamma p ≠ 0 := (Gamma_pos_of_pos hp).ne'
  field_simp [hp0,hs0',hGp]
 rw [← h26]
 let F:Q × Q -> Q := fun x =>
  if x.1 < x.2 then p*x.2^(p - 1)*(x.1^(s - 1) / (1 - x.1)^(s+1)) else 0
 have h12:∀ x ∈ Ioo (0:Q) 1 ×ˢ Ioo (0:Q) 1,0 ≤ F x := by
  intro ⟨u,v⟩ ⟨hu,hv⟩
  dsimp only [F]
  split_ifs
  ·
   have hu0:0 < u := hu.1
   have h1u:0 < 1 - u := by linarith [hu.2]
   have hv0:0 < v := hv.1
   positivity
  · exact le_rfl
 have h11:Measurable F := by
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
  fun_prop
 have h29:∫⁻ u in Ioo (0:Q) 1,∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) =
   ∫⁻ v in Ioo (0:Q) 1,∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) :=
  lintegral_lintegral_swap (h11.ennreal_ofReal.aemeasurable)
 have h22:∀ u ∈ Ioo (0:Q) 1,
   ∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) =
    ENNReal.ofReal ((1 - u^p)*u^(s - 1) / (1 - u)^(s+1)) := by
  intro u hu
  have hu0:0 < u := hu.1
  have hu1:u < 1 := hu.2
  have h1u:0 < 1 - u := by linarith
  have hc:∫ v in Ioo u 1,p*v^(p - 1) = 1 - u^p := by
   rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu1.le]
   have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := 1)
    (f := fun x:Q => x^p) (f' := fun x:Q => p*x^(p - 1))
    (fun x hx => by
     rw [uIcc_of_le hu1.le] at hx
     exact hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
    (by
     refine ContinuousOn.intervalIntegrable ?_
     rw [uIcc_of_le hu1.le]
     exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
      Or.inl (show x ≠ 0 by linarith [hx.1])))
   rw [hftc,one_rpow]
  have h28:∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) =
    ∫⁻ v in Ioo u 1,ENNReal.ofReal (p*v^(p - 1)*(u^(s - 1) / (1 - u)^(s+1))) := by
   rw [← lintegral_indicator mIoo,
    ← lintegral_indicator mIoo]
   congr 1; ext v
   by_cases h1:v ∈ Ioo (0:Q) 1 <;> by_cases h2:u < v
   · simp [Set.indicator,F,h1,h2,h1.2]
   · simp [Set.indicator,F,h1,h2]
   ·
    have:v ∉ Ioo u 1 := fun hv => h1 ⟨lt_trans hu0 hv.1,hv.2⟩
    simp [Set.indicator,h1,this]
   ·
    have:v ∉ Ioo u 1 := fun hv => h1 ⟨lt_trans hu0 hv.1,hv.2⟩
    simp [Set.indicator,h1,this]
  rw [h28]
  have h14:0 ≤ u^(s - 1) / (1 - u)^(s+1) := by positivity
  have hmul:∫⁻ v in Ioo u 1,ENNReal.ofReal (p*v^(p - 1)*(u^(s - 1) / (1 - u)^(s+1))) =
    (∫⁻ v in Ioo u 1,ENNReal.ofReal (p*v^(p - 1))) *
     ENNReal.ofReal (u^(s - 1) / (1 - u)^(s+1)) := by
   rw [← lintegral_mul_const _ (by fun_prop)]
   refine setLIntegral_congr_fun mIoo fun v hv => ?_
   rw [ENNReal.ofReal_mul (by have:0 < v := lt_trans hu0 hv.1; positivity)]
  rw [hmul]
  have h19:IntegrableOn (fun v:Q => p*v^(p - 1)) (Ioo u 1) V := by
   rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hu1.le]
   refine ContinuousOn.intervalIntegrable ?_
   rw [uIcc_of_le hu1.le]
   exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
    Or.inl (show x ≠ 0 by linarith [hx.1]))
  rw [← ofReal_integral_eq_lintegral_ofReal h19
   (aem mIoo fun v hv => by
    show 0 ≤ p*v^(p - 1)
    have:0 < v := lt_trans hu0 hv.1; positivity),
   hc,← ENNReal.ofReal_mul (by
    have:u^p ≤ 1 := rpow_le_one hu0.le hu1.le hp.le; linarith)]
  congr 1; ring
 have h27:∀ v ∈ Ioo (0:Q) 1,
   ∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) =
    ENNReal.ofReal (p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s)) := by
  intro v hv
  have hv0:0 < v := hv.1
  have hv1:v < 1 := hv.2
  have h28:∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) =
    ∫⁻ u in Ioo (0:Q) v,ENNReal.ofReal (p*v^(p - 1)*(u^(s - 1) / (1 - u)^(s+1))) := by
   rw [← lintegral_indicator mIoo,
    ← lintegral_indicator mIoo]
   congr 1; ext u
   by_cases h1:u ∈ Ioo (0:Q) 1 <;> by_cases h2:u < v
   · simp [Set.indicator,F,h1,h2,h1.1]
   · simp [Set.indicator,F,h1,h2]
   ·
    have:u ∉ Ioo (0:Q) v := fun hu => h1 ⟨hu.1,lt_trans hu.2 hv1⟩
    simp [Set.indicator,h1,this]
   ·
    have:u ∉ Ioo (0:Q) v := fun hu => h1 ⟨hu.1,lt_trans hu.2 hv1⟩
    simp [Set.indicator,h1,this]
  rw [h28]
  have hmul:∫⁻ u in Ioo (0:Q) v,
     ENNReal.ofReal (p*v^(p - 1)*(u^(s - 1) / (1 - u)^(s+1))) =
    ENNReal.ofReal (p*v^(p - 1)) *
     ∫⁻ u in Ioo (0:Q) v,ENNReal.ofReal (u^(s - 1) / (1 - u)^(s+1)) := by
   rw [← lintegral_const_mul _ (by fun_prop)]
   refine setLIntegral_congr_fun mIoo fun u hu => ?_
   rw [ENNReal.ofReal_mul (by positivity)]
  rw [hmul]
  have h21:IntegrableOn (fun u:Q => u^(s - 1) / (1 - u)^(s+1)) (Ioo 0 v) V := by
   have hdom:IntegrableOn (fun u:Q => u^(s - 1)*(1 - v)^(-(s+1))) (Ioo 0 v) V := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hv0.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
   refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with u hu
   have hu0:0 < u := hu.1
   have h1u:0 < 1 - u := by linarith [hu.2]
   have h1v:0 < 1 - v := by linarith
   rw [nnn (div_nonneg (rp0 hu0.le _) (rp0 h1u.le _)),
    div_eq_mul_inv,rpn h1v.le]
   have hle:(1 - v)^(s+1) ≤ (1 - u)^(s+1) :=
    rpow_le_rpow h1v.le (by linarith [hu.2]) (by linarith)
   gcongr
  rw [← ofReal_integral_eq_lintegral_ofReal h21
   (aem mIoo fun u hu => by
    show 0 ≤ u^(s - 1) / (1 - u)^(s+1)
    have hu0:0 < u := hu.1
    have h1u:0 < 1 - u := by linarith [hu.2]
    positivity),
   h17 v hv,← ENNReal.ofReal_mul (by positivity)]
 have h23 :
   ∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal ((1 - u^p)*u^(s - 1) / (1 - u)^(s+1)) =
   ∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal (p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s)) := by
  calc
   ∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal ((1 - u^p)*u^(s - 1) / (1 - u)^(s+1))
    = ∫⁻ u in Ioo (0:Q) 1,∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) :=
     (setLIntegral_congr_fun mIoo h22).symm
   _ = ∫⁻ v in Ioo (0:Q) 1,∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal (F (u,v)) := h29
   _ = ∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal (p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s)) :=
     setLIntegral_congr_fun mIoo h27
 have h20:IntegrableOn (fun v:Q => p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s))
   (Ioo 0 1) V := by
  have hβ:IntegrableOn (fun v:Q => (p / s)*(v^(p+s - 1)*(1 - v)^(1 - s - 1)))
    (Ioo 0 1) V :=
   (q16 (a := p+s) (b := 1 - s) (by linarith) (by linarith)).const_mul (p / s)
  refine hβ.congr_fun (fun v hv => ?_) mIoo
  have hv0:0 < v := hv.1
  have h1v:0 < 1 - v := by linarith [hv.2]
  dsimp only
  rw [mdr hv0.le h1v.le,show (1 - s - 1:Q) = -s by ring,rpn h1v.le]
  have hvp:v^(p - 1)*v^s = v^(p+s - 1) := by
   rw [← rpa hv0]; congr 1; ring
  calc
   (p / s)*(v^(p+s - 1)*((1 - v)^s)⁻¹)
    = (p / s)*((v^(p - 1)*v^s)*((1 - v)^s)⁻¹) := by rw [hvp]
   _ = p*v^(p - 1)*(s⁻¹*(v^s / (1 - v)^s)) := by ring
 have h24:∀ u ∈ Ioo (0:Q) 1,0 ≤ (1 - u^p)*u^(s - 1) / (1 - u)^(s+1) := by
  intro u hu
  have hup:u^p ≤ 1 := rpow_le_one hu.1.le hu.2.le hp.le
  have h1u:0 < 1 - u := by linarith [hu.2]
  have hu0:0 < u := hu.1
  have h1:0 ≤ 1 - u^p := by linarith
  positivity
 have h25:∀ v ∈ Ioo (0:Q) 1,0 ≤ p*v^(p - 1)*(s⁻¹*(v / (1 - v))^s) := by
  intro v hv
  have hv0:0 < v := hv.1
  have h1v:0 < 1 - v := by linarith [hv.2]
  positivity
 have h18:IntegrableOn (fun u:Q => (1 - u^p)*u^(s - 1) / (1 - u)^(s+1))
   (Ioo 0 1) V := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop),?_⟩
  rw [hasFiniteIntegral_iff_ofReal
   (aem mIoo fun u hu => show 0 ≤ _ from h24 u hu)]
  rw [h23]
  exact (hasFiniteIntegral_iff_ofReal
   (aem mIoo fun v hv => show 0 ≤ _ from h25 v hv)).mp h20.2
 have h13 := congr_arg ENNReal.toReal h23
 rw [← ofReal_integral_eq_lintegral_ofReal h18
   (aem mIoo fun u hu => show 0 ≤ _ from h24 u hu),
  ← ofReal_integral_eq_lintegral_ofReal h20
   (aem mIoo fun v hv => show 0 ≤ _ from h25 v hv),
  ENNReal.toReal_ofReal (integral_nonneg_of_ae
   (aem mIoo fun u hu => show 0 ≤ _ from h24 u hu)),
  ENNReal.toReal_ofReal (integral_nonneg_of_ae
   (aem mIoo fun v hv => show 0 ≤ _ from h25 v hv))] at h13
 exact h13
def q28 {n:ℕ} (c:W n) (Rsq:Q) (z:W n):W n :=
 c+(Rsq / ‖z - c‖^2) • (z - c)
def q29 {n:ℕ} (z:W n):W n :=
 q28 0 1 z
def q30 {n:ℕ} (a:W n):W n -> W n :=
 q28 ((‖a‖^2)⁻¹ • a) ((1 - ‖a‖^2) / ‖a‖^2)
lemma q31 {n:ℕ} (c:W n) (Rsq:Q) (z:W n) :
  q28 c Rsq z - c = (Rsq / ‖z - c‖^2) • (z - c) := by
 simp [q28]
lemma q32 {n:ℕ} {c:W n} {Rsq:Q} (hR:0 < Rsq)
  {z:W n} (hz:z ≠ c) :
  ‖q28 c Rsq z - c‖ = Rsq / ‖z - c‖ := by
 have hzc:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
 rw [q31,norm_smul,nnn (by positivity)]
 field_simp [hzc.ne']
lemma q33 {n:ℕ} {c:W n} {Rsq:Q} (hR:0 < Rsq)
  {z:W n} (hz:z ≠ c) :
  q28 c Rsq (q28 c Rsq z) = z := by
 have hzc:‖z - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
 have hn := q32 hR hz
 unfold q28
 simp only [add_sub_cancel_left]
 rw [show ‖(Rsq / ‖z - c‖^2) • (z - c)‖ = Rsq / ‖z - c‖ by
  simpa [q28] using hn]
 rw [smul_smul]
 have h11:Rsq / (Rsq / ‖z - c‖)^2*(Rsq / ‖z - c‖^2) = 1 := by
  field_simp [hR.ne',hzc]
 rw [h11,one_smul,add_sub_cancel]
lemma q34 {n:ℕ} {c:W n} {Rsq:Q} (hR:0 < Rsq)
  {z w:W n} (hz:z ≠ c) (hw:w ≠ c) :
  ‖q28 c Rsq z - q28 c Rsq w‖^2 =
   Rsq^2*‖z - w‖^2 / (‖z - c‖^2*‖w - c‖^2) := by
 have hzc:‖z - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
 have hwc:‖w - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
 set u := z - c
 set v := w - c
 have h11:q28 c Rsq z - q28 c Rsq w =
   (Rsq / ‖u‖^2) • u - (Rsq / ‖v‖^2) • v := by
  unfold q28; abel
 rw [h11,norm_sub_sq_real,norm_smul,norm_smul,
  nnn (by positivity),nnn (by positivity),
  real_inner_smul_left,real_inner_smul_right]
 have huv:‖z - w‖^2 = ‖u‖^2 - 2*@inner Q _ _ u v+‖v‖^2 := by
  have:z - w = u - v := by simp [u,v]
  rw [this,norm_sub_sq_real]
 rw [huv]
 field_simp [hzc,hwc]
 ring
lemma q35 {n:ℕ} {c:W n} {Rsq:Q} (hR:0 < Rsq)
  {z w:W n} (hz:z ≠ c) (hw:w ≠ c) :
  ‖q28 c Rsq z - q28 c Rsq w‖ =
   Rsq*‖z - w‖ / (‖z - c‖*‖w - c‖) := by
 have hsq := q34 hR hz hw
 have hzc:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
 have hwc:0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
 have h1:0 ≤ ‖q28 c Rsq z - q28 c Rsq w‖ := norm_nonneg _
 have h2:0 ≤ Rsq*‖z - w‖ / (‖z - c‖*‖w - c‖) := by positivity
 nlinarith [sq_nonneg (‖q28 c Rsq z - q28 c Rsq w‖ -
  Rsq*‖z - w‖ / (‖z - c‖*‖w - c‖)),
  show (Rsq*‖z - w‖ / (‖z - c‖*‖w - c‖))^2 =
   Rsq^2*‖z - w‖^2 / (‖z - c‖^2*‖w - c‖^2) by ring]
lemma q36 {n:ℕ} {c:W n} {Rsq:Q}
  (horth:Rsq = ‖c‖^2 - 1) {z:W n} (hz:z ≠ c) :
  1 - ‖q28 c Rsq z‖^2 = Rsq*(1 - ‖z‖^2) / ‖z - c‖^2 := by
 have hzc:‖z - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
 set u := z - c
 have h11:z = c+u := by simp [u]
 have hnz:‖z‖^2 = ‖c‖^2+2*@inner Q _ _ c u+‖u‖^2 := by
  rw [h11,norm_add_sq_real]
 unfold q28
 change 1 - ‖c+(Rsq / ‖u‖^2) • u‖^2 = Rsq*(1 - ‖z‖^2) / ‖u‖^2
 rw [norm_add_sq_real,norm_smul,nab,real_inner_smul_right,hnz,horth]
 rw [mul_pow,sq_abs]
 field_simp [hzc]
 ring
def q37 {n:ℕ} (c:W n) (Rsq:Q) (z:W n):W n →L[Q] W n :=
 let u := z - c
 (Rsq / ‖u‖^2) •
  (ContinuousLinearMap.id Q (W n) -
   (2 / ‖u‖^2) • (innerSL Q u).smulRight u)
lemma q38 {n:ℕ} (c:W n) (Rsq:Q) {z:W n} (hz:z ≠ c) :
  HasFDerivAt (q28 c Rsq) (q37 c Rsq z) z := by
 set u := z - c
 have hu:u ≠ 0 := sub_ne_zero.mpr hz
 have hnu:‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
 have hsub:HasFDerivAt (fun w:W n => w - c) (ContinuousLinearMap.id Q (W n)) z :=
  (hasFDerivAt_id z).sub_const c
 have hnsq:HasFDerivAt (fun w:W n => ‖w - c‖^2) ((2:Q) • innerSL Q u) z := by
  have h1 := hsub.inner Q hsub
  have hfun:(fun w:W n => @inner Q _ _ (w - c) (w - c)) =
    (fun w:W n => ‖w - c‖^2) := by
   ext w; exact real_inner_self_eq_norm_sq (w - c)
  rw [hfun] at h1
  have hder:fderivInnerCLM Q (z - c,z - c) ∘L
    (ContinuousLinearMap.id Q (W n)).prod (ContinuousLinearMap.id Q (W n)) =
    (2:Q) • innerSL Q u := by
   apply ContinuousLinearMap.ext; intro v
   simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,fderivInnerCLM_apply,FunLike.coe_smul,Pi.smul_apply,
    innerSL_apply_apply,real_inner_comm,smul_eq_mul]
   ring
  rwa [hder] at h1
 have hinv:HasFDerivAt (fun w:W n => Rsq / ‖w - c‖^2)
   ((-Rsq / (‖u‖^2)^2) • ((2:Q) • innerSL Q u)) z := by
  have h1:HasFDerivAt (fun w:W n => Rsq*(‖w - c‖^2)⁻¹)
    (Rsq • (-((‖u‖^2)^2)⁻¹) • (2:Q) • innerSL Q u) z :=
   ((hasDerivAt_inv (pow_ne_zero 2 hnu)).comp_hasFDerivAt z hnsq).const_mul Rsq
  have hfun:(fun w:W n => Rsq*(‖w - c‖^2)⁻¹) =
    (fun w:W n => Rsq / ‖w - c‖^2) := by
   ext w; rw [div_eq_mul_inv]
  rw [hfun] at h1
  have hder:Rsq • (-((‖u‖^2)^2)⁻¹) • (2:Q) • innerSL Q u =
    (-Rsq / (‖u‖^2)^2) • ((2:Q) • innerSL Q u) := by
   apply ContinuousLinearMap.ext; intro v
   simp only [FunLike.coe_smul,Pi.smul_apply,innerSL_apply_apply,smul_eq_mul]
   ring
  rwa [hder] at h1
 have h11 := hinv.smul hsub
 have hadd := (hasFDerivAt_const c z).add h11
 have hder:(0:W n →L[Q] W n) +
   ((Rsq / ‖z - c‖^2) • ContinuousLinearMap.id Q (W n) +
    ((-Rsq / (‖u‖^2)^2) • ((2:Q) • innerSL Q u)).smulRight (z - c)) =
   q37 c Rsq z := by
  apply ContinuousLinearMap.ext; intro v
  ext i
  simp only [q37,zero_add,FunLike.coe_add,FunLike.coe_smul,FunLike.coe_sub,
   ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
   Pi.add_apply,Pi.smul_apply,Pi.sub_apply,PiLp.add_apply,PiLp.smul_apply,
   PiLp.sub_apply,smul_eq_mul,u]
  ring
 simpa [q28] using hder ▸ hadd
lemma q39 {n:ℕ} (c:W n) {Rsq:Q} (hR:0 < Rsq)
  {z:W n} (hz:z ≠ c) :
  |(q37 c Rsq z).det| = (Rsq / ‖z - c‖^2)^n := by
 set u := z - c
 have hu:u ≠ 0 := sub_ne_zero.mpr hz
 have hnu:‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
 set ref:W n →L[Q] W n :=
  ContinuousLinearMap.id Q (W n) - (2 / ‖u‖^2) • (innerSL Q u).smulRight u
 have h14:ref.comp ref = ContinuousLinearMap.id Q (W n) := by
  apply ContinuousLinearMap.ext; intro v
  simp only [ref,ContinuousLinearMap.comp_apply,FunLike.coe_sub,FunLike.coe_smul,
   ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
   Pi.sub_apply,Pi.smul_apply]
  rw [inner_sub_right,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq,
   smul_smul,smul_smul]
  have h11:2 / ‖u‖^2*(@inner Q _ _ u v - 2 / ‖u‖^2*(@inner Q _ _ u v*‖u‖^2)) =
    -(2 / ‖u‖^2*@inner Q _ _ u v) := by
   field_simp [hnu]; ring
  rw [h11,neg_smul,sub_neg_eq_add,sub_add_cancel]
 have h13:ref.det^2 = 1 := by
  have h := congr_arg ContinuousLinearMap.det h14
  change LinearMap.det (ref.toLinearMap.comp ref.toLinearMap) = LinearMap.det LinearMap.id at h
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  change ref.det*ref.det = 1 at h
  nlinarith
 have h12 : |ref.det| = 1 := by
  have h := sq_abs ref.det
  rw [h13] at h
  nlinarith [abs_nonneg ref.det]
 have hdet:(q37 c Rsq z).det = (Rsq / ‖u‖^2)^n*ref.det := by
  change LinearMap.det ((Rsq / ‖u‖^2) • ref.toLinearMap) = _
  rw [LinearMap.det_smul,q19]
 rw [hdet,abs_mul,h12,mul_one,aP (pow_pos (by positivity) _)]
lemma q40 {n:ℕ} {c:W n} {Rsq:Q} (hR:0 < Rsq)
  {s:Set (W n)} (hs:MeasurableSet s) (hc:c ∉ s) (g:W n -> Q) :
  ∫ y in q28 c Rsq '' s,g y =
   ∫ z in s,(Rsq / ‖z - c‖^2)^n*g (q28 c Rsq z) := by
 have h11:∀ z ∈ s,HasFDerivWithinAt (q28 c Rsq) (q37 c Rsq z) s z :=
  fun z hz => (q38 c Rsq (fun h => hc (h ▸ hz))).hasFDerivWithinAt
 have hinj:InjOn (q28 c Rsq) s := by
  intro x hx y hy hxy
  have hx':x ≠ c := fun h => hc (h ▸ hx)
  have hy':y ≠ c := fun h => hc (h ▸ hy)
  have := congr_arg (q28 c Rsq) hxy
  rwa [q33 hR hx',q33 hR hy'] at this
 rw [integral_image_eq_integral_abs_det_fderiv_smul V hs h11 hinj g]
 refine sIc hs fun z hz => ?_
 rw [smul_eq_mul,q39 c hR (fun h => hc (h ▸ hz))]
lemma q41 {n:ℕ} {a:W n} (ha0:a ≠ 0) (ha1:‖a‖ < 1) :
  q30 a '' unitBall n = unitBall n := by
 set c := (‖a‖^2)⁻¹ • a
 set Rsq := (1 - ‖a‖^2) / ‖a‖^2
 have hna:0 < ‖a‖ := norm_pos_iff.mpr ha0
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hna)
 have hnc:‖c‖ = ‖a‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖a‖^2)⁻¹)]
  field_simp [hna.ne']
 have h12:Rsq = ‖c‖^2 - 1 := by
  rw [hnc]; dsimp only [Rsq]; field_simp [hna.ne']
 have h11:∀ z ∈ unitBall n,z ≠ c := by
  intro z hz hzc
  have h1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
  rw [hzc,hnc] at h1
  have:1 < ‖a‖⁻¹ := one_lt_inv₀ hna |>.mpr ha1
  linarith
 have hmap:∀ z ∈ unitBall n,q30 a z ∈ unitBall n := by
  intro z hz
  have h1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
  have heq := q36 h12 (h11 z hz)
  have hpos:0 < 1 - ‖q30 a z‖^2 := by
   change 0 < 1 - ‖q28 c Rsq z‖^2
   rw [heq]
   have hzc:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h11 z hz))
   have h1z:0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
   positivity
  show ‖q30 a z - 0‖ < 1
  rw [sub_zero]
  nlinarith [norm_nonneg (q30 a z)]
 ext y; constructor
 · rintro ⟨z,hz,rfl⟩; exact hmap z hz
 ·
  intro hy
  refine ⟨q30 a y,hmap y hy,q33 hR (h11 y hy)⟩
lemma q42 {n:ℕ} {a:W n} (ha0:a ≠ 0) :
  q30 a 0 = a := by
 have hna:‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
 unfold q30 q28
 simp only [zero_sub,norm_neg,smul_neg,norm_smul,
  nnn (by positivity:0 ≤ (‖a‖^2)⁻¹)]
 rw [smul_smul,← sub_eq_add_neg,← sub_smul]
 have h11:(‖a‖^2)⁻¹ - (1 - ‖a‖^2) / ‖a‖^2 / ((‖a‖^2)⁻¹*‖a‖)^2*(‖a‖^2)⁻¹ = 1 := by
  field_simp [hna]; ring
 rw [h11,one_smul]
def q43 (n:ℕ) (t:Q):Q :=
 (1 - t^2)^(((n:Q) - 3) / 2)
def q44 (n:ℕ) (u t:Q):Q :=
 (1 - 2*u*t+u^2)^((2 - (n:Q)) / 2)
def q45 (n:ℕ) (u t:Q):Q :=
 ((n:Q) - 2)*(t - u)*(1 - 2*u*t+u^2)^(-(n:Q) / 2)
def q46 (n:ℕ) (u t:Q):Q :=
 ((n:Q) - 2)*u^(n - 2)*(1 - 2*u*t+u^2)^(-(n:Q) / 2 - 1) *
  (((n:Q) - 1)*(t - u)*(1 - 2*u*t+u^2) -
   u*(1 - 2*u*t+u^2)+(n:Q)*u*(t - u)^2)
lemma q47 {u t:Q} (hu0:0 ≤ u) (ht1:t ≤ 1) :
  (1 - u)^2 ≤ 1 - 2*u*t+u^2 := by
 nlinarith
lemma q48 {r0 u t:Q} (hr0:r0 ≤ 1) (hu:u ∈ Ioo (-r0) r0) (ht:t ∈ Icc (-1:Q) 1) :
  (1 - r0)^2 ≤ 1 - 2*u*t+u^2 := by
 have hau : |u| ≤ r0 := abs_le.mpr ⟨hu.1.le,hu.2.le⟩
 have hat : |t| ≤ 1 := abs_le.mpr ht
 have hut:u*t ≤ |u| := by
  calc
   u*t ≤ |u*t| := le_abs_self _
   _ = |u| * |t| := abs_mul u t
   _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hat (abs_nonneg u)
   _ = |u| := mul_one _
 have hu2:u^2 = |u| ^ 2 := (sq_abs u).symm
 nlinarith [sq_nonneg (r0 - |u|)]
lemma q49 {n:ℕ} (hn:3 ≤ n) {u:Q} (hu:u ∈ Ioo (0:Q) 1) :
  HasDerivAt (fun x => ∫ t in Ioo (-1:Q) 1,q43 n t*q44 n x t)
   (∫ t in Ioo (-1:Q) 1,q43 n t*q45 n u t) u := by
 have hnR:(3:Q) ≤ (n:Q) := by exact_mod_cast hn
 have hn2:(0:Q) < (n:Q) - 2 := by linarith
 set r := (1+u) / 2
 have hr1:r < 1 := by dsimp [r]; linarith [hu.2]
 have h1r:0 < (1 - r)^2 := sq_pos_of_pos (by linarith)
 set ε := min (u / 2) ((1 - u) / 2)
 have hε:0 < ε := lt_min (by linarith [hu.1]) (by linarith [hu.2])
 have h12:ball u ε ⊆ Ioo (0:Q) r := by
  intro x hx
  rw [mem_ball,Real.dist_eq,abs_lt] at hx
  exact ⟨by linarith [min_le_left (u / 2) ((1 - u) / 2),hu.1],
   by dsimp [r]; linarith [min_le_right (u / 2) ((1 - u) / 2)]⟩
 let bound:Q -> Q := fun _ => ((n:Q) - 2)*2*((1 - r)^2)^(-(n:Q) / 2)
 have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V.restrict (Ioo (-1:Q) 1))
  (F := fun x t => q43 n t*q44 n x t)
  (F' := fun x t => q43 n t*q45 n x t) (x₀ := u)
  (s := ball u ε) (bound := bound)
  (Metric.ball_mem_nhds u hε)
  (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by unfold q43 q44; fun_prop))
  (by
   have h13:IntegrableOn (fun _:Q => ((1 - r)^2)^((2 - (n:Q)) / 2))
     (Ioo (-1:Q) 1) V := integrableOn_const (by simp)
   refine h13.mono' (Measurable.aestronglyMeasurable (by unfold q43 q44; fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with t ht
   have hle := q47 hu.1.le ht.2.le
   have h1ru:(1 - r)^2 ≤ (1 - u)^2 := by dsimp [r]; nlinarith [hu.2]
   have hqp:0 < 1 - 2*u*t+u^2 := lt_of_lt_of_le h1r (le_trans h1ru hle)
   have hwnn:0 ≤ q43 n t := rp0 (by nlinarith [ht.1,ht.2]) _
   have hwle:q43 n t ≤ 1 := rpow_le_one (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
   dsimp only [q44]
   rw [nnn (mul_nonneg hwnn (rp0 hqp.le _))]
   calc
    q43 n t*(1 - 2*u*t+u^2)^((2 - (n:Q)) / 2) ≤
      1*(1 - 2*u*t+u^2)^((2 - (n:Q)) / 2) :=
      mul_le_mul_of_nonneg_right hwle (rp0 hqp.le _)
    _ = (1 - 2*u*t+u^2)^((2 - (n:Q)) / 2) := one_mul _
    _ ≤ ((1 - r)^2)^((2 - (n:Q)) / 2) :=
      rpnp h1r (le_trans h1ru hle) (by linarith))
  (Measurable.aestronglyMeasurable (by unfold q43 q45; fun_prop))
  (aem mIoo fun t ht x hx => by
   have hxr := h12 hx
   have hle := q47 hxr.1.le ht.2.le
   have h1rx:(1 - r)^2 ≤ (1 - x)^2 := by nlinarith [hxr.2]
   have hqp:0 < 1 - 2*x*t+x^2 := lt_of_lt_of_le h1r (le_trans h1rx hle)
   have hwnn:0 ≤ q43 n t := rp0 (by nlinarith [ht.1,ht.2]) _
   have hwle:q43 n t ≤ 1 := rpow_le_one (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
   rw [nab,abs_mul,aN hwnn]
   have h11 : |q45 n x t| ≤ bound t := by
    dsimp only [q45,bound]
    rw [abs_mul,abs_mul,aP hn2,aN (rp0 hqp.le _)]
    have htx : |t - x| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hxr.1,hxr.2]
    have hpow := rpnp h1r (le_trans h1rx hle) (by linarith:-(n:Q) / 2 ≤ 0)
    exact mul_le_mul (by nlinarith) hpow (rp0 hqp.le _) (by positivity)
   calc
    q43 n t * |q45 n x t| ≤ 1*bound t :=
      mul_le_mul hwle h11 (abs_nonneg _) zero_le_one
    _ = bound t := one_mul _)
  (integrableOn_const (by simp))
  (aem mIoo fun t ht x hx => by
   have hxr := h12 hx
   have hle := q47 hxr.1.le ht.2.le
   have h1rx:(1 - r)^2 ≤ (1 - x)^2 := by nlinarith [hxr.2]
   have hqp:0 < 1 - 2*x*t+x^2 := lt_of_lt_of_le h1r (le_trans h1rx hle)
   have h14:HasDerivAt (fun y => 1 - 2*y*t+y^2) (-2*t+2*x) x := by
    have h1:HasDerivAt (fun y => 1 - 2*y*t+y^2)
      ((0 - 2*1*t)+(2:ℕ)*x^(2 - 1)) x :=
     ((hasDerivAt_const x (1:Q)).sub (((hasDerivAt_id x).const_mul 2).mul_const t)).add
      (hasDerivAt_pow 2 x)
    exact h1.congr_deriv (by simp)
   have hrp := (h14.rpow_const (p := (2 - (n:Q)) / 2) (Or.inl hqp.ne')).const_mul (q43 n t)
   exact hrp.congr_deriv (by
    dsimp only [q45]
    rw [show (2 - (n:Q)) / 2 - 1 = -(n:Q) / 2 by ring]; ring))
 exact hdom.2
lemma q50 {n:ℕ} (hn:3 ≤ n) {u:Q} (hu:u ∈ Ioo (0:Q) 1) :
  HasDerivAt (fun x => x^(n - 1)*∫ t in Ioo (-1:Q) 1,q43 n t*q45 n x t)
   (∫ t in Ioo (-1:Q) 1,q43 n t*q46 n u t) u := by
 have hnR:(3:Q) ≤ (n:Q) := by exact_mod_cast hn
 have hn2:(0:Q) < (n:Q) - 2 := by linarith
 have hn1:(0:Q) < (n:Q) - 1 := by linarith
 have hn0:(0:Q) < (n:Q) := by linarith
 have h11:(fun x => x^(n - 1)*∫ t in Ioo (-1:Q) 1,q43 n t*q45 n x t) =
   fun x => ∫ t in Ioo (-1:Q) 1,q43 n t*(x^(n - 1)*q45 n x t) := by
  ext x
  rw [← icm]
  refine sIc mIoo fun t _ => ?_; ring
 rw [h11]
 set r := (1+u) / 2
 have hr1:r < 1 := by dsimp [r]; linarith [hu.2]
 have h1r:0 < (1 - r)^2 := sq_pos_of_pos (by linarith)
 set ε := min (u / 2) ((1 - u) / 2)
 have hε:0 < ε := lt_min (by linarith [hu.1]) (by linarith [hu.2])
 have h14:ball u ε ⊆ Ioo (0:Q) r := by
  intro x hx
  rw [mem_ball,Real.dist_eq,abs_lt] at hx
  exact ⟨by linarith [min_le_left (u / 2) ((1 - u) / 2),hu.1],
   by dsimp [r]; linarith [min_le_right (u / 2) ((1 - u) / 2)]⟩
 let M:Q := ((n:Q) - 2)*((1 - r)^2)^(-(n:Q) / 2 - 1)*(12*(n:Q)+4)
 have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V.restrict (Ioo (-1:Q) 1))
  (F := fun x t => q43 n t*(x^(n - 1)*q45 n x t))
  (F' := fun x t => q43 n t*q46 n x t) (x₀ := u)
  (s := ball u ε) (bound := fun _ => M)
  (Metric.ball_mem_nhds u hε)
  (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by unfold q43 q45; fun_prop))
  (by
   have h16:IntegrableOn
     (fun _:Q => ((n:Q) - 2)*2*((1 - r)^2)^(-(n:Q) / 2))
     (Ioo (-1:Q) 1) V := integrableOn_const (by simp)
   refine h16.mono' (Measurable.aestronglyMeasurable (by unfold q43 q45; fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with t ht
   have hle := q47 hu.1.le ht.2.le
   have h1ru:(1 - r)^2 ≤ (1 - u)^2 := by dsimp [r]; nlinarith [hu.2]
   have hqp:0 < 1 - 2*u*t+u^2 := lt_of_lt_of_le h1r (le_trans h1ru hle)
   have hwnn:0 ≤ q43 n t := rp0 (by nlinarith [ht.1,ht.2]) _
   have hwle:q43 n t ≤ 1 := rpow_le_one (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
   rw [nab,abs_mul,abs_mul,aN hwnn,aN (pow_nonneg hu.1.le _)]
   have h27:u^(n - 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
   have h12 : |q45 n u t| ≤ ((n:Q) - 2)*2*((1 - r)^2)^(-(n:Q) / 2) := by
    dsimp only [q45]
    rw [abs_mul,abs_mul,aP hn2,aN (rp0 hqp.le _)]
    have htx : |t - u| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
    have hpow := rpnp h1r (le_trans h1ru hle) (by linarith:-(n:Q) / 2 ≤ 0)
    exact mul_le_mul (by nlinarith) hpow (rp0 hqp.le _) (by positivity)
   have h1 := mul_le_mul hwle (mul_le_mul h27 h12 (abs_nonneg _) zero_le_one)
    (mul_nonneg (pow_nonneg hu.1.le _) (abs_nonneg _)) zero_le_one
   simpa using h1)
  (Measurable.aestronglyMeasurable (by unfold q43 q46; fun_prop))
  (aem mIoo fun t ht x hx => by
   have hxr := h14 hx
   have hx1:x < 1 := lt_trans hxr.2 hr1
   have hle := q47 hxr.1.le ht.2.le
   have h1rx:(1 - r)^2 ≤ (1 - x)^2 := by nlinarith [hxr.2]
   have hqp:0 < 1 - 2*x*t+x^2 := lt_of_lt_of_le h1r (le_trans h1rx hle)
   have hwnn:0 ≤ q43 n t := rp0 (by nlinarith [ht.1,ht.2]) _
   have hwle:q43 n t ≤ 1 := rpow_le_one (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
   rw [nab,abs_mul,aN hwnn]
   have h13 : |q46 n x t| ≤ M := by
    dsimp only [q46,M]
    rw [abs_mul,abs_mul,abs_mul,aP hn2,
     aN (pow_nonneg hxr.1.le _),
     aN (rp0 hqp.le _)]
    have h20:1 - 2*x*t+x^2 ≤ 4 := by nlinarith [ht.1,ht.2,hxr.1,hx1]
    have h26 : |t - x| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hxr.1,hx1]
    have h25:(t - x)^2 ≤ 4 := by nlinarith [ht.1,ht.2,hxr.1,hx1]
    have hbr : |((n:Q) - 1)*(t - x)*(1 - 2*x*t+x^2) -
      x*(1 - 2*x*t+x^2)+(n:Q)*x*(t - x)^2| ≤ 12*(n:Q)+4 := by
     have h23 := abs_add_le
      (((n:Q) - 1)*(t - x)*(1 - 2*x*t+x^2) - x*(1 - 2*x*t+x^2))
      ((n:Q)*x*(t - x)^2)
     have h24 := abs_sub (((n:Q) - 1)*(t - x)*(1 - 2*x*t+x^2))
      (x*(1 - 2*x*t+x^2))
     have ha1 : |((n:Q) - 1)*(t - x)*(1 - 2*x*t+x^2)| ≤ ((n:Q) - 1)*2*4 := by
      rw [abs_mul,abs_mul,aP hn1,aP hqp]
      exact mul_le_mul (by nlinarith) h20 hqp.le (by positivity)
     have ha2 : |x*(1 - 2*x*t+x^2)| ≤ 1*4 := by
      rw [abs_mul,aP hxr.1,aP hqp]
      exact mul_le_mul hx1.le h20 hqp.le zero_le_one
     have ha3 : |(n:Q)*x*(t - x)^2| ≤ (n:Q)*1*4 := by
      rw [aN (mul_nonneg (mul_nonneg hn0.le hxr.1.le) (sq_nonneg _))]
      exact mul_le_mul (by nlinarith) h25 (sq_nonneg _) (by positivity)
     linarith
    have h28:x^(n - 2) ≤ 1 := pow_le_one₀ hxr.1.le hx1.le
    have h22 := rpnp h1r (le_trans h1rx hle)
     (by linarith:-(n:Q) / 2 - 1 ≤ 0)
    have h1:((n:Q) - 2)*x^(n - 2)*(1 - 2*x*t+x^2)^(-(n:Q) / 2 - 1) ≤
      ((n:Q) - 2)*1*((1 - r)^2)^(-(n:Q) / 2 - 1) :=
     mul_le_mul (by nlinarith) h22 (rp0 hqp.le _) (by positivity)
    have h2 := mul_le_mul h1 hbr (abs_nonneg _) (by positivity)
    linarith
   calc
    q43 n t * |q46 n x t| ≤ 1*M :=
      mul_le_mul hwle h13 (abs_nonneg _) zero_le_one
    _ = M := one_mul _)
  (integrableOn_const (by simp))
  (aem mIoo fun t ht x hx => by
   have hxr := h14 hx
   have hle := q47 hxr.1.le ht.2.le
   have h1rx:(1 - r)^2 ≤ (1 - x)^2 := by nlinarith [hxr.2]
   have hqp:0 < 1 - 2*x*t+x^2 := lt_of_lt_of_le h1r (le_trans h1rx hle)
   have h17:HasDerivAt (fun y => 1 - 2*y*t+y^2) (-2*t+2*x) x := by
    have h1:HasDerivAt (fun y => 1 - 2*y*t+y^2)
      ((0 - 2*1*t)+(2:ℕ)*x^(2 - 1)) x :=
     ((hasDerivAt_const x (1:Q)).sub (((hasDerivAt_id x).const_mul 2).mul_const t)).add
      (hasDerivAt_pow 2 x)
    exact h1.congr_deriv (by simp)
   have h18:HasDerivAt (fun y => y^(n - 1)) (((n - 1:ℕ):Q)*x^(n - 2)) x := by
    have h := hasDerivAt_pow (n - 1) x
    rwa [show n - 1 - 1 = n - 2 by omega] at h
   have hlin:HasDerivAt (fun y => ((n:Q) - 2)*(t - y)) (-((n:Q) - 2)) x := by
    have h:HasDerivAt (fun y => ((n:Q) - 2)*(t - y)) (((n:Q) - 2)*(0 - 1)) x :=
     ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul ((n:Q) - 2)
    exact h.congr_deriv (by ring)
   have hrp := h17.rpow_const (p := -(n:Q) / 2) (Or.inl hqp.ne')
   have h19:HasDerivAt
     (fun y => q43 n t*((y^(n - 1)*(((n:Q) - 2)*(t - y))) *
      (1 - 2*y*t+y^2)^(-(n:Q) / 2)))
     (q43 n t *
      (((((n - 1:ℕ):Q)*x^(n - 2))*(((n:Q) - 2)*(t - x)) +
        x^(n - 1)*(-((n:Q) - 2)))*(1 - 2*x*t+x^2)^(-(n:Q) / 2) +
       (x^(n - 1)*(((n:Q) - 2)*(t - x))) *
        ((-2*t+2*x)*(-(n:Q) / 2)*(1 - 2*x*t+x^2)^(-(n:Q) / 2 - 1)))) x :=
    ((h18.mul hlin).mul hrp).const_mul (q43 n t)
   have hfun:(fun y => q43 n t*(y^(n - 1)*q45 n y t)) =
     (fun y => q43 n t*((y^(n - 1)*(((n:Q) - 2)*(t - y))) *
      (1 - 2*y*t+y^2)^(-(n:Q) / 2))) := by
    ext y; dsimp only [q45]; ring
   rw [hfun]
   exact h19.congr_deriv (by
    dsimp only [q46]
    have h15:((n - 1:ℕ):Q) = (n:Q) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h28:x^(n - 1) = x^(n - 2)*x := by
     conv_lhs => rw [show n - 1 = n - 2+1 by omega,pow_succ]
    have h21:(1 - 2*x*t+x^2)^(-(n:Q) / 2) =
      (1 - 2*x*t+x^2)^(-(n:Q) / 2 - 1)*(1 - 2*x*t+x^2) := by
     conv_rhs => arg 2; rw [← rpow_one (1 - 2*x*t+x^2)]
     rw [← rpa hqp]; congr 1; ring
    rw [h15,h28,h21]; ring))
 exact hdom.2
lemma q51 {n:ℕ} (hn:3 ≤ n) {u:Q} (hu:u ∈ Ioo (0:Q) 1) :
  ∫ t in Ioo (-1:Q) 1,q43 n t*q46 n u t = 0 := by
 have hnR:(3:Q) ≤ (n:Q) := by exact_mod_cast hn
 let H:Q -> Q := fun t =>
  -(u^(n - 2)*((n:Q) - 2)) *
   (1 - t^2)^(((n:Q) - 1) / 2)*(1 - 2*u*t+u^2)^(-(n:Q) / 2)
 have h16:∀ t ∈ Icc (-1:Q) 1,0 < 1 - 2*u*t+u^2 := by
  intro t ht
  have h1:0 < (1 - u)^2 := sq_pos_of_pos (by linarith [hu.2])
  linarith [q47 hu.1.le ht.2]
 have h12:∀ t ∈ Ioo (-1:Q) 1,HasDerivAt H (q43 n t*q46 n u t) t := by
  intro t ht
  have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
  have hqp := h16 t ⟨ht.1.le,ht.2.le⟩
  have hd1:HasDerivAt (fun x => (1 - x^2)^(((n:Q) - 1) / 2))
    ((-2*t)*(((n:Q) - 1) / 2)*(1 - t^2)^(((n:Q) - 1) / 2 - 1)) t := by
   have h14:HasDerivAt (fun x:Q => 1 - x^2) (-2*t) t := by
    have h:HasDerivAt (fun x:Q => 1 - x^2) (0 - (2:ℕ)*t^(2 - 1)) t :=
     (hasDerivAt_const t (1:Q)).sub (hasDerivAt_pow 2 t)
    exact h.congr_deriv (by simp)
   exact h14.rpow_const (Or.inl h1t.ne')
  have hd2:HasDerivAt (fun x => (1 - 2*u*x+u^2)^(-(n:Q) / 2))
    ((-2*u)*(-(n:Q) / 2)*(1 - 2*u*t+u^2)^(-(n:Q) / 2 - 1)) t := by
   have h0:HasDerivAt (fun x:Q => 1 - 2*u*x+u^2) (-2*u) t := by
    have h:HasDerivAt (fun x:Q => 1 - 2*u*x+u^2) (0 - 2*u*1) t :=
     ((hasDerivAt_const t (1:Q)).sub ((hasDerivAt_id t).const_mul (2*u))).add_const (u^2)
    exact h.congr_deriv (by ring)
   exact h0.rpow_const (Or.inl hqp.ne')
  have h15:HasDerivAt
    (fun x => -(u^(n - 2)*((n:Q) - 2)) *
     ((1 - x^2)^(((n:Q) - 1) / 2)*(1 - 2*u*x+u^2)^(-(n:Q) / 2)))
    (-(u^(n - 2)*((n:Q) - 2)) *
     (((-2*t)*(((n:Q) - 1) / 2)*(1 - t^2)^(((n:Q) - 1) / 2 - 1)) *
       (1 - 2*u*t+u^2)^(-(n:Q) / 2) +
      (1 - t^2)^(((n:Q) - 1) / 2) *
       ((-2*u)*(-(n:Q) / 2)*(1 - 2*u*t+u^2)^(-(n:Q) / 2 - 1)))) t :=
   (hd1.mul hd2).const_mul (-(u^(n - 2)*((n:Q) - 2)))
  have h13:(fun x => -(u^(n - 2)*((n:Q) - 2)) *
    ((1 - x^2)^(((n:Q) - 1) / 2)*(1 - 2*u*x+u^2)^(-(n:Q) / 2))) = H := by
   ext x; dsimp only [H]; ring
  rw [h13] at h15
  exact h15.congr_deriv (by
   dsimp only [q43,q46]
   have he1:((n:Q) - 1) / 2 - 1 = ((n:Q) - 3) / 2 := by ring
   have h18:(1 - t^2)^(((n:Q) - 1) / 2) =
     (1 - t^2)^(((n:Q) - 3) / 2)*(1 - t^2) := by
    conv_rhs => arg 2; rw [← rpow_one (1 - t^2)]
    rw [← rpa h1t]; congr 1; ring
   have h17:(1 - 2*u*t+u^2)^(-(n:Q) / 2) =
     (1 - 2*u*t+u^2)^(-(n:Q) / 2 - 1)*(1 - 2*u*t+u^2) := by
    conv_rhs => arg 2; rw [← rpow_one (1 - 2*u*t+u^2)]
    rw [← rpa hqp]; congr 1; ring
   rw [he1,h18,h17]; ring)
 have h11:ContinuousOn H (Icc (-1:Q) 1) := by
  refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
  · exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun _ _ => Or.inr (by linarith)
  ·
   exact ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
    continuousOn_const).rpow_const fun t ht => Or.inl (h16 t ht).ne'
 have hint:IntervalIntegrable (fun t => q43 n t*q46 n u t) V (-1) 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num:(-1:Q) ≤ 1)]
  refine ContinuousOn.mul ?_ ?_
  · exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun _ _ => Or.inr (by linarith)
  ·
   refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) (by fun_prop)
   exact ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
    continuousOn_const).rpow_const fun t ht => Or.inl (h16 t ht).ne'
 rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num)]
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) h11 h12 hint]
 have hH1:H 1 = 0 := by
  dsimp only [H]; simp [zero_rpow (by linarith:((n:Q) - 1) / 2 ≠ 0)]
 have hHm1:H (-1) = 0 := by
  dsimp only [H]; simp [zero_rpow (by linarith:((n:Q) - 1) / 2 ≠ 0)]
 rw [hH1,hHm1,sub_self]
lemma q52 {n:ℕ} (hn:3 ≤ n) {τ:Q} (hτ0:0 ≤ τ) (hτ1:τ < 1) :
  ∫ t in Ioo (-1:Q) 1,
    (1 - t^2)^(((n:Q) - 3) / 2)*(1 - 2*τ*t+τ^2)^((2 - (n:Q)) / 2) =
   ∫ t in Ioo (-1:Q) 1,(1 - t^2)^(((n:Q) - 3) / 2) := by
 by_cases hτ:τ = 0
 · subst hτ; simp
 have hτpos:0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ)
 have hnR:(3:Q) ≤ (n:Q) := by exact_mod_cast hn
 have hn2:(0:Q) < (n:Q) - 2 := by linarith
 let F:Q -> Q := fun u => ∫ t in Ioo (-1:Q) 1,q43 n t*q44 n u t
 let G:Q -> Q := fun u => u^(n - 1)*∫ t in Ioo (-1:Q) 1,q43 n t*q45 n u t
 set r0 := (1+τ) / 2
 have h18:τ < r0 := by dsimp [r0]; linarith
 have h19:r0 < 1 := by dsimp [r0]; linarith
 have h1r0:0 < (1 - r0)^2 := sq_pos_of_pos (by linarith)
 have h13:ContinuousOn G (Icc 0 τ) := by
  refine ContinuousOn.mul (continuousOn_pow _) ?_
  refine continuousOn_of_forall_continuousAt fun u hu => ?_
  have h20:u ∈ Ioo (-r0) r0 := ⟨by linarith [hu.1],lt_of_le_of_lt hu.2 h18⟩
  refine continuousAt_of_dominated (μ := V.restrict (Ioo (-1:Q) 1))
   (F := fun x t => q43 n t*q45 n x t) (x₀ := u)
   (bound := fun _ => ((n:Q) - 2)*2*((1 - r0)^2)^(-(n:Q) / 2))
   (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by unfold q43 q45; fun_prop))
   (?_)
   (integrableOn_const (by simp))
   (aem mIoo fun t ht => by
    have hqp:0 < 1 - 2*u*t+u^2 := lt_of_lt_of_le h1r0 (q48 h19.le h20 ⟨ht.1.le,ht.2.le⟩)
    refine ContinuousAt.mul continuousAt_const ?_
    unfold q45
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const (continuousAt_const.sub continuousAt_id)) ?_
    have h17:ContinuousAt (fun x => 1 - 2*x*t+x^2) u := by fun_prop
    exact h17.rpow_const (Or.inl hqp.ne'))
  filter_upwards [isOpen_Ioo.mem_nhds h20] with x hx
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have hqp:0 < 1 - 2*x*t+x^2 := lt_of_lt_of_le h1r0 (q48 h19.le hx ⟨ht.1.le,ht.2.le⟩)
  have hwnn:0 ≤ q43 n t := rp0 (by nlinarith [ht.1,ht.2]) _
  have hwle:q43 n t ≤ 1 := rpow_le_one (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
  rw [nab,abs_mul,aN hwnn]
  have h15 : |q45 n x t| ≤ ((n:Q) - 2)*2*((1 - r0)^2)^(-(n:Q) / 2) := by
   dsimp only [q45]
   rw [abs_mul,abs_mul,aP hn2,aN (rp0 hqp.le _)]
   have htx : |t - x| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hx.1,hx.2,h19]
   have hpow := rpnp h1r0 (q48 h19.le hx ⟨ht.1.le,ht.2.le⟩) (by linarith:-(n:Q) / 2 ≤ 0)
   exact mul_le_mul (by nlinarith) hpow (rp0 hqp.le _) (by positivity)
  calc
   q43 n t * |q45 n x t| ≤ 1*(((n:Q) - 2)*2*((1 - r0)^2)^(-(n:Q) / 2)) :=
     mul_le_mul hwle h15 (abs_nonneg _) zero_le_one
   _ = _ := one_mul _
 have h12:ContinuousOn F (Icc 0 τ) := by
  refine continuousOn_of_forall_continuousAt fun u hu => ?_
  have h20:u ∈ Ioo (-r0) r0 := ⟨by linarith [hu.1],lt_of_le_of_lt hu.2 h18⟩
  refine continuousAt_of_dominated (μ := V.restrict (Ioo (-1:Q) 1))
   (F := fun x t => q43 n t*q44 n x t) (x₀ := u)
   (bound := fun _ => ((1 - r0)^2)^((2 - (n:Q)) / 2))
   (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by unfold q43 q44; fun_prop))
   (?_)
   (integrableOn_const (by simp))
   (aem mIoo fun t ht => by
    have hqp:0 < 1 - 2*u*t+u^2 := lt_of_lt_of_le h1r0 (q48 h19.le h20 ⟨ht.1.le,ht.2.le⟩)
    refine ContinuousAt.mul continuousAt_const ?_
    have h17:ContinuousAt (fun x => 1 - 2*x*t+x^2) u := by fun_prop
    exact h17.rpow_const (Or.inl hqp.ne'))
  filter_upwards [isOpen_Ioo.mem_nhds h20] with x hx
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have hqp:0 < 1 - 2*x*t+x^2 := lt_of_lt_of_le h1r0 (q48 h19.le hx ⟨ht.1.le,ht.2.le⟩)
  have hwnn:0 ≤ q43 n t := rp0 (by nlinarith [ht.1,ht.2]) _
  have hwle:q43 n t ≤ 1 := rpow_le_one (by nlinarith [ht.1,ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
  dsimp only [q44]
  rw [nnn (mul_nonneg hwnn (rp0 hqp.le _))]
  calc
   q43 n t*(1 - 2*x*t+x^2)^((2 - (n:Q)) / 2) ≤
     1*(1 - 2*x*t+x^2)^((2 - (n:Q)) / 2) :=
     mul_le_mul_of_nonneg_right hwle (rp0 hqp.le _)
   _ = (1 - 2*x*t+x^2)^((2 - (n:Q)) / 2) := one_mul _
   _ ≤ ((1 - r0)^2)^((2 - (n:Q)) / 2) :=
     rpnp h1r0 (q48 h19.le hx ⟨ht.1.le,ht.2.le⟩) (by linarith)
 have hG0:G 0 = 0 := by
  dsimp only [G]
  rw [zero_pow (by omega:n - 1 ≠ 0),zero_mul]
 have h14:∀ u ∈ Ioo 0 τ,G u = 0 := by
  intro u hu
  obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope G
   (fun x => ∫ t in Ioo (-1:Q) 1,q43 n t*q46 n x t) hu.1
   (h13.mono (Icc_subset_Icc_right hu.2.le))
   (fun x hx => q50 hn ⟨hx.1,lt_trans (lt_trans hx.2 hu.2) hτ1⟩)
  rw [hG0,sub_zero,sub_zero] at hslope
  rw [q51 hn ⟨hc.1,lt_trans (lt_trans hc.2 hu.2) hτ1⟩] at hslope
  exact (div_eq_zero_iff.mp hslope.symm).resolve_right hu.1.ne'
 have h11:F τ = F 0 := by
  obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope F
   (fun x => ∫ t in Ioo (-1:Q) 1,q43 n t*q45 n x t) hτpos h12
   (fun x hx => q49 hn ⟨hx.1,lt_trans hx.2 hτ1⟩)
  have hGc:G c = 0 := h14 c hc
  dsimp only [G] at hGc
  have hFc:∫ t in Ioo (-1:Q) 1,q43 n t*q45 n c t = 0 :=
   (mul_eq_zero.mp hGc).resolve_left (pow_ne_zero _ hc.1.ne')
  rw [hFc,sub_zero] at hslope
  have h16:F τ - F 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hτpos.ne'
  linarith
 simpa [F,q43,q44] using h11
def e0 {n:ℕ} (hn:1 ≤ n):W n :=
 EuclideanSpace.single ⟨0,by omega⟩ (1:Q)
lemma q53 {n:ℕ} (hn:1 ≤ n):‖e0 hn‖ = 1 := by
 simp [e0]
lemma q54 (n:ℕ):MeasurableSet (unitBall n) :=
 isOpen_ball.measurableSet
lemma q55 {α:Type*} [MeasurableSpace α] {μ:Measure α}
  {f:α -> Q} (h:∫ x,f x ∂μ ≠ 0):Integrable f μ :=
 by_contra fun hn => h (integral_undef hn)
lemma q56 {n:ℕ} (hn:1 ≤ n) {a:W n} (ha:a ≠ 0) :
  ∃ U:W n ≃ₗᵢ[Q] W n,U (‖a‖ • e0 hn) = a := by
 set v0 := ‖a‖⁻¹ • a
 have hna:0 < ‖a‖ := norm_pos_iff.mpr ha
 have hnv0:‖v0‖ = 1 := by
  simp [v0,norm_smul,hna.ne']
 by_cases h:v0 = e0 hn
 ·
  refine ⟨LinearIsometryEquiv.refl Q (W n),?_⟩
  change ‖a‖ • e0 hn = a
  rw [← h]
  simp [v0,smul_smul,mul_inv_cancel₀ hna.ne']
 ·
  set u := e0 hn - v0
  have hu:u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hnu:‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let Lfun:W n -> W n := fun x => x - (2 / ‖u‖^2) • (@inner Q _ _ u x • u)
  let L:W n →ₗ[Q] W n :=
   {
    toFun := Lfun
    map_add' := fun x y => by
     dsimp only [Lfun]
     rw [inner_add_right,add_smul,smul_add]; abel
    map_smul' := fun c x => by
     dsimp only [Lfun,RingHom.id_apply]
     rw [real_inner_smul_right,smul_smul]
     conv_rhs => rw [smul_sub,smul_smul,smul_smul]
     congr 1; congr 1; ring }
  have h12:∀ x:W n,‖L x‖ = ‖x‖ := by
   intro x
   have hsq:‖Lfun x‖^2 = ‖x‖^2 := by
    dsimp only [Lfun]
    rw [smul_smul,norm_sub_sq_real,norm_smul,real_inner_smul_right,
     nab,mul_pow,sq_abs,real_inner_comm x u]
    field_simp [hnu]; ring
   change ‖Lfun x‖ = ‖x‖
   nlinarith [norm_nonneg (Lfun x),norm_nonneg x]
  have h11:∀ x:W n,L (L x) = x := by
   intro x
   change Lfun (Lfun x) = x
   dsimp only [Lfun]
   rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    smul_smul,smul_smul]
   have hc:2 / ‖u‖^2*(@inner Q _ _ u x - 2 / ‖u‖^2*(@inner Q _ _ u x*‖u‖^2)) =
     -(2 / ‖u‖^2*@inner Q _ _ u x) := by
    field_simp [hnu]; ring
   rw [hc,neg_smul,sub_neg_eq_add,sub_add_cancel]
  let U:W n ≃ₗᵢ[Q] W n :=
   {
    toLinearEquiv := LinearEquiv.ofInvolutive L h11
    norm_map' := h12 }
  refine ⟨U,?_⟩
  have hUe0:U (e0 hn) = v0 := by
   change e0 hn - (2 / ‖u‖^2) • (@inner Q _ _ u (e0 hn) • u) = v0
   have hnu2:‖u‖^2 = 2*@inner Q _ _ u (e0 hn) := by
    have h1:‖u‖^2 = ‖e0 hn‖^2 - 2*@inner Q _ _ (e0 hn) v0+‖v0‖^2 :=
     norm_sub_sq_real (e0 hn) v0
    have h2:@inner Q _ _ u (e0 hn) = ‖e0 hn‖^2 - @inner Q _ _ v0 (e0 hn) := by
     dsimp only [u]; rw [inner_sub_left,real_inner_self_eq_norm_sq]
    rw [h1,h2,q53 hn,hnv0,real_inner_comm v0 (e0 hn)]; ring
   rw [smul_smul,hnu2]
   have h13:@inner Q _ _ u (e0 hn) ≠ 0 := by
    intro h0; rw [h0,mul_zero] at hnu2; exact pow_ne_zero 2 hnu hnu2
   have h1:2 / (2*@inner Q _ _ u (e0 hn))*@inner Q _ _ u (e0 hn) = 1 := by
    field_simp [h13]
   rw [h1,one_smul]; dsimp only [u]; abel
  rw [map_smul,hUe0]
  simp [v0,smul_smul,mul_inv_cancel₀ hna.ne']
def q57 (m:ℕ):W (m+1) -> Q × W m :=
 fun x => (x 0,WithLp.toLp 2 (fun i:Fin m => x i.succ))
def q58 (m:ℕ):Q × W m -> W (m+1) :=
 fun p => WithLp.toLp 2 (Fin.cons p.1 (fun i:Fin m => p.2 i))
lemma q59 (m:ℕ) (x:W (m+1)) :
  ‖x‖^2 = (q57 m x).1^2+‖(q57 m x).2‖^2 := by
 simp only [q57,EuclideanSpace.norm_sq_eq,nab,sq_abs,Fin.sum_univ_succ]
lemma q60 (m:ℕ) (p:Q × W m) :
  q57 m (q58 m p) = p := by
 refine Prod.ext (by simp [q57,q58]) ?_
 ext i; simp [q57,q58]
lemma q61 (m:ℕ) (x:W (m+1)) :
  q58 m (q57 m x) = x := by
 ext i
 refine Fin.cases ?_ ?_ i <;> simp [q57,q58]
lemma q62 (m:ℕ) :
  MeasurePreserving (q57 m) V (V.prod V) := by
 let e:W (m+1) ≃ₗᵢ[Q] WithLp 2 (Q × W m) :=
  {
   toFun := fun x => WithLp.toLp 2 (q57 m x)
   invFun := fun y => q58 m (WithLp.ofLp y)
   left_inv := fun x => q61 m x
   right_inv := fun y => by
    apply WithLp.ofLp_injective 2
    exact q60 m (WithLp.ofLp y)
   map_add' := fun x y => by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [q57]) ?_
    ext i; simp [q57]
   map_smul' := fun c x => by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [q57]) ?_
    ext i; simp [q57]
   norm_map' := fun x => by
    have h1 := q59 m x
    have h2:‖WithLp.toLp 2 (q57 m x)‖^2 =
      ‖(q57 m x).1‖^2+‖(q57 m x).2‖^2 :=
     WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (q57 m x))
    rw [nab,sq_abs] at h2
    change ‖WithLp.toLp 2 (q57 m x)‖ = ‖x‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (q57 m x)),norm_nonneg x] }
 have h1:MeasurePreserving e V V := e.measurePreserving
 have h2:MeasurePreserving (WithLp.ofLp:WithLp 2 (Q × W m) -> Q × W m) V V :=
  WithLp.volume_preserving_ofLp Q (W m)
 exact h2.comp h1
lemma q63 {m:ℕ} (hm:1 ≤ m)
  {g:Q -> Q -> ENNReal} (hg:Measurable (Function.uncurry g)) :
  ∫⁻ z in unitBall (m+1),g ‖z‖ (z 0) =
   ENNReal.ofReal (q3 m) *
    ∫⁻ r in Ioo (0:Q) 1,
     ENNReal.ofReal (r^m) *
      ∫⁻ t in Ioo (-1:Q) 1,
       ENNReal.ofReal ((1 - t^2)^(((m:Q) - 2) / 2))*g r (r*t) := by
 have hmp := q62 m
 have h1:∫⁻ z in unitBall (m+1),g ‖z‖ (z 0) =
   ∫⁻ x0:Q,∫⁻ y:W m,
    if x0^2+‖y‖^2 < 1 then g (sqrt (x0^2+‖y‖^2)) x0 else 0 := by
  rw [← lintegral_indicator (q54 _)]
  have h11:Measurable (fun p:Q × W m =>
    if p.1^2+‖p.2‖^2 < 1 then g (sqrt (p.1^2+‖p.2‖^2)) p.1 else 0) := by
   refine Measurable.ite
    (measurableSet_lt ((measurable_fst.pow_const 2).add ((measurable_norm.comp measurable_snd).pow_const 2))
     measurable_const) ?_ measurable_const
   exact hg.comp
    ((((measurable_fst (α := Q) (β := W m)).pow_const 2).add
     ((measurable_norm.comp measurable_snd).pow_const 2)).sqrt.prodMk measurable_fst)
  have h13:∫⁻ z:W (m+1),(unitBall (m+1)).indicator (fun z => g ‖z‖ (z 0)) z =
    ∫⁻ p:Q × W m,
     (if p.1^2+‖p.2‖^2 < 1 then g (sqrt (p.1^2+‖p.2‖^2)) p.1 else 0)
      ∂(V.prod V) := by
   rw [← hmp.lintegral_comp h11]
   congr 1; ext z
   have hsq := q59 m z
   have hmem:z ∈ unitBall (m+1) ↔ (q57 m z).1^2+‖(q57 m z).2‖^2 < 1 := by
    simp only [unitBall,mem_ball,dist_zero_right,← hsq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
   by_cases hz:z ∈ unitBall (m+1)
   ·
    have hz' := hmem.mp hz
    rw [indicator_of_mem hz,if_pos hz',← hsq,Real.sqrt_sq (norm_nonneg z)]
    rfl
   ·
    have hz':¬((q57 m z).1^2+‖(q57 m z).2‖^2 < 1) := mt hmem.mpr hz
    rw [indicator_of_notMem hz,if_neg hz']
  rw [h13]
  exact lintegral_prod _ h11.aemeasurable
 rw [h1]
 have hrad:∀ x0:Q,
   ∫⁻ y:W m,(if x0^2+‖y‖^2 < 1 then g (sqrt (x0^2+‖y‖^2)) x0 else 0) =
    if x0 ∈ Ioo (-1:Q) 1 then
     ENNReal.ofReal (q3 m) *
      ∫⁻ r in Ioo |x0| 1,
       ENNReal.ofReal (r*(r^2 - x0^2)^(((m:Q) - 2) / 2))*g r x0
    else 0 := by
  intro x0
  by_cases hx0:x0 ∈ Ioo (-1:Q) 1
  ·
   rw [if_pos hx0]
   have h1x:0 < 1 - x0^2 := by nlinarith [hx0.1,hx0.2]
   have:Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
   have:Nontrivial (W m) := by
    refine ⟨⟨0,EuclideanSpace.single ⟨0,by omega⟩ (1:Q),?_⟩⟩
    intro h; have h0 := congr_arg (fun v:W m => v ⟨0,by omega⟩) h; simp at h0
   have hpol:∀ f:Q -> ENNReal,Measurable f →
     ∫⁻ y:W m,f ‖y‖ =
      ENNReal.ofReal (q3 m) *
       ∫⁻ ρ in Ioi (0:Q),ENNReal.ofReal (ρ^(m - 1))*f ρ := by
    intro f hf
    have h20 := Measure.measurePreserving_homeomorphUnitSphereProd (V:Measure (W m))
    have h0:∫⁻ y:W m,f ‖y‖ =
      ∫⁻ y:({(0:W m)}ᶜ:Set (W m)),f ‖(y:W m)‖
       ∂(Measure.comap Subtype.val V) := by
     rw [lintegral_subtype_comap (measurableSet_singleton (0:W m)).compl
       (fun y => f ‖y‖),← setLIntegral_univ]
     refine setLIntegral_congr ?_
     rw [ae_eq_set]
     refine ⟨?_,by simp⟩
     have hsub:(univ:Set (W m)) \ {(0:W m)}ᶜ ⊆ {(0:W m)} := by
      intro x hx; by_contra h0; exact hx.2 h0
     exact measure_mono_null hsub (measure_singleton 0)
    rw [h0]
    have h22 := h20.lintegral_comp (f := fun p:sphere (0:W m) 1 × Ioi (0:Q) => f p.2.1)
     (hf.comp (measurable_subtype_coe.comp measurable_snd))
    have h19:(fun y:({(0:W m)}ᶜ:Set (W m)) => f ‖(y:W m)‖) =
      fun y => (fun p:sphere (0:W m) 1 × Ioi (0:Q) => f p.2.1)
       (homeomorphUnitSphereProd (W m) y) := by
     ext y; simp [homeomorphUnitSphereProd]
    rw [h19,h22,
     lintegral_prod (fun p:sphere (0:W m) 1 × Ioi (0:Q) => f p.2.1)
      (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
    simp only [lintegral_const,Measure.toSphere_apply_univ,q19]
    have h25:(m:ENNReal)*(V:Measure (W m)) (ball 0 1) =
      ENNReal.ofReal (q3 m) := by
     rw [← q20 hm,ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ENNReal.ofReal_natCast]
     congr 1
     rw [Measure.real,show unitBall m = ball (0:W m) 1 from rfl,
      ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
    rw [mul_comm,h25]
    congr 1
    rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul
     (Measure.comap Subtype.val V)
     (f := fun r:Ioi (0:Q) => ENNReal.ofReal ((r:Q)^(m - 1)))
     (g := fun r:Ioi (0:Q) => f (r:Q))
     (by fun_prop) (hf.comp measurable_subtype_coe)]
    exact lintegral_subtype_comap measurableSet_Ioi
     (fun ρ:Q => ENNReal.ofReal (ρ^(m - 1))*f ρ)
   have h21:Measurable (fun ρ:Q => if x0^2+ρ^2 < 1 then g (sqrt (x0^2+ρ^2)) x0 else 0) := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
    exact hg.comp (((measurable_const.add (measurable_id.pow_const 2)).sqrt).prodMk measurable_const)
   rw [hpol (fun ρ => if x0^2+ρ^2 < 1 then g (sqrt (x0^2+ρ^2)) x0 else 0) h21]
   congr 1
   have hcut:∫⁻ ρ in Ioi (0:Q),
      ENNReal.ofReal (ρ^(m - 1)) *
       (if x0^2+ρ^2 < 1 then g (sqrt (x0^2+ρ^2)) x0 else 0) =
     ∫⁻ ρ in Ioo (0:Q) (sqrt (1 - x0^2)),
      ENNReal.ofReal (ρ^(m - 1))*g (sqrt (x0^2+ρ^2)) x0 := by
    rw [← lintegral_indicator measurableSet_Ioi,
     ← lintegral_indicator mIoo]
    congr 1; ext ρ
    by_cases hρ0:0 < ρ
    ·
     have hiff:x0^2+ρ^2 < 1 ↔ ρ < sqrt (1 - x0^2) := by
      constructor
      · intro h; rw [← Real.sqrt_sq hρ0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg ρ) (by linarith)
      ·
       intro h
       have := sq_sqrt h1x.le
       nlinarith [sq_nonneg ρ,Real.sqrt_nonneg (1 - x0^2)]
     by_cases hlt:ρ < sqrt (1 - x0^2)
     · simp [Set.indicator,hρ0,hlt,hiff.mpr hlt]
     · simp [Set.indicator,hρ0,hlt,mt hiff.mp hlt]
    · simp [Set.indicator,hρ0]
   rw [hcut]
   let φ:Q -> Q := fun r => sqrt (r^2 - x0^2)
   have himg:φ '' Ioo |x0| 1 = Ioo (0:Q) (sqrt (1 - x0^2)) := by
    ext ρ; constructor
    ·
     rintro ⟨r,⟨hr1,hr2⟩,rfl⟩
     have h23:0 < r := lt_of_le_of_lt (abs_nonneg x0) hr1
     have hrx:x0^2 < r^2 := by
      have := sq_abs x0; nlinarith [abs_nonneg x0]
     exact ⟨Real.sqrt_pos.mpr (by linarith),Real.sqrt_lt_sqrt (by linarith) (by nlinarith)⟩
    ·
     rintro ⟨hρ0,hρ1⟩
     refine ⟨sqrt (x0^2+ρ^2),⟨?_,?_⟩,?_⟩
     ·
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x0) (by nlinarith)
     ·
      have h1 := sq_sqrt h1x.le
      have h2:x0^2+ρ^2 < 1 := by nlinarith [Real.sqrt_nonneg (1 - x0^2)]
      simpa using Real.sqrt_lt_sqrt (by positivity) h2
     ·
      dsimp only [φ]
      rw [sq_sqrt (by positivity),add_sub_cancel_left,Real.sqrt_sq hρ0.le]
   have h15:∀ r ∈ Ioo |x0| 1,
     HasDerivWithinAt φ (r / sqrt (r^2 - x0^2)) (Ioo |x0| 1) r := by
    intro r hr
    have hrx:0 < r^2 - x0^2 := by
     have := sq_abs x0; nlinarith [abs_nonneg x0,hr.1]
    have h1:HasDerivAt (fun x:Q => x^2 - x0^2) (2*r) r := by
     have h := (hasDerivAt_pow 2 r).sub_const (x0^2)
     exact h.congr_deriv (by simp)
    have h2 := h1.sqrt hrx.ne'
    exact (h2.congr_deriv (by field_simp [Real.sqrt_ne_zero'.mpr hrx])).hasDerivWithinAt
   have hinj:InjOn φ (Ioo |x0| 1) := by
    intro r1 hr1 r2 hr2 heq
    have h1:0 ≤ r1^2 - x0^2 := by have := sq_abs x0; nlinarith [abs_nonneg x0,hr1.1]
    have h2:0 ≤ r2^2 - x0^2 := by have := sq_abs x0; nlinarith [abs_nonneg x0,hr2.1]
    have hsq:r1^2 - x0^2 = r2^2 - x0^2 := by
     have := congr_arg (fun t => t^2) heq
     simpa [φ,sq_sqrt h1,sq_sqrt h2] using this
    have hr1p:0 < r1 := lt_of_le_of_lt (abs_nonneg x0) hr1.1
    have hr2p:0 < r2 := lt_of_le_of_lt (abs_nonneg x0) hr2.1
    nlinarith [sq_nonneg (r1 - r2)]
   rw [← himg,lintegral_image_eq_lintegral_abs_deriv_mul mIoo h15 hinj]
   refine setLIntegral_congr_fun mIoo fun r hr => ?_
   have hrp:0 < r := lt_of_le_of_lt (abs_nonneg x0) hr.1
   have hrx:0 < r^2 - x0^2 := by
    have := sq_abs x0; nlinarith [abs_nonneg x0,hr.1]
   have hφ_sq:x0^2+(φ r)^2 = r^2 := by
    dsimp only [φ]; rw [sq_sqrt hrx.le]; ring
   rw [hφ_sq,Real.sqrt_sq hrp.le,← mul_assoc,aP (div_pos hrp (Real.sqrt_pos.mpr hrx)),
    ← ENNReal.ofReal_mul (div_nonneg hrp.le (Real.sqrt_nonneg _))]
   congr 2
   dsimp only [φ]
   rw [Real.sqrt_eq_rpow,← rpow_natCast _ (m - 1),← rpm hrx.le,
    div_eq_mul_inv,← rpn hrx.le]
   calc
    r*(r^2 - x0^2)^(-(1 / 2:Q))*(r^2 - x0^2)^((1 / 2:Q)*((m - 1:ℕ):Q))
     = r*((r^2 - x0^2)^(-(1 / 2:Q))*(r^2 - x0^2)^((1 / 2:Q)*((m - 1:ℕ):Q))) := by ring
    _ = r*(r^2 - x0^2)^(-(1 / 2:Q)+(1 / 2:Q)*((m - 1:ℕ):Q)) := by
      rw [← rpa hrx]
    _ = r*(r^2 - x0^2)^(((m:Q) - 2) / 2) := by
      congr 2
      rw [Nat.cast_sub hm]; simp; ring
  ·
   rw [if_neg hx0]
   have hxge:1 ≤ x0^2 := by
    by_contra hlt; push Not at hlt
    exact hx0 ⟨by nlinarith,by nlinarith⟩
   have h26:∀ y:W m,¬(x0^2+‖y‖^2 < 1) := by
    intro y; nlinarith [sq_nonneg ‖y‖]
   simp [h26]
 simp_rw [hrad]
 let K3:Q × Q -> ENNReal := fun p =>
  if |p.1| < p.2 then
   ENNReal.ofReal (p.2*(p.2^2 - p.1^2)^(((m:Q) - 2) / 2))*g p.2 p.1
  else 0
 have h12:Measurable K3 := by
  refine Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd) ?_ measurable_const
  exact (Measurable.ennreal_ofReal (by fun_prop)).mul (hg.comp (measurable_snd.prodMk measurable_fst))
 have h24:∫⁻ x0:Q,
    (if x0 ∈ Ioo (-1:Q) 1 then
     ENNReal.ofReal (q3 m) *
      ∫⁻ r in Ioo |x0| 1,
       ENNReal.ofReal (r*(r^2 - x0^2)^(((m:Q) - 2) / 2))*g r x0
    else 0) =
   ENNReal.ofReal (q3 m) *
    ∫⁻ x0 in Ioo (-1:Q) 1,
     ∫⁻ r in Ioo (0:Q) 1,K3 (x0,r) := by
  rw [← lintegral_indicator mIoo,
   ← lintegral_const_mul _ (h12.lintegral_prod_right'.indicator mIoo)]
  congr 1; ext x0
  by_cases hx0:x0 ∈ Ioo (-1:Q) 1
  ·
   simp only [indicator_of_mem hx0,if_pos hx0]
   congr 1
   rw [← lintegral_indicator mIoo,
    ← lintegral_indicator mIoo]
   congr 1; ext r
   by_cases h1:r ∈ Ioo (0:Q) 1 <;> by_cases h2 : |x0| < r
   · simp [Set.indicator,K3,h1,h2,h1.2]
   · simp [Set.indicator,K3,h1,h2]
   ·
    have:r ∉ Ioo |x0| 1 := fun hr => h1 ⟨lt_of_le_of_lt (abs_nonneg x0) hr.1,hr.2⟩
    simp [Set.indicator,h1,this]
   ·
    have:r ∉ Ioo |x0| 1 := fun hr => h1 ⟨lt_of_le_of_lt (abs_nonneg x0) hr.1,hr.2⟩
    simp [Set.indicator,h1,this]
  · simp [hx0]
 rw [h24]
 congr 1
 rw [lintegral_lintegral_swap (f := fun x0 r => K3 (x0,r)) h12.aemeasurable]
 refine setLIntegral_congr_fun mIoo fun r hr => ?_
 have hr0:0 < r := hr.1
 have hr1:r < 1 := hr.2
 have h14:∫⁻ x0 in Ioo (-1:Q) 1,K3 (x0,r) =
   ∫⁻ x0 in Ioo (-r) r,ENNReal.ofReal (r*(r^2 - x0^2)^(((m:Q) - 2) / 2))*g r x0 := by
  rw [← lintegral_indicator mIoo,
   ← lintegral_indicator mIoo]
  congr 1; ext x0
  by_cases h1:x0 ∈ Ioo (-r) r
  ·
   have ha : |x0| < r := abs_lt.mpr h1
   have h2:x0 ∈ Ioo (-1:Q) 1 := ⟨by linarith [h1.1],by linarith [h1.2]⟩
   simp [Set.indicator,K3,h1,h2,ha]
  ·
   have ha:¬(|x0| < r) := fun h => h1 (abs_lt.mp h)
   simp [Set.indicator,K3,h1,ha]
 rw [h14]
 have h17:(fun t:Q => r*t) '' Ioo (-1:Q) 1 = Ioo (-r) r := by
  ext x0; constructor
  ·
   rintro ⟨t,⟨ht1,ht2⟩,rfl⟩
   exact ⟨by nlinarith,by nlinarith⟩
  ·
   rintro ⟨hx1,hx2⟩
   refine ⟨x0 / r,⟨?_,?_⟩,mul_div_cancel₀ x0 hr0.ne'⟩
   · rw [lt_div_iff₀ hr0]; linarith
   · rw [div_lt_iff₀ hr0]; linarith
 have h16:∀ t ∈ Ioo (-1:Q) 1,HasDerivWithinAt (fun u:Q => r*u) r (Ioo (-1) 1) t :=
  fun t _ => by simpa using ((hasDerivAt_id t).const_mul r).hasDerivWithinAt
 have h18:InjOn (fun t:Q => r*t) (Ioo (-1:Q) 1) :=
  fun _ _ _ _ h => mul_left_cancel₀ hr0.ne' h
 rw [← h17,lintegral_image_eq_lintegral_abs_deriv_mul mIoo h16 h18,
  ← lintegral_const_mul _ (by
   exact (Measurable.ennreal_ofReal (by fun_prop)).mul
    (hg.comp (measurable_const.prodMk (measurable_const.mul measurable_id))))]
 refine setLIntegral_congr_fun mIoo fun t ht => ?_
 have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
 rw [aP hr0,← mul_assoc,← ENNReal.ofReal_mul hr0.le,
  ← mul_assoc (ENNReal.ofReal (r^m)),← ENNReal.ofReal_mul (pow_nonneg hr0.le m)]
 congr 2
 have hfac:r^2 - (r*t)^2 = r^2*(1 - t^2) := by ring
 rw [hfac,mul_rpow (sq_nonneg r) h1t.le,
  show r^2 = r^(2:Q) by norm_cast,← rpm hr0.le]
 have hexp:(2:Q)*(((m:Q) - 2) / 2) = (m:Q) - 2 := by ring
 rw [hexp]
 have hrm:r*(r*r^((m:Q) - 2)) = r^m := by
  have h2:r*r = r^(2:Q) := by norm_cast; ring
  calc
   r*(r*r^((m:Q) - 2)) = (r*r)*r^((m:Q) - 2) := by ring
   _ = r^(2:Q)*r^((m:Q) - 2) := by rw [h2]
   _ = r^((2:Q)+((m:Q) - 2)) := (rpa hr0 _ _).symm
   _ = r^m := by rw [show (2:Q)+((m:Q) - 2) = (m:Q) by ring,rpow_natCast]
 calc
  r*(r*(r^((m:Q) - 2)*(1 - t^2)^(((m:Q) - 2) / 2)))
   = (r*(r*r^((m:Q) - 2)))*(1 - t^2)^(((m:Q) - 2) / 2) := by ring
  _ = r^m*(1 - t^2)^(((m:Q) - 2) / 2) := by rw [hrm]
lemma q64 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {a:W n} (ha:1 < ‖a‖) :
  ∫ z in unitBall n,(1 - ‖z‖^2)^(s - 1)*‖z - a‖^(2 - (n:Q)) =
   ‖a‖^(2 - (n:Q))*q4 n s := by
 have ha0:a ≠ 0 := by intro h; rw [h,norm_zero] at ha; linarith
 have hna:0 < ‖a‖ := by linarith
 by_cases hn2:n = 2
 ·
  subst hn2
  simp only [Nat.cast_ofNat,sub_self,rpow_zero,mul_one,one_mul]
  exact q25 (by omega) hs0
 by_cases hn1:n = 1
 ·
  subst hn1
  have hpow:(2 - ((1:ℕ):Q)) = 1 := by norm_num
  rw [hpow]
  have h33:∀ z ∈ unitBall 1,
    (1 - ‖z‖^2)^(s - 1)*‖z - a‖^(1:Q) =
     (1 - ‖z‖^2)^(s - 1)*‖a‖ -
      (if 0 ≤ a 0 then (1:Q) else -1)*((1 - ‖z‖^2)^(s - 1)*z 0) := by
   intro z hz
   have hz1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
   have hnz:‖z‖ = |z 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
   have hna1:‖a‖ = |a 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
   have hnza:‖z - a‖ = |z 0 - a 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
   rw [rpow_one,hnza,hna1]
   split_ifs with ha_pos
   ·
    have h11:1 < a 0 := by rwa [hna1,aN ha_pos] at ha
    have h35:z 0 < 1 := lt_of_le_of_lt (le_abs_self _) (hnz ▸ hz1)
    rw [abs_of_neg (by linarith),aN ha_pos]; ring
   ·
    push Not at ha_pos
    have h12:a 0 < -1 := by
     have := hna1 ▸ ha; rw [abs_of_neg ha_pos] at this; linarith
    have h34:-1 < z 0 := by
     have := abs_lt.mp (hnz ▸ hz1); exact this.1
    rw [aP (by linarith),abs_of_neg ha_pos]; ring
  rw [sIc (q54 1) h33]
  have h20:IntegrableOn (fun z:W 1 => (1 - ‖z‖^2)^(s - 1)) (unitBall 1) V := by
   have hpos:∫ z in unitBall 1,(1 - ‖z‖^2)^(s - 1) = q4 1 s :=
    q25 (by omega) hs0
   have hne:∫ z in unitBall 1,(1 - ‖z‖^2)^(s - 1) ≠ 0 :=
    hpos ▸ (q11 (by omega) hs0).ne'
   exact q55 hne
  have h21:IntegrableOn (fun z:W 1 => (1 - ‖z‖^2)^(s - 1)*z 0) (unitBall 1) V := by
   refine h20.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem (q54 1)] with z hz
   have hz1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
   have h1z:0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
   have hz0 : |z 0| ≤ 1 := by
    have hnz:‖z‖ = |z 0| := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    linarith
   rw [nab,abs_mul,aN (rp0 h1z.le _)]
   exact mul_le_of_le_one_right (rp0 h1z.le _) hz0
  rw [integral_sub (h20.mul_const ‖a‖) (h21.const_mul _),
   integral_mul_const,icm,
   q25 (by omega) hs0,rpow_one]
  have hodd:∫ z in unitBall 1,(1 - ‖z‖^2)^(s - 1)*z 0 = 0 := by
   have h28:MeasurePreserving (MeasurableEquiv.neg (W 1)) V V :=
    Measure.measurePreserving_neg V
   have hneg := h28.integral_comp' (g := fun z:W 1 =>
    (unitBall 1).indicator (fun z => (1 - ‖z‖^2)^(s - 1)*z 0) z)
   have heq:(fun z:W 1 => (unitBall 1).indicator (fun z => (1 - ‖z‖^2)^(s - 1)*z 0) (-z)) =
     fun z:W 1 => -((unitBall 1).indicator (fun z => (1 - ‖z‖^2)^(s - 1)*z 0) z) := by
    ext z
    have hmem:-z ∈ unitBall 1 ↔ z ∈ unitBall 1 := by
     simp [unitBall,mem_ball]
    by_cases hz:z ∈ unitBall 1
    · simp [indicator_of_mem hz,indicator_of_mem (hmem.mpr hz)]
    · simp [indicator_of_notMem hz,indicator_of_notMem (mt hmem.mp hz)]
   rw [← integral_indicator (q54 1)]
   change ∫ z:W 1,(unitBall 1).indicator (fun z => (1 - ‖z‖^2)^(s - 1)*z 0) (-z) = _ at hneg
   rw [heq,integral_neg] at hneg
   linarith
  rw [hodd,mul_zero,sub_zero,mul_comm]
 have hn3:3 ≤ n := by omega
 obtain ⟨m,rfl⟩:∃ m,n = m+1 := ⟨n - 1,by omega⟩
 have hm2:2 ≤ m := by omega
 obtain ⟨U,hU⟩ := q56 hn ha0
 have hmpU:MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) V V := U.measurePreserving
 have hrot:∫ z in unitBall (m+1),(1 - ‖z‖^2)^(s - 1)*‖z - a‖^(2 - ((m+1:ℕ):Q)) =
   ∫ z in unitBall (m+1),
    (1 - ‖z‖^2)^(s - 1)*‖z - ‖a‖ • e0 hn‖^(2 - ((m+1:ℕ):Q)) := by
  rw [← integral_indicator (q54 _),
   ← integral_indicator (q54 _)]
  rw [← hmpU.integral_comp' (g := (unitBall (m+1)).indicator
   (fun z => (1 - ‖z‖^2)^(s - 1)*‖z - a‖^(2 - ((m+1:ℕ):Q))))]
  congr 1; ext z
  change (unitBall (m+1)).indicator
   (fun w => (1 - ‖w‖^2)^(s - 1)*‖w - a‖^(2 - ((m+1:ℕ):Q))) (U z) = _
  have hmem:U z ∈ unitBall (m+1) ↔ z ∈ unitBall (m+1) := by
   simp [unitBall,mem_ball]
  have h15:‖U z - a‖ = ‖z - ‖a‖ • e0 hn‖ := by
   conv_lhs => rw [← hU,← map_sub,U.norm_map]
  by_cases hz:z ∈ unitBall (m+1)
  · simp [indicator_of_mem hz,indicator_of_mem (hmem.mpr hz),h15]
  · simp [indicator_of_notMem hz,indicator_of_notMem (mt hmem.mp hz)]
 rw [hrot]
 set R := ‖a‖
 have hR1:1 < R := ha
 have hR0:0 < R := by linarith
 have h16:∀ z:W (m+1),
   ‖z - R • e0 hn‖^2 = R^2 - 2*R*z 0+‖z‖^2 := by
  intro z
  rw [norm_sub_sq_real,norm_smul,nnn hR0.le,q53 hn,mul_one,
   real_inner_smul_right]
  have h19:@inner Q _ _ z (e0 hn) = z 0 := by
   simp [e0,EuclideanSpace.inner_single_right]
  rw [h19]; ring
 have h27 :
   ∫⁻ z in unitBall (m+1),
    ENNReal.ofReal ((1 - ‖z‖^2)^(s - 1)*‖z - R • e0 hn‖^(2 - ((m+1:ℕ):Q))) =
   ∫⁻ z in unitBall (m+1),
    ENNReal.ofReal ((1 - ‖z‖^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q))) := by
  let g1:Q -> Q -> ENNReal := fun r x0 =>
   ENNReal.ofReal ((1 - r^2)^(s - 1)*(R^2 - 2*R*x0+r^2)^((2 - ((m+1:ℕ):Q)) / 2))
  let g2:Q -> Q -> ENNReal := fun r _ =>
   ENNReal.ofReal ((1 - r^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q)))
  have hg1:∀ z ∈ unitBall (m+1),
    ENNReal.ofReal ((1 - ‖z‖^2)^(s - 1)*‖z - R • e0 hn‖^(2 - ((m+1:ℕ):Q))) =
     g1 ‖z‖ (z 0) := by
   intro z _
   dsimp only [g1]
   congr 2
   have h1:‖z - R • e0 hn‖^(2 - ((m+1:ℕ):Q)) =
     (‖z - R • e0 hn‖^2)^((2 - ((m+1:ℕ):Q)) / 2) := by
    rw [show ‖z - R • e0 hn‖^2 = ‖z - R • e0 hn‖^(2:Q) by norm_cast,
     ← rpm (norm_nonneg _)]
    congr 1; ring
   rw [h1,h16 z]
  rw [setLIntegral_congr_fun (q54 _) hg1,
   q63 (by omega) (by dsimp only [Function.uncurry,g1]; fun_prop),
   show (∫⁻ z in unitBall (m+1),
     ENNReal.ofReal ((1 - ‖z‖^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q)))) =
    ∫⁻ z in unitBall (m+1),g2 ‖z‖ (z 0) from rfl,
   q63 (by omega) (by dsimp only [Function.uncurry,g2]; fun_prop)]
  congr 1
  refine setLIntegral_congr_fun mIoo fun r hr => ?_
  congr 1
  have hr0:0 < r := hr.1
  have hr1:r < 1 := hr.2
  have h1r:0 < 1 - r^2 := by nlinarith
  have hτ0:0 ≤ r / R := by positivity
  have hτ1:r / R < 1 := (div_lt_one hR0).mpr (lt_trans hr1 hR1)
  have h32 := q52 hn3 hτ0 hτ1
  have h14:((m:Q) - 2) / 2 = (((m+1:ℕ):Q) - 3) / 2 := by push_cast; ring
  have h17:∀ t ∈ Ioo (-1:Q) 1,
    ENNReal.ofReal ((1 - t^2)^(((m:Q) - 2) / 2))*g1 r (r*t) =
     ENNReal.ofReal ((1 - r^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q))) *
      ENNReal.ofReal ((1 - t^2)^((((m+1:ℕ):Q) - 3) / 2) *
       (1 - 2*(r / R)*t+(r / R)^2)^((2 - ((m+1:ℕ):Q)) / 2)) := by
   intro t ht
   have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
   have hq:0 < 1 - 2*(r / R)*t+(r / R)^2 := by
    have h := q47 hτ0 ht.2.le
    have hpos:0 < (1 - r / R)^2 := sq_pos_of_pos (by linarith)
    linarith
   dsimp only [g1]
   rw [← ENNReal.ofReal_mul (rp0 h1t.le _),
    ← ENNReal.ofReal_mul (by positivity)]
   congr 1
   have h31:R^2 - 2*R*(r*t)+r^2 = R^2*(1 - 2*(r / R)*t+(r / R)^2) := by
    field_simp [hR0.ne']
   rw [h31,mul_rpow (sq_nonneg R) hq.le,
    show R^2 = R^(2:Q) by norm_cast,← rpm hR0.le,
    show (2:Q)*((2 - ((m+1:ℕ):Q)) / 2) = 2 - ((m+1:ℕ):Q) by ring,h14]
   ring
  have h18:∀ t ∈ Ioo (-1:Q) 1,
    ENNReal.ofReal ((1 - t^2)^(((m:Q) - 2) / 2))*g2 r (r*t) =
     ENNReal.ofReal ((1 - r^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q))) *
      ENNReal.ofReal ((1 - t^2)^((((m+1:ℕ):Q) - 3) / 2)) := by
   intro t ht
   have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
   dsimp only [g2]
   rw [← ENNReal.ofReal_mul (rp0 h1t.le _),
    ← ENNReal.ofReal_mul (by positivity),h14]
   congr 1; ring
  rw [setLIntegral_congr_fun mIoo h17,
   setLIntegral_congr_fun mIoo h18,
   lintegral_const_mul _ (by fun_prop),
   lintegral_const_mul _ (by fun_prop)]
  congr 1
  have h25:IntegrableOn (fun t:Q => (1 - t^2)^((((m+1:ℕ):Q) - 3) / 2) *
    (1 - 2*(r / R)*t+(r / R)^2)^((2 - ((m+1:ℕ):Q)) / 2)) (Ioo (-1) 1) V := by
   have hdom:IntegrableOn (fun _:Q => ((1 - r / R)^2)^((2 - ((m+1:ℕ):Q)) / 2))
     (Ioo (-1:Q) 1) V := integrableOn_const (by simp)
   refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with t ht
   have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
   have hpos:0 < (1 - r / R)^2 := sq_pos_of_pos (by linarith)
   have hq := q47 hτ0 ht.2.le
   have hqp:0 < 1 - 2*(r / R)*t+(r / R)^2 := lt_of_lt_of_le hpos hq
   have hmR:(3:Q) ≤ ((m+1:ℕ):Q) := by exact_mod_cast hn3
   rw [nnn (mul_nonneg (rp0 h1t.le _) (rp0 hqp.le _))]
   calc
    (1 - t^2)^((((m+1:ℕ):Q) - 3) / 2) *
      (1 - 2*(r / R)*t+(r / R)^2)^((2 - ((m+1:ℕ):Q)) / 2)
     ≤ 1*(1 - 2*(r / R)*t+(r / R)^2)^((2 - ((m+1:ℕ):Q)) / 2) :=
      mul_le_mul_of_nonneg_right
       (rpow_le_one h1t.le (by nlinarith [sq_nonneg t]) (by linarith))
       (rp0 hqp.le _)
    _ = _ := one_mul _
    _ ≤ ((1 - r / R)^2)^((2 - ((m+1:ℕ):Q)) / 2) :=
      rpnp hpos hq (by linarith)
  have h26:IntegrableOn (fun t:Q => (1 - t^2)^((((m+1:ℕ):Q) - 3) / 2))
    (Ioo (-1) 1) V := by
   have hdom:IntegrableOn (fun _:Q => (1:Q)) (Ioo (-1:Q) 1) V :=
    integrableOn_const (by simp)
   refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with t ht
   have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
   have hmR:(3:Q) ≤ ((m+1:ℕ):Q) := by exact_mod_cast hn3
   rw [nnn (rp0 h1t.le _)]
   exact rpow_le_one h1t.le (by nlinarith [sq_nonneg t]) (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal h25
    (aem mIoo fun t ht => by
     dsimp only
     have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
     have hpos:0 < (1 - r / R)^2 := sq_pos_of_pos (by linarith)
     have hqp:0 < 1 - 2*(r / R)*t+(r / R)^2 := lt_of_lt_of_le hpos (q47 hτ0 ht.2.le)
     positivity),
   ← ofReal_integral_eq_lintegral_ofReal h26
    (aem mIoo fun t ht => by
     dsimp only
     have h1t:0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
     positivity),
   h32]
 have h24:IntegrableOn (fun z:W (m+1) => (1 - ‖z‖^2)^(s - 1))
   (unitBall (m+1)) V := by
  have hpos := q25 hn hs0
  exact q55 (hpos ▸ (q11 hn hs0).ne')
 have h23:IntegrableOn (fun z:W (m+1) =>
   (1 - ‖z‖^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q))) (unitBall (m+1)) V :=
  h24.mul_const _
 have h29:∀ z ∈ unitBall (m+1),
   0 ≤ (1 - ‖z‖^2)^(s - 1)*‖z - R • e0 hn‖^(2 - ((m+1:ℕ):Q)) := by
  intro z hz
  have hz1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
  have h1z:0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  positivity
 have h30:∀ z ∈ unitBall (m+1),
   0 ≤ (1 - ‖z‖^2)^(s - 1)*R^(2 - ((m+1:ℕ):Q)) := by
  intro z hz
  have hz1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
  have h1z:0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  positivity
 have h22:IntegrableOn (fun z:W (m+1) =>
   (1 - ‖z‖^2)^(s - 1)*‖z - R • e0 hn‖^(2 - ((m+1:ℕ):Q))) (unitBall (m+1)) V := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop),?_⟩
  rw [hasFiniteIntegral_iff_ofReal
   (aem (q54 _) fun z hz => show 0 ≤ _ from h29 z hz)]
  rw [h27]
  exact (hasFiniteIntegral_iff_ofReal
   (aem (q54 _) fun z hz => show 0 ≤ _ from h30 z hz)).mp h23.2
 have h13 := congr_arg ENNReal.toReal h27
 rw [← ofReal_integral_eq_lintegral_ofReal h22
   (aem (q54 _) fun z hz => show 0 ≤ _ from h29 z hz),
  ← ofReal_integral_eq_lintegral_ofReal h23
   (aem (q54 _) fun z hz => show 0 ≤ _ from h30 z hz),
  ENNReal.toReal_ofReal (integral_nonneg_of_ae
   (aem (q54 _) fun z hz => show 0 ≤ _ from h29 z hz)),
  ENNReal.toReal_ofReal (integral_nonneg_of_ae
   (aem (q54 _) fun z hz => show 0 ≤ _ from h30 z hz))] at h13
 rw [h13,integral_mul_const,q25 hn hs0,mul_comm]
lemma q65 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {a:W n} (ha:1 < ‖a‖) :
  ∫ w in unitBall n,(1 - ‖w‖^2)^(s - 1) / ‖a - w‖^((n:Q)+2*s) =
   q4 n s*‖a‖^(2 - (n:Q))*(‖a‖^2 - 1)^(-s - 1) := by
 set Rsq := ‖a‖^2 - 1
 have hR:0 < Rsq := by dsimp [Rsq]; nlinarith
 have h12:a ∉ unitBall n := by
  intro h
  have:‖a‖ < 1 := by simpa [unitBall,mem_ball] using h
  linarith
 have himg:q28 a Rsq '' unitBall n = unitBall n := by
  have hmap:∀ z ∈ unitBall n,q28 a Rsq z ∈ unitBall n := by
   intro z hz
   have hz1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
   have hza:z ≠ a := fun h => h12 (h ▸ hz)
   have heq := q36 (c := a) (Rsq := Rsq) rfl hza
   have hpos:0 < 1 - ‖q28 a Rsq z‖^2 := by
    rw [heq]
    have h1:0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    have h2:0 < ‖z - a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
    positivity
   show ‖q28 a Rsq z - 0‖ < 1
   rw [sub_zero]; nlinarith [norm_nonneg (q28 a Rsq z)]
  ext y; constructor
  · rintro ⟨z,hz,rfl⟩; exact hmap z hz
  · intro hy; exact ⟨q28 a Rsq y,hmap y hy,q33 hR (fun h => h12 (h ▸ hy))⟩
 conv_lhs => rw [← himg]
 rw [q40 hR (q54 n) h12]
 have h13:∀ z ∈ unitBall n,
   (Rsq / ‖z - a‖^2)^n *
     ((1 - ‖q28 a Rsq z‖^2)^(s - 1) /
      ‖a - q28 a Rsq z‖^((n:Q)+2*s)) =
    Rsq^(-s - 1)*((1 - ‖z‖^2)^(s - 1)*‖z - a‖^(2 - (n:Q))) := by
  intro z hz
  have hz1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using hz
  have hza:z ≠ a := fun h => h12 (h ▸ hz)
  have hnza:0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have h1z:0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have h14:‖a - q28 a Rsq z‖ = Rsq / ‖z - a‖ := by
   rw [norm_sub_rev]; exact q32 hR hza
  rw [q36 rfl hza,h14,
   mdr (mul_nonneg hR.le h1z.le) (sq_nonneg _),
   mul_rpow hR.le h1z.le,
   mdr hR.le hnza.le,
   div_pow,← rpow_natCast Rsq n,← rpow_natCast (‖z - a‖^2) n,
   show ‖z - a‖^2 = ‖z - a‖^(2:Q) by norm_cast,
   ← rpm hnza.le,← rpm hnza.le]
  have h11:Rsq^(n:Q)*Rsq^(s - 1) / Rsq^((n:Q)+2*s) = Rsq^(-s - 1) := by
   rw [← rpa hR,← rpow_sub hR]; congr 1; ring
  have h15:‖z - a‖^((n:Q)+2*s) /
    (‖z - a‖^((2:Q)*(n:Q))*‖z - a‖^((2:Q)*(s - 1))) =
    ‖z - a‖^(2 - (n:Q)) := by
   rw [← rpa hnza,← rpow_sub hnza]; congr 1; ring
  have hne1:‖z - a‖^((2:Q)*(n:Q)) ≠ 0 := (rpp hnza _).ne'
  have hne2:‖z - a‖^((2:Q)*(s - 1)) ≠ 0 := (rpp hnza _).ne'
  have hne3:‖z - a‖^((n:Q)+2*s) ≠ 0 := (rpp hnza _).ne'
  have hne4:Rsq^((n:Q)+2*s) ≠ 0 := (rpp hR _).ne'
  calc
   Rsq^(n:Q) / ‖z - a‖^((2:Q)*(n:Q)) *
     (Rsq^(s - 1)*(1 - ‖z‖^2)^(s - 1) / ‖z - a‖^((2:Q)*(s - 1)) /
      (Rsq^((n:Q)+2*s) / ‖z - a‖^((n:Q)+2*s)))
    = (Rsq^(n:Q)*Rsq^(s - 1) / Rsq^((n:Q)+2*s)) *
      ((1 - ‖z‖^2)^(s - 1) *
       (‖z - a‖^((n:Q)+2*s) /
        (‖z - a‖^((2:Q)*(n:Q))*‖z - a‖^((2:Q)*(s - 1))))) := by
     field_simp [hne1,hne2,hne3,hne4]
   _ = Rsq^(-s - 1)*((1 - ‖z‖^2)^(s - 1)*‖z - a‖^(2 - (n:Q))) := by
     rw [h11,h15]
 rw [sIc (q54 n) h13,
  icm,q64 hn hs0 hs1 ha]
 ring
lemma q66 {n:ℕ} {s:Q} (hn:1 ≤ n) (_hs0:0 < s)
  {u:W n} (hu0:u ≠ 0) (hu1:u ∈ unitBall n) :
  green s (0:W n) u =
   2*q0 n s*∫ ρ in Ioo ‖u‖ 1,(ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1) := by
 have hnu:0 < ‖u‖ := norm_pos_iff.mpr hu0
 have hnu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu1
 have h0in:(0:W n) ∈ unitBall n := by simp [unitBall]
 have h11:(0:W n) ∈ unitBall n /\ u ∈ unitBall n /\ (0:W n) ≠ u :=
  ⟨h0in,hu1,hu0.symm⟩
 unfold green
 rw [if_pos h11]
 simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_mul,zero_sub,norm_neg]
 change q0 n s*‖u‖^(2*s - (n:Q)) *
   ∫ t in (0:Q)..((1 - ‖u‖^2) / ‖u‖^2),t^(s - 1) / (1+t)^((n:Q) / 2) = _
 have h14:0 < (1 - ‖u‖^2) / ‖u‖^2 := div_pos (by nlinarith) (sq_pos_of_pos hnu)
 rw [intervalIntegral.integral_of_le h14.le,integral_Ioc_eq_integral_Ioo]
 let φ:Q -> Q := fun ρ => (ρ^2 - ‖u‖^2) / ‖u‖^2
 have himg:φ '' Ioo ‖u‖ 1 = Ioo 0 ((1 - ‖u‖^2) / ‖u‖^2) := by
  ext t; constructor
  ·
   rintro ⟨ρ,⟨hρ1,hρ2⟩,rfl⟩
   exact ⟨div_pos (by nlinarith) (sq_pos_of_pos hnu),
    div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hnu)⟩
  ·
   rintro ⟨ht0,ht1⟩
   refine ⟨sqrt (‖u‖^2*(1+t)),⟨?_,?_⟩,?_⟩
   ·
    conv_lhs => rw [← Real.sqrt_sq hnu.le]
    have hlt0:‖u‖^2 < ‖u‖^2*(1+t) := by nlinarith [sq_pos_of_pos hnu]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt0
   ·
    have hlt:‖u‖^2*(1+t) < 1 := by
     have := (lt_div_iff₀ (sq_pos_of_pos hnu)).mp ht1; linarith
    simpa using Real.sqrt_lt_sqrt (by positivity) hlt
   ·
    dsimp only [φ]
    rw [sq_sqrt (by positivity)]
    field_simp [hnu.ne']; ring
 have h12:∀ ρ ∈ Ioo ‖u‖ 1,HasDerivWithinAt φ (2*ρ / ‖u‖^2) (Ioo ‖u‖ 1) ρ := by
  intro ρ _
  have h1:HasDerivAt (fun x:Q => (x^2 - ‖u‖^2) / ‖u‖^2)
    ((2:ℕ)*ρ^(2 - 1) / ‖u‖^2) ρ :=
   ((hasDerivAt_pow 2 ρ).sub_const _).div_const _
  exact (h1.congr_deriv (by simp)).hasDerivWithinAt
 have hinj:InjOn φ (Ioo ‖u‖ 1) := by
  intro r1 hr1 r2 hr2 heq
  have hsq:r1^2 = r2^2 := by
   have := congr_arg (fun t => t*‖u‖^2+‖u‖^2) heq
   dsimp only [φ] at this
   rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnu.ne'),div_mul_cancel₀ _ (pow_ne_zero 2 hnu.ne')] at this
   linarith
  nlinarith [sq_nonneg (r1 - r2),lt_trans hnu hr1.1,lt_trans hnu hr2.1]
 rw [← himg,integral_image_eq_integral_abs_deriv_smul mIoo h12 hinj]
 rw [mul_assoc (q0 n s),← icm (‖u‖^(2*s - (n:Q))),
  mul_comm (2:Q) (q0 n s),mul_assoc (q0 n s),← icm (2:Q)]
 congr 1
 refine sIc mIoo fun ρ hρ => ?_
 have hρ0:0 < ρ := lt_trans hnu hρ.1
 have h13:0 < ρ^2 - ‖u‖^2 := by nlinarith [hρ.1]
 rw [smul_eq_mul,aP (div_pos (by positivity) (sq_pos_of_pos hnu))]
 dsimp only [φ]
 have h1t:1+(ρ^2 - ‖u‖^2) / ‖u‖^2 = ρ^2 / ‖u‖^2 := by
  field_simp [hnu.ne']; ring
 have h16:(‖u‖^2)^(s - 1) = ‖u‖^((2:Q)*(s - 1)) := by
  rw [show ‖u‖^2 = ‖u‖^(2:Q) by norm_cast,← rpm hnu.le]
 have h15:(‖u‖^2)^((n:Q) / 2) = ‖u‖^(n:Q) := by
  rw [show ‖u‖^2 = ‖u‖^(2:Q) by norm_cast,← rpm hnu.le]
  congr 1; ring
 have hρ2_n:(ρ^2)^((n:Q) / 2) = ρ^n := by
  rw [show ρ^2 = ρ^(2:Q) by norm_cast,← rpm hρ0.le,
   show (2:Q)*((n:Q) / 2) = (n:Q) by ring,rpow_natCast]
 rw [h1t,mdr h13.le (sq_nonneg _),mdr (sq_nonneg ρ) (sq_nonneg _),
  h16,h15,hρ2_n]
 have h17:‖u‖^(2*s - (n:Q))*(‖u‖^(n:Q) /
   (‖u‖^2*‖u‖^((2:Q)*(s - 1)))) = 1 := by
  rw [show ‖u‖^2 = ‖u‖^(2:Q) by norm_cast,← rpa hnu,← rpow_sub hnu,
   ← rpa hnu,
   show 2*s - (n:Q)+((n:Q) - ((2:Q)+2*(s - 1))) = 0 by ring,rpow_zero]
 have hρsplit:ρ / ρ^n = (ρ^(n - 1))⁻¹ := by
  have h:ρ^n = ρ^(n - 1)*ρ := by
   conv_lhs => rw [show n = n - 1+1 by omega,pow_succ]
  rw [h]
  field_simp [hρ0.ne',pow_ne_zero (n - 1) hρ0.ne']
 have hne1:‖u‖^2 ≠ 0 := pow_ne_zero 2 hnu.ne'
 have hne2:‖u‖^((2:Q)*(s - 1)) ≠ 0 := (rpp hnu _).ne'
 have hne3:‖u‖^(n:Q) ≠ 0 := (rpp hnu _).ne'
 have hne4:ρ^n ≠ 0 := pow_ne_zero n hρ0.ne'
 calc
  ‖u‖^(2*s - (n:Q)) *
    (2*ρ / ‖u‖^2 *
     ((ρ^2 - ‖u‖^2)^(s - 1) / ‖u‖^((2:Q)*(s - 1)) / (ρ^n / ‖u‖^(n:Q))))
   = 2*(‖u‖^(2*s - (n:Q))*(‖u‖^(n:Q) /
     (‖u‖^2*‖u‖^((2:Q)*(s - 1))))) *
     ((ρ^2 - ‖u‖^2)^(s - 1)*(ρ / ρ^n)) := by
    field_simp [hne1,hne2,hne3,hne4]
  _ = 2*((ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1)) := by
    rw [h17,hρsplit,mul_one,div_eq_mul_inv]
lemma q67 {n:ℕ} {s:Q} (hs0:0 < s) :
  ContinuousOn (fun r:Q => ∫ t in (0:Q)..r,t^(s - 1) / (1+t)^((n:Q) / 2)) (Ici 0) := by
 intro r hr
 have hint:∀ b ≥ (0:Q),
   IntervalIntegrable (fun t:Q => t^(s - 1) / (1+t)^((n:Q) / 2)) V 0 b := by
  intro b hb
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
  have hdom:IntegrableOn (fun t:Q => t^(s - 1)) (Ioo 0 b) V := by
   rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
   exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have ht0:0 < t := ht.1
  have h1t:(1:Q) ≤ (1+t)^((n:Q) / 2) :=
   Real.one_le_rpow (by linarith) (by positivity)
  rw [nnn (div_nonneg (rp0 ht0.le _) (by linarith))]
  exact div_le_self (rp0 ht0.le _) h1t
 have h11:IntegrableOn (fun t:Q => t^(s - 1) / (1+t)^((n:Q) / 2))
   (uIcc 0 (r+1)) V := by
  rw [Set.uIcc_of_le (by linarith [mem_Ici.mp hr]),integrableOn_Icc_iff_integrableOn_Ioo]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [mem_Ici.mp hr])).mp
   (hint (r+1) (by linarith [mem_Ici.mp hr]))
 have hc := intervalIntegral.continuousOn_primitive_interval (a := (0:Q)) (b := r+1) h11
 rw [Set.uIcc_of_le (by linarith [mem_Ici.mp hr])] at hc
 have hmem:r ∈ Icc (0:Q) (r+1) := ⟨hr,by linarith⟩
 have h12:Icc (0:Q) (r+1) ∈ 𝓝[Ici 0] r := by
  rw [mem_nhdsWithin]
  refine ⟨Iio (r+1),isOpen_Iio,by simp,?_⟩
  intro x ⟨hx1,hx2⟩
  exact ⟨hx2,le_of_lt hx1⟩
 exact (hc r hmem).mono_of_mem_nhdsWithin h12
lemma q68 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (x y:W n) :
  0 ≤ green s x y := by
 unfold green
 split_ifs with h
 ·
  have hx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using h.1
  have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using h.2.1
  have hκ := q9 hn hs0
  have hr:0 ≤ (1 - ‖x‖^2)*(1 - ‖y‖^2) / ‖x - y‖^2 :=
   div_nonneg (mul_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y]))
    (sq_nonneg _)
  have h11:0 ≤ ∫ t in (0:Q)..((1 - ‖x‖^2)*(1 - ‖y‖^2) / ‖x - y‖^2),
    t^(s - 1) / (1+t)^((n:Q) / 2) := by
   rw [intervalIntegral.integral_of_le hr]
   exact integral_nonneg_of_ae (aem measurableSet_Ioc fun t ht => by
    dsimp only [Pi.zero_apply]
    have:0 < t := ht.1
    have:0 < 1+t := by linarith
    positivity)
  exact mul_nonneg (mul_nonneg hκ.le (rp0 (norm_nonneg _) _)) h11
 · exact le_rfl
lemma q69 {n:ℕ} {s:Q} (hs0:0 < s) (x:W n) :
  AEStronglyMeasurable (green s x) (V.restrict (unitBall n)) := by
 open Classical in
 let gAux:Q -> Q := fun r => ∫ t in (0:Q)..r,t^(s - 1) / (1+t)^((n:Q) / 2)
 have h11:Continuous (fun r:Q => gAux (max 0 r)) :=
  (q67 hs0).comp_continuous (continuous_const.max continuous_id)
   (fun r => le_max_left 0 r)
 let G':W n -> Q := fun y =>
  if x ∈ unitBall n /\ y ∈ unitBall n /\ x ≠ y then
   q0 n s*‖x - y‖^(2*s - (n:Q)) *
    gAux (max 0 ((1 - ‖x‖^2)*(1 - ‖y‖^2) / ‖x - y‖^2))
  else 0
 have hmeas':Measurable G' := by
  refine Measurable.ite ?_ ?_ measurable_const
  ·
   have hset:{y:W n | x ∈ unitBall n /\ y ∈ unitBall n /\ x ≠ y} =
     (if x ∈ unitBall n then unitBall n \ {x} else ∅) := by
    ext y; by_cases hx:x ∈ unitBall n <;> simp [hx,eq_comm]
   rw [hset]
   split_ifs
   · exact (q54 n).diff (measurableSet_singleton x)
   · exact MeasurableSet.empty
  · exact (measurable_const.mul (by fun_prop)).mul (h11.measurable.comp (by fun_prop))
 have heq:green s x = G' := by
  ext y; unfold green G'; dsimp only [q0,gAux]
  split_ifs with h
  ·
   have hx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using h.1
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using h.2.1
   have hr:0 ≤ (1 - ‖x‖^2)*(1 - ‖y‖^2) / ‖x - y‖^2 :=
    div_nonneg (mul_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y]))
     (sq_nonneg _)
   rw [max_eq_right hr]
  · rfl
 rw [heq]
 exact hmeas'.aestronglyMeasurable
lemma q70 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {v:W n} (hv:1 < ‖v‖) :
  normalDerivative s (green s (0:W n)) v = -poisson s (0:W n) v := by
 have h35:v ∉ unitBall n := by
  intro h
  have:‖v‖ < 1 := by simpa [unitBall,mem_ball] using h
  linarith
 have hgv0:green s (0:W n) v = 0 := by
  unfold green; rw [if_neg (fun h => h35 h.2.1)]
 unfold normalDerivative
 simp_rw [hgv0,zero_sub,neg_div]
 rw [integral_neg,mul_neg]
 congr 1
 have h30:∫⁻ u in unitBall n,ENNReal.ofReal (green s 0 u / ‖v - u‖^((n:Q)+2*s)) =
   ENNReal.ofReal (2*q0 n s) *
    ∫⁻ ρ in Ioo (0:Q) 1,
     ENNReal.ofReal (ρ^(-(n:Q)+1)) *
      ∫⁻ u in ball (0:W n) ρ,
       ENNReal.ofReal ((ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s)) := by
  have h16:∫⁻ u in unitBall n,ENNReal.ofReal (green s 0 u / ‖v - u‖^((n:Q)+2*s)) =
    ∫⁻ u in unitBall n \ {(0:W n)},
     ENNReal.ofReal (2*q0 n s *
      (∫ ρ in Ioo ‖u‖ 1,(ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1)) /
      ‖v - u‖^((n:Q)+2*s)) := by
   have h19:(unitBall n \ {(0:W n)}:Set (W n)) =ᵐ[V] unitBall n := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null (t := ∅) (fun _ h => h.2 h.1.1) measure_empty
    ·
     have hsub:unitBall n \ (unitBall n \ {(0:W n)}) ⊆ {(0:W n)} := by
      intro x hx; by_contra h0; exact hx.2 ⟨hx.1,h0⟩
     exact measure_mono_null hsub (by
      have:Nontrivial (W n) := by
       refine ⟨⟨0,EuclideanSpace.single ⟨0,by omega⟩ (1:Q),?_⟩⟩
       intro h; have h0 := congr_arg (fun w:W n => w ⟨0,by omega⟩) h; simp at h0
      exact measure_singleton 0)
   rw [← setLIntegral_congr h19]
   refine setLIntegral_congr_fun
    ((q54 n).diff (measurableSet_singleton 0)) fun u hu => ?_
   rw [q66 hn hs0 hu.2 hu.1]
  let G:W n × Q -> ENNReal := fun p =>
   if ‖p.1‖ < p.2 then
    ENNReal.ofReal ((p.2^2 - ‖p.1‖^2)^(s - 1) / (p.2^(n - 1)*‖v - p.1‖^((n:Q)+2*s)))
   else 0
  have h13:Measurable G := by
   refine Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd) ?_ measurable_const
   exact Measurable.ennreal_ofReal (by fun_prop)
  have hlhs:∫⁻ u in unitBall n \ {(0:W n)},
     ENNReal.ofReal (2*q0 n s *
      (∫ ρ in Ioo ‖u‖ 1,(ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1)) /
      ‖v - u‖^((n:Q)+2*s)) =
    ENNReal.ofReal (2*q0 n s) *
     ∫⁻ u in unitBall n,∫⁻ ρ in Ioo (0:Q) 1,G (u,ρ) := by
   have h19:(unitBall n \ {(0:W n)}:Set (W n)) =ᵐ[V] unitBall n := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null (t := ∅) (fun _ h => h.2 h.1.1) measure_empty
    ·
     have hsub:unitBall n \ (unitBall n \ {(0:W n)}) ⊆ {(0:W n)} := by
      intro x hx; by_contra h0; exact hx.2 ⟨hx.1,h0⟩
     exact measure_mono_null hsub (by
      have:Nontrivial (W n) := by
       refine ⟨⟨0,EuclideanSpace.single ⟨0,by omega⟩ (1:Q),?_⟩⟩
       intro h; have h0 := congr_arg (fun w:W n => w ⟨0,by omega⟩) h; simp at h0
      exact measure_singleton 0)
   rw [← setLIntegral_congr h19,
    ← lintegral_const_mul _ (h13.lintegral_prod_right')]
   refine setLIntegral_congr_fun
    ((q54 n).diff (measurableSet_singleton 0)) fun u hu => ?_
   have hu0:0 < ‖u‖ := norm_pos_iff.mpr hu.2
   have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu.1
   have hvu:0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => h35 (h ▸ hu.1)))
   have hint_ρ:IntegrableOn (fun ρ:Q => (ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1))
     (Ioo ‖u‖ 1) V := by
    have hdom:IntegrableOn (fun ρ:Q => (‖u‖^(s - 1) / ‖u‖^(n - 1))*(ρ - ‖u‖)^(s - 1))
      (Ioo ‖u‖ 1) V := by
     rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hu1.le]
     refine IntervalIntegrable.const_mul ?_ _
     simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - ‖u‖)
      (by linarith:(-1:Q) < s - 1)).comp_sub_right ‖u‖
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem mIoo] with ρ hρ
    have hρ0:0 < ρ := lt_trans hu0 hρ.1
    have h18:0 < ρ^2 - ‖u‖^2 := by nlinarith [hρ.1]
    have hsub:0 < ρ - ‖u‖ := by linarith [hρ.1]
    rw [nnn (div_nonneg (rp0 h18.le _) (pow_nonneg hρ0.le _))]
    have h1:(ρ^2 - ‖u‖^2)^(s - 1) ≤ (‖u‖*(ρ - ‖u‖))^(s - 1) :=
     rpnp (by positivity) (by nlinarith [hρ.1]) (by linarith)
    rw [mul_rpow hu0.le hsub.le] at h1
    have h2:‖u‖^(n - 1) ≤ ρ^(n - 1) := pow_le_pow_left₀ hu0.le hρ.1.le _
    calc
     (ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1)
      ≤ (‖u‖^(s - 1)*(ρ - ‖u‖)^(s - 1)) / ‖u‖^(n - 1) :=
       div_le_div₀ (by positivity) h1 (pow_pos hu0 _) h2
     _ = ‖u‖^(s - 1) / ‖u‖^(n - 1)*(ρ - ‖u‖)^(s - 1) := by ring
   have hκ:0 < 2*q0 n s := mul_pos two_pos (q9 hn hs0)
   have h20:2*q0 n s*(∫ ρ in Ioo ‖u‖ 1,(ρ^2 - ‖u‖^2)^(s - 1) / ρ^(n - 1)) /
      ‖v - u‖^((n:Q)+2*s) =
     (2*q0 n s)*∫ ρ in Ioo ‖u‖ 1,
      (ρ^2 - ‖u‖^2)^(s - 1) / (ρ^(n - 1)*‖v - u‖^((n:Q)+2*s)) := by
    rw [mul_div_assoc,← integral_div]
    congr 1
    refine sIc mIoo fun ρ _ => ?_
    rw [div_div]
   rw [h20,ENNReal.ofReal_mul hκ.le]
   congr 1
   rw [ofReal_integral_eq_lintegral_ofReal
    ((hint_ρ.div_const _).congr (aem mIoo fun _ _ => div_div _ _ _))
    (aem mIoo fun ρ hρ => by
     change (0:Q) ≤ _
     have:0 < ρ := lt_trans hu0 hρ.1
     have:0 < ρ^2 - ‖u‖^2 := by nlinarith [hρ.1]
     positivity)]
   rw [← lintegral_indicator mIoo,
    ← lintegral_indicator mIoo]
   congr 1; ext ρ
   by_cases h1:ρ ∈ Ioo (0:Q) 1 <;> by_cases h2:‖u‖ < ρ
   · simp [Set.indicator,G,h1,h2,h1.2]
   · simp [Set.indicator,G,h1,h2]
   ·
    have:ρ ∉ Ioo ‖u‖ 1 := fun hρ => h1 ⟨lt_trans hu0 hρ.1,hρ.2⟩
    simp [Set.indicator,h1,this]
   ·
    have:ρ ∉ Ioo ‖u‖ 1 := fun hρ => h1 ⟨lt_trans hu0 hρ.1,hρ.2⟩
    simp [Set.indicator,h1,this]
  rw [h16,hlhs]
  congr 1
  rw [lintegral_lintegral_swap h13.aemeasurable]
  refine setLIntegral_congr_fun mIoo fun ρ hρ => ?_
  have hρ0:0 < ρ := hρ.1
  have hρ1:ρ < 1 := hρ.2
  have hcut:∫⁻ u in unitBall n,G (u,ρ) =
    ∫⁻ u in ball (0:W n) ρ,
     ENNReal.ofReal (ρ^(-(n:Q)+1)) *
      ENNReal.ofReal ((ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s)) := by
   rw [← lintegral_indicator (q54 n),
    ← lintegral_indicator isOpen_ball.measurableSet]
   congr 1; ext u
   by_cases hu:u ∈ ball (0:W n) ρ
   ·
    have h33:‖u‖ < ρ := by simpa [mem_ball] using hu
    have hu_b:u ∈ unitBall n := by
     show ‖u - 0‖ < 1; rw [sub_zero]; exact lt_trans h33 hρ1
    simp only [indicator_of_mem hu,indicator_of_mem hu_b,G,if_pos h33]
    rw [← ENNReal.ofReal_mul (rp0 hρ0.le _)]
    congr 1
    have hpow:ρ^(-(n:Q)+1) = (ρ^(n - 1))⁻¹ := by
     rw [show (-(n:Q)+1) = -(((n - 1:ℕ):Q)) by rw [Nat.cast_sub hn]; simp; ring,
      rpn hρ0.le,rpow_natCast]
    rw [hpow]; ring
   ·
    have h34:¬(‖u‖ < ρ) := fun h => hu (by simpa [mem_ball] using h)
    simp [Set.indicator,hu,G,h34]
  rw [hcut,lintegral_const_mul _ (by fun_prop)]
 have h22:∀ ρ ∈ Ioo (0:Q) 1,
   ∫⁻ u in ball (0:W n) ρ,
     ENNReal.ofReal ((ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s)) =
    ENNReal.ofReal (q4 n s*‖v‖^(2 - (n:Q)) *
     ρ^((n:Q)+2*s - 2)*(‖v‖^2 - ρ^2)^(-s - 1)) := by
  intro ρ hρ
  have hρ0:0 < ρ := hρ.1
  have hρ1:ρ < 1 := hρ.2
  have h29:∫ u in ball (0:W n) ρ,
     (ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s) =
    ρ^(-2:Q)*∫ w in unitBall n,
     (1 - ‖w‖^2)^(s - 1) / ‖ρ⁻¹ • v - w‖^((n:Q)+2*s) := by
   have himg:(fun w:W n => ρ • w) '' unitBall n = ball (0:W n) ρ := by
    ext u; constructor
    ·
     rintro ⟨w,hw,rfl⟩
     have hw1:‖w‖ < 1 := by simpa [unitBall,mem_ball] using hw
     show ‖ρ • w - 0‖ < ρ
     rw [sub_zero,norm_smul,nnn hρ0.le]; nlinarith
    ·
     intro hu
     have hu1:‖u‖ < ρ := by simpa [mem_ball] using hu
     refine ⟨ρ⁻¹ • u,?_,smul_inv_smul₀ hρ0.ne' u⟩
     show ‖ρ⁻¹ • u - 0‖ < 1
     rw [sub_zero,norm_smul,nnn (inv_nonneg.mpr hρ0.le)]
     exact (inv_mul_lt_iff₀ hρ0).mpr (by simpa using hu1)
   have h17:∀ w ∈ unitBall n,
     HasFDerivWithinAt (fun z:W n => ρ • z)
      (ρ • ContinuousLinearMap.id Q (W n)) (unitBall n) w :=
    fun w _ => ((hasFDerivAt_id w).const_smul ρ).hasFDerivWithinAt
   have hinj:InjOn (fun z:W n => ρ • z) (unitBall n) :=
    fun _ _ _ _ h => smul_right_injective (W n) hρ0.ne' h
   rw [← himg,integral_image_eq_integral_abs_det_fderiv_smul V
    (q54 n) h17 hinj,← icm]
   refine sIc (q54 n) fun w hw => ?_
   have hw1:‖w‖ < 1 := by simpa [unitBall,mem_ball] using hw
   have h1w:0 < 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
   have hdet : |(ρ • ContinuousLinearMap.id Q (W n)).det| = ρ^n := by
    change |LinearMap.det (ρ • LinearMap.id)| = ρ^n
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,q19,aP (pow_pos hρ0 _)]
   rw [smul_eq_mul,hdet,norm_smul,nnn hρ0.le,mul_pow]
   have h31:ρ^2 - ρ^2*‖w‖^2 = ρ^2*(1 - ‖w‖^2) := by ring
   have h32:v - ρ • w = ρ • (ρ⁻¹ • v - w) := by
    rw [smul_sub,smul_inv_smul₀ hρ0.ne']
   have h36:0 < ‖ρ⁻¹ • v - w‖ := by
    have h1:1 < ‖ρ⁻¹ • v‖ := by
     rw [norm_smul,nnn (inv_nonneg.mpr hρ0.le)]
     exact (one_lt_inv_mul₀ hρ0).mpr (lt_trans hρ1 hv)
    have htri := norm_sub_norm_le (ρ⁻¹ • v) w
    linarith
   rw [h31,h32,norm_smul,nnn hρ0.le,
    mul_rpow (sq_nonneg ρ) h1w.le,
    mul_rpow hρ0.le h36.le,
    show ρ^2 = ρ^(2:Q) by norm_cast,← rpm hρ0.le,
    ← rpow_natCast ρ n]
   have hρpow:ρ^(n:Q)*ρ^((2:Q)*(s - 1)) / ρ^((n:Q)+2*s) = ρ^(-2:Q) := by
    rw [← rpa hρ0,← rpow_sub hρ0]; congr 1; ring
   have hne1:ρ^((n:Q)+2*s) ≠ 0 := (rpp hρ0 _).ne'
   have hne2:‖ρ⁻¹ • v - w‖^((n:Q)+2*s) ≠ 0 := (rpp h36 _).ne'
   calc
    ρ^(n:Q)*(ρ^((2:Q)*(s - 1))*(1 - ‖w‖^2)^(s - 1) /
       (ρ^((n:Q)+2*s)*‖ρ⁻¹ • v - w‖^((n:Q)+2*s)))
     = (ρ^(n:Q)*ρ^((2:Q)*(s - 1)) / ρ^((n:Q)+2*s)) *
       ((1 - ‖w‖^2)^(s - 1) / ‖ρ⁻¹ • v - w‖^((n:Q)+2*s)) := by
      field_simp [hne1,hne2]
    _ = ρ^(-2:Q)*((1 - ‖w‖^2)^(s - 1) / ‖ρ⁻¹ • v - w‖^((n:Q)+2*s)) := by
      rw [hρpow]
  have h14:1 < ‖ρ⁻¹ • v‖ := by
   rw [norm_smul,nnn (inv_nonneg.mpr hρ0.le)]
   exact (one_lt_inv_mul₀ hρ0).mpr (lt_trans hρ1 hv)
  have hval:∫ u in ball (0:W n) ρ,
     (ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s) =
    q4 n s*‖v‖^(2 - (n:Q)) *
     ρ^((n:Q)+2*s - 2)*(‖v‖^2 - ρ^2)^(-s - 1) := by
   rw [h29,q65 hn hs0 hs1 h14]
   have hnv:0 < ‖v‖ := by linarith
   have h18:0 < ‖v‖^2 - ρ^2 := by nlinarith
   have h26:‖ρ⁻¹ • v‖ = ‖v‖ / ρ := by
    rw [norm_smul,nnn (inv_nonneg.mpr hρ0.le),inv_mul_eq_div]
   rw [h26,mdr hnv.le hρ0.le]
   have hsub:(‖v‖ / ρ)^2 - 1 = (‖v‖^2 - ρ^2) / ρ^2 := by
    rw [div_pow]; field_simp [hρ0.ne']
   have hρ2:(ρ^2)^(-s - 1) = ρ^((2:Q)*(-s - 1)) := by
    rw [show ρ^2 = ρ^(2:Q) by norm_cast,← rpm hρ0.le]
   rw [hsub,mdr h18.le (sq_nonneg ρ),hρ2]
   have hρcomb:ρ^(-2:Q) / (ρ^(2 - (n:Q))*ρ^((2:Q)*(-s - 1))) =
     ρ^((n:Q)+2*s - 2) := by
    rw [← rpa hρ0,← rpow_sub hρ0]; congr 1; ring
   have hne1:ρ^(2 - (n:Q)) ≠ 0 := (rpp hρ0 _).ne'
   have hne2:ρ^((2:Q)*(-s - 1)) ≠ 0 := (rpp hρ0 _).ne'
   calc
    ρ^(-2:Q)*(q4 n s*(‖v‖^(2 - (n:Q)) / ρ^(2 - (n:Q))) *
       ((‖v‖^2 - ρ^2)^(-s - 1) / ρ^((2:Q)*(-s - 1))))
     = q4 n s*‖v‖^(2 - (n:Q)) *
       (ρ^(-2:Q) / (ρ^(2 - (n:Q))*ρ^((2:Q)*(-s - 1)))) *
       (‖v‖^2 - ρ^2)^(-s - 1) := by
      field_simp [hne1,hne2]
    _ = q4 n s*‖v‖^(2 - (n:Q)) *
       ρ^((n:Q)+2*s - 2)*(‖v‖^2 - ρ^2)^(-s - 1) := by
      rw [hρcomb]
  have h24:IntegrableOn (fun u:W n =>
     (ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s))
    (ball (0:W n) ρ) V := by
   have hpos:0 < q4 n s*‖v‖^(2 - (n:Q)) *
     ρ^((n:Q)+2*s - 2)*(‖v‖^2 - ρ^2)^(-s - 1) := by
    have h1 := q11 hn hs0
    have h2:0 < ‖v‖ := by linarith
    have h3:0 < ‖v‖^2 - ρ^2 := by nlinarith
    positivity
   exact q55 (hval ▸ hpos.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal h24
   (aem isOpen_ball.measurableSet fun u hu => by
    show 0 ≤ _
    have hu1:‖u‖ < ρ := by simpa [mem_ball] using hu
    have h1:0 < ρ^2 - ‖u‖^2 := by nlinarith [norm_nonneg u]
    positivity),hval]
 have h28:∫ ρ in Ioo (0:Q) 1,
    ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1) =
   (2*s)⁻¹*‖v‖^(-2:Q)*(‖v‖^2 - 1)^(-s) := by
  have hnv:0 < ‖v‖ := by linarith
  have hv1:0 < ‖v‖^2 - 1 := by nlinarith
  let F:Q -> Q := fun ρ => (2*s)⁻¹*‖v‖^(-2:Q)*(ρ^2 / (‖v‖^2 - ρ^2))^s
  have h12:∀ ρ ∈ Ioo (0:Q) 1,
    HasDerivAt F (ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1)) ρ := by
   intro ρ hρ
   have hρ0:0 < ρ := hρ.1
   have h18:0 < ‖v‖^2 - ρ^2 := by nlinarith [hρ.2]
   have hdiv:HasDerivAt (fun x:Q => x^2 / (‖v‖^2 - x^2))
     (2*ρ*‖v‖^2 / (‖v‖^2 - ρ^2)^2) ρ := by
    have hnum := hasDerivAt_pow 2 ρ
    have hden := (hasDerivAt_const ρ (‖v‖^2)).sub (hasDerivAt_pow 2 ρ)
    have h := hnum.div hden h18.ne'
    exact h.congr_deriv (by simp; ring)
   have hrp := (hdiv.rpow_const (p := s) (Or.inl (div_pos (sq_pos_of_pos hρ0) h18).ne')).const_mul
    ((2*s)⁻¹*‖v‖^(-2:Q))
   exact hrp.congr_deriv (by
    have hρ2:(ρ^2)^(s - 1) = ρ^((2:Q)*(s - 1)) := by
     rw [show ρ^2 = ρ^(2:Q) by norm_cast,← rpm hρ0.le]
    rw [mdr (sq_nonneg ρ) h18.le,hρ2]
    have hρp:ρ*ρ^((2:Q)*(s - 1)) = ρ^(2*s - 1) := by
     conv_lhs => arg 1; rw [← rpow_one ρ]
     rw [← rpa hρ0]; congr 1; ring
    have hvp:‖v‖^(-2:Q)*‖v‖^2 = 1 := by
     rw [show ‖v‖^2 = ‖v‖^(2:Q) by norm_cast,← rpa hnv]
     simp
    have hdp:((‖v‖^2 - ρ^2)^(s - 1)*(‖v‖^2 - ρ^2)^2)⁻¹ =
      (‖v‖^2 - ρ^2)^(-s - 1) := by
     rw [show (‖v‖^2 - ρ^2)^2 = (‖v‖^2 - ρ^2)^(2:Q) by norm_cast,
      ← rpa h18,← rpn h18.le]
     congr 1; ring
    have hs0':s ≠ 0 := hs0.ne'
    have hdne:(‖v‖^2 - ρ^2)^(s - 1) ≠ 0 := (rpp h18 _).ne'
    have h21:(‖v‖^2 - ρ^2)^2 ≠ 0 := pow_ne_zero 2 h18.ne'
    calc
     (2*s)⁻¹*‖v‖^(-2:Q) *
       (2*ρ*‖v‖^2 / (‖v‖^2 - ρ^2)^2*s *
        (ρ^((2:Q)*(s - 1)) / (‖v‖^2 - ρ^2)^(s - 1)))
      = ((2*s)⁻¹*(2*s))*(‖v‖^(-2:Q)*‖v‖^2) *
        (ρ*ρ^((2:Q)*(s - 1))) *
        ((‖v‖^2 - ρ^2)^(s - 1)*(‖v‖^2 - ρ^2)^2)⁻¹ := by
       field_simp [hs0',hdne,h21]
     _ = ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1) := by
       rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs0'),hvp,hρp,hdp,one_mul,one_mul])
  have h11:ContinuousOn F (Icc 0 1) := by
   refine ContinuousOn.mul continuousOn_const ?_
   refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr hs0.le)
   refine (continuousOn_pow 2).div (continuousOn_const.sub (continuousOn_pow 2)) ?_
   intro x hx; have:x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
   linarith
  have hint_ρ:IntervalIntegrable (fun ρ:Q => ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1)) V 0 1 := by
   rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
   have hdom:IntegrableOn (fun ρ:Q => ρ^(2*s - 1)*(‖v‖^2 - 1)^(-s - 1)) (Ioo 0 1) V := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
   refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with ρ hρ
   have h18:0 < ‖v‖^2 - ρ^2 := by nlinarith [hρ.1,hρ.2]
   rw [nnn (mul_nonneg (rp0 hρ.1.le _) (rp0 h18.le _))]
   exact mul_le_mul_of_nonneg_left
    (rpnp hv1 (by nlinarith [hρ.1,hρ.2]) (by linarith))
    (rp0 hρ.1.le _)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
   intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one h11 h12 hint_ρ]
  dsimp only [F]
  rw [zero_pow (by norm_num:2 ≠ 0),zero_div,zero_rpow hs0.ne',mul_zero,sub_zero,
   one_pow,one_div,inv_rpow hv1.le,← rpn hv1.le]
 have h25 :
   ∫⁻ u in unitBall n,ENNReal.ofReal (green s 0 u / ‖v - u‖^((n:Q)+2*s)) =
    ENNReal.ofReal (poisson s 0 v / normalization n s) := by
  rw [h30]
  have hcongr_ρ:∀ ρ ∈ Ioo (0:Q) 1,
    ENNReal.ofReal (ρ^(-(n:Q)+1)) *
     ∫⁻ u in ball (0:W n) ρ,
      ENNReal.ofReal ((ρ^2 - ‖u‖^2)^(s - 1) / ‖v - u‖^((n:Q)+2*s)) =
    ENNReal.ofReal (q4 n s*‖v‖^(2 - (n:Q))) *
     ENNReal.ofReal (ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1)) := by
   intro ρ hρ
   have hρ0:0 < ρ := hρ.1
   have h18:0 < ‖v‖^2 - ρ^2 := by nlinarith [hρ.2]
   have hnv:0 < ‖v‖ := by linarith
   have hbb := q11 hn hs0
   rw [h22 ρ hρ,← ENNReal.ofReal_mul (rp0 hρ0.le _),
    ← ENNReal.ofReal_mul (by positivity)]
   congr 1
   have hρp:ρ^(-(n:Q)+1)*ρ^((n:Q)+2*s - 2) = ρ^(2*s - 1) := by
    rw [← rpa hρ0]; congr 1; ring
   calc
    ρ^(-(n:Q)+1) *
      (q4 n s*‖v‖^(2 - (n:Q))*ρ^((n:Q)+2*s - 2) *
       (‖v‖^2 - ρ^2)^(-s - 1))
     = (q4 n s*‖v‖^(2 - (n:Q))) *
       ((ρ^(-(n:Q)+1)*ρ^((n:Q)+2*s - 2))*(‖v‖^2 - ρ^2)^(-s - 1)) := by ring
    _ = (q4 n s*‖v‖^(2 - (n:Q))) *
       (ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1)) := by rw [hρp]
  rw [setLIntegral_congr_fun mIoo hcongr_ρ,
   lintegral_const_mul _ (by fun_prop)]
  have hint_ρ:IntegrableOn (fun ρ:Q => ρ^(2*s - 1)*(‖v‖^2 - ρ^2)^(-s - 1))
    (Ioo 0 1) V := by
   have hv1:0 < ‖v‖^2 - 1 := by nlinarith
   have hdom:IntegrableOn (fun ρ:Q => ρ^(2*s - 1)*(‖v‖^2 - 1)^(-s - 1)) (Ioo 0 1) V := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
   refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with ρ hρ
   have h18:0 < ‖v‖^2 - ρ^2 := by nlinarith [hρ.1,hρ.2]
   rw [nnn (mul_nonneg (rp0 hρ.1.le _) (rp0 h18.le _))]
   exact mul_le_mul_of_nonneg_left
    (rpnp hv1 (by nlinarith [hρ.1,hρ.2]) (by linarith))
    (rp0 hρ.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ
   (aem mIoo fun ρ hρ => by
    dsimp only [Pi.zero_apply]
    have:0 < ρ := hρ.1
    have:0 < ‖v‖^2 - ρ^2 := by nlinarith [hρ.1,hρ.2]
    positivity),
   h28]
  have hnv:0 < ‖v‖ := by linarith
  have hv1:0 < ‖v‖^2 - 1 := by nlinarith
  have hbb := q11 hn hs0
  have hκ := q9 hn hs0
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold poisson
  simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,mul_one,
   zero_sub,norm_neg]
  change 2*q0 n s*(q4 n s*‖v‖^(2 - (n:Q)) *
    ((2*s)⁻¹*‖v‖^(-2:Q)*(‖v‖^2 - 1)^(-s))) =
   q1 n s / ((‖v‖^2 - 1)^s*‖v‖^n) / normalization n s
  have hvp:‖v‖^(2 - (n:Q))*‖v‖^(-2:Q) = (‖v‖^n)⁻¹ := by
   rw [← rpa hnv,show (2 - (n:Q))+(-2:Q) = -(n:Q) by ring,
    rpn hnv.le,rpow_natCast]
  have hc := q12 hn hs0 hs1
  have h27:normalization n s ≠ 0 := (q8 hn hs0 hs1).ne'
  have hs0':s ≠ 0 := hs0.ne'
  rw [rpn hv1.le,← hc]
  calc
   2*q0 n s*(q4 n s*‖v‖^(2 - (n:Q)) *
      ((2*s)⁻¹*‖v‖^(-2:Q)*((‖v‖^2 - 1)^s)⁻¹))
    = (q0 n s*q4 n s / s)*(‖v‖^(2 - (n:Q))*‖v‖^(-2:Q)) *
      ((‖v‖^2 - 1)^s)⁻¹ := by field_simp [hs0']
   _ = (q0 n s*q4 n s / s)*(‖v‖^n)⁻¹*((‖v‖^2 - 1)^s)⁻¹ := by rw [hvp]
   _ = normalization n s*q0 n s*q4 n s / s / ((‖v‖^2 - 1)^s*‖v‖^n) /
      normalization n s := by
     field_simp [h27,hs0',pow_ne_zero n hnv.ne',(rpp hv1 s).ne']
 have h23:IntegrableOn (fun u:W n => green s 0 u / ‖v - u‖^((n:Q)+2*s))
   (unitBall n) V := by
  have hasm:AEStronglyMeasurable (fun u:W n => green s 0 u / ‖v - u‖^((n:Q)+2*s))
    (V.restrict (unitBall n)) := by
   have h1 := (q69 hs0 0).mul
    (Measurable.aestronglyMeasurable (f := fun u:W n => (‖v - u‖^((n:Q)+2*s))⁻¹) (by fun_prop))
   exact h1.congr (Eventually.of_forall fun u => (div_eq_mul_inv _ _).symm)
  refine ⟨hasm,?_⟩
  rw [hasFiniteIntegral_iff_ofReal
   (aem (q54 n) fun u _ =>
    div_nonneg (q68 hn hs0 0 u) (rp0 (norm_nonneg _) _))]
  rw [h25]
  exact ENNReal.ofReal_lt_top
 have h15 := congr_arg ENNReal.toReal h25
 rw [← ofReal_integral_eq_lintegral_ofReal h23
   (aem (q54 n) fun u _ =>
    div_nonneg (q68 hn hs0 0 u) (rp0 (norm_nonneg _) _)),
  ENNReal.toReal_ofReal (integral_nonneg_of_ae
   (aem (q54 n) fun u _ =>
    div_nonneg (q68 hn hs0 0 u) (rp0 (norm_nonneg _) _))),
  ENNReal.toReal_ofReal (by
   have h1 := q8 hn hs0 hs1
   have h2:0 ≤ poisson s 0 v := by
    unfold poisson
    have hpc := q10 hn hs0 hs1
    have hv1:0 < ‖v‖^2 - 1 := by nlinarith
    have hnv:0 < ‖v‖ := by linarith
    simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,mul_one,
     zero_sub,norm_neg]
    change 0 ≤ q1 n s / ((‖v‖^2 - 1)^s*‖v‖^n)
    positivity
   positivity)] at h15
 rw [h15,mul_div_cancel₀ _ (q8 hn hs0 hs1).ne']
lemma q71 {n:ℕ} {s:Q} (_hs0:0 < s) {x:W n}
  (hx0:x ≠ 0) (hx1:x ∈ unitBall n) {u:W n} (hu1:u ∈ unitBall n) :
  let c := (‖x‖^2)⁻¹ • x
  let Rsq := (1 - ‖x‖^2) / ‖x‖^2
  green s x (q30 x u) =
   (Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q))*green s 0 u := by
 intro c Rsq
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 have hnx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using hx1
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]
  field_simp [hnx.ne']
 have h16:Rsq = ‖c‖^2 - 1 := by rw [hnc]; dsimp [Rsq]; field_simp [hnx.ne']
 have hc0:(0:W n) ≠ c := by
  intro h; have := congr_arg norm h; rw [norm_zero,hnc] at this
  exact (inv_pos.mpr hnx).ne' this.symm
 have hcu:u ≠ c := by
  intro h
  have h18:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu1
  rw [h,hnc] at h18
  have:1 < ‖x‖⁻¹ := (one_lt_inv₀ hnx).mpr hnx1
  linarith
 have hm0:q30 x 0 = x := q42 hx0
 have h12:q30 x u ∈ unitBall n := by
  rw [← q41 hx0 hnx1]
  exact ⟨u,hu1,rfl⟩
 by_cases hu0:u = 0
 ·
  subst hu0
  rw [hm0]
  unfold green
  simp
 have h13:x ≠ q30 x u := by
  intro h
  conv_lhs at h => rw [← hm0]
  have := congr_arg (q30 x) h
  rw [q30,q33 hR hc0,q33 hR hcu] at this
  exact hu0 this.symm
 have h0in:(0:W n) ∈ unitBall n := by simp [unitBall]
 unfold green
 rw [if_pos ⟨hx1,h12,h13⟩,if_pos ⟨h0in,hu1,Ne.symm hu0⟩]
 have h11:‖x - q30 x u‖ = Rsq*‖(0:W n) - u‖ / (‖c‖*‖u - c‖) := by
  conv_lhs => arg 1; arg 1; rw [← hm0]
  rw [q30,q35 hR hc0 hcu,zero_sub,norm_neg,zero_sub,norm_neg]
 have h17:(1 - ‖x‖^2)*(1 - ‖q30 x u‖^2) / ‖x - q30 x u‖^2 =
   (1 - ‖(0:W n)‖^2)*(1 - ‖u‖^2) / ‖(0:W n) - u‖^2 := by
  have h1x:1 - ‖x‖^2 = Rsq*(1 - ‖(0:W n)‖^2) / ‖(0:W n) - c‖^2 := by
   conv_lhs => rw [← hm0]
   rw [q30,q36 h16 hc0]
  have h1u:1 - ‖q30 x u‖^2 = Rsq*(1 - ‖u‖^2) / ‖u - c‖^2 :=
   q36 h16 hcu
  rw [h1x,h1u,h11,zero_sub,norm_neg,zero_sub,norm_neg,norm_zero,
   zero_pow (by norm_num:2 ≠ 0),sub_zero,mul_one,one_mul]
  have hnc0:‖c‖ ≠ 0 := by rw [hnc]; exact (inv_pos.mpr hnx).ne'
  have huc0:‖u - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcu)
  have hnu0:‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  field_simp [hR.ne',hnc0,huc0,hnu0]
 rw [h17,h11]
 have h14:0 < ‖c‖ := by rw [hnc]; exact inv_pos.mpr hnx
 have h19:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcu)
 have h15:0 < ‖(0:W n) - u‖ := by simpa using norm_pos_iff.mpr hu0
 have hpow:(Rsq*‖(0:W n) - u‖ / (‖c‖*‖u - c‖))^(2*s - (n:Q)) =
   (Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q))*‖(0:W n) - u‖^(2*s - (n:Q)) := by
  rw [show Rsq*‖(0:W n) - u‖ / (‖c‖*‖u - c‖) =
    (Rsq / (‖c‖*‖u - c‖))*‖(0:W n) - u‖ by ring,
   mul_rpow (by positivity) h15.le]
 rw [hpow]; ring
theorem q72 {n:ℕ} {s:Q}
  (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {x:W n} (hx:x ∈ unitBall n) {y:W n} (hy:1 < ‖y‖) :
  normalDerivative s (green s x) y = -poisson s x y := by
 by_cases hx0:x = 0
 · subst hx0; exact q70 hn hs0 hs1 hy
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 have hnx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using hx
 set c := (‖x‖^2)⁻¹ • x
 set Rsq := (1 - ‖x‖^2) / ‖x‖^2
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]
  field_simp [hnx.ne']
 have h22:1 < ‖c‖ := by rw [hnc]; exact (one_lt_inv₀ hnx).mpr hnx1
 have h26:Rsq = ‖c‖^2 - 1 := by rw [hnc]; dsimp [Rsq]; field_simp [hnx.ne']
 have h13:c ∉ unitBall n := by
  intro h
  have:‖c‖ < 1 := by simpa [unitBall,mem_ball] using h
  linarith
 have h24:∀ y:W n,1 < ‖y‖ -> y ≠ c →
   normalDerivative s (green s x) y = -poisson s x y := by
  intro y hy1 hyc
  have h43:y ∉ unitBall n := by
   intro h
   have:‖y‖ < 1 := by simpa [unitBall,mem_ball] using h
   linarith
  have hgy0:green s x y = 0 := by unfold green; rw [if_neg (fun h => h43 h.2.1)]
  set v := q30 x y
  have h32:1 < ‖v‖ := by
   have heq := q36 h26 hyc
   have hneg:1 - ‖v‖^2 < 0 := by
    change 1 - ‖q28 c Rsq y‖^2 < 0
    rw [heq]
    have h1:1 - ‖y‖^2 < 0 := by nlinarith
    have h2:0 < ‖y - c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyc))
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR h1) h2
   nlinarith [norm_nonneg v]
  have hvc:v ≠ c := by
   intro h
   have h0 := q32 hR hyc
   change ‖v - c‖ = Rsq / ‖y - c‖ at h0
   rw [h,sub_self,norm_zero] at h0
   have hpos:0 < Rsq / ‖y - c‖ := div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hyc))
   linarith
  have h42:q30 x v = y := q33 hR hyc
  have h25:0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvc)
  have h23:0 < ‖c‖ := by linarith
  unfold normalDerivative
  simp_rw [hgy0,zero_sub,neg_div]
  rw [integral_neg,mul_neg]
  congr 1
  conv_lhs => rw [← q41 hx0 hnx1]
  rw [q30,q40 hR (q54 n) h13]
  have h15:∀ u ∈ unitBall n,
    (Rsq / ‖u - c‖^2)^n *
      (green s x (q28 c Rsq u) / ‖y - q28 c Rsq u‖^((n:Q)+2*s)) =
     (‖c‖^((n:Q) - 2*s)*‖v - c‖^((n:Q)+2*s) / Rsq^(n:Q)) *
      (green s 0 u / ‖v - u‖^((n:Q)+2*s)) := by
   intro u hu
   have huc:u ≠ c := fun h => h13 (h ▸ hu)
   have hnuc:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
   have hvu:0 < ‖v - u‖ := by
    have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
    have htri := norm_sub_norm_le v u
    linarith
   have hgu:green s x (q28 c Rsq u) =
     (Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q))*green s 0 u :=
    q71 hs0 hx0 hx hu
   have h18:‖y - q28 c Rsq u‖ = Rsq*‖v - u‖ / (‖v - c‖*‖u - c‖) := by
    rw [← h42,q30,q35 hR hvc huc]
   rw [hgu,h18,
    mdr hR.le (mul_nonneg h23.le hnuc.le),
    mul_rpow h23.le hnuc.le,
    mdr (mul_nonneg hR.le hvu.le) (mul_nonneg h25.le hnuc.le),
    mul_rpow hR.le hvu.le,mul_rpow h25.le hnuc.le,
    div_pow,← rpow_natCast Rsq n,← rpow_natCast (‖u - c‖^2) n,
    show ‖u - c‖^2 = ‖u - c‖^(2:Q) by norm_cast,← rpm hnuc.le]
   have h31:‖u - c‖^((n:Q)+2*s) /
     (‖u - c‖^((2:Q)*(n:Q))*‖u - c‖^(2*s - (n:Q))) = 1 := by
    rw [← rpa hnuc,← rpow_sub hnuc,
     show ((n:Q)+2*s) - ((2:Q)*(n:Q)+(2*s - (n:Q))) = 0 by ring,
     rpow_zero]
   have h11:Rsq^(n:Q)*Rsq^(2*s - (n:Q)) / Rsq^((n:Q)+2*s) =
     (Rsq^(n:Q))⁻¹ := by
    rw [← rpa hR,← rpow_sub hR,
     show ((n:Q)+(2*s - (n:Q))) - ((n:Q)+2*s) = -(n:Q) by ring,
     rpn hR.le]
   have h12:(‖c‖^(2*s - (n:Q)))⁻¹ = ‖c‖^((n:Q) - 2*s) := by
    rw [← rpn h23.le]; congr 1; ring
   have hne1:‖u - c‖^((2:Q)*(n:Q)) ≠ 0 := (rpp hnuc _).ne'
   have hne2:‖u - c‖^(2*s - (n:Q)) ≠ 0 := (rpp hnuc _).ne'
   have hne3:‖u - c‖^((n:Q)+2*s) ≠ 0 := (rpp hnuc _).ne'
   have hne4:‖c‖^(2*s - (n:Q)) ≠ 0 := (rpp h23 _).ne'
   have hne5:Rsq^((n:Q)+2*s) ≠ 0 := (rpp hR _).ne'
   have hne6:‖v - c‖^((n:Q)+2*s) ≠ 0 := (rpp h25 _).ne'
   have hne7:‖v - u‖^((n:Q)+2*s) ≠ 0 := (rpp hvu _).ne'
   have hne8:Rsq^(n:Q) ≠ 0 := (rpp hR _).ne'
   calc
    Rsq^(n:Q) / ‖u - c‖^((2:Q)*(n:Q)) *
      (Rsq^(2*s - (n:Q)) / (‖c‖^(2*s - (n:Q))*‖u - c‖^(2*s - (n:Q))) *
        green s 0 u /
       (Rsq^((n:Q)+2*s)*‖v - u‖^((n:Q)+2*s) /
        (‖v - c‖^((n:Q)+2*s)*‖u - c‖^((n:Q)+2*s))))
     = (Rsq^(n:Q)*Rsq^(2*s - (n:Q)) / Rsq^((n:Q)+2*s)) *
       (‖u - c‖^((n:Q)+2*s) /
        (‖u - c‖^((2:Q)*(n:Q))*‖u - c‖^(2*s - (n:Q)))) *
       (‖c‖^(2*s - (n:Q)))⁻¹*‖v - c‖^((n:Q)+2*s) *
       (green s 0 u / ‖v - u‖^((n:Q)+2*s)) := by
      field_simp [hne1,hne2,hne3,hne4,hne5,hne6,hne7]
    _ = (‖c‖^((n:Q) - 2*s)*‖v - c‖^((n:Q)+2*s) / Rsq^(n:Q)) *
       (green s 0 u / ‖v - u‖^((n:Q)+2*s)) := by
      rw [h11,h31,h12,mul_one]; field_simp [hne8]
  rw [sIc (q54 n) h15,
   icm]
  have h0 := q70 hn hs0 hs1 h32
  have h33:v ∉ unitBall n := by
   intro h
   have:‖v‖ < 1 := by simpa [unitBall,mem_ball] using h
   linarith
  have hgv0:green s 0 v = 0 := by unfold green; rw [if_neg (fun h => h33 h.2.1)]
  unfold normalDerivative at h0
  simp_rw [hgv0,zero_sub,neg_div] at h0
  rw [integral_neg,mul_neg,neg_inj] at h0
  rw [← mul_assoc,mul_comm (normalization n s),mul_assoc,h0]
  unfold poisson
  simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,mul_one,
   zero_sub,norm_neg]
  have h1x:1 - ‖x‖^2 = Rsq / ‖c‖^2 := by
   have := q36 h26 (z := (0:W n)) (by
    intro h; have := congr_arg norm h; rw [norm_zero] at this; linarith)
   rw [show q28 c Rsq 0 = x from q42 hx0] at this
   simpa using this
  have h1y:‖y‖^2 - 1 = Rsq*(‖v‖^2 - 1) / ‖v - c‖^2 := by
   have h := q36 h26 hvc
   rw [show q28 c Rsq v = y from h42] at h
   rw [show ‖y‖^2 - 1 = -(1 - ‖y‖^2) by ring,h]; ring
  have hxy:‖x - y‖ = Rsq*‖v‖ / (‖c‖*‖v - c‖) := by
   rw [← q42 hx0,← h42,q30,
    q35 hR (by intro h; have := congr_arg norm h; rw [norm_zero] at this; linarith) hvc]
   simp
  have hnv:0 < ‖v‖ := by linarith
  have hv2:0 < ‖v‖^2 - 1 := by nlinarith
  rw [h1x,h1y,hxy,
   mdr hR.le (sq_nonneg _),
   mdr (mul_nonneg hR.le hv2.le) (sq_nonneg _),
   mul_rpow hR.le hv2.le,
   div_pow,mul_pow,mul_pow,
   show ‖c‖^2 = ‖c‖^(2:Q) by norm_cast,
   show ‖v - c‖^2 = ‖v - c‖^(2:Q) by norm_cast,
   ← rpm h23.le,← rpm h25.le,
   ← rpow_natCast ‖c‖ n,← rpow_natCast ‖v - c‖ n,
   ← rpow_natCast Rsq n]
  have h14:‖c‖^((n:Q) - 2*s) = ‖c‖^(n:Q) / ‖c‖^((2:Q)*s) := by
   rw [← rpow_sub h23]
  have h34:‖v - c‖^((n:Q)+2*s) = ‖v - c‖^(n:Q)*‖v - c‖^((2:Q)*s) := by
   rw [← rpa h25]
  rw [h14,h34]
  have hne1:‖c‖^((2:Q)*s) ≠ 0 := (rpp h23 _).ne'
  have hne2:‖v - c‖^((2:Q)*s) ≠ 0 := (rpp h25 _).ne'
  have hne3:Rsq^(n:Q) ≠ 0 := (rpp hR _).ne'
  have hne4:Rsq^s ≠ 0 := (rpp hR _).ne'
  have hne5:(‖v‖^2 - 1)^s ≠ 0 := (rpp hv2 _).ne'
  have hne6:‖v‖^n ≠ 0 := pow_ne_zero n hnv.ne'
  have hne7:‖c‖^(n:Q) ≠ 0 := (rpp h23 _).ne'
  have hne8:‖v - c‖^(n:Q) ≠ 0 := (rpp h25 _).ne'
  field_simp [hne1,hne2,hne3,hne4,hne5,hne6,hne7,hne8]
 by_cases hyc:y = c
 ·
  subst hyc
  have h17:ContinuousAt (fun w:W n => -poisson s x w) c := by
   unfold poisson
   have hc1:‖c‖^2 - 1 ≠ 0 := by nlinarith
   have hxc:‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => h13 (h ▸ hx)))
   refine ContinuousAt.neg ?_
   refine ContinuousAt.div continuousAt_const ?_ ?_
   ·
    refine ContinuousAt.mul ?_ (continuous_const.sub continuous_id |>.norm.pow n |>.continuousAt)
    exact ((continuous_norm.pow 2 |>.sub continuous_const).continuousAt).rpow_const (Or.inl hc1)
   · exact mul_ne_zero (rpp (by nlinarith) _).ne' (pow_ne_zero n hxc)
  have h16:ContinuousAt (normalDerivative s (green s x)) c := by
   set δ := (‖c‖ - 1) / 2
   have hδ:0 < δ := by dsimp [δ]; linarith
   have h19:normalDerivative s (green s x) =ᶠ[𝓝 c]
     fun w => -normalization n s*∫ u in unitBall n,green s x u / ‖w - u‖^((n:Q)+2*s) := by
    filter_upwards [Metric.ball_mem_nhds c hδ] with w hw
    have h35:1 < ‖w‖ := by
     have h1:‖w - c‖ < δ := by simpa [mem_ball,dist_eq_norm] using hw
     have h2 := norm_sub_norm_le c w
     rw [norm_sub_rev] at h1
     dsimp [δ] at h1; linarith
    have h36:w ∉ unitBall n := by
     intro h
     have:‖w‖ < 1 := by simpa [unitBall,mem_ball] using h
     linarith
    have hgw0:green s x w = 0 := by unfold green; rw [if_neg (fun h => h36 h.2.1)]
    unfold normalDerivative
    simp_rw [hgw0,zero_sub,neg_div]
    rw [integral_neg,mul_neg,neg_mul]
   rw [continuousAt_congr h19]
   refine ContinuousAt.mul continuousAt_const ?_
   have h20:IntegrableOn (green s x) (unitBall n) V := by
    set y0 := (2:Q) • c
    have h39:1 < ‖y0‖ := by
     simp only [y0,norm_smul,nnn (by norm_num:(0:Q) ≤ 2)]; linarith
    have h40:y0 ≠ c := by
     intro h; have := congr_arg norm h
     simp only [y0,norm_smul,nnn (by norm_num:(0:Q) ≤ 2)] at this
     linarith
    have h38 := h24 y0 h39 h40
    have h41:y0 ∉ unitBall n := by
     intro h
     have:‖y0‖ < 1 := by simpa [unitBall,mem_ball] using h
     linarith
    have hgy0:green s x y0 = 0 := by unfold green; rw [if_neg (fun h => h41 h.2.1)]
    unfold normalDerivative at h38
    simp_rw [hgy0,zero_sub,neg_div] at h38
    rw [integral_neg,mul_neg,neg_inj] at h38
    have h27:0 < poisson s x y0 := by
     unfold poisson
     have hpc := q10 hn hs0 hs1
     have h1:0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
     have h2:0 < ‖y0‖^2 - 1 := by nlinarith
     have h3:0 < ‖x - y0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => h41 (h ▸ hx)))
     change 0 < q1 n s*(1 - ‖x‖^2)^s / ((‖y0‖^2 - 1)^s*‖x - y0‖^n)
     positivity
    have h21:IntegrableOn (fun u:W n => green s x u / ‖y0 - u‖^((n:Q)+2*s))
      (unitBall n) V := by
     have hne:∫ u in unitBall n,green s x u / ‖y0 - u‖^((n:Q)+2*s) ≠ 0 := by
      intro h0; rw [h0,mul_zero] at h38; linarith
     exact q55 hne
    have hdom := h21.const_mul ((‖y0‖+1)^((n:Q)+2*s))
    refine hdom.mono' (q69 hs0 x) ?_
    filter_upwards [ae_restrict_mem (q54 n)] with u hu
    have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
    have h44:‖y0 - u‖ ≤ ‖y0‖+1 := by
     calc
      ‖y0 - u‖ ≤ ‖y0‖+‖u‖ := norm_sub_le y0 u
      _ ≤ ‖y0‖+1 := by linarith
    have h45:0 < ‖y0 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => h41 (h ▸ hu)))
    have h28:‖y0 - u‖^((n:Q)+2*s) ≤ (‖y0‖+1)^((n:Q)+2*s) :=
     rpow_le_rpow (norm_nonneg _) h44 (by positivity)
    rw [nnn (q68 hn hs0 x u)]
    calc
     green s x u
      = ‖y0 - u‖^((n:Q)+2*s)*(green s x u / ‖y0 - u‖^((n:Q)+2*s)) := by
       rw [mul_div_cancel₀ _ (rpp h45 _).ne']
     _ ≤ (‖y0‖+1)^((n:Q)+2*s)*(green s x u / ‖y0 - u‖^((n:Q)+2*s)) :=
       mul_le_mul_of_nonneg_right h28
        (div_nonneg (q68 hn hs0 x u) (rp0 (norm_nonneg _) _))
   refine continuousAt_of_dominated (μ := V.restrict (unitBall n))
    (F := fun w u => green s x u / ‖w - u‖^((n:Q)+2*s)) (x₀ := c)
    (bound := fun u => green s x u / δ^((n:Q)+2*s))
    (Eventually.of_forall fun w => by
     have h1 := (q69 hs0 x).mul
      (Measurable.aestronglyMeasurable (f := fun u:W n => (‖w - u‖^((n:Q)+2*s))⁻¹) (by fun_prop))
     exact h1.congr (Eventually.of_forall fun u => (div_eq_mul_inv _ _).symm))
    (?_)
    (h20.div_const _)
    (aem (q54 n) fun u hu => by
     have hcu:0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => h13 (h ▸ hu)))
     exact continuousAt_const.div
      ((continuous_id.sub continuous_const).norm.continuousAt.rpow_const (Or.inl hcu.ne'))
      (rpp hcu _).ne')
   filter_upwards [Metric.ball_mem_nhds c hδ] with w hw
   filter_upwards [ae_restrict_mem (q54 n)] with u hu
   have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
   have hwc:‖c - w‖ < δ := by
    have:‖w - c‖ < δ := by simpa [mem_ball,dist_eq_norm] using hw
    rwa [norm_sub_rev]
   have h37:δ ≤ ‖w - u‖ := by
    have h1:‖c‖ - ‖c - w‖ ≤ ‖w‖ := by
     have := norm_sub_norm_le c w; linarith
    have h2:‖w‖ - ‖u‖ ≤ ‖w - u‖ := norm_sub_norm_le w u
    dsimp [δ] at hwc ⊢; linarith
   rw [nnn (div_nonneg (q68 hn hs0 x u) (rp0 (norm_nonneg _) _))]
   exact div_le_div_of_nonneg_left (q68 hn hs0 x u) (rpp hδ _)
    (rpow_le_rpow hδ.le h37 (by positivity))
  let seq:ℕ -> W n := fun k => (1+1 / ((k:Q)+1)) • c
  have h30:Tendsto seq atTop (𝓝 c) := by
   have h1:Tendsto (fun k:ℕ => (1:Q)+1 / ((k:Q)+1)) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
   simpa [seq] using h1.smul (tendsto_const_nhds (x := c))
  have h29:∀ k:ℕ,normalDerivative s (green s x) (seq k) = -poisson s x (seq k) := by
   intro k
   have hk:0 < 1 / ((k:Q)+1) := by positivity
   refine h24 (seq k) ?_ ?_
   ·
    simp only [seq,norm_smul,nnn (by linarith:(0:Q) ≤ 1+1 / ((k:Q)+1))]
    nlinarith
   ·
    intro h
    have := congr_arg norm h
    simp only [seq,norm_smul,nnn (by linarith:(0:Q) ≤ 1+1 / ((k:Q)+1))] at this
    nlinarith
  exact tendsto_nhds_unique (h16.tendsto.comp h30)
   ((h17.tendsto.comp h30).congr fun k => (h29 k).symm)
 · exact h24 y hy hyc
def q73 {n:ℕ} (s ρ:Q) (y:W n):Q :=
 ∫ z in ball (0:W n) ρ,(ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s)
lemma q74 {n:ℕ} {s ρ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hρ0:0 < ρ) {y:W n} (hy:ρ < ‖y‖) :
  q73 s ρ y =
   2*s*q4 n s *
    ∫ t in Ioo (0:Q) ρ,t^((n:Q)+2*s - 1) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)) := by
 have hny:0 < ‖y‖ := lt_trans hρ0 hy
 let F:W n × Q -> ENNReal := fun p =>
  if ‖p.1‖ < p.2 then
   ENNReal.ofReal (2*s*p.2*(p.2^2 - ‖p.1‖^2)^(s - 1) / ‖y - p.1‖^((n:Q)+2*s))
  else 0
 have h11:Measurable F := by
  refine Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd) ?_ measurable_const
  exact Measurable.ennreal_ofReal (by fun_prop)
 have hlhs:∫⁻ z in ball (0:W n) ρ,
    ENNReal.ofReal ((ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s)) =
   ∫⁻ z in ball (0:W n) ρ,∫⁻ t in Ioo (0:Q) ρ,F (z,t) := by
  refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz => ?_
  have h31:‖z‖ < ρ := by simpa [mem_ball] using hz
  have hyz:0 < ‖y - z‖ := by have := norm_sub_norm_le y z; linarith
  have hftc:∫ t in Ioo ‖z‖ ρ,2*s*t*(t^2 - ‖z‖^2)^(s - 1) = (ρ^2 - ‖z‖^2)^s := by
   have h15:∀ t ∈ Ioo ‖z‖ ρ,
     HasDerivAt (fun x:Q => (x^2 - ‖z‖^2)^s)
      (2*s*t*(t^2 - ‖z‖^2)^(s - 1)) t := by
    intro t ht
    have h16:0 < t^2 - ‖z‖^2 := by nlinarith [ht.1,norm_nonneg z]
    have h1:HasDerivAt (fun x:Q => x^2 - ‖z‖^2) ((2:ℕ)*t^(2 - 1)) t :=
     (hasDerivAt_pow 2 t).sub_const _
    have h2 := (h1.congr_deriv (by simp:(2:ℕ)*t^(2 - 1) = 2*t)).rpow_const (p := s) (Or.inl h16.ne')
    exact h2.congr_deriv (by ring)
   have h14:ContinuousOn (fun x:Q => (x^2 - ‖z‖^2)^s) (Icc ‖z‖ ρ) :=
    ((continuousOn_pow 2).sub continuousOn_const).rpow_const (fun _ _ => Or.inr hs0.le)
   have hint:IntervalIntegrable (fun t:Q => 2*s*t*(t^2 - ‖z‖^2)^(s - 1))
     V ‖z‖ ρ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h31.le]
    by_cases hz0:‖z‖ = 0
    ·
     rw [hz0]
     have hdom:IntegrableOn (fun t:Q => (2*s)*t^(2*s - 1)) (Ioo 0 ρ) V := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (hz0 ▸ h31).le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
     refine hdom.congr_fun (fun t ht => ?_) mIoo
     dsimp only
     have ht0:0 < t := ht.1
     rw [zero_pow (by norm_num:2 ≠ 0),sub_zero,
      show t^2 = t^(2:Q) by norm_cast,← rpm ht0.le]
     conv_lhs => rw [show 2*s - 1 = 1+2*(s - 1) by ring,rpa ht0,rpow_one]
     ring
    ·
     have h33:0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
     have hdom:IntegrableOn (fun t:Q => (2*s*ρ*‖z‖^(s - 1))*(t - ‖z‖)^(s - 1))
       (Ioo ‖z‖ ρ) V := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le h31.le]
      refine IntervalIntegrable.const_mul ?_ _
      simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ - ‖z‖)
       (by linarith:(-1:Q) < s - 1)).comp_sub_right ‖z‖
     refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
     filter_upwards [ae_restrict_mem mIoo] with t ht
     have ht0:0 < t := lt_trans h33 ht.1
     have h16:0 < t^2 - ‖z‖^2 := by nlinarith [ht.1]
     have hsub:0 < t - ‖z‖ := by linarith [ht.1]
     rw [nnn (by positivity)]
     have h1:(t^2 - ‖z‖^2)^(s - 1) ≤ (‖z‖*(t - ‖z‖))^(s - 1) :=
      rpnp (by positivity) (by nlinarith [ht.1]) (by linarith)
     rw [mul_rpow h33.le hsub.le] at h1
     calc
      2*s*t*(t^2 - ‖z‖^2)^(s - 1)
       ≤ 2*s*ρ*(‖z‖^(s - 1)*(t - ‖z‖)^(s - 1)) :=
        mul_le_mul (by nlinarith [ht.2]) h1 (rp0 h16.le _) (by positivity)
      _ = 2*s*ρ*‖z‖^(s - 1)*(t - ‖z‖)^(s - 1) := by ring
   rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h31.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h31.le h14 h15 hint,
    sub_self,zero_rpow hs0.ne',sub_zero]
  have h18:(ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s) =
    ∫ t in Ioo ‖z‖ ρ,2*s*t*(t^2 - ‖z‖^2)^(s - 1) / ‖y - z‖^((n:Q)+2*s) := by
   rw [integral_div,hftc]
  have h21:IntegrableOn (fun t:Q =>
     2*s*t*(t^2 - ‖z‖^2)^(s - 1) / ‖y - z‖^((n:Q)+2*s))
    (Ioo ‖z‖ ρ) V := by
   have hpos:0 < (ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s) := by
    have h1:0 < ρ^2 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    positivity
   exact q55 (h18 ▸ hpos.ne')
  rw [h18,ofReal_integral_eq_lintegral_ofReal h21
   (aem mIoo fun t ht => by
    dsimp only
    have ht0:0 < t := lt_of_le_of_lt (norm_nonneg z) ht.1
    have h16:0 < t^2 - ‖z‖^2 := by nlinarith [ht.1,norm_nonneg z]
    positivity)]
  rw [← lintegral_indicator mIoo,
   ← lintegral_indicator mIoo]
  congr 1; ext t
  by_cases h1:t ∈ Ioo (0:Q) ρ <;> by_cases h2:‖z‖ < t
  · simp [Set.indicator,F,h1,h2,h1.2]
  · simp [Set.indicator,F,h1,h2]
  ·
   have:t ∉ Ioo ‖z‖ ρ := fun ht => h1 ⟨lt_of_le_of_lt (norm_nonneg z) ht.1,ht.2⟩
   simp [Set.indicator,h1,this]
  ·
   have:t ∉ Ioo ‖z‖ ρ := fun ht => h1 ⟨lt_of_le_of_lt (norm_nonneg z) ht.1,ht.2⟩
   simp [Set.indicator,h1,this]
 have h27 := lintegral_lintegral_swap (f := fun z t => F (z,t))
  (μ := V.restrict (ball (0:W n) ρ))
  (ν := V.restrict (Ioo (0:Q) ρ)) h11.aemeasurable
 have h25:∀ t ∈ Ioo (0:Q) ρ,
   ∫⁻ z in ball (0:W n) ρ,F (z,t) =
    ENNReal.ofReal (2*s*q4 n s *
     (t^((n:Q)+2*s - 1) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)))) := by
  intro t ht
  have ht0:0 < t := ht.1
  have ht1:t < ρ := ht.2
  have hty:t < ‖y‖ := lt_trans ht1 hy
  have hcut:∫⁻ z in ball (0:W n) ρ,F (z,t) =
    ENNReal.ofReal (2*s*t) *
     ∫⁻ z in ball (0:W n) t,
      ENNReal.ofReal ((t^2 - ‖z‖^2)^(s - 1) / ‖y - z‖^((n:Q)+2*s)) := by
   rw [← lintegral_const_mul _ (by fun_prop),
    ← lintegral_indicator isOpen_ball.measurableSet,
    ← lintegral_indicator isOpen_ball.measurableSet]
   congr 1; ext z
   by_cases hz:z ∈ ball (0:W n) t
   ·
    have h31:‖z‖ < t := by simpa [mem_ball] using hz
    have hz_ρ:z ∈ ball (0:W n) ρ := by
     show ‖z - 0‖ < ρ; rw [sub_zero]; exact lt_trans h31 ht1
    simp only [indicator_of_mem hz,indicator_of_mem hz_ρ,F,if_pos h31]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
   ·
    have h32:¬(‖z‖ < t) := fun h => hz (by simpa [mem_ball] using h)
    simp [Set.indicator,hz,F,h32]
  rw [hcut]
  have h12:1 < ‖t⁻¹ • y‖ := by
   rw [norm_smul,nnn (inv_nonneg.mpr ht0.le)]
   exact (one_lt_inv_mul₀ ht0).mpr hty
  have h26:∫ z in ball (0:W n) t,
     (t^2 - ‖z‖^2)^(s - 1) / ‖y - z‖^((n:Q)+2*s) =
    t^(-2:Q)*∫ w in unitBall n,
     (1 - ‖w‖^2)^(s - 1) / ‖t⁻¹ • y - w‖^((n:Q)+2*s) := by
   have himg:(fun w:W n => t • w) '' unitBall n = ball (0:W n) t := by
    ext u; constructor
    ·
     rintro ⟨w,hw,rfl⟩
     have hw1:‖w‖ < 1 := by simpa [unitBall,mem_ball] using hw
     show ‖t • w - 0‖ < t; rw [sub_zero,norm_smul,nnn ht0.le]; nlinarith
    ·
     intro hu
     have hu1:‖u‖ < t := by simpa [mem_ball] using hu
     refine ⟨t⁻¹ • u,?_,smul_inv_smul₀ ht0.ne' u⟩
     show ‖t⁻¹ • u - 0‖ < 1
     rw [sub_zero,norm_smul,nnn (inv_nonneg.mpr ht0.le)]
     exact (inv_mul_lt_iff₀ ht0).mpr (by simpa using hu1)
   have h15:∀ w ∈ unitBall n,
     HasFDerivWithinAt (fun z:W n => t • z)
      (t • ContinuousLinearMap.id Q (W n)) (unitBall n) w :=
    fun w _ => ((hasFDerivAt_id w).const_smul t).hasFDerivWithinAt
   have hinj:InjOn (fun z:W n => t • z) (unitBall n) :=
    fun _ _ _ _ h => smul_right_injective (W n) ht0.ne' h
   rw [← himg,integral_image_eq_integral_abs_det_fderiv_smul V
    (q54 n) h15 hinj,← icm]
   refine sIc (q54 n) fun w hw => ?_
   have hw1:‖w‖ < 1 := by simpa [unitBall,mem_ball] using hw
   have h1w:0 < 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
   have hdet : |(t • ContinuousLinearMap.id Q (W n)).det| = t^n := by
    change |LinearMap.det (t • LinearMap.id)| = t^n
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,q19,aP (pow_pos ht0 _)]
   have hwy:0 < ‖t⁻¹ • y - w‖ := by have := norm_sub_norm_le (t⁻¹ • y) w; linarith
   rw [smul_eq_mul,hdet,norm_smul,nnn ht0.le,mul_pow,
    show t^2 - t^2*‖w‖^2 = t^2*(1 - ‖w‖^2) by ring,
    show y - t • w = t • (t⁻¹ • y - w) by rw [smul_sub,smul_inv_smul₀ ht0.ne'],
    norm_smul,nnn ht0.le,
    mul_rpow (sq_nonneg t) h1w.le,mul_rpow ht0.le hwy.le,
    show t^2 = t^(2:Q) by norm_cast,← rpm ht0.le,← rpow_natCast t n]
   have h29:t^(n:Q)*t^((2:Q)*(s - 1)) / t^((n:Q)+2*s) = t^(-2:Q) := by
    rw [← rpa ht0,← rpow_sub ht0]; congr 1; ring
   have hne1:t^((n:Q)+2*s) ≠ 0 := (rpp ht0 _).ne'
   have hne2:‖t⁻¹ • y - w‖^((n:Q)+2*s) ≠ 0 := (rpp hwy _).ne'
   calc
    t^(n:Q)*(t^((2:Q)*(s - 1))*(1 - ‖w‖^2)^(s - 1) /
       (t^((n:Q)+2*s)*‖t⁻¹ • y - w‖^((n:Q)+2*s)))
     = (t^(n:Q)*t^((2:Q)*(s - 1)) / t^((n:Q)+2*s)) *
       ((1 - ‖w‖^2)^(s - 1) / ‖t⁻¹ • y - w‖^((n:Q)+2*s)) := by
      field_simp [hne1,hne2]
    _ = t^(-2:Q)*((1 - ‖w‖^2)^(s - 1) / ‖t⁻¹ • y - w‖^((n:Q)+2*s)) := by rw [h29]
  have hval:∫ z in ball (0:W n) t,
     (t^2 - ‖z‖^2)^(s - 1) / ‖y - z‖^((n:Q)+2*s) =
    q4 n s*t^((n:Q)+2*s - 2) /
     (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)) := by
   rw [h26,q65 hn hs0 hs1 h12]
   have h16:0 < ‖y‖^2 - t^2 := by nlinarith
   have h24:‖t⁻¹ • y‖ = ‖y‖ / t := by
    rw [norm_smul,nnn (inv_nonneg.mpr ht0.le),inv_mul_eq_div]
   have ht2:(t^2)^(-s - 1) = t^((2:Q)*(-s - 1)) := by
    rw [show t^2 = t^(2:Q) by norm_cast,← rpm ht0.le]
   rw [h24,mdr hny.le ht0.le,
    show (‖y‖ / t)^2 - 1 = (‖y‖^2 - t^2) / t^2 by rw [div_pow]; field_simp [ht0.ne'],
    mdr h16.le (sq_nonneg t),ht2]
   have h28:t^(-2:Q) / (t^(2 - (n:Q))*t^((2:Q)*(-s - 1))) =
     t^((n:Q)+2*s - 2) := by
    rw [← rpa ht0,← rpow_sub ht0]; congr 1; ring
   have h30:‖y‖^(2 - (n:Q)) = (‖y‖^((n:Q) - 2))⁻¹ := by
    rw [← rpn hny.le]; congr 1; ring
   have h17:(‖y‖^2 - t^2)^(-s - 1) = ((‖y‖^2 - t^2)^(s+1))⁻¹ := by
    rw [← rpn h16.le]; congr 1; ring
   have hne1:t^(2 - (n:Q)) ≠ 0 := (rpp ht0 _).ne'
   have hne2:t^((2:Q)*(-s - 1)) ≠ 0 := (rpp ht0 _).ne'
   rw [h30,h17]
   calc
    t^(-2:Q)*(q4 n s*((‖y‖^((n:Q) - 2))⁻¹ / t^(2 - (n:Q))) *
       (((‖y‖^2 - t^2)^(s+1))⁻¹ / t^((2:Q)*(-s - 1))))
     = q4 n s*(t^(-2:Q) / (t^(2 - (n:Q))*t^((2:Q)*(-s - 1)))) /
       (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)) := by
      field_simp [hne1,hne2]
    _ = _ := by rw [h28]
  have h22:IntegrableOn (fun z:W n =>
     (t^2 - ‖z‖^2)^(s - 1) / ‖y - z‖^((n:Q)+2*s))
    (ball (0:W n) t) V := by
   have hpos:0 < q4 n s*t^((n:Q)+2*s - 2) /
     (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)) := by
    have h1 := q11 hn hs0
    have h2:0 < ‖y‖^2 - t^2 := by nlinarith
    positivity
   exact q55 (hval ▸ hpos.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal h22
   (aem isOpen_ball.measurableSet fun z hz => by
    show 0 ≤ _; have:‖z‖ < t := by simpa [mem_ball] using hz
    have:0 < t^2 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    positivity),hval,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have htp:t*t^((n:Q)+2*s - 2) = t^((n:Q)+2*s - 1) := by
   conv_lhs => arg 1; rw [← rpow_one t]
   rw [← rpa ht0]; congr 1; ring
  calc
   2*s*t*(q4 n s*t^((n:Q)+2*s - 2) /
      (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)))
    = 2*s*q4 n s *
      ((t*t^((n:Q)+2*s - 2)) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1))) := by ring
   _ = _ := by rw [htp]
 have h23 :
   ∫⁻ z in ball (0:W n) ρ,
     ENNReal.ofReal ((ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s)) =
    ENNReal.ofReal (2*s*q4 n s) *
     ∫⁻ t in Ioo (0:Q) ρ,
      ENNReal.ofReal (t^((n:Q)+2*s - 1) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1))) := by
  rw [hlhs,h27,setLIntegral_congr_fun mIoo h25,
   ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun mIoo fun t ht => ?_
  have hbb := q11 hn hs0
  rw [ENNReal.ofReal_mul (by positivity)]
 have h19:IntegrableOn (fun z:W n =>
    (ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s))
   (ball (0:W n) ρ) V := by
  have hdom:IntegrableOn (fun _:W n => (ρ^2)^s / (‖y‖ - ρ)^((n:Q)+2*s))
    (ball (0:W n) ρ) V :=
   integrableOn_const (by exact measure_ball_lt_top.ne)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  have hz1:‖z‖ < ρ := by simpa [mem_ball] using hz
  have h16:0 < ρ^2 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have hyz:‖y‖ - ρ ≤ ‖y - z‖ := by have := norm_sub_norm_le y z; linarith
  have hyρ:0 < ‖y‖ - ρ := by linarith
  rw [nnn (by positivity)]
  exact div_le_div₀ (by positivity)
   (rpow_le_rpow h16.le (by nlinarith [sq_nonneg ‖z‖]) hs0.le)
   (rpp hyρ _)
   (rpow_le_rpow hyρ.le hyz (by positivity))
 have h20:IntegrableOn (fun t:Q =>
    t^((n:Q)+2*s - 1) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1)))
   (Ioo 0 ρ) V := by
  have hdom:IntegrableOn (fun _:Q =>
     ρ^((n:Q)+2*s - 1) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - ρ^2)^(s+1)))
    (Ioo 0 ρ) V := integrableOn_const (by simp)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have ht0:0 < t := ht.1
  have h16:0 < ‖y‖^2 - t^2 := by nlinarith [ht.2]
  have hdiff_ρ:0 < ‖y‖^2 - ρ^2 := by nlinarith
  have hnR:(1:Q) ≤ (n:Q) := by exact_mod_cast hn
  rw [nnn (by positivity)]
  exact div_le_div₀ (by positivity)
   (rpow_le_rpow ht0.le ht.2.le (by linarith))
   (mul_pos (rpp hny _) (rpp hdiff_ρ _))
   (mul_le_mul_of_nonneg_left (rpow_le_rpow hdiff_ρ.le (by nlinarith [ht.2]) (by linarith))
    (rp0 hny.le _))
 have h13 := congr_arg ENNReal.toReal h23
 have hbb := q11 hn hs0
 rw [← ofReal_integral_eq_lintegral_ofReal h19
   (aem isOpen_ball.measurableSet fun z hz => by
    dsimp only [Pi.zero_apply]
    have:‖z‖ < ρ := by simpa [mem_ball] using hz
    have:0 < ρ^2 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    positivity),
  ← ofReal_integral_eq_lintegral_ofReal h20
   (aem mIoo fun t ht => by
    dsimp only [Pi.zero_apply]
    have:0 < t := ht.1
    have:0 < ‖y‖^2 - t^2 := by nlinarith [ht.2]
    positivity),
  ← ENNReal.ofReal_mul (by positivity),
  ENNReal.toReal_ofReal (integral_nonneg_of_ae
   (aem isOpen_ball.measurableSet fun z hz => by
    dsimp only [Pi.zero_apply]
    have:‖z‖ < ρ := by simpa [mem_ball] using hz
    have:0 < ρ^2 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    positivity)),
  ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg_of_ae
   (aem mIoo fun t ht => by
    dsimp only [Pi.zero_apply]
    have:0 < t := ht.1
    have:0 < ‖y‖^2 - t^2 := by nlinarith [ht.2]
    positivity)))] at h13
 exact h13
lemma q75 {h h' h'':Q -> Q} {M:Q}
  (hh:∀ t ∈ Icc (-1:Q) 1,HasDerivAt h (h' t) t)
  (hh':∀ t ∈ Icc (-1:Q) 1,HasDerivAt h' (h'' t) t)
  (hc'':ContinuousOn h'' (Icc (-1:Q) 1))
  (hM:∀ t ∈ Icc (-1:Q) 1,|h'' t| ≤ M) :
  |h 0 - (h 1+h (-1)) / 2| ≤ M / 2 := by
 have hM0:0 ≤ M := le_trans (abs_nonneg (h'' 0)) (hM 0 ⟨by norm_num,by norm_num⟩)
 have hc':ContinuousOn h' (Icc (-1:Q) 1) :=
  fun t ht => (hh' t ht).continuousAt.continuousWithinAt
 have h1:h 1 - h 0 = ∫ t in (0:Q)..1,h' t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_).symm
  ·
   rw [Set.uIcc_of_le zero_le_one] at ht
   exact hh t ⟨by linarith [ht.1],ht.2⟩
  · exact (hc'.mono (fun t ht => ⟨by linarith [ht.1],ht.2⟩)).intervalIntegrable_of_Icc zero_le_one
 have h2:h 0 - h (-1) = ∫ t in (0:Q)..1,h' (-t) := by
  have h2a:h 0 - h (-1) = ∫ t in (-1:Q)..0,h' t := by
   refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_).symm
   ·
    rw [Set.uIcc_of_le (by norm_num:(-1:Q) ≤ 0)] at ht
    exact hh t ⟨ht.1,by linarith [ht.2]⟩
   · exact (hc'.mono (fun t ht => ⟨ht.1,by linarith [ht.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
  rw [h2a]
  simp [intervalIntegral.integral_comp_neg]
 have h13:h 1+h (-1) - 2*h 0 = ∫ t in (0:Q)..1,(h' t - h' (-t)) := by
  have h15:IntervalIntegrable h' V 0 1 :=
   (hc'.mono (fun t ht => ⟨by linarith [ht.1],ht.2⟩)).intervalIntegrable_of_Icc zero_le_one
  have h16:IntervalIntegrable (fun t => h' (-t)) V 0 1 := by
   have h12:ContinuousOn (fun t => h' (-t)) (Icc 0 1) :=
    hc'.comp continuousOn_neg (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
   exact h12.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_sub h15 h16,← h1,← h2]
  ring
 have h14:∀ t ∈ Icc (0:Q) 1,|h' t - h' (-t)| ≤ 2*M*t := by
  intro t ht
  have hftc:h' t - h' (-t) = ∫ u in (-t)..t,h'' u := by
   refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_).symm
   ·
    rw [Set.uIcc_of_le (by linarith [ht.1])] at hu
    exact hh' u ⟨by linarith [hu.1,ht.2],by linarith [hu.2,ht.2]⟩
   · exact (hc''.mono (fun u hu => ⟨by linarith [hu.1,ht.2],by linarith [hu.2,ht.2]⟩)).intervalIntegrable_of_Icc (by linarith [ht.1])
  rw [hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t) (f := h'') (C := M)
   (fun u hu => by
    rw [Set.uIoc_of_le (by linarith [ht.1])] at hu
    simpa [nab] using hM u ⟨by linarith [hu.1,ht.2],by linarith [hu.2,ht.2]⟩)
  rw [nab,sub_neg_eq_add] at hle
  rw [aN (by linarith [ht.1]:0 ≤ t+t)] at hle
  linarith
 have h17:IntervalIntegrable (fun t => h' t - h' (-t)) V 0 1 := by
  have h1':ContinuousOn h' (Icc 0 1) := hc'.mono (fun t ht => ⟨by linarith [ht.1],ht.2⟩)
  have h2':ContinuousOn (fun t => h' (-t)) (Icc 0 1) :=
   hc'.comp continuousOn_neg (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  exact (h1'.sub h2').intervalIntegrable_of_Icc zero_le_one
 have h18:IntervalIntegrable (fun t:Q => 2*M*t) V 0 1 :=
  (continuous_const.mul continuous_id).intervalIntegrable 0 1
 have h11 : |∫ t in (0:Q)..1,(h' t - h' (-t))| ≤ ∫ t in (0:Q)..1,2*M*t := by
  calc
   |∫ t in (0:Q)..1,(h' t - h' (-t))|
    ≤ ∫ t in (0:Q)..1,|h' t - h' (-t)| :=
     intervalIntegral.abs_integral_le_integral_abs zero_le_one
   _ ≤ ∫ t in (0:Q)..1,2*M*t := by
     refine intervalIntegral.integral_mono_on zero_le_one h17.abs h18 fun t ht => h14 t ht
 have h19:∫ t in (0:Q)..1,2*M*t = M := by
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring
 rw [h19,← h13] at h11
 have heq:h 0 - (h 1+h (-1)) / 2 = -(h 1+h (-1) - 2*h 0) / 2 := by ring
 rw [heq,abs_div,abs_neg,aP (by norm_num:(0:Q) < 2)]
 linarith
lemma q76 (α:Q) {x:Q} (hx : |x| ≤ 1 / 2) :
  |(1+x)^α - 1| ≤ (|α| * max ((1 / 2:Q)^(α - 1)) ((3 / 2:Q)^(α - 1))) * |x| := by
 have hmem:∀ u ∈ Set.uIcc (0:Q) x,1 / 2 ≤ 1+u /\ 1+u ≤ 3 / 2 := by
  intro u hu
  rcases abs_le.mp hx with ⟨hx1,hx2⟩
  rcases le_total 0 x with h0 | h0
  · rw [Set.uIcc_of_le h0] at hu; constructor <;> linarith [hu.1,hu.2]
  · rw [Set.uIcc_of_ge h0] at hu; constructor <;> linarith [hu.1,hu.2]
 have hftc:(1+x)^α - 1 = ∫ u in (0:Q)..x,α*(1+u)^(α - 1) := by
  have hlhs:(1+x)^α - 1 = (1+x)^α - (1+(0:Q))^α := by simp
  rw [hlhs]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t:Q => (1+t)^α)
   (fun u hu => ?_) ?_).symm
  ·
   have hu1 := hmem u hu
   have h1:HasDerivAt (fun t:Q => 1+t) 1 u := (hasDerivAt_id u).const_add 1
   have h2 := h1.rpow_const (p := α) (Or.inl (by linarith:1+u ≠ 0))
   exact h2.congr_deriv (by ring)
  ·
   have hc:ContinuousOn (fun u:Q => α*(1+u)^(α - 1)) (Set.uIcc 0 x) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const
     (by fun_prop:ContinuousOn (fun u:Q => 1+u) (Set.uIcc 0 x)) ?_)
    intro u hu; exact Or.inl (by linarith [(hmem u hu).1])
   exact hc.intervalIntegrable
 rw [hftc]
 have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:Q)) (b := x)
  (f := fun u => α*(1+u)^(α - 1))
  (C := |α| * max ((1 / 2:Q)^(α - 1)) ((3 / 2:Q)^(α - 1)))
  (fun u hu => by
   have hu1 := hmem u (Set.uIoc_subset_uIcc hu)
   rw [nab,abs_mul,aN (rp0 (by linarith) _)]
   refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
   by_cases hα:0 ≤ α - 1
   · exact le_trans (rpow_le_rpow (by linarith) hu1.2 hα) (le_max_right _ _)
   · exact le_trans (rpnp (by norm_num) hu1.1 (by linarith)) (le_max_left _ _))
 simpa [nab,sub_zero] using hle
lemma q77 {s:Q} (hs0:0 < s) (hs1:s < 1) {x:Q} (hx : |x| ≤ 1 / 2) :
  |(1+x)^s - 1 - s*x| ≤
   (s*(|s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2))))*x^2 := by
 have hmem:∀ u ∈ Set.uIcc (0:Q) x,1 / 2 ≤ 1+u /\ 1+u ≤ 3 / 2 /\ |u| ≤ |x| := by
  intro u hu
  rcases abs_le.mp hx with ⟨hx1,hx2⟩
  rcases le_total 0 x with h0 | h0
  ·
   rw [Set.uIcc_of_le h0] at hu
   refine ⟨by linarith [hu.1],by linarith [hu.2],?_⟩
   rw [aN hu.1,aN h0]; exact hu.2
  ·
   rw [Set.uIcc_of_ge h0] at hu
   refine ⟨by linarith [hu.1],by linarith [hu.2],?_⟩
   rw [abs_of_nonpos hu.2,abs_of_nonpos h0]; linarith [hu.1]
 have hftc:(1+x)^s - 1 - s*x = ∫ u in (0:Q)..x,s*((1+u)^(s - 1) - 1) := by
  have h0:(1+(0:Q))^s - s*0 = 1 := by simp
  have hlhs:(1+x)^s - 1 - s*x = ((1+x)^s - s*x) - ((1+(0:Q))^s - s*0) := by
   rw [h0]; ring
  rw [hlhs]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t:Q => (1+t)^s - s*t)
   (fun u hu => ?_) ?_).symm
  ·
   have hu1 := hmem u hu
   have h1:HasDerivAt (fun t:Q => (1+t)^s) (s*(1+u)^(s - 1)) u := by
    have h := ((hasDerivAt_id u).const_add 1).rpow_const (p := s) (Or.inl (by linarith:1+u ≠ 0))
    exact h.congr_deriv (by dsimp only [id_eq]; ring)
   have h2:HasDerivAt (fun t:Q => s*t) s u := by simpa using (hasDerivAt_id u).const_mul s
   exact (h1.sub h2).congr_deriv (by ring)
  ·
   have hc:ContinuousOn (fun u:Q => s*((1+u)^(s - 1) - 1)) (Set.uIcc 0 x) := by
    refine continuousOn_const.mul ((ContinuousOn.rpow_const
     (by fun_prop:ContinuousOn (fun u:Q => 1+u) (Set.uIcc 0 x)) ?_).sub continuousOn_const)
    intro u hu; exact Or.inl (by linarith [(hmem u hu).1])
   exact hc.intervalIntegrable
 rw [hftc]
 set C := |s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2))
 have hC:0 ≤ C := by dsimp [C]; positivity
 have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:Q)) (b := x)
  (f := fun u => s*((1+u)^(s - 1) - 1)) (C := s*C * |x|)
  (fun u hu => by
   have hu1 := hmem u (Set.uIoc_subset_uIcc hu)
   have hb := q76 (s - 1) (le_trans hu1.2.2 hx)
   rw [show (s - 1) - 1 = s - 2 by ring] at hb
   rw [nab,abs_mul,aP hs0]
   calc
    s * |(1+u)^(s - 1) - 1|
     ≤ s*(C * |u|) := mul_le_mul_of_nonneg_left hb hs0.le
    _ ≤ s*(C * |x|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu1.2.2 hC) hs0.le
    _ = s*C * |x| := by ring)
 rw [nab,sub_zero] at hle
 calc
  |∫ u in (0:Q)..x,s*((1+u)^(s - 1) - 1)|
   ≤ s*C * |x| * |x| := hle
  _ = (s*C)*x^2 := by rw [mul_assoc,← sq,sq_abs]
lemma q78 {s:Q} (hs0:0 < s) (hs1:s < 1) :
  ∫ t in Ioi (0:Q),(1 - (max 0 (1 - t^2))^s) / t^(1+2*s) =
   Real.pi / (2*sin (Real.pi*s)) := by
 have hsub:∫ t in Ioi (0:Q),(1 - (max 0 (1 - t^2))^s) / t^(1+2*s) =
   (1 / 2:Q)*∫ u in Ioi (0:Q),(1 - (max 0 (1 - u))^s) / u^(1+s) := by
  have himg:(fun t:Q => t^2) '' Ioi (0:Q) = Ioi (0:Q) := by
   ext u; constructor
   · rintro ⟨t,ht,rfl⟩; exact sq_pos_of_pos (mem_Ioi.mp ht)
   · intro hu; exact ⟨sqrt u,Real.sqrt_pos.mpr hu,sq_sqrt (le_of_lt hu)⟩
  have h16:∀ t ∈ Ioi (0:Q),HasDerivWithinAt (fun x:Q => x^2) (2*t) (Ioi 0) t :=
   fun t _ => ((hasDerivAt_pow 2 t).congr_deriv (by simp)).hasDerivWithinAt
  have hinj:InjOn (fun x:Q => x^2) (Ioi (0:Q)) := by
   intro x hx y hy hxy
   have hx0:0 < x := hx; have hy0:0 < y := hy
   nlinarith [sq_nonneg (x - y)]
  conv_rhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h16 hinj,
   ← icm]
  refine sIc measurableSet_Ioi fun t ht => ?_
  have ht0:0 < t := ht
  rw [smul_eq_mul,aP (by positivity:0 < 2*t),
   show t^2 = t^(2:Q) by norm_cast,← rpm ht0.le]
  have hpow:t^((2:Q)*(1+s)) = t*t^(1+2*s) := by
   conv_rhs => arg 1; rw [← rpow_one t]
   rw [← rpa ht0]; congr 1; ring
  rw [hpow]
  have hne:t^(1+2*s) ≠ 0 := (rpp ht0 _).ne'
  field_simp [ht0.ne',hne]
 rw [hsub]
 have h28:∫ u in Ioo (0:Q) 1,(1 - (1 - u)^s) / u^(1+s) =
   Real.pi / sin (Real.pi*s) - 1 / s := by
  let F:Q × Q -> ENNReal := fun p =>
   if p.2 < p.1 then ENNReal.ofReal (s*(1 - p.2)^(s - 1) / p.1^(1+s)) else 0
  have h11:Measurable F := by
   refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
   exact Measurable.ennreal_ofReal (by fun_prop)
  have hlhs:∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal ((1 - (1 - u)^s) / u^(1+s)) =
    ∫⁻ u in Ioo (0:Q) 1,∫⁻ v in Ioo (0:Q) 1,F (u,v) := by
   refine setLIntegral_congr_fun mIoo fun u hu => ?_
   have hu0:0 < u := hu.1; have hu1:u < 1 := hu.2
   have hftc:∫ v in Ioo (0:Q) u,s*(1 - v)^(s - 1) = 1 - (1 - u)^s := by
    have h16:∀ v ∈ Ioo (0:Q) u,
      HasDerivAt (fun x:Q => -(1 - x)^s) (s*(1 - v)^(s - 1)) v := by
     intro v hv
     have h1v:0 < 1 - v := by linarith [hv.2]
     have h1:HasDerivAt (fun x:Q => 1 - x) (-1) v := by
      have h := (hasDerivAt_const v (1:Q)).sub (hasDerivAt_id v)
      exact h.congr_deriv (by ring)
     have h2 := (h1.rpow_const (p := s) (Or.inl h1v.ne')).neg
     exact h2.congr_deriv (by ring)
    have h15:ContinuousOn (fun x:Q => -(1 - x)^s) (Icc 0 u) :=
     (ContinuousOn.rpow_const (by fun_prop:ContinuousOn (fun x:Q => 1 - x) (Icc 0 u))
      (fun _ _ => Or.inr hs0.le)).neg
    have hint:IntervalIntegrable (fun v:Q => s*(1 - v)^(s - 1)) V 0 u := by
     have hc:ContinuousOn (fun v:Q => s*(1 - v)^(s - 1)) (Icc 0 u) :=
      continuousOn_const.mul (ContinuousOn.rpow_const
       (by fun_prop:ContinuousOn (fun v:Q => 1 - v) (Icc 0 u))
       (fun v hv => Or.inl (by linarith [hv.2])))
     exact hc.intervalIntegrable_of_Icc hu0.le
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu0.le,
     intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0.le h15 h16 hint]
    simp [sub_neg_eq_add]; ring
   have hdiv:(1 - (1 - u)^s) / u^(1+s) =
     ∫ v in Ioo (0:Q) u,s*(1 - v)^(s - 1) / u^(1+s) := by
    rw [integral_div,hftc]
   have h24:IntegrableOn (fun v:Q => s*(1 - v)^(s - 1) / u^(1+s)) (Ioo 0 u) V := by
    have hc:ContinuousOn (fun v:Q => s*(1 - v)^(s - 1) / u^(1+s)) (Icc 0 u) :=
     (continuousOn_const.mul (ContinuousOn.rpow_const
      (by fun_prop:ContinuousOn (fun v:Q => 1 - v) (Icc 0 u))
      (fun v hv => Or.inl (by linarith [hv.2])))).div_const _
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
   rw [hdiv,ofReal_integral_eq_lintegral_ofReal h24
    (aem mIoo fun v hv => by
     dsimp only [Pi.zero_apply]
     have:0 < 1 - v := by linarith [hv.2]
     positivity)]
   rw [← lintegral_indicator mIoo,
    ← lintegral_indicator mIoo]
   congr 1; ext v
   by_cases h1:v ∈ Ioo (0:Q) 1 <;> by_cases h2:v < u
   · simp [Set.indicator,F,h1,h2,h1.1]
   · simp [Set.indicator,F,h1,h2]
   ·
    have:v ∉ Ioo (0:Q) u := fun hv => h1 ⟨hv.1,lt_trans hv.2 hu1⟩
    simp [Set.indicator,h1,this]
   ·
    have:v ∉ Ioo (0:Q) u := fun hv => h1 ⟨hv.1,lt_trans hv.2 hu1⟩
    simp [Set.indicator,h1,this]
  have h32 := lintegral_lintegral_swap (f := fun u v => F (u,v))
   (μ := V.restrict (Ioo (0:Q) 1)) (ν := V.restrict (Ioo (0:Q) 1))
   h11.aemeasurable
  have h30:∀ v ∈ Ioo (0:Q) 1,
    ∫⁻ u in Ioo (0:Q) 1,F (u,v) =
     ENNReal.ofReal ((1 - v)^(s - 1)*(v^(-s) - 1)) := by
   intro v hv
   have hv0:0 < v := hv.1; have hv1:v < 1 := hv.2
   have h17:∫ u in Ioo v 1,s*(1 - v)^(s - 1) / u^(1+s) =
     (1 - v)^(s - 1)*(v^(-s) - 1) := by
    have h16:∀ u ∈ Ioo v 1,
      HasDerivAt (fun x:Q => -(1 - v)^(s - 1)*x^(-s))
       (s*(1 - v)^(s - 1) / u^(1+s)) u := by
     intro u hu
     have hu0:0 < u := lt_trans hv0 hu.1
     have h1 := ((hasDerivAt_id u).rpow_const (p := -s) (Or.inl hu0.ne')).const_mul (-(1 - v)^(s - 1))
     exact h1.congr_deriv (by
      dsimp only [id_eq]
      rw [show -s - 1 = -(1+s) by ring,rpn hu0.le,div_eq_mul_inv]; ring)
    have h15:ContinuousOn (fun x:Q => -(1 - v)^(s - 1)*x^(-s)) (Icc v 1) :=
     continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl (lt_of_lt_of_le hv0 hx.1).ne'))
    have hint:IntervalIntegrable (fun u:Q => s*(1 - v)^(s - 1) / u^(1+s)) V v 1 := by
     have hc:ContinuousOn (fun u:Q => s*(1 - v)^(s - 1) / u^(1+s)) (Icc v 1) :=
      continuousOn_const.div (continuousOn_id.rpow_const (fun x hx => Or.inl (lt_of_lt_of_le hv0 hx.1).ne'))
       (fun x hx => (rpp (lt_of_lt_of_le hv0 hx.1) _).ne')
     exact hc.intervalIntegrable_of_Icc hv1.le
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hv1.le,
     intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv1.le h15 h16 hint]
    simp; ring
   have h23:IntegrableOn (fun u:Q => s*(1 - v)^(s - 1) / u^(1+s)) (Ioo v 1) V := by
    have hc:ContinuousOn (fun u:Q => s*(1 - v)^(s - 1) / u^(1+s)) (Icc v 1) :=
     continuousOn_const.div (continuousOn_id.rpow_const (fun x hx => Or.inl (lt_of_lt_of_le hv0 hx.1).ne'))
      (fun x hx => (rpp (lt_of_lt_of_le hv0 hx.1) _).ne')
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
   rw [← h17,ofReal_integral_eq_lintegral_ofReal h23
    (aem mIoo fun u hu => by
     dsimp only [Pi.zero_apply]
     have:0 < u := lt_trans hv0 hu.1
     have:0 < 1 - v := by linarith
     positivity)]
   rw [← lintegral_indicator mIoo,
    ← lintegral_indicator mIoo]
   congr 1; ext u
   by_cases h1:u ∈ Ioo (0:Q) 1 <;> by_cases h2:v < u
   · simp [Set.indicator,F,h1,h2,h1.2]
   · simp [Set.indicator,F,h1,h2]
   ·
    have:u ∉ Ioo v 1 := fun hu => h1 ⟨lt_trans hv0 hu.1,hu.2⟩
    simp [Set.indicator,h1,this]
   ·
    have:u ∉ Ioo v 1 := fun hu => h1 ⟨lt_trans hv0 hu.1,hu.2⟩
    simp [Set.indicator,h1,this]
  have h12:∫ v in Ioo (0:Q) 1,(1 - v)^(s - 1)*(v^(-s) - 1) =
    Real.pi / sin (Real.pi*s) - 1 / s := by
   have h19:IntegrableOn (fun v:Q => v^((1 - s) - 1)*(1 - v)^(s - 1)) (Ioo 0 1) V :=
    q16 (by linarith) hs0
   have h20:IntegrableOn (fun v:Q => (1 - v)^(s - 1)) (Ioo 0 1) V := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
     (by linarith:(-1:Q) < s - 1)).comp_sub_left 1
    simpa using h.symm
   have h14:∀ v ∈ Ioo (0:Q) 1,
     (1 - v)^(s - 1)*(v^(-s) - 1) =
      v^((1 - s) - 1)*(1 - v)^(s - 1) - (1 - v)^(s - 1) := by
    intro v _; rw [show (1 - s) - 1 = -s by ring]; ring
   rw [sIc mIoo h14,
    integral_sub h19 h20,
    q17 (by linarith) hs0]
   have h18:Gamma (1 - s)*Gamma s / Gamma ((1 - s)+s) =
     Real.pi / sin (Real.pi*s) := by
    rw [show (1 - s)+s = 1 by ring,Real.Gamma_one,div_one,mul_comm,
     Real.Gamma_mul_Gamma_one_sub]
   have h33:∫ v in Ioo (0:Q) 1,(1 - v)^(s - 1) = 1 / s := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
     intervalIntegral.integral_comp_sub_left (fun x => x^(s - 1)) 1]
    simp only [sub_self,sub_zero]
    rw [integral_rpow (Or.inl (by linarith:(-1:Q) < s - 1)),
     zero_rpow (by linarith:s - 1+1 ≠ 0),one_rpow,sub_zero,
     show s - 1+1 = s by ring]
   rw [h18,h33]
  have h22:IntegrableOn (fun v:Q => (1 - v)^(s - 1)*(v^(-s) - 1)) (Ioo 0 1) V := by
   have h1:IntegrableOn (fun v:Q => v^((1 - s) - 1)*(1 - v)^(s - 1)) (Ioo 0 1) V :=
    q16 (by linarith) hs0
   have h2:IntegrableOn (fun v:Q => (1 - v)^(s - 1)) (Ioo 0 1) V := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
     (by linarith:(-1:Q) < s - 1)).comp_sub_left 1
    simpa using h.symm
   refine (h1.sub h2).congr_fun (fun v _ => ?_) mIoo
   dsimp only [Pi.sub_apply]; rw [show (1 - s) - 1 = -s by ring]; ring
  have h27:∀ v ∈ Ioo (0:Q) 1,0 ≤ (1 - v)^(s - 1)*(v^(-s) - 1) := by
   intro v hv
   have h1v:0 < 1 - v := by linarith [hv.2]
   have h34:1 ≤ v^(-s) := by
    rw [← one_rpow (-s)]
    exact rpnp hv.1 hv.2.le (by linarith)
   exact mul_nonneg (rp0 h1v.le _) (by linarith)
  have h26:∀ u ∈ Ioo (0:Q) 1,0 ≤ (1 - (1 - u)^s) / u^(1+s) := by
   intro u hu
   have h1u:(1 - u)^s ≤ 1 := rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) hs0.le
   exact div_nonneg (by linarith) (rp0 hu.1.le _)
  have h25:∫⁻ u in Ioo (0:Q) 1,ENNReal.ofReal ((1 - (1 - u)^s) / u^(1+s)) =
    ∫⁻ v in Ioo (0:Q) 1,ENNReal.ofReal ((1 - v)^(s - 1)*(v^(-s) - 1)) := by
   rw [hlhs,h32,setLIntegral_congr_fun mIoo h30]
  have h21:IntegrableOn (fun u:Q => (1 - (1 - u)^s) / u^(1+s)) (Ioo 0 1) V := by
   refine ⟨Measurable.aestronglyMeasurable (by fun_prop),?_⟩
   rw [hasFiniteIntegral_iff_ofReal
    (aem mIoo fun u hu => h26 u hu),h25]
   exact (hasFiniteIntegral_iff_ofReal
    (aem mIoo fun v hv => h27 v hv)).mp h22.2
  have h13 := congr_arg ENNReal.toReal h25
  rw [← ofReal_integral_eq_lintegral_ofReal h21
    (aem mIoo fun u hu => h26 u hu),
   ← ofReal_integral_eq_lintegral_ofReal h22
    (aem mIoo fun v hv => h27 v hv),
   ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (aem mIoo fun u hu => h26 u hu)),
   ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (aem mIoo fun v hv => h27 v hv))] at h13
  rw [h13,h12]
 have h29:∫ u in Ioi (1:Q),(1:Q) / u^(1+s) = 1 / s := by
  have h1 := integral_Ioi_rpow_of_lt (a := -(1+s)) (c := (1:Q)) (by linarith) zero_lt_one
  have h14:∀ u ∈ Ioi (1:Q),(1:Q) / u^(1+s) = u^(-(1+s)) := by
   intro u hu; rw [one_div,rpn (by linarith [mem_Ioi.mp hu])]
  rw [sIc measurableSet_Ioi h14,h1]
  rw [one_rpow,show -(1+s)+1 = -s by ring]
  field_simp [hs0.ne']
 have h19:IntegrableOn (fun u:Q => (1 - (max 0 (1 - u))^s) / u^(1+s)) (Ioo 0 1) V := by
  have h14:∀ u ∈ Ioo (0:Q) 1,
    (1 - (max 0 (1 - u))^s) / u^(1+s) = (1 - (1 - u)^s) / u^(1+s) := by
   intro u hu; rw [max_eq_right (by linarith [hu.2])]
  have hint':IntegrableOn (fun u:Q => (1 - (1 - u)^s) / u^(1+s)) (Ioo 0 1) V := by
   have hpos:0 < Real.pi / sin (Real.pi*s) - 1 / s := by
    have hsin:sin (Real.pi*s) < Real.pi*s := Real.sin_lt (by positivity)
    have hsp := q7 hs0 hs1
    rw [sub_pos,div_lt_div_iff₀ hs0 hsp]
    nlinarith [pi_pos]
   exact q55 (h28 ▸ hpos.ne')
  exact hint'.congr_fun (fun u hu => (h14 u hu).symm) mIoo
 have h20:IntegrableOn (fun u:Q => (1 - (max 0 (1 - u))^s) / u^(1+s)) (Ioi 1) V := by
  have h14:∀ u ∈ Ioi (1:Q),
    (1 - (max 0 (1 - u))^s) / u^(1+s) = (1:Q) / u^(1+s) := by
   intro u hu; rw [max_eq_left (by linarith [mem_Ioi.mp hu]),zero_rpow hs0.ne',sub_zero]
  have hint':IntegrableOn (fun u:Q => (1:Q) / u^(1+s)) (Ioi 1) V :=
   q55 (h29 ▸ (div_pos one_pos hs0).ne')
  exact hint'.congr_fun (fun u hu => (h14 u hu).symm) measurableSet_Ioi
 have h31:(Ioi (0:Q):Set Q) =ᵐ[V] (Ioo (0:Q) 1 ∪ Ioi (1:Q):Set Q) := by
  rw [ae_eq_set]
  constructor
  ·
   have hsub:Ioi (0:Q) \ (Ioo (0:Q) 1 ∪ Ioi (1:Q)) ⊆ {(1:Q)} := by
    intro u ⟨hu0,hnu⟩
    simp only [mem_union,mem_Ioo,mem_Ioi,not_or] at hnu
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnu.1 ⟨hu0,hlt⟩
    · exact hnu.2 hgt
   exact measure_mono_null hsub (measure_singleton 1)
  ·
   exact measure_mono_null (t := ∅) (fun u ⟨hu,hnu⟩ => by
    rcases hu with h1 | h2
    · exact hnu h1.1
    · exact hnu (lt_trans zero_lt_one (mem_Ioi.mp h2))) measure_empty
 rw [setIntegral_congr_set h31,
  setIntegral_union (Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [hu1.2,mem_Ioi.mp hu2])
   measurableSet_Ioi h19 h20]
 have heq1:∫ u in Ioo (0:Q) 1,(1 - (max 0 (1 - u))^s) / u^(1+s) =
   ∫ u in Ioo (0:Q) 1,(1 - (1 - u)^s) / u^(1+s) :=
  sIc mIoo fun u hu => by rw [max_eq_right (by linarith [hu.2])]
 have heq2:∫ u in Ioi (1:Q),(1 - (max 0 (1 - u))^s) / u^(1+s) =
   ∫ u in Ioi (1:Q),(1:Q) / u^(1+s) :=
  sIc measurableSet_Ioi fun u hu => by
   rw [max_eq_left (by linarith [mem_Ioi.mp hu]),zero_rpow hs0.ne',sub_zero]
 rw [heq1,heq2,h28,h29]
 ring
private def q79 (s ε l:Q):Q :=
 l^(-s) / (s*ε^(2*s)) -
  (∫ u in Ioo ε 1,(1 - u)^s*(l⁻¹+u)^s / u^(1+2*s)) -
  (∫ r in Ioo (l*ε) 1,(1 - r)^s*(l+r)^s / r^(1+2*s))
private lemma q80 {s ε l:Q} (hs0:0 < s) (hs1:s < 1)
  (hε0:0 < ε) (hl0:0 < l) (hε1:ε < 1) (hlε1:l*ε < 1) :
  HasDerivAt (q79 s ε)
   (l^(-s - 1)*(ε^(-2*s)*((1 - l*ε)^s*(1+ε)^s - 1) -
    s*ε^(1 - 2*s) *
     ∫ t in l..1,(1 - t*ε)^s*(1+(1+l - t)*ε)^(s - 1))) l := by
 have hd0:HasDerivAt (fun x:Q => x^(-s) / (s*ε^(2*s)))
   (-l^(-s - 1)*ε^(-2*s)) l := by
  have h1 := ((hasDerivAt_id l).rpow_const (p := -s) (Or.inl hl0.ne')).div_const (s*ε^(2*s))
  refine h1.congr_deriv ?_
  dsimp only [id_eq]
  rw [show (-2*s:Q) = -(2*s) by ring,rpn hε0.le]
  have hne:ε^(2*s) ≠ 0 := (rpp hε0 _).ne'
  have hs0':s ≠ 0 := hs0.ne'
  field_simp [hs0',hne]
 have hd1:HasDerivAt (fun x:Q => ∫ u in Ioo ε 1,(1 - u)^s*(x⁻¹+u)^s / u^(1+2*s))
   (-s*l^(-2:Q)*∫ u in Ioo ε 1,(1 - u)^s*(l⁻¹+u)^(s - 1) / u^(1+2*s)) l := by
  let F:Q -> Q -> Q := fun x u => (1 - u)^s*(x⁻¹+u)^s / u^(1+2*s)
  let F':Q -> Q -> Q := fun x u => -s*x^(-2:Q)*((1 - u)^s*(x⁻¹+u)^(s - 1) / u^(1+2*s))
  let sNb:Set Q := Ioo (l / 2) (2*l)
  have hsNb:sNb ∈ 𝓝 l := Ioo_mem_nhds (by linarith) (by linarith)
  have h11:Integrable (F l) (V.restrict (Ioo ε 1)) := by
   have hc:ContinuousOn (F l) (Icc ε 1) := by
    refine (ContinuousOn.mul ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr hs0.le))
     ((continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr hs0.le))).div
     (continuousOn_id.rpow_const (fun u hu => Or.inl (lt_of_lt_of_le hε0 hu.1).ne'))
     (fun u hu => (rpp (lt_of_lt_of_le hε0 hu.1) _).ne')
   exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set M1 := s*(l / 2)^(-2:Q)*((2*l)⁻¹^(s - 1) / ε^(1+2*s))
  have hpar := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
   (μ := V.restrict (Ioo ε 1)) (x₀ := l) (s := sNb) (bound := fun _ => M1) hsNb
   (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
   h11
   (Measurable.aestronglyMeasurable (by dsimp [F']; fun_prop))
   (aem mIoo fun u hu x hx => by
    have hx0:0 < x := lt_trans (by linarith) hx.1
    have hu0:0 < u := lt_trans hε0 hu.1
    have hxu:(2*l)⁻¹ < x⁻¹+u := by
     have:(2*l)⁻¹ < x⁻¹ := (inv_lt_inv₀ (by linarith) hx0).mpr hx.2
     linarith
    have hxu0:0 < x⁻¹+u := by positivity
    have h1u:0 ≤ 1 - u := by linarith [hu.2]
    dsimp only [F']
    rw [nab,abs_mul,abs_mul,abs_neg,aP hs0,
     aP (rpp hx0 _),
     aN (div_nonneg (mul_nonneg (rp0 h1u _) (rp0 hxu0.le _))
      (rp0 hu0.le _))]
    have h1:x^(-2:Q) ≤ (l / 2)^(-2:Q) :=
     rpnp (by linarith) hx.1.le (by norm_num)
    have h2:(1 - u)^s ≤ 1 := rpow_le_one h1u (by linarith [hu.1]) hs0.le
    have h3:(x⁻¹+u)^(s - 1) ≤ (2*l)⁻¹^(s - 1) :=
     rpnp (by positivity) hxu.le (by linarith)
    have h4:ε^(1+2*s) ≤ u^(1+2*s) :=
     rpow_le_rpow hε0.le hu.1.le (by positivity)
    have hnum:(1 - u)^s*(x⁻¹+u)^(s - 1) ≤ (2*l)⁻¹^(s - 1) := by
     calc
      (1 - u)^s*(x⁻¹+u)^(s - 1) ≤ 1*(2*l)⁻¹^(s - 1) :=
        mul_le_mul h2 h3 (rp0 hxu0.le _) zero_le_one
      _ = _ := one_mul _
    have hdiv:(1 - u)^s*(x⁻¹+u)^(s - 1) / u^(1+2*s) ≤
      (2*l)⁻¹^(s - 1) / ε^(1+2*s) :=
     div_le_div₀ (by positivity) hnum (rpp hε0 _) h4
    calc
     s*x^(-2:Q)*((1 - u)^s*(x⁻¹+u)^(s - 1) / u^(1+2*s))
      ≤ s*(l / 2)^(-2:Q)*((2*l)⁻¹^(s - 1) / ε^(1+2*s)) :=
       mul_le_mul (mul_le_mul_of_nonneg_left h1 hs0.le) hdiv (by positivity) (by positivity))
   (integrableOn_const (by simp))
   (aem mIoo fun u hu x hx => by
    have hx0:0 < x := lt_trans (by linarith) hx.1
    have hu0:0 < u := lt_trans hε0 hu.1
    have hxu:0 < x⁻¹+u := by positivity
    have h1:HasDerivAt (fun t:Q => t⁻¹+u) (-(x^2)⁻¹) x :=
     (hasDerivAt_inv hx0.ne').add_const u
    have h2 := ((h1.rpow_const (p := s) (Or.inl hxu.ne')).const_mul ((1 - u)^s)).div_const (u^(1+2*s))
    refine h2.congr_deriv ?_
    dsimp only [F']
    rw [show (x^2)⁻¹ = x^(-2:Q) by rw [rpn hx0.le]; norm_cast]
    ring)
  have h2 := hpar.2
  dsimp only [F,F'] at h2
  rwa [icm] at h2
 have hd2:HasDerivAt (fun x:Q => ∫ r in Ioo (x*ε) 1,(1 - r)^s*(x+r)^s / r^(1+2*s))
   (-ε*((1 - l*ε)^s*(l+l*ε)^s / (l*ε)^(1+2*s)) +
    s*∫ r in Ioo (l*ε) 1,(1 - r)^s*(l+r)^(s - 1) / r^(1+2*s)) l := by
  let g:Q -> Q -> Q := fun x r => (1 - r)^s*(x+r)^s / r^(1+2*s)
  let g':Q -> Q -> Q := fun x r => s*((1 - r)^s*(x+r)^(s - 1) / r^(1+2*s))
  set δ := min (l / 2) ((1 - l*ε) / (2*ε))
  have hδ:0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have h31:(fun x:Q => ∫ r in Ioo (x*ε) 1,g x r) =ᶠ[𝓝 l]
    fun x:Q => (∫ r in Ioo (l*ε) 1,g x r) -
     (∫ r in (l*ε)..(x*ε),g l r) -
     (∫ r in (l*ε)..(x*ε),(g x r - g l r)) := by
   filter_upwards [Ioo_mem_nhds (by linarith:l - δ < l) (by linarith:l < l+δ)] with x hx
   have hx0:0 < x := by have:δ ≤ l / 2 := min_le_left _ _; linarith [hx.1]
   have hxε1:x*ε < 1 := by
    have h1:δ ≤ (1 - l*ε) / (2*ε) := min_le_right _ _
    have h2:δ*(2*ε) ≤ 1 - l*ε := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hx.2]
   have h25:∀ y ∈ Icc (min (l*ε) (x*ε)) 1,ContinuousAt (g x) y := by
    intro y hy
    have hy0:0 < y := lt_of_lt_of_le (lt_min (mul_pos hl0 hε0) (mul_pos hx0 hε0)) hy.1
    have hxy:0 < x+y := by linarith
    refine ContinuousAt.div ?_ (continuousAt_id.rpow_const (Or.inl hy0.ne'))
     (rpp hy0 _).ne'
    refine ContinuousAt.mul ?_ ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hxy.ne'))
    exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hs0.le)
   have h24:∀ y ∈ Icc (min (l*ε) (x*ε)) 1,ContinuousAt (g l) y := by
    intro y hy
    have hy0:0 < y := lt_of_lt_of_le (lt_min (mul_pos hl0 hε0) (mul_pos hx0 hε0)) hy.1
    have hly:0 < l+y := by linarith
    refine ContinuousAt.div ?_ (continuousAt_id.rpow_const (Or.inl hy0.ne'))
     (rpp hy0 _).ne'
    refine ContinuousAt.mul ?_ ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hly.ne'))
    exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hs0.le)
   have h14:ContinuousOn (g x) (Icc (min (l*ε) (x*ε)) 1) :=
    fun y hy => (h25 y hy).continuousWithinAt
   have h13:ContinuousOn (g l) (Icc (min (l*ε) (x*ε)) 1) :=
    fun y hy => (h24 y hy).continuousWithinAt
   have hi1:IntervalIntegrable (g x) V (x*ε) 1 :=
    (h14.mono (fun y hy => ⟨le_trans (min_le_right _ _) hy.1,hy.2⟩)).intervalIntegrable_of_Icc hxε1.le
   have hi2:IntervalIntegrable (g x) V (l*ε) 1 :=
    (h14.mono (fun y hy => ⟨le_trans (min_le_left _ _) hy.1,hy.2⟩)).intervalIntegrable_of_Icc hlε1.le
   have hi3:IntervalIntegrable (g x) V (l*ε) (x*ε) := by
    refine (h14.mono ?_).intervalIntegrable
    intro y hy
    rcases le_total (l*ε) (x*ε) with h | h
    · rw [Set.uIcc_of_le h] at hy; exact ⟨le_trans (min_le_left _ _) hy.1,le_trans hy.2 hxε1.le⟩
    · rw [Set.uIcc_of_ge h] at hy; exact ⟨le_trans (min_le_right _ _) hy.1,le_trans hy.2 hlε1.le⟩
   have hi4:IntervalIntegrable (g l) V (l*ε) (x*ε) := by
    refine (h13.mono ?_).intervalIntegrable
    intro y hy
    rcases le_total (l*ε) (x*ε) with h | h
    · rw [Set.uIcc_of_le h] at hy; exact ⟨le_trans (min_le_left _ _) hy.1,le_trans hy.2 hxε1.le⟩
    · rw [Set.uIcc_of_ge h] at hy; exact ⟨le_trans (min_le_right _ _) hy.1,le_trans hy.2 hlε1.le⟩
   rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hxε1.le,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hlε1.le,
    intervalIntegral.integral_sub hi3 hi4]
   have hadd := intervalIntegral.integral_add_adjacent_intervals hi3 hi1
   linarith
  have hd2A:HasDerivAt (fun x:Q => ∫ r in Ioo (l*ε) 1,g x r)
    (s*∫ r in Ioo (l*ε) 1,(1 - r)^s*(l+r)^(s - 1) / r^(1+2*s)) l := by
   have hsNb:Ioo (l / 2) (2*l) ∈ 𝓝 l := Ioo_mem_nhds (by linarith) (by linarith)
   have h23:Integrable (g l) (V.restrict (Ioo (l*ε) 1)) := by
    have hc:ContinuousOn (g l) (Icc (l*ε) 1) := by
     refine (ContinuousOn.mul ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr hs0.le))
      ((continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr hs0.le))).div
      (continuousOn_id.rpow_const (fun r hr => Or.inl (lt_of_lt_of_le (mul_pos hl0 hε0) hr.1).ne'))
      (fun r hr => (rpp (lt_of_lt_of_le (mul_pos hl0 hε0) hr.1) _).ne')
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
   set M2 := s*((l / 2)^(s - 1) / (l*ε)^(1+2*s))
   have hpar := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := g')
    (μ := V.restrict (Ioo (l*ε) 1)) (x₀ := l) (s := Ioo (l / 2) (2*l))
    (bound := fun _ => M2) hsNb
    (Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by dsimp [g]; fun_prop))
    h23
    (Measurable.aestronglyMeasurable (by dsimp [g']; fun_prop))
    (aem mIoo fun r hr x hx => by
     have hr0:0 < r := lt_trans (mul_pos hl0 hε0) hr.1
     have hxr:l / 2 < x+r := by linarith [hx.1]
     have h1r:0 ≤ 1 - r := by linarith [hr.2]
     dsimp only [g']
     rw [nab,abs_mul,aP hs0,
      aN (div_nonneg (mul_nonneg (rp0 h1r _) (rp0 (by linarith) _))
       (rp0 hr0.le _))]
     have h2:(1 - r)^s ≤ 1 := rpow_le_one h1r (by linarith [hr.1]) hs0.le
     have h3:(x+r)^(s - 1) ≤ (l / 2)^(s - 1) :=
      rpnp (by linarith) hxr.le (by linarith)
     have h4:(l*ε)^(1+2*s) ≤ r^(1+2*s) :=
      rpow_le_rpow (mul_pos hl0 hε0).le hr.1.le (by positivity)
     have hnum:(1 - r)^s*(x+r)^(s - 1) ≤ (l / 2)^(s - 1) := by
      calc
       (1 - r)^s*(x+r)^(s - 1) ≤ 1*(l / 2)^(s - 1) :=
         mul_le_mul h2 h3 (rp0 (by linarith) _) zero_le_one
       _ = _ := one_mul _
     exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hnum (rpp (mul_pos hl0 hε0) _) h4) hs0.le)
    (integrableOn_const (by simp))
    (aem mIoo fun r hr x hx => by
     have hr0:0 < r := lt_trans (mul_pos hl0 hε0) hr.1
     have hxr:0 < x+r := by linarith [hx.1]
     have h1:HasDerivAt (fun t:Q => t+r) 1 x := (hasDerivAt_id x).add_const r
     have h2 := ((h1.rpow_const (p := s) (Or.inl hxr.ne')).const_mul ((1 - r)^s)).div_const (r^(1+2*s))
     refine h2.congr_deriv ?_
     dsimp only [g']; ring)
   simpa [g,g',icm] using hpar.2
  have hd2B:HasDerivAt (fun x:Q => ∫ r in (l*ε)..(x*ε),g l r) (ε*g l (l*ε)) l := by
   have h18:ContinuousAt (g l) (l*ε) := by
    have hlε0:0 < l*ε := mul_pos hl0 hε0
    refine ContinuousAt.div ?_ (continuousAt_id.rpow_const (Or.inl hlε0.ne'))
     (rpp hlε0 _).ne'
    refine ContinuousAt.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by linarith:1 - l*ε ≠ 0)))
     ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by linarith:l+l*ε ≠ 0)))
   have hftc := intervalIntegral.integral_hasDerivAt_right (a := l*ε) (b := l*ε) (f := g l)
    IntervalIntegrable.refl
    ((Measurable.stronglyMeasurable (by dsimp [g]; fun_prop)).stronglyMeasurableAtFilter)
    h18
   have h16 := hftc.comp l ((hasDerivAt_id l).mul_const ε)
   exact h16.congr_deriv (by ring)
  have hd2C:HasDerivAt (fun x:Q => ∫ r in (l*ε)..(x*ε),(g x r - g l r)) 0 l := by
   rw [hasDerivAt_iff_isLittleO]
   set M3 := s*((l / 2)^(s - 1) / (l*ε / 2)^(1+2*s))
   have hM3:0 ≤ M3 := by dsimp [M3]; positivity
   have hlip:∀ᶠ x in 𝓝 l,‖∫ r in (l*ε)..(x*ε),(g x r - g l r)‖ ≤ (M3*ε)*‖x - l‖^2 := by
    filter_upwards [Ioo_mem_nhds (by linarith:l - δ < l) (by linarith:l < l+δ)] with x hx
    have hδl:δ ≤ l / 2 := min_le_left _ _
    have hx0:l / 2 < x := by linarith [hx.1]
    have hxε1:x*ε < 1 := by
     have h1:δ ≤ (1 - l*ε) / (2*ε) := min_le_right _ _
     have h2:δ*(2*ε) ≤ 1 - l*ε := (le_div_iff₀ (by positivity)).mp h1
     nlinarith [hx.2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := l*ε) (b := x*ε)
     (f := fun r => g x r - g l r) (C := M3 * |x - l|) (fun r hr => by
      have h30:l*ε / 2 < r := by
       rcases le_total (l*ε) (x*ε) with h | h
       · rw [Set.uIoc_of_le h] at hr; linarith [hr.1,mul_pos hl0 hε0]
       · rw [Set.uIoc_of_ge h] at hr; nlinarith [hr.1]
      have h29:r ≤ 1 := by
       rcases le_total (l*ε) (x*ε) with h | h
       · rw [Set.uIoc_of_le h] at hr; linarith [hr.2]
       · rw [Set.uIoc_of_ge h] at hr; linarith [hr.2]
      have hmvt : |g x r - g l r| ≤ M3 * |x - l| := by
       have h19:Convex Q (Icc (l / 2) (2*l)) := convex_Icc _ _
       have h41:x ∈ Icc (l / 2) (2*l) := ⟨hx0.le,by linarith [hx.2]⟩
       have h27:l ∈ Icc (l / 2) (2*l) := ⟨by linarith,by linarith⟩
       have hder:∀ t ∈ Icc (l / 2) (2*l),HasDerivWithinAt (fun y => g y r) (g' t r) (Icc (l / 2) (2*l)) t := by
        intro t ht
        have htr:0 < t+r := by linarith [ht.1,h30,mul_pos hl0 hε0]
        have h1 := (((hasDerivAt_id t).add_const r).rpow_const (p := s) (Or.inl htr.ne')).const_mul ((1 - r)^s)
        exact ((h1.div_const (r^(1+2*s))).congr_deriv (by dsimp [g']; ring)).hasDerivWithinAt
       have hbd:∀ t ∈ Icc (l / 2) (2*l),‖g' t r‖ ≤ M3 := by
        intro t ht
        have hr0:0 < r := lt_trans (by positivity) h30
        have htr:l / 2 < t+r := by linarith [ht.1]
        dsimp only [g',M3]
        rw [nab,abs_mul,aP hs0,
         aN (div_nonneg (mul_nonneg (rp0 (by linarith) _)
          (rp0 (by linarith) _)) (rp0 hr0.le _))]
        have h1:(1 - r)^s ≤ 1 := rpow_le_one (by linarith) (by linarith) hs0.le
        have h2:(t+r)^(s - 1) ≤ (l / 2)^(s - 1) :=
         rpnp (by linarith) htr.le (by linarith)
        have h3:(l*ε / 2)^(1+2*s) ≤ r^(1+2*s) :=
         rpow_le_rpow (by positivity) h30.le (by positivity)
        have hnum:(1 - r)^s*(t+r)^(s - 1) ≤ (l / 2)^(s - 1) := by
         calc
          (1 - r)^s*(t+r)^(s - 1) ≤ 1*(l / 2)^(s - 1) :=
            mul_le_mul h1 h2 (rp0 (by linarith) _) zero_le_one
          _ = _ := one_mul _
        exact mul_le_mul_of_nonneg_left
         (div_le_div₀ (by positivity) hnum (rpp (by positivity) _) h3) hs0.le
       simpa [nab] using
        h19.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd h27 h41
      simpa [nab] using hmvt)
    calc
     ‖∫ r in (l*ε)..(x*ε),(g x r - g l r)‖
      ≤ M3 * |x - l| * |x*ε - l*ε| := hle
     _ = M3 * |x - l| * (|x - l| * ε) := by
       rw [show x*ε - l*ε = (x - l)*ε by ring,abs_mul,aP hε0]
     _ = (M3*ε)*‖x - l‖^2 := by rw [nab]; ring
   rw [Asymptotics.isLittleO_iff]
   intro c hc
   filter_upwards [hlip,Metric.ball_mem_nhds l (div_pos hc (by positivity:0 < M3*ε+1))] with x hx1 hx2
   have h21:‖x - l‖ < c / (M3*ε+1) := by simpa [mem_ball,dist_eq_norm] using hx2
   simp only [intervalIntegral.integral_same,sub_zero,smul_zero]
   calc
    ‖∫ r in (l*ε)..(x*ε),(g x r - g l r)‖
     ≤ (M3*ε)*‖x - l‖^2 := hx1
    _ ≤ (M3*ε+1)*‖x - l‖*‖x - l‖ := by nlinarith [sq_nonneg ‖x - l‖,norm_nonneg (x - l)]
    _ ≤ c*‖x - l‖ := by
      have h1:(M3*ε+1)*‖x - l‖ ≤ c := by
       have := (lt_div_iff₀' (by positivity:0 < M3*ε+1)).mp h21; linarith
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  exact (((hd2A.sub hd2B).sub hd2C).congr_of_eventuallyEq h31).congr_deriv (by dsimp [g]; ring)
 have h15 := (hd0.sub hd1).sub hd2
 refine h15.congr_deriv ?_
 have h32:∫ u in Ioo ε 1,(1 - u)^s*(l⁻¹+u)^(s - 1) / u^(1+2*s) =
   l^(1 - s)*∫ v in Ioo (0:Q) (1 / ε - 1),v^s*(v+1+l)^(s - 1) := by
  let φ:Q -> Q := fun v => (v+1)⁻¹
  have himg:φ '' Ioo (0:Q) (1 / ε - 1) = Ioo ε 1 := by
   ext u; constructor
   ·
    rintro ⟨v,⟨hv0,hv1⟩,rfl⟩
    have hvp:0 < v+1 := by linarith
    refine ⟨?_,?_⟩
    ·
     dsimp [φ]; rw [← one_div,lt_div_iff₀ hvp]
     have:v+1 < 1 / ε := by linarith
     have h2 := (lt_div_iff₀ hε0).mp this
     linarith
    · dsimp [φ]; exact inv_lt_one_of_one_lt₀ (by linarith)
   ·
    rintro ⟨hu0,hu1⟩
    have hup:0 < u := lt_trans hε0 hu0
    refine ⟨1 / u - 1,⟨?_,?_⟩,?_⟩
    · rw [sub_pos,lt_div_iff₀ hup]; linarith
    · linarith [one_div_lt_one_div_of_lt hε0 hu0]
    · dsimp [φ]; rw [sub_add_cancel,one_div,inv_inv]
  have h20:∀ v ∈ Ioo (0:Q) (1 / ε - 1),HasDerivWithinAt φ (-((v+1)^2)⁻¹) (Ioo 0 (1 / ε - 1)) v :=
   fun v hv => (((hasDerivAt_id v).add_const 1).inv (by dsimp only [id_eq]; linarith [hv.1])).congr_deriv
    (by dsimp only [id_eq]; ring) |>.hasDerivWithinAt
  have hinj:InjOn φ (Ioo (0:Q) (1 / ε - 1)) := fun x _ y _ h => by
   have := inv_injective h; linarith
  rw [← himg,integral_image_eq_integral_abs_deriv_smul mIoo h20 hinj,
   ← icm]
  refine sIc mIoo fun v hv => ?_
  have hv0:0 < v := hv.1
  have hvp:0 < v+1 := by linarith
  have hvl:0 < v+1+l := by linarith
  dsimp only [φ]
  rw [smul_eq_mul,abs_neg,aP (inv_pos.mpr (sq_pos_of_pos hvp)),
   show 1 - (v+1)⁻¹ = v / (v+1) by field_simp [hvp.ne']; ring,
   show l⁻¹+(v+1)⁻¹ = (v+1+l) / (l*(v+1)) by field_simp [hl0.ne',hvp.ne'],
   mdr hv0.le hvp.le,mdr hvl.le (mul_nonneg hl0.le hvp.le),
   mul_rpow hl0.le hvp.le,inv_rpow hvp.le]
  have h28:(l^(s - 1))⁻¹ = l^(1 - s) := by rw [← rpn hl0.le]; congr 1; ring
  have h40:(v+1)^(1+2*s) / ((v+1)^2*(v+1)^s*(v+1)^(s - 1)) = 1 := by
   rw [show (v+1)^2 = (v+1)^(2:Q) by norm_cast,← rpa hvp,← rpa hvp,
    ← rpow_sub hvp,show (1+2*s) - ((2:Q)+s+(s - 1)) = 0 by ring,rpow_zero]
  have hne1:(v+1)^2 ≠ 0 := pow_ne_zero 2 hvp.ne'
  have hne2:(v+1)^s ≠ 0 := (rpp hvp _).ne'
  have hne3:(v+1)^(s - 1) ≠ 0 := (rpp hvp _).ne'
  have hne4:(v+1)^(1+2*s) ≠ 0 := (rpp hvp _).ne'
  have hne5:l^(s - 1) ≠ 0 := (rpp hl0 _).ne'
  calc
   ((v+1)^2)⁻¹*(v^s / (v+1)^s*((v+1+l)^(s - 1) / (l^(s - 1)*(v+1)^(s - 1))) /
      ((v+1)^(1+2*s))⁻¹)
    = (l^(s - 1))⁻¹*((v+1)^(1+2*s) / ((v+1)^2*(v+1)^s*(v+1)^(s - 1))) *
      (v^s*(v+1+l)^(s - 1)) := by field_simp [hne1,hne2,hne3,hne4,hne5]
   _ = l^(1 - s)*(v^s*(v+1+l)^(s - 1)) := by rw [h28,h40,mul_one]
 have h33:∫ r in Ioo (l*ε) 1,(1 - r)^s*(l+r)^(s - 1) / r^(1+2*s) =
   l^(-s - 1)*∫ v in Ioo (0:Q) (1 / ε - l),v^s*(v+1+l)^(s - 1) := by
  let φ:Q -> Q := fun v => l / (v+l)
  have himg:φ '' Ioo (0:Q) (1 / ε - l) = Ioo (l*ε) 1 := by
   ext r; constructor
   ·
    rintro ⟨v,⟨hv0,hv1⟩,rfl⟩
    have hvl:0 < v+l := by linarith
    refine ⟨?_,?_⟩
    ·
     dsimp [φ]; rw [lt_div_iff₀ hvl]
     have:v+l < 1 / ε := by linarith
     have h2 := (lt_div_iff₀ hε0).mp this
     nlinarith
    · dsimp [φ]; rw [div_lt_one hvl]; linarith
   ·
    rintro ⟨hr0,hr1⟩
    have hrp:0 < r := lt_trans (mul_pos hl0 hε0) hr0
    refine ⟨l / r - l,⟨?_,?_⟩,?_⟩
    · rw [sub_pos,lt_div_iff₀ hrp]; nlinarith
    ·
     have:l / r < 1 / ε := by rw [div_lt_div_iff₀ hrp hε0]; linarith
     linarith
    · dsimp [φ]; rw [sub_add_cancel,div_div_cancel₀ hl0.ne']
  have h20:∀ v ∈ Ioo (0:Q) (1 / ε - l),HasDerivWithinAt φ (-l / (v+l)^2) (Ioo 0 (1 / ε - l)) v := by
   intro v hv
   have hvl:0 < v+l := by linarith [hv.1]
   have h1 := (((hasDerivAt_id v).add_const l).inv (by dsimp only [id_eq]; exact hvl.ne')).const_mul l
   have h2:HasDerivAt (fun x:Q => l / (x+l)) (-l / (v+l)^2) v := by
    simpa [div_eq_mul_inv] using h1.congr_deriv (by dsimp only [id_eq]; ring)
   exact h2.hasDerivWithinAt
  have hinj:InjOn φ (Ioo (0:Q) (1 / ε - l)) := fun x hx y hy h => by
   dsimp only [φ] at h
   have hx1:0 < x+l := by linarith [hx.1]
   have hy1:0 < y+l := by linarith [hy.1]
   have h2 := (div_eq_div_iff hx1.ne' hy1.ne').mp h
   nlinarith
  rw [← himg,integral_image_eq_integral_abs_deriv_smul mIoo h20 hinj,
   ← icm]
  refine sIc mIoo fun v hv => ?_
  have hv0:0 < v := hv.1
  have hvl:0 < v+l := by linarith
  have hv1l:0 < v+1+l := by linarith
  dsimp only [φ]
  rw [smul_eq_mul,neg_div,abs_neg,aP (div_pos hl0 (sq_pos_of_pos hvl)),
   show 1 - l / (v+l) = v / (v+l) by field_simp [hvl.ne']; ring,
   show l+l / (v+l) = l*(v+1+l) / (v+l) by field_simp [hvl.ne']; ring,
   mdr hv0.le hvl.le,mdr (mul_nonneg hl0.le hv1l.le) hvl.le,
   mul_rpow hl0.le hv1l.le,mdr hl0.le hvl.le]
  have h26:l*l^(s - 1) / l^(1+2*s) = l^(-s - 1) := by
   conv_lhs => arg 1; arg 1; rw [← rpow_one l]
   rw [← rpa hl0,← rpow_sub hl0]; congr 1; ring
  have h39:(v+l)^(1+2*s) / ((v+l)^2*(v+l)^s*(v+l)^(s - 1)) = 1 := by
   rw [show (v+l)^2 = (v+l)^(2:Q) by norm_cast,← rpa hvl,← rpa hvl,
    ← rpow_sub hvl,show (1+2*s) - ((2:Q)+s+(s - 1)) = 0 by ring,rpow_zero]
  have hne1:(v+l)^2 ≠ 0 := pow_ne_zero 2 hvl.ne'
  have hne2:(v+l)^s ≠ 0 := (rpp hvl _).ne'
  have hne3:(v+l)^(s - 1) ≠ 0 := (rpp hvl _).ne'
  have hne4:(v+l)^(1+2*s) ≠ 0 := (rpp hvl _).ne'
  have hne5:l^(1+2*s) ≠ 0 := (rpp hl0 _).ne'
  calc
   l / (v+l)^2*(v^s / (v+l)^s*(l^(s - 1)*(v+1+l)^(s - 1) / (v+l)^(s - 1)) /
      (l^(1+2*s) / (v+l)^(1+2*s)))
    = (l*l^(s - 1) / l^(1+2*s)) *
      ((v+l)^(1+2*s) / ((v+l)^2*(v+l)^s*(v+l)^(s - 1))) *
      (v^s*(v+1+l)^(s - 1)) := by field_simp [hne1,hne2,hne3,hne4,hne5]
   _ = l^(-s - 1)*(v^s*(v+1+l)^(s - 1)) := by rw [h26,h39,mul_one]
 have h12:ε*((1 - l*ε)^s*(l+l*ε)^s / (l*ε)^(1+2*s)) =
   l^(-s - 1)*ε^(-2*s)*((1 - l*ε)^s*(1+ε)^s) := by
  rw [show l+l*ε = l*(1+ε) by ring,mul_rpow hl0.le (by linarith),
   mul_rpow hl0.le hε0.le]
  have hl_p:l^s / l^(1+2*s) = l^(-s - 1) := by
   rw [← rpow_sub hl0]; congr 1; ring
  have hε_p:ε / ε^(1+2*s) = ε^(-2*s) := by
   conv_lhs => arg 1; rw [← rpow_one ε]
   rw [← rpow_sub hε0]; congr 1; ring
  have hne1:l^(1+2*s) ≠ 0 := (rpp hl0 _).ne'
  have hne2:ε^(1+2*s) ≠ 0 := (rpp hε0 _).ne'
  calc
   ε*((1 - l*ε)^s*(l^s*(1+ε)^s) / (l^(1+2*s)*ε^(1+2*s)))
    = (l^s / l^(1+2*s))*(ε / ε^(1+2*s))*((1 - l*ε)^s*(1+ε)^s) := by
     field_simp [hne1,hne2]
   _ = _ := by rw [hl_p,hε_p]
 have h38:(∫ v in Ioo (0:Q) (1 / ε - 1),v^s*(v+1+l)^(s - 1)) -
   (∫ v in Ioo (0:Q) (1 / ε - l),v^s*(v+1+l)^(s - 1)) =
   -ε^(1 - 2*s)*∫ t in l..1,(1 - t*ε)^s*(1+(1+l - t)*ε)^(s - 1) := by
  have h1:0 < 1 / ε - 1 := by rw [sub_pos,lt_div_iff₀ hε0]; linarith
  have h2:0 < 1 / ε - l := by rw [sub_pos,lt_div_iff₀ hε0]; linarith
  have h17:∀ b > (0:Q),
    ContinuousOn (fun v:Q => v^s*(v+1+l)^(s - 1)) (Icc 0 b) := fun b _ =>
   (continuousOn_id.rpow_const (fun _ _ => Or.inr hs0.le)).mul
    (ContinuousOn.rpow_const (by fun_prop:ContinuousOn (fun v:Q => v+1+l) (Icc 0 b))
     (fun v hv => Or.inl (by linarith [hv.1])))
  have hi1:IntervalIntegrable (fun v:Q => v^s*(v+1+l)^(s - 1)) V 0 (1 / ε - 1) :=
   (h17 (1 / ε - 1) h1).intervalIntegrable_of_Icc h1.le
  have hi2:IntervalIntegrable (fun v:Q => v^s*(v+1+l)^(s - 1)) V 0 (1 / ε - l) :=
   (h17 (1 / ε - l) h2).intervalIntegrable_of_Icc h2.le
  have hi3:IntervalIntegrable (fun v:Q => v^s*(v+1+l)^(s - 1)) V (1 / ε - 1) (1 / ε - l) := by
   refine ContinuousOn.intervalIntegrable (μ := V) ((h17 (max (1 / ε - 1) (1 / ε - l)) (lt_max_of_lt_left h1)).mono ?_)
   intro v hv
   rcases le_total (1 / ε - 1) (1 / ε - l) with h | h
   · rw [Set.uIcc_of_le h] at hv; exact ⟨le_trans h1.le hv.1,le_trans hv.2 (le_max_right _ _)⟩
   · rw [Set.uIcc_of_ge h] at hv; exact ⟨le_trans h2.le hv.1,le_trans hv.2 (le_max_left _ _)⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h1.le,
   ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h2.le]
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi3
  have h34:(∫ v in (0:Q)..(1 / ε - 1),v^s*(v+1+l)^(s - 1)) -
    (∫ v in (0:Q)..(1 / ε - l),v^s*(v+1+l)^(s - 1)) =
    -(∫ v in (1 / ε - 1)..(1 / ε - l),v^s*(v+1+l)^(s - 1)) := by linarith
  rw [h34,neg_mul]
  congr 1
  have h16 := intervalIntegral.integral_comp_sub_left
   (f := fun v:Q => v^s*(v+1+l)^(s - 1)) (a := l) (b := 1) (1 / ε)
  rw [← h16,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have h35:0 < 1 - t*ε := by
   rcases le_total l 1 with h | h
   · rw [Set.uIcc_of_le h] at ht; nlinarith [ht.2]
   · rw [Set.uIcc_of_ge h] at ht; nlinarith [ht.2]
  have h36:0 < 1+(1+l - t)*ε := by
   rcases le_total l 1 with h | h
   · rw [Set.uIcc_of_le h] at ht; nlinarith [ht.2]
   · rw [Set.uIcc_of_ge h] at ht; nlinarith [ht.2]
  rw [show 1 / ε - t = (1 - t*ε) / ε by field_simp [hε0.ne'],
   show (1 - t*ε) / ε+1+l = (1+(1+l - t)*ε) / ε by field_simp [hε0.ne']; ring,
   mdr h35.le hε0.le,mdr h36.le hε0.le]
  have hε_comb:(ε^s*ε^(s - 1))⁻¹ = ε^(1 - 2*s) := by
   rw [← rpa hε0,← rpn hε0.le]; congr 1; ring
  have hne1:ε^s ≠ 0 := (rpp hε0 _).ne'
  have hne2:ε^(s - 1) ≠ 0 := (rpp hε0 _).ne'
  calc
   (1 - t*ε)^s / ε^s*((1+(1+l - t)*ε)^(s - 1) / ε^(s - 1))
    = (ε^s*ε^(s - 1))⁻¹*((1 - t*ε)^s*(1+(1+l - t)*ε)^(s - 1)) := by
     field_simp [hne1,hne2]
   _ = _ := by rw [hε_comb]
 have h26:l^(-2:Q)*l^(1 - s) = l^(-s - 1) := by
  rw [← rpa hl0]; congr 1; ring
 rw [h32,h33,neg_mul ε,h12]
 set I1 := ∫ v in Ioo (0:Q) (1 / ε - 1),v^s*(v+1+l)^(s - 1)
 set I2 := ∫ v in Ioo (0:Q) (1 / ε - l),v^s*(v+1+l)^(s - 1)
 have h37:-s*l^(-2:Q)*(l^(1 - s)*I1) = -s*l^(-s - 1)*I1 := by
  rw [← mul_assoc,mul_assoc (-s),h26]
 rw [h37]
 have h22:(-l^(-s - 1)*ε^(-2*s) - -s*l^(-s - 1)*I1) -
   (-(l^(-s - 1)*ε^(-2*s)*((1 - l*ε)^s*(1+ε)^s))+s*(l^(-s - 1)*I2)) =
   l^(-s - 1)*(ε^(-2*s)*((1 - l*ε)^s*(1+ε)^s - 1)+s*(I1 - I2)) := by ring
 rw [h22,h38]; ring
private def q81 (s l u:Q):Q :=
 (2 - (max 0 (1 - u))^s*(1+l*u)^s - (max 0 (1 - l*u))^s*(1+u)^s) /
  u^(1+2*s)
private lemma q82 {s l:Q} (hs0:0 < s) (hs1:s < 1) (hl0:0 < l) :
  IntegrableOn (q81 s l) (Ioi 0) V := by
 set δ := min (1 / 2) (1 / (2*l))
 have hδ:0 < δ := lt_min (by norm_num) (by positivity)
 have h17:IntegrableOn (q81 s l) (Ioo 0 δ) V := by
  set Cs := s*(|s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2)))
  have hCs:0 ≤ Cs := by positivity
  have hdom:IntegrableOn (fun u:Q => (4*(Cs+s^2*2)*(1+l)^2)*u^(1 - 2*s))
    (Ioo 0 δ) V := by
   rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le]
   exact (intervalIntegral.intervalIntegrable_rpow' (by linarith:(-1:Q) < 1 - 2*s)).const_mul _
  refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold q81; fun_prop)) ?_
  filter_upwards [ae_restrict_mem mIoo] with u hu
  have hu0:0 < u := hu.1
  have h20:u ≤ 1 / 2 := le_trans hu.2.le (min_le_left _ _)
  have h16:l*u ≤ 1 / 2 := by
   have h1:u ≤ 1 / (2*l) := le_trans hu.2.le (min_le_right _ _)
   have h2 := (le_div_iff₀ (by positivity:0 < 2*l)).mp h1
   linarith
  dsimp only [q81]
  rw [max_eq_right (by linarith),max_eq_right (by linarith),nab,abs_div,
   aP (rpp hu0 _)]
  have hb1 : |(1+(-u))^s - 1 - s*(-u)| ≤ Cs*(-u)^2 :=
   q77 hs0 hs1 (x := -u) (by rw [abs_neg,aP hu0]; exact h20)
  have hb2 : |(1+l*u)^s - 1 - s*(l*u)| ≤ Cs*(l*u)^2 :=
   q77 hs0 hs1 (x := l*u) (by rw [aP (mul_pos hl0 hu0)]; exact h16)
  have hb3 : |(1+(-(l*u)))^s - 1 - s*(-(l*u))| ≤ Cs*(-(l*u))^2 :=
   q77 hs0 hs1 (x := -(l*u)) (by rw [abs_neg,aP (mul_pos hl0 hu0)]; exact h16)
  have hb4 : |(1+u)^s - 1 - s*u| ≤ Cs*u^2 :=
   q77 hs0 hs1 (x := u) (by rw [aP hu0]; exact h20)
  have h14 : |(1+l*u)^s| ≤ 2 := by
   rw [aN (rp0 (by positivity) _)]
   exact le_trans (rpow_le_rpow (by positivity) (by linarith:1+l*u ≤ 2) hs0.le)
    (Real.rpow_le_self_of_one_le (by norm_num) hs1.le)
  have h15 : |(1+u)^s| ≤ 2 := by
   rw [aN (rp0 (by positivity) _)]
   exact le_trans (rpow_le_rpow (by positivity) (by linarith:1+u ≤ 2) hs0.le)
    (Real.rpow_le_self_of_one_le (by norm_num) hs1.le)
  set e1 := (1 - u)^s - (1 - s*u)
  set e2 := (1+l*u)^s - (1+s*(l*u))
  set e3 := (1 - l*u)^s - (1 - s*(l*u))
  set e4 := (1+u)^s - (1+s*u)
  have he1 : |e1| ≤ Cs*u^2 := by
   have h1:e1 = (1+(-u))^s - 1 - s*(-u) := by dsimp [e1]; ring_nf
   rw [h1]; simpa using hb1
  have he2 : |e2| ≤ Cs*(l*u)^2 := by
   have h1:e2 = (1+l*u)^s - 1 - s*(l*u) := by dsimp [e2]; ring
   rw [h1]; exact hb2
  have he3 : |e3| ≤ Cs*(l*u)^2 := by
   have h1:e3 = (1+(-(l*u)))^s - 1 - s*(-(l*u)) := by dsimp [e3]; ring_nf
   rw [h1]; simpa using hb3
  have he4 : |e4| ≤ Cs*u^2 := by
   have h1:e4 = (1+u)^s - 1 - s*u := by dsimp [e4]; ring
   rw [h1]; exact hb4
  have h1su : |1 - s*u| ≤ 1 := by
   rw [aN (by nlinarith [hs1,h20])]; nlinarith [hs0,hu0]
  have h11 : |1 - s*(l*u)| ≤ 1 := by
   have hpos:0 < s*(l*u) := mul_pos hs0 (mul_pos hl0 hu0)
   rw [aN (by nlinarith [hs1,h16])]; linarith
  have h13:2 - (1 - u)^s*(1+l*u)^s - (1 - l*u)^s*(1+u)^s =
    -(e1*(1+l*u)^s+(1 - s*u)*e2+e3*(1+u)^s+(1 - s*(l*u))*e4 -
     2*s^2*l*u^2) := by dsimp [e1,e2,e3,e4]; ring
  have h18 : |2 - (1 - u)^s*(1+l*u)^s - (1 - l*u)^s*(1+u)^s| ≤
    (4*(Cs+s^2*2)*(1+l)^2)*u^2 := by
   rw [h13,abs_neg]
   have htri : |e1*(1+l*u)^s+(1 - s*u)*e2+e3*(1+u)^s +
      (1 - s*(l*u))*e4 - 2*s^2*l*u^2| ≤
     |e1| * |(1+l*u)^s| + |1 - s*u| * |e2| + |e3| * |(1+u)^s| +
      |1 - s*(l*u)| * |e4| + 2*s^2*l*u^2 := by
    have h1 := abs_sub (e1*(1+l*u)^s+(1 - s*u)*e2+e3*(1+u)^s+(1 - s*(l*u))*e4)
     (2*s^2*l*u^2)
    have h2 := abs_add_le (e1*(1+l*u)^s+(1 - s*u)*e2+e3*(1+u)^s) ((1 - s*(l*u))*e4)
    have h3 := abs_add_le (e1*(1+l*u)^s+(1 - s*u)*e2) (e3*(1+u)^s)
    have h4 := abs_add_le (e1*(1+l*u)^s) ((1 - s*u)*e2)
    rw [aN (by positivity:0 ≤ 2*s^2*l*u^2)] at h1
    rw [abs_mul] at h2 h3
    rw [abs_mul,abs_mul] at h4
    linarith
   have h5 : |e1| * |(1+l*u)^s| ≤ 2*Cs*u^2 := by
    calc
     |e1| * |(1+l*u)^s| ≤ (Cs*u^2)*2 := mul_le_mul he1 h14 (abs_nonneg _) (by positivity)
     _ = 2*Cs*u^2 := by ring
   have h6 : |1 - s*u| * |e2| ≤ Cs*(l*u)^2 := by
    calc
     |1 - s*u| * |e2| ≤ 1*(Cs*(l*u)^2) := mul_le_mul h1su he2 (abs_nonneg _) zero_le_one
     _ = Cs*(l*u)^2 := one_mul _
   have h7 : |e3| * |(1+u)^s| ≤ 2*Cs*(l*u)^2 := by
    calc
     |e3| * |(1+u)^s| ≤ (Cs*(l*u)^2)*2 := mul_le_mul he3 h15 (abs_nonneg _) (by positivity)
     _ = 2*Cs*(l*u)^2 := by ring
   have h8 : |1 - s*(l*u)| * |e4| ≤ Cs*u^2 := by
    calc
     |1 - s*(l*u)| * |e4| ≤ 1*(Cs*u^2) := mul_le_mul h11 he4 (abs_nonneg _) zero_le_one
     _ = Cs*u^2 := one_mul _
   have h9:3*Cs*u^2+3*Cs*(l*u)^2+2*s^2*l*u^2 ≤
     4*(Cs+s^2*2)*(1+l)^2*u^2 := by
    have h1l:1+l^2 ≤ (1+l)^2 := by
     have:0 ≤ 2*l := by positivity
     linarith [show (1+l)^2 = 1+2*l+l^2 by ring]
    have h2l:l ≤ (1+l)^2 := by
     have:0 ≤ 1+l+l^2 := by positivity
     linarith [show (1+l)^2 = 1+2*l+l^2 by ring]
    have ha:3*Cs*(1+l^2) ≤ 4*Cs*(1+l)^2 := by
     have h1 := mul_le_mul_of_nonneg_left h1l (by positivity:0 ≤ 3*Cs)
     have h2:0 ≤ Cs*(1+l)^2 := by positivity
     linarith
    have hb:2*s^2*l ≤ 8*s^2*(1+l)^2 := by
     have h1 := mul_le_mul_of_nonneg_left h2l (by positivity:0 ≤ 2*s^2)
     have h2:0 ≤ 6*s^2*(1+l)^2 := by positivity
     linarith
    have h19:3*Cs+3*Cs*l^2+2*s^2*l ≤ 4*(Cs+s^2*2)*(1+l)^2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h19 (sq_nonneg u)
    linarith [show (l*u)^2 = l^2*u^2 by ring]
   linarith
  have h12:u^2 / u^(1+2*s) = u^(1 - 2*s) := by
   rw [show u^2 = u^(2:Q) by norm_cast,← rpow_sub hu0]; congr 1; ring
  rw [← h12,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h18 (rp0 hu0.le _)
 have hfar:IntegrableOn (q81 s l) (Ioi δ) V := by
  set Cfar := 2+(1+l)^s+(1+l⁻¹)^s
  have hdom:IntegrableOn (fun u:Q => Cfar*u^(-(1+2*s))) (Ioi δ) V :=
   (integrableOn_Ioi_rpow_of_lt (by linarith:-(1+2*s) < -1) hδ).const_mul Cfar
  refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold q81; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0 < u := lt_trans hδ hu
  dsimp only [q81]
  rw [nab,abs_div,aP (rpp hu0 _),
   div_eq_mul_inv,← rpn hu0.le]
  refine mul_le_mul_of_nonneg_right ?_ (rp0 hu0.le _)
  have ht1:(max 0 (1 - u))^s*(1+l*u)^s ≤ (1+l)^s := by
   by_cases h1:u ≤ 1
   ·
    rw [max_eq_right (by linarith)]
    calc
     (1 - u)^s*(1+l*u)^s ≤ 1*(1+l)^s :=
       mul_le_mul (rpow_le_one (by linarith) (by linarith) hs0.le)
        (rpow_le_rpow (by positivity) (by nlinarith) hs0.le) (rp0 (by positivity) _) zero_le_one
     _ = _ := one_mul _
   · rw [max_eq_left (by linarith),zero_rpow hs0.ne',zero_mul]; positivity
  have ht2:(max 0 (1 - l*u))^s*(1+u)^s ≤ (1+l⁻¹)^s := by
   by_cases h1:l*u ≤ 1
   ·
    rw [max_eq_right (by linarith)]
    have h21:u ≤ l⁻¹ := by rw [← one_div,le_div_iff₀ hl0]; linarith
    calc
     (1 - l*u)^s*(1+u)^s ≤ 1*(1+l⁻¹)^s :=
       mul_le_mul (rpow_le_one (by linarith) (by nlinarith) hs0.le)
        (rpow_le_rpow (by positivity) (by linarith) hs0.le) (rp0 (by positivity) _) zero_le_one
     _ = _ := one_mul _
   · rw [max_eq_left (by linarith),zero_rpow hs0.ne',zero_mul]; positivity
  have hnn1:0 ≤ (max 0 (1 - u))^s*(1+l*u)^s := by positivity
  have hnn2:0 ≤ (max 0 (1 - l*u))^s*(1+u)^s := by positivity
  rw [abs_le]; constructor <;> linarith
 have hsplit_δ:(Ioi (0:Q):Set Q) =ᵐ[V] (Ioo (0:Q) δ ∪ Ioi δ:Set Q) := by
  rw [ae_eq_set]
  constructor
  ·
   have hsub:Ioi (0:Q) \ (Ioo (0:Q) δ ∪ Ioi δ) ⊆ {δ} := by
    intro u ⟨hu0,hnu⟩
    simp only [mem_union,mem_Ioo,mem_Ioi,not_or] at hnu
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnu.1 ⟨hu0,hlt⟩
    · exact hnu.2 hgt
   exact measure_mono_null hsub (measure_singleton δ)
  ·
   exact measure_mono_null (t := ∅) (fun u ⟨hu,hnu⟩ => by
    rcases hu with h1 | h2
    · exact hnu h1.1
    · exact hnu (lt_trans hδ h2)) measure_empty
 exact (h17.union hfar).congr_set_ae hsplit_δ
private lemma q83 {s l ε:Q} (hs0:0 < s) (hs1:s < 1)
  (hl0:0 < l) (hε0:0 < ε) (_hε1:ε < 1) (_hlε1:l*ε < 1) :
  q79 s ε l = l^(-s)*∫ u in Ioi ε,q81 s l u := by
 have h0:∫ u in Ioi ε,(2:Q) / u^(1+2*s) = 1 / (s*ε^(2*s)) := by
  have h1 := integral_Ioi_rpow_of_lt (a := -(1+2*s)) (c := ε) (by linarith) hε0
  have h12:∀ u ∈ Ioi ε,(2:Q) / u^(1+2*s) = 2*u^(-(1+2*s)) := by
   intro u hu; rw [div_eq_mul_inv,rpn (lt_trans hε0 (mem_Ioi.mp hu)).le]
  rw [sIc measurableSet_Ioi h12,
   icm,h1,show -(1+2*s)+1 = -(2*s) by ring,
   rpn hε0.le]
  have hne:ε^(2*s) ≠ 0 := (rpp hε0 _).ne'
  field_simp [hs0.ne',hne]
 have h1:l^(-s)*∫ u in Ioi ε,(max 0 (1 - u))^s*(1+l*u)^s / u^(1+2*s) =
   ∫ u in Ioo ε 1,(1 - u)^s*(l⁻¹+u)^s / u^(1+2*s) := by
  have hcut:∫ u in Ioi ε,(max 0 (1 - u))^s*(1+l*u)^s / u^(1+2*s) =
    ∫ u in Ioo ε 1,(1 - u)^s*(1+l*u)^s / u^(1+2*s) := by
   rw [← integral_indicator measurableSet_Ioi,
    ← integral_indicator mIoo]
   refine integral_congr_ae ?_
   have hne1:∀ᵐ u ∂V,u ≠ (1:Q) := by rw [ae_iff]; simp
   filter_upwards [hne1] with u hu1
   by_cases hlt:ε < u
   ·
    by_cases hlt1:u < 1
    · simp [Set.indicator,hlt,hlt1,max_eq_right (by linarith:0 ≤ 1 - u)]
    ·
     have hge:1 ≤ u := le_of_not_gt hlt1
     simp [Set.indicator,hlt,hlt1,max_eq_left (by linarith:1 - u ≤ 0),zero_rpow hs0.ne']
   · simp [Set.indicator,hlt]
  rw [hcut,← icm]
  refine sIc mIoo fun u hu => ?_
  rw [show l⁻¹+u = l⁻¹*(1+l*u) by field_simp [hl0.ne'],
   mul_rpow (inv_nonneg.mpr hl0.le) (by linarith [mul_pos hl0 (lt_trans hε0 hu.1)]),
   inv_rpow hl0.le,← rpn hl0.le]
  ring
 have h2:l^(-s)*∫ u in Ioi ε,(max 0 (1 - l*u))^s*(1+u)^s / u^(1+2*s) =
   ∫ r in Ioo (l*ε) 1,(1 - r)^s*(l+r)^s / r^(1+2*s) := by
  have hcut:∫ u in Ioi ε,(max 0 (1 - l*u))^s*(1+u)^s / u^(1+2*s) =
    ∫ u in Ioo ε (1 / l),(1 - l*u)^s*(1+u)^s / u^(1+2*s) := by
   rw [← integral_indicator measurableSet_Ioi,
    ← integral_indicator mIoo]
   refine integral_congr_ae ?_
   have hne:∀ᵐ u ∂V,u ≠ 1 / l := by rw [ae_iff]; simp
   filter_upwards [hne] with u hu1
   by_cases hlt:ε < u
   ·
    by_cases hlt1:u < 1 / l
    ·
     have hlu:l*u < 1 := by have := (lt_div_iff₀ hl0).mp hlt1; linarith
     rw [indicator_of_mem (mem_Ioi.mpr hlt),
      indicator_of_mem (show u ∈ Ioo ε (1 / l) from ⟨hlt,hlt1⟩),
      max_eq_right (by linarith)]
    ·
     have hge:1 ≤ l*u := by have := (div_le_iff₀ hl0).mp (le_of_not_gt hlt1); linarith
     rw [indicator_of_mem (mem_Ioi.mpr hlt),indicator_of_notMem (fun h => hlt1 h.2),
      max_eq_left (by linarith),zero_rpow hs0.ne',zero_mul,zero_div]
   · simp [Set.indicator,hlt]
  rw [hcut]
  have himg:(fun u:Q => l*u) '' Ioo ε (1 / l) = Ioo (l*ε) 1 := by
   ext r; constructor
   ·
    rintro ⟨u,⟨hu1,hu2⟩,rfl⟩
    exact ⟨mul_lt_mul_of_pos_left hu1 hl0,by have := (lt_div_iff₀ hl0).mp hu2; linarith⟩
   ·
    rintro ⟨hr1,hr2⟩
    refine ⟨r / l,⟨(lt_div_iff₀ hl0).mpr (by linarith),div_lt_div_of_pos_right hr2 hl0⟩,
     mul_div_cancel₀ r hl0.ne'⟩
  have h13:∀ u ∈ Ioo ε (1 / l),HasDerivWithinAt (fun x:Q => l*x) l (Ioo ε (1 / l)) u :=
   fun u _ => by simpa using ((hasDerivAt_id u).const_mul l).hasDerivWithinAt
  have hinj:InjOn (fun x:Q => l*x) (Ioo ε (1 / l)) := fun _ _ _ _ h => mul_left_cancel₀ hl0.ne' h
  rw [← himg,integral_image_eq_integral_abs_deriv_smul mIoo h13 hinj,
   ← icm]
  refine sIc mIoo fun u hu => ?_
  have hu0:0 < u := lt_trans hε0 hu.1
  rw [smul_eq_mul,aP hl0,show l+l*u = l*(1+u) by ring,
   mul_rpow hl0.le (by linarith),mul_rpow hl0.le hu0.le]
  have h18:l*l^s / l^(1+2*s) = l^(-s) := by
   conv_lhs => arg 1; arg 1; rw [← rpow_one l]
   rw [← rpa hl0,← rpow_sub hl0]; congr 1; ring
  have hne1:l^(1+2*s) ≠ 0 := (rpp hl0 _).ne'
  have hne2:u^(1+2*s) ≠ 0 := (rpp hu0 _).ne'
  calc
   l^(-s)*((1 - l*u)^s*(1+u)^s / u^(1+2*s))
    = (l*l^s / l^(1+2*s))*((1 - l*u)^s*(1+u)^s / u^(1+2*s)) := by rw [h18]
   _ = l*((1 - l*u)^s*(l^s*(1+u)^s) / (l^(1+2*s)*u^(1+2*s))) := by
     field_simp [hne1,hne2]
 have h14:IntegrableOn (fun u:Q => (2:Q) / u^(1+2*s)) (Ioi ε) V := by
  have h1 := (integrableOn_Ioi_rpow_of_lt (by linarith:-(1+2*s) < -1) hε0).const_mul (2:Q)
  exact h1.congr (aem measurableSet_Ioi fun u hu => by
   dsimp only
   rw [div_eq_mul_inv,rpn (lt_trans hε0 (mem_Ioi.mp hu)).le])
 have h16:IntegrableOn (fun u:Q => (max 0 (1 - u))^s*(1+l*u)^s / u^(1+2*s)) (Ioi ε) V := by
  have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith:-(1+2*s) < -1) hε0).const_mul ((1+l)^s)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0 < u := lt_trans hε0 hu
  rw [nnn (by positivity),div_eq_mul_inv,← rpn hu0.le]
  refine mul_le_mul_of_nonneg_right ?_ (rp0 hu0.le _)
  by_cases h1:u ≤ 1
  ·
   rw [max_eq_right (by linarith)]
   calc
    (1 - u)^s*(1+l*u)^s ≤ 1*(1+l)^s :=
      mul_le_mul (rpow_le_one (by linarith) (by linarith) hs0.le)
       (rpow_le_rpow (by positivity) (by nlinarith) hs0.le) (rp0 (by positivity) _) zero_le_one
    _ = _ := one_mul _
  · rw [max_eq_left (by linarith),zero_rpow hs0.ne',zero_mul]; positivity
 have h17:IntegrableOn (fun u:Q => (max 0 (1 - l*u))^s*(1+u)^s / u^(1+2*s)) (Ioi ε) V := by
  have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith:-(1+2*s) < -1) hε0).const_mul ((1+l⁻¹)^s)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0 < u := lt_trans hε0 hu
  rw [nnn (by positivity),div_eq_mul_inv,← rpn hu0.le]
  refine mul_le_mul_of_nonneg_right ?_ (rp0 hu0.le _)
  by_cases h1:l*u ≤ 1
  ·
   rw [max_eq_right (by linarith)]
   have h19:u ≤ l⁻¹ := by
    calc
     u = l⁻¹*(l*u) := by field_simp [hl0.ne']
     _ ≤ l⁻¹*1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hl0.le)
     _ = l⁻¹ := mul_one _
   calc
    (1 - l*u)^s*(1+u)^s ≤ 1*(1+l⁻¹)^s :=
      mul_le_mul (rpow_le_one (by linarith) (by nlinarith) hs0.le)
       (rpow_le_rpow (by positivity) (by linarith) hs0.le) (rp0 (by positivity) _) zero_le_one
    _ = _ := one_mul _
  · rw [max_eq_left (by linarith),zero_rpow hs0.ne',zero_mul]; positivity
 have h11:∀ u ∈ Ioi ε,q81 s l u =
   (2:Q) / u^(1+2*s) -
    (max 0 (1 - u))^s*(1+l*u)^s / u^(1+2*s) -
    (max 0 (1 - l*u))^s*(1+u)^s / u^(1+2*s) := fun u _ => by
  dsimp [q81]; ring
 have h15:IntegrableOn (fun u:Q => (2:Q) / u^(1+2*s) -
    (max 0 (1 - u))^s*(1+l*u)^s / u^(1+2*s)) (Ioi ε) V :=
  h14.sub h16
 rw [sIc measurableSet_Ioi h11,
  integral_sub h15 h17,
  integral_sub h14 h16,
  mul_sub,mul_sub,h0,h1,h2]
 unfold q79; ring
private lemma q84 {s lo hi ε μ:Q}
  (hs0:0 < s) (hs1:s < 1) (hlo:0 < lo) (hhi:1 ≤ hi)
  (hε0:0 < ε) (hε_small:ε*(2*hi+2) ≤ 1 / 2) (hμ:μ ∈ Icc lo hi) :
  let Cs := s*(|s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2)))
  let C1 := |s| * max ((1 / 2:Q)^(s - 1)) ((3 / 2:Q)^(s - 1))
  let C2 := |s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2))
  let B := lo^(-s - 1)*(2*Cs*(hi^2+1)+s^2*hi +
   s*hi*(2*C1*hi+C2*(hi+1)))
  ‖μ^(-s - 1)*(ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1) -
   s*ε^(1 - 2*s) *
    ∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1))‖ ≤
   B*ε^(2 - 2*s) := by
 intro Cs C1 C2 B
 have hμ0:0 < μ := lt_of_lt_of_le hlo hμ.1
 have hμhi:μ ≤ hi := hμ.2
 have hμε_half:μ*ε ≤ 1 / 2 := by nlinarith
 have hε_half:ε ≤ 1 / 2 := by nlinarith
 have hta : |(1 - μ*ε)^s*(1+ε)^s - 1 - s*(1 - μ)*ε| ≤
   (2*Cs*(hi^2+1)+s^2*hi)*ε^2 := by
  have hb1 : |(1+(-(μ*ε)))^s - 1 - s*(-(μ*ε))| ≤ Cs*(-(μ*ε))^2 :=
   q77 hs0 hs1 (x := -(μ*ε)) (by rw [abs_neg,aP (mul_pos hμ0 hε0)]; exact hμε_half)
  have hb2 : |(1+ε)^s - 1 - s*ε| ≤ Cs*ε^2 :=
   q77 hs0 hs1 (x := ε) (by rw [aP hε0]; exact hε_half)
  set d1 := (1 - μ*ε)^s - (1 - s*μ*ε)
  set d2 := (1+ε)^s - (1+s*ε)
  have h1 : |d1| ≤ Cs*(μ*ε)^2 := by
   have he:d1 = (1+(-(μ*ε)))^s - 1 - s*(-(μ*ε)) := by dsimp [d1]; ring_nf
   rw [he]; simpa using hb1
  have h2 : |d2| ≤ Cs*ε^2 := by
   have he:d2 = (1+ε)^s - 1 - s*ε := by dsimp [d2]; ring
   rw [he]; exact hb2
  have h1e : |(1+ε)^s| ≤ 2 := by
   rw [aN (rp0 (by positivity) _)]
   exact le_trans (rpow_le_rpow (by positivity) (by linarith:1+ε ≤ 2) hs0.le)
    (Real.rpow_le_self_of_one_le (by norm_num) hs1.le)
  have h1sμ : |1 - s*μ*ε| ≤ 1 := by
   have hpos:0 < s*μ*ε := mul_pos (mul_pos hs0 hμ0) hε0
   rw [aN (by nlinarith [hs1,hμε_half])]; linarith
  have hid:(1 - μ*ε)^s*(1+ε)^s - 1 - s*(1 - μ)*ε =
    d1*(1+ε)^s+(1 - s*μ*ε)*d2 - s^2*μ*ε^2 := by dsimp [d1,d2]; ring
  rw [hid]
  have htri := abs_sub (d1*(1+ε)^s+(1 - s*μ*ε)*d2) (s^2*μ*ε^2)
  have h19 := abs_add_le (d1*(1+ε)^s) ((1 - s*μ*ε)*d2)
  rw [aN (by positivity:0 ≤ s^2*μ*ε^2)] at htri
  rw [abs_mul,abs_mul] at h19
  have hCs0:0 ≤ Cs := by dsimp [Cs]; positivity
  have ha1 : |d1| * |(1+ε)^s| ≤ 2*Cs*hi^2*ε^2 := by
   have hμsq:μ^2 ≤ hi^2 := pow_le_pow_left₀ hμ0.le hμhi 2
   calc
    |d1| * |(1+ε)^s| ≤ (Cs*(μ*ε)^2)*2 :=
      mul_le_mul h1 h1e (abs_nonneg _) (by positivity)
    _ = 2*Cs*μ^2*ε^2 := by ring
    _ ≤ 2*Cs*hi^2*ε^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμsq (by positivity)) (sq_nonneg ε)
  have ha2 : |1 - s*μ*ε| * |d2| ≤ 2*Cs*ε^2 := by
   calc
    |1 - s*μ*ε| * |d2| ≤ 1*(Cs*ε^2) :=
      mul_le_mul h1sμ h2 (abs_nonneg _) zero_le_one
    _ = Cs*ε^2 := one_mul _
    _ ≤ 2*Cs*ε^2 := by linarith [mul_nonneg hCs0 (sq_nonneg ε)]
  have ha3:s^2*μ*ε^2 ≤ s^2*hi*ε^2 :=
   mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμhi (sq_nonneg s)) (sq_nonneg ε)
  linarith
 have htb : |(∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) - (1 - μ)| ≤
   hi*(2*C1*hi+C2*(hi+1))*ε := by
  have h11:∫ _ in μ..1,(1:Q) = 1 - μ := by simp
  have h13:IntervalIntegrable (fun t:Q => (1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) V μ 1 := by
   have hc:ContinuousOn (fun t:Q => (1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) (Set.uIcc μ 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const (by fun_prop:ContinuousOn (fun t:Q => 1 - t*ε) _) (fun _ _ => Or.inr hs0.le)
    ·
     refine ContinuousOn.rpow_const (by fun_prop:ContinuousOn (fun t:Q => 1+(1+μ - t)*ε) _)
      (fun t ht => Or.inl ?_)
     have h17:t ≤ hi := by
      rcases le_total μ 1 with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.2]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.2]
     have h18:0 ≤ t := by
      rcases le_total μ 1 with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
     nlinarith
   exact hc.intervalIntegrable
  rw [← h11,← intervalIntegral.integral_sub h13 intervalIntegrable_const]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := μ) (b := 1)
   (f := fun t => (1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1) - 1)
   (C := (2*C1*hi+C2*(hi+1))*ε)
   (fun t ht => by
    have h18:0 < t := by
     rcases le_total μ 1 with h | h
     · rw [Set.uIoc_of_le h] at ht; linarith [ht.1]
     · rw [Set.uIoc_of_ge h] at ht; linarith [ht.1]
    have h17:t ≤ hi := by
     rcases le_total μ 1 with h | h
     · rw [Set.uIoc_of_le h] at ht; linarith [ht.2]
     · rw [Set.uIoc_of_ge h] at ht; linarith [ht.2]
    have hα1 : |-(t*ε)| ≤ 1 / 2 := by rw [abs_neg,aP (mul_pos h18 hε0)]; nlinarith
    have hα2 : |(1+μ - t)*ε| ≤ 1 / 2 := by
     rw [abs_mul,aP hε0]
     have hab : |1+μ - t| ≤ hi+1 := by rw [abs_le]; constructor <;> linarith
     nlinarith
    have hb1 := q76 s hα1
    have hb2 := q76 (s - 1) hα2
    rw [show (s - 1) - 1 = s - 2 by ring] at hb2
    have h14 : |(1+(1+μ - t)*ε)^(s - 1)| ≤ 2 := by
     have hge:1 / 2 ≤ 1+(1+μ - t)*ε := by linarith [(abs_le.mp hα2).1]
     rw [aN (rp0 (by linarith) _)]
     calc
      (1+(1+μ - t)*ε)^(s - 1)
       ≤ (1 / 2:Q)^(s - 1) := rpnp (by norm_num) hge (by linarith)
      _ = 2^(1 - s) := by rw [one_div,inv_rpow (by norm_num),← rpn (by norm_num)]; congr 1; ring
      _ ≤ 2^(1:Q) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
    have hid:(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1) - 1 =
      ((1 - t*ε)^s - 1)*(1+(1+μ - t)*ε)^(s - 1) +
       ((1+(1+μ - t)*ε)^(s - 1) - 1) := by ring
    rw [nab,hid]
    have htri := abs_add_le (((1 - t*ε)^s - 1)*(1+(1+μ - t)*ε)^(s - 1))
     ((1+(1+μ - t)*ε)^(s - 1) - 1)
    rw [abs_mul] at htri
    have hC1:0 ≤ C1 := by dsimp [C1]; positivity
    have hC2:0 ≤ C2 := by dsimp [C2]; positivity
    have h1' : |(1 - t*ε)^s - 1| ≤ C1*(hi*ε) := by
     have he:(1 - t*ε)^s - 1 = (1+(-(t*ε)))^s - 1 := by ring_nf
     rw [he]
     calc
      |(1+(-(t*ε)))^s - 1| ≤ C1 * |-(t*ε)| := hb1
      _ = C1*(t*ε) := by rw [abs_neg,aP (mul_pos h18 hε0)]
      _ ≤ C1*(hi*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h17 hε0.le) hC1
    have h2' : |(1+(1+μ - t)*ε)^(s - 1) - 1| ≤ C2*((hi+1)*ε) := by
     have hab : |1+μ - t| ≤ hi+1 := by rw [abs_le]; constructor <;> linarith
     calc
      |(1+(1+μ - t)*ε)^(s - 1) - 1| ≤ C2 * |(1+μ - t)*ε| := hb2
      _ = C2*(|1+μ - t| * ε) := by rw [abs_mul,aP hε0]
      _ ≤ C2*((hi+1)*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab hε0.le) hC2
    have h15 : |(1 - t*ε)^s - 1| * |(1+(1+μ - t)*ε)^(s - 1)| ≤ 2*C1*hi*ε := by
     calc
      |(1 - t*ε)^s - 1| * |(1+(1+μ - t)*ε)^(s - 1)|
       ≤ (C1*(hi*ε))*2 := mul_le_mul h1' h14 (abs_nonneg _) (by positivity)
      _ = 2*C1*hi*ε := by ring
    linarith)
  rw [nab] at hle
  have h1μ : |1 - μ| ≤ hi := by rw [abs_le]; constructor <;> linarith
  calc
   |∫ t in μ..1,((1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1) - 1)|
    ≤ (2*C1*hi+C2*(hi+1))*ε * |1 - μ| := hle
   _ ≤ (2*C1*hi+C2*(hi+1))*ε*hi :=
     mul_le_mul_of_nonneg_left h1μ (by dsimp [C1,C2]; positivity)
   _ = _ := by ring
 rw [nab,abs_mul,aP (rpp hμ0 _)]
 have hμ_le:μ^(-s - 1) ≤ lo^(-s - 1) :=
  rpnp hlo hμ.1 (by linarith)
 have h16:ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1) -
    s*ε^(1 - 2*s)*∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1) =
   ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1 - s*(1 - μ)*ε) -
    s*ε^(1 - 2*s)*((∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) - (1 - μ)) := by
  have hε12:ε^(-2*s)*ε = ε^(1 - 2*s) := by
   conv_lhs => arg 2; rw [← rpow_one ε]
   rw [← rpa hε0]; congr 1; ring
  calc
   _ = ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1) -
     s*(1 - μ)*(ε^(-2*s)*ε)+s*(1 - μ)*ε^(1 - 2*s) -
     s*ε^(1 - 2*s)*∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1) := by
     rw [hε12]; ring
   _ = _ := by ring
 have hε_sq:ε^(-2*s)*ε^2 = ε^(2 - 2*s) := by
  rw [show ε^2 = ε^(2:Q) by norm_cast,← rpa hε0]; congr 1; ring
 have hε_one:ε^(1 - 2*s)*ε = ε^(2 - 2*s) := by
  conv_lhs => arg 2; rw [← rpow_one ε]
  rw [← rpa hε0]; congr 1; ring
 have h12 : |ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1) -
    s*ε^(1 - 2*s)*∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)| ≤
   (2*Cs*(hi^2+1)+s^2*hi+s*hi*(2*C1*hi+C2*(hi+1)))*ε^(2 - 2*s) := by
  rw [h16]
  have htri := abs_sub (ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1 - s*(1 - μ)*ε))
   (s*ε^(1 - 2*s)*((∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) - (1 - μ)))
  rw [abs_mul,abs_mul,aP (rpp hε0 _),
   aP (mul_pos hs0 (rpp hε0 _))] at htri
  have hp1:ε^(-2*s) * |(1 - μ*ε)^s*(1+ε)^s - 1 - s*(1 - μ)*ε| ≤
    (2*Cs*(hi^2+1)+s^2*hi)*ε^(2 - 2*s) := by
   calc
    ε^(-2*s) * |(1 - μ*ε)^s*(1+ε)^s - 1 - s*(1 - μ)*ε|
     ≤ ε^(-2*s)*((2*Cs*(hi^2+1)+s^2*hi)*ε^2) :=
      mul_le_mul_of_nonneg_left hta (rp0 hε0.le _)
    _ = (2*Cs*(hi^2+1)+s^2*hi)*(ε^(-2*s)*ε^2) := by ring
    _ = _ := by rw [hε_sq]
  have hp2:s*ε^(1 - 2*s) * |(∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) - (1 - μ)| ≤
    s*hi*(2*C1*hi+C2*(hi+1))*ε^(2 - 2*s) := by
   calc
    s*ε^(1 - 2*s) * |(∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)) - (1 - μ)|
     ≤ s*ε^(1 - 2*s)*(hi*(2*C1*hi+C2*(hi+1))*ε) :=
      mul_le_mul_of_nonneg_left htb (by positivity)
    _ = s*hi*(2*C1*hi+C2*(hi+1))*(ε^(1 - 2*s)*ε) := by ring
    _ = _ := by rw [hε_one]
  linarith
 calc
  μ^(-s - 1) * |ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1) -
     s*ε^(1 - 2*s)*∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)|
   ≤ lo^(-s - 1)*((2*Cs*(hi^2+1)+s^2*hi +
     s*hi*(2*C1*hi+C2*(hi+1)))*ε^(2 - 2*s)) :=
    mul_le_mul hμ_le h12 (abs_nonneg _) (rp0 hlo.le _)
  _ = B*ε^(2 - 2*s) := by dsimp [B]; ring
lemma q85 {s a:Q} (hs0:0 < s) (hs1:s < 1) (ha:a ∈ Ioo (-1:Q) 1) :
  ∫ t in Ioi (0:Q),
    ((1 - a^2)^s - ((max 0 (1 - (a+t)^2))^s+(max 0 (1 - (a - t)^2))^s) / 2) /
     t^(1+2*s) =
   Real.pi / (2*sin (Real.pi*s)) := by
 have h1ma:0 < 1 - a := by linarith [ha.2]
 have h1pa:0 < 1+a := by linarith [ha.1]
 have h1a2:0 < 1 - a^2 := by nlinarith [ha.1,ha.2]
 set lam := (1 - a) / (1+a)
 have hlam:0 < lam := div_pos h1ma h1pa
 have hred:∫ t in Ioi (0:Q),
    ((1 - a^2)^s - ((max 0 (1 - (a+t)^2))^s+(max 0 (1 - (a - t)^2))^s) / 2) /
     t^(1+2*s) =
   (1 / 2:Q)*(lam^(-s)*∫ u in Ioi (0:Q),q81 s lam u) := by
  have himg:(fun u:Q => (1 - a)*u) '' Ioi (0:Q) = Ioi (0:Q) := by
   ext t; constructor
   · rintro ⟨u,hu,rfl⟩; exact mul_pos h1ma hu
   · intro ht; exact ⟨t / (1 - a),div_pos ht h1ma,mul_div_cancel₀ t h1ma.ne'⟩
  have h17:∀ u ∈ Ioi (0:Q),HasDerivWithinAt (fun x:Q => (1 - a)*x) (1 - a) (Ioi 0) u :=
   fun u _ => by simpa using ((hasDerivAt_id u).const_mul (1 - a)).hasDerivWithinAt
  have hinj:InjOn (fun x:Q => (1 - a)*x) (Ioi (0:Q)) :=
   fun _ _ _ _ h => mul_left_cancel₀ h1ma.ne' h
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h17 hinj,
   ← mul_assoc,← icm]
  refine sIc measurableSet_Ioi fun u hu => ?_
  have hu0:0 < u := hu
  have h21:1 - (a+(1 - a)*u)^2 = (1 - a^2)*((1 - u)*(1+lam*u)) := by
   dsimp [lam]; field_simp [h1pa.ne']; ring
  have h22:1 - (a - (1 - a)*u)^2 = (1 - a^2)*((1 - lam*u)*(1+u)) := by
   dsimp [lam]; field_simp [h1pa.ne']; ring
  have h24:max 0 (1 - (a+(1 - a)*u)^2) = (1 - a^2)*(max 0 (1 - u)*(1+lam*u)) := by
   rw [h21,max_mul_of_nonneg (0:Q) (1 - u) (by positivity:0 ≤ 1+lam*u),zero_mul,
    mul_max_of_nonneg (0:Q) _ h1a2.le,mul_zero]
  have h25:max 0 (1 - (a - (1 - a)*u)^2) = (1 - a^2)*(max 0 (1 - lam*u)*(1+u)) := by
   rw [h22,max_mul_of_nonneg (0:Q) (1 - lam*u) (by positivity:0 ≤ 1+u),zero_mul,
    mul_max_of_nonneg (0:Q) _ h1a2.le,mul_zero]
  have h23:(1 - a)*(1 - a^2)^s / (1 - a)^(1+2*s) = lam^(-s) := by
   have h1a:1 - a^2 = (1 - a)*(1+a) := by ring
   rw [h1a,mul_rpow h1ma.le h1pa.le,
    show (1 - a)^(1+2*s) = (1 - a)*(1 - a)^(2*s) by
     conv_rhs => arg 1; rw [← rpow_one (1 - a)]
     rw [← rpa h1ma],
    rpn (div_nonneg h1ma.le h1pa.le),mdr h1ma.le h1pa.le]
   have hne1:(1 - a)^(2*s) ≠ 0 := (rpp h1ma _).ne'
   have hne2:(1+a)^s ≠ 0 := (rpp h1pa _).ne'
   have hne3:(1 - a)^s ≠ 0 := (rpp h1ma _).ne'
   have h15:(1 - a)^s / (1 - a)^(2*s) = ((1 - a)^s)⁻¹ := by
    rw [← rpow_sub h1ma,show s - 2*s = -s by ring,rpn h1ma.le]
   calc
    (1 - a)*((1 - a)^s*(1+a)^s) / ((1 - a)*(1 - a)^(2*s))
     = ((1 - a)^s / (1 - a)^(2*s))*(1+a)^s := by field_simp [h1ma.ne',hne1]
    _ = ((1 - a)^s)⁻¹*(1+a)^s := by rw [h15]
    _ = ((1 - a)^s / (1+a)^s)⁻¹ := by field_simp [hne2,hne3]
  rw [smul_eq_mul,aP h1ma,h24,h25,
   mul_rpow h1a2.le (mul_nonneg (le_max_left _ _) (by positivity)),
   mul_rpow (le_max_left _ _) (by positivity),
   mul_rpow h1a2.le (mul_nonneg (le_max_left _ _) (by positivity)),
   mul_rpow (le_max_left _ _) (by positivity),
   mul_rpow h1ma.le hu0.le]
  dsimp only [q81]
  have hne1:(1 - a)^(1+2*s) ≠ 0 := (rpp h1ma _).ne'
  have hne2:u^(1+2*s) ≠ 0 := (rpp hu0 _).ne'
  calc
   (1 - a)*(((1 - a^2)^s -
      ((1 - a^2)^s*((max 0 (1 - u))^s*(1+lam*u)^s) +
       (1 - a^2)^s*((max 0 (1 - lam*u))^s*(1+u)^s)) / 2) /
     ((1 - a)^(1+2*s)*u^(1+2*s)))
    = 1 / 2*((1 - a)*(1 - a^2)^s / (1 - a)^(1+2*s)) *
      ((2 - (max 0 (1 - u))^s*(1+lam*u)^s - (max 0 (1 - lam*u))^s*(1+u)^s) /
       u^(1+2*s)) := by field_simp [hne1,hne2]; ring
   _ = _ := by rw [h23]
 rw [hred]
 set lo := min (1:Q) lam
 set hi := max (1:Q) lam
 have hlo:0 < lo := lt_min zero_lt_one hlam
 have hhi:1 ≤ hi := le_max_left _ _
 have h18:Tendsto (fun k:ℕ => q79 s (1 / ((k:Q)+4*hi+4)) lam -
   q79 s (1 / ((k:Q)+4*hi+4)) 1) atTop (𝓝 0) := by
  set Cs := s*(|s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2)))
  set C1 := |s| * max ((1 / 2:Q)^(s - 1)) ((3 / 2:Q)^(s - 1))
  set C2 := |s - 1| * max ((1 / 2:Q)^(s - 2)) ((3 / 2:Q)^(s - 2))
  set B := lo^(-s - 1)*(2*Cs*(hi^2+1)+s^2*hi +
   s*hi*(2*C1*hi+C2*(hi+1)))
  have h14:∀ k:ℕ,
    let ε := 1 / ((k:Q)+4*hi+4)
    |q79 s ε lam - q79 s ε 1| ≤ |lam - 1| * B*ε^(2 - 2*s) := by
   intro k ε
   have hε0:0 < ε := by dsimp [ε]; positivity
   have hε_small:ε*(2*hi+2) ≤ 1 / 2 := by
    dsimp [ε]; rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]; linarith
   have hmvt := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := q79 s ε)
    (f' := fun μ => μ^(-s - 1)*(ε^(-2*s)*((1 - μ*ε)^s*(1+ε)^s - 1) -
     s*ε^(1 - 2*s)*∫ t in μ..1,(1 - t*ε)^s*(1+(1+μ - t)*ε)^(s - 1)))
    (C := B*ε^(2 - 2*s))
    (fun μ hμ => (q80 hs0 hs1 hε0 (lt_of_lt_of_le hlo hμ.1)
     (by nlinarith) (by nlinarith [hμ.2])).hasDerivWithinAt)
    (fun μ hμ => q84 hs0 hs1 hlo hhi hε0 hε_small hμ)
    ⟨min_le_left _ _,le_max_left _ _⟩
    ⟨min_le_right _ _,le_max_right _ _⟩
   simpa [nab,mul_comm,mul_assoc] using hmvt
  have hε_tendsto:Tendsto (fun k:ℕ => (1 / ((k:Q)+4*hi+4))^(2 - 2*s)) atTop (𝓝 0) := by
   have h13:Tendsto (fun k:ℕ => (1:Q) / ((k:Q)+4*hi+4)) atTop (𝓝 0) := by
    have hinf:Tendsto (fun k:ℕ => (k:Q)+4*hi+4) atTop atTop :=
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hinf
   have h16:Tendsto ((fun x:Q => x^(2 - 2*s)) ∘
     (fun k:ℕ => (1:Q) / ((k:Q)+4*hi+4))) atTop (𝓝 ((0:Q)^(2 - 2*s))) :=
    (continuous_rpow_const (by linarith:0 ≤ 2 - 2*s)).continuousAt.tendsto.comp h13
   rw [zero_rpow (by linarith:2 - 2*s ≠ 0)] at h16
   exact h16
  have h27:Tendsto (fun k:ℕ => |lam - 1| * B*(1 / ((k:Q)+4*hi+4))^(2 - 2*s)) atTop (𝓝 0) := by
   simpa using hε_tendsto.const_mul (|lam - 1| * B)
  exact squeeze_zero_norm (fun k => by simpa [nab] using h14 k) h27
 have hlim:∀ l > (0:Q),l ≤ hi →
   Tendsto (fun k:ℕ => q79 s (1 / ((k:Q)+4*hi+4)) l) atTop
    (𝓝 (l^(-s)*∫ u in Ioi (0:Q),q81 s l u)) := by
  intro l hl0 hlhi
  have hev:(fun k:ℕ => q79 s (1 / ((k:Q)+4*hi+4)) l) =
    fun k:ℕ => l^(-s)*∫ u in Ioi (0:Q),
     (Ioi (1 / ((k:Q)+4*hi+4))).indicator (q81 s l) u := by
   ext k
   set ε := 1 / ((k:Q)+4*hi+4)
   have hε0:0 < ε := by dsimp [ε]; positivity
   have hε1:ε < 1 := by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
   have hlε1:l*ε < 1 := by dsimp [ε]; rw [mul_one_div,div_lt_one (by positivity)]; linarith
   rw [q83 hs0 hs1 hl0 hε0 hε1 hlε1]
   congr 1
   rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hε0.le)]
  rw [hev]
  refine Tendsto.const_mul _ ?_
  have h12 := q82 hs0 hs1 hl0
  refine tendsto_integral_of_dominated_convergence (fun u => ‖q81 s l u‖)
   (fun k => h12.aestronglyMeasurable.indicator measurableSet_Ioi)
   h12.norm
   (fun k => aem measurableSet_Ioi fun u _ => by
    by_cases h:u ∈ Ioi (1 / ((k:Q)+4*hi+4))
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; simp)
   (aem measurableSet_Ioi fun u hu => ?_)
  have hu0:0 < u := hu
  have h20:∀ᶠ k:ℕ in atTop,1 / ((k:Q)+4*hi+4) < u := by
   have hinf:Tendsto (fun k:ℕ => (k:Q)+4*hi+4) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
   exact (tendsto_const_nhds.div_atTop hinf).eventually (gt_mem_nhds hu0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h20] with k hk
  exact (indicator_of_mem hk (q81 s l)).symm
 have h19:lam^(-s)*∫ u in Ioi (0:Q),q81 s lam u =
   (1:Q)^(-s)*∫ u in Ioi (0:Q),q81 s 1 u := by
  have hsub := (hlim lam hlam (le_max_right _ _)).sub (hlim 1 zero_lt_one (le_max_left _ _))
  linarith [tendsto_nhds_unique hsub h18]
 rw [h19,one_rpow,one_mul]
 have h11:∫ u in Ioi (0:Q),q81 s 1 u =
   2*∫ u in Ioi (0:Q),(1 - (max 0 (1 - u^2))^s) / u^(1+2*s) := by
  rw [← icm]
  refine sIc measurableSet_Ioi fun u hu => ?_
  have hu0:0 < u := hu
  dsimp only [q81]
  rw [one_mul]
  have h26:(max 0 (1 - u))^s*(1+u)^s = (max 0 (1 - u^2))^s := by
   rw [← mul_rpow (le_max_left _ _) (by linarith),
    max_mul_of_nonneg (0:Q) (1 - u) (by linarith:0 ≤ 1+u),zero_mul,
    show (1 - u)*(1+u) = 1 - u^2 by ring]
  rw [h26]; ring
 rw [h11,q78 hs0 hs1]
 ring
lemma q86 {n:ℕ} (hn:1 ≤ n):0 < q3 n := by
 unfold q3
 have hG := q5 hn
 have hpi := pi_pos
 positivity
lemma q87 {n:ℕ} {α δ:Q} (hn:1 ≤ n) (hα:-(n:Q) < α) (hδ:0 < δ) :
  IntegrableOn (fun y:W n => ‖y‖^α) (ball 0 δ) V := by
 have himg:(fun w:W n => δ • w) '' unitBall n = ball 0 δ := by
  ext y; constructor
  ·
   rintro ⟨w,hw,rfl⟩
   have hw1:‖w‖ < 1 := by simpa [unitBall,mem_ball] using hw
   show ‖δ • w - 0‖ < δ; rw [sub_zero,norm_smul,nnn hδ.le]; nlinarith
  ·
   intro hy
   have hy1:‖y‖ < δ := by simpa [mem_ball] using hy
   refine ⟨δ⁻¹ • y,?_,smul_inv_smul₀ hδ.ne' y⟩
   show ‖δ⁻¹ • y - 0‖ < 1; rw [sub_zero,norm_smul,nnn (inv_nonneg.mpr hδ.le)]
   exact (inv_mul_lt_iff₀ hδ).mpr (by simpa using hy1)
 have h14:0 < ∫ y in ball (0:W n) δ,‖y‖^α := by
  have h12:∀ w ∈ unitBall n,
    HasFDerivWithinAt (fun z:W n => δ • z) (δ • ContinuousLinearMap.id Q (W n)) (unitBall n) w :=
   fun w _ => ((hasFDerivAt_id w).const_smul δ).hasFDerivWithinAt
  have hinj:InjOn (fun z:W n => δ • z) (unitBall n) :=
   fun _ _ _ _ h => smul_right_injective (W n) hδ.ne' h
  rw [← himg,integral_image_eq_integral_abs_det_fderiv_smul V
   (q54 n) h12 hinj]
  have h11:∀ w ∈ unitBall n,
    |(δ • ContinuousLinearMap.id Q (W n)).det| • ‖δ • w‖^α =
     (δ^((n:Q)+α))*‖w‖^α := by
   intro w _
   have hdet : |(δ • ContinuousLinearMap.id Q (W n)).det| = δ^n := by
    change |LinearMap.det (δ • LinearMap.id)| = δ^n
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,q19,aP (pow_pos hδ _)]
   rw [smul_eq_mul,hdet,norm_smul,nnn hδ.le,
    mul_rpow hδ.le (norm_nonneg w),← rpow_natCast δ n,← mul_assoc,← rpa hδ]
  rw [sIc (q54 n) h11,
   icm,q22 hn (fun r => r^α)]
  have h13:∫ r in Ioo (0:Q) 1,r^(n - 1)*r^α = ((n:Q)+α)⁻¹ := by
   have hcongr':∀ r ∈ Ioo (0:Q) 1,r^(n - 1)*r^α = r^((n:Q) - 1+α) := by
    intro r hr
    rw [← rpow_natCast r (n - 1),Nat.cast_sub hn,← rpa hr.1]; simp
   rw [sIc mIoo hcongr',
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith:(-1:Q) < (n:Q) - 1+α)),
    zero_rpow (by linarith:(n:Q) - 1+α+1 ≠ 0),one_rpow,sub_zero,
    show (n:Q) - 1+α+1 = (n:Q)+α by ring,one_div]
  rw [h13]
  exact mul_pos (rpp hδ _) (mul_pos (q86 hn) (inv_pos.mpr (by linarith)))
 exact q55 h14.ne'
lemma q88 {n:ℕ} {α δ:Q} (hn:1 ≤ n) (hα:α < -(n:Q)) (hδ:0 < δ) :
  IntegrableOn (fun y:W n => ‖y‖^α) (ball 0 δ)ᶜ V := by
 have h16:0 < ∫ y in {y:W n | δ < ‖y‖},‖y‖^α := by
  have himg:(fun w:W n => δ • w) '' {w:W n | 1 < ‖w‖} = {y:W n | δ < ‖y‖} := by
   ext y; constructor
   ·
    rintro ⟨w,hw,rfl⟩
    show δ < ‖δ • w‖; rw [norm_smul,nnn hδ.le]; nlinarith [Set.mem_ofPred.mp hw]
   ·
    intro hy
    refine ⟨δ⁻¹ • y,?_,smul_inv_smul₀ hδ.ne' y⟩
    show 1 < ‖δ⁻¹ • y‖; rw [norm_smul,nnn (inv_nonneg.mpr hδ.le)]
    exact (one_lt_inv_mul₀ hδ).mpr (Set.mem_ofPred.mp hy)
  have h13:∀ w ∈ {w:W n | 1 < ‖w‖},
    HasFDerivWithinAt (fun z:W n => δ • z) (δ • ContinuousLinearMap.id Q (W n))
     {w:W n | 1 < ‖w‖} w :=
   fun w _ => ((hasFDerivAt_id w).const_smul δ).hasFDerivWithinAt
  have hinj:InjOn (fun z:W n => δ • z) {w:W n | 1 < ‖w‖} :=
   fun _ _ _ _ h => smul_right_injective (W n) hδ.ne' h
  rw [← himg,integral_image_eq_integral_abs_det_fderiv_smul V
   (measurableSet_lt measurable_const measurable_norm) h13 hinj]
  have h12:∀ w ∈ {w:W n | 1 < ‖w‖},
    |(δ • ContinuousLinearMap.id Q (W n)).det| • ‖δ • w‖^α =
     (δ^((n:Q)+α))*‖w‖^α := by
   intro w _
   have hdet : |(δ • ContinuousLinearMap.id Q (W n)).det| = δ^n := by
    change |LinearMap.det (δ • LinearMap.id)| = δ^n
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,q19,aP (pow_pos hδ _)]
   rw [smul_eq_mul,hdet,norm_smul,nnn hδ.le,
    mul_rpow hδ.le (norm_nonneg w),← rpow_natCast δ n,← mul_assoc,← rpa hδ]
  rw [sIc (measurableSet_lt measurable_const measurable_norm) h12,
   icm,q23 hn (fun r => r^α)]
  have h15:∫ r in Ioi (1:Q),r^(n - 1)*r^α = (-((n:Q)+α))⁻¹ := by
   have hcongr':∀ r ∈ Ioi (1:Q),r^(n - 1)*r^α = r^((n:Q) - 1+α) := by
    intro r hr
    have hr0:0 < r := lt_trans zero_lt_one (mem_Ioi.mp hr)
    rw [← rpow_natCast r (n - 1),Nat.cast_sub hn,← rpa hr0]
    congr 1; simp
   rw [sIc measurableSet_Ioi hcongr',
    integral_Ioi_rpow_of_lt (a := (n:Q) - 1+α) (c := (1:Q)) (by linarith) zero_lt_one,
    one_rpow,show (n:Q) - 1+α+1 = (n:Q)+α by ring]
   field_simp [(by linarith:(n:Q)+α ≠ 0)]
  rw [h15]
  exact mul_pos (rpp hδ _) (mul_pos (q86 hn) (inv_pos.mpr (by linarith)))
 have h11:({y:W n | δ < ‖y‖}:Set (W n)) =ᵐ[V] (ball (0:W n) δ)ᶜ := by
  have:Nontrivial (W n) :=
   ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
  refine ae_eq_set.mpr ⟨?_,?_⟩
  ·
   exact measure_mono_null (t := ∅) (fun y ⟨hy1,hy2⟩ => by
    have h17:y ∈ ball (0:W n) δ := by_contra fun h => hy2 h
    have h18:‖y‖ < δ := by simpa [mem_ball] using h17
    exact (not_lt.mpr h18.le) (Set.mem_ofPred.mp hy1)) measure_empty
  ·
   have hsub:(ball (0:W n) δ)ᶜ \ {y:W n | δ < ‖y‖} ⊆ sphere (0:W n) δ := by
    intro y ⟨hy1,hy2⟩
    simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] at hy1
    simp only [Set.mem_ofPred_eq,not_lt] at hy2
    show dist y 0 = δ; rw [dist_zero_right]; linarith
   exact measure_mono_null hsub (Measure.addHaar_sphere V 0 δ)
 have h14:IntegrableOn (fun y:W n => ‖y‖^α) {y:W n | δ < ‖y‖} V :=
  q55 h16.ne'
 exact h14.congr_set_ae h11.symm
lemma q89 {n:ℕ} (hn:1 ≤ n) {f:W n -> Q} (hf:Integrable f V) :
  ∫ y:W n,f y =
   ∫ dir:sphere (0:W n) 1,
    (∫ t in Ioi (0:Q),t^(n - 1)*f (t • (dir:W n))) ∂V.toSphere := by
 have:Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
 have:Nontrivial (W n) := by
  refine ⟨⟨0,EuclideanSpace.single ⟨0,by omega⟩ (1:Q),?_⟩⟩
  intro h; have h0 := congr_arg (fun v:W n => v ⟨0,by omega⟩) h; simp at h0
 have h12:({(0:W n)}ᶜ:Set (W n)) =ᵐ[V] univ := by
  rw [ae_eq_set]
  refine ⟨by simp,?_⟩
  have hsub:(univ:Set (W n)) \ {(0:W n)}ᶜ ⊆ {(0:W n)} := by
   intro x hx; by_contra h0; exact hx.2 h0
  exact measure_mono_null hsub (measure_singleton 0)
 have h1:∫ y:W n,f y =
   ∫ y:({(0:W n)}ᶜ:Set (W n)),f (y:W n)
    ∂(Measure.comap Subtype.val V) := by
  rw [integral_subtype_comap (measurableSet_singleton (0:W n)).compl f,
   setIntegral_congr_set h12,setIntegral_univ]
 rw [h1]
 have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (V:Measure (W n))
 let e := (homeomorphUnitSphereProd (W n)).toMeasurableEquiv
 have h15:MeasurePreserving e (Measure.comap Subtype.val V)
   (V.toSphere.prod (Measure.volumeIoiPow (Module.finrank Q (W n) - 1))) := hmp
 let g:sphere (0:W n) 1 × Ioi (0:Q) -> Q := fun p => f ((p.2:Q) • (p.1:W n))
 have h11:(fun y:({(0:W n)}ᶜ:Set (W n)) => f (y:W n)) = fun y => g (e y) := by
  ext y
  change f (y:W n) = f ((homeomorphUnitSphereProd (W n) y).2.1 • (homeomorphUnitSphereProd (W n) y).1.1)
  have hy0:‖(y:W n)‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
  simp [homeomorphUnitSphereProd,smul_smul,hy0]
 have h13:Integrable (fun y:({(0:W n)}ᶜ:Set (W n)) => f (y:W n))
   (Measure.comap Subtype.val V) :=
  (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:W n)).compl).mp
   hf.integrableOn
 have h14:Integrable g (V.toSphere.prod (Measure.volumeIoiPow (Module.finrank Q (W n) - 1))) := by
  rw [← h15.integrable_comp_emb e.measurableEmbedding]
  simpa [Function.comp_def,← h11] using h13
 rw [h11,h15.integral_comp' (g := g),integral_prod g h14]
 simp only [q19]
 refine integral_congr_ae (Eventually.of_forall fun dir => ?_)
 dsimp only [g]
 rw [Measure.volumeIoiPow,
  integral_withDensity_eq_integral_toReal_smul (by fun_prop)
   (Eventually.of_forall fun r => ENNReal.ofReal_lt_top)]
 have h16:∫ t:Ioi (0:Q),
    (ENNReal.ofReal ((t:Q)^(n - 1))).toReal • f ((t:Q) • (dir:W n))
    ∂(Measure.comap Subtype.val V) =
   ∫ t in Ioi (0:Q),(ENNReal.ofReal (t^(n - 1))).toReal • f (t • (dir:W n)) :=
  integral_subtype_comap measurableSet_Ioi
   (fun t:Q => (ENNReal.ofReal (t^(n - 1))).toReal • f (t • (dir:W n)))
 rw [h16]
 refine sIc measurableSet_Ioi fun t ht => ?_
 rw [smul_eq_mul,ENNReal.toReal_ofReal (pow_nonneg (mem_Ioi.mp ht).le _)]
def psi {n:ℕ} (s ρ:Q) (z:W n):Q :=
 (max 0 (ρ^2 - ‖z‖^2))^s
lemma q90 {n:ℕ} {s ρ:Q} {z:W n} (hz:‖z‖ < ρ) :
  psi s ρ z = (ρ^2 - ‖z‖^2)^s := by
 dsimp [psi]; rw [max_eq_right (by nlinarith [norm_nonneg z])]
lemma q91 {n:ℕ} {s ρ:Q} (hs0:0 < s) (hρ:0 < ρ) {z:W n} (hz:ρ ≤ ‖z‖) :
  psi s ρ z = 0 := by
 dsimp [psi]; rw [max_eq_left (by nlinarith),zero_rpow hs0.ne']
lemma q92 {n:ℕ} (s ρ:Q) (z:W n):0 ≤ psi s ρ z :=
 rp0 (le_max_left _ _) _
lemma q93 {n:ℕ} {s ρ:Q} (hs0:0 < s) (hs1:s < 1) (hρ:0 < ρ)
  {x y:W n} (hx:‖x‖ < ρ) (hy:‖y‖ ≤ (ρ - ‖x‖) / 2) :
  |psi s ρ x - (psi s ρ (x+y)+psi s ρ (x - y)) / 2| ≤
   ((2*s*(1 - s)*(ρ / 2)^(s - 2)*ρ^2+s*(ρ / 2)^(s - 1)*ρ) *
    (ρ - ‖x‖)^(s - 2))*‖y‖^2 := by
 set d := ρ - ‖x‖
 have hd:0 < d := by dsimp [d]; linarith
 have h17:∀ t ∈ Icc (-1:Q) 1,d*ρ / 2 ≤ ρ^2 - ‖x+t • y‖^2 := by
  intro t ht
  have hnt:‖x+t • y‖ ≤ ρ - d / 2 := by
   calc
    ‖x+t • y‖ ≤ ‖x‖+‖t • y‖ := norm_add_le x (t • y)
    _ = ‖x‖ + |t| * ‖y‖ := by rw [norm_smul,nab]
    _ ≤ ‖x‖+1*(d / 2) := by
      have hab : |t| ≤ 1 := abs_le.mpr ht
      nlinarith [norm_nonneg y]
    _ = ρ - d / 2 := by dsimp [d]; ring
  have hge0:0 ≤ ρ - d / 2 := by dsimp [d]; linarith [norm_nonneg x]
  have hsq:‖x+t • y‖^2 ≤ (ρ - d / 2)^2 :=
   pow_le_pow_left₀ (norm_nonneg _) hnt 2
  nlinarith [sq_nonneg d,norm_nonneg x]
 let q:Q -> Q := fun t => ρ^2 - ‖x‖^2 - 2*@inner Q _ _ x y*t - ‖y‖^2*t^2
 let q':Q -> Q := fun t => -2*@inner Q _ _ x y - 2*‖y‖^2*t
 let h:Q -> Q := fun t => (q t)^s
 let h':Q -> Q := fun t => s*(q t)^(s - 1)*q' t
 let h'':Q -> Q := fun t =>
  s*(s - 1)*(q t)^(s - 2)*(q' t)^2+s*(q t)^(s - 1)*(-2*‖y‖^2)
 have h16:∀ t:Q,q t = ρ^2 - ‖x+t • y‖^2 := by
  intro t
  rw [norm_add_sq_real,norm_smul,nab,mul_pow,sq_abs,real_inner_smul_right]
  dsimp [q]; ring
 have h0:h 0 = psi s ρ x := by
  dsimp [h]; rw [h16 0,zero_smul,add_zero,q90 hx]
 have h1:h 1 = psi s ρ (x+y) := by
  dsimp [h]; rw [h16 1,one_smul,q90]
  have := h17 1 ⟨by norm_num,le_rfl⟩
  rw [one_smul] at this; nlinarith [norm_nonneg (x+y)]
 have hm1:h (-1) = psi s ρ (x - y) := by
  dsimp [h]; rw [h16 (-1),neg_one_smul,← sub_eq_add_neg,q90]
  have := h17 (-1) ⟨le_rfl,by norm_num⟩
  rw [neg_one_smul,← sub_eq_add_neg] at this; nlinarith [norm_nonneg (x - y)]
 rw [← h0,← h1,← hm1]
 have h13:∀ t:Q,HasDerivAt q (q' t) t := fun t => by
  have h1 := ((hasDerivAt_const t (ρ^2 - ‖x‖^2)).sub ((hasDerivAt_id t).const_mul (2*@inner Q _ _ x y))).sub
   ((hasDerivAt_pow 2 t).const_mul (‖y‖^2))
  exact h1.congr_deriv (by dsimp [q']; simp; ring)
 have hder_q':∀ t:Q,HasDerivAt q' (-2*‖y‖^2) t := fun t => by
  have h1 := (hasDerivAt_const t (-2*@inner Q _ _ x y)).sub ((hasDerivAt_id t).const_mul (2*‖y‖^2))
  exact h1.congr_deriv (by ring)
 have h12:∀ t ∈ Icc (-1:Q) 1,HasDerivAt h (h' t) t := fun t ht => by
  have hqp:0 < q t := by rw [h16]; linarith [h17 t ht,mul_pos hd hρ]
  exact ((h13 t).rpow_const (p := s) (Or.inl hqp.ne')).congr_deriv (by dsimp [h']; ring)
 have hder_h':∀ t ∈ Icc (-1:Q) 1,HasDerivAt h' (h'' t) t := fun t ht => by
  have hqp:0 < q t := by rw [h16]; linarith [h17 t ht,mul_pos hd hρ]
  have ha := ((h13 t).rpow_const (p := s - 1) (Or.inl hqp.ne')).const_mul s
  have hb := ha.mul (hder_q' t)
  exact hb.congr_deriv (by dsimp [h'']; ring)
 have hc'':ContinuousOn h'' (Icc (-1:Q) 1) := by
  have hcq:Continuous q := by dsimp [q]; fun_prop
  have hcq':Continuous q' := by dsimp [q']; fun_prop
  refine ContinuousOn.add ?_ ?_
  ·
   refine ((continuousOn_const.mul (hcq.continuousOn.rpow_const (fun t ht => Or.inl (by
    rw [h16]; linarith [h17 t ht,mul_pos hd hρ])))).mul (hcq'.continuousOn.pow 2))
  ·
   exact (continuousOn_const.mul (hcq.continuousOn.rpow_const (fun t ht => Or.inl (by
    rw [h16]; linarith [h17 t ht,mul_pos hd hρ])))).mul continuousOn_const
 have hM:∀ t ∈ Icc (-1:Q) 1,|h'' t| ≤
   2*((2*s*(1 - s)*(ρ / 2)^(s - 2)*ρ^2+s*(ρ / 2)^(s - 1)*ρ)*d^(s - 2))*‖y‖^2 := by
  intro t ht
  have hqp:d*ρ / 2 ≤ q t := by rw [h16]; exact h17 t ht
  have h18:0 < q t := lt_of_lt_of_le (by positivity) hqp
  have hq'le : |q' t| ≤ 2*ρ*‖y‖ := by
   have hcs : |@inner Q _ _ x y| ≤ ‖x‖*‖y‖ := abs_real_inner_le_norm x y
   have hab : |t| ≤ 1 := abs_le.mpr ht
   dsimp only [q']
   have h1 := abs_sub (-2*@inner Q _ _ x y) (2*‖y‖^2*t)
   rw [abs_mul,abs_neg,aP (by norm_num:(0:Q) < 2),abs_mul,abs_mul,
    aP (by norm_num:(0:Q) < 2),aN (sq_nonneg ‖y‖)] at h1
   have h2:‖x‖+‖y‖ ≤ ρ := by linarith [norm_nonneg x]
   nlinarith [norm_nonneg y,norm_nonneg x]
  have h15:(q t)^(s - 2) ≤ (ρ / 2)^(s - 2)*d^(s - 2) := by
   rw [← mul_rpow (by positivity) hd.le,show ρ / 2*d = d*ρ / 2 by ring]
   exact rpnp (by positivity) hqp (by linarith)
  have h14:(q t)^(s - 1) ≤ (ρ / 2)^(s - 1)*ρ*d^(s - 2) := by
   have h1:(q t)^(s - 1) ≤ (ρ / 2)^(s - 1)*d^(s - 1) := by
    rw [← mul_rpow (by positivity) hd.le,show ρ / 2*d = d*ρ / 2 by ring]
    exact rpnp (by positivity) hqp (by linarith)
   have h11:d^(s - 1) = d*d^(s - 2) := by
    conv_rhs => arg 1; rw [← rpow_one d]
    rw [← rpa hd]; congr 1; ring
   rw [h11] at h1
   have hdρ:d ≤ ρ := by dsimp [d]; linarith [norm_nonneg x]
   calc
    (q t)^(s - 1) ≤ (ρ / 2)^(s - 1)*(d*d^(s - 2)) := h1
    _ ≤ (ρ / 2)^(s - 1)*(ρ*d^(s - 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdρ (rp0 hd.le _))
       (rp0 (by positivity) _)
    _ = _ := by ring
  dsimp only [h'']
  have htri := abs_add_le (s*(s - 1)*(q t)^(s - 2)*(q' t)^2)
   (s*(q t)^(s - 1)*(-2*‖y‖^2))
  rw [abs_mul,abs_mul,abs_mul,aP hs0,abs_of_neg (by linarith:s - 1 < 0),
   aN (rp0 h18.le _),aN (sq_nonneg (q' t)),
   abs_mul,abs_mul,aP hs0,aN (rp0 h18.le _),
   abs_mul,abs_neg,aP (by norm_num:(0:Q) < 2),aN (sq_nonneg ‖y‖)] at htri
  have hq'sq:(q' t)^2 ≤ 4*ρ^2*‖y‖^2 := by
   have := pow_le_pow_left₀ (abs_nonneg (q' t)) hq'le 2
   rw [sq_abs] at this; linarith
  have ht1:s*-(s - 1)*(q t)^(s - 2)*(q' t)^2 ≤
    4*s*(1 - s)*(ρ / 2)^(s - 2)*ρ^2*d^(s - 2)*‖y‖^2 := by
   calc
    s*-(s - 1)*(q t)^(s - 2)*(q' t)^2
     ≤ s*(1 - s)*((ρ / 2)^(s - 2)*d^(s - 2))*(4*ρ^2*‖y‖^2) := by
      refine mul_le_mul ?_ hq'sq (sq_nonneg _) (by positivity)
      rw [show -(s - 1) = 1 - s by ring]
      exact mul_le_mul_of_nonneg_left h15 (by positivity)
    _ = _ := by ring
  have ht2:s*(q t)^(s - 1)*(2*‖y‖^2) ≤
    2*s*(ρ / 2)^(s - 1)*ρ*d^(s - 2)*‖y‖^2 := by
   calc
    s*(q t)^(s - 1)*(2*‖y‖^2)
     ≤ s*((ρ / 2)^(s - 1)*ρ*d^(s - 2))*(2*‖y‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h14 hs0.le) (by positivity)
    _ = _ := by ring
  linarith
 have hres := q75 h12 hder_h' hc'' hM
 linarith
lemma q94 {n:ℕ} {s ρ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) (hρ:0 < ρ)
  {x:W n} (hx:‖x‖ < ρ) :
  fractional s (psi s ρ) x = q2 n s := by
 let F:W n -> Q := fun y =>
  (psi s ρ x - (psi s ρ (x+y)+psi s ρ (x - y)) / 2) / ‖y‖^((n:Q)+2*s)
 have h11:Integrable F V := by
  set δ := (ρ - ‖x‖) / 2
  have hδ:0 < δ := by dsimp [δ]; linarith
  have h14:IntegrableOn F (ball 0 δ) V := by
   set C0 := (2*s*(1 - s)*(ρ / 2)^(s - 2)*ρ^2+s*(ρ / 2)^(s - 1)*ρ) *
    (ρ - ‖x‖)^(s - 2)
   have hC0:0 ≤ C0 := by
    have:0 < ρ - ‖x‖ := by linarith
    positivity
   have hdom:IntegrableOn (fun y:W n => C0*‖y‖^(2 - ((n:Q)+2*s)))
     (ball 0 δ) V :=
    (q87 hn (by linarith) hδ).const_mul C0
   refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [F,psi]; fun_prop)) ?_
   filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
   have h24:‖y‖ < δ := by simpa [mem_ball] using hy
   dsimp only [F]
   by_cases hy0:y = 0
   ·
    subst hy0; simp [zero_rpow (by positivity:(n:Q)+2*s ≠ 0)]
    exact mul_nonneg hC0 (rp0 le_rfl _)
   ·
    have hny:0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [nab,abs_div,aP (rpp hny _)]
    have hbd := q93 hs0 hs1 hρ hx h24.le
    have hpow:‖y‖^2 / ‖y‖^((n:Q)+2*s) = ‖y‖^(2 - ((n:Q)+2*s)) := by
     rw [show ‖y‖^2 = ‖y‖^(2:Q) by norm_cast,← rpow_sub hny]
    rw [← hpow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbd (rp0 hny.le _)
  have hfar:IntegrableOn F (ball 0 δ)ᶜ V := by
   have hdom:IntegrableOn (fun y:W n => (2*(ρ^2)^s)*‖y‖^(-((n:Q)+2*s)))
     (ball 0 δ)ᶜ V :=
    (q88 hn (by linarith) hδ).const_mul _
   refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [F,psi]; fun_prop)) ?_
   filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
   have h23:δ ≤ ‖y‖ := by simpa [mem_ball] using hy
   have hny:0 < ‖y‖ := lt_of_lt_of_le hδ h23
   dsimp only [F]
   rw [nab,abs_div,aP (rpp hny _),
    div_eq_mul_inv,← rpn hny.le]
   refine mul_le_mul_of_nonneg_right ?_ (rp0 hny.le _)
   have h18:∀ z:W n,psi s ρ z ≤ (ρ^2)^s := fun z => by
    dsimp [psi]
    exact rpow_le_rpow (le_max_left _ _) (max_le (sq_nonneg ρ) (by nlinarith [sq_nonneg ‖z‖])) hs0.le
   have h1 := h18 x; have h2 := h18 (x+y); have h3 := h18 (x - y)
   have hnn1 := q92 s ρ x; have hnn2 := q92 s ρ (x+y); have hnn3 := q92 s ρ (x - y)
   rw [abs_le]; constructor <;> linarith
  have h22:(ball (0:W n) δ) ∪ (ball (0:W n) δ)ᶜ = univ :=
   Set.union_compl_self _
  rw [← integrableOn_univ,← h22]
  exact h14.union hfar
 unfold fractional
 change normalization n s*∫ y:W n,F y = q2 n s
 rw [q89 hn h11]
 have h21:∀ dir:sphere (0:W n) 1,
   ∫ t in Ioi (0:Q),t^(n - 1)*F (t • (dir:W n)) =
    Real.pi / (2*sin (Real.pi*s)) := by
  intro dir
  have hdir:‖(dir:W n)‖ = 1 := by simp
  set p := @inner Q _ _ x (dir:W n)
  set R := sqrt (ρ^2 - ‖x‖^2+p^2)
  have hRsq:0 < ρ^2 - ‖x‖^2+p^2 := by nlinarith [norm_nonneg x,sq_nonneg p]
  have hR:0 < R := Real.sqrt_pos.mpr hRsq
  have hR2:R^2 = ρ^2 - ‖x‖^2+p^2 := sq_sqrt hRsq.le
  set a := p / R
  have ha:a ∈ Ioo (-1:Q) 1 := by
   have h16:p^2 < R^2 := by rw [hR2]; nlinarith [norm_nonneg x]
   have hab : |p| < R := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hR.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg p) h16
   constructor
   · dsimp [a]; rw [lt_div_iff₀ hR]; linarith [(abs_lt.mp hab).1]
   · dsimp [a]; rw [div_lt_iff₀ hR]; linarith [(abs_lt.mp hab).2]
  have himg:(fun τ:Q => R*τ) '' Ioi (0:Q) = Ioi (0:Q) := by
   ext t; constructor
   · rintro ⟨τ,hτ,rfl⟩; exact mul_pos hR hτ
   · intro ht; exact ⟨t / R,div_pos ht hR,mul_div_cancel₀ t hR.ne'⟩
  have h13:∀ τ ∈ Ioi (0:Q),HasDerivWithinAt (fun u:Q => R*u) R (Ioi 0) τ :=
   fun τ _ => by simpa using ((hasDerivAt_id τ).const_mul R).hasDerivWithinAt
  have hinj:InjOn (fun u:Q => R*u) (Ioi (0:Q)) :=
   fun _ _ _ _ h => mul_left_cancel₀ hR.ne' h
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h13 hinj,
   ← q85 hs0 hs1 ha]
  refine sIc measurableSet_Ioi fun τ hτ => ?_
  have hτ0:0 < τ := hτ
  have ht0:0 < R*τ := mul_pos hR hτ0
  have h15:‖(R*τ) • (dir:W n)‖ = R*τ := by
   rw [norm_smul,nnn ht0.le,hdir,mul_one]
  have hq0:ρ^2 - ‖x‖^2 = R^2*(1 - a^2) := by
   dsimp [a]; field_simp [hR.ne']; linarith
  have hqp:ρ^2 - ‖x+(R*τ) • (dir:W n)‖^2 = R^2*(1 - (a+τ)^2) := by
   rw [norm_add_sq_real,h15,real_inner_smul_right]
   dsimp [a,p]; field_simp [hR.ne']; linarith
  have hqm:ρ^2 - ‖x - (R*τ) • (dir:W n)‖^2 = R^2*(1 - (a - τ)^2) := by
   rw [norm_sub_sq_real,h15,real_inner_smul_right]
   dsimp [a,p]; field_simp [hR.ne']; linarith
  have h17:psi s ρ x = (R^2)^s*(1 - a^2)^s := by
   rw [q90 hx,hq0,mul_rpow (sq_nonneg R) (by nlinarith [ha.1,ha.2])]
  have h20:psi s ρ (x+(R*τ) • (dir:W n)) = (R^2)^s*(max 0 (1 - (a+τ)^2))^s := by
   dsimp [psi]
   rw [hqp,show max (0:Q) (R^2*(1 - (a+τ)^2)) = R^2*max 0 (1 - (a+τ)^2) by
     rw [mul_max_of_nonneg _ _ (sq_nonneg R),mul_zero],
    mul_rpow (sq_nonneg R) (le_max_left _ _)]
  have h19:psi s ρ (x - (R*τ) • (dir:W n)) = (R^2)^s*(max 0 (1 - (a - τ)^2))^s := by
   dsimp [psi]
   rw [hqm,show max (0:Q) (R^2*(1 - (a - τ)^2)) = R^2*max 0 (1 - (a - τ)^2) by
     rw [mul_max_of_nonneg _ _ (sq_nonneg R),mul_zero],
    mul_rpow (sq_nonneg R) (le_max_left _ _)]
  dsimp only [F]
  have hR2s:(R^2)^s = R^((2:Q)*s) := by
   rw [show R^2 = R^(2:Q) by norm_cast,← rpm hR.le]
  rw [smul_eq_mul,aP hR,h15,h17,h20,h19,hR2s,
   ← rpow_natCast (R*τ) (n - 1),Nat.cast_sub hn,Nat.cast_one,
   mul_rpow hR.le hτ0.le,mul_rpow hR.le hτ0.le]
  have h12:R*R^((n:Q) - 1)*R^((2:Q)*s) / R^((n:Q)+2*s) = 1 := by
   conv_lhs => arg 1; arg 1; arg 1; rw [← rpow_one R]
   rw [← rpa hR,← rpa hR,← rpow_sub hR,
    show (1+((n:Q) - 1)+2*s) - ((n:Q)+2*s) = 0 by ring,rpow_zero]
  have hτ_comb:τ^((n:Q) - 1) / τ^((n:Q)+2*s) = (τ^(1+2*s))⁻¹ := by
   rw [← rpow_sub hτ0,show ((n:Q) - 1) - ((n:Q)+2*s) = -(1+2*s) by ring,
    rpn hτ0.le]
  have hne1:R^((n:Q)+2*s) ≠ 0 := (rpp hR _).ne'
  have hne2:τ^((n:Q)+2*s) ≠ 0 := (rpp hτ0 _).ne'
  have hne3:τ^(1+2*s) ≠ 0 := (rpp hτ0 _).ne'
  calc
   R*(R^((n:Q) - 1)*τ^((n:Q) - 1) *
      ((R^((2:Q)*s)*(1 - a^2)^s -
       (R^((2:Q)*s)*(max 0 (1 - (a+τ)^2))^s +
        R^((2:Q)*s)*(max 0 (1 - (a - τ)^2))^s) / 2) /
       (R^((n:Q)+2*s)*τ^((n:Q)+2*s))))
    = (R*R^((n:Q) - 1)*R^((2:Q)*s) / R^((n:Q)+2*s)) *
      (τ^((n:Q) - 1) / τ^((n:Q)+2*s)) *
      ((1 - a^2)^s - ((max 0 (1 - (a+τ)^2))^s+(max 0 (1 - (a - τ)^2))^s) / 2) := by
     field_simp [hne1,hne2]
   _ = ((1 - a^2)^s - ((max 0 (1 - (a+τ)^2))^s+(max 0 (1 - (a - τ)^2))^s) / 2) /
      τ^(1+2*s) := by
     rw [h12,hτ_comb,one_mul,div_eq_mul_inv]; ring
 simp_rw [h21]
 rw [integral_const,smul_eq_mul,Measure.real,Measure.toSphere_apply_univ,
  q19,ENNReal.toReal_mul,ENNReal.toReal_natCast,
  show (V:Measure (W n)) (ball 0 1) = (V:Measure (W n)) (unitBall n) from rfl,
  show ((V:Measure (W n)) (unitBall n)).toReal = (V:Measure (W n)).real (unitBall n) from rfl,
  q20 hn,← mul_assoc]
 exact q13 hn hs0 hs1
lemma q95 {n:ℕ} (hn:1 ≤ n) (r:Q) :
  ({y:W n | r < ‖y‖}:Set (W n)) =ᵐ[V] (ball (0:W n) r)ᶜ := by
 have:Nontrivial (W n) :=
  ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
 refine ae_eq_set.mpr ⟨?_,?_⟩
 ·
  exact measure_mono_null (t := ∅) (fun y ⟨hy1,hy2⟩ => by
   have h11:y ∈ ball (0:W n) r := by_contra fun h => hy2 h
   have h12:‖y‖ < r := by simpa [mem_ball] using h11
   exact (not_lt.mpr h12.le) (Set.mem_ofPred.mp hy1)) measure_empty
 ·
  have hsub:(ball (0:W n) r)ᶜ \ {y:W n | r < ‖y‖} ⊆ sphere (0:W n) r := by
   intro y ⟨hy1,hy2⟩
   simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt] at hy1
   simp only [Set.mem_ofPred_eq,not_lt] at hy2
   show dist y 0 = r; rw [dist_zero_right]; linarith
  exact measure_mono_null hsub (Measure.addHaar_sphere V 0 r)
lemma q96 {n:ℕ} {δ:Q} (hδ:0 < δ) {s:Set (W n)} (hs:MeasurableSet s)
  (f:W n -> Q) :
  ∫ y in (fun u:W n => δ • u) '' s,f y = δ^n*∫ u in s,f (δ • u) := by
 have h11:∀ u ∈ s,
   HasFDerivWithinAt (fun z:W n => δ • z) (δ • ContinuousLinearMap.id Q (W n)) s u :=
  fun u _ => ((hasFDerivAt_id u).const_smul δ).hasFDerivWithinAt
 have hinj:InjOn (fun z:W n => δ • z) s :=
  fun _ _ _ _ h => smul_right_injective (W n) hδ.ne' h
 rw [integral_image_eq_integral_abs_det_fderiv_smul V hs h11 hinj]
 have hdet : |(δ • ContinuousLinearMap.id Q (W n)).det| = δ^n := by
  change |LinearMap.det (δ • LinearMap.id)| = δ^n
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,q19,aP (pow_pos hδ _)]
 simp_rw [hdet,smul_eq_mul]
 rw [icm]
lemma q97 {n:ℕ} {α δ:Q} (hn:1 ≤ n) (hα:-(n:Q) < α) (hδ:0 < δ) :
  ∫ w in ball (0:W n) δ,‖w‖^α =
   q3 n*δ^((n:Q)+α) / ((n:Q)+α) := by
 have himg:(fun u:W n => δ • u) '' unitBall n = ball (0:W n) δ := by
  ext y; constructor
  ·
   rintro ⟨u,hu,rfl⟩
   simp only [unitBall,mem_ball,dist_zero_right] at hu ⊢
   rw [norm_smul,nnn hδ.le]
   calc
    δ*‖u‖ < δ*1 := mul_lt_mul_of_pos_left hu hδ
    _ = δ := mul_one δ
  ·
   intro hy
   simp only [mem_ball,dist_zero_right] at hy
   refine ⟨δ⁻¹ • y,?_,smul_inv_smul₀ hδ.ne' y⟩
   simp only [unitBall,mem_ball,dist_zero_right,norm_smul,nnn (inv_nonneg.mpr hδ.le)]
   rw [inv_mul_lt_iff₀ hδ,mul_one]; exact hy
 rw [← himg,q96 hδ (q54 n)]
 have h11:∀ u ∈ unitBall n,‖δ • u‖^α = δ^α*‖u‖^α := fun u _ => by
  rw [norm_smul,nnn hδ.le,mul_rpow hδ.le (norm_nonneg u)]
 rw [sIc (q54 n) h11,
  icm,q22 hn (fun r => r^α)]
 have hcongr':∀ r ∈ Ioo (0:Q) 1,r^(n - 1)*r^α = r^((n:Q) - 1+α) := fun r hr => by
  rw [← rpow_natCast r (n - 1),Nat.cast_sub hn,Nat.cast_one,← rpa hr.1]
 rw [sIc mIoo hcongr',
  ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
  integral_rpow (Or.inl (by linarith)),one_rpow,
  zero_rpow (by linarith:(n:Q) - 1+α+1 ≠ 0),sub_zero,
  show (n:Q) - 1+α+1 = (n:Q)+α by ring,← rpow_natCast δ n]
 have hpow:δ^(n:Q)*δ^α = δ^((n:Q)+α) := (rpa hδ _ _).symm
 calc
  δ^(n:Q)*(δ^α*(q3 n*(1 / ((n:Q)+α))))
   = q3 n*(δ^(n:Q)*δ^α) / ((n:Q)+α) := by ring
  _ = q3 n*δ^((n:Q)+α) / ((n:Q)+α) := by rw [hpow]
lemma q98 {n:ℕ} {α δ:Q} (hn:1 ≤ n) (hα:α < -(n:Q)) (hδ:0 < δ) :
  ∫ w in (ball (0:W n) δ)ᶜ,‖w‖^α =
   q3 n*δ^((n:Q)+α) / (-((n:Q)+α)) := by
 have hset := setIntegral_congr_set (f := fun w:W n => ‖w‖^α)
  (q95 hn δ)
 rw [show (∫ w in (ball (0:W n) δ)ᶜ,‖w‖^α) =
  ∫ x in {y:W n | δ < ‖y‖},‖x‖^α from hset.symm]
 have himg:(fun u:W n => δ • u) '' {u:W n | 1 < ‖u‖} = {y:W n | δ < ‖y‖} := by
  ext y; constructor
  ·
   rintro ⟨u,hu,rfl⟩
   simp only [Set.mem_ofPred_eq,norm_smul,nnn hδ.le] at hu ⊢
   calc
    δ = δ*1 := (mul_one δ).symm
    _ < δ*‖u‖ := mul_lt_mul_of_pos_left hu hδ
  ·
   intro hy
   simp only [Set.mem_ofPred_eq] at hy
   refine ⟨δ⁻¹ • y,?_,smul_inv_smul₀ hδ.ne' y⟩
   simp only [Set.mem_ofPred_eq,norm_smul,nnn (inv_nonneg.mpr hδ.le)]
   rw [lt_inv_mul_iff₀ hδ,mul_one]; exact hy
 have h12:MeasurableSet ({u:W n | (1:Q) < ‖u‖}) :=
  measurableSet_lt measurable_const measurable_norm
 rw [← himg,q96 hδ h12]
 have h11:∀ u ∈ {u:W n | (1:Q) < ‖u‖},‖δ • u‖^α = δ^α*‖u‖^α := fun u _ => by
  rw [norm_smul,nnn hδ.le,mul_rpow hδ.le (norm_nonneg u)]
 rw [sIc h12 h11,icm,
  q23 hn (fun r => r^α)]
 have hcongr':∀ r ∈ Ioi (1:Q),r^(n - 1)*r^α = r^((n:Q) - 1+α) := fun r hr => by
  rw [← rpow_natCast r (n - 1),Nat.cast_sub hn,Nat.cast_one,
   ← rpa (lt_trans zero_lt_one (mem_Ioi.mp hr))]
 rw [sIc measurableSet_Ioi hcongr',
  integral_Ioi_rpow_of_lt (a := (n:Q) - 1+α) (c := (1:Q)) (by linarith) zero_lt_one,
  one_rpow,show (n:Q) - 1+α+1 = (n:Q)+α by ring,← rpow_natCast δ n]
 have hpow:δ^(n:Q)*δ^α = δ^((n:Q)+α) := (rpa hδ _ _).symm
 have hne:(n:Q)+α ≠ 0 := by linarith
 calc
  δ^(n:Q)*(δ^α*(q3 n*(-1 / ((n:Q)+α))))
   = q3 n*(δ^(n:Q)*δ^α) / (-((n:Q)+α)) := by field_simp [hne]
  _ = q3 n*δ^((n:Q)+α) / (-((n:Q)+α)) := by rw [hpow]
private lemma q99 {a b s:Q} (hb0:0 ≤ b) (hba:b ≤ a) (hs0:0 < s) (hs1:s < 1) :
  a^s - b^s ≤ (a - b)^s := by
 by_cases hb:b = 0
 · subst hb; simp [zero_rpow hs0.ne']
 have h12:0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
 have h11:0 < a := lt_of_lt_of_le h12 hba
 by_cases hab:a = b
 · subst hab; simp [zero_rpow hs0.ne']
 have hlt:b < a := lt_of_le_of_ne hba (Ne.symm hab)
 set t := b / a
 have ht0:0 < t := div_pos h12 h11
 have ht1:t < 1 := (div_lt_one h11).mpr hlt
 have h1:t ≤ t^s := by
  calc
   t = t^(1:Q) := (rpow_one t).symm
   _ ≤ t^s := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hs1.le
 have h2:1 - t ≤ (1 - t)^s := by
  calc
   1 - t = (1 - t)^(1:Q) := (rpow_one _).symm
   _ ≤ (1 - t)^s := Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hs1.le
 have hsum:1 - t^s ≤ (1 - t)^s := by linarith
 have hmul := mul_le_mul_of_nonneg_left hsum (rp0 h11.le s)
 rw [mul_sub,mul_one,← mul_rpow h11.le ht0.le,← mul_rpow h11.le (by linarith)] at hmul
 have hta:a*t = b := mul_div_cancel₀ b h11.ne'
 have h1ta:a*(1 - t) = a - b := by rw [mul_sub,mul_one,hta]
 rwa [hta,h1ta] at hmul
lemma q100 {a b s:Q} (ha:0 ≤ a) (hb:0 ≤ b)
  (hs0:0 < s) (hs1:s < 1) : |a^s - b^s| ≤ |a - b| ^ s := by
 rcases le_total b a with h | h
 ·
  rw [aN (sub_nonneg.mpr (rpow_le_rpow hb h hs0.le)),aN (sub_nonneg.mpr h)]
  exact q99 hb h hs0 hs1
 ·
  rw [abs_sub_comm (a^s),abs_sub_comm a,
   aN (sub_nonneg.mpr (rpow_le_rpow ha h hs0.le)),aN (sub_nonneg.mpr h)]
  exact q99 ha h hs0 hs1
lemma q101 {n:ℕ} {s ρ:Q} (hs0:0 < s) (hs1:s < 1) (hρ:0 < ρ)
  {y:W n} (hy:‖y‖ < ρ) (w:W n) :
  |psi s ρ y - psi s ρ (y+w)| ≤ (4*ρ)^s*‖w‖^s := by
 by_cases hw:‖w‖ < 2*ρ
 ·
  have h1 : |psi s ρ y - psi s ρ (y+w)| ≤
    |max (0:Q) (ρ^2 - ‖y‖^2) - max 0 (ρ^2 - ‖y+w‖^2)| ^ s :=
   q100 (le_max_left _ _) (le_max_left _ _) hs0 hs1
  have hmax : |max (0:Q) (ρ^2 - ‖y‖^2) - max 0 (ρ^2 - ‖y+w‖^2)| ≤
    |‖y+w‖^2 - ‖y‖^2| := by
   have hlip:∀ u v:Q,|max (0:Q) u - max 0 v| ≤ |u - v| := fun u v => by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu,max_eq_right hv]
    ·
     rw [max_eq_right hu,max_eq_left hv,sub_zero,aN hu,aN (by linarith)]
     linarith
    ·
     rw [max_eq_left hu,max_eq_right hv,zero_sub,abs_neg,aN hv,abs_of_nonpos (by linarith)]
     linarith
    · rw [max_eq_left hu,max_eq_left hv,sub_self,abs_zero]; exact abs_nonneg _
   have h := hlip (ρ^2 - ‖y‖^2) (ρ^2 - ‖y+w‖^2)
   rwa [show (ρ^2 - ‖y‖^2) - (ρ^2 - ‖y+w‖^2) = ‖y+w‖^2 - ‖y‖^2 by ring] at h
  have hsq : |‖y+w‖^2 - ‖y‖^2| ≤ 4*ρ*‖w‖ := by
   rw [show ‖y+w‖^2 - ‖y‖^2 = (‖y+w‖ - ‖y‖)*(‖y+w‖+‖y‖) by ring,abs_mul,
    aN (by positivity:0 ≤ ‖y+w‖+‖y‖)]
   have hd : |‖y+w‖ - ‖y‖| ≤ ‖w‖ := by simpa using abs_norm_sub_norm_le (y+w) y
   have hsum:‖y+w‖+‖y‖ ≤ 4*ρ := by linarith [norm_add_le y w]
   calc
    |‖y+w‖ - ‖y‖| * (‖y+w‖+‖y‖) ≤ ‖w‖*(4*ρ) :=
      mul_le_mul hd hsum (by positivity) (norm_nonneg w)
    _ = 4*ρ*‖w‖ := by ring
  calc
   |psi s ρ y - psi s ρ (y+w)|
    ≤ |max (0:Q) (ρ^2 - ‖y‖^2) - max 0 (ρ^2 - ‖y+w‖^2)| ^ s := h1
   _ ≤ (4*ρ*‖w‖)^s := rpow_le_rpow (abs_nonneg _) (le_trans hmax hsq) hs0.le
   _ = (4*ρ)^s*‖w‖^s := mul_rpow (by positivity) (norm_nonneg w)
 ·
  push Not at hw
  have hyw:ρ ≤ ‖y+w‖ := by
   have hle:‖w‖ ≤ ‖y+w‖+‖y‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (y+w) y
   linarith
  rw [q91 hs0 hρ hyw,sub_zero,aN (q92 s ρ y),q90 hy]
  calc
   (ρ^2 - ‖y‖^2)^s ≤ (ρ^2)^s :=
     rpow_le_rpow (by nlinarith [norm_nonneg y]) (by nlinarith [norm_nonneg y]) hs0.le
   _ ≤ (4*ρ*‖w‖)^s := rpow_le_rpow (sq_nonneg ρ) (by nlinarith) hs0.le
   _ = (4*ρ)^s*‖w‖^s := mul_rpow (by positivity) (norm_nonneg w)
def q102 {n:ℕ} (s ε:Q) (u:W n -> Q) (y:W n):Q :=
 normalization n s *
  ∫ w in (ball (0:W n) ε)ᶜ,
   (u y - (u (y+w)+u (y - w)) / 2) / ‖w‖^((n:Q)+2*s)
lemma q103 {n:ℕ} {s ρ:Q} (hn:1 ≤ n) (_hs0:0 < s) (hs1:s < 1)
  (hρ:0 < ρ):IntegrableOn (fun y:W n => (ρ - ‖y‖)^(-s)) (ball (0:W n) ρ) V := by
 have h13:0 < ∫ y in ball (0:W n) ρ,(ρ - ‖y‖)^(-s) := by
  have himg:(fun u:W n => ρ • u) '' unitBall n = ball (0:W n) ρ := by
   ext y; constructor
   ·
    rintro ⟨u,hu,rfl⟩
    simp only [unitBall,mem_ball,dist_zero_right] at hu ⊢
    rw [norm_smul,nnn hρ.le]; nlinarith
   ·
    intro hy
    simp only [mem_ball,dist_zero_right] at hy
    refine ⟨ρ⁻¹ • y,?_,smul_inv_smul₀ hρ.ne' y⟩
    simp only [unitBall,mem_ball,dist_zero_right,norm_smul,
     nnn (inv_nonneg.mpr hρ.le)]
    rw [inv_mul_lt_iff₀ hρ,mul_one]; exact hy
  rw [← himg,q96 hρ (q54 n)]
  have h12:∀ u ∈ unitBall n,(ρ - ‖ρ • u‖)^(-s) = ρ^(-s)*(1 - ‖u‖)^(-s) := fun u hu => by
   have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
   rw [norm_smul,nnn hρ.le,show ρ - ρ*‖u‖ = ρ*(1 - ‖u‖) by ring,
    mul_rpow hρ.le (by linarith)]
  rw [sIc (q54 n) h12,
   icm,q22 hn (fun r => (1 - r)^(-s))]
  have hcongr':∀ r ∈ Ioo (0:Q) 1,
    r^(n - 1)*(1 - r)^(-s) = r^((n:Q) - 1)*(1 - r)^((1 - s) - 1) := fun r _ => by
   rw [← rpow_natCast r (n - 1),Nat.cast_sub hn,Nat.cast_one]
   congr 2; ring
  rw [sIc mIoo hcongr',
   q17 (by positivity:(0:Q) < n) (by linarith:(0:Q) < 1 - s)]
  have hGn:0 < Gamma (n:Q) := Gamma_pos_of_pos (by positivity)
  have hG1s:0 < Gamma (1 - s) := Gamma_pos_of_pos (by linarith)
  have h11:0 < Gamma ((n:Q)+(1 - s)) := Gamma_pos_of_pos (by linarith)
  have hS:0 < q3 n := q86 hn
  positivity
 exact q55 h13.ne'
lemma q104 {n:ℕ} {s ρ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hρ:0 < ρ) :
  ∃ C:Q,0 ≤ C /\ ∀ (ε:Q) (_hε:0 < ε) (y:W n),‖y‖ < ρ →
   |q102 s ε (psi s ρ) y| ≤ C*(ρ - ‖y‖)^(-s) := by
 set Cpsi := 2*s*(1 - s)*(ρ / 2)^(s - 2)*ρ^2+s*(ρ / 2)^(s - 1)*ρ
 set C1 := Cpsi*q3 n*(1 / 2:Q)^(2 - 2*s) / (2 - 2*s)
 set C2 := (4*ρ)^s*q3 n*(1 / 2:Q)^(-s) / s
 refine ⟨normalization n s*(C1+C2),by
  have hN := q8 hn hs0 hs1
  have hS := q86 hn
  have h11:0 ≤ Cpsi := by dsimp [Cpsi]; positivity
  have hC1:0 ≤ C1 := by dsimp [C1]; exact div_nonneg (by positivity) (by linarith)
  have hC2:0 ≤ C2 := by dsimp [C2]; positivity
  positivity,?_⟩
 intro ε _hε y hy
 set d := ρ - ‖y‖
 have hd:0 < d := by dsimp [d]; linarith
 have hd2:0 < d / 2 := half_pos hd
 let G:W n -> Q := fun w =>
  (psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)
 have h13:AEStronglyMeasurable G V :=
  Measurable.aestronglyMeasurable (by dsimp [G,psi]; fun_prop)
 have h18:IntegrableOn (fun w:W n => Cpsi*d^(s - 2)*‖w‖^(2 - ((n:Q)+2*s)))
   (ball 0 (d / 2)) V :=
  (q87 hn (by linarith) hd2).const_mul _
 have h20:∀ w ∈ ball (0:W n) (d / 2),
   |G w| ≤ Cpsi*d^(s - 2)*‖w‖^(2 - ((n:Q)+2*s)) := by
  intro w hw
  have h25:‖w‖ < d / 2 := by simpa [mem_ball] using hw
  dsimp only [G]
  by_cases hw0:w = 0
  ·
   subst hw0
   simp only [add_zero,sub_zero,add_self_div_two,sub_self,zero_div,abs_zero,norm_zero]
   have h11:0 ≤ Cpsi := by dsimp [Cpsi]; positivity
   exact mul_nonneg (mul_nonneg h11 (rp0 hd.le _)) (rp0 le_rfl _)
  ·
   have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw0
   rw [abs_div,aP (rpp hnw _)]
   have hbd := q93 hs0 hs1 hρ hy h25.le
   have hpow:‖w‖^2 / ‖w‖^((n:Q)+2*s) = ‖w‖^(2 - ((n:Q)+2*s)) := by
    rw [show ‖w‖^2 = ‖w‖^(2:Q) by norm_cast,← rpow_sub hnw]
   rw [← hpow,← mul_div_assoc]
   exact div_le_div_of_nonneg_right hbd (rp0 hnw.le _)
 have h19:IntegrableOn G (ball 0 (d / 2)) V :=
  h18.mono' h13.restrict
   (aem isOpen_ball.measurableSet fun w hw => by
    rw [nab]; exact h20 w hw)
 have h14:IntegrableOn (fun w:W n => (4*ρ)^s*‖w‖^(-((n:Q)+s)))
   (ball 0 (d / 2))ᶜ V :=
  (q88 hn (by linarith) hd2).const_mul _
 have h16:∀ w ∈ (ball (0:W n) (d / 2))ᶜ,
   |G w| ≤ (4*ρ)^s*‖w‖^(-((n:Q)+s)) := by
  intro w hw
  have h24:d / 2 ≤ ‖w‖ := by simpa [mem_ball] using hw
  have hnw:0 < ‖w‖ := lt_of_lt_of_le hd2 h24
  dsimp only [G]
  rw [abs_div,aP (rpp hnw _)]
  have hp := q101 hs0 hs1 hρ hy w
  have hm := q101 hs0 hs1 hρ hy (-w)
  rw [norm_neg,← sub_eq_add_neg] at hm
  have havg : |psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2| ≤ (4*ρ)^s*‖w‖^s := by
   have heq:psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2 =
     ((psi s ρ y - psi s ρ (y+w))+(psi s ρ y - psi s ρ (y - w))) / 2 := by ring
   rw [heq,abs_div,aP (by norm_num:(0:Q) < 2)]
   linarith [abs_add_le (psi s ρ y - psi s ρ (y+w)) (psi s ρ y - psi s ρ (y - w))]
  have hpow:‖w‖^s / ‖w‖^((n:Q)+2*s) = ‖w‖^(-((n:Q)+s)) := by
   rw [← rpow_sub hnw]; congr 1; ring
  rw [← hpow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right havg (rp0 hnw.le _)
 have h15:IntegrableOn G (ball 0 (d / 2))ᶜ V :=
  h14.mono' h13.restrict
   (aem isOpen_ball.measurableSet.compl fun w hw => by
    rw [nab]; exact h16 w hw)
 have h12:Integrable G V := by
  rw [← integrableOn_univ,← Set.union_compl_self (ball (0:W n) (d / 2))]
  exact h19.union h15
 have h23 : |∫ w in (ball (0:W n) ε)ᶜ,G w| ≤ ∫ w,|G w| := by
  calc
   |∫ w in (ball (0:W n) ε)ᶜ,G w|
    ≤ ∫ w in (ball (0:W n) ε)ᶜ,|G w| := by
     simpa [nab] using
      norm_integral_le_integral_norm (μ := V.restrict (ball (0:W n) ε)ᶜ) G
   _ ≤ ∫ w,|G w| :=
     setIntegral_le_integral h12.abs (ae_of_all _ fun w => abs_nonneg (G w))
 have h22:∫ w,|G w| =
   (∫ w in ball (0:W n) (d / 2),|G w|) +
   (∫ w in (ball (0:W n) (d / 2))ᶜ,|G w|) := by
  rw [← integral_add_compl isOpen_ball.measurableSet h12.abs]
 have h21:∫ w in ball (0:W n) (d / 2),|G w| ≤ C1*d^(-s) := by
  calc
   ∫ w in ball (0:W n) (d / 2),|G w|
    ≤ ∫ w in ball (0:W n) (d / 2),Cpsi*d^(s - 2)*‖w‖^(2 - ((n:Q)+2*s)) :=
     setIntegral_mono_on h19.abs h18 isOpen_ball.measurableSet h20
   _ = Cpsi*d^(s - 2)*(q3 n*(d / 2)^((n:Q)+(2 - ((n:Q)+2*s))) /
      ((n:Q)+(2 - ((n:Q)+2*s)))) := by
     rw [icm,q97 hn (by linarith) hd2]
   _ = C1*d^(-s) := by
     rw [show (n:Q)+(2 - ((n:Q)+2*s)) = 2 - 2*s by ring,
      show d / 2 = (1 / 2:Q)*d by ring,
      mul_rpow (by positivity) hd.le]
     have hpow:d^(s - 2)*d^(2 - 2*s) = d^(-s) := by
      rw [← rpa hd]; congr 1; ring
     dsimp only [C1]
     calc
      Cpsi*d^(s - 2)*(q3 n*((1 / 2:Q)^(2 - 2*s)*d^(2 - 2*s)) / (2 - 2*s))
       = (Cpsi*q3 n*(1 / 2:Q)^(2 - 2*s) / (2 - 2*s))*(d^(s - 2)*d^(2 - 2*s)) := by ring
      _ = _ := by rw [hpow]
 have h17:∫ w in (ball (0:W n) (d / 2))ᶜ,|G w| ≤ C2*d^(-s) := by
  calc
   ∫ w in (ball (0:W n) (d / 2))ᶜ,|G w|
    ≤ ∫ w in (ball (0:W n) (d / 2))ᶜ,(4*ρ)^s*‖w‖^(-((n:Q)+s)) :=
     setIntegral_mono_on h15.abs h14 isOpen_ball.measurableSet.compl h16
   _ = (4*ρ)^s*(q3 n*(d / 2)^((n:Q)+-((n:Q)+s)) /
      (-((n:Q)+-((n:Q)+s)))) := by
     rw [icm,q98 hn (by linarith) hd2]
   _ = C2*d^(-s) := by
     rw [show (n:Q)+-((n:Q)+s) = -s by ring,neg_neg,
      show d / 2 = (1 / 2:Q)*d by ring,
      mul_rpow (by positivity) hd.le]
     dsimp only [C2]; ring
 unfold q102
 rw [abs_mul,aP (q8 hn hs0 hs1)]
 calc
  normalization n s * |∫ w in (ball (0:W n) ε)ᶜ,G w|
   ≤ normalization n s*((C1+C2)*d^(-s)) :=
    mul_le_mul_of_nonneg_left (by linarith) (q8 hn hs0 hs1).le
  _ = normalization n s*(C1+C2)*d^(-s) := by ring
lemma q105 {n:ℕ} {s ρ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hρ:0 < ρ):IntegrableOn (q73 s ρ) {y:W n | ρ < ‖y‖} V := by
 have h20:MeasurableSet ({y:W n | ρ < ‖y‖}) :=
  measurableSet_lt measurable_const measurable_norm
 let F:W n × W n -> ENNReal := fun p =>
  ENNReal.ofReal ((ρ^2 - ‖p.2‖^2)^s / ‖p.1 - p.2‖^((n:Q)+2*s))
 have h11:Measurable F := Measurable.ennreal_ofReal (by fun_prop)
 have h16:∫⁻ y in {y:W n | ρ < ‖y‖},∫⁻ z in ball (0:W n) ρ,F (y,z) < ⊤ := by
  rw [lintegral_lintegral_swap h11.aemeasurable]
  have h17:∀ z ∈ ball (0:W n) ρ,
    (∫⁻ y in {y:W n | ρ < ‖y‖},F (y,z)) ≤
     ENNReal.ofReal ((2*ρ)^s*q3 n / (2*s)*(ρ - ‖z‖)^(-s)) := by
   intro z hz
   have h24:‖z‖ < ρ := by simpa [mem_ball] using hz
   set d := ρ - ‖z‖
   have hd:0 < d := by dsimp [d]; linarith
   have h15:∀ y:W n,F (y,z) =
     ENNReal.ofReal ((ρ^2 - ‖z‖^2)^s)*ENNReal.ofReal (‖y - z‖^(-((n:Q)+2*s))) := by
    intro y; dsimp only [F]
    rw [div_eq_mul_inv,← rpn (norm_nonneg _),
     ENNReal.ofReal_mul (rp0 (by nlinarith [norm_nonneg z]) _)]
   simp_rw [h15]
   rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
   have hsub:{y:W n | ρ < ‖y‖} ⊆ (ball z d)ᶜ := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt]
    have := norm_sub_norm_le y z; dsimp [d]; linarith
   have h21:(∫⁻ y in {y:W n | ρ < ‖y‖},ENNReal.ofReal (‖y - z‖^(-((n:Q)+2*s)))) ≤
     ∫⁻ y in (ball z d)ᶜ,ENNReal.ofReal (‖y - z‖^(-((n:Q)+2*s))) :=
    lintegral_mono_set hsub
   have h22:(∫⁻ y in (ball z d)ᶜ,ENNReal.ofReal (‖y - z‖^(-((n:Q)+2*s)))) =
     ∫⁻ w in (ball (0:W n) d)ᶜ,ENNReal.ofReal (‖w‖^(-((n:Q)+2*s))) := by
    rw [← lintegral_indicator isOpen_ball.measurableSet.compl,
     ← lintegral_indicator isOpen_ball.measurableSet.compl,
     ← lintegral_add_right_eq_self _ z]
    congr 1; ext w
    by_cases hw:w ∈ (ball (0:W n) d)ᶜ
    ·
     have hmem:w+z ∈ (ball z d)ᶜ := by
      simp only [mem_compl_iff,mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_right] at hw ⊢
      exact hw
     rw [indicator_of_mem hmem,indicator_of_mem hw,add_sub_cancel_right]
    ·
     have hmem:w+z ∉ (ball z d)ᶜ := by
      simp only [mem_compl_iff,mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_right] at hw ⊢
      exact hw
     rw [indicator_of_notMem hmem,indicator_of_notMem hw]
   have h12:(∫⁻ w in (ball (0:W n) d)ᶜ,ENNReal.ofReal (‖w‖^(-((n:Q)+2*s)))) =
     ENNReal.ofReal (q3 n*d^(-2*s) / (2*s)) := by
    have hint := q88 (n := n) (α := -((n:Q)+2*s)) (δ := d) hn (by linarith) hd
    rw [← ofReal_integral_eq_lintegral_ofReal hint
     (ae_of_all _ fun w => rp0 (norm_nonneg w) _),
     q98 hn (by linarith) hd,
     show (n:Q)+-((n:Q)+2*s) = -2*s by ring,show -(-2*s) = 2*s by ring]
   calc
    ENNReal.ofReal ((ρ^2 - ‖z‖^2)^s) *
       ∫⁻ y in {y:W n | ρ < ‖y‖},ENNReal.ofReal (‖y - z‖^(-((n:Q)+2*s)))
     ≤ ENNReal.ofReal ((ρ^2 - ‖z‖^2)^s) *
       ENNReal.ofReal (q3 n*d^(-2*s) / (2*s)) := by
      gcongr; rw [← h12,← h22]; exact h21
    _ = ENNReal.ofReal ((ρ^2 - ‖z‖^2)^s*(q3 n*d^(-2*s) / (2*s))) := by
      rw [← ENNReal.ofReal_mul (rp0 (by nlinarith [norm_nonneg z]) _)]
    _ ≤ ENNReal.ofReal ((2*ρ)^s*q3 n / (2*s)*d^(-s)) := by
      apply ENNReal.ofReal_le_ofReal
      have h1:(ρ^2 - ‖z‖^2)^s ≤ (2*ρ)^s*d^s := by
       rw [← mul_rpow (by positivity) hd.le]
       apply rpow_le_rpow (by nlinarith [norm_nonneg z]) _ hs0.le
       have:ρ^2 - ‖z‖^2 = (ρ+‖z‖)*d := by dsimp [d]; ring
       rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hd.le
      have hS:0 < q3 n := q86 hn
      have hpow:d^s*d^(-2*s) = d^(-s) := by rw [← rpa hd]; congr 1; ring
      calc
       (ρ^2 - ‖z‖^2)^s*(q3 n*d^(-2*s) / (2*s))
        ≤ ((2*ρ)^s*d^s)*(q3 n*d^(-2*s) / (2*s)) :=
         mul_le_mul_of_nonneg_right h1 (by positivity)
       _ = (2*ρ)^s*q3 n / (2*s)*(d^s*d^(-2*s)) := by ring
       _ = _ := by rw [hpow]
  have h13 := (q103 hn hs0 hs1 hρ).const_mul ((2*ρ)^s*q3 n / (2*s))
  calc
   (∫⁻ z in ball (0:W n) ρ,∫⁻ y in {y:W n | ρ < ‖y‖},F (y,z))
    ≤ ∫⁻ z in ball (0:W n) ρ,
      ENNReal.ofReal ((2*ρ)^s*q3 n / (2*s)*(ρ - ‖z‖)^(-s)) :=
     lintegral_mono_ae (aem isOpen_ball.measurableSet fun z hz => h17 z hz)
   _ < ⊤ := by
     have hnn:∀ z ∈ ball (0:W n) ρ,
       0 ≤ (2*ρ)^s*q3 n / (2*s)*(ρ - ‖z‖)^(-s) := fun z hz => by
      have hS := q86 hn
      have:0 ≤ ρ - ‖z‖ := by simp only [mem_ball,dist_zero_right] at hz; linarith
      positivity
     rw [← ofReal_integral_eq_lintegral_ofReal h13
      (aem isOpen_ball.measurableSet hnn)]
     exact ENNReal.ofReal_lt_top
 have h14:∀ y ∈ {y:W n | ρ < ‖y‖},
   q73 s ρ y = (∫⁻ z in ball (0:W n) ρ,F (y,z)).toReal := by
  intro y hy
  have h23:ρ < ‖y‖ := hy
  have h18:IntegrableOn (fun z:W n => (ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s))
    (ball 0 ρ) V := by
   have hbd:∀ z ∈ ball (0:W n) ρ,
     ‖(ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s)‖ ≤
      (ρ^2)^s / (‖y‖ - ρ)^((n:Q)+2*s) := by
    intro z hz
    have h24:‖z‖ < ρ := by simpa [mem_ball] using hz
    have hyz:‖y‖ - ρ ≤ ‖y - z‖ := by linarith [norm_sub_norm_le y z]
    rw [nab,aN (div_nonneg (rp0 (by nlinarith [norm_nonneg z]) _)
     (rp0 (norm_nonneg _) _))]
    exact div_le_div₀ (rp0 (sq_nonneg ρ) _)
     (rpow_le_rpow (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z]) hs0.le)
     (rpp (by linarith) _)
     (rpow_le_rpow (by linarith) hyz (by positivity))
   exact (integrableOn_const (hs := measure_ball_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (aem isOpen_ball.measurableSet hbd)
  unfold q73
  rw [← ofReal_integral_eq_lintegral_ofReal h18
   (aem isOpen_ball.measurableSet fun z hz => by
    have h24:‖z‖ < ρ := by simpa [mem_ball] using hz
    exact div_nonneg (rp0 (by nlinarith [norm_nonneg z]) _)
     (rp0 (norm_nonneg _) _)),
   ENNReal.toReal_ofReal (setIntegral_nonneg isOpen_ball.measurableSet fun z hz => by
    have h24:‖z‖ < ρ := by simpa [mem_ball] using hz
    exact div_nonneg (rp0 (by nlinarith [norm_nonneg z]) _)
     (rp0 (norm_nonneg _) _))]
 have h19:AEStronglyMeasurable (q73 s ρ) (V.restrict {y:W n | ρ < ‖y‖}) := by
  have hm:Measurable (fun y:W n => (∫⁻ z in ball (0:W n) ρ,F (y,z)).toReal) :=
   (h11.lintegral_prod_right').ennreal_toReal
  exact hm.aestronglyMeasurable.congr (aem h20 fun y hy => (h14 y hy).symm)
 refine ⟨h19,?_⟩
 rw [hasFiniteIntegral_iff_ofReal (aem h20 fun y _ => by
  unfold q73
  exact setIntegral_nonneg isOpen_ball.measurableSet fun z hz => by
   have h24:‖z‖ < ρ := by simpa [mem_ball] using hz
   exact div_nonneg (rp0 (by nlinarith [norm_nonneg z]) _)
    (rp0 (norm_nonneg _) _))]
 have hle:(∫⁻ y in {y:W n | ρ < ‖y‖},ENNReal.ofReal (q73 s ρ y)) ≤
   ∫⁻ y in {y:W n | ρ < ‖y‖},∫⁻ z in ball (0:W n) ρ,F (y,z) := by
  refine lintegral_mono_ae (aem h20 fun y hy => ?_)
  rw [h14 y hy]; exact ENNReal.ofReal_toReal_le
 exact lt_of_le_of_lt hle h16
lemma q106 {n:ℕ} {s ρ ε:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hρ:0 < ρ) (_hε:0 < ε) {y:W n} (hy:ρ < ‖y‖) :
  |q102 s ε (psi s ρ) y| ≤ normalization n s*q73 s ρ y /\
   (ε < ‖y‖ - ρ -> q102 s ε (psi s ρ) y = -(normalization n s*q73 s ρ y)) := by
 have h17:psi s ρ y = 0 := q91 hs0 hρ hy.le
 have h18:∀ w:W n,psi s ρ (y - w) / ‖w‖^((n:Q)+2*s) =
   (ball (0:W n) ρ).indicator
    (fun z => (ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s)) (y - w) := by
  intro w
  by_cases hw:y - w ∈ ball (0:W n) ρ
  ·
   have hlt:‖y - w‖ < ρ := by simpa [mem_ball] using hw
   rw [indicator_of_mem hw,q90 hlt,sub_sub_cancel]
  ·
   have hge:ρ ≤ ‖y - w‖ := by simpa [mem_ball] using hw
   rw [indicator_of_notMem hw,q91 hs0 hρ hge,zero_div]
 have h14:Integrable ((ball (0:W n) ρ).indicator
   (fun z => (ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s))) V := by
  rw [integrable_indicator_iff isOpen_ball.measurableSet]
  have hbd:∀ z ∈ ball (0:W n) ρ,
    ‖(ρ^2 - ‖z‖^2)^s / ‖y - z‖^((n:Q)+2*s)‖ ≤
     (ρ^2)^s / (‖y‖ - ρ)^((n:Q)+2*s) := by
   intro z hz
   have h23:‖z‖ < ρ := by simpa [mem_ball] using hz
   have hyz:‖y‖ - ρ ≤ ‖y - z‖ := by linarith [norm_sub_norm_le y z]
   rw [nab,aN (div_nonneg (rp0 (by nlinarith [norm_nonneg z]) _)
    (rp0 (norm_nonneg _) _))]
   exact div_le_div₀ (rp0 (sq_nonneg ρ) _)
    (rpow_le_rpow (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z]) hs0.le)
    (rpp (by linarith) _)
    (rpow_le_rpow (by linarith) hyz (by positivity))
  exact (integrableOn_const (hs := measure_ball_lt_top.ne)).mono'
   (Measurable.aestronglyMeasurable (by fun_prop))
   (aem isOpen_ball.measurableSet hbd)
 have h15:Integrable (fun w:W n => psi s ρ (y - w) / ‖w‖^((n:Q)+2*s)) V := by
  simp_rw [h18]
  exact h14.comp_sub_left y
 have h16:Integrable (fun w:W n => psi s ρ (y+w) / ‖w‖^((n:Q)+2*s)) V := by
  have hneg:(fun w:W n => psi s ρ (y+w) / ‖w‖^((n:Q)+2*s)) =
    fun w => psi s ρ (y - (-w)) / ‖-w‖^((n:Q)+2*s) := by ext w; simp [sub_neg_eq_add]
  rw [hneg]; exact h15.comp_neg
 have h20:∫ w:W n,psi s ρ (y - w) / ‖w‖^((n:Q)+2*s) = q73 s ρ y := by
  simp_rw [h18]
  rw [integral_sub_left_eq_self _ V y,
   integral_indicator isOpen_ball.measurableSet]
  rfl
 have h21:∫ w:W n,psi s ρ (y+w) / ‖w‖^((n:Q)+2*s) = q73 s ρ y := by
  have hneg:(fun w:W n => psi s ρ (y+w) / ‖w‖^((n:Q)+2*s)) =
    fun w => psi s ρ (y - (-w)) / ‖-w‖^((n:Q)+2*s) := by ext w; simp [sub_neg_eq_add]
  rw [hneg,integral_neg_eq_self (fun w:W n => psi s ρ (y - w) / ‖w‖^((n:Q)+2*s)),
   h20]
 have h11:Integrable (fun w:W n => ((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) V := by
  have heq:(fun w:W n => ((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) =
    fun w => (1 / 2:Q)*(psi s ρ (y+w) / ‖w‖^((n:Q)+2*s) +
     psi s ρ (y - w) / ‖w‖^((n:Q)+2*s)) := by ext w; ring
  rw [heq]; exact (h16.add h15).const_mul (1 / 2)
 have h12:∫ w:W n,((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s) =
   q73 s ρ y := by
  have heq:(fun w:W n => ((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) =
    fun w => (1 / 2:Q)*(psi s ρ (y+w) / ‖w‖^((n:Q)+2*s) +
     psi s ρ (y - w) / ‖w‖^((n:Q)+2*s)) := by ext w; ring
  rw [heq,icm,integral_add h16 h15,
   h21,h20]; ring
 have h19:q102 s ε (psi s ρ) y =
   -(normalization n s*∫ w in (ball (0:W n) ε)ᶜ,
    ((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) := by
  unfold q102
  have h13:∀ w ∈ (ball (0:W n) ε)ᶜ,
    (psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s) =
    -(((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) := fun w _ => by
   rw [h17,zero_sub,neg_div]
  rw [sIc isOpen_ball.measurableSet.compl h13,
   integral_neg,mul_neg]
 constructor
 ·
  rw [h19,abs_neg,abs_mul,aP (q8 hn hs0 hs1)]
  have hnn:∀ w:W n,0 ≤ ((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s) :=
   fun w => div_nonneg (by linarith [q92 s ρ (y+w),q92 s ρ (y - w)])
    (rp0 (norm_nonneg w) _)
  rw [aN (setIntegral_nonneg isOpen_ball.measurableSet.compl fun w _ => hnn w)]
  refine mul_le_mul_of_nonneg_left ?_ (q8 hn hs0 hs1).le
  rw [← h12]
  exact setIntegral_le_integral h11 (ae_of_all _ hnn)
 ·
  intro hε_small
  rw [h19]; congr 2; rw [← h12]
  have h24:∫ w in ball (0:W n) ε,
    ((psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s) = 0 := by
   refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
   have h22:‖w‖ < ε := by simpa [mem_ball] using hw
   have hp:ρ ≤ ‖y+w‖ := by have := norm_sub_norm_le y (-w); simp at this; linarith [norm_add_le (y+w) (-w)]
   have hm:ρ ≤ ‖y - w‖ := by linarith [norm_sub_norm_le y w]
   rw [q91 hs0 hρ hp,q91 hs0 hρ hm]; simp
  have hadd := integral_add_compl (s := ball (0:W n) ε) isOpen_ball.measurableSet h11
  linarith
lemma q107 {n:ℕ} {f:W n -> Q} (hf:ContDiff Q ∞ f)
  {R:Q} (hR:0 ≤ R) :
  ∃ M:Q,0 ≤ M /\ ∀ y ∈ closedBall (0:W n) R,∀ w:W n,‖w‖ ≤ 1 →
   |f y - (f (y+w)+f (y - w)) / 2| ≤ M*‖w‖^2 := by
 have hf1:ContDiff Q (1:ℕ∞) (fderiv Q f) := hf.fderiv_right (m := (1:ℕ∞)) (WithTop.coe_le_coe.mpr le_top)
 have hc2:Continuous (fun z:W n => fderiv Q (fderiv Q f) z) := hf1.continuous_fderiv one_ne_zero
 let e:Fin n -> W n := fun i => EuclideanSpace.single i (1:Q)
 let φ:Fin n -> Fin n -> W n -> Q := fun i j z => fderiv Q (fderiv Q f) z (e i) (e j)
 have hφ_cont:∀ i j:Fin n,Continuous (φ i j) := fun i j =>
  (ContinuousLinearMap.apply Q Q (e j)).continuous.comp
   ((ContinuousLinearMap.apply Q (W n →L[Q] Q) (e i)).continuous.comp hc2)
 have hφ_bd:∀ i j:Fin n,∃ Mij:Q,0 ≤ Mij /\
   ∀ z ∈ closedBall (0:W n) (R+1),|φ i j z| ≤ Mij := fun i j => by
  obtain ⟨z0,_,hz0⟩ := (isCompact_closedBall (0:W n) (R+1)).exists_isMaxOn
   (nonempty_closedBall.mpr (by linarith)) (hφ_cont i j).abs.continuousOn
  exact ⟨|φ i j z0|,abs_nonneg _,fun z hz => hz0 hz⟩
 choose Mij hMij0 hMij using hφ_bd
 set M0 := ∑ i:Fin n,∑ j:Fin n,Mij i j
 have h11:0 ≤ M0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMij0 i j
 refine ⟨M0,h11,?_⟩
 intro y hy w hw
 have hyR:‖y‖ ≤ R := by simpa [mem_closedBall] using hy
 let h:Q -> Q := fun t => f (y+t • w)
 let h':Q -> Q := fun t => fderiv Q f (y+t • w) w
 let h'':Q -> Q := fun t => fderiv Q (fderiv Q f) (y+t • w) w w
 have h15:∀ t:Q,HasDerivAt (fun u:Q => y+u • w) w t := fun t => by
  have h := (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const w)
  rw [zero_add,one_smul] at h
  exact h
 have h14:∀ t ∈ Icc (-1:Q) 1,HasDerivAt h (h' t) t := fun t _ =>
  (hf.differentiable (by simp) (y+t • w)).hasFDerivAt.comp_hasDerivAt t (h15 t)
 have hder_h':∀ t ∈ Icc (-1:Q) 1,HasDerivAt h' (h'' t) t := fun t _ => by
  have hd1:HasDerivAt (fun u:Q => fderiv Q f (y+u • w))
    (fderiv Q (fderiv Q f) (y+t • w) w) t :=
   (hf1.differentiable one_ne_zero (y+t • w)).hasFDerivAt.comp_hasDerivAt t (h15 t)
  exact (ContinuousLinearMap.apply Q Q w).hasFDerivAt.comp_hasDerivAt t hd1
 have hc'':ContinuousOn h'' (Icc (-1:Q) 1) := by
  have h13:Continuous h'' := by
   have h1:Continuous (fun t:Q => fderiv Q (fderiv Q f) (y+t • w)) :=
    hc2.comp (continuous_const.add (continuous_id.smul continuous_const))
   have h2:Continuous (fun t:Q => (fderiv Q (fderiv Q f) (y+t • w)) w) :=
    (ContinuousLinearMap.apply Q (W n →L[Q] Q) w).continuous.comp h1
   exact (ContinuousLinearMap.apply Q Q w).continuous.comp h2
  exact h13.continuousOn
 have h16:w = ∑ i:Fin n,w i • e i := by
  ext k
  simp [e,Finset.sum_apply,Pi.single_apply]
 have hM:∀ t ∈ Icc (-1:Q) 1,|h'' t| ≤ 2*(M0*‖w‖^2) := by
  intro t ht
  have h12:y+t • w ∈ closedBall (0:W n) (R+1) := by
   simp only [mem_closedBall,dist_zero_right]
   have hab : |t| ≤ 1 := abs_le.mpr ht
   calc
    ‖y+t • w‖ ≤ ‖y‖+‖t • w‖ := norm_add_le _ _
    _ = ‖y‖ + |t| * ‖w‖ := by rw [norm_smul,nab]
    _ ≤ R+1*1 := by linarith [mul_le_mul hab hw (norm_nonneg w) zero_le_one]
    _ = R+1 := by ring
  have hexp:h'' t = ∑ i:Fin n,∑ j:Fin n,w i*w j*φ i j (y+t • w) := by
   let L := fderiv Q (fderiv Q f) (y+t • w)
   change L w w = ∑ i:Fin n,∑ j:Fin n,w i*w j*L (e i) (e j)
   calc
    L w w = L (∑ i:Fin n,w i • e i) (∑ j:Fin n,w j • e j) := by rw [← h16]
    _ = ∑ j:Fin n,w j*(∑ i:Fin n,w i*L (e i) (e j)) := by
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    _ = ∑ j:Fin n,∑ i:Fin n,w i*w j*L (e i) (e j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i:Fin n,∑ j:Fin n,w i*w j*L (e i) (e j) := Finset.sum_comm
  have hle1 : |h'' t| ≤ M0*‖w‖^2 := by
   rw [hexp]
   calc
    |∑ i:Fin n,∑ j:Fin n,w i*w j*φ i j (y+t • w)|
     ≤ ∑ i:Fin n,|∑ j:Fin n,w i*w j*φ i j (y+t • w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i:Fin n,∑ j:Fin n,|w i*w j*φ i j (y+t • w)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i:Fin n,∑ j:Fin n,Mij i j*‖w‖^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_mul]
      have hwi : |w i| ≤ ‖w‖ := by simpa [nab] using PiLp.norm_apply_le w i
      have hwj : |w j| ≤ ‖w‖ := by simpa [nab] using PiLp.norm_apply_le w j
      have hwij : |w i| * |w j| ≤ ‖w‖^2 := by
       rw [sq]; exact mul_le_mul hwi hwj (abs_nonneg _) (norm_nonneg w)
      calc
       |w i| * |w j| * |φ i j (y+t • w)|
        ≤ ‖w‖^2*Mij i j := mul_le_mul hwij (hMij i j _ h12) (abs_nonneg _) (sq_nonneg _)
       _ = Mij i j*‖w‖^2 := mul_comm _ _
    _ = M0*‖w‖^2 := by
      dsimp only [M0]; simp_rw [← Finset.sum_mul]
  linarith [mul_nonneg h11 (sq_nonneg ‖w‖)]
 have hres := q75 h14 hder_h' hc'' hM
 have h0:h 0 = f y := by simp [h]
 have hp:h 1 = f (y+w) := by simp [h]
 have hm:h (-1) = f (y - w) := by simp [h,sub_eq_add_neg]
 rw [h0,hp,hm] at hres
 linarith
lemma q108 {n:ℕ} {s R:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hR:0 ≤ R) {f:W n -> Q} (hf:ContDiff Q ∞ f) {B:Q} (hB:∀ y,|f y| ≤ B) :
  ∃ Cf:Q,0 ≤ Cf /\ ∀ y ∈ closedBall (0:W n) R,
   Integrable (fun w:W n => (f y - (f (y+w)+f (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) V /\
   |fractional s f y| ≤ Cf /\
   (∀ ε > (0:Q),|q102 s ε f y| ≤ Cf) /\
   Tendsto (fun k:ℕ => q102 s (1 / ((k:Q)+1)) f y) atTop (𝓝 (fractional s f y)) := by
 obtain ⟨M,hM0,hM⟩ := q107 hf hR
 have hB0:0 ≤ B := le_trans (abs_nonneg (f 0)) (hB 0)
 set Cf := normalization n s*(M*(q3 n / (2 - 2*s))+2*B*(q3 n / (2*s)))
 have hN := q8 hn hs0 hs1
 have hS := q86 hn
 have hCf0:0 ≤ Cf := by
  dsimp [Cf]
  exact mul_nonneg hN.le (add_nonneg (mul_nonneg hM0 (div_nonneg hS.le (by linarith)))
   (mul_nonneg (by positivity) (div_nonneg hS.le (by positivity))))
 refine ⟨Cf,hCf0,fun y hy => ?_⟩
 let G:W n -> Q := fun w => (f y - (f (y+w)+f (y - w)) / 2) / ‖w‖^((n:Q)+2*s)
 have h13:AEStronglyMeasurable G V :=
  Measurable.aestronglyMeasurable (by
   have hfc:Continuous f := hf.continuous
   dsimp [G]; fun_prop)
 have h19:IntegrableOn (fun w:W n => M*‖w‖^(2 - ((n:Q)+2*s)))
   (ball 0 1) V :=
  (q87 hn (by linarith) zero_lt_one).const_mul M
 have h21:∀ w ∈ ball (0:W n) 1,
   |G w| ≤ M*‖w‖^(2 - ((n:Q)+2*s)) := by
  intro w hw
  have hw1:‖w‖ < 1 := by simpa [mem_ball] using hw
  dsimp only [G]
  by_cases hw0:w = 0
  · subst hw0; simp; exact mul_nonneg hM0 (rp0 le_rfl _)
  ·
   have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw0
   rw [abs_div,aP (rpp hnw _)]
   have hpow:‖w‖^2 / ‖w‖^((n:Q)+2*s) = ‖w‖^(2 - ((n:Q)+2*s)) := by
    rw [show ‖w‖^2 = ‖w‖^(2:Q) by norm_cast,← rpow_sub hnw]
   rw [← hpow,← mul_div_assoc]
   exact div_le_div_of_nonneg_right (hM y hy w hw1.le) (rp0 hnw.le _)
 have h20:IntegrableOn G (ball 0 1) V :=
  h19.mono' h13.restrict
   (aem isOpen_ball.measurableSet fun w hw => by
    rw [nab]; exact h21 w hw)
 have h16:IntegrableOn (fun w:W n => (2*B)*‖w‖^(-((n:Q)+2*s)))
   (ball 0 1)ᶜ V :=
  (q88 hn (by linarith) zero_lt_one).const_mul (2*B)
 have h18:∀ w ∈ (ball (0:W n) 1)ᶜ,
   |G w| ≤ (2*B)*‖w‖^(-((n:Q)+2*s)) := by
  intro w hw
  have hw1:1 ≤ ‖w‖ := by simpa [mem_ball] using hw
  have hnw:0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
  dsimp only [G]
  rw [abs_div,aP (rpp hnw _),div_eq_mul_inv,← rpn hnw.le]
  refine mul_le_mul_of_nonneg_right ?_ (rp0 hnw.le _)
  have h1 := abs_le.mp (hB y); have h2 := abs_le.mp (hB (y+w)); have h3 := abs_le.mp (hB (y - w))
  rw [abs_le]; constructor <;> linarith
 have h17:IntegrableOn G (ball 0 1)ᶜ V :=
  h16.mono' h13.restrict
   (aem isOpen_ball.measurableSet.compl fun w hw => by
    rw [nab]; exact h18 w hw)
 have h12:Integrable G V := by
  rw [← integrableOn_univ,← Set.union_compl_self (ball (0:W n) 1)]
  exact h20.union h17
 have h14:normalization n s*∫ w,|G w| ≤ Cf := by
  have h22 := integral_add_compl (s := ball (0:W n) 1) isOpen_ball.measurableSet h12.abs
  have h1:∫ w in ball (0:W n) 1,|G w| ≤ M*(q3 n / (2 - 2*s)) := by
   calc
    ∫ w in ball (0:W n) 1,|G w|
     ≤ ∫ w in ball (0:W n) 1,M*‖w‖^(2 - ((n:Q)+2*s)) :=
      setIntegral_mono_on h20.abs h19 isOpen_ball.measurableSet h21
    _ = M*(q3 n*(1:Q)^((n:Q)+(2 - ((n:Q)+2*s))) /
       ((n:Q)+(2 - ((n:Q)+2*s)))) := by
      rw [icm,q97 hn (by linarith) zero_lt_one]
    _ = M*(q3 n / (2 - 2*s)) := by
      rw [one_rpow,mul_one,show (n:Q)+(2 - ((n:Q)+2*s)) = 2 - 2*s by ring]
  have h2:∫ w in (ball (0:W n) 1)ᶜ,|G w| ≤ 2*B*(q3 n / (2*s)) := by
   calc
    ∫ w in (ball (0:W n) 1)ᶜ,|G w|
     ≤ ∫ w in (ball (0:W n) 1)ᶜ,(2*B)*‖w‖^(-((n:Q)+2*s)) :=
      setIntegral_mono_on h17.abs h16 isOpen_ball.measurableSet.compl h18
    _ = (2*B)*(q3 n*(1:Q)^((n:Q)+-((n:Q)+2*s)) /
       (-((n:Q)+-((n:Q)+2*s)))) := by
      rw [icm,q98 hn (by linarith) zero_lt_one]
    _ = 2*B*(q3 n / (2*s)) := by
      rw [one_rpow,mul_one,show (n:Q)+-((n:Q)+2*s) = -(2*s) by ring,neg_neg]
  dsimp only [Cf]
  exact mul_le_mul_of_nonneg_left (by linarith) hN.le
 refine ⟨h12,?_,?_,?_⟩
 ·
  unfold fractional
  rw [abs_mul,aP hN]
  exact le_trans (mul_le_mul_of_nonneg_left (by simpa [nab] using norm_integral_le_integral_norm G) hN.le) h14
 ·
  intro ε _hε
  unfold q102
  rw [abs_mul,aP hN]
  have hle1 : |∫ w in (ball (0:W n) ε)ᶜ,G w| ≤ ∫ w,|G w| := by
   calc
    |∫ w in (ball (0:W n) ε)ᶜ,G w|
     ≤ ∫ w in (ball (0:W n) ε)ᶜ,|G w| := by
      simpa [nab] using
       norm_integral_le_integral_norm
        (μ := V.restrict (ball (0:W n) ε)ᶜ) G
    _ ≤ ∫ w,|G w| :=
      setIntegral_le_integral h12.abs (ae_of_all _ fun w => abs_nonneg (G w))
  exact le_trans (mul_le_mul_of_nonneg_left hle1 hN.le) h14
 ·
  unfold q102 fractional
  refine Tendsto.const_mul _ ?_
  have hev:(fun k:ℕ => ∫ w in (ball (0:W n) (1 / ((k:Q)+1)))ᶜ,G w) =
    fun k:ℕ => ∫ w:W n,(ball (0:W n) (1 / ((k:Q)+1)))ᶜ.indicator G w := by
   ext k; rw [integral_indicator isOpen_ball.measurableSet.compl]
  rw [hev]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖G w‖)
   (fun k => h13.indicator isOpen_ball.measurableSet.compl)
   h12.norm
   (fun k => ae_of_all _ fun w => by
    by_cases h:w ∈ (ball (0:W n) (1 / ((k:Q)+1)))ᶜ
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; simp)
   ?_
  have h11:({(0:W n)}:Set (W n))ᶜ ∈ ae V := by
   rw [mem_ae_iff,compl_compl]
   have:Nontrivial (W n) :=
    ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
   exact measure_singleton 0
  filter_upwards [h11] with w hw
  have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw
  have h15:∀ᶠ k:ℕ in atTop,1 / ((k:Q)+1) ≤ ‖w‖ := by
   have hinf:Tendsto (fun k:ℕ => (k:Q)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
   exact (tendsto_const_nhds.div_atTop hinf).eventually (ge_mem_nhds hnw)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h15] with k hk
  have hmem:w ∈ (ball (0:W n) (1 / ((k:Q)+1)))ᶜ := by
   simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt]; exact hk
  exact (indicator_of_mem hmem G).symm
lemma q109 {n:ℕ} {s ρ ε:Q} (hn:1 ≤ n) (hs0:0 < s) (_hs1:s < 1)
  (hρ:0 < ρ) (hε:0 < ε) {f:W n -> Q} (hfc:Continuous f) {B:Q} (hB:∀ y,|f y| ≤ B) :
  ∫ y:W n,psi s ρ y*q102 s ε f y =
   ∫ y:W n,f y*q102 s ε (psi s ρ) y := by
 have hB0:0 ≤ B := le_trans (abs_nonneg (f 0)) (hB 0)
 let K:W n -> Q := fun w => ‖w‖^(-((n:Q)+2*s))
 have h13:IntegrableOn K (ball (0:W n) ε)ᶜ V :=
  q88 (α := -((n:Q)+2*s)) hn (by linarith) hε
 have h19:Integrable (psi (n := n) s ρ) V := by
  have h22:psi s ρ = (ball (0:W n) ρ).indicator (psi s ρ) := by
   ext y; by_cases h:y ∈ ball (0:W n) ρ
   · rw [indicator_of_mem h]
   · rw [indicator_of_notMem h,q91 hs0 hρ (by simpa [mem_ball] using h)]
  rw [h22,integrable_indicator_iff isOpen_ball.measurableSet]
  refine (integrableOn_const (C := (ρ^2)^s) (hs := measure_ball_lt_top.ne)).mono'
   (Measurable.aestronglyMeasurable (by unfold psi; fun_prop))
   (aem isOpen_ball.measurableSet fun y _ => by
    rw [nab,aN (q92 s ρ y)]
    unfold psi
    exact rpow_le_rpow (le_max_left _ _) (max_le (sq_nonneg ρ) (by nlinarith [sq_nonneg ‖y‖])) hs0.le)
 have h11:Integrable (fun p:W n × W n =>
   psi s ρ p.1*(f p.1 - (f (p.1+p.2)+f (p.1 - p.2)) / 2)*K p.2)
   (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) := by
  have hdom:Integrable (fun p:W n × W n => (2*B*psi s ρ p.1)*K p.2)
    (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) :=
   (h19.const_mul (2*B)).mul_prod h13
  refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [psi,K]; fun_prop))
   (ae_of_all _ fun p => ?_)
  rw [nab,abs_mul,abs_mul,aN (q92 s ρ p.1),
   aN (rp0 (norm_nonneg p.2) _)]
  have h1 := abs_le.mp (hB p.1); have h2 := abs_le.mp (hB (p.1+p.2)); have h3 := abs_le.mp (hB (p.1 - p.2))
  have hfbd : |f p.1 - (f (p.1+p.2)+f (p.1 - p.2)) / 2| ≤ 2*B := by
   rw [abs_le]; constructor <;> linarith
  calc
   psi s ρ p.1 * |f p.1 - (f (p.1+p.2)+f (p.1 - p.2)) / 2| * K p.2
    ≤ psi s ρ p.1*(2*B)*K p.2 :=
     mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfbd (q92 s ρ p.1))
      (rp0 (norm_nonneg p.2) _)
   _ = 2*B*psi s ρ p.1*K p.2 := by ring
 have h12:Integrable (fun p:W n × W n =>
   f p.1*(psi s ρ p.1 - (psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2)) / 2)*K p.2)
   (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) := by
  have hp0:Integrable (fun p:W n × W n => (B*psi s ρ p.1)*K p.2)
    (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) :=
   (h19.const_mul B).mul_prod h13
  have h14:∀ c:Q,Integrable (fun p:W n × W n => (B*psi s ρ (p.1+c • p.2))*K p.2)
    (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) := fun c => by
   have h17:AEStronglyMeasurable (fun p:W n × W n => (B*psi s ρ (p.1+c • p.2))*K p.2)
     (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) :=
    Measurable.aestronglyMeasurable (by dsimp [psi,K]; fun_prop)
   refine ⟨h17,?_⟩
   rw [hasFiniteIntegral_iff_ofReal
    (f := fun p:W n × W n => B*psi s ρ (p.1+c • p.2)*K p.2)
    (ae_of_all _ fun p => mul_nonneg (mul_nonneg hB0 (q92 s ρ _)) (rp0 (norm_nonneg p.2) _)),
    lintegral_prod_symm _ (Measurable.ennreal_ofReal (by dsimp [psi,K]; fun_prop)).aemeasurable]
   have h16:∀ w:W n,
     (∫⁻ y:W n,ENNReal.ofReal (B*psi s ρ (y+c • w)*K w)) =
      ENNReal.ofReal (K w)*∫⁻ y:W n,ENNReal.ofReal (B*psi s ρ y) := fun w => by
    have hmul:∀ y:W n,ENNReal.ofReal (B*psi s ρ (y+c • w)*K w) =
      ENNReal.ofReal (K w)*ENNReal.ofReal (B*psi s ρ (y+c • w)) := fun y => by
     rw [mul_comm,ENNReal.ofReal_mul (rp0 (norm_nonneg w) _)]
    simp_rw [hmul]
    rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by dsimp [psi]; fun_prop)),
     lintegral_add_right_eq_self (fun y => ENNReal.ofReal (B*psi s ρ y)) (c • w)]
   simp_rw [h16]
   rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by dsimp [K]; fun_prop))]
   have h1:(∫⁻ w in (ball (0:W n) ε)ᶜ,ENNReal.ofReal (K w)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal h13
     (ae_of_all _ fun w => rp0 (norm_nonneg w) _)]
    exact ENNReal.ofReal_lt_top
   have h2:(∫⁻ y:W n,ENNReal.ofReal (B*psi s ρ y)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h19.const_mul B)
     (ae_of_all _ fun y => mul_nonneg hB0 (q92 s ρ y))]
    exact ENNReal.ofReal_lt_top
   exact ENNReal.mul_lt_top h1 h2
  have hdom:Integrable (fun p:W n × W n =>
    (B*psi s ρ p.1)*K p.2 +
     ((B*psi s ρ (p.1+(1:Q) • p.2))*K p.2+(B*psi s ρ (p.1+(-1:Q) • p.2))*K p.2))
    (V.prod (V.restrict (ball (0:W n) ε)ᶜ)) :=
   hp0.add ((h14 1).add (h14 (-1)))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [psi,K]; fun_prop))
   (ae_of_all _ fun p => ?_)
  rw [nab,abs_mul,abs_mul,aN (rp0 (norm_nonneg p.2) _)]
  have htri : |psi s ρ p.1 - (psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2)) / 2| ≤
    psi s ρ p.1+psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2) := by
   have hnn1 := q92 s ρ p.1; have hnn2 := q92 s ρ (p.1+p.2); have hnn3 := q92 s ρ (p.1 - p.2)
   rw [abs_le]; constructor <;> linarith
  have h18 : |f p.1| * |psi s ρ p.1 - (psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2)) / 2| ≤
    B*(psi s ρ p.1+psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2)) :=
   mul_le_mul (hB p.1) htri (abs_nonneg _) hB0
  have h1:p.1+(1:Q) • p.2 = p.1+p.2 := by simp
  have h2:p.1+(-1:Q) • p.2 = p.1 - p.2 := by simp [sub_eq_add_neg]
  rw [h1,h2]
  calc
   |f p.1| * |psi s ρ p.1 - (psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2)) / 2| * K p.2
    ≤ B*(psi s ρ p.1+psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2))*K p.2 :=
     mul_le_mul_of_nonneg_right h18 (rp0 (norm_nonneg p.2) _)
   _ = B*psi s ρ p.1*K p.2+(B*psi s ρ (p.1+p.2)*K p.2+B*psi s ρ (p.1 - p.2)*K p.2) := by ring
 unfold q102
 have h15:∀ (a:Q) (w:W n),a / ‖w‖^((n:Q)+2*s) = a*K w := fun a w => by
  dsimp [K]; rw [div_eq_mul_inv,← rpn (norm_nonneg w)]
 have hlhs:∫ y:W n,psi s ρ y*(normalization n s *
    ∫ w in (ball (0:W n) ε)ᶜ,(f y - (f (y+w)+f (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) =
   normalization n s*∫ y:W n,∫ w in (ball (0:W n) ε)ᶜ,
    psi s ρ y*(f y - (f (y+w)+f (y - w)) / 2)*K w := by
  rw [← icm]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_assoc,mul_comm (psi s ρ y) (normalization n s),mul_assoc]
  congr 1
  rw [← icm]
  exact sIc isOpen_ball.measurableSet.compl fun w _ => by
   rw [h15]; ring
 have hrhs:∫ y:W n,f y*(normalization n s *
    ∫ w in (ball (0:W n) ε)ᶜ,(psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)) =
   normalization n s*∫ y:W n,∫ w in (ball (0:W n) ε)ᶜ,
    f y*(psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2)*K w := by
  rw [← icm]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_assoc,mul_comm (f y) (normalization n s),mul_assoc]
  congr 1
  rw [← icm]
  exact sIc isOpen_ball.measurableSet.compl fun w _ => by
   rw [h15]; ring
 rw [hlhs,hrhs]; congr 1
 rw [integral_integral_swap h11]
 conv_rhs => rw [integral_integral_swap h12]
 refine sIc isOpen_ball.measurableSet.compl fun w _ => ?_
 simp_rw [integral_mul_const]
 congr 1
 have huf0:Integrable (fun y:W n => psi s ρ y*f y) V :=
  (h19.const_mul B).mono' (Measurable.aestronglyMeasurable (by dsimp [psi]; fun_prop))
   (ae_of_all _ fun y => by
    rw [nab,abs_mul,aN (q92 s ρ y),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y) (q92 s ρ y))
 have hufp:Integrable (fun y:W n => psi s ρ y*f (y+w)) V :=
  (h19.const_mul B).mono' (Measurable.aestronglyMeasurable (by dsimp [psi]; fun_prop))
   (ae_of_all _ fun y => by
    rw [nab,abs_mul,aN (q92 s ρ y),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (y+w)) (q92 s ρ y))
 have hufm:Integrable (fun y:W n => psi s ρ y*f (y - w)) V :=
  (h19.const_mul B).mono' (Measurable.aestronglyMeasurable (by dsimp [psi]; fun_prop))
   (ae_of_all _ fun y => by
    rw [nab,abs_mul,aN (q92 s ρ y),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (y - w)) (q92 s ρ y))
 have h21:∫ y:W n,psi s ρ y*f (y+w) = ∫ y:W n,f y*psi s ρ (y - w) := by
  rw [← integral_sub_right_eq_self (fun y => psi s ρ y*f (y+w)) w]
  congr 1; ext y; rw [sub_add_cancel,mul_comm]
 have h20:∫ y:W n,psi s ρ y*f (y - w) = ∫ y:W n,f y*psi s ρ (y+w) := by
  rw [← integral_add_right_eq_self (fun y => psi s ρ y*f (y - w)) w]
  congr 1; ext y; rw [add_sub_cancel_right,mul_comm]
 have hfup:Integrable (fun y:W n => f y*psi s ρ (y+w)) V := by
  have heq:(fun y:W n => f y*psi s ρ (y+w)) = fun y => psi s ρ (y+w)*f ((y+w) - w) := by
   ext y; rw [add_sub_cancel_right,mul_comm]
  rw [heq]; exact hufm.comp_add_right w
 have hfum:Integrable (fun y:W n => f y*psi s ρ (y - w)) V := by
  have heq:(fun y:W n => f y*psi s ρ (y - w)) = fun y => psi s ρ (y - w)*f ((y - w)+w) := by
   ext y; rw [sub_add_cancel,mul_comm]
  rw [heq]; exact hufp.comp_sub_right w
 have h1:∀ y:W n,psi s ρ y*(f y - (f (y+w)+f (y - w)) / 2) =
   psi s ρ y*f y - ((1 / 2:Q)*(psi s ρ y*f (y+w))+(1 / 2:Q)*(psi s ρ y*f (y - w))) := fun y => by ring
 have h2:∀ y:W n,f y*(psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2) =
   psi s ρ y*f y - ((1 / 2:Q)*(f y*psi s ρ (y+w))+(1 / 2:Q)*(f y*psi s ρ (y - w))) := fun y => by ring
 simp_rw [h1,h2]
 have hi1:Integrable (fun y:W n => (1 / 2:Q)*(psi s ρ y*f (y+w)) +
   (1 / 2:Q)*(psi s ρ y*f (y - w))) V :=
  (hufp.const_mul (1 / 2)).add (hufm.const_mul (1 / 2))
 have hi2:Integrable (fun y:W n => (1 / 2:Q)*(f y*psi s ρ (y+w)) +
   (1 / 2:Q)*(f y*psi s ρ (y - w))) V :=
  (hfup.const_mul (1 / 2)).add (hfum.const_mul (1 / 2))
 rw [integral_sub huf0 hi1,integral_sub huf0 hi2,
  integral_add (hufp.const_mul (1 / 2)) (hufm.const_mul (1 / 2)),
  integral_add (hfup.const_mul (1 / 2)) (hfum.const_mul (1 / 2)),
  icm,icm,
  icm,icm,
  h21,h20]
 ring
lemma q110 {n:ℕ} {s ρ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hρ:0 < ρ) {f:W n -> Q} (hf:ContDiff Q ∞ f) {B:Q} (hB:∀ y,|f y| ≤ B) :
  (∫ y in ball (0:W n) ρ,(ρ^2 - ‖y‖^2)^s*fractional s f y) =
   q2 n s*(∫ y in ball (0:W n) ρ,f y) -
   normalization n s*(∫ y in {y:W n | ρ < ‖y‖},f y*q73 s ρ y) := by
 have hB0:0 ≤ B := le_trans (abs_nonneg (f 0)) (hB 0)
 have hfc:Continuous f := hf.continuous
 have h22:MeasurableSet ({y:W n | ρ < ‖y‖}) :=
  measurableSet_lt measurable_const measurable_norm
 let ε:ℕ -> Q := fun k => 1 / ((k:Q)+1)
 have hε_pos:∀ k:ℕ,0 < ε k := fun k => by dsimp [ε]; positivity
 obtain ⟨Cf,hCf0,hCf⟩ := q108 hn hs0 hs1 hρ.le hf hB
 have h31:∀ k:ℕ,AEStronglyMeasurable (q102 s (ε k) f) V := fun k => by
  unfold q102
  refine AEStronglyMeasurable.const_mul ?_ _
  exact (Measurable.aestronglyMeasurable (f := fun p:W n × W n =>
   (f p.1 - (f (p.1+p.2)+f (p.1 - p.2)) / 2) / ‖p.2‖^((n:Q)+2*s)) (by fun_prop)).integral_prod_right'
 have h19:∀ k:ℕ,
   ∫ y:W n,psi s ρ y*q102 s (ε k) f y =
    ∫ y in ball (0:W n) ρ,(ρ^2 - ‖y‖^2)^s*q102 s (ε k) f y := by
  intro k
  rw [← integral_indicator isOpen_ball.measurableSet]
  congr 1; ext y
  by_cases h:y ∈ ball (0:W n) ρ
  · rw [indicator_of_mem h,q90 (by simpa [mem_ball] using h)]
  · rw [indicator_of_notMem h,q91 hs0 hρ (by simpa [mem_ball] using h),zero_mul]
 have h20:Tendsto (fun k:ℕ => ∫ y:W n,psi s ρ y*q102 s (ε k) f y) atTop
   (𝓝 (∫ y in ball (0:W n) ρ,(ρ^2 - ‖y‖^2)^s*fractional s f y)) := by
  simp_rw [h19]
  refine tendsto_integral_of_dominated_convergence (fun _ => (ρ^2)^s*Cf)
   (fun k => (Measurable.aestronglyMeasurable (by fun_prop)).mul (h31 k).restrict)
   (integrableOn_const (hs := measure_ball_lt_top.ne))
   (fun k => aem isOpen_ball.measurableSet fun y hy => by
    have h36:‖y‖ < ρ := by simpa [mem_ball] using hy
    have h34:y ∈ closedBall (0:W n) ρ := by simpa [mem_closedBall] using h36.le
    rw [nab,abs_mul,aN (rp0 (by nlinarith [norm_nonneg y]) _)]
    exact mul_le_mul (rpow_le_rpow (by nlinarith [norm_nonneg y]) (by nlinarith [norm_nonneg y]) hs0.le)
     ((hCf y h34).2.2.1 (ε k) (hε_pos k)) (abs_nonneg _) (rp0 (sq_nonneg ρ) _))
   (aem isOpen_ball.measurableSet fun y hy => by
    have h34:y ∈ closedBall (0:W n) ρ := by
     simp only [mem_ball,mem_closedBall,dist_zero_right] at hy ⊢; exact hy.le
    exact (hCf y h34).2.2.2.const_mul _)
 have h32:∀ k:ℕ,AEStronglyMeasurable (q102 s (ε k) (psi s ρ)) V := fun k => by
  unfold q102
  refine AEStronglyMeasurable.const_mul ?_ _
  exact (Measurable.aestronglyMeasurable (f := fun p:W n × W n =>
   (psi s ρ p.1 - (psi s ρ (p.1+p.2)+psi s ρ (p.1 - p.2)) / 2) / ‖p.2‖^((n:Q)+2*s))
   (by unfold psi; fun_prop)).integral_prod_right'
 obtain ⟨C,hC0,hC⟩ := q104 hn hs0 hs1 hρ
 have h14 := q105 hn hs0 hs1 hρ
 have h16 := q103 hn hs0 hs1 hρ
 have h24:∀ k:ℕ,IntegrableOn (fun y:W n => f y*q102 s (ε k) (psi s ρ) y)
   (ball 0 ρ) V := fun k =>
  (h16.const_mul (B*C)).mono'
   (hfc.aestronglyMeasurable.restrict.mul (h32 k).restrict)
   (aem isOpen_ball.measurableSet fun y hy => by
    have h36:‖y‖ < ρ := by simpa [mem_ball] using hy
    rw [nab,abs_mul,mul_assoc]
    exact mul_le_mul (hB y) (hC (ε k) (hε_pos k) y h36) (abs_nonneg _) hB0)
 have h26:∀ k:ℕ,IntegrableOn (fun y:W n => f y*q102 s (ε k) (psi s ρ) y)
   {y:W n | ρ < ‖y‖} V := fun k =>
  (h14.const_mul (B*normalization n s)).mono'
   (hfc.aestronglyMeasurable.restrict.mul (h32 k).restrict)
   (aem h22 fun y hy => by
    rw [nab,abs_mul,mul_assoc]
    exact mul_le_mul (hB y) (q106 hn hs0 hs1 hρ (hε_pos k) hy).1 (abs_nonneg _) hB0)
 have h15 := q95 hn ρ
 have h28:∀ k:ℕ,
   ∫ y:W n,f y*q102 s (ε k) (psi s ρ) y =
    (∫ y in ball (0:W n) ρ,f y*q102 s (ε k) (psi s ρ) y) +
    (∫ y in {y:W n | ρ < ‖y‖},f y*q102 s (ε k) (psi s ρ) y) := fun k => by
  have htot:Integrable (fun y:W n => f y*q102 s (ε k) (psi s ρ) y) V := by
   rw [← integrableOn_univ,← Set.union_compl_self (ball (0:W n) ρ)]
   exact (h24 k).union ((h26 k).congr_set_ae h15.symm)
  have hset := setIntegral_congr_set
   (f := fun y:W n => f y*q102 s (ε k) (psi s ρ) y) h15
  rw [← integral_add_compl (s := ball (0:W n) ρ) isOpen_ball.measurableSet htot,
   show (∫ x in (ball (0:W n) ρ)ᶜ,f x*q102 s (ε k) (psi s ρ) x) =
    ∫ x in {y:W n | ρ < ‖y‖},f x*q102 s (ε k) (psi s ρ) x from hset.symm]
 have h25:Tendsto (fun k:ℕ =>
    ∫ y in ball (0:W n) ρ,f y*q102 s (ε k) (psi s ρ) y) atTop
   (𝓝 (q2 n s*∫ y in ball (0:W n) ρ,f y)) := by
  have h21:q2 n s*∫ y in ball (0:W n) ρ,f y =
    ∫ y in ball (0:W n) ρ,f y*q2 n s := by
   rw [integral_mul_const,mul_comm]
  rw [h21]
  refine tendsto_integral_of_dominated_convergence (fun y => B*C*(ρ - ‖y‖)^(-s))
   (fun k => hfc.aestronglyMeasurable.restrict.mul (h32 k).restrict)
   (h16.const_mul (B*C))
   (fun k => aem isOpen_ball.measurableSet fun y hy => by
    have h36:‖y‖ < ρ := by simpa [mem_ball] using hy
    rw [nab,abs_mul,mul_assoc]
    exact mul_le_mul (hB y) (hC (ε k) (hε_pos k) y h36) (abs_nonneg _) hB0)
   (aem isOpen_ball.measurableSet fun y hy => ?_)
  have h36:‖y‖ < ρ := by simpa [mem_ball] using hy
  rw [← q94 hn hs0 hs1 hρ h36]
  refine Tendsto.const_mul (f y) ?_
  set d := ρ - ‖y‖
  have hd:0 < d := by dsimp [d]; linarith
  have hd2:0 < d / 2 := half_pos hd
  let G:W n -> Q := fun w =>
   (psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2) / ‖w‖^((n:Q)+2*s)
  have h13:AEStronglyMeasurable G V :=
   Measurable.aestronglyMeasurable (by dsimp [G,psi]; fun_prop)
  have h12:Integrable G V := by
   set C0 := (2*s*(1 - s)*(ρ / 2)^(s - 2)*ρ^2+s*(ρ / 2)^(s - 1)*ρ)*d^(s - 2)
   have h23:IntegrableOn G (ball 0 (d / 2)) V :=
    ((q87 (α := 2 - ((n:Q)+2*s)) hn (by linarith) hd2).const_mul C0).mono' h13.restrict
     (aem isOpen_ball.measurableSet fun w hw => by
      have h33:‖w‖ < d / 2 := by simpa [mem_ball] using hw
      dsimp only [G]
      by_cases hw0:w = 0
      · subst hw0; simp; exact mul_nonneg (by dsimp [C0]; positivity) (rp0 le_rfl _)
      ·
       have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw0
       rw [nab,abs_div,aP (rpp hnw _)]
       have hpow:‖w‖^2 / ‖w‖^((n:Q)+2*s) = ‖w‖^(2 - ((n:Q)+2*s)) := by
        rw [show ‖w‖^2 = ‖w‖^(2:Q) by norm_cast,← rpow_sub hnw]
       rw [← hpow,← mul_div_assoc]
       exact div_le_div_of_nonneg_right (q93 hs0 hs1 hρ h36 h33.le)
        (rp0 hnw.le _))
   have hfar:IntegrableOn G (ball 0 (d / 2))ᶜ V :=
    ((q88 (α := -((n:Q)+s)) hn (by linarith) hd2).const_mul ((4*ρ)^s)).mono' h13.restrict
     (aem isOpen_ball.measurableSet.compl fun w hw => by
      have hnw:0 < ‖w‖ := lt_of_lt_of_le hd2 (by simpa [mem_ball] using hw)
      dsimp only [G]
      rw [nab,abs_div,aP (rpp hnw _)]
      have hp := q101 hs0 hs1 hρ h36 w
      have hm := q101 hs0 hs1 hρ h36 (-w)
      rw [norm_neg,← sub_eq_add_neg] at hm
      have havg : |psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2| ≤ (4*ρ)^s*‖w‖^s := by
       have heq:psi s ρ y - (psi s ρ (y+w)+psi s ρ (y - w)) / 2 =
         ((psi s ρ y - psi s ρ (y+w))+(psi s ρ y - psi s ρ (y - w))) / 2 := by ring
       rw [heq,abs_div,aP (by norm_num:(0:Q) < 2)]
       linarith [abs_add_le (psi s ρ y - psi s ρ (y+w)) (psi s ρ y - psi s ρ (y - w))]
      have hpow:‖w‖^s / ‖w‖^((n:Q)+2*s) = ‖w‖^(-((n:Q)+s)) := by
       rw [← rpow_sub hnw]; congr 1; ring
      rw [← hpow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right havg (rp0 hnw.le _))
   rw [← integrableOn_univ,← Set.union_compl_self (ball (0:W n) (d / 2))]
   exact h23.union hfar
  unfold q102 fractional
  refine Tendsto.const_mul _ ?_
  have hev:(fun k:ℕ => ∫ w in (ball (0:W n) (ε k))ᶜ,G w) =
    fun k:ℕ => ∫ w:W n,(ball (0:W n) (ε k))ᶜ.indicator G w := by
   ext k; rw [integral_indicator isOpen_ball.measurableSet.compl]
  rw [hev]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖G w‖)
   (fun k => h13.indicator isOpen_ball.measurableSet.compl) h12.norm
   (fun k => ae_of_all _ fun w => by
    by_cases h:w ∈ (ball (0:W n) (ε k))ᶜ
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; simp) ?_
  have h11:({(0:W n)}:Set (W n))ᶜ ∈ ae V := by
   rw [mem_ae_iff,compl_compl]
   have:Nontrivial (W n) :=
    ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
   exact measure_singleton 0
  filter_upwards [h11] with w hw
  have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw
  have h17:∀ᶠ k:ℕ in atTop,ε k ≤ ‖w‖ := by
   have hinf:Tendsto (fun k:ℕ => (k:Q)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
   exact (tendsto_const_nhds.div_atTop hinf).eventually (ge_mem_nhds hnw)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h17] with k hk
  have hmem:w ∈ (ball (0:W n) (ε k))ᶜ := by
   simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt]; exact hk
  exact (indicator_of_mem hmem G).symm
 have h27:Tendsto (fun k:ℕ =>
    ∫ y in {y:W n | ρ < ‖y‖},f y*q102 s (ε k) (psi s ρ) y) atTop
   (𝓝 (-(normalization n s*∫ y in {y:W n | ρ < ‖y‖},f y*q73 s ρ y))) := by
  have h21:-(normalization n s*∫ y in {y:W n | ρ < ‖y‖},f y*q73 s ρ y) =
    ∫ y in {y:W n | ρ < ‖y‖},f y*(-(normalization n s*q73 s ρ y)) := by
   rw [← icm,← integral_neg]
   congr 1; ext y; ring
  rw [h21]
  refine tendsto_integral_of_dominated_convergence (fun y => B*normalization n s*q73 s ρ y)
   (fun k => hfc.aestronglyMeasurable.restrict.mul (h32 k).restrict)
   (h14.const_mul (B*normalization n s))
   (fun k => aem h22 fun y hy => by
    rw [nab,abs_mul,mul_assoc]
    exact mul_le_mul (hB y) (q106 hn hs0 hs1 hρ (hε_pos k) hy).1 (abs_nonneg _) hB0)
   (aem h22 fun y hy => ?_)
  have h35:0 < ‖y‖ - ρ := sub_pos.mpr hy
  have h18:∀ᶠ k:ℕ in atTop,ε k < ‖y‖ - ρ := by
   have hinf:Tendsto (fun k:ℕ => (k:Q)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
   exact (tendsto_const_nhds.div_atTop hinf).eventually (gt_mem_nhds h35)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h18] with k hk
  rw [(q106 hn hs0 hs1 hρ (hε_pos k) hy).2 hk]
 have h29:Tendsto (fun k:ℕ => ∫ y:W n,f y*q102 s (ε k) (psi s ρ) y) atTop
   (𝓝 (q2 n s*(∫ y in ball (0:W n) ρ,f y) -
    normalization n s*(∫ y in {y:W n | ρ < ‖y‖},f y*q73 s ρ y))) := by
  simp_rw [h28]
  simpa [sub_eq_add_neg] using h25.add h27
 have h30:∀ k:ℕ,
   ∫ y:W n,psi s ρ y*q102 s (ε k) f y =
    ∫ y:W n,f y*q102 s (ε k) (psi s ρ) y :=
  fun k => q109 hn hs0 hs1 hρ (hε_pos k) hfc hB
 simp_rw [h30] at h20
 exact tendsto_nhds_unique h20 h29
private lemma q111 {n:ℕ} (hn:1 ≤ n) :
  ({(0:W n)}:Set (W n))ᶜ ∈ ae (V:Measure (W n)) := by
 rw [mem_ae_iff,compl_compl]
 have:Nontrivial (W n) :=
  ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
 exact measure_singleton 0
private lemma q112 {n:ℕ} {r:Q} (hr:0 < r) :
  (fun u:W n => r • u) '' unitBall n = ball (0:W n) r := by
 ext y; constructor
 ·
  rintro ⟨u,hu,rfl⟩
  simp only [unitBall,mem_ball,dist_zero_right] at hu ⊢
  rw [norm_smul,nnn hr.le]; nlinarith
 ·
  intro hy
  simp only [mem_ball,dist_zero_right] at hy
  refine ⟨r⁻¹ • y,?_,smul_inv_smul₀ hr.ne' y⟩
  simp only [unitBall,mem_ball,dist_zero_right,norm_smul,
   nnn (inv_nonneg.mpr hr.le)]
  rw [inv_mul_lt_iff₀ hr,mul_one]; exact hy
private lemma q113 {n:ℕ} {r:Q} (hr:0 < r) :
  (V:Measure (W n)).real (ball (0:W n) r) =
   r^n*(V:Measure (W n)).real (unitBall n) := by
 have h1 := q96 hr (q54 n) (fun _ => (1:Q))
 rw [q112 hr] at h1
 simpa [setIntegral_const] using h1
private lemma q114 {n:ℕ} (hn:1 ≤ n) {a b:Q} (ha:0 < a) (hab:a < b) :
  ∫ ρ in Ioo a b,ρ^(-((n:Q)+1)) = (a^(-(n:Q)) - b^(-(n:Q))) / (n:Q) := by
 rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le,
  integral_rpow (Or.inr ⟨by linarith [show (1:Q) ≤ n by exact_mod_cast hn],
   fun h0 => by rw [Set.uIcc_of_le hab.le] at h0; linarith [h0.1]⟩),
  show -((n:Q)+1)+1 = -(n:Q) by ring]
 have hn0:(n:Q) ≠ 0 := by positivity
 field_simp [hn0]; ring
private lemma q115 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {y:W n} (hy:1 < ‖y‖):0 ≤ poisson s (0:W n) y := by
 unfold poisson
 have := q5 hn; have := q7 hs0 hs1
 have:0 < ‖y‖^2 - 1 := by nlinarith
 simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow]
 positivity
private lemma q116 {n:ℕ} (s ρ:Q) (y:W n):0 ≤ q73 s ρ y :=
 setIntegral_nonneg isOpen_ball.measurableSet fun z hz => by
  have:‖z‖ < ρ := by simpa [mem_ball] using hz
  exact div_nonneg (rp0 (by nlinarith [norm_nonneg z]) _) (rp0 (norm_nonneg _) _)
private lemma q117 {n:ℕ} {s ρ:Q} (hρ:0 < ρ) (u:W n) :
  q73 s ρ (ρ • u) = q73 s 1 u := by
 unfold q73
 rw [← q112 hρ,q96 hρ (q54 n),← icm]
 refine sIc (q54 n) fun w hw => ?_
 have hw1:‖w‖ < 1 := by simpa [unitBall,mem_ball] using hw
 rw [← smul_sub,norm_smul,norm_smul,nnn hρ.le,mul_pow,
  show ρ^2 - ρ^2*‖w‖^2 = ρ^2*(1 - ‖w‖^2) by ring,
  mul_rpow (sq_nonneg ρ) (by nlinarith [norm_nonneg w]),
  mul_rpow hρ.le (norm_nonneg (u - w)),
  show (ρ^2)^s = ρ^(2*s) by rw [show ρ^2 = ρ^(2:Q) by norm_cast,← rpm hρ.le],
  ← rpow_natCast ρ n,one_pow]
 have h11:ρ^(n:Q)*ρ^(2*s) / ρ^((n:Q)+2*s) = 1 := by
  rw [← rpa hρ,div_self (rpp hρ _).ne']
 have hne:ρ^((n:Q)+2*s) ≠ 0 := (rpp hρ _).ne'
 calc
  ρ^(n:Q)*(ρ^(2*s)*(1 - ‖w‖^2)^s / (ρ^((n:Q)+2*s)*‖u - w‖^((n:Q)+2*s)))
   = (ρ^(n:Q)*ρ^(2*s) / ρ^((n:Q)+2*s)) *
     ((1 - ‖w‖^2)^s / ‖u - w‖^((n:Q)+2*s)) := by field_simp [hne]
  _ = (1 - ‖w‖^2)^s / ‖u - w‖^((n:Q)+2*s) := by rw [h11,one_mul]
private lemma q118 {n:ℕ} (s:Q) :
  Measurable (fun p:Q × W n => q73 s p.1 p.2) := by
 have hrew:(fun p:Q × W n => q73 s p.1 p.2) = fun p =>
   ∫ w:W n,(unitBall n).indicator
    (fun z => if 0 < p.1 then (1 - ‖z‖^2)^s / ‖(p.1⁻¹ • p.2) - z‖^((n:Q)+2*s) else 0) w := by
  ext ⟨ρ,y⟩
  by_cases hρ:0 < ρ
  ·
   conv_lhs => rw [← smul_inv_smul₀ hρ.ne' y,q117 hρ]
   unfold q73
   rw [← integral_indicator isOpen_ball.measurableSet]
   congr 1; ext w; by_cases hw:w ∈ unitBall n <;> simp [unitBall,Set.indicator,hρ]
  ·
   push Not at hρ
   unfold q73; rw [Metric.ball_eq_empty.mpr hρ,setIntegral_empty]
   symm; refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
   by_cases hw:w ∈ unitBall n <;> simp [Set.indicator,hw,not_lt.mpr hρ]
 rw [hrew]
 have hj:Measurable (fun q:(Q × W n) × W n =>
   (unitBall n).indicator
    (fun z => if 0 < q.1.1 then (1 - ‖z‖^2)^s / ‖(q.1.1⁻¹ • q.1.2) - z‖^((n:Q)+2*s) else 0) q.2) :=
  (Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
   (by fun_prop) measurable_const).indicator (measurable_snd (q54 n))
 exact hj.stronglyMeasurable.integral_prod_right.measurable
private lemma q119 {n:ℕ} {s r a:Q} (hs0:0 < s) (hs1:s < 1)
  (hr0:0 < r) (hra:r ≤ a) (_ha1:a < 1) :
  IntegrableOn (fun ρ:Q => (ρ^2 - r^2)^(s - 1) / ρ^(n - 1)) (Ioo a 1) V := by
 have h0:IntervalIntegrable (fun x:Q => x^(s - 1)) V (a - a) (1 - a) :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)
 have h11:IntegrableOn (fun ρ:Q => (ρ - a)^(s - 1)) (Ioo a 1) V :=
  ((by simpa using h0.comp_sub_right a:IntervalIntegrable (fun ρ:Q => (ρ - a)^(s - 1)) V a 1).1).mono_set
   Ioo_subset_Ioc_self
 refine (h11.const_mul ((2*r)^(s - 1) / r^(n - 1))).mono'
  (Measurable.aestronglyMeasurable (by fun_prop)) ?_
 filter_upwards [ae_restrict_mem mIoo] with ρ hρ
 have hρa:0 < ρ - a := sub_pos.mpr hρ.1
 have hρr:0 < ρ^2 - r^2 := by nlinarith [hρ.1]
 have hρ0:0 < ρ := lt_trans (lt_of_lt_of_le hr0 hra) hρ.1
 have hpow:(ρ^2 - r^2)^(s - 1) ≤ (2*r)^(s - 1)*(ρ - a)^(s - 1) := by
  rw [← mul_rpow (by positivity) hρa.le]
  exact rpnp (by positivity) (by nlinarith [hρ.1]) (by linarith)
 rw [nab,aN (by positivity)]
 calc
  (ρ^2 - r^2)^(s - 1) / ρ^(n - 1)
   ≤ ((2*r)^(s - 1)*(ρ - a)^(s - 1)) / r^(n - 1) :=
    div_le_div₀ (by positivity) hpow (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le (by linarith [hρ.1]) _)
  _ = (2*r)^(s - 1) / r^(n - 1)*(ρ - a)^(s - 1) := by ring
private lemma q120 {n:ℕ} {s r a:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hr0:0 < r) (hra:r ≤ a) (ha1:a < 1) :
  2*s*∫ ρ in Ioo a 1,(ρ^2 - r^2)^(s - 1) / ρ^(n - 1) =
   (1 - r^2)^s - a^(-(n:Q))*(a^2 - r^2)^s +
    (n:Q)*∫ ρ in Ioo a 1,ρ^(-((n:Q)+1))*(ρ^2 - r^2)^s := by
 have ha0:0 < a := lt_of_lt_of_le hr0 hra
 let G:Q -> Q := fun ρ => ρ^(-(n:Q))*(ρ^2 - r^2)^s
 let g1:Q -> Q := fun ρ => 2*s*((ρ^2 - r^2)^(s - 1) / ρ^(n - 1))
 let g2:Q -> Q := fun ρ => (n:Q)*(ρ^(-((n:Q)+1))*(ρ^2 - r^2)^s)
 have h11:ContinuousOn G (Icc a 1) :=
  (continuousOn_id.rpow_const fun ρ hρ => Or.inl (lt_of_lt_of_le ha0 hρ.1).ne').mul
   ((by fun_prop:ContinuousOn (fun ρ:Q => ρ^2 - r^2) (Icc a 1)).rpow_const fun _ _ => Or.inr hs0.le)
 have h12:∀ ρ ∈ Ioo a 1,HasDerivAt G (g1 ρ - g2 ρ) ρ := fun ρ hρ => by
  have hρ0:0 < ρ := lt_trans ha0 hρ.1
  have hρr:0 < ρ^2 - r^2 := by nlinarith [hρ.1]
  have hd1:HasDerivAt (fun x:Q => x^(-(n:Q))) (-(n:Q)*ρ^(-(n:Q) - 1)) ρ := by
   simpa using (hasDerivAt_id ρ).rpow_const (p := -(n:Q)) (Or.inl hρ0.ne')
  have hd2:HasDerivAt (fun x:Q => (x^2 - r^2)^s) (2*ρ*s*(ρ^2 - r^2)^(s - 1)) ρ := by
   have hsq:HasDerivAt (fun x:Q => x^2 - r^2) (2*ρ) ρ := by
    simpa using ((hasDerivAt_pow 2 ρ).sub_const (r^2))
   exact (hsq.rpow_const (p := s) (Or.inl hρr.ne')).congr_deriv (by ring)
  refine (hd1.mul hd2).congr_deriv ?_
  have h17:ρ^(-(n:Q) - 1) = ρ^(-((n:Q)+1)) := by congr 1; ring
  have h18:ρ^(-(n:Q))*ρ = (ρ^(n - 1))⁻¹ := by
   conv_lhs => arg 2; rw [← rpow_one ρ]
   rw [← rpa hρ0,← rpow_natCast ρ (n - 1),Nat.cast_sub hn,Nat.cast_one,
    ← rpn hρ0.le]
   congr 1; ring
  dsimp only [g1,g2]
  rw [h17,div_eq_mul_inv,← h18]; ring
 have h16:IntervalIntegrable g2 V a 1 :=
  (continuousOn_const.mul ((continuousOn_id.rpow_const fun ρ hρ =>
   Or.inl (lt_of_lt_of_le ha0 hρ.1).ne').mul
   ((by fun_prop:ContinuousOn (fun ρ:Q => ρ^2 - r^2) (Icc a 1)).rpow_const
    fun _ _ => Or.inr hs0.le))).intervalIntegrable_of_Icc ha1.le
 have h15:IntervalIntegrable g1 V a 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).mpr
   ((q119 hs0 hs1 hr0 hra ha1).const_mul (2*s))
 have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1.le h11 h12 (h15.sub h16)
 rw [intervalIntegral.integral_sub h15 h16,
  intervalIntegral.integral_of_le ha1.le,integral_Ioc_eq_integral_Ioo,
  intervalIntegral.integral_of_le ha1.le,integral_Ioc_eq_integral_Ioo] at hftc
 have h13:∫ ρ in Ioo a 1,g1 ρ = 2*s*∫ ρ in Ioo a 1,(ρ^2 - r^2)^(s - 1) / ρ^(n - 1) :=
  icm _ _
 have h14:∫ ρ in Ioo a 1,g2 ρ = (n:Q)*∫ ρ in Ioo a 1,ρ^(-((n:Q)+1))*(ρ^2 - r^2)^s :=
  icm _ _
 have hG1:G 1 = (1 - r^2)^s := by simp [G]
 rw [h13,h14,hG1] at hftc
 dsimp only [G] at hftc
 linarith
lemma q121 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1) :
  IntegrableOn (green s (0:W n)) (unitBall n) V := by
 refine ⟨q69 hs0 0,?_⟩
 rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => q68 hn hs0 0 y)]
 let F:W n × Q -> ENNReal := fun p =>
  if ‖p.1‖ < p.2 then ENNReal.ofReal ((p.2^2 - ‖p.1‖^2)^(s - 1) / p.2^(n - 1)) else 0
 have h12:Measurable F :=
  Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)
   (Measurable.ennreal_ofReal (by fun_prop)) measurable_const
 have h18:(∫⁻ y in unitBall n,ENNReal.ofReal (green s (0:W n) y)) ≤
   ENNReal.ofReal (2*q0 n s)*∫⁻ y in unitBall n,∫⁻ ρ in Ioo (0:Q) 1,F (y,ρ) := by
  rw [← lintegral_const_mul _ h12.lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn)] with y hy hy0
  have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
  have hny:0 < ‖y‖ := norm_pos_iff.mpr hy0
  rw [q66 hn hs0 hy0 hy,ENNReal.ofReal_mul (by have := q9 hn hs0; positivity)]
  gcongr
  have h16:(∫⁻ ρ in Ioo (0:Q) 1,F (y,ρ)) =
    ∫⁻ ρ in Ioo ‖y‖ 1,ENNReal.ofReal ((ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1)) := by
   rw [← lintegral_indicator mIoo,← lintegral_indicator mIoo]
   congr 1; ext ρ
   by_cases h1:ρ ∈ Ioo ‖y‖ 1
   ·
    rw [indicator_of_mem (show ρ ∈ Ioo (0:Q) 1 from ⟨lt_trans hny h1.1,h1.2⟩),
     indicator_of_mem h1]; dsimp [F]; rw [if_pos h1.1]
   ·
    rw [indicator_of_notMem h1]
    by_cases h2:ρ ∈ Ioo (0:Q) 1
    · rw [indicator_of_mem h2]; dsimp [F]; rw [if_neg (fun h => h1 ⟨h,h2.2⟩)]
    · rw [indicator_of_notMem h2]
  rw [h16,ofReal_integral_eq_lintegral_ofReal (q119 hs0 hs1 hny le_rfl hy1)
   (aem mIoo fun ρ hρ => by
    dsimp only [Pi.zero_apply]
    have h1 := lt_trans hny hρ.1
    have h2:0 < ρ^2 - ‖y‖^2 := by nlinarith [hρ.1]
    positivity)]
 refine lt_of_le_of_lt h18 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
 rw [lintegral_lintegral_swap h12.aemeasurable]
 set C1 := ∫ u in unitBall n,(1 - ‖u‖)^(-(1 - s))
 have h11:0 ≤ C1 := setIntegral_nonneg (q54 n) fun u hu => by
  have:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
  exact rp0 (by linarith) _
 have h20:∀ ρ ∈ Ioo (0:Q) 1,
   (∫⁻ y in unitBall n,F (y,ρ)) ≤ ENNReal.ofReal (C1*ρ^(2*s - 1)) := fun ρ hρ => by
  have hρ0 := hρ.1; have hρ1 := hρ.2
  have h13:(∫⁻ y in unitBall n,F (y,ρ)) =
    ∫⁻ y in ball (0:W n) ρ,ENNReal.ofReal ((ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1)) := by
   rw [← lintegral_indicator (q54 n),← lintegral_indicator isOpen_ball.measurableSet]
   congr 1; ext y
   by_cases hy:y ∈ ball (0:W n) ρ
   ·
    have hylt:‖y‖ < ρ := by simpa [mem_ball] using hy
    rw [indicator_of_mem (show y ∈ unitBall n by simpa [unitBall,mem_ball] using lt_trans hylt hρ1),
     indicator_of_mem hy]; dsimp [F]; rw [if_pos hylt]
   ·
    rw [indicator_of_notMem hy]
    by_cases hyu:y ∈ unitBall n
    · rw [indicator_of_mem hyu]; dsimp [F]; rw [if_neg (by simpa [mem_ball] using hy)]
    · rw [indicator_of_notMem hyu]
  rw [h13]
  have h15 := (q103 hn (by linarith:0 < 1 - s)
   (by linarith:1 - s < 1) hρ0).const_mul (ρ^(s - 1) / ρ^(n - 1))
  have hle1:(∫⁻ y in ball (0:W n) ρ,ENNReal.ofReal ((ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1))) ≤
    ∫⁻ y in ball (0:W n) ρ,ENNReal.ofReal (ρ^(s - 1) / ρ^(n - 1)*(ρ - ‖y‖)^(-(1 - s))) := by
   refine lintegral_mono_ae (aem isOpen_ball.measurableSet fun y hy => ?_)
   apply ENNReal.ofReal_le_ofReal
   have hylt:‖y‖ < ρ := by simpa [mem_ball] using hy
   have h19:(ρ^2 - ‖y‖^2)^(s - 1) ≤ ρ^(s - 1)*(ρ - ‖y‖)^(-(1 - s)) := by
    rw [show -(1 - s) = s - 1 by ring,← mul_rpow hρ0.le (by linarith)]
    exact rpnp (by positivity) (by nlinarith [norm_nonneg y]) (by linarith)
   calc
    (ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1)
     ≤ (ρ^(s - 1)*(ρ - ‖y‖)^(-(1 - s))) / ρ^(n - 1) :=
      div_le_div_of_nonneg_right h19 (pow_nonneg hρ0.le _)
    _ = ρ^(s - 1) / ρ^(n - 1)*(ρ - ‖y‖)^(-(1 - s)) := by ring
  refine le_trans hle1 ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h15
   (aem isOpen_ball.measurableSet fun y hy => by
    dsimp only [Pi.zero_apply]
    have h1:0 < ρ - ‖y‖ := by simp only [mem_ball,dist_zero_right] at hy; linarith
    positivity),
   icm,← q112 hρ0,q96 hρ0 (q54 n)]
  have h14:∀ u ∈ unitBall n,(ρ - ‖ρ • u‖)^(-(1 - s)) = ρ^(s - 1)*(1 - ‖u‖)^(-(1 - s)) := fun u hu => by
   have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
   rw [norm_smul,nnn hρ0.le,show ρ - ρ*‖u‖ = ρ*(1 - ‖u‖) by ring,
    mul_rpow hρ0.le (by linarith),show -(1 - s) = s - 1 by ring]
  rw [sIc (q54 n) h14,icm]
  apply ENNReal.ofReal_le_ofReal
  have hpow:ρ^(s - 1) / ρ^(n - 1)*(ρ^n*ρ^(s - 1)) = ρ^(2*s - 1) := by
   rw [← rpow_natCast ρ (n - 1),← rpow_natCast ρ n,Nat.cast_sub hn,Nat.cast_one,
    ← rpa hρ0,div_mul_eq_mul_div,← rpa hρ0,← rpow_sub hρ0]
   congr 1; ring
  exact le_of_eq (by
   calc
    ρ^(s - 1) / ρ^(n - 1)*(ρ^n*(ρ^(s - 1)*C1))
     = C1*(ρ^(s - 1) / ρ^(n - 1)*(ρ^n*ρ^(s - 1))) := by ring
    _ = C1*ρ^(2*s - 1) := by rw [hpow])
 have h17:IntegrableOn (fun ρ:Q => C1*ρ^(2*s - 1)) (Ioo (0:Q) 1) V :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
   (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C1
 calc
  (∫⁻ ρ in Ioo (0:Q) 1,∫⁻ y in unitBall n,F (y,ρ))
   ≤ ∫⁻ ρ in Ioo (0:Q) 1,ENNReal.ofReal (C1*ρ^(2*s - 1)) :=
    lintegral_mono_ae (aem mIoo h20)
  _ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal h17
     (aem mIoo fun ρ hρ => by have := hρ.1; positivity)]
    exact ENNReal.ofReal_lt_top
private lemma q122 {s b R:Q} (hs0:0 < s) (hb0:0 < b) (hbR:b < R) :
  ∫ t in Ioo (0:Q) b,t^(2*s - 1) / (R^2 - t^2)^(s+1) =
   (2*s*R^2)⁻¹*(b^2 / (R^2 - b^2))^s := by
 let H:Q -> Q := fun t => (2*s*R^2)⁻¹*(t^2 / (R^2 - t^2))^s
 have h12:ContinuousOn H (Icc 0 b) :=
  continuousOn_const.mul (((continuousOn_id.pow 2).div
   (by fun_prop:ContinuousOn (fun t:Q => R^2 - t^2) (Icc 0 b))
   fun t ht => by nlinarith [ht.1,ht.2]).rpow_const fun _ _ => Or.inr hs0.le)
 have h14:∀ t ∈ Ioo (0:Q) b,HasDerivAt H (t^(2*s - 1) / (R^2 - t^2)^(s+1)) t := fun t ht => by
  have ht0 := ht.1; have hden:0 < R^2 - t^2 := by nlinarith [ht.1,ht.2]
  have hq:HasDerivAt (fun x:Q => x^2 / (R^2 - x^2)) (2*R^2*t / (R^2 - t^2)^2) t :=
   ((hasDerivAt_pow 2 t).div ((hasDerivAt_const t (R^2)).sub (hasDerivAt_pow 2 t)) hden.ne').congr_deriv
    (by dsimp only [Pi.sub_apply]; field_simp [hden.ne']; ring)
  refine ((hq.rpow_const (p := s) (Or.inl (div_pos (sq_pos_of_pos ht0) hden).ne')).const_mul
   (2*s*R^2)⁻¹).congr_deriv ?_
  have ht2s:(t^2)^(s - 1) = t^(2*s - 2) := by
   rw [show t^2 = t^(2:Q) by norm_cast,← rpm ht0.le]; congr 1; ring
  have ht1:t^(2*s - 1) = t*t^(2*s - 2) := by
   conv_rhs => arg 1; rw [← rpow_one t]
   rw [← rpa ht0]; congr 1; ring
  have hd1:(R^2 - t^2)^(s+1) = (R^2 - t^2)^2*(R^2 - t^2)^(s - 1) := by
   rw [show (R^2 - t^2)^2 = (R^2 - t^2)^(2:Q) by norm_cast,← rpa hden]
   congr 1; ring
  rw [mdr (sq_nonneg t) hden.le,ht2s,ht1,hd1]
  have hR0:R ≠ 0 := (lt_trans hb0 hbR).ne'
  have hds:(R^2 - t^2)^(s - 1) ≠ 0 := (rpp hden _).ne'
  field_simp [hs0.ne',hR0,hden.ne',hds]
 have hint:IntervalIntegrable (fun t:Q => t^(2*s - 1) / (R^2 - t^2)^(s+1)) V 0 b := by
  have h11 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le).mp
   (intervalIntegral.intervalIntegrable_rpow' (a := (0:Q)) (b := b) (r := 2*s - 1) (by linarith))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb0.le]
  refine (h11.const_mul ((R^2 - b^2)^(s+1))⁻¹).mono'
   (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have ht0 := ht.1; have h13:0 < R^2 - b^2 := by nlinarith
  have hden:R^2 - b^2 ≤ R^2 - t^2 := by nlinarith [ht.1,ht.2]
  have hdt:0 < R^2 - t^2 := lt_of_lt_of_le h13 hden
  rw [nab,aN (by positivity),div_eq_mul_inv,mul_comm ((R^2 - b^2)^(s+1))⁻¹]
  exact mul_le_mul_of_nonneg_left
   (inv_anti₀ (rpp h13 _) (rpow_le_rpow h13.le hden (by positivity)))
   (rp0 ht0.le _)
 have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0.le h12 h14 hint
 rw [intervalIntegral.integral_of_le hb0.le,integral_Ioc_eq_integral_Ioo] at hftc
 have hH0:H 0 = 0 := by simp [H,zero_rpow hs0.ne']
 rwa [hH0,sub_zero] at hftc
private lemma q123 {n:ℕ} {s δ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hδ0:0 < δ) (hδ1:δ < 1) {y:W n} (hy:1 < ‖y‖) :
  let E := q73 s 1 y+(n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y
  let target := s / (q0 n s*normalization n s)*poisson s (0:W n) y
  0 ≤ target - E /\ target - E ≤ δ^(2*s)*target := by
 intro E target
 have hny:0 < ‖y‖ := lt_trans zero_lt_one hy
 set C := 2*s*q4 n s / ‖y‖^((n:Q) - 2)
 have hC:0 < C := by have := q11 hn hs0; positivity
 let φ:Q -> Q := fun t => t^((n:Q)+2*s - 1) / (‖y‖^2 - t^2)^(s+1)
 have hφ_nn:∀ t ∈ Ioo (0:Q) 1,0 ≤ φ t := fun t ht => by
  dsimp [φ]
  have h1 := ht.1
  have h2:0 < ‖y‖^2 - t^2 := by nlinarith [ht.1,ht.2]
  positivity
 have hφ_int:IntegrableOn φ (Ioo (0:Q) 1) V := by
  have h18 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
   (intervalIntegral.intervalIntegrable_rpow' (a := (0:Q)) (b := 1) (r := (n:Q)+2*s - 1)
    (by linarith [show (1:Q) ≤ n by exact_mod_cast hn]))
  refine (h18.const_mul ((‖y‖^2 - 1)^(s+1))⁻¹).mono' (Measurable.aestronglyMeasurable (by dsimp [φ]; fun_prop)) ?_
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have h19:0 < ‖y‖^2 - 1 := by nlinarith
  have hden:‖y‖^2 - 1 ≤ ‖y‖^2 - t^2 := by nlinarith [ht.1,ht.2]
  rw [nab,aN (hφ_nn t ht)]
  dsimp only [φ]
  rw [div_eq_mul_inv,mul_comm ((‖y‖^2 - 1)^(s+1))⁻¹]
  exact mul_le_mul_of_nonneg_left
   (inv_anti₀ (rpp h19 _) (rpow_le_rpow h19.le hden (by positivity)))
   (rp0 ht.1.le _)
 have h15:∀ ρ ∈ Ioc (0:Q) 1,q73 s ρ y = C*∫ t in Ioo (0:Q) ρ,φ t := fun ρ hρ => by
  rw [q74 hn hs0 hs1 hρ.1 (lt_of_le_of_lt hρ.2 hy)]
  dsimp only [C,φ]
  rw [show 2*s*q4 n s / ‖y‖^((n:Q) - 2)*∫ t in Ioo (0:Q) ρ,
     t^((n:Q)+2*s - 1) / (‖y‖^2 - t^2)^(s+1) =
    2*s*q4 n s*((‖y‖^((n:Q) - 2))⁻¹*∫ t in Ioo (0:Q) ρ,
     t^((n:Q)+2*s - 1) / (‖y‖^2 - t^2)^(s+1)) by ring]
  congr 1; rw [← icm]
  exact sIc mIoo fun t _ => by ring
 have h27:∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*∫ t in Ioo (0:Q) ρ,φ t =
   ∫ t in Ioo (0:Q) 1,((max δ t)^(-(n:Q)) - 1) / (n:Q)*φ t := by
  let G:Q × Q -> Q := fun p => if p.2 < p.1 then p.1^(-((n:Q)+1))*φ p.2 else 0
  have h14:Integrable G ((V.restrict (Ioo δ 1)).prod (V.restrict (Ioo (0:Q) 1))) := by
   have hdom:Integrable (fun p:Q × Q => (δ^(-((n:Q)+1)))*φ p.2)
     ((V.restrict (Ioo δ 1)).prod (V.restrict (Ioo (0:Q) 1))) :=
    (integrableOn_const (C := δ^(-((n:Q)+1))) (hs := measure_Ioo_lt_top.ne)).mul_prod hφ_int
   refine hdom.mono' (Measurable.aestronglyMeasurable (by
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by dsimp [φ]; fun_prop) measurable_const)) ?_
   rw [Measure.prod_restrict]
   filter_upwards [ae_restrict_mem (mIoo.prod mIoo)] with p hp
   dsimp only [G]; split_ifs
   ·
    rw [nab,aN (mul_nonneg (rp0 (lt_trans hδ0 hp.1.1).le _) (hφ_nn p.2 hp.2))]
    exact mul_le_mul_of_nonneg_right
     (rpnp hδ0 hp.1.1.le (neg_nonpos.mpr (by positivity))) (hφ_nn p.2 hp.2)
   · rw [norm_zero]; exact mul_nonneg (rp0 hδ0.le _) (hφ_nn p.2 hp.2)
  have hlhs:∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*∫ t in Ioo (0:Q) ρ,φ t =
    ∫ ρ in Ioo δ 1,∫ t in Ioo (0:Q) 1,G (ρ,t) :=
   sIc mIoo fun ρ hρ => by
    rw [← icm,← integral_indicator mIoo,← integral_indicator mIoo]
    congr 1; ext t
    by_cases ht:t ∈ Ioo (0:Q) ρ
    ·
     rw [indicator_of_mem ht,indicator_of_mem (show t ∈ Ioo (0:Q) 1 from ⟨ht.1,lt_trans ht.2 hρ.2⟩)]
     dsimp [G]; rw [if_pos ht.2]
    ·
     rw [indicator_of_notMem ht]
     by_cases ht1:t ∈ Ioo (0:Q) 1
     · rw [indicator_of_mem ht1]; dsimp [G]; rw [if_neg (fun h => ht ⟨ht1.1,h⟩)]
     · rw [indicator_of_notMem ht1]
  rw [hlhs,integral_integral_swap h14]
  refine sIc mIoo fun t ht => ?_
  have h22:∫ ρ in Ioo δ 1,G (ρ,t) = (∫ ρ in Ioo (max δ t) 1,ρ^(-((n:Q)+1)))*φ t := by
   rw [← integral_mul_const,← integral_indicator mIoo,← integral_indicator mIoo]
   congr 1; ext ρ
   by_cases hρm:ρ ∈ Ioo (max δ t) 1
   ·
    rw [indicator_of_mem (show ρ ∈ Ioo δ 1 from ⟨lt_of_le_of_lt (le_max_left _ _) hρm.1,hρm.2⟩),
     indicator_of_mem hρm]; dsimp [G]; rw [if_pos (lt_of_le_of_lt (le_max_right _ _) hρm.1)]
   ·
    rw [indicator_of_notMem hρm]
    by_cases hρδ:ρ ∈ Ioo δ 1
    · rw [indicator_of_mem hρδ]; dsimp [G]; rw [if_neg (fun h => hρm ⟨max_lt hρδ.1 h,hρδ.2⟩)]
    · rw [indicator_of_notMem hρδ]
  rw [h22,q114 hn (lt_of_lt_of_le hδ0 (le_max_left _ _)) (max_lt hδ1 ht.2),one_rpow]
 have h12:E = C*∫ t in Ioo (0:Q) 1,(max δ t)^(-(n:Q))*φ t := by
  dsimp only [E]
  have h16:(∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y) =
    C*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*∫ t in Ioo (0:Q) ρ,φ t := by
   rw [← icm]
   exact sIc mIoo fun ρ hρ => by
    rw [h15 ρ ⟨lt_trans hδ0 hρ.1,hρ.2.le⟩]; ring
  rw [h15 1 ⟨zero_lt_one,le_rfl⟩,h16,h27]
  have h24:IntegrableOn (fun t:Q => ((max δ t)^(-(n:Q)) - 1) / (n:Q)*φ t) (Ioo 0 1) V := by
   refine (hφ_int.const_mul (δ^(-(n:Q)) / (n:Q))).mono'
    (Measurable.aestronglyMeasurable (by dsimp [φ]; fun_prop)) ?_
   filter_upwards [ae_restrict_mem mIoo] with t ht
   have hm1:1 ≤ (max δ t)^(-(n:Q)) := by
    calc
     (1:Q) = (1:Q)^(-(n:Q)) := (one_rpow _).symm
     _ ≤ (max δ t)^(-(n:Q)) := rpnp
       (lt_of_lt_of_le hδ0 (le_max_left _ _)) (max_lt hδ1 ht.2).le (neg_nonpos.mpr (by positivity))
   have hmd:(max δ t)^(-(n:Q)) ≤ δ^(-(n:Q)) :=
    rpnp hδ0 (le_max_left _ _) (neg_nonpos.mpr (by positivity))
   rw [nab,aN (mul_nonneg (div_nonneg (by linarith) (by positivity)) (hφ_nn t ht))]
   exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (hφ_nn t ht)
  have hn0:(n:Q) ≠ 0 := by positivity
  calc
   C*(∫ t in Ioo (0:Q) 1,φ t)+(n:Q)*(C*∫ t in Ioo (0:Q) 1,((max δ t)^(-(n:Q)) - 1) / (n:Q)*φ t)
    = C*((∫ t in Ioo (0:Q) 1,φ t)+∫ t in Ioo (0:Q) 1,(n:Q)*(((max δ t)^(-(n:Q)) - 1) / (n:Q)*φ t)) := by
     rw [icm]; ring
   _ = C*∫ t in Ioo (0:Q) 1,(φ t+(n:Q)*(((max δ t)^(-(n:Q)) - 1) / (n:Q)*φ t)) := by
     rw [integral_add hφ_int (h24.const_mul _)]
   _ = C*∫ t in Ioo (0:Q) 1,(max δ t)^(-(n:Q))*φ t := by
     congr 1; exact sIc mIoo fun t _ => by field_simp [hn0]; ring
 have h28:target = C*∫ t in Ioo (0:Q) 1,t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) := by
  rw [q122 hs0 zero_lt_one hy,one_pow]
  dsimp only [target,C]; unfold poisson
  change s / (q0 n s*normalization n s)*(q1 n s*(1 - ‖(0:W n)‖^2)^s /
   ((‖y‖^2 - 1)^s*‖(0:W n) - y‖^n)) = _
  simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,mul_one,zero_sub,norm_neg]
  have hK := q9 hn hs0; have hN := q8 hn hs0 hs1
  have hden:0 < ‖y‖^2 - 1 := by nlinarith
  rw [one_div,inv_rpow hden.le]
  have hpow:‖y‖^((n:Q) - 2)*‖y‖^2 = ‖y‖^n := by
   rw [show ‖y‖^2 = ‖y‖^(2:Q) by norm_cast,← rpa hny,
    show (n:Q) - 2+2 = (n:Q) by ring,rpow_natCast]
  have h17:s / (q0 n s*normalization n s)*q1 n s = q4 n s := by
   rw [div_mul_eq_mul_div,mul_comm s (q1 n s),← q12 hn hs0 hs1]
   field_simp [hK.ne',hN.ne']
  rw [mul_div_assoc',h17]
  have h25:‖y‖^((n:Q) - 2) ≠ 0 := (rpp hny _).ne'
  have hds:(‖y‖^2 - 1)^s ≠ 0 := (rpp hden _).ne'
  have hnyn:‖y‖^n ≠ 0 := (pow_pos hny n).ne'
  field_simp [hs0.ne',hny.ne',h25,hds,hnyn]
  rw [← hpow]; ring
 have h21:IntegrableOn (fun t:Q => t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1)) (Ioo (0:Q) 1) V := by
  have h18 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
   (intervalIntegral.intervalIntegrable_rpow' (a := (0:Q)) (b := 1) (r := 2*s - 1) (by linarith))
  refine (h18.const_mul ((‖y‖^2 - 1)^(s+1))⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem mIoo] with t ht
  have h19:0 < ‖y‖^2 - 1 := by nlinarith
  have hden:‖y‖^2 - 1 ≤ ‖y‖^2 - t^2 := by nlinarith [ht.1,ht.2]
  have hdt:0 < ‖y‖^2 - t^2 := lt_of_lt_of_le h19 hden
  rw [nab,aN (by have := ht.1; positivity),div_eq_mul_inv,
   mul_comm ((‖y‖^2 - 1)^(s+1))⁻¹]
  exact mul_le_mul_of_nonneg_left
   (inv_anti₀ (rpp h19 _) (rpow_le_rpow h19.le hden (by positivity)))
   (rp0 ht.1.le _)
 have h26:∀ t ∈ Ioo (0:Q) 1,
   (max δ t)^(-(n:Q))*φ t ≤ t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) := fun t ht => by
  have ht0 := ht.1
  have hle := rpnp ht0 (le_max_right δ t) (neg_nonpos.mpr (by positivity:(0:Q) ≤ n))
  have hpow:t^(-(n:Q))*t^((n:Q)+2*s - 1) = t^(2*s - 1) := by
   rw [← rpa ht0]; congr 1; ring
  calc
   (max δ t)^(-(n:Q))*φ t ≤ t^(-(n:Q))*φ t := mul_le_mul_of_nonneg_right hle (hφ_nn t ht)
   _ = t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) := by dsimp [φ]; rw [← mul_div_assoc,hpow]
 have h13:IntegrableOn (fun t:Q => (max δ t)^(-(n:Q))*φ t) (Ioo (0:Q) 1) V :=
  h21.mono' (Measurable.aestronglyMeasurable (by dsimp [φ]; fun_prop))
   (aem mIoo fun t ht => by
    rw [nab,aN (mul_nonneg (rp0 (lt_of_lt_of_le hδ0 (le_max_left _ _)).le _) (hφ_nn t ht))]
    exact h26 t ht)
 have h20:target - E = C*∫ t in Ioo (0:Q) 1,
   (t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) - (max δ t)^(-(n:Q))*φ t) := by
  rw [h28,h12,← mul_sub,← integral_sub h21 h13]
 constructor
 ·
  rw [h20]
  exact mul_nonneg hC.le (setIntegral_nonneg mIoo fun t ht => sub_nonneg.mpr (h26 t ht))
 ·
  rw [h20]
  have h23:∫ t in Ioo (0:Q) 1,
     (t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) - (max δ t)^(-(n:Q))*φ t) ≤
    ∫ t in Ioo (0:Q) δ,t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) := by
   rw [← integral_indicator mIoo,← integral_indicator mIoo]
   refine integral_mono_of_nonneg
    (ae_of_all _ fun t => by
     dsimp only [Pi.zero_apply]
     by_cases ht:t ∈ Ioo (0:Q) 1
     · rw [indicator_of_mem ht]; exact sub_nonneg.mpr (h26 t ht)
     · rw [indicator_of_notMem ht])
    ((integrable_indicator_iff mIoo).mpr (h21.mono_set (Ioo_subset_Ioo_right hδ1.le)))
    (ae_of_all _ fun t => by
     by_cases ht:t ∈ Ioo (0:Q) 1
     ·
      rw [indicator_of_mem ht]
      by_cases htδ:t < δ
      ·
       rw [indicator_of_mem (show t ∈ Ioo (0:Q) δ from ⟨ht.1,htδ⟩)]
       have := mul_nonneg (rp0 (lt_of_lt_of_le hδ0 (le_max_left δ t)).le (-(n:Q))) (hφ_nn t ht)
       linarith
      ·
       push Not at htδ
       rw [indicator_of_notMem (show t ∉ Ioo (0:Q) δ from fun h => not_lt.mpr htδ h.2),max_eq_right htδ]
       have hpow:t^(-(n:Q))*t^((n:Q)+2*s - 1) = t^(2*s - 1) := by
        rw [← rpa ht.1]; congr 1; ring
       dsimp only [φ]; rw [← mul_div_assoc,hpow,sub_self]
     ·
      rw [indicator_of_notMem ht]
      exact Set.indicator_nonneg (fun t ht => by
       have:0 < ‖y‖^2 - t^2 := by nlinarith [ht.1,lt_trans ht.2 hδ1]
       have := ht.1; positivity) t)
  have hδ_val := q122 hs0 hδ0 (lt_trans hδ1 hy)
  have h11 := q122 hs0 zero_lt_one hy
  calc
   C*∫ t in Ioo (0:Q) 1,
      (t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) - (max δ t)^(-(n:Q))*φ t)
    ≤ C*∫ t in Ioo (0:Q) δ,t^(2*s - 1) / (‖y‖^2 - t^2)^(s+1) :=
     mul_le_mul_of_nonneg_left h23 hC.le
   _ = C*((2*s*‖y‖^2)⁻¹*(δ^2 / (‖y‖^2 - δ^2))^s) := by rw [hδ_val]
   _ ≤ δ^(2*s)*(C*((2*s*‖y‖^2)⁻¹*(1^2 / (‖y‖^2 - 1^2))^s)) := by
     rw [mdr (sq_nonneg δ) (by nlinarith:0 ≤ ‖y‖^2 - δ^2),
      show (δ^2)^s = δ^(2*s) by rw [show δ^2 = δ^(2:Q) by norm_cast,← rpm hδ0.le],
      one_pow,one_div,inv_rpow (by nlinarith:0 ≤ ‖y‖^2 - 1)]
     have hinv:((‖y‖^2 - δ^2)^s)⁻¹ ≤ ((‖y‖^2 - 1)^s)⁻¹ :=
      inv_anti₀ (rpp (by nlinarith) _) (rpow_le_rpow (by nlinarith) (by nlinarith) hs0.le)
     have h1:C*((2*s*‖y‖^2)⁻¹*(δ^(2*s) / (‖y‖^2 - δ^2)^s)) =
       δ^(2*s)*(C*(2*s*‖y‖^2)⁻¹)*((‖y‖^2 - δ^2)^s)⁻¹ := by rw [div_eq_mul_inv]; ring
     have h2:δ^(2*s)*(C*((2*s*‖y‖^2)⁻¹*((‖y‖^2 - 1)^s)⁻¹)) =
       δ^(2*s)*(C*(2*s*‖y‖^2)⁻¹)*((‖y‖^2 - 1)^s)⁻¹ := by ring
     rw [h1,h2]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
   _ = δ^(2*s)*target := by rw [← h11,← h28]
private lemma q124 {n:ℕ} {s δ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hδ0:0 < δ) {y:W n} (hy_gt:δ < ‖y‖) (_hy_lt:‖y‖ < 1) :
  let D := q2 n s*‖y‖^(-(n:Q)) -
   normalization n s*((n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)
  0 ≤ D /\
   D ≤ s*normalization n s*q4 n s*‖y‖^(-(n:Q)) *
    ∫ u in Ioo (0:Q) ((δ / ‖y‖)^2),(1 - u^((n:Q) / 2))*u^(s - 1) / (1 - u)^(s+1) := by
 intro D
 have hny:0 < ‖y‖ := lt_trans hδ0 hy_gt
 set a := δ / ‖y‖
 have ha0:0 < a := div_pos hδ0 hny
 have ha1:a < 1 := (div_lt_one hny).mpr hy_gt
 let h0:Q -> Q := fun u => (1 - u^((n:Q) / 2))*u^(s - 1) / (1 - u)^(s+1)
 have h17:IntegrableOn h0 (Ioo (0:Q) 1) V := by
  have hpos:0 < ∫ u in Ioo (0:Q) 1,h0 u := by
   dsimp only [h0]; rw [q27 (p := (n:Q) / 2) (by positivity) hs0 hs1]
   have := q6 hn hs0; have := Gamma_pos_of_pos (by linarith:0 < 1 - s)
   have := q5 hn; positivity
  exact q55 hpos.ne'
 let φ:Q -> Q := fun t => t^((n:Q)+2*s - 1) / (‖y‖^2 - t^2)^(s+1)
 let w:Q -> Q := fun t => (max δ t)^(-(n:Q)) - ‖y‖^(-(n:Q))
 have h34:∀ t ∈ Ioo (0:Q) ‖y‖,0 ≤ w t := fun t ht => by
  dsimp [w]
  have := rpnp (lt_of_lt_of_le hδ0 (le_max_left _ _)) (max_le hy_gt.le ht.2.le)
   (neg_nonpos.mpr (by positivity:(0:Q) ≤ n))
  linarith
 have h33:∀ u ∈ Ioo (0:Q) 1,
   w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1) ≤
    ‖y‖^(-(n:Q))*h0 u := fun u hu => by
  have hu0 := hu.1; have h1u:0 < 1 - u := sub_pos.mpr hu.2; have hsu := Real.sqrt_pos.mpr hu0
  have h32:w (‖y‖*sqrt u) ≤ (‖y‖*sqrt u)^(-(n:Q)) - ‖y‖^(-(n:Q)) := by
   dsimp [w]
   have := rpnp (mul_pos hny hsu) (le_max_right δ _)
    (neg_nonpos.mpr (by positivity:(0:Q) ≤ n))
   linarith
  have h26:(‖y‖*sqrt u)^(-(n:Q)) = ‖y‖^(-(n:Q))*u^(-((n:Q) / 2)) := by
   rw [mul_rpow hny.le hsu.le,Real.sqrt_eq_rpow,← rpm hu0.le]; congr 2; ring
  have h23:(u^(-((n:Q) / 2)) - 1)*u^((n:Q) / 2+s - 1) = (1 - u^((n:Q) / 2))*u^(s - 1) := by
   rw [sub_mul,one_mul,← rpa hu0,show -((n:Q) / 2)+((n:Q) / 2+s - 1) = s - 1 by ring,
    show (n:Q) / 2+s - 1 = (n:Q) / 2+(s - 1) by ring,rpa hu0]; ring
  dsimp only [h0]
  calc
   w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)
    ≤ ((‖y‖*sqrt u)^(-(n:Q)) - ‖y‖^(-(n:Q)))*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1) :=
     div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h32 (rp0 hu0.le _))
      (rp0 h1u.le _)
   _ = ‖y‖^(-(n:Q))*((u^(-((n:Q) / 2)) - 1)*u^((n:Q) / 2+s - 1)) / (1 - u)^(s+1) := by
     rw [h26]; ring
   _ = ‖y‖^(-(n:Q))*((1 - u^((n:Q) / 2))*u^(s - 1) / (1 - u)^(s+1)) := by rw [h23]; ring
 let ψ:Q -> Q := fun u => ‖y‖*sqrt u
 have himg:ψ '' Ioo (0:Q) 1 = Ioo (0:Q) ‖y‖ := by
  ext t; constructor
  ·
   rintro ⟨u,hu,rfl⟩
   exact ⟨mul_pos hny (Real.sqrt_pos.mpr hu.1),by
    calc
     ‖y‖*sqrt u < ‖y‖*1 := mul_lt_mul_of_pos_left (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2) hny
     _ = ‖y‖ := mul_one _⟩
  ·
   intro ht
   refine ⟨(t / ‖y‖)^2,⟨sq_pos_of_pos (div_pos ht.1 hny),by
    have:t / ‖y‖ < 1 := (div_lt_one hny).mpr ht.2; nlinarith [div_pos ht.1 hny]⟩,?_⟩
   dsimp [ψ]; rw [Real.sqrt_sq (div_pos ht.1 hny).le,mul_div_cancel₀ _ hny.ne']
 have h16:∀ u ∈ Ioo (0:Q) 1,HasDerivWithinAt ψ (‖y‖ / (2*sqrt u)) (Ioo 0 1) u := fun u hu =>
  ((Real.hasDerivAt_sqrt hu.1.ne').const_mul ‖y‖).congr_deriv (by ring) |>.hasDerivWithinAt
 have hinj:InjOn ψ (Ioo (0:Q) 1) := fun u1 hu1 u2 hu2 h => by
  dsimp [ψ] at h
  have := congrArg (fun z => z^2) (mul_left_cancel₀ hny.ne' h)
  rwa [sq_sqrt hu1.1.le,sq_sqrt hu2.1.le] at this
 have hjac:∀ u ∈ Ioo (0:Q) 1,
   ‖y‖ / (2*sqrt u)*(w (ψ u)*φ (ψ u)) =
    ‖y‖^((n:Q) - 2) / 2*(w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)) := fun u hu => by
  have hu0 := hu.1; have hsu := Real.sqrt_pos.mpr hu0; have h1u:0 < 1 - u := sub_pos.mpr hu.2
  dsimp only [ψ,φ]
  rw [mul_pow,sq_sqrt hu0.le,show ‖y‖^2 - ‖y‖^2*u = ‖y‖^2*(1 - u) by ring,
   mul_rpow hny.le hsu.le,mul_rpow (sq_nonneg ‖y‖) h1u.le,
   Real.sqrt_eq_rpow,← rpm hu0.le,
   show (‖y‖^2)^(s+1) = ‖y‖^(2*s+2) by
    rw [show ‖y‖^2 = ‖y‖^(2:Q) by norm_cast,← rpm hny.le]; congr 1; ring]
  have h22:‖y‖*‖y‖^((n:Q)+2*s - 1) / ‖y‖^(2*s+2) = ‖y‖^((n:Q) - 2) := by
   conv_lhs => arg 1; arg 1; rw [← rpow_one ‖y‖]
   rw [← rpa hny,← rpow_sub hny]; congr 1; ring
  have h30:u^((1 / 2:Q)*((n:Q)+2*s - 1)) / u^(1 / 2:Q) = u^((n:Q) / 2+s - 1) := by
   rw [← rpow_sub hu0]; congr 1; ring
  have hne1:‖y‖^(2*s+2) ≠ 0 := (rpp hny _).ne'
  have hne2:u^(1 / 2:Q) ≠ 0 := (rpp hu0 _).ne'
  have hne3:(1 - u)^(s+1) ≠ 0 := (rpp h1u _).ne'
  calc
   ‖y‖ / (2*u^(1 / 2:Q)) *
      (w (‖y‖*u^(1 / 2:Q))*(‖y‖^((n:Q)+2*s - 1)*u^((1 / 2:Q)*((n:Q)+2*s - 1)) /
       (‖y‖^(2*s+2)*(1 - u)^(s+1))))
    = (‖y‖*‖y‖^((n:Q)+2*s - 1) / ‖y‖^(2*s+2)) / 2 *
      (w (‖y‖*u^(1 / 2:Q))*(u^((1 / 2:Q)*((n:Q)+2*s - 1)) / u^(1 / 2:Q)) /
       (1 - u)^(s+1)) := by field_simp [hne1,hne2,hne3]
   _ = ‖y‖^((n:Q) - 2) / 2*(w (‖y‖*u^(1 / 2:Q))*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)) := by
     rw [h22,h30]
 have h29:IntegrableOn (fun u:Q => w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1))
   (Ioo (0:Q) 1) V :=
  (h17.const_mul (‖y‖^(-(n:Q)))).mono' (Measurable.aestronglyMeasurable (by dsimp [w]; fun_prop))
   (aem mIoo fun u hu => by
    have hu0 := hu.1; have h1u:0 < 1 - u := sub_pos.mpr hu.2
    have hlt:‖y‖*sqrt u < ‖y‖ := by
     calc
      ‖y‖*sqrt u < ‖y‖*1 := mul_lt_mul_of_pos_left (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu.2) hny
      _ = ‖y‖ := mul_one _
    rw [nab,aN (div_nonneg (mul_nonneg (h34 _ ⟨mul_pos hny (Real.sqrt_pos.mpr hu0),hlt⟩)
     (rp0 hu0.le _)) (rp0 h1u.le _))]
    exact h33 u hu)
 have h35:IntegrableOn (fun t:Q => w t*φ t) (Ioo (0:Q) ‖y‖) V := by
  refine ⟨Measurable.aestronglyMeasurable (by dsimp [w,φ]; fun_prop),?_⟩
  rw [hasFiniteIntegral_iff_ofReal (aem mIoo fun t ht => by
   dsimp only [Pi.zero_apply]
   refine mul_nonneg (h34 t ht) ?_
   dsimp [φ]
   have h1 := ht.1
   have h2:0 < ‖y‖^2 - t^2 := by nlinarith [ht.1,ht.2]
   positivity)]
  rw [← himg,lintegral_image_eq_lintegral_abs_deriv_mul mIoo h16 hinj]
  have h15:∀ u ∈ Ioo (0:Q) 1,
    ENNReal.ofReal |‖y‖ / (2*sqrt u)| * ENNReal.ofReal (w (ψ u)*φ (ψ u)) =
     ENNReal.ofReal (‖y‖^((n:Q) - 2) / 2 *
      (w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1))) := fun u hu => by
   have hsu := Real.sqrt_pos.mpr hu.1
   rw [← ENNReal.ofReal_mul (abs_nonneg _),aP (by positivity),hjac u hu]
  rw [setLIntegral_congr_fun mIoo h15,
   ← ofReal_integral_eq_lintegral_ofReal (h29.const_mul _)
    (aem mIoo fun u hu => by
     have hu0 := hu.1; have h1u:0 < 1 - u := sub_pos.mpr hu.2
     have hlt:‖y‖*sqrt u < ‖y‖ := by
      calc
       ‖y‖*sqrt u < ‖y‖*1 := mul_lt_mul_of_pos_left (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu.2) hny
       _ = ‖y‖ := mul_one _
     exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (h34 _ ⟨mul_pos hny (Real.sqrt_pos.mpr hu0),hlt⟩)
      (rp0 hu0.le _)) (rp0 h1u.le _)))]
  exact ENNReal.ofReal_lt_top
 have h36:∫ t in Ioo (0:Q) ‖y‖,w t*φ t =
   (‖y‖^((n:Q) - 2) / 2)*∫ u in Ioo (0:Q) 1,
    w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1) := by
  rw [← himg,integral_image_eq_integral_abs_deriv_smul mIoo h16 hinj,← icm]
  refine sIc mIoo fun u hu => by
   have hsu := Real.sqrt_pos.mpr hu.1
   rw [smul_eq_mul,aP (by positivity),hjac u hu]
 have hton:(n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*∫ t in Ioo (0:Q) ρ,φ t =
   ∫ t in Ioo (0:Q) ‖y‖,w t*φ t := by
  let G:Q × Q -> Q := fun p => if p.2 < p.1 then (n:Q)*p.1^(-((n:Q)+1))*φ p.2 else 0
  have h13:Integrable G ((V.restrict (Ioo δ ‖y‖)).prod (V.restrict (Ioo (0:Q) ‖y‖))) := by
   have h19:Measurable G :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by dsimp [φ]; fun_prop) measurable_const
   refine ⟨h19.aestronglyMeasurable,?_⟩
   rw [hasFiniteIntegral_iff_ofReal (by
    rw [Measure.prod_restrict]
    exact aem (mIoo.prod mIoo) fun p hp => by
     dsimp only [Pi.zero_apply,G]; split_ifs
     ·
      have h1 := lt_trans hδ0 hp.1.1
      have h2 := hp.2.1
      have h3:0 < ‖y‖^2 - p.2^2 := by nlinarith [hp.2.1,hp.2.2]
      dsimp [φ]; positivity
     · exact le_rfl),
    lintegral_prod_symm _ (Measurable.ennreal_ofReal h19).aemeasurable]
   have h18:∀ t ∈ Ioo (0:Q) ‖y‖,
     (∫⁻ ρ in Ioo δ ‖y‖,ENNReal.ofReal (G (ρ,t))) = ENNReal.ofReal (w t*φ t) := fun t ht => by
    have hm0:0 < max δ t := lt_of_lt_of_le hδ0 (le_max_left _ _)
    have hmy:max δ t < ‖y‖ := max_lt hy_gt ht.2
    have h25:(∫⁻ ρ in Ioo δ ‖y‖,ENNReal.ofReal (G (ρ,t))) =
      ∫⁻ ρ in Ioo (max δ t) ‖y‖,ENNReal.ofReal ((n:Q)*ρ^(-((n:Q)+1))*φ t) := by
     rw [← lintegral_indicator mIoo,← lintegral_indicator mIoo]
     congr 1; ext ρ
     by_cases hρm:ρ ∈ Ioo (max δ t) ‖y‖
     ·
      rw [indicator_of_mem (show ρ ∈ Ioo δ ‖y‖ from ⟨lt_of_le_of_lt (le_max_left _ _) hρm.1,hρm.2⟩),
       indicator_of_mem hρm]; dsimp [G]; rw [if_pos (lt_of_le_of_lt (le_max_right _ _) hρm.1)]
     ·
      rw [indicator_of_notMem hρm]
      by_cases hρδ:ρ ∈ Ioo δ ‖y‖
      ·
       rw [indicator_of_mem hρδ]; dsimp [G]
       rw [if_neg (fun h => hρm ⟨max_lt hρδ.1 h,hρδ.2⟩),ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hρδ]
    rw [h25]
    have hint_ρ:IntegrableOn (fun ρ:Q => (n:Q)*ρ^(-((n:Q)+1))*φ t) (Ioo (max δ t) ‖y‖) V :=
     (intervalIntegrable_iff_integrableOn_Ioo_of_le hmy.le).mp
      (((continuousOn_const.mul (continuousOn_id.rpow_const fun ρ hρ =>
       Or.inl (lt_of_lt_of_le hm0 hρ.1).ne')).mul continuousOn_const).intervalIntegrable_of_Icc hmy.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ
     (aem mIoo fun ρ hρ => by
      dsimp only [Pi.zero_apply]
      have h1 := lt_trans hm0 hρ.1
      have h2 := ht.1
      have h3:0 < ‖y‖^2 - t^2 := by nlinarith [ht.1,ht.2]
      dsimp [φ]; positivity),
     integral_mul_const,icm,q114 hn hm0 hmy]
    have hn0:(n:Q) ≠ 0 := by positivity
    dsimp [w]; congr 1; field_simp [hn0]
   rw [setLIntegral_congr_fun mIoo h18,
    ← ofReal_integral_eq_lintegral_ofReal h35
     (aem mIoo fun t ht => by
      dsimp only [Pi.zero_apply]
      refine mul_nonneg (h34 t ht) ?_
      dsimp [φ]
      have h1 := ht.1
      have h2:0 < ‖y‖^2 - t^2 := by nlinarith [ht.1,ht.2]
      positivity)]
   exact ENNReal.ofReal_lt_top
  have hlhs:(n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*∫ t in Ioo (0:Q) ρ,φ t =
    ∫ ρ in Ioo δ ‖y‖,∫ t in Ioo (0:Q) ‖y‖,G (ρ,t) := by
   rw [← icm]
   refine sIc mIoo fun ρ hρ => ?_
   rw [← mul_assoc,← icm,← integral_indicator mIoo,
    ← integral_indicator mIoo]
   congr 1; ext t
   by_cases ht:t ∈ Ioo (0:Q) ρ
   ·
    rw [indicator_of_mem ht,indicator_of_mem (show t ∈ Ioo (0:Q) ‖y‖ from ⟨ht.1,lt_trans ht.2 hρ.2⟩)]
    dsimp [G]; rw [if_pos ht.2]
   ·
    rw [indicator_of_notMem ht]
    by_cases hty:t ∈ Ioo (0:Q) ‖y‖
    · rw [indicator_of_mem hty]; dsimp [G]; rw [if_neg (fun h => ht ⟨hty.1,h⟩)]
    · rw [indicator_of_notMem hty]
  rw [hlhs,integral_integral_swap h13]
  refine sIc mIoo fun t ht => ?_
  have h25:∫ ρ in Ioo δ ‖y‖,G (ρ,t) = (∫ ρ in Ioo (max δ t) ‖y‖,(n:Q)*ρ^(-((n:Q)+1)))*φ t := by
   rw [← integral_mul_const,← integral_indicator mIoo,← integral_indicator mIoo]
   congr 1; ext ρ
   by_cases hρm:ρ ∈ Ioo (max δ t) ‖y‖
   ·
    rw [indicator_of_mem (show ρ ∈ Ioo δ ‖y‖ from ⟨lt_of_le_of_lt (le_max_left _ _) hρm.1,hρm.2⟩),
     indicator_of_mem hρm]; dsimp [G]; rw [if_pos (lt_of_le_of_lt (le_max_right _ _) hρm.1)]
   ·
    rw [indicator_of_notMem hρm]
    by_cases hρδ:ρ ∈ Ioo δ ‖y‖
    · rw [indicator_of_mem hρδ]; dsimp [G]; rw [if_neg (fun h => hρm ⟨max_lt hρδ.1 h,hρδ.2⟩)]
    · rw [indicator_of_notMem hρδ]
  rw [h25,icm,q114 hn (lt_of_lt_of_le hδ0 (le_max_left _ _)) (max_lt hy_gt ht.2)]
  have hn0:(n:Q) ≠ 0 := by positivity
  dsimp [w]; congr 1; field_simp [hn0]
 have h12:D = s*normalization n s*q4 n s*‖y‖^(-(n:Q)) *
   ∫ u in Ioo (0:Q) 1,
    (h0 u - ‖y‖^(n:Q)*(w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1))) := by
  have h28:normalization n s*((n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y) =
    s*normalization n s*q4 n s *
     ∫ u in Ioo (0:Q) 1,w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1) := by
   have h14:(∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y) =
     (2*s*q4 n s / ‖y‖^((n:Q) - 2)) *
      ∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*∫ t in Ioo (0:Q) ρ,φ t := by
    rw [← icm]
    refine sIc mIoo fun ρ hρ => ?_
    rw [q74 hn hs0 hs1 (lt_trans hδ0 hρ.1) hρ.2]
    have h1:(∫ t in Ioo (0:Q) ρ,t^((n:Q)+2*s - 1) / (‖y‖^((n:Q) - 2)*(‖y‖^2 - t^2)^(s+1))) =
      (‖y‖^((n:Q) - 2))⁻¹*∫ t in Ioo (0:Q) ρ,φ t := by
     rw [← icm]
     exact sIc mIoo fun t _ => by dsimp [φ]; ring
    rw [h1]; ring
   rw [h14,← mul_assoc (n:Q),mul_comm (n:Q),mul_assoc,hton,h36]
   have h21:‖y‖^((n:Q) - 2) ≠ 0 := (rpp hny _).ne'
   field_simp [h21]
  have h27:q2 n s*‖y‖^(-(n:Q)) =
    s*normalization n s*q4 n s*‖y‖^(-(n:Q))*∫ u in Ioo (0:Q) 1,h0 u := by
   have h1 := q27 (p := (n:Q) / 2) (by positivity) hs0 hs1
   have h2 := q14 hn hs0 hs1
   dsimp only [h0]; rw [h1]; linear_combination -‖y‖^(-(n:Q))*h2
  dsimp only [D]
  rw [h27,h28,integral_sub h17 (h29.const_mul (‖y‖^(n:Q))),icm]
  have hpow:‖y‖^(-(n:Q))*‖y‖^(n:Q) = 1 := by
   rw [← rpa hny,neg_add_cancel,rpow_zero]
  have h20:s*normalization n s*q4 n s*‖y‖^(-(n:Q)) *
    (‖y‖^(n:Q)*∫ u in Ioo (0:Q) 1,w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)) =
    s*normalization n s*q4 n s *
     ∫ u in Ioo (0:Q) 1,w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1) := by
   calc
    _ = s*normalization n s*q4 n s*(‖y‖^(-(n:Q))*‖y‖^(n:Q)) *
       ∫ u in Ioo (0:Q) 1,w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1) := by ring
    _ = _ := by rw [hpow,mul_one]
  rw [mul_sub,h20]
 have h11:0 < s*normalization n s*q4 n s*‖y‖^(-(n:Q)) := by
  have := q8 hn hs0 hs1; have := q11 hn hs0; positivity
 have h24:∀ u ∈ Ioo (0:Q) 1,
   0 ≤ h0 u - ‖y‖^(n:Q)*(w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)) := fun u hu => by
  have h1 := mul_le_mul_of_nonneg_left (h33 u hu) (rp0 hny.le (n:Q))
  rw [← mul_assoc,← rpa hny,add_neg_cancel,rpow_zero,one_mul] at h1; linarith
 constructor
 · rw [h12]; exact mul_nonneg h11.le (setIntegral_nonneg mIoo h24)
 ·
  rw [h12]; refine mul_le_mul_of_nonneg_left ?_ h11.le
  rw [← integral_indicator mIoo,← integral_indicator mIoo]
  refine integral_mono_of_nonneg
   (ae_of_all _ fun u => by
    dsimp only [Pi.zero_apply]
    by_cases hu:u ∈ Ioo (0:Q) 1
    · rw [indicator_of_mem hu]; exact h24 u hu
    · rw [indicator_of_notMem hu])
   ((integrable_indicator_iff mIoo).mpr (h17.mono_set (Ioo_subset_Ioo_right (by nlinarith:a^2 ≤ 1))))
   (ae_of_all _ fun u => by
    by_cases hu:u ∈ Ioo (0:Q) 1
    ·
     rw [indicator_of_mem hu]
     by_cases hua:u < a^2
     ·
      rw [indicator_of_mem (show u ∈ Ioo (0:Q) (a^2) from ⟨hu.1,hua⟩)]
      have hlt:‖y‖*sqrt u < ‖y‖ := by
       calc
        ‖y‖*sqrt u < ‖y‖*1 := mul_lt_mul_of_pos_left (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2) hny
        _ = ‖y‖ := mul_one _
      have hnn:0 ≤ ‖y‖^(n:Q)*(w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)) :=
       mul_nonneg (rp0 hny.le _) (div_nonneg (mul_nonneg
        (h34 _ ⟨mul_pos hny (Real.sqrt_pos.mpr hu.1),hlt⟩) (rp0 hu.1.le _))
        (rp0 (sub_pos.mpr hu.2).le _))
      linarith
     ·
      push Not at hua
      rw [indicator_of_notMem (show u ∉ Ioo (0:Q) (a^2) from fun h => not_lt.mpr hua h.2)]
      have hge:δ ≤ ‖y‖*sqrt u := by
       have hsq:a ≤ sqrt u := by rw [← Real.sqrt_sq ha0.le]; exact Real.sqrt_le_sqrt hua
       calc
        δ = ‖y‖*a := (mul_div_cancel₀ δ hny.ne').symm
        _ ≤ ‖y‖*sqrt u := mul_le_mul_of_nonneg_left hsq hny.le
      have h31:w (‖y‖*sqrt u) = (‖y‖*sqrt u)^(-(n:Q)) - ‖y‖^(-(n:Q)) := by
       dsimp [w]; rw [max_eq_right hge]
      have hsu := Real.sqrt_pos.mpr hu.1
      have h26:(‖y‖*sqrt u)^(-(n:Q)) = ‖y‖^(-(n:Q))*u^(-((n:Q) / 2)) := by
       rw [mul_rpow hny.le hsu.le,Real.sqrt_eq_rpow,← rpm hu.1.le]; congr 2; ring
      have h23:(u^(-((n:Q) / 2)) - 1)*u^((n:Q) / 2+s - 1) = (1 - u^((n:Q) / 2))*u^(s - 1) := by
       rw [sub_mul,one_mul,← rpa hu.1,show -((n:Q) / 2)+((n:Q) / 2+s - 1) = s - 1 by ring,
        show (n:Q) / 2+s - 1 = (n:Q) / 2+(s - 1) by ring,rpa hu.1]; ring
      have hpow:‖y‖^(n:Q)*‖y‖^(-(n:Q)) = 1 := by
       rw [← rpa hny,add_neg_cancel,rpow_zero]
      have heq:‖y‖^(n:Q)*(w (‖y‖*sqrt u)*u^((n:Q) / 2+s - 1) / (1 - u)^(s+1)) = h0 u := by
       rw [h31,h26]; dsimp only [h0]
       calc
        _ = (‖y‖^(n:Q)*‖y‖^(-(n:Q)))*((u^(-((n:Q) / 2)) - 1)*u^((n:Q) / 2+s - 1)) /
          (1 - u)^(s+1) := by ring
        _ = _ := by rw [hpow,one_mul,h23]
      rw [heq,sub_self]
    ·
     rw [indicator_of_notMem hu]
     exact Set.indicator_nonneg (fun u hu => by
      have hu1:u < 1 := lt_of_lt_of_le hu.2 (by nlinarith)
      have:u^((n:Q) / 2) ≤ 1 := rpow_le_one hu.1.le hu1.le (by positivity)
      exact div_nonneg (mul_nonneg (by linarith) (rp0 hu.1.le _))
       (rp0 (by linarith) _)) u)
private lemma q125 {n:ℕ} {s δ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hδ0:0 < δ) (hδ1:δ < 1) {g:W n -> Q} (hg:ContDiff Q ∞ g) {B:Q} (hB:∀ y,|g y| ≤ B) :
  let F:Q -> Q := fun ρ => ∫ y in ball (0:W n) ρ,(ρ^2 - ‖y‖^2)^s*fractional s g y
  (∫ y in unitBall n,
    (2*q0 n s*∫ ρ in Ioo (max δ ‖y‖) 1,(ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1))*fractional s g y) =
   (q0 n s / s)*(F 1 - δ^(-(n:Q))*F δ+(n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*F ρ) := by
 intro F
 obtain ⟨Cf,hCf0,hCf⟩ := q108 hn hs0 hs1 zero_le_one hg hB
 have h13:AEStronglyMeasurable (fractional s g) (V.restrict (unitBall n)) := by
  have htm:∀ k:ℕ,AEStronglyMeasurable (q102 s (1 / ((k:Q)+1)) g) (V.restrict (unitBall n)) := fun k => by
   unfold q102
   exact ((Measurable.aestronglyMeasurable (f := fun p:W n × W n =>
    (g p.1 - (g (p.1+p.2)+g (p.1 - p.2)) / 2) / ‖p.2‖^((n:Q)+2*s))
    (by have := hg.continuous; fun_prop)).integral_prod_right').restrict.const_mul _
  exact aestronglyMeasurable_of_tendsto_ae atTop htm (aem (q54 n) fun y hy =>
   (hCf y (by simp only [unitBall,mem_ball,mem_closedBall,dist_zero_right] at hy ⊢; exact hy.le)).2.2.2)
 have hpt:∀ᵐ y ∂(V.restrict (unitBall n)),
   (2*q0 n s*∫ ρ in Ioo (max δ ‖y‖) 1,(ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1))*fractional s g y =
    (q0 n s / s)*((1 - ‖y‖^2)^s*fractional s g y -
     (ball (0:W n) δ).indicator
      (fun y => δ^(-(n:Q))*((δ^2 - ‖y‖^2)^s*fractional s g y)) y +
     (n:Q)*∫ ρ in Ioo (max δ ‖y‖) 1,ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s*fractional s g y) := by
  filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn)] with y hy hy0
  have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
  have h1d := q120 hn hs0 hs1 (norm_pos_iff.mpr hy0) (le_max_right δ ‖y‖) (max_lt hδ1 hy1)
  have hind:(max δ ‖y‖)^(-(n:Q))*((max δ ‖y‖)^2 - ‖y‖^2)^s*fractional s g y =
    (ball (0:W n) δ).indicator
     (fun y => δ^(-(n:Q))*((δ^2 - ‖y‖^2)^s*fractional s g y)) y := by
   by_cases hlt:‖y‖ < δ
   ·
    rw [indicator_of_mem (show y ∈ ball (0:W n) δ by simpa [mem_ball] using hlt),
     max_eq_left hlt.le]; ring
   ·
    push Not at hlt
    rw [indicator_of_notMem (show y ∉ ball (0:W n) δ by simpa [mem_ball] using hlt),
     max_eq_right hlt,sub_self,zero_rpow hs0.ne',mul_zero,zero_mul]
  rw [integral_mul_const]
  have hmul:2*q0 n s*(∫ ρ in Ioo (max δ ‖y‖) 1,(ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1)) =
    (q0 n s / s)*(2*s*∫ ρ in Ioo (max δ ‖y‖) 1,(ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1)) := by
   field_simp [hs0.ne']
  rw [hmul,h1d,mul_assoc,add_mul,sub_mul,hind]; ring
 rw [integral_congr_ae hpt,icm]; congr 1
 have hi1:IntegrableOn (fun y:W n => (1 - ‖y‖^2)^s*fractional s g y) (unitBall n) V :=
  (integrableOn_const (C := Cf) (hs := measure_ball_lt_top.ne)).mono'
   ((Measurable.aestronglyMeasurable (by fun_prop)).mul h13)
   (aem (q54 n) fun y hy => by
    have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
    have h15:y ∈ closedBall (0:W n) 1 := by simpa [mem_closedBall] using hy1.le
    rw [nab,abs_mul,aN (rp0 (by nlinarith [norm_nonneg y]) _)]
    calc
     (1 - ‖y‖^2)^s * |fractional s g y| ≤ 1*Cf :=
       mul_le_mul (rpow_le_one (by nlinarith [norm_nonneg y]) (by nlinarith [norm_nonneg y]) hs0.le)
        (hCf y h15).2.1 (abs_nonneg _) zero_le_one
     _ = Cf := one_mul Cf)
 have hi2:IntegrableOn ((ball (0:W n) δ).indicator
   (fun y:W n => δ^(-(n:Q))*((δ^2 - ‖y‖^2)^s*fractional s g y))) (unitBall n) V :=
  (integrableOn_const (C := δ^(-(n:Q))*(δ^2)^s*Cf) (hs := measure_ball_lt_top.ne)).mono'
   ((((Measurable.aestronglyMeasurable (by fun_prop)).mul h13).const_mul _).indicator
    isOpen_ball.measurableSet)
   (aem (q54 n) fun y _ => by
    by_cases hlt:y ∈ ball (0:W n) δ
    ·
     rw [indicator_of_mem hlt]
     have hylt:‖y‖ < δ := by simpa [mem_ball] using hlt
     have h15:y ∈ closedBall (0:W n) 1 := by
      simpa [mem_closedBall] using (lt_trans hylt hδ1).le
     rw [nab,abs_mul,abs_mul,aN (rp0 hδ0.le _),
      aN (rp0 (by nlinarith [norm_nonneg y]) _),mul_assoc]
     exact mul_le_mul_of_nonneg_left (mul_le_mul
      (rpow_le_rpow (by nlinarith [norm_nonneg y]) (by nlinarith [norm_nonneg y]) hs0.le)
      (hCf y h15).2.1 (abs_nonneg _) (rp0 (sq_nonneg _) _)) (rp0 hδ0.le _)
    ·
     rw [indicator_of_notMem hlt,norm_zero]
     exact mul_nonneg (mul_nonneg (rp0 hδ0.le _) (rp0 (sq_nonneg _) _)) hCf0)
 let H:W n × Q -> Q := fun p =>
  if ‖p.1‖ < p.2 then p.2^(-((n:Q)+1))*(p.2^2 - ‖p.1‖^2)^s*fractional s g p.1 else 0
 have h12:Integrable H ((V.restrict (unitBall n)).prod (V.restrict (Ioo δ 1))) := by
  have h14:AEStronglyMeasurable H ((V.restrict (unitBall n)).prod (V.restrict (Ioo δ 1))) :=
   (((Measurable.aestronglyMeasurable
    (f := fun p:W n × Q => p.2^(-((n:Q)+1))*(p.2^2 - ‖p.1‖^2)^s)
    (by fun_prop)).mul h13.comp_fst).indicator
    (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)).congr
    (ae_of_all _ fun p => by dsimp [H]; by_cases h:‖p.1‖ < p.2 <;> simp [Set.indicator,h])
  have hdom:Integrable (fun _:W n × Q => δ^(-((n:Q)+1))*Cf)
    ((V.restrict (unitBall n)).prod (V.restrict (Ioo δ 1))) :=
   (integrableOn_const (C := δ^(-((n:Q)+1))) (hs := measure_ball_lt_top.ne)).mul_prod
    (integrableOn_const (C := Cf) (hs := measure_Ioo_lt_top.ne))
  refine hdom.mono' h14 ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((q54 n).prod mIoo)] with p hp
  dsimp only [H]; split_ifs with hlt
  ·
   have h15:p.1 ∈ closedBall (0:W n) 1 := by
    have hp1:‖p.1‖ < 1 := by simpa [unitBall,mem_ball] using hp.1
    simpa [mem_closedBall] using hp1.le
   rw [nab,abs_mul,abs_mul,aN (rp0 (lt_trans hδ0 hp.2.1).le _),
    aN (rp0 (by nlinarith [norm_nonneg p.1]) _)]
   have h1 := rpnp hδ0 hp.2.1.le (neg_nonpos.mpr (by positivity:(0:Q) ≤ (n:Q)+1))
   have h2:(p.2^2 - ‖p.1‖^2)^s ≤ 1 :=
    rpow_le_one (by nlinarith [norm_nonneg p.1]) (by nlinarith [hp.2.1,hp.2.2,norm_nonneg p.1]) hs0.le
   calc
    p.2^(-((n:Q)+1))*(p.2^2 - ‖p.1‖^2)^s * |fractional s g p.1|
     ≤ (δ^(-((n:Q)+1))*1)*Cf :=
      mul_le_mul (mul_le_mul h1 h2 (rp0 (by nlinarith [norm_nonneg p.1]) _)
       (rp0 hδ0.le _)) (hCf p.1 h15).2.1 (abs_nonneg _) (by positivity)
    _ = δ^(-((n:Q)+1))*Cf := by ring
  · rw [norm_zero]; exact mul_nonneg (rp0 hδ0.le _) hCf0
 have h11:∀ y ∈ unitBall n,
   (∫ ρ in Ioo (max δ ‖y‖) 1,ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s*fractional s g y) =
    ∫ ρ in Ioo δ 1,H (y,ρ) := fun y _ => by
  rw [← integral_indicator mIoo,← integral_indicator mIoo]
  congr 1; ext ρ
  by_cases hρm:ρ ∈ Ioo (max δ ‖y‖) 1
  ·
   rw [indicator_of_mem hρm,
    indicator_of_mem (show ρ ∈ Ioo δ 1 from ⟨lt_of_le_of_lt (le_max_left _ _) hρm.1,hρm.2⟩)]
   dsimp [H]; rw [if_pos (lt_of_le_of_lt (le_max_right _ _) hρm.1)]
  ·
   rw [indicator_of_notMem hρm]
   by_cases hρδ:ρ ∈ Ioo δ 1
   · rw [indicator_of_mem hρδ]; dsimp [H]; rw [if_neg (fun h => hρm ⟨max_lt hρδ.1 h,hρδ.2⟩)]
   · rw [indicator_of_notMem hρδ]
 have hi3:IntegrableOn (fun y:W n => (n:Q) *
   ∫ ρ in Ioo (max δ ‖y‖) 1,ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s*fractional s g y)
   (unitBall n) V :=
  (h12.integral_prod_left.const_mul (n:Q)).congr
   (aem (q54 n) fun y hy => by dsimp only; rw [h11 y hy])
 have hi12:IntegrableOn (fun y:W n => (1 - ‖y‖^2)^s*fractional s g y -
   (ball (0:W n) δ).indicator
    (fun y => δ^(-(n:Q))*((δ^2 - ‖y‖^2)^s*fractional s g y)) y) (unitBall n) V :=
  hi1.sub hi2
 rw [integral_add hi12 hi3,integral_sub hi1 hi2]
 have ht1:∫ y in unitBall n,(1 - ‖y‖^2)^s*fractional s g y = F 1 := by
  dsimp only [F,unitBall]; simp only [one_pow]
 have ht2:∫ y in unitBall n,(ball (0:W n) δ).indicator
    (fun y => δ^(-(n:Q))*((δ^2 - ‖y‖^2)^s*fractional s g y)) y = δ^(-(n:Q))*F δ := by
  rw [setIntegral_indicator isOpen_ball.measurableSet,
   show unitBall n ∩ ball (0:W n) δ = ball (0:W n) δ from
    Set.inter_eq_right.mpr (Metric.ball_subset_ball hδ1.le),
   icm]
 have ht3:∫ y in unitBall n,(n:Q) *
    ∫ ρ in Ioo (max δ ‖y‖) 1,ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s*fractional s g y =
   (n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*F ρ := by
  rw [icm]; congr 1
  rw [sIc (q54 n) h11,integral_integral_swap h12]
  refine sIc mIoo fun ρ hρ => ?_
  rw [← icm,← integral_indicator (q54 n),
   ← integral_indicator isOpen_ball.measurableSet]
  congr 1; ext y
  by_cases hyρ:y ∈ ball (0:W n) ρ
  ·
   have hylt:‖y‖ < ρ := by simpa [mem_ball] using hyρ
   rw [indicator_of_mem (show y ∈ unitBall n by simpa [unitBall,mem_ball] using lt_trans hylt hρ.2),
    indicator_of_mem hyρ]; dsimp [H]; rw [if_pos hylt]; ring
  ·
   rw [indicator_of_notMem hyρ]
   by_cases hyu:y ∈ unitBall n
   · rw [indicator_of_mem hyu]; dsimp [H]; rw [if_neg (by simpa [mem_ball] using hyρ)]
   · rw [indicator_of_notMem hyu]
 rw [ht1,ht2,ht3]
private lemma q126 {n:ℕ} {s δ:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  (hδ0:0 < δ) (hδ1:δ < 1) {g:W n -> Q} (hg:ContDiff Q ∞ g) {B:Q} (hB:∀ y,|g y| ≤ B) :
  let F:Q -> Q := fun ρ => ∫ y in ball (0:W n) ρ,(ρ^2 - ‖y‖^2)^s*fractional s g y
  F 1+(n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*F ρ =
   q2 n s*δ^(-(n:Q))*(∫ y in ball (0:W n) δ,g y) +
   (∫ y in unitBall n \ ball (0:W n) δ,
    (q2 n s*‖y‖^(-(n:Q)) -
     normalization n s*((n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y))*g y) -
   normalization n s*(∫ y in {y:W n | 1 < ‖y‖},
    (q73 s 1 y+(n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) := by
 intro F
 have hB0:0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
 have h19:∀ ρ > (0:Q),F ρ = q2 n s*(∫ y in ball (0:W n) ρ,g y) -
   normalization n s*(∫ y in {y:W n | ρ < ‖y‖},g y*q73 s ρ y) :=
  fun ρ hρ => q110 hn hs0 hs1 hρ hg hB
 let A:Q × W n -> Q := fun p => if ‖p.2‖ < p.1 then p.1^(-((n:Q)+1))*g p.2 else 0
 have h11:Integrable A ((V.restrict (Ioo δ 1)).prod (V.restrict (unitBall n))) := by
  have hdom:Integrable (fun _:Q × W n => δ^(-((n:Q)+1))*B)
    ((V.restrict (Ioo δ 1)).prod (V.restrict (unitBall n))) :=
   (integrableOn_const (C := δ^(-((n:Q)+1))) (hs := measure_Ioo_lt_top.ne)).mul_prod
    (integrableOn_const (C := B) (hs := measure_ball_lt_top.ne))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by
   have := hg.continuous
   exact Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_snd) measurable_fst)
    (by fun_prop) measurable_const)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (mIoo.prod (q54 n))] with p hp
  dsimp only [A]; split_ifs
  ·
   rw [nab,abs_mul,aN (rp0 (lt_trans hδ0 hp.1.1).le _)]
   exact mul_le_mul (rpnp hδ0 hp.1.1.le (neg_nonpos.mpr (by positivity)))
    (hB p.2) (abs_nonneg _) (rp0 hδ0.le _)
  · rw [norm_zero]; exact mul_nonneg (rp0 hδ0.le _) hB0
 have h12:∀ ρ ∈ Ioo δ 1,
   ρ^(-((n:Q)+1))*(∫ y in ball (0:W n) ρ,g y) = ∫ y in unitBall n,A (ρ,y) := fun ρ hρ => by
  rw [← icm,← integral_indicator isOpen_ball.measurableSet,
   ← integral_indicator (q54 n)]
  congr 1; ext y
  by_cases hy:y ∈ ball (0:W n) ρ
  ·
   have hylt:‖y‖ < ρ := by simpa [mem_ball] using hy
   rw [indicator_of_mem hy,indicator_of_mem (show y ∈ unitBall n by simpa [unitBall,mem_ball] using lt_trans hylt hρ.2)]
   dsimp [A]; rw [if_pos hylt]
  ·
   rw [indicator_of_notMem hy]
   by_cases hyu:y ∈ unitBall n
   · rw [indicator_of_mem hyu]; dsimp [A]; rw [if_neg (by simpa [mem_ball] using hy)]
   · rw [indicator_of_notMem hyu]
 have h13:(∫ y in unitBall n,g y) +
   (n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*(∫ y in ball (0:W n) ρ,g y) =
   δ^(-(n:Q))*(∫ y in ball (0:W n) δ,g y) +
   ∫ y in unitBall n \ ball (0:W n) δ,‖y‖^(-(n:Q))*g y := by
  rw [sIc mIoo h12,integral_integral_swap h11,← icm]
  have hcol:∀ y ∈ unitBall n,(n:Q)*∫ ρ in Ioo δ 1,A (ρ,y) = ((max δ ‖y‖)^(-(n:Q)) - 1)*g y := fun y hy => by
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   have h33:∫ ρ in Ioo δ 1,A (ρ,y) = (∫ ρ in Ioo (max δ ‖y‖) 1,ρ^(-((n:Q)+1)))*g y := by
    rw [← integral_mul_const,← integral_indicator mIoo,← integral_indicator mIoo]
    congr 1; ext ρ
    by_cases hρm:ρ ∈ Ioo (max δ ‖y‖) 1
    ·
     rw [indicator_of_mem (show ρ ∈ Ioo δ 1 from ⟨lt_of_le_of_lt (le_max_left _ _) hρm.1,hρm.2⟩),
      indicator_of_mem hρm]; dsimp [A]; rw [if_pos (lt_of_le_of_lt (le_max_right _ _) hρm.1)]
    ·
     rw [indicator_of_notMem hρm]
     by_cases hρδ:ρ ∈ Ioo δ 1
     · rw [indicator_of_mem hρδ]; dsimp [A]; rw [if_neg (fun h => hρm ⟨max_lt hρδ.1 h,hρδ.2⟩)]
     · rw [indicator_of_notMem hρδ]
   rw [h33,q114 hn (lt_of_lt_of_le hδ0 (le_max_left _ _)) (max_lt hδ1 hy1),one_rpow]
   have hn0:(n:Q) ≠ 0 := by positivity
   field_simp [hn0]
  have h24:IntegrableOn g (unitBall n) V :=
   (integrableOn_const (C := B) (hs := measure_ball_lt_top.ne)).mono' hg.continuous.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => by rw [nab]; exact hB y)
  rw [sIc (q54 n) hcol,
   ← integral_add h24 ((h11.integral_prod_right.const_mul (n:Q)).congr
    (aem (q54 n) hcol))]
  have h36:∫ y in unitBall n,(g y+((max δ ‖y‖)^(-(n:Q)) - 1)*g y) =
    ∫ y in unitBall n,(max δ ‖y‖)^(-(n:Q))*g y :=
   sIc (q54 n) fun _ _ => by ring
  rw [h36]
  have h29:IntegrableOn (fun y:W n => (max δ ‖y‖)^(-(n:Q))*g y) (unitBall n) V :=
   (integrableOn_const (C := δ^(-(n:Q))*B) (hs := measure_ball_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by have := hg.continuous; fun_prop))
    (ae_of_all _ fun y => by
     rw [nab,abs_mul,aN (rp0 (lt_of_lt_of_le hδ0 (le_max_left _ _)).le _)]
     exact mul_le_mul (rpnp hδ0 (le_max_left _ _) (neg_nonpos.mpr (by positivity)))
      (hB y) (abs_nonneg _) (rp0 hδ0.le _))
  have h34:unitBall n = ball (0:W n) δ ∪ (unitBall n \ ball (0:W n) δ) :=
   (union_sdiff_cancel (Metric.ball_subset_ball hδ1.le)).symm
  conv_lhs => rw [h34]
  rw [setIntegral_union disjoint_sdiff_self_right
   ((q54 n).diff isOpen_ball.measurableSet)
   (h29.mono_set (Metric.ball_subset_ball hδ1.le)) (h29.mono_set sdiff_subset)]
  congr 1
  ·
   rw [← icm]
   exact sIc isOpen_ball.measurableSet fun y hy => by
    rw [max_eq_left (by simpa [mem_ball] using hy:‖y‖ < δ).le]
  ·
   exact sIc ((q54 n).diff isOpen_ball.measurableSet) fun y hy => by
    rw [max_eq_right (by simpa [mem_ball] using hy.2:δ ≤ ‖y‖)]
 let Efun:Q × W n -> Q := fun p =>
  if p.1 < ‖p.2‖ then p.1^(-((n:Q)+1))*g p.2*q73 s p.1 p.2 else 0
 have h16:Integrable Efun ((V.restrict (Ioo δ 1)).prod V) := by
  have hK_m := q118 (n := n) s
  have h30:Measurable Efun := by
   have := hg.continuous
   exact Measurable.ite (measurableSet_lt measurable_fst (measurable_norm.comp measurable_snd))
    (by fun_prop) measurable_const
  refine ⟨h30.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,lintegral_prod _ h30.enorm.aemeasurable]
  set I1 := ∫ u in {u:W n | (1:Q) < ‖u‖},q73 s 1 u
  have h21:0 ≤ I1 := setIntegral_nonneg (measurableSet_lt measurable_const measurable_norm)
   fun u _ => q116 s 1 u
  have h31:∀ ρ ∈ Ioo δ 1,(∫⁻ y:W n,‖Efun (ρ,y)‖ₑ) ≤ ENNReal.ofReal (B*I1*δ^(-1:Q)) := fun ρ hρ => by
   have hρ0 := lt_trans hδ0 hρ.1
   have hle1:(∫⁻ y:W n,‖Efun (ρ,y)‖ₑ) ≤
     ∫⁻ y in {y:W n | ρ < ‖y‖},ENNReal.ofReal (ρ^(-((n:Q)+1))*B*q73 s ρ y) := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_norm)]
    refine lintegral_mono fun y => ?_
    by_cases hy:ρ < ‖y‖
    ·
     rw [indicator_of_mem (show y ∈ {y:W n | ρ < ‖y‖} from hy),Real.enorm_eq_ofReal_abs]
     apply ENNReal.ofReal_le_ofReal
     dsimp [Efun]; rw [if_pos hy,abs_mul,abs_mul,aN (rp0 hρ0.le _),
      aN (q116 s ρ y)]
     exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB y) (rp0 hρ0.le _))
      (q116 s ρ y)
    ·
     rw [indicator_of_notMem (show y ∉ {y:W n | ρ < ‖y‖} from hy)]
     dsimp [Efun]; rw [if_neg hy,enorm_zero]
   refine le_trans hle1 ?_
   rw [← ofReal_integral_eq_lintegral_ofReal ((q105 hn hs0 hs1 hρ0).const_mul (ρ^(-((n:Q)+1))*B))
    (ae_of_all _ fun y => mul_nonneg (mul_nonneg (rp0 hρ0.le _) hB0) (q116 s ρ y)),
    icm]
   have h22:∫ y in {y:W n | ρ < ‖y‖},q73 s ρ y = ρ^n*I1 := by
    have himg:(fun u:W n => ρ • u) '' {u:W n | (1:Q) < ‖u‖} = {y:W n | ρ < ‖y‖} := by
     ext y; constructor
     · rintro ⟨u,hu,rfl⟩; simp only [Set.mem_ofPred_eq,norm_smul,nnn hρ0.le] at hu ⊢; nlinarith
     ·
      intro hy; simp only [Set.mem_ofPred_eq] at hy
      refine ⟨ρ⁻¹ • y,?_,smul_inv_smul₀ hρ0.ne' y⟩
      simp only [Set.mem_ofPred_eq,norm_smul,nnn (inv_nonneg.mpr hρ0.le)]
      rw [lt_inv_mul_iff₀ hρ0,mul_one]; exact hy
    rw [← himg,q96 hρ0 (measurableSet_lt measurable_const measurable_norm)]
    congr 1; exact sIc (measurableSet_lt measurable_const measurable_norm) fun u _ => q117 hρ0 u
   rw [h22]; apply ENNReal.ofReal_le_ofReal
   have hpow:ρ^(-((n:Q)+1))*ρ^n = ρ^(-1:Q) := by
    rw [← rpow_natCast ρ n,← rpa hρ0]; congr 1; ring
   calc
    ρ^(-((n:Q)+1))*B*(ρ^n*I1) = B*I1*(ρ^(-((n:Q)+1))*ρ^n) := by ring
    _ ≤ B*I1*δ^(-1:Q) := by
      rw [hpow]; exact mul_le_mul_of_nonneg_left (rpnp hδ0 hρ.1.le (by norm_num))
       (mul_nonneg hB0 h21)
  calc
   (∫⁻ ρ in Ioo δ 1,∫⁻ y:W n,‖Efun (ρ,y)‖ₑ)
    ≤ ∫⁻ _ in Ioo δ 1,ENNReal.ofReal (B*I1*δ^(-1:Q)) :=
     lintegral_mono_ae (aem mIoo h31)
   _ = ENNReal.ofReal (B*I1*δ^(-1:Q))*V (Ioo δ 1) := setLIntegral_const _ _
   _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
 have h17:∀ ρ ∈ Ioo δ 1,
   ρ^(-((n:Q)+1))*(∫ y in {y:W n | ρ < ‖y‖},g y*q73 s ρ y) = ∫ y:W n,Efun (ρ,y) := fun ρ _ => by
  rw [← icm,← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  congr 1; ext y
  by_cases hy:ρ < ‖y‖
  · rw [indicator_of_mem (show y ∈ {y:W n | ρ < ‖y‖} from hy)]; dsimp [Efun]; rw [if_pos hy]; ring
  · rw [indicator_of_notMem (show y ∉ {y:W n | ρ < ‖y‖} from hy)]; dsimp [Efun]; rw [if_neg hy]
 have h14:∀ y ∈ unitBall n \ ball (0:W n) δ,
   ∫ ρ in Ioo δ 1,Efun (ρ,y) = (∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)*g y := fun y hy => by
  have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy.1
  rw [← integral_mul_const,← integral_indicator mIoo,← integral_indicator mIoo]
  congr 1; ext ρ
  by_cases hρ:ρ ∈ Ioo δ ‖y‖
  ·
   rw [indicator_of_mem (show ρ ∈ Ioo δ 1 from ⟨hρ.1,lt_trans hρ.2 hy1⟩),indicator_of_mem hρ]
   dsimp [Efun]; rw [if_pos hρ.2]; ring
  ·
   rw [indicator_of_notMem hρ]
   by_cases hρ1:ρ ∈ Ioo δ 1
   · rw [indicator_of_mem hρ1]; dsimp [Efun]; rw [if_neg (fun h => hρ ⟨hρ1.1,h⟩)]
   · rw [indicator_of_notMem hρ1]
 have h15:∀ y ∈ {y:W n | (1:Q) < ‖y‖},
   ∫ ρ in Ioo δ 1,Efun (ρ,y) = (∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y := fun y hy => by
  rw [← integral_mul_const]
  exact sIc mIoo fun ρ hρ => by dsimp [Efun]; rw [if_pos (lt_trans hρ.2 hy)]; ring
 have h18:(∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*∫ y in {y:W n | ρ < ‖y‖},g y*q73 s ρ y) =
   (∫ y in unitBall n \ ball (0:W n) δ,(∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) +
   (∫ y in {y:W n | 1 < ‖y‖},(∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) := by
  rw [sIc mIoo h17,integral_integral_swap h16]
  have htot := h16.integral_prod_right
  have h32 := setIntegral_congr_set (f := fun y:W n => ∫ ρ in Ioo δ 1,Efun (ρ,y)) (q95 hn 1)
  rw [← integral_add_compl (s := unitBall n) (q54 n) htot,
   show (∫ y in (unitBall n)ᶜ,∫ ρ in Ioo δ 1,Efun (ρ,y)) =
    ∫ y in {y:W n | 1 < ‖y‖},∫ ρ in Ioo δ 1,Efun (ρ,y) from h32.symm]
  congr 1
  ·
   have h34:unitBall n = ball (0:W n) δ ∪ (unitBall n \ ball (0:W n) δ) :=
    (union_sdiff_cancel (Metric.ball_subset_ball hδ1.le)).symm
   conv_lhs => rw [h34]
   rw [setIntegral_union disjoint_sdiff_self_right
    ((q54 n).diff isOpen_ball.measurableSet) htot.integrableOn htot.integrableOn]
   have h37:∫ y in ball (0:W n) δ,∫ ρ in Ioo δ 1,Efun (ρ,y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
     setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => by
      have hylt:‖y‖ < δ := by simpa [mem_ball] using hy
      dsimp [Efun]; rw [if_neg (not_lt.mpr (lt_trans hylt hρ.1).le)]
   rw [h37,zero_add]
   exact sIc ((q54 n).diff isOpen_ball.measurableSet) h14
  · exact sIc (measurableSet_lt measurable_const measurable_norm) h15
 have h20:∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*F ρ =
   q2 n s*(∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*∫ y in ball (0:W n) ρ,g y) -
   normalization n s*(∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*∫ y in {y:W n | ρ < ‖y‖},g y*q73 s ρ y) := by
  have hiA:IntegrableOn (fun ρ:Q => q2 n s*(ρ^(-((n:Q)+1)) *
    ∫ y in ball (0:W n) ρ,g y)) (Ioo δ 1) V :=
   (h11.integral_prod_left.const_mul (q2 n s)).congr
    (aem mIoo fun ρ hρ => by dsimp only; rw [← h12 ρ hρ])
  have hiE:IntegrableOn (fun ρ:Q => normalization n s*(ρ^(-((n:Q)+1)) *
    ∫ y in {y:W n | ρ < ‖y‖},g y*q73 s ρ y)) (Ioo δ 1) V :=
   (h16.integral_prod_left.const_mul (normalization n s)).congr
    (aem mIoo fun ρ hρ => by dsimp only; rw [← h17 ρ hρ])
  rw [sIc mIoo
   (g := fun ρ => q2 n s*(ρ^(-((n:Q)+1))*∫ y in ball (0:W n) ρ,g y) -
    normalization n s*(ρ^(-((n:Q)+1))*∫ y in {y:W n | ρ < ‖y‖},g y*q73 s ρ y))
   (fun ρ hρ => by rw [h19 ρ (lt_trans hδ0 hρ.1)]; ring),
   integral_sub hiA hiE,icm,icm]
 rw [h19 1 zero_lt_one,h20,show ball (0:W n) 1 = unitBall n from rfl]
 have h25:IntegrableOn (fun y:W n => q2 n s*‖y‖^(-(n:Q))*g y)
   (unitBall n \ ball (0:W n) δ) V :=
  (integrableOn_const (C := |q2 n s| * δ^(-(n:Q))*B)
   (hs := (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne)).mono'
   (Measurable.aestronglyMeasurable (by have := hg.continuous; fun_prop))
   (aem ((q54 n).diff isOpen_ball.measurableSet) fun y hy => by
    have hge:δ ≤ ‖y‖ := by simpa [mem_ball] using hy.2
    rw [nab,abs_mul,abs_mul,aN (rp0 (lt_of_lt_of_le hδ0 hge).le _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
     (rpnp hδ0 hge (neg_nonpos.mpr (by positivity))) (abs_nonneg _))
     (hB y) (abs_nonneg _) (by positivity))
 have h26:IntegrableOn (fun y:W n => normalization n s*((n:Q) *
   ∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)*g y)
   (unitBall n \ ball (0:W n) δ) V :=
  ((h16.integral_prod_right.integrableOn (s := unitBall n \ ball (0:W n) δ)).const_mul
   (normalization n s*(n:Q))).congr
   (aem ((q54 n).diff isOpen_ball.measurableSet) fun y hy => by
    dsimp only; rw [h14 y hy]; ring)
 have h27:IntegrableOn (fun y:W n => q73 s 1 y*g y) {y:W n | 1 < ‖y‖} V :=
  ((q105 hn hs0 hs1 zero_lt_one).const_mul B).mono'
   ((q105 hn hs0 hs1 zero_lt_one).aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable.restrict)
   (aem (measurableSet_lt measurable_const measurable_norm) fun y _ => by
    rw [nab,abs_mul,aN (q116 s 1 y),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y) (q116 s 1 y))
 have h28:IntegrableOn (fun y:W n => ((n:Q) *
   ∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) {y:W n | 1 < ‖y‖} V :=
  ((h16.integral_prod_right.integrableOn (s := {y:W n | 1 < ‖y‖})).const_mul (n:Q)).congr
   (aem (measurableSet_lt measurable_const measurable_norm) fun y hy => by
    dsimp only; rw [h15 y hy]; ring)
 have h35:q2 n s*(∫ y in unitBall n \ ball (0:W n) δ,‖y‖^(-(n:Q))*g y) -
   normalization n s*((n:Q)*∫ y in unitBall n \ ball (0:W n) δ,
    (∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) =
   ∫ y in unitBall n \ ball (0:W n) δ,
    (q2 n s*‖y‖^(-(n:Q)) -
     normalization n s*((n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y))*g y := by
  have heq1:q2 n s*(∫ y in unitBall n \ ball (0:W n) δ,‖y‖^(-(n:Q))*g y) =
    ∫ y in unitBall n \ ball (0:W n) δ,q2 n s*‖y‖^(-(n:Q))*g y := by
   rw [← icm]
   exact sIc ((q54 n).diff isOpen_ball.measurableSet) fun _ _ => by ring
  have heq2:normalization n s*((n:Q)*∫ y in unitBall n \ ball (0:W n) δ,
     (∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) =
    ∫ y in unitBall n \ ball (0:W n) δ,
     normalization n s*((n:Q)*∫ ρ in Ioo δ ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)*g y := by
   rw [← icm,← icm]
   exact sIc ((q54 n).diff isOpen_ball.measurableSet) fun _ _ => by ring
  rw [heq1,heq2,← integral_sub h25 h26]
  exact sIc ((q54 n).diff isOpen_ball.measurableSet) fun _ _ => by ring
 have h23:(∫ y in {y:W n | 1 < ‖y‖},g y*q73 s 1 y) +
   (n:Q)*∫ y in {y:W n | 1 < ‖y‖},(∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y =
   ∫ y in {y:W n | 1 < ‖y‖},
    (q73 s 1 y+(n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y := by
  have heq1:(∫ y in {y:W n | 1 < ‖y‖},g y*q73 s 1 y) =
    ∫ y in {y:W n | 1 < ‖y‖},q73 s 1 y*g y :=
   sIc (measurableSet_lt measurable_const measurable_norm) fun _ _ => mul_comm _ _
  have heq2:(n:Q)*∫ y in {y:W n | 1 < ‖y‖},
     (∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y =
    ∫ y in {y:W n | 1 < ‖y‖},
     ((n:Q)*∫ ρ in Ioo δ 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y := by
   rw [← icm]
   exact sIc (measurableSet_lt measurable_const measurable_norm) fun _ _ => by ring
  rw [heq1,heq2,← integral_add h27 h28]
  exact sIc (measurableSet_lt measurable_const measurable_norm) fun _ _ => by ring
 linear_combination q2 n s*h13+h35 - normalization n s*h23 -
  normalization n s*(n:Q)*h18
private lemma q127 {n:ℕ} {g:W n -> Q} (hg:ContDiff Q ∞ g) (hg0:g 0 = 0) :
  ∃ L:Q,0 ≤ L /\ ∀ y ∈ unitBall n,|g y| ≤ L*‖y‖ := by
 have hc1:Continuous (fderiv Q g) := hg.continuous_fderiv (by simp)
 let e:Fin n -> W n := fun i => EuclideanSpace.single i (1:Q)
 have h11:∀ i:Fin n,∃ Mi:Q,0 ≤ Mi /\
   ∀ z ∈ closedBall (0:W n) 1,|fderiv Q g z (e i)| ≤ Mi := fun i => by
  have hc_i:Continuous (fun z:W n => fderiv Q g z (e i)) :=
   (ContinuousLinearMap.apply Q Q (e i)).continuous.comp hc1
  obtain ⟨z0,_,hz0⟩ := (isCompact_closedBall (0:W n) 1).exists_isMaxOn
   (nonempty_closedBall.mpr zero_le_one) hc_i.abs.continuousOn
  exact ⟨|fderiv Q g z0 (e i)|,abs_nonneg _,fun z hz => hz0 hz⟩
 choose Mi hMi0 hMi using h11
 refine ⟨∑ i:Fin n,Mi i,Finset.sum_nonneg fun i _ => hMi0 i,fun y hy => ?_⟩
 have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
 have h12:∀ t:Q,HasDerivAt (fun u:Q => u • y) y t := fun t => by
  have h := (hasDerivAt_id t).smul_const y; rwa [one_smul] at h
 have hder:∀ t ∈ Icc (0:Q) 1,HasDerivAt (fun u:Q => g (u • y)) (fderiv Q g (t • y) y) t :=
  fun t _ => (hg.differentiable (by simp) (t • y)).hasFDerivAt.comp_hasDerivAt t (h12 t)
 have hM_t:∀ t ∈ Icc (0:Q) 1,‖fderiv Q g (t • y) y‖ ≤ (∑ i:Fin n,Mi i)*‖y‖ := fun t ht => by
  have hty:t • y ∈ closedBall (0:W n) 1 := by
   simp only [mem_closedBall,dist_zero_right,norm_smul,nnn ht.1]
   nlinarith [ht.2,norm_nonneg y]
  have h13:y = ∑ i:Fin n,y i • e i := by ext k; simp [e,Finset.sum_apply,Pi.single_apply]
  have hexp:fderiv Q g (t • y) y = ∑ i:Fin n,y i*fderiv Q g (t • y) (e i) := by
   let L := fderiv Q g (t • y); change L y = _; conv_lhs => rw [h13]
   simp only [map_sum,map_smul,smul_eq_mul]; rfl
  rw [nab,hexp]
  calc
   |∑ i:Fin n,y i*fderiv Q g (t • y) (e i)|
    ≤ ∑ i:Fin n,|y i*fderiv Q g (t • y) (e i)| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ i:Fin n,Mi i*‖y‖ := Finset.sum_le_sum fun i _ => by
     rw [abs_mul]
     have hyi : |y i| ≤ ‖y‖ := by simpa [nab] using PiLp.norm_apply_le y i
     calc
      |y i| * |fderiv Q g (t • y) (e i)| ≤ ‖y‖*Mi i :=
        mul_le_mul hyi (hMi i _ hty) (abs_nonneg _) (norm_nonneg y)
      _ = Mi i*‖y‖ := mul_comm _ _
   _ = (∑ i:Fin n,Mi i)*‖y‖ := (Finset.sum_mul _ _ _).symm
 have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun t ht => (hder t ht).hasDerivWithinAt) hM_t (convex_Icc 0 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
 simpa [nab,hg0] using hmvt
theorem q128 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {f:W n -> Q} (hf:ContDiff Q ∞ f) {B:Q} (hB:∀ y,|f y| ≤ B) :
  f 0 = (∫ y in unitBall n,green s (0:W n) y*fractional s f y) +
   ∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*f y := by
 let g:W n -> Q := fun y => f y - f 0
 have hg:ContDiff Q ∞ g := hf.sub contDiff_const
 set B1 := B + |f 0|
 have hBg:∀ y:W n,|g y| ≤ B1 := fun y => by dsimp [g,B1]; linarith [abs_sub (f y) (f 0),hB y]
 have hB1:0 ≤ B1 := le_trans (abs_nonneg (g 0)) (hBg 0)
 have h28:∀ y:W n,fractional s g y = fractional s f y := fun y => by
  unfold fractional; congr 1; exact integral_congr_ae (ae_of_all _ fun w => by dsimp [g]; ring)
 obtain ⟨L,hL0,hLip_g⟩ := q127 hg (sub_self (f 0))
 obtain ⟨Cf,hCf0,hCf⟩ := q108 hn hs0 hs1 zero_le_one hg hBg
 have h29:AEStronglyMeasurable (fractional s g) (V.restrict (unitBall n)) := by
  have htm:∀ k:ℕ,AEStronglyMeasurable (q102 s (1 / ((k:Q)+1)) g) (V.restrict (unitBall n)) := fun k => by
   unfold q102
   exact ((Measurable.aestronglyMeasurable (f := fun p:W n × W n =>
    (g p.1 - (g (p.1+p.2)+g (p.1 - p.2)) / 2) / ‖p.2‖^((n:Q)+2*s))
    (by have := hg.continuous; fun_prop)).integral_prod_right').restrict.const_mul _
  exact aestronglyMeasurable_of_tendsto_ae atTop htm (aem (q54 n) fun y hy =>
   (hCf y (by simp only [unitBall,mem_ball,mem_closedBall,dist_zero_right] at hy ⊢; exact hy.le)).2.2.2)
 let δ:ℕ -> Q := fun k => 1 / ((k:Q)+2)
 have hδ0:∀ k:ℕ,0 < δ k := fun k => by dsimp [δ]; positivity
 have hδ1:∀ k:ℕ,δ k < 1 := fun k => by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
 have hδ_tendsto:Tendsto δ atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have hδ2s_tendsto:Tendsto (fun k:ℕ => (δ k)^(2*s)) atTop (𝓝 0) := by
  have h := (continuous_rpow_const (by positivity:0 ≤ 2*s)).continuousAt.tendsto.comp hδ_tendsto
  rw [zero_rpow (by positivity:2*s ≠ 0)] at h; exact h
 let F:Q -> Q := fun ρ => ∫ y in ball (0:W n) ρ,(ρ^2 - ‖y‖^2)^s*fractional s g y
 let Gtrunc:ℕ -> W n -> Q := fun k y =>
  2*q0 n s*∫ ρ in Ioo (max (δ k) ‖y‖) 1,(ρ^2 - ‖y‖^2)^(s - 1) / ρ^(n - 1)
 have h36:Tendsto (fun k:ℕ => ∫ y in unitBall n,Gtrunc k y*fractional s g y) atTop
   (𝓝 (∫ y in unitBall n,green s (0:W n) y*fractional s g y)) := by
  have h17:∀ k:ℕ,AEStronglyMeasurable (Gtrunc k) (V.restrict (unitBall n)) := fun k => by
   have hm:Measurable (fun y:W n => (q0 n s / s)*((1 - ‖y‖^2)^s -
     (max (δ k) ‖y‖)^(-(n:Q))*((max (δ k) ‖y‖)^2 - ‖y‖^2)^s +
     (n:Q)*∫ ρ in Ioo (δ k) 1,
      if ‖y‖ < ρ then ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s else 0)) :=
    (((by fun_prop:Measurable (fun y:W n => (1 - ‖y‖^2)^s -
      (max (δ k) ‖y‖)^(-(n:Q))*((max (δ k) ‖y‖)^2 - ‖y‖^2)^s))).add
     (((Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const).stronglyMeasurable.integral_prod_right.measurable).const_mul _)).const_mul _
   refine hm.aestronglyMeasurable.congr ?_
   filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn)] with y hy hy0
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   have h1d := q120 hn hs0 hs1 (norm_pos_iff.mpr hy0) (le_max_right (δ k) ‖y‖) (max_lt (hδ1 k) hy1)
   have hset:∫ ρ in Ioo (δ k) 1,(if ‖y‖ < ρ then ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s else 0) =
     ∫ ρ in Ioo (max (δ k) ‖y‖) 1,ρ^(-((n:Q)+1))*(ρ^2 - ‖y‖^2)^s := by
    rw [← integral_indicator mIoo,← integral_indicator mIoo]
    congr 1; ext ρ
    by_cases hρm:ρ ∈ Ioo (max (δ k) ‖y‖) 1
    ·
     rw [indicator_of_mem (show ρ ∈ Ioo (δ k) 1 from ⟨lt_of_le_of_lt (le_max_left _ _) hρm.1,hρm.2⟩),
      indicator_of_mem hρm,if_pos (lt_of_le_of_lt (le_max_right _ _) hρm.1)]
    ·
     rw [indicator_of_notMem hρm]
     by_cases hρδ:ρ ∈ Ioo (δ k) 1
     · rw [indicator_of_mem hρδ,if_neg (fun h => hρm ⟨max_lt hρδ.1 h,hρδ.2⟩)]
     · rw [indicator_of_notMem hρδ]
   rw [hset,← h1d]; dsimp [Gtrunc]; field_simp [hs0.ne']
  refine tendsto_integral_of_dominated_convergence (fun y => green s (0:W n) y*Cf)
   (fun k => (h17 k).mul h29) ((q121 hn hs0 hs1).mul_const Cf) (fun k => ?_) ?_
  ·
   filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn)] with y hy hy0
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   have hny:0 < ‖y‖ := norm_pos_iff.mpr hy0
   have h47:y ∈ closedBall (0:W n) 1 := by simpa [mem_closedBall] using hy1.le
   have h18:0 ≤ Gtrunc k y := mul_nonneg (by have := q9 hn hs0; positivity)
    (setIntegral_nonneg mIoo fun ρ hρ => by
     have h1:‖y‖ < ρ := lt_of_le_of_lt (le_max_right _ _) hρ.1
     have h2:0 < ρ := lt_trans hny h1
     have h3:0 < ρ^2 - ‖y‖^2 := by nlinarith
     positivity)
   have h16:Gtrunc k y ≤ green s (0:W n) y := by
    rw [q66 hn hs0 hy0 hy]; dsimp [Gtrunc]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (q119 hs0 hs1 hny le_rfl hy1)
     (aem mIoo fun ρ hρ => by
      dsimp only [Pi.zero_apply]
      have h1 := lt_trans hny hρ.1
      have h2:0 < ρ^2 - ‖y‖^2 := by nlinarith [hρ.1]
      positivity)
     (Eventually.of_forall (Ioo_subset_Ioo_left (le_max_right _ _)))) (by have := q9 hn hs0; positivity)
   rw [nab,abs_mul,aN h18]
   exact mul_le_mul h16 (hCf y h47).2.1 (abs_nonneg _) (q68 hn hs0 0 y)
  ·
   filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn)] with y hy hy0
   refine tendsto_const_nhds.congr' ((hδ_tendsto.eventually (ge_mem_nhds (norm_pos_iff.mpr hy0))).mono fun k hk => ?_)
   rw [q66 hn hs0 hy0 hy]; dsimp [Gtrunc]; rw [max_eq_right hk]
 have hterm_Fδ:Tendsto (fun k:ℕ => (δ k)^(-(n:Q))*F (δ k)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_) (by simpa using hδ2s_tendsto.const_mul ((V:Measure (W n)).real (unitBall n)*Cf))
  have hδk0 := hδ0 k; have hδk1 := hδ1 k
  rw [nab,abs_mul,aN (rp0 hδk0.le _)]
  have hdom:IntegrableOn (fun _:W n => ((δ k)^2)^s*Cf) (ball (0:W n) (δ k)) V :=
   integrableOn_const (hs := measure_ball_lt_top.ne)
  have h15 : |F (δ k)| ≤ (δ k)^((n:Q)+2*s)*((V:Measure (W n)).real (unitBall n)*Cf) := by
   dsimp only [F]
   have hle1 : |∫ y in ball (0:W n) (δ k),((δ k)^2 - ‖y‖^2)^s*fractional s g y| ≤
     ∫ _ in ball (0:W n) (δ k),((δ k)^2)^s*Cf := by
    have h26:∀ y ∈ ball (0:W n) (δ k),
      ‖((δ k)^2 - ‖y‖^2)^s*fractional s g y‖ ≤ ((δ k)^2)^s*Cf := fun y hy => by
     have hylt:‖y‖ < δ k := by simpa [mem_ball] using hy
     have h47:y ∈ closedBall (0:W n) 1 := by
      simpa [mem_closedBall] using (lt_trans hylt hδk1).le
     rw [nab,abs_mul,aN (rp0 (by nlinarith [norm_nonneg y]) _)]
     exact mul_le_mul (rpow_le_rpow (by nlinarith [norm_nonneg y]) (by nlinarith [norm_nonneg y]) hs0.le)
      (hCf y h47).2.1 (abs_nonneg _) (rp0 (sq_nonneg _) _)
    have h33:IntegrableOn (fun y:W n => ((δ k)^2 - ‖y‖^2)^s*fractional s g y)
      (ball (0:W n) (δ k)) V :=
     hdom.mono' ((Measurable.aestronglyMeasurable
      (f := fun y:W n => ((δ k)^2 - ‖y‖^2)^s) (by fun_prop)).mul
      (h29.mono_set (show ball (0:W n) (δ k) ⊆ unitBall n from Metric.ball_subset_ball hδk1.le)))
      (aem isOpen_ball.measurableSet h26)
    calc
     _ ≤ ∫ y in ball (0:W n) (δ k),‖((δ k)^2 - ‖y‖^2)^s*fractional s g y‖ :=
       norm_integral_le_integral_norm _
     _ ≤ _ := setIntegral_mono_on h33.norm hdom isOpen_ball.measurableSet h26
   refine le_trans hle1 ?_
   rw [setIntegral_const,smul_eq_mul,q113 hδk0,
    show ((δ k)^2)^s = (δ k)^(2*s) by
     rw [show (δ k)^2 = (δ k)^(2:Q) by norm_cast,← rpm hδk0.le],
    ← rpow_natCast (δ k) n]
   have hpow:(δ k)^(n:Q)*(δ k)^(2*s) = (δ k)^((n:Q)+2*s) := (rpa hδk0 _ _).symm
   exact le_of_eq (by
    calc
     (δ k)^(n:Q)*(V:Measure (W n)).real (unitBall n)*((δ k)^(2*s)*Cf)
      = ((δ k)^(n:Q)*(δ k)^(2*s))*((V:Measure (W n)).real (unitBall n)*Cf) := by ring
     _ = _ := by rw [hpow])
  have hpow:(δ k)^(-(n:Q))*(δ k)^((n:Q)+2*s) = (δ k)^(2*s) := by
   rw [← rpa hδk0]; congr 1; ring
  calc
   (δ k)^(-(n:Q)) * |F (δ k)|
    ≤ (δ k)^(-(n:Q))*((δ k)^((n:Q)+2*s)*((V:Measure (W n)).real (unitBall n)*Cf)) :=
     mul_le_mul_of_nonneg_left h15 (rp0 hδk0.le _)
   _ = (V:Measure (W n)).real (unitBall n)*Cf*((δ k)^(-(n:Q))*(δ k)^((n:Q)+2*s)) := by ring
   _ = _ := by rw [hpow]
 have h44:Tendsto (fun k:ℕ =>
   q2 n s*(δ k)^(-(n:Q))*∫ y in ball (0:W n) (δ k),g y) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_)
   (by simpa using hδ_tendsto.const_mul (|q2 n s| * (V:Measure (W n)).real (unitBall n)*L))
  have hδk0 := hδ0 k; have hδk1 := hδ1 k
  rw [nab,abs_mul,abs_mul,aN (rp0 hδk0.le _)]
  have h30 : |∫ y in ball (0:W n) (δ k),g y| ≤
    (δ k)^n*(V:Measure (W n)).real (unitBall n)*(L*δ k) := by
   calc
    _ ≤ ∫ y in ball (0:W n) (δ k),‖g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in ball (0:W n) (δ k),L*δ k :=
      setIntegral_mono_on
       (((integrableOn_const (C := B1) (hs := measure_ball_lt_top.ne)).mono'
        hg.continuous.aestronglyMeasurable.restrict (ae_of_all _ fun y => by rw [nab]; exact hBg y)).norm)
       (integrableOn_const (hs := measure_ball_lt_top.ne)) isOpen_ball.measurableSet fun y hy => by
        have hylt:‖y‖ < δ k := by simpa [mem_ball] using hy
        rw [nab]
        exact le_trans (hLip_g y (by simpa [unitBall,mem_ball] using lt_trans hylt hδk1))
         (mul_le_mul_of_nonneg_left hylt.le hL0)
    _ = (δ k)^n*(V:Measure (W n)).real (unitBall n)*(L*δ k) := by
      rw [setIntegral_const,smul_eq_mul,q113 hδk0]
  have hpow:(δ k)^(-(n:Q))*(δ k)^n = 1 := by
   rw [← rpow_natCast (δ k) n,← rpa hδk0,neg_add_cancel,rpow_zero]
  calc
   |q2 n s| * (δ k)^(-(n:Q)) * |∫ y in ball (0:W n) (δ k),g y|
    ≤ |q2 n s| * (δ k)^(-(n:Q)) *
      ((δ k)^n*(V:Measure (W n)).real (unitBall n)*(L*δ k)) :=
     mul_le_mul_of_nonneg_left h30 (by positivity)
   _ = |q2 n s| * ((δ k)^(-(n:Q))*(δ k)^n)*(V:Measure (W n)).real (unitBall n)*L*δ k := by ring
   _ = _ := by rw [hpow,mul_one]
 have h43:Tendsto (fun k:ℕ =>
   ∫ y in unitBall n \ ball (0:W n) (δ k),
    (q2 n s*‖y‖^(-(n:Q)) -
     normalization n s*((n:Q)*∫ ρ in Ioo (δ k) ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y))*g y)
   atTop (𝓝 0) := by
  let Dfun:ℕ -> W n -> Q := fun k y =>
   (unitBall n \ ball (0:W n) (δ k)).indicator
    (fun y => (q2 n s*‖y‖^(-(n:Q)) -
     normalization n s*((n:Q)*∫ ρ in Ioo (δ k) ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y))*g y) y
  have hrew:(fun k:ℕ => ∫ y in unitBall n \ ball (0:W n) (δ k),
     (q2 n s*‖y‖^(-(n:Q)) -
      normalization n s*((n:Q)*∫ ρ in Ioo (δ k) ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y))*g y) =
    fun k => ∫ y in unitBall n,Dfun k y := by
   ext k; dsimp only [Dfun]
   rw [setIntegral_indicator ((q54 n).diff isOpen_ball.measurableSet),
    Set.inter_eq_right.mpr sdiff_subset]
  rw [hrew,show (0:Q) = ∫ _ in unitBall n,(0:Q) by simp]
  let h0:Q -> Q := fun u => (1 - u^((n:Q) / 2))*u^(s - 1) / (1 - u)^(s+1)
  have h32:IntegrableOn h0 (Ioo (0:Q) 1) V := by
   have hpos:0 < ∫ u in Ioo (0:Q) 1,h0 u := by
    dsimp only [h0]; rw [q27 (p := (n:Q) / 2) (by positivity) hs0 hs1]
    have := q6 hn hs0; have := Gamma_pos_of_pos (by linarith:0 < 1 - s)
    have := q5 hn; positivity
   exact q55 hpos.ne'
  have h19:0 < q2 n s := by
   rw [← q14 hn hs0 hs1]
   have := q8 hn hs0 hs1; have := q11 hn hs0
   have := q6 hn hs0; have := Gamma_pos_of_pos (by linarith:0 < 1 - s)
   have := q5 hn; positivity
  have h12:∀ k:ℕ,AEStronglyMeasurable (Dfun k) (V.restrict (unitBall n)) := fun k => by
   dsimp only [Dfun]
   refine AEStronglyMeasurable.indicator ?_ ((q54 n).diff isOpen_ball.measurableSet)
   have hmK:Measurable (fun p:W n × Q => if p.2 < ‖p.1‖ then p.2^(-((n:Q)+1))*q73 s p.2 p.1 else 0) := by
    have h1 := (q118 (n := n) s).comp (measurable_snd.prodMk measurable_fst)
    exact Measurable.ite (measurableSet_lt measurable_snd (measurable_norm.comp measurable_fst)) (by fun_prop) measurable_const
   have h39:Measurable (fun y:W n => ∫ ρ in Ioo (δ k) 1,
     if ρ < ‖y‖ then ρ^(-((n:Q)+1))*q73 s ρ y else 0) :=
    hmK.stronglyMeasurable.integral_prod_right.measurable
   have h38:Measurable (fun y:W n => (q2 n s*‖y‖^(-(n:Q)) -
     normalization n s*((n:Q)*∫ ρ in Ioo (δ k) 1,
      if ρ < ‖y‖ then ρ^(-((n:Q)+1))*q73 s ρ y else 0))*g y) := by
    have := hg.continuous; fun_prop
   refine h38.aestronglyMeasurable.congr (aem (q54 n) fun y hy => ?_)
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   dsimp only; congr 1; congr 1; congr 1; congr 1
   rw [← integral_indicator mIoo,← integral_indicator mIoo]
   congr 1; ext ρ
   by_cases hρ:ρ ∈ Ioo (δ k) ‖y‖
   · rw [indicator_of_mem (show ρ ∈ Ioo (δ k) 1 from ⟨hρ.1,lt_trans hρ.2 hy1⟩),indicator_of_mem hρ,if_pos hρ.2]
   ·
    rw [indicator_of_notMem hρ]
    by_cases hρ1:ρ ∈ Ioo (δ k) 1
    · rw [indicator_of_mem hρ1,if_neg (fun h => hρ ⟨hρ1.1,h⟩)]
    · rw [indicator_of_notMem hρ1]
  have h25:∀ k:ℕ,(sphere (0:W n) (δ k))ᶜ ∈ ae (V:Measure (W n)) := fun k => by
   rw [mem_ae_iff,compl_compl]
   have:Nontrivial (W n) := ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
   exact Measure.addHaar_sphere V 0 (δ k)
  refine tendsto_integral_of_dominated_convergence (fun y => (q2 n s*L)*‖y‖^(1 - (n:Q)))
   h12 ((q87 (α := 1 - (n:Q)) hn (by linarith) zero_lt_one).const_mul _) (fun k => ?_) ?_
  ·
   filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn),
    ae_restrict_of_ae (h25 k)] with y hy hy0 hyS
   have hny := norm_pos_iff.mpr hy0
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   dsimp only [Dfun]
   by_cases hmem:y ∈ unitBall n \ ball (0:W n) (δ k)
   ·
    rw [indicator_of_mem hmem]
    have hgt:δ k < ‖y‖ := lt_of_le_of_ne (by simpa [mem_ball] using hmem.2)
     (fun h => hyS (by simpa [Metric.mem_sphere] using h.symm))
    have hD := q124 hn hs0 hs1 (hδ0 k) hgt hy1
    have h11:(q2 n s*‖y‖^(-(n:Q)) -
      normalization n s*((n:Q)*∫ ρ in Ioo (δ k) ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y)) ≤
      q2 n s*‖y‖^(-(n:Q)) := by
     refine le_trans hD.2 ?_
     have ha1:(δ k / ‖y‖)^2 ≤ 1 := by
      have:δ k / ‖y‖ < 1 := (div_lt_one hny).mpr hgt; nlinarith [div_pos (hδ0 k) hny]
     have hsub:∫ u in Ioo (0:Q) ((δ k / ‖y‖)^2),h0 u ≤ ∫ u in Ioo (0:Q) 1,h0 u :=
      setIntegral_mono_set h32 (aem mIoo fun u hu => by
       have:u^((n:Q) / 2) ≤ 1 := rpow_le_one hu.1.le hu.2.le (by positivity)
       exact div_nonneg (mul_nonneg (by linarith) (rp0 hu.1.le _)) (rp0 (by linarith [hu.2]) _))
       (Eventually.of_forall (Ioo_subset_Ioo_right ha1))
     have hCnn:0 ≤ s*normalization n s*q4 n s*‖y‖^(-(n:Q)) := by
      have := q8 hn hs0 hs1; have := q11 hn hs0; positivity
     calc
      _ ≤ s*normalization n s*q4 n s*‖y‖^(-(n:Q))*∫ u in Ioo (0:Q) 1,h0 u :=
        mul_le_mul_of_nonneg_left hsub hCnn
      _ = q2 n s*‖y‖^(-(n:Q)) := by
        dsimp [h0]; rw [q27 (p := (n:Q) / 2) (by positivity) hs0 hs1]
        linear_combination ‖y‖^(-(n:Q))*q14 hn hs0 hs1
    rw [nab,abs_mul,aN hD.1]
    have hpow:‖y‖^(-(n:Q))*‖y‖ = ‖y‖^(1 - (n:Q)) := by
     conv_lhs => arg 2; rw [← rpow_one ‖y‖]
     rw [← rpa hny]; congr 1; ring
    calc
     _ ≤ (q2 n s*‖y‖^(-(n:Q)))*(L*‖y‖) := mul_le_mul h11 (hLip_g y hy) (abs_nonneg _) (by positivity)
     _ = (q2 n s*L)*(‖y‖^(-(n:Q))*‖y‖) := by ring
     _ = _ := by rw [hpow]
   ·
    rw [indicator_of_notMem hmem,norm_zero]
    exact mul_nonneg (mul_nonneg h19.le hL0) (rp0 hny.le _)
  ·
   filter_upwards [ae_restrict_mem (q54 n),ae_restrict_of_ae (q111 hn)] with y hy hy0
   have hny := norm_pos_iff.mpr hy0; have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   have hev:∀ᶠ k:ℕ in atTop,δ k < ‖y‖ := hδ_tendsto.eventually (gt_mem_nhds hny)
   set Cy := s*normalization n s*q4 n s*‖y‖^(-(n:Q)) * |g y|
   have h34:Tendsto (fun k:ℕ => ∫ u in Ioo (0:Q) ((δ k / ‖y‖)^2),h0 u) atTop (𝓝 0) := by
    have h40:∀ᶠ k:ℕ in atTop,(∫ u in Ioo (0:Q) ((δ k / ‖y‖)^2),h0 u) =
      ∫ u in Ioo (0:Q) 1,(Ioo (0:Q) ((δ k / ‖y‖)^2)).indicator h0 u := hev.mono fun k hk => by
     have ha1:(δ k / ‖y‖)^2 ≤ 1 := by
      have:δ k / ‖y‖ < 1 := (div_lt_one hny).mpr hk; nlinarith [div_pos (hδ0 k) hny]
     rw [setIntegral_indicator mIoo,Set.inter_eq_right.mpr (Ioo_subset_Ioo_right ha1)]
    have hlim := tendsto_integral_of_dominated_convergence (fun u => ‖h0 u‖)
     (fun k => h32.aestronglyMeasurable.indicator mIoo) h32.norm
     (fun k => ae_of_all _ fun u => by
      by_cases h:u ∈ Ioo (0:Q) ((δ k / ‖y‖)^2)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,norm_zero]; exact norm_nonneg _)
     (aem mIoo fun u hu => by
      have hsq:Tendsto (fun k:ℕ => (δ k / ‖y‖)^2) atTop (𝓝 0) := by
       have h1 := hδ_tendsto.div_const ‖y‖; rw [zero_div] at h1; simpa using h1.pow 2
      refine (tendsto_const_nhds (x := (0:Q))).congr' ((hsq.eventually (ge_mem_nhds hu.1)).mono fun k hk => ?_)
      dsimp only
      rw [indicator_of_notMem (show u ∉ Ioo (0:Q) ((δ k / ‖y‖)^2) from fun h => not_lt.mpr hk h.2)])
    rw [integral_zero] at hlim
    exact hlim.congr' (h40.mono fun _ hk => hk.symm)
   refine squeeze_zero_norm' (hev.mono fun k hk => ?_) (by simpa using h34.const_mul Cy)
   dsimp only [Dfun]
   rw [indicator_of_mem (show y ∈ unitBall n \ ball (0:W n) (δ k) from ⟨hy,by simpa [mem_ball] using hk.le⟩),
    nab,abs_mul]
   have hD := q124 hn hs0 hs1 (hδ0 k) hk hy1
   rw [aN hD.1]
   calc
    _ ≤ (s*normalization n s*q4 n s*‖y‖^(-(n:Q)) *
       ∫ u in Ioo (0:Q) ((δ k / ‖y‖)^2),h0 u) * |g y| := mul_le_mul_of_nonneg_right hD.2 (abs_nonneg _)
    _ = Cy*∫ u in Ioo (0:Q) ((δ k / ‖y‖)^2),h0 u := by dsimp [Cy]; ring
 have h21:IntegrableOn (poisson s (0:W n)) {y:W n | 1 < ‖y‖} V :=
  q55 (by rw [q26 hn hs0 hs1]; exact one_ne_zero)
 have h24:IntegrableOn (fun y:W n => poisson s (0:W n) y*g y) {y:W n | 1 < ‖y‖} V :=
  (h21.const_mul B1).mono' (h21.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable.restrict)
   (aem (measurableSet_lt measurable_const measurable_norm) fun y hy => by
    rw [nab,abs_mul,aN (q115 hn hs0 hs1 hy),mul_comm B1]
    exact mul_le_mul_of_nonneg_left (hBg y) (q115 hn hs0 hs1 hy))
 have h45:Tendsto (fun k:ℕ =>
   normalization n s*∫ y in {y:W n | 1 < ‖y‖},
    (q73 s 1 y+(n:Q)*∫ ρ in Ioo (δ k) 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y)
   atTop (𝓝 ((s / q0 n s)*∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y)) := by
  have hN := q8 hn hs0 hs1; have hK := q9 hn hs0
  have h27:Tendsto (fun k:ℕ =>
    normalization n s*(∫ y in {y:W n | 1 < ‖y‖},
     (q73 s 1 y+(n:Q)*∫ ρ in Ioo (δ k) 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y) -
    (s / q0 n s)*∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y) atTop (𝓝 0) := by
   refine squeeze_zero_norm (fun k => ?_) (by simpa using hδ2s_tendsto.const_mul ((s / q0 n s)*B1))
   let Ek:W n -> Q := fun y => q73 s 1 y+(n:Q)*∫ ρ in Ioo (δ k) 1,ρ^(-((n:Q)+1))*q73 s ρ y
   have h13:IntegrableOn (fun y:W n => Ek y*g y) {y:W n | 1 < ‖y‖} V := by
    have hmK:Measurable (fun p:W n × Q => p.2^(-((n:Q)+1))*q73 s p.2 p.1) := by
     have h1 := (q118 (n := n) s).comp (measurable_snd.prodMk measurable_fst); fun_prop
    have h39:Measurable (fun y:W n => ∫ ρ in Ioo (δ k) 1,ρ^(-((n:Q)+1))*q73 s ρ y) :=
     hmK.stronglyMeasurable.integral_prod_right.measurable
    refine (h21.const_mul (s / (q0 n s*normalization n s)*B1)).mono'
     (((q105 hn hs0 hs1 zero_lt_one).aestronglyMeasurable.add
      (h39.aestronglyMeasurable.const_mul _).restrict).mul hg.continuous.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with y hy
    have hgt := q123 hn hs0 hs1 (hδ0 k) (hδ1 k) hy
    have h14:0 ≤ Ek y := add_nonneg (q116 s 1 y) (mul_nonneg (by positivity)
     (setIntegral_nonneg mIoo fun ρ hρ =>
      mul_nonneg (rp0 (lt_trans (hδ0 k) hρ.1).le _) (q116 s ρ y)))
    have hPnn := q115 hn hs0 hs1 hy
    rw [nab,abs_mul,aN h14]
    calc
     Ek y * |g y| ≤ (s / (q0 n s*normalization n s)*poisson s (0:W n) y)*B1 :=
       mul_le_mul (by linarith [hgt.1]) (hBg y) (abs_nonneg _) (by positivity)
     _ = _ := by ring
   have h22:IntegrableOn (fun y:W n => s / (q0 n s*normalization n s)*poisson s (0:W n) y*g y)
     {y:W n | 1 < ‖y‖} V :=
    (h24.const_mul (s / (q0 n s*normalization n s))).congr (ae_of_all _ fun _ => by dsimp only; ring)
   have h42:IntegrableOn (fun y:W n =>
     (s / (q0 n s*normalization n s)*poisson s (0:W n) y - Ek y)*g y)
     {y:W n | 1 < ‖y‖} V :=
    (h22.sub h13).congr (ae_of_all _ fun _ => by dsimp only [Pi.sub_apply]; ring)
   have hrew:normalization n s*(∫ y in {y:W n | 1 < ‖y‖},Ek y*g y) -
     (s / q0 n s)*∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y =
     -(normalization n s*∫ y in {y:W n | 1 < ‖y‖},
      (s / (q0 n s*normalization n s)*poisson s (0:W n) y - Ek y)*g y) := by
    have h1:(s / q0 n s)*∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y =
      normalization n s*∫ y in {y:W n | 1 < ‖y‖},
       s / (q0 n s*normalization n s)*poisson s (0:W n) y*g y := by
     rw [show s / q0 n s = normalization n s*(s / (q0 n s*normalization n s)) by field_simp [hK.ne',hN.ne'],
      mul_assoc,← icm]
     congr 1; exact sIc (measurableSet_lt measurable_const measurable_norm) fun _ _ => by ring
    rw [h1,← mul_sub,← integral_sub h13 h22,← mul_neg,← integral_neg]
    congr 1; exact sIc (measurableSet_lt measurable_const measurable_norm) fun _ _ => by ring
   change ‖normalization n s*(∫ y in {y:W n | 1 < ‖y‖},Ek y*g y) -
    (s / q0 n s)*∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y‖ ≤ _
   rw [hrew,nab,abs_neg,abs_mul,aP hN]
   have h35 : |∫ y in {y:W n | 1 < ‖y‖},
      (s / (q0 n s*normalization n s)*poisson s (0:W n) y - Ek y)*g y| ≤
     ∫ y in {y:W n | 1 < ‖y‖},
      ((δ k)^(2*s)*(s / (q0 n s*normalization n s))*B1)*poisson s (0:W n) y := by
    calc
     _ ≤ ∫ y in {y:W n | 1 < ‖y‖},
        ‖(s / (q0 n s*normalization n s)*poisson s (0:W n) y - Ek y)*g y‖ :=
       norm_integral_le_integral_norm _
     _ ≤ _ := setIntegral_mono_on h42.norm
       (h21.const_mul _) (measurableSet_lt measurable_const measurable_norm) fun y hy => by
        have hgt := q123 hn hs0 hs1 (hδ0 k) (hδ1 k) hy
        have hPnn := q115 hn hs0 hs1 hy
        rw [nab,abs_mul,aN hgt.1]
        calc
         _ ≤ ((δ k)^(2*s)*(s / (q0 n s*normalization n s)*poisson s (0:W n) y))*B1 :=
           mul_le_mul hgt.2 (hBg y) (abs_nonneg _) (by positivity)
         _ = _ := by ring
   calc
    normalization n s * |∫ y in {y:W n | 1 < ‖y‖},
       (s / (q0 n s*normalization n s)*poisson s (0:W n) y - Ek y)*g y|
     ≤ normalization n s*(((δ k)^(2*s)*(s / (q0 n s*normalization n s))*B1) *
       ∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y) := by
      rw [← icm]; exact mul_le_mul_of_nonneg_left h35 hN.le
    _ = (s / q0 n s)*B1*(δ k)^(2*s) := by
      rw [q26 hn hs0 hs1,mul_one]; field_simp [hK.ne',hN.ne']
  simpa using h27.add_const ((s / q0 n s)*∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y)
 have h41:Tendsto (fun k:ℕ => ∫ y in unitBall n,Gtrunc k y*fractional s g y) atTop
   (𝓝 (-(∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y))) := by
  have hseq:(fun k:ℕ => ∫ y in unitBall n,Gtrunc k y*fractional s g y) =
    fun k => (q0 n s / s)*(
     (q2 n s*(δ k)^(-(n:Q))*(∫ y in ball (0:W n) (δ k),g y) +
      (∫ y in unitBall n \ ball (0:W n) (δ k),
       (q2 n s*‖y‖^(-(n:Q)) -
        normalization n s*((n:Q)*∫ ρ in Ioo (δ k) ‖y‖,ρ^(-((n:Q)+1))*q73 s ρ y))*g y) -
      normalization n s*(∫ y in {y:W n | 1 < ‖y‖},
       (q73 s 1 y+(n:Q)*∫ ρ in Ioo (δ k) 1,ρ^(-((n:Q)+1))*q73 s ρ y)*g y)) -
     (δ k)^(-(n:Q))*F (δ k)) := by
   ext k
   have h1 := q125 hn hs0 hs1 (hδ0 k) (hδ1 k) hg hBg
   have h2 := q126 hn hs0 hs1 (hδ0 k) (hδ1 k) hg hBg
   dsimp only [Gtrunc,F] at h1 h2 ⊢; rw [h1,← h2]; ring
  rw [hseq]
  have h37 := (((h44.add h43).sub h45).sub hterm_Fδ).const_mul (q0 n s / s)
  have h46:(q0 n s / s)*((0+0 - (s / q0 n s) *
    ∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y) - 0) =
    -(∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y) := by
   have hK := q9 hn hs0; field_simp [hs0.ne',hK.ne']; ring
  rwa [h46] at h37
 have h31 := tendsto_nhds_unique h36 h41
 have h20:(∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*g y) =
   (∫ y in {y:W n | 1 < ‖y‖},poisson s (0:W n) y*f y) - f 0 := by
  have h23:IntegrableOn (fun y:W n => poisson s (0:W n) y*f y) {y:W n | 1 < ‖y‖} V :=
   (h21.const_mul (max 0 B)).mono' (h21.aestronglyMeasurable.mul hf.continuous.aestronglyMeasurable.restrict)
    (aem (measurableSet_lt measurable_const measurable_norm) fun y hy => by
     rw [nab,abs_mul,aN (q115 hn hs0 hs1 hy),mul_comm (max 0 B)]
     exact mul_le_mul_of_nonneg_left (le_trans (hB y) (le_max_right 0 B)) (q115 hn hs0 hs1 hy))
  rw [sIc (measurableSet_lt measurable_const measurable_norm)
    (g := fun y => poisson s (0:W n) y*f y - poisson s (0:W n) y*f 0) (fun _ _ => by dsimp [g]; ring),
   integral_sub h23 (h21.mul_const (f 0)),integral_mul_const,q26 hn hs0 hs1,one_mul]
 have hG_f:(∫ y in unitBall n,green s (0:W n) y*fractional s g y) =
   ∫ y in unitBall n,green s (0:W n) y*fractional s f y :=
  sIc (q54 n) fun y _ => by rw [h28 y]
 linarith [h31,h20,hG_f]
private lemma q129 {n:ℕ} {s ε:Q} (hn:1 ≤ n) (hs0:0 < s) (_hs1:s < 1)
  (hε:0 < ε) {u:W n -> Q} (hu:Continuous u) {B:Q} (hB:∀ z,|u z| ≤ B) (y:W n) :
  q102 s ε u y =
   normalization n s*∫ v in (ball y ε)ᶜ,(u y - u v) / ‖y - v‖^((n:Q)+2*s) := by
 have hB0:0 ≤ B := le_trans (abs_nonneg (u 0)) (hB 0)
 have h11:IntegrableOn (fun w:W n => ‖w‖^(-((n:Q)+2*s))) (ball (0:W n) ε)ᶜ V :=
  q88 hn (by linarith) hε
 have hdiv:∀ (a:Q) (w:W n),a / ‖w‖^((n:Q)+2*s) = a*‖w‖^(-((n:Q)+2*s)) := fun a w => by
  rw [div_eq_mul_inv,← rpn (norm_nonneg w)]
 have h12:IntegrableOn (fun w:W n => u y / ‖w‖^((n:Q)+2*s)) (ball (0:W n) ε)ᶜ V :=
  (h11.const_mul (u y)).congr (ae_of_all _ fun w => by dsimp only; rw [hdiv])
 have h14:IntegrableOn (fun w:W n => u (y+w) / ‖w‖^((n:Q)+2*s)) (ball (0:W n) ε)ᶜ V :=
  (h11.const_mul B).mono' (Measurable.aestronglyMeasurable (by fun_prop))
   (ae_of_all _ fun w => by
    rw [nab,hdiv,abs_mul,aN (rp0 (norm_nonneg w) _)]
    exact mul_le_mul_of_nonneg_right (hB (y+w)) (rp0 (norm_nonneg w) _))
 have h13:IntegrableOn (fun w:W n => u (y - w) / ‖w‖^((n:Q)+2*s)) (ball (0:W n) ε)ᶜ V :=
  (h11.const_mul B).mono' (Measurable.aestronglyMeasurable (by fun_prop))
   (ae_of_all _ fun w => by
    rw [nab,hdiv,abs_mul,aN (rp0 (norm_nonneg w) _)]
    exact mul_le_mul_of_nonneg_right (hB (y - w)) (rp0 (norm_nonneg w) _))
 have h15:∫ w in (ball (0:W n) ε)ᶜ,u (y - w) / ‖w‖^((n:Q)+2*s) =
   ∫ w in (ball (0:W n) ε)ᶜ,u (y+w) / ‖w‖^((n:Q)+2*s) := by
  rw [← integral_indicator isOpen_ball.measurableSet.compl,
   ← integral_indicator isOpen_ball.measurableSet.compl,
   ← integral_neg_eq_self (fun w:W n => (ball (0:W n) ε)ᶜ.indicator
    (fun w => u (y+w) / ‖w‖^((n:Q)+2*s)) w)]
  congr 1; ext w
  by_cases hw:w ∈ (ball (0:W n) ε)ᶜ
  ·
   have hmw:-w ∈ (ball (0:W n) ε)ᶜ := by simpa [mem_ball] using hw
   rw [indicator_of_mem hw,indicator_of_mem hmw,norm_neg,← sub_eq_add_neg]
  ·
   have hmw:-w ∉ (ball (0:W n) ε)ᶜ := by simpa [mem_ball] using hw
   rw [indicator_of_notMem hw,indicator_of_notMem hmw]
 unfold q102; congr 1
 have h16:∫ w in (ball (0:W n) ε)ᶜ,
    (u y - (u (y+w)+u (y - w)) / 2) / ‖w‖^((n:Q)+2*s) =
   ∫ w in (ball (0:W n) ε)ᶜ,(u y - u (y+w)) / ‖w‖^((n:Q)+2*s) := by
  have h1:∀ w:W n,(u y - (u (y+w)+u (y - w)) / 2) / ‖w‖^((n:Q)+2*s) =
    u y / ‖w‖^((n:Q)+2*s) -
     ((1 / 2:Q)*(u (y+w) / ‖w‖^((n:Q)+2*s))+(1 / 2:Q)*(u (y - w) / ‖w‖^((n:Q)+2*s))) :=
   fun _ => by ring
  have h2:∀ w:W n,(u y - u (y+w)) / ‖w‖^((n:Q)+2*s) =
    u y / ‖w‖^((n:Q)+2*s) - u (y+w) / ‖w‖^((n:Q)+2*s) := fun _ => by ring
  simp_rw [h1,h2]
  have hpm:IntegrableOn (fun w:W n => (1 / 2:Q)*(u (y+w) / ‖w‖^((n:Q)+2*s)) +
    (1 / 2:Q)*(u (y - w) / ‖w‖^((n:Q)+2*s))) (ball (0:W n) ε)ᶜ V :=
   (h14.const_mul (1 / 2)).add (h13.const_mul (1 / 2))
  rw [integral_sub h12 hpm,integral_add (h14.const_mul (1 / 2)) (h13.const_mul (1 / 2)),
   icm,icm,h15,integral_sub h12 h14]
  ring
 rw [h16,← integral_indicator isOpen_ball.measurableSet.compl,
  ← integral_indicator isOpen_ball.measurableSet.compl]
 conv_rhs => rw [← integral_add_left_eq_self _ y]
 congr 1; ext w
 by_cases hw:w ∈ (ball (0:W n) ε)ᶜ
 ·
  have hmem:y+w ∈ (ball y ε)ᶜ := by
   simp only [mem_compl_iff,mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_left] at hw ⊢; exact hw
  rw [indicator_of_mem hw,indicator_of_mem hmem,sub_add_cancel_left,norm_neg]
 ·
  have hmem:y+w ∉ (ball y ε)ᶜ := by
   simp only [mem_compl_iff,mem_ball,dist_eq_norm,sub_zero,add_sub_cancel_left] at hw ⊢; exact hw
  rw [indicator_of_notMem hw,indicator_of_notMem hmem]
private lemma q130 {n:ℕ} {a b:Q} (ha:0 ≤ a) (hab:a ≤ b) :
  b^n - a^n ≤ (n:Q)*b^(n - 1)*(b - a) := by
 cases n with
 | zero => simp
 | succ m =>
  rw [← geom_sum₂_mul b a (m+1),Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  calc
   ∑ i ∈ Finset.range (m+1),b^i*a^(m+1 - 1 - i)
    ≤ ∑ _ ∈ Finset.range (m+1),b^m := by
     refine Finset.sum_le_sum fun i hi => ?_
     have him:i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
     calc
      b^i*a^(m+1 - 1 - i) ≤ b^i*b^(m - i) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg (le_trans ha hab) _)
      _ = b^(i+(m - i)) := (pow_add b i (m - i)).symm
      _ = b^m := by rw [Nat.add_sub_of_le him]
   _ = ((m+1:ℕ):Q)*b^m := by simp
private lemma q131 {n:ℕ} {s η₁ η₂ L:Q} (hn:1 ≤ n) (hs0:0 < s)
  (hη1:0 < η₁) (hη12:η₁ ≤ η₂) (hL:0 ≤ L) {y:W n}
  {S:Set (W n)} (hS:MeasurableSet S)
  (hS_sub:S ⊆ {z:W n | η₁ ≤ ‖z - y‖ /\ ‖z - y‖ ≤ η₂})
  {g:W n -> Q} (hg_meas:AEStronglyMeasurable g (V.restrict S))
  (hg_bd:∀ z ∈ S,|g z| ≤ L*‖z - y‖) :
  |∫ z in S,g z / ‖y - z‖^((n:Q)+2*s)| ≤
   L*(V:Measure (W n)).real (unitBall n) *
    η₁^(1 - (n:Q) - 2*s)*(η₂^n - η₁^n) := by
 have hη2:0 < η₂ := lt_of_lt_of_le hη1 hη12
 have h11:S ⊆ closedBall y η₂ \ ball y η₁ := fun z hz => by
  have h := hS_sub hz
  exact ⟨by simpa [mem_closedBall,dist_eq_norm] using h.2,
   by simpa [mem_ball,dist_eq_norm] using h.1⟩
 have h12:V S ≠ ⊤ :=
  (measure_mono (h11.trans sdiff_subset) |>.trans_lt measure_closedBall_lt_top).ne
 have hpt:∀ z ∈ S,‖g z / ‖y - z‖^((n:Q)+2*s)‖ ≤ L*η₁^(1 - (n:Q) - 2*s) := fun z hz => by
  have h := hS_sub hz
  have hnz:0 < ‖z - y‖ := lt_of_lt_of_le hη1 h.1
  rw [nab,abs_div,norm_sub_rev y z,aP (rpp hnz _)]
  have hpow:‖z - y‖ / ‖z - y‖^((n:Q)+2*s) = ‖z - y‖^(1 - (n:Q) - 2*s) := by
   conv_lhs => arg 1; rw [← rpow_one ‖z - y‖]
   rw [← rpow_sub hnz]; congr 1; ring
  calc
   |g z| / ‖z - y‖^((n:Q)+2*s)
    ≤ (L*‖z - y‖) / ‖z - y‖^((n:Q)+2*s) :=
     div_le_div_of_nonneg_right (hg_bd z hz) (rp0 hnz.le _)
   _ = L*‖z - y‖^(1 - (n:Q) - 2*s) := by rw [mul_div_assoc,hpow]
   _ ≤ L*η₁^(1 - (n:Q) - 2*s) :=
     mul_le_mul_of_nonneg_left
      (rpnp hη1 h.1 (by linarith [show (1:Q) ≤ n by exact_mod_cast hn])) hL
 have h13:IntegrableOn (fun z:W n => g z / ‖y - z‖^((n:Q)+2*s)) S V :=
  (integrableOn_const (C := L*η₁^(1 - (n:Q) - 2*s)) (hs := h12)).mono'
   ((hg_meas.mul (Measurable.aestronglyMeasurable
    (f := fun z:W n => (‖y - z‖^((n:Q)+2*s))⁻¹) (by fun_prop))).congr
    (ae_of_all _ fun z => by simp only [Pi.mul_apply,div_eq_mul_inv]))
   (aem hS hpt)
 have h15:(V:Measure (W n)).real S ≤
   (V:Measure (W n)).real (unitBall n)*(η₂^n - η₁^n) := by
  have h14:ball y η₁ ⊆ closedBall y η₂ := ball_subset_closedBall.trans (closedBall_subset_closedBall hη12)
  have h16:(V:Measure (W n)).real (closedBall y η₂ \ ball y η₁) =
    (V:Measure (W n)).real (closedBall y η₂) - (V:Measure (W n)).real (ball y η₁) := by
   simp only [Measure.real]
   rw [measure_sdiff h14 isOpen_ball.measurableSet.nullMeasurableSet
    ((measure_mono h14).trans_lt measure_closedBall_lt_top).ne,
    ENNReal.toReal_sub_of_le (measure_mono h14) measure_closedBall_lt_top.ne]
  have hcb:(V:Measure (W n)).real (closedBall y η₂) = (V:Measure (W n)).real (ball y η₂) := by
   have:Nontrivial (W n) := ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
   simp only [Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball]
  have htr:∀ r > (0:Q),(V:Measure (W n)).real (ball y r) =
    r^n*(V:Measure (W n)).real (unitBall n) := fun r hr => by
   rw [← q113 hr]
   have h1:(V:Measure (W n)).real (ball y r) =
     ∫ z:W n,(ball y r).indicator (fun _ => (1:Q)) z := by
    rw [integral_indicator isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
   have h2:(V:Measure (W n)).real (ball (0:W n) r) =
     ∫ w:W n,(ball (0:W n) r).indicator (fun _ => (1:Q)) w := by
    rw [integral_indicator isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
   rw [h1,h2,← integral_add_right_eq_self _ y]
   congr 1; ext w
   by_cases hw:w ∈ ball (0:W n) r
   ·
    rw [indicator_of_mem (show w+y ∈ ball y r by simpa [mem_ball,dist_eq_norm] using hw),
     indicator_of_mem hw]
   ·
    rw [indicator_of_notMem (show w+y ∉ ball y r by simpa [mem_ball,dist_eq_norm] using hw),
     indicator_of_notMem hw]
  calc
   (V:Measure (W n)).real S
    ≤ (V:Measure (W n)).real (closedBall y η₂ \ ball y η₁) :=
     measureReal_mono h11 (measure_mono sdiff_subset |>.trans_lt measure_closedBall_lt_top).ne
   _ = η₂^n*(V:Measure (W n)).real (unitBall n) - η₁^n*(V:Measure (W n)).real (unitBall n) := by
     rw [h16,hcb,htr η₂ hη2,htr η₁ hη1]
   _ = (V:Measure (W n)).real (unitBall n)*(η₂^n - η₁^n) := by ring
 calc
  |∫ z in S,g z / ‖y - z‖^((n:Q)+2*s)|
   ≤ ∫ z in S,‖g z / ‖y - z‖^((n:Q)+2*s)‖ := by
    simpa [nab] using norm_integral_le_integral_norm (μ := V.restrict S)
     (fun z:W n => g z / ‖y - z‖^((n:Q)+2*s))
  _ ≤ ∫ _ in S,L*η₁^(1 - (n:Q) - 2*s) :=
    setIntegral_mono_on h13.norm (integrableOn_const (hs := h12)) hS hpt
  _ = (V:Measure (W n)).real S*(L*η₁^(1 - (n:Q) - 2*s)) := by
    rw [setIntegral_const,smul_eq_mul]
  _ ≤ ((V:Measure (W n)).real (unitBall n)*(η₂^n - η₁^n))*(L*η₁^(1 - (n:Q) - 2*s)) :=
    mul_le_mul_of_nonneg_right h15 (mul_nonneg hL (rp0 hη1.le _))
  _ = L*(V:Measure (W n)).real (unitBall n)*η₁^(1 - (n:Q) - 2*s)*(η₂^n - η₁^n) := by ring
private lemma q132 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {e:W n} (he:‖e‖ = 1) {δ:ℕ -> Q} (hδ0:∀ k,0 < δ k) (hδ_lim:Tendsto δ atTop (𝓝 0)) :
  Tendsto (fun k:ℕ =>
   ∫ w in {w:W n | w ≠ 0 /\ δ k < ‖w - e‖ / ‖w‖},
    (‖w‖^(2*s - (n:Q)) - 1) / ‖w - e‖^((n:Q)+2*s)) atTop (𝓝 0) := by
 let F:W n -> Q := fun w => (‖w‖^(2*s - (n:Q)) - 1) / ‖w - e‖^((n:Q)+2*s)
 have he0:e ≠ 0 := fun h => by rw [h,norm_zero] at he; norm_num at he
 have h31:q29 e = e := by unfold q29 q28; simp [he]
 have h18:∀ d:Q,0 < d -> d ≤ 1 / 4 →
   |∫ w in {w:W n | w ≠ 0 /\ d < ‖w - e‖ / ‖w‖},F w| ≤
    |2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2) *
     (V:Measure (W n)).real (unitBall n)*(1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q) *
     d^(2 - 2*s) := by
  intro d hd0 hd4
  let S:Set (W n) := {w:W n | w ≠ 0 /\ d < ‖w - e‖ / ‖w‖}
  let D:Set (W n) := {w:W n | w ≠ 0 /\ d < ‖w - e‖ /\ d < ‖w - e‖ / ‖w‖}
  have h17:MeasurableSet S :=
   (isOpen_ne.measurableSet).inter (measurableSet_lt measurable_const
    ((measurable_id.sub measurable_const).norm.div measurable_norm))
  have h12:MeasurableSet D :=
   (isOpen_ne.measurableSet).inter ((measurableSet_lt measurable_const
    (measurable_id.sub measurable_const).norm).inter
    (measurableSet_lt measurable_const ((measurable_id.sub measurable_const).norm.div measurable_norm)))
  have h15:IntegrableOn F S V := by
   have hsub:S ⊆ ball (0:W n) (1 / 2) ∪
     ((closedBall (0:W n) 2 \ ball (0:W n) (1 / 2)) \ ball e (d / 2)) ∪
     (ball (0:W n) 2)ᶜ := fun w hw => by
    by_cases h1:‖w‖ < 1 / 2
    · exact Or.inl (Or.inl (by simpa [mem_ball] using h1))
    ·
     by_cases h2:2 < ‖w‖
     · exact Or.inr (by simpa [mem_ball] using h2.le)
     ·
      push Not at h1 h2
      refine Or.inl (Or.inr ⟨⟨by simpa [mem_closedBall] using h2,
       by simpa [mem_ball] using h1⟩,?_⟩)
      simp only [mem_ball,dist_eq_norm,not_lt]
      have hnw:0 < ‖w‖ := by linarith
      have h20:d*‖w‖ < ‖w - e‖ := (lt_div_iff₀ hnw).mp hw.2
      nlinarith
   refine (IntegrableOn.union (IntegrableOn.union ?_ ?_) ?_).mono_set hsub
   ·
    have hdom:IntegrableOn (fun w:W n => (1 / 2:Q)^(-((n:Q)+2*s))*(‖w‖^(2*s - (n:Q))+1))
      (ball (0:W n) (1 / 2)) V :=
     ((q87 (α := 2*s - (n:Q)) hn (by linarith) (by positivity)).add
      (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
     (aem isOpen_ball.measurableSet fun w hw => ?_)
    have hw12:‖w‖ < 1 / 2 := by simpa [mem_ball] using hw
    have hwe:1 / 2 ≤ ‖w - e‖ := by
     have := norm_sub_norm_le e w; rw [norm_sub_rev,he] at this; linarith
    dsimp only [F]
    rw [nab,abs_div,aP (rpp (by linarith) _),
     div_eq_mul_inv,← rpn (by linarith:0 ≤ ‖w - e‖),mul_comm]
    exact mul_le_mul
     (rpnp (by positivity) hwe (neg_nonpos.mpr (by positivity)))
     (le_trans (abs_sub _ _) (by rw [aN (rp0 (norm_nonneg w) _),abs_one]))
     (abs_nonneg _) (rp0 (by positivity) _)
   ·
    have hfin:V ((closedBall (0:W n) 2 \ ball (0:W n) (1 / 2)) \ ball e (d / 2)) ≠ ⊤ :=
     (measure_mono (sdiff_subset.trans sdiff_subset) |>.trans_lt measure_closedBall_lt_top).ne
    set M := (max ((1 / 2:Q)^(2*s - (n:Q))) ((2:Q)^(2*s - (n:Q)))+1) / (d / 2)^((n:Q)+2*s)
    refine (integrableOn_const (C := M) (hs := hfin)).mono' (Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
     (aem ((Metric.isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet).diff
      isOpen_ball.measurableSet) fun w hw => ?_)
    have h34:‖w‖ ≤ 2 := by simpa [mem_closedBall] using hw.1.1
    have h33:1 / 2 ≤ ‖w‖ := by simpa [mem_ball] using hw.1.2
    have hwe:d / 2 ≤ ‖w - e‖ := by simpa [mem_ball,dist_eq_norm] using hw.2
    have h28:‖w‖^(2*s - (n:Q)) ≤ max ((1 / 2:Q)^(2*s - (n:Q))) ((2:Q)^(2*s - (n:Q))) := by
     rcases le_total 0 (2*s - (n:Q)) with h | h
     · exact le_trans (rpow_le_rpow (by linarith) h34 h) (le_max_right _ _)
     · exact le_trans (rpnp (by positivity) h33 h) (le_max_left _ _)
    dsimp only [F,M]
    rw [nab,abs_div,aP (rpp (by linarith) _)]
    refine div_le_div₀ (by positivity) ?_ (rpp (by positivity) _)
     (rpow_le_rpow (by positivity) hwe (by positivity))
    calc
     |‖w‖^(2*s - (n:Q)) - 1| ≤ ‖w‖^(2*s - (n:Q))+1 := by
       have := abs_sub (‖w‖^(2*s - (n:Q))) 1
       rwa [aN (rp0 (norm_nonneg w) _),abs_one] at this
     _ ≤ _ := by linarith
   ·
    have hdom:IntegrableOn (fun w:W n => (1 / 2:Q)^(-((n:Q)+2*s)) *
      (‖w‖^(-2*(n:Q))+‖w‖^(-((n:Q)+2*s)))) (ball (0:W n) 2)ᶜ V :=
     ((q88 (α := -2*(n:Q)) hn (by linarith [show (1:Q) ≤ n by exact_mod_cast hn]) (by positivity)).add
      (q88 (α := -((n:Q)+2*s)) hn (by linarith) (by positivity))).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
     (aem isOpen_ball.measurableSet.compl fun w hw => ?_)
    have hw2:2 ≤ ‖w‖ := by simpa [mem_ball] using hw
    have hnw:0 < ‖w‖ := by linarith
    have hwe:(1 / 2:Q)*‖w‖ ≤ ‖w - e‖ := by
     have := norm_sub_norm_le w e; rw [he] at this; linarith
    dsimp only [F]
    rw [nab,abs_div,aP (rpp (by linarith) _),
     div_eq_mul_inv,← rpn (by linarith:0 ≤ ‖w - e‖)]
    have hinv:‖w - e‖^(-((n:Q)+2*s)) ≤ (1 / 2:Q)^(-((n:Q)+2*s))*‖w‖^(-((n:Q)+2*s)) := by
     rw [← mul_rpow (by positivity) hnw.le]
     exact rpnp (by positivity) hwe (neg_nonpos.mpr (by positivity))
    have hnum : |‖w‖^(2*s - (n:Q)) - 1| ≤ ‖w‖^(2*s - (n:Q))+1 := by
     have := abs_sub (‖w‖^(2*s - (n:Q))) 1
     rwa [aN (rp0 hnw.le _),abs_one] at this
    have hpow:‖w‖^(2*s - (n:Q))*‖w‖^(-((n:Q)+2*s)) = ‖w‖^(-2*(n:Q)) := by
     rw [← rpa hnw]; congr 1; ring
    calc
     |‖w‖^(2*s - (n:Q)) - 1| * ‖w - e‖^(-((n:Q)+2*s))
      ≤ (‖w‖^(2*s - (n:Q))+1)*((1 / 2:Q)^(-((n:Q)+2*s))*‖w‖^(-((n:Q)+2*s))) :=
       mul_le_mul hnum hinv (rp0 (by linarith) _) (by positivity)
     _ = (1 / 2:Q)^(-((n:Q)+2*s)) *
        (‖w‖^(2*s - (n:Q))*‖w‖^(-((n:Q)+2*s))+‖w‖^(-((n:Q)+2*s))) := by ring
     _ = _ := by rw [hpow]
  have h14:∫ w in D,F w = 0 := by
   have h11:q29 '' D = D := by
    have hmap:∀ w ∈ D,q29 w ∈ D := fun w hw => by
     have hw0:w ≠ 0 := hw.1
     have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw0
     have h26:‖q29 w‖ = 1 / ‖w‖ := by
      simpa [q29] using q32 (c := (0:W n)) zero_lt_one hw0
     have h22:‖q29 w - e‖ = ‖w - e‖ / ‖w‖ := by
      conv_lhs => rw [← h31]
      have h1 := q35 (c := (0:W n)) zero_lt_one hw0 he0
      simp only [sub_zero,one_mul,he,mul_one] at h1; exact h1
     refine ⟨fun h => by rw [h,norm_zero] at h26; exact (one_div_pos.mpr hnw).ne' h26.symm,
      by rw [h22]; exact hw.2.2,?_⟩
     rw [h22,h26,div_div_eq_mul_div,div_mul_cancel₀ _ hnw.ne',div_one]; exact hw.2.1
    ext w; constructor
    · rintro ⟨v,hv,rfl⟩; exact hmap v hv
    · intro hw; exact ⟨q29 w,hmap w hw,q33 zero_lt_one hw.1⟩
   have hneg:∫ w in D,F w = -(∫ v in D,F v) := by
    conv_lhs => rw [← h11]
    change ∫ w in q28 (0:W n) 1 '' D,F w = -(∫ v in D,F v)
    rw [q40 zero_lt_one h12 (fun h => h.1 rfl),← integral_neg]
    refine sIc h12 fun v hv => ?_
    have hv0:v ≠ 0 := hv.1
    have hnv:0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h26:‖q29 v‖ = 1 / ‖v‖ := by
     simpa [q29] using q32 (c := (0:W n)) zero_lt_one hv0
    have h22:‖q29 v - e‖ = ‖v - e‖ / ‖v‖ := by
     conv_lhs => rw [← h31]
     have h1 := q35 (c := (0:W n)) zero_lt_one hv0 he0
     simp only [sub_zero,one_mul,he,mul_one] at h1; exact h1
    change (1 / ‖v - 0‖^2)^n*((‖q29 v‖^(2*s - (n:Q)) - 1) / ‖q29 v - e‖^((n:Q)+2*s)) =
     -((‖v‖^(2*s - (n:Q)) - 1) / ‖v - e‖^((n:Q)+2*s))
    rw [sub_zero,h26,h22,one_div (‖v‖^2),one_div ‖v‖,inv_rpow hnv.le,← rpn hnv.le,
     mdr (norm_nonneg _) hnv.le]
    have hjac:((‖v‖^2)⁻¹)^n = ‖v‖^(-2*(n:Q)) := by
     rw [← rpow_natCast _ n,inv_rpow (sq_nonneg ‖v‖),
      show ‖v‖^2 = ‖v‖^(2:Q) by norm_cast,← rpm hnv.le,← rpn hnv.le]
     congr 1; ring
    have hp1:‖v‖^(-2*(n:Q))*‖v‖^((n:Q)+2*s) = ‖v‖^(2*s - (n:Q)) := by
     rw [← rpa hnv]; congr 1; ring
    have hp2:‖v‖^(2*s - (n:Q))*‖v‖^(-(2*s - (n:Q))) = 1 := by
     rw [← rpa hnv,add_neg_cancel,rpow_zero]
    have hve0:‖v - e‖^((n:Q)+2*s) ≠ 0 :=
     (rpp (lt_trans hd0 hv.2.1) _).ne'
    have hvn:‖v‖^((n:Q)+2*s) ≠ 0 := (rpp hnv _).ne'
    rw [hjac]
    calc
     ‖v‖^(-2*(n:Q))*((‖v‖^(-(2*s - (n:Q))) - 1) / (‖v - e‖^((n:Q)+2*s) / ‖v‖^((n:Q)+2*s)))
      = (‖v‖^(-2*(n:Q))*‖v‖^((n:Q)+2*s))*(‖v‖^(-(2*s - (n:Q))) - 1) / ‖v - e‖^((n:Q)+2*s) := by
       field_simp [hve0,hvn]
     _ = (‖v‖^(2*s - (n:Q))*‖v‖^(-(2*s - (n:Q))) - ‖v‖^(2*s - (n:Q))) / ‖v - e‖^((n:Q)+2*s) := by
       rw [hp1,mul_sub,mul_one]
     _ = -((‖v‖^(2*s - (n:Q)) - 1) / ‖v - e‖^((n:Q)+2*s)) := by rw [hp2]; ring
   linarith
  have h13:D ⊆ S := fun w hw => ⟨hw.1,hw.2.2⟩
  have h30:∫ w in S,F w = ∫ w in S \ D,F w := by
   have h1:S = D ∪ (S \ D) := (union_sdiff_cancel h13).symm
   conv_lhs => rw [h1]
   rw [setIntegral_union disjoint_sdiff_self_right (h17.diff h12)
    (h15.mono_set h13) (h15.mono_set sdiff_subset),h14,zero_add]
  rw [h30]
  have h16:S \ D ⊆ {w:W n | d*(1 - d) ≤ ‖w - e‖ /\ ‖w - e‖ ≤ d} := fun w hw => by
   have hle:‖w - e‖ ≤ d := by_contra fun h => hw.2 ⟨hw.1.1,lt_of_not_ge h,hw.1.2⟩
   have h27:1 - d ≤ ‖w‖ := by
    have := norm_sub_norm_le e w; rw [norm_sub_rev,he] at this; linarith
   have hnw:0 < ‖w‖ := norm_pos_iff.mpr hw.1.1
   have hgt:d*‖w‖ < ‖w - e‖ := (lt_div_iff₀ hnw).mp hw.1.2
   exact ⟨by nlinarith,hle⟩
  have h23:∀ w ∈ S \ D,|‖w‖^(2*s - (n:Q)) - 1| ≤
    (|2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2))*‖w - e‖ := fun w hw => by
   have hsh := h16 hw
   have hab : |‖w‖ - 1| ≤ 1 / 2 := by
    have h1 : |‖w‖ - 1| ≤ ‖w - e‖ := by simpa [he] using abs_norm_sub_norm_le w e
    linarith [hsh.2]
   have h1 := q76 (2*s - (n:Q)) hab
   rw [show (1:Q)+(‖w‖ - 1) = ‖w‖ by ring] at h1
   have h2 : |‖w‖ - 1| ≤ ‖w - e‖ := by simpa [he] using abs_norm_sub_norm_le w e
   set p := 2*s - (n:Q)
   have h24:max ((1 / 2:Q)^(p - 1)) ((3 / 2:Q)^(p - 1)) ≤ (2:Q)^(|p| + 2) := by
    apply max_le
    ·
     rw [one_div,inv_rpow (by norm_num:(0:Q) ≤ 2),← rpn (by norm_num:(0:Q) ≤ 2)]
     exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [neg_le_abs p])
    ·
     rcases le_total 0 (p - 1) with hp | hp
     ·
      exact le_trans (rpow_le_rpow (by norm_num) (by norm_num:(3 / 2:Q) ≤ 2) hp)
       (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_abs_self p]))
     ·
      calc (3 / 2:Q)^(p - 1) ≤ (1:Q)^(p - 1) :=
         rpnp zero_lt_one (by norm_num) hp
       _ = (2:Q)^(0:Q) := by rw [one_rpow,rpow_zero]
       _ ≤ (2:Q)^(|p| + 2) := rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
   calc
    |‖w‖^p - 1| ≤ |p| * max ((1 / 2:Q)^(p - 1)) ((3 / 2:Q)^(p - 1)) * |‖w‖ - 1| := h1
    _ ≤ |p| * (2:Q)^(|p| + 2)*‖w - e‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left h24 (abs_nonneg _)) h2 (abs_nonneg _) (by positivity)
  have h29 := q131 hn hs0 (by nlinarith:0 < d*(1 - d)) (by nlinarith:d*(1 - d) ≤ d)
   (by positivity) (h17.diff h12) h16 (Measurable.aestronglyMeasurable (by fun_prop)) h23
  have hrev:∫ w in S \ D,F w = ∫ w in S \ D,(‖w‖^(2*s - (n:Q)) - 1) / ‖e - w‖^((n:Q)+2*s) :=
   sIc (h17.diff h12) fun w _ => by dsimp [F]; rw [norm_sub_rev]
  rw [hrev]
  refine le_trans h29 ?_
  have hη1_ge:(1 / 2:Q)*d ≤ d*(1 - d) := by nlinarith
  have h28:(d*(1 - d))^(1 - (n:Q) - 2*s) ≤ (1 / 2:Q)^(1 - (n:Q) - 2*s)*d^(1 - (n:Q) - 2*s) := by
   rw [← mul_rpow (by positivity) hd0.le]
   exact rpnp (by positivity) hη1_ge (by linarith [show (1:Q) ≤ n by exact_mod_cast hn])
  have h21:d^n - (d*(1 - d))^n ≤ (n:Q)*d^(n - 1)*d^2 := by
   have h1 := q130 (n := n) (a := d*(1 - d)) (b := d) (by nlinarith) (by nlinarith)
   rwa [show d - d*(1 - d) = d^2 by ring] at h1
  have h19:d^(1 - (n:Q) - 2*s)*(d^(n - 1)*d^2) = d^(2 - 2*s) := by
   rw [← rpow_natCast d (n - 1),Nat.cast_sub hn,Nat.cast_one,
    show d^2 = d^(2:Q) by norm_cast,← rpa hd0,← rpa hd0]
   congr 1; ring
  have h25:(d*(1 - d))^(1 - (n:Q) - 2*s)*(d^n - (d*(1 - d))^n) ≤
    ((1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q))*d^(2 - 2*s) := by
   calc
    _ ≤ ((1 / 2:Q)^(1 - (n:Q) - 2*s)*d^(1 - (n:Q) - 2*s))*((n:Q)*d^(n - 1)*d^2) :=
      mul_le_mul h28 h21 (sub_nonneg.mpr (pow_le_pow_left₀ (by nlinarith) (by nlinarith) n)) (by positivity)
    _ = ((1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q))*(d^(1 - (n:Q) - 2*s)*(d^(n - 1)*d^2)) := by ring
    _ = _ := by rw [h19]
  have hLnn:0 ≤ |2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2)*(V:Measure (W n)).real (unitBall n) := by positivity
  calc
   |2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2)*(V:Measure (W n)).real (unitBall n) *
      (d*(1 - d))^(1 - (n:Q) - 2*s)*(d^n - (d*(1 - d))^n)
    = (|2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2)*(V:Measure (W n)).real (unitBall n)) *
      ((d*(1 - d))^(1 - (n:Q) - 2*s)*(d^n - (d*(1 - d))^n)) := by ring
   _ ≤ (|2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2)*(V:Measure (W n)).real (unitBall n)) *
      (((1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q))*d^(2 - 2*s)) :=
     mul_le_mul_of_nonneg_left h25 hLnn
   _ = _ := by ring
 have h32:Tendsto (fun k:ℕ =>
   |2*s - (n:Q)| * (2:Q)^(|2*s - (n:Q)| + 2) *
    (V:Measure (W n)).real (unitBall n)*(1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q) *
    (δ k)^(2 - 2*s)) atTop (𝓝 0) := by
  have hpow:Tendsto (fun k:ℕ => (δ k)^(2 - 2*s)) atTop (𝓝 0) := by
   have h := (continuous_rpow_const (by linarith:0 ≤ 2 - 2*s)).continuousAt.tendsto.comp hδ_lim
   rw [zero_rpow (by linarith:2 - 2*s ≠ 0)] at h; exact h
  simpa using hpow.const_mul _
 refine squeeze_zero_norm' ?_ h32
 filter_upwards [hδ_lim.eventually (ge_mem_nhds (by norm_num:(0:Q) < 1 / 4))] with k hk
 rw [nab]; exact h18 (δ k) (hδ0 k) hk
def q133 {n:ℕ} (s:Q) (x:W n) (h:W n -> Q) (u:W n):Q :=
 let c := (‖x‖^2)⁻¹ • x
 if u = c then 0 else (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*h (q30 x u)
private lemma q134 {n:ℕ} {s r:Q} {x:W n}
  (hx0:x ≠ 0) (hx1:‖x‖ < 1) (hr1:1 < r) (hrc:r < ‖(‖x‖^2)⁻¹ • x‖)
  {h:W n -> Q} (hh:ContDiff Q ∞ h) (hsupp:∀ y:W n,r ≤ ‖y‖ -> h y = 0) :
  ContDiff Q ∞ (q133 s x h) /\ ∃ B:Q,∀ u:W n,|q133 s x h u| ≤ B := by
 set c := (‖x‖^2)⁻¹ • x
 set Rsq := (1 - ‖x‖^2) / ‖x‖^2
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]; field_simp [hnx.ne']
 set r0 := Rsq / (r+‖c‖)
 set r1 := Rsq / (‖c‖ - r)
 have hr0:0 < r0 := div_pos hR (by linarith [norm_nonneg c])
 have h17:0 < r1 := div_pos hR (sub_pos.mpr hrc)
 have h22:∀ u:W n,‖u - c‖ < r0 -> q133 s x h u = 0 := fun u hu => by
  unfold q133; dsimp only
  by_cases huc:u = c
  · rw [if_pos huc]
  ·
   rw [if_neg huc]
   have hnu:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
   have hTc:‖q30 x u - c‖ = Rsq / ‖u - c‖ := q32 hR huc
   have hgt:r+‖c‖ < Rsq / ‖u - c‖ := by
    rw [lt_div_iff₀ hnu]; have := (lt_div_iff₀ (by linarith [norm_nonneg c]:0 < r+‖c‖)).mp hu; linarith
   have h11:r ≤ ‖q30 x u‖ := by
    have := norm_sub_le (q30 x u) c; linarith
   rw [hsupp _ h11,mul_zero]
 have h21:∀ u:W n,r1 < ‖u - c‖ -> q133 s x h u = 0 := fun u hu => by
  unfold q133; dsimp only
  by_cases huc:u = c
  · rw [if_pos huc]
  ·
   rw [if_neg huc]
   have hnu:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
   have hTc:‖q30 x u - c‖ = Rsq / ‖u - c‖ := q32 hR huc
   have hlt:Rsq / ‖u - c‖ < ‖c‖ - r := by
    rw [div_lt_iff₀ hnu]; have := (div_lt_iff₀ (sub_pos.mpr hrc)).mp hu; linarith
   have h11:r ≤ ‖q30 x u‖ := by
    have := norm_sub_norm_le c (q30 x u); rw [norm_sub_rev] at this; linarith
   rw [hsupp _ h11,mul_zero]
 have h19:ContDiff Q ∞ (q133 s x h) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases huc:‖u - c‖ < r0
  ·
   refine contDiffAt_const (c := (0:Q)).congr_of_eventuallyEq ?_
   have hmem:ball c r0 ∈ 𝓝 u := isOpen_ball.mem_nhds (by simpa [mem_ball,dist_eq_norm] using huc)
   exact eventually_of_mem hmem fun v hv => h22 v (by simpa [mem_ball,dist_eq_norm] using hv)
  ·
   push Not at huc
   have hne:u ≠ c := fun h => by rw [h,sub_self,norm_zero] at huc; linarith
   have h20:‖u - c‖^2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne'
   have h15:ContDiffAt Q ∞ (fun v:W n => ‖v - c‖^2) u := by
    have h1:(fun v:W n => ‖v - c‖^2) = fun v => @inner Q _ _ (v - c) (v - c) := by
     ext v; rw [real_inner_self_eq_norm_sq]
    rw [h1]
    exact (contDiffAt_id.sub contDiffAt_const).inner Q (contDiffAt_id.sub contDiffAt_const)
   have h14:ContDiffAt Q ∞ (q30 x) u := by
    unfold q30 q28
    exact contDiffAt_const.add ((contDiffAt_const.div h15 h20).smul (contDiffAt_id.sub contDiffAt_const))
   have h13:ContDiffAt Q ∞ (fun v:W n => (‖c‖ / ‖v - c‖)^((n:Q) - 2*s)) u := by
    have h18:0 < ‖c‖^2 / ‖u - c‖^2 := by
     have:0 < ‖c‖ := by rw [hnc]; exact inv_pos.mpr hnx
     exact div_pos (sq_pos_of_pos this) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    have h12 := (contDiffAt_const.div h15 h20).rpow_const_of_ne h18.ne' (p := ((n:Q) - 2*s) / 2)
    refine h12.congr_of_eventuallyEq ?_
    have hmem:({c}:Set (W n))ᶜ ∈ 𝓝 u := isOpen_ne.mem_nhds hne
    exact eventually_of_mem hmem fun v hv => by
     have hnv:0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
     dsimp only [Pi.div_apply]
     rw [← div_pow,show (‖c‖ / ‖v - c‖)^2 = (‖c‖ / ‖v - c‖)^(2:Q) by norm_cast,
      ← rpm (by positivity)]; congr 1; ring
   have h16 := h13.mul (hh.contDiffAt.comp u h14)
   refine h16.congr_of_eventuallyEq ?_
   exact eventually_of_mem (isOpen_ne.mem_nhds hne) fun v hv => by
    unfold q133; dsimp only; rw [if_neg hv]; rfl
 refine ⟨h19,?_⟩
 obtain ⟨u0,_,hu0⟩ := (isCompact_closedBall c r1).exists_isMaxOn
  (nonempty_closedBall.mpr h17.le) h19.continuous.abs.continuousOn
 refine ⟨|q133 s x h u0|,fun u => ?_⟩
 by_cases hu:‖u - c‖ ≤ r1
 · exact hu0 (by simpa [mem_closedBall,dist_eq_norm] using hu)
 · push Not at hu; rw [h21 u hu,abs_zero]; exact abs_nonneg _
set_option maxHeartbeats 1200000 in
private lemma q135 {n:ℕ} {s r:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {x:W n} (hx0:x ≠ 0) (hx1:‖x‖ < 1) (hr1:1 < r) (hrc:r < ‖(‖x‖^2)⁻¹ • x‖)
  {h:W n -> Q} (hh:ContDiff Q ∞ h) (hsupp:∀ y:W n,r ≤ ‖y‖ -> h y = 0)
  {u:W n} (hu:u ∈ unitBall n) :
  let c := (‖x‖^2)⁻¹ • x
  let Rsq := (1 - ‖x‖^2) / ‖x‖^2
  fractional s (q133 s x h) u =
   (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(Rsq / ‖u - c‖^2)^(2*s) *
    fractional s h (q30 x u) := by
 intro c Rsq
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]; field_simp [hnx.ne']
 have h51:1 < ‖c‖ := by rw [hnc]; exact (one_lt_inv₀ hnx).mpr hx1
 have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
 have huc:u ≠ c := fun h => by rw [h] at hu1; linarith
 have hnuc:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
 set y := q30 x u
 have h74:y ∈ unitBall n := by rw [← q41 hx0 hx1]; exact ⟨u,hu,rfl⟩
 have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using h74
 have hyc:y ≠ c := fun h => by rw [h] at hy1; linarith
 have hnyc:0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
 have h54:‖y - c‖ = Rsq / ‖u - c‖ := q32 hR huc
 have h72:q30 x y = u := q33 hR huc
 obtain ⟨hK_cd,BK,hBK⟩ := q134 (s := s) hx0 hx1 hr1 hrc hh hsupp
 obtain ⟨Bh,hBh⟩:∃ Bh:Q,∀ z:W n,|h z| ≤ Bh := by
  obtain ⟨z0,_,hz0⟩ := (isCompact_closedBall (0:W n) r).exists_isMaxOn
   (nonempty_closedBall.mpr (by linarith)) hh.continuous.abs.continuousOn
  exact ⟨|h z0|,fun z => by
   by_cases hz:‖z‖ ≤ r
   · exact hz0 (by simpa [mem_closedBall] using hz)
   · push Not at hz; rw [hsupp z hz.le,abs_zero]; exact abs_nonneg _⟩
 obtain ⟨Lh,hLh0,hLh⟩:∃ Lh:Q,0 ≤ Lh /\ ∀ z ∈ closedBall y 1,|h y - h z| ≤ Lh*‖z - y‖ := by
  let g1:W n -> Q := fun w => h (y+(2:Q) • w) - h y
  have h45:ContDiff Q ∞ g1 := by
   change ContDiff Q ∞ (fun w:W n => (h ∘ fun w:W n => y+(2:Q) • w) w - h y)
   exact (hh.comp (contDiff_const.add ((contDiff_const (c := (2:Q))).smul contDiff_id))).sub contDiff_const
  obtain ⟨L1,hL10,hL1⟩ := q127 h45 (by simp [g1])
  refine ⟨L1 / 2,by positivity,fun z hz => ?_⟩
  have hz1:‖z - y‖ ≤ 1 := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hmem:((1 / 2:Q) • (z - y)) ∈ unitBall n := by
   simp only [unitBall,mem_ball,dist_zero_right,norm_smul,nnn (by positivity:(0:Q) ≤ 1 / 2)]
   linarith
  have h1 := hL1 _ hmem
  dsimp only [g1] at h1
  rw [smul_smul,show (2:Q)*(1 / 2) = 1 by norm_num,one_smul,add_sub_cancel,
   abs_sub_comm,norm_smul,nnn (by positivity:(0:Q) ≤ 1 / 2)] at h1
  linarith
 let ε:ℕ -> Q := fun k => 1 / ((k:Q)+1)
 have hε0:∀ k:ℕ,0 < ε k := fun k => by dsimp [ε]; positivity
 have hε_lim:Tendsto ε atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 obtain ⟨_,_,hK_lim_all⟩ := q108 hn hs0 hs1 zero_le_one hK_cd hBK
 have h49:Tendsto (fun k:ℕ => q102 s (ε k) (q133 s x h) u) atTop
   (𝓝 (fractional s (q133 s x h) u)) :=
  (hK_lim_all u (by simpa [mem_closedBall] using hu1.le)).2.2.2
 set fac := (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(Rsq / ‖u - c‖^2)^(2*s)
 let S_k:ℕ -> Set (W n) := fun k => {z:W n | z ≠ c /\ ε k < ‖u - q30 x z‖}
 have h24:∀ k:ℕ,MeasurableSet (S_k k) := fun k =>
  isOpen_ne.measurableSet.inter (measurableSet_lt measurable_const
   (g := fun z:W n => ‖u - q30 x z‖) (by unfold q30 q28; fun_prop))
 have h37:({c}:Set (W n))ᶜ ∈ ae (V:Measure (W n)) := by
  rw [mem_ae_iff,compl_compl]
  have:Nontrivial (W n) := ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
  exact measure_singleton c
 have h23:∀ k:ℕ,IntegrableOn (fun z:W n => (h y - h z) / ‖y - z‖^((n:Q)+2*s)) (S_k k) V := fun k => by
  have h53:S_k k ⊆ (ball y (min (‖y - c‖ / 2) (ε k*‖y - c‖ / (2*‖u - c‖))))ᶜ := fun z hz => by
   simp only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt]
   by_contra hlt
   push Not at hlt
   have h1:‖z - y‖ < ‖y - c‖ / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
   have h2:‖z - y‖ < ε k*‖y - c‖ / (2*‖u - c‖) := lt_of_lt_of_le hlt (min_le_right _ _)
   have h80:‖z - c‖ ≤ (3 / 2:Q)*‖y - c‖ := by
    have := norm_add_le (z - y) (y - c); simp only [sub_add_sub_cancel] at this; linarith
   have h81:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.1)
   have h42:‖u - q30 x z‖ = Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) := by
    conv_lhs => arg 1; arg 1; rw [← h72]
    exact q35 hR hyc hz.1
   have hgt:ε k < Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) := by rw [← h42]; exact hz.2
   have h79:‖y - c‖ / 2 ≤ ‖z - c‖ := by
    have := norm_sub_norm_le (y - c) (y - z); rw [sub_sub_sub_cancel_left,norm_sub_rev y z] at this; linarith
   have h22:Rsq / ‖y - c‖ = ‖u - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
   have h_ub:Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) ≤ 2*‖u - c‖*‖z - y‖ / ‖y - c‖ := by
    rw [norm_sub_rev y z,show Rsq*‖z - y‖ / (‖y - c‖*‖z - c‖) = (Rsq / ‖y - c‖)*‖z - y‖ / ‖z - c‖ by ring,h22]
    rw [div_le_div_iff₀ h81 hnyc]; nlinarith [mul_nonneg hnuc.le (norm_nonneg (z - y))]
   have h33:2*‖u - c‖*‖z - y‖ / ‖y - c‖ < ε k := by
    rw [div_lt_iff₀ hnyc]
    have := (lt_div_iff₀ (by positivity:0 < 2*‖u - c‖)).mp h2
    nlinarith
   linarith
  set ρk := min (‖y - c‖ / 2) (ε k*‖y - c‖ / (2*‖u - c‖))
  have hρk:0 < ρk := lt_min (half_pos hnyc) (div_pos (mul_pos (hε0 k) hnyc) (by positivity))
  have h39:IntegrableOn (fun z:W n => (2*Bh)*‖z - y‖^(-((n:Q)+2*s))) (ball y ρk)ᶜ V := by
   have h36:IntegrableOn (fun w:W n => (2*Bh)*‖w‖^(-((n:Q)+2*s))) (ball (0:W n) ρk)ᶜ V :=
    (q88 (α := -((n:Q)+2*s)) hn (by linarith) hρk).const_mul (2*Bh)
   rw [← integrable_indicator_iff isOpen_ball.measurableSet.compl] at h36 ⊢
   have heq:(ball y ρk)ᶜ.indicator (fun z:W n => 2*Bh*‖z - y‖^(-((n:Q)+2*s))) =
     fun z => (ball (0:W n) ρk)ᶜ.indicator (fun w:W n => 2*Bh*‖w‖^(-((n:Q)+2*s))) (z - y) := by
    ext z; by_cases hz:z ∈ (ball y ρk)ᶜ
    ·
     have hmem:z - y ∈ (ball (0:W n) ρk)ᶜ := by simpa [mem_ball,dist_eq_norm] using hz
     rw [indicator_of_mem hz,indicator_of_mem hmem]
    ·
     have hmem:z - y ∉ (ball (0:W n) ρk)ᶜ := by simpa [mem_ball,dist_eq_norm] using hz
     rw [indicator_of_notMem hz,indicator_of_notMem hmem]
   rw [heq]; exact h36.comp_sub_right y
  refine (h39.mono_set h53).mono'
   (((measurable_const.sub hh.continuous.measurable).div
    (((measurable_const.sub measurable_id).norm).pow_const _)).aestronglyMeasurable)
   (aem (h24 k) fun z hz => ?_)
  have hzy:0 < ‖z - y‖ := lt_of_lt_of_le hρk (by simpa [mem_ball,dist_eq_norm] using h53 hz)
  rw [nab,abs_div,norm_sub_rev y z,aP (rpp hzy _),
   div_eq_mul_inv,← rpn hzy.le]
  refine mul_le_mul_of_nonneg_right ?_ (rp0 hzy.le _)
  have h1 := abs_le.mp (hBh y); have h2 := abs_le.mp (hBh z); rw [abs_le]; constructor <;> linarith
 have h70:∀ k:ℕ,
   q102 s (ε k) (q133 s x h) u =
    fac*(normalization n s*∫ z in S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) +
    fac*h y*normalization n s*‖y - c‖^(-2*s) *
     ∫ w in {w:W n | w ≠ 0 /\ ε k / ‖u - c‖ < ‖w - ‖y - c‖⁻¹ • (y - c)‖ / ‖w‖},
      (‖w‖^(2*s - (n:Q)) - 1) / ‖w - ‖y - c‖⁻¹ • (y - c)‖^((n:Q)+2*s) := by
  intro k
  rw [q129 hn hs0 hs1 (hε0 k) hK_cd.continuous hBK u]
  let T_k:Set (W n) := {v:W n | v ≠ c /\ ε k < ‖u - v‖}
  have h26:T_k =ᵐ[V] (ball u (ε k))ᶜ := by
   have:Nontrivial (W n) := ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
   refine ae_eq_set.mpr ⟨measure_mono_null (fun v ⟨h1,h2⟩ => by
    have hv:v ∈ ball u (ε k) := by_contra fun h => h2 h
    have hlt:‖u - v‖ < ε k := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hv
    exact (not_lt.mpr hlt.le) h1.2) measure_empty,?_⟩
   have hsub:(ball u (ε k))ᶜ \ T_k ⊆ {c} ∪ sphere u (ε k) := fun v ⟨h1,h2⟩ => by
    by_cases hvc:v = c
    · exact Or.inl hvc
    ·
     refine Or.inr ?_
     have hge:ε k ≤ ‖u - v‖ := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using h1
     have hle:‖u - v‖ ≤ ε k := by_contra fun h => h2 ⟨hvc,lt_of_not_ge h⟩
     show dist v u = ε k; rw [dist_eq_norm,norm_sub_rev]; linarith
   exact measure_mono_null hsub (measure_union_null (measure_singleton c) (Measure.addHaar_sphere V u (ε k)))
  have h60 := setIntegral_congr_set
   (f := fun v:W n => (q133 s x h u - q133 s x h v) / ‖u - v‖^((n:Q)+2*s)) h26
  rw [show (∫ v in (ball u (ε k))ᶜ,(q133 s x h u - q133 s x h v) / ‖u - v‖^((n:Q)+2*s)) =
   ∫ v in T_k,(q133 s x h u - q133 s x h v) / ‖u - v‖^((n:Q)+2*s) from h60.symm]
  have h46:q30 x '' S_k k = T_k := by
   ext v; constructor
   ·
    rintro ⟨z,hz,rfl⟩
    exact ⟨fun h => by
     have := q32 hR hz.1
     rw [show q28 c Rsq z = q30 x z from rfl,h,sub_self,norm_zero] at this
     exact (div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hz.1))).ne' this.symm,hz.2⟩
   ·
    intro hv
    have h28:q30 x v ≠ c := fun h => by
     have := q32 hR hv.1
     rw [show q28 c Rsq v = q30 x v from rfl,h,sub_self,norm_zero] at this
     exact (div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hv.1))).ne' this.symm
    exact ⟨q30 x v,⟨h28,by rw [q30,q33 hR hv.1]; exact hv.2⟩,
     q33 hR hv.1⟩
  have h32:IntegrableOn (fun v:W n => (q133 s x h u - q133 s x h v) / ‖u - v‖^((n:Q)+2*s)) T_k V := by
   have h19:IntegrableOn (fun v:W n => (2*BK)*‖v - u‖^(-((n:Q)+2*s))) (ball u (ε k))ᶜ V := by
    have h36:IntegrableOn (fun w:W n => (2*BK)*‖w‖^(-((n:Q)+2*s))) (ball (0:W n) (ε k))ᶜ V :=
     (q88 (α := -((n:Q)+2*s)) hn (by linarith) (hε0 k)).const_mul (2*BK)
    rw [← integrable_indicator_iff isOpen_ball.measurableSet.compl] at h36 ⊢
    have heq:(ball u (ε k))ᶜ.indicator (fun v:W n => 2*BK*‖v - u‖^(-((n:Q)+2*s))) =
      fun v => (ball (0:W n) (ε k))ᶜ.indicator (fun w:W n => 2*BK*‖w‖^(-((n:Q)+2*s))) (v - u) := by
     ext v; by_cases hv:v ∈ (ball u (ε k))ᶜ
     · rw [indicator_of_mem hv,indicator_of_mem (show v - u ∈ (ball (0:W n) (ε k))ᶜ by simpa [mem_ball,dist_eq_norm] using hv)]
     · rw [indicator_of_notMem hv,indicator_of_notMem (show v - u ∉ (ball (0:W n) (ε k))ᶜ by simpa [mem_ball,dist_eq_norm] using hv)]
    rw [heq]; exact h36.comp_sub_right u
   refine (h19.congr_set_ae h26).mono'
    (((measurable_const.sub hK_cd.continuous.measurable).div
     (((measurable_const.sub measurable_id).norm).pow_const _)).aestronglyMeasurable)
    (aem (isOpen_ne.measurableSet.inter (measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm)) fun v hv => ?_)
   have huv:0 < ‖v - u‖ := by rw [norm_sub_rev]; exact lt_trans (hε0 k) hv.2
   rw [nab,abs_div,norm_sub_rev u v,aP (rpp huv _),
    div_eq_mul_inv,← rpn huv.le]
   refine mul_le_mul_of_nonneg_right ?_ (rp0 huv.le _)
   have h1 := abs_le.mp (hBK u); have h2 := abs_le.mp (hBK v); rw [abs_le]; constructor <;> linarith
  rw [← h46,q30,q40 hR (h24 k) (fun hc => hc.1 rfl)]
  have h56:∀ z ∈ S_k k,
    (Rsq / ‖z - c‖^2)^n *
      ((q133 s x h u - q133 s x h (q28 c Rsq z)) / ‖u - q28 c Rsq z‖^((n:Q)+2*s)) =
     fac*((h y - h z) / ‖y - z‖^((n:Q)+2*s)) +
     fac*h y*(((‖z - c‖ / ‖y - c‖)^(2*s - (n:Q)) - 1) / ‖y - z‖^((n:Q)+2*s)) := by
   intro z hz
   have hzc:z ≠ c := hz.1
   have hnzc:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
   have h29:q28 c Rsq z ≠ c := fun h => by
    have := q32 hR hzc; rw [h,sub_self,norm_zero] at this
    exact (div_pos hR hnzc).ne' this.symm
   have hK_u:q133 s x h u = (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*h y := by
    unfold q133; dsimp only; rw [if_neg huc]
   have h18:q133 s x h (q28 c Rsq z) =
     (‖c‖*‖z - c‖ / Rsq)^((n:Q) - 2*s)*h z := by
    unfold q133; dsimp only; rw [if_neg h29,q30,q33 hR hzc,
     q32 hR hzc,div_div_eq_mul_div]
   have h42:‖u - q28 c Rsq z‖ = Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) := by
    conv_lhs => arg 1; arg 1; rw [← h72]
    exact q35 hR hyc hzc
   have h52:0 < ‖c‖ := lt_trans zero_lt_one h51
   have h75:0 < ‖y - z‖ := by
    have hgt := hz.2; change ε k < ‖u - q28 c Rsq z‖ at hgt; rw [h42] at hgt
    by_contra h0; push Not at h0; have hyz0:‖y - z‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [hyz0,mul_zero,zero_div] at hgt; linarith [hε0 k]
   rw [hK_u,h18,h42]
   have hjac:(Rsq / ‖z - c‖^2)^n = Rsq^(n:Q)*‖z - c‖^(-2*(n:Q)) := by
    rw [div_pow,div_eq_mul_inv,← rpow_natCast Rsq n,← rpow_natCast (‖z - c‖^2) n,
     show ‖z - c‖^2 = ‖z - c‖^(2:Q) by norm_cast,← rpm hnzc.le,
     ← rpn hnzc.le]; congr 2; ring
   have hden:(Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖))^((n:Q)+2*s) =
     Rsq^((n:Q)+2*s)*‖y - z‖^((n:Q)+2*s) /
      (‖y - c‖^((n:Q)+2*s)*‖z - c‖^((n:Q)+2*s)) := by
    rw [mdr (by positivity) (by positivity),mul_rpow hR.le h75.le,
     mul_rpow hnyc.le hnzc.le]
   have h20:(‖c‖ / ‖u - c‖)^((n:Q) - 2*s) =
     ‖c‖^((n:Q) - 2*s)*‖y - c‖^((n:Q) - 2*s) / Rsq^((n:Q) - 2*s) := by
    have h71:‖u - c‖ = Rsq / ‖y - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
    rw [h71,div_div_eq_mul_div,mdr (by positivity) hR.le,mul_rpow h52.le hnyc.le]
   have h17:(‖c‖*‖z - c‖ / Rsq)^((n:Q) - 2*s) =
     ‖c‖^((n:Q) - 2*s)*‖z - c‖^((n:Q) - 2*s) / Rsq^((n:Q) - 2*s) := by
    rw [mdr (by positivity) hR.le,mul_rpow h52.le hnzc.le]
   have h44:fac = ‖c‖^((n:Q) - 2*s)*Rsq^(-(n:Q))*‖y - c‖^((n:Q)+2*s) := by
    have h71:‖u - c‖ = Rsq / ‖y - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
    change (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(Rsq / ‖u - c‖^2)^(2*s) = _
    rw [h71,div_div_eq_mul_div ‖c‖ Rsq ‖y - c‖,div_pow,div_div_eq_mul_div Rsq (Rsq^2) (‖y - c‖^2),
     mdr (by positivity) hR.le,mul_rpow h52.le hnyc.le,
     mdr (by positivity) (sq_nonneg Rsq),mul_rpow hR.le (sq_nonneg _),
     show (Rsq^2)^(2*s) = Rsq^(4*s) by rw [show Rsq^2 = Rsq^(2:Q) by norm_cast,← rpm hR.le]; congr 1; ring,
     show (‖y - c‖^2)^(2*s) = ‖y - c‖^(4*s) by rw [show ‖y - c‖^2 = ‖y - c‖^(2:Q) by norm_cast,← rpm hnyc.le]; congr 1; ring]
    have hR_p:Rsq^(2*s) / (Rsq^((n:Q) - 2*s)*Rsq^(4*s)) = Rsq^(-(n:Q)) := by
     rw [← rpa hR,← rpow_sub hR]; congr 1; ring
    have hy_p:‖y - c‖^((n:Q) - 2*s)*‖y - c‖^(4*s) = ‖y - c‖^((n:Q)+2*s) := by
     rw [← rpa hnyc]; congr 1; ring
    have h1:Rsq^((n:Q) - 2*s) ≠ 0 := (rpp hR _).ne'
    have h2:Rsq^(4*s) ≠ 0 := (rpp hR _).ne'
    calc
     ‖c‖^((n:Q) - 2*s)*‖y - c‖^((n:Q) - 2*s) / Rsq^((n:Q) - 2*s) *
       (Rsq^(2*s)*‖y - c‖^(4*s) / Rsq^(4*s))
      = ‖c‖^((n:Q) - 2*s)*(Rsq^(2*s) / (Rsq^((n:Q) - 2*s)*Rsq^(4*s))) *
        (‖y - c‖^((n:Q) - 2*s)*‖y - c‖^(4*s)) := by field_simp [h1,h2]
     _ = _ := by rw [hR_p,hy_p]
   have h21:Rsq^(n:Q) / (Rsq^((n:Q) - 2*s)*Rsq^((n:Q)+2*s)) = Rsq^(-(n:Q)) := by
    rw [← rpa hR,← rpow_sub hR]; congr 1; ring
   have h77:‖z - c‖^(-2*(n:Q))*‖z - c‖^((n:Q)+2*s) = ‖z - c‖^(2*s - (n:Q)) := by
    rw [← rpa hnzc]; congr 1; ring
   have h78:‖z - c‖^(2*s - (n:Q))*‖z - c‖^((n:Q) - 2*s) = 1 := by
    rw [← rpa hnzc,show 2*s - (n:Q)+((n:Q) - 2*s) = 0 by ring,rpow_zero]
   have h76:‖z - c‖^(2*s - (n:Q))*‖y - c‖^((n:Q) - 2*s) = (‖z - c‖ / ‖y - c‖)^(2*s - (n:Q)) := by
    rw [mdr hnzc.le hnyc.le,div_eq_mul_inv,← rpn hnyc.le,show -(2*s - (n:Q)) = (n:Q) - 2*s by ring]
   rw [hjac,hden,h20,h17,h44]
   have hne1:Rsq^((n:Q) - 2*s) ≠ 0 := (rpp hR _).ne'
   have hne2:Rsq^((n:Q)+2*s) ≠ 0 := (rpp hR _).ne'
   have hne3:‖y - c‖^((n:Q)+2*s) ≠ 0 := (rpp hnyc _).ne'
   have hne4:‖z - c‖^((n:Q)+2*s) ≠ 0 := (rpp hnzc _).ne'
   have hne5:‖y - z‖^((n:Q)+2*s) ≠ 0 := (rpp h75 _).ne'
   calc
    Rsq^(n:Q)*‖z - c‖^(-2*(n:Q)) *
      ((‖c‖^((n:Q) - 2*s)*‖y - c‖^((n:Q) - 2*s) / Rsq^((n:Q) - 2*s)*h y -
       ‖c‖^((n:Q) - 2*s)*‖z - c‖^((n:Q) - 2*s) / Rsq^((n:Q) - 2*s)*h z) /
       (Rsq^((n:Q)+2*s)*‖y - z‖^((n:Q)+2*s) / (‖y - c‖^((n:Q)+2*s)*‖z - c‖^((n:Q)+2*s))))
     = ‖c‖^((n:Q) - 2*s)*(Rsq^(n:Q) / (Rsq^((n:Q) - 2*s)*Rsq^((n:Q)+2*s))) *
       ‖y - c‖^((n:Q)+2*s) *
       (((‖z - c‖^(-2*(n:Q))*‖z - c‖^((n:Q)+2*s))*‖y - c‖^((n:Q) - 2*s)*h y -
        (‖z - c‖^(-2*(n:Q))*‖z - c‖^((n:Q)+2*s))*‖z - c‖^((n:Q) - 2*s)*h z) /
        ‖y - z‖^((n:Q)+2*s)) := by field_simp [hne1,hne2,hne3,hne4,hne5]
    _ = ‖c‖^((n:Q) - 2*s)*Rsq^(-(n:Q))*‖y - c‖^((n:Q)+2*s) *
       (((‖z - c‖ / ‖y - c‖)^(2*s - (n:Q))*h y - h z) / ‖y - z‖^((n:Q)+2*s)) := by
      rw [h21,h77,h78,one_mul,h76]
    _ = _ := by ring
  have h57:IntegrableOn (fun z:W n =>
    (Rsq / ‖z - c‖^2)^n *
     ((q133 s x h u - q133 s x h (q28 c Rsq z)) / ‖u - q28 c Rsq z‖^((n:Q)+2*s)))
    (S_k k) V := by
   have h40:∀ z ∈ S_k k,HasFDerivWithinAt (q28 c Rsq) (q37 c Rsq z) (S_k k) z :=
    fun z hz => (q38 c Rsq hz.1).hasFDerivWithinAt
   have hinj:InjOn (q28 c Rsq) (S_k k) := fun z1 hz1 z2 hz2 h => by
    have := congr_arg (q28 c Rsq) h; rwa [q33 hR hz1.1,q33 hR hz2.1] at this
   have h27:q28 c Rsq '' S_k k = T_k := h46
   have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul V (h24 k) h40 hinj _).mp (h27.symm ▸ h32)
   refine hi.congr (aem (h24 k) fun z hz => ?_)
   dsimp only; rw [smul_eq_mul,q39 c hR hz.1]
  have h67:IntegrableOn (fun z:W n =>
    fac*h y*(((‖z - c‖ / ‖y - c‖)^(2*s - (n:Q)) - 1) / ‖y - z‖^((n:Q)+2*s)))
    (S_k k) V :=
   ((h57.congr (aem (h24 k) h56)).sub ((h23 k).const_mul fac)).congr
    (aem (h24 k) fun _ _ => by dsimp only [Pi.sub_apply]; ring)
  rw [sIc (h24 k) h56,integral_add ((h23 k).const_mul fac) h67,
   icm,icm]
  set e := ‖y - c‖⁻¹ • (y - c)
  let W_k:Set (W n) := {w:W n | w ≠ 0 /\ ε k / ‖u - c‖ < ‖w - e‖ / ‖w‖}
  have h30:MeasurableSet W_k :=
   isOpen_ne.measurableSet.inter (measurableSet_lt measurable_const
    ((measurable_id.sub measurable_const).norm.div measurable_norm))
  have h31:(fun w:W n => c+‖y - c‖ • w) '' W_k = S_k k := by
   ext z; constructor
   ·
    rintro ⟨w,hw,rfl⟩
    have hzc:c+‖y - c‖ • w ≠ c := fun h => by
     have:‖y - c‖ • w = 0 := by simpa using congr_arg (· - c) h
     exact hw.1 ((smul_eq_zero.mp this).resolve_left hnyc.ne')
    refine ⟨hzc,?_⟩
    have h42:‖u - q30 x (c+‖y - c‖ • w)‖ = Rsq*‖y - (c+‖y - c‖ • w)‖ / (‖y - c‖*‖(c+‖y - c‖ • w) - c‖) := by
     conv_lhs => arg 1; arg 1; rw [← h72]
     exact q35 hR hyc hzc
    rw [h42,add_sub_cancel_left,norm_smul,nnn hnyc.le]
    have hwy:‖y - (c+‖y - c‖ • w)‖ = ‖y - c‖*‖w - e‖ := by
     rw [show y - (c+‖y - c‖ • w) = -(‖y - c‖ • (w - e)) by
      dsimp [e]; rw [smul_sub,smul_smul,mul_inv_cancel₀ hnyc.ne',one_smul]; abel,
      norm_neg,norm_smul,nnn hnyc.le]
    have h22:Rsq / ‖y - c‖ = ‖u - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
    rw [hwy,show Rsq*(‖y - c‖*‖w - e‖) / (‖y - c‖*(‖y - c‖*‖w‖)) = (Rsq / ‖y - c‖)*(‖w - e‖ / ‖w‖) by
     field_simp [hnyc.ne',(norm_pos_iff.mpr hw.1).ne'],h22]
    exact (div_lt_iff₀ hnuc).mp hw.2 |>.trans_eq (mul_comm _ _)
   ·
    intro hz
    set w := ‖y - c‖⁻¹ • (z - c)
    have hw0:w ≠ 0 := fun h => hz.1 (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hnyc.ne')))
    have hzw:c+‖y - c‖ • w = z := by dsimp [w]; rw [smul_smul,mul_inv_cancel₀ hnyc.ne',one_smul,add_sub_cancel]
    refine ⟨w,⟨hw0,?_⟩,hzw⟩
    have h42:‖u - q30 x z‖ = ‖u - c‖*(‖w - e‖ / ‖w‖) := by
     have h1:‖u - q30 x z‖ = Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) := by
      conv_lhs => arg 1; arg 1; rw [← h72]
      exact q35 hR hyc hz.1
     rw [h1,← hzw,add_sub_cancel_left,norm_smul,nnn hnyc.le]
     have hwy:‖y - (c+‖y - c‖ • w)‖ = ‖y - c‖*‖w - e‖ := by
      rw [show y - (c+‖y - c‖ • w) = -(‖y - c‖ • (w - e)) by
       dsimp [e]; rw [smul_sub,smul_smul ‖y - c‖ ‖y - c‖⁻¹ (y - c),mul_inv_cancel₀ hnyc.ne',one_smul]; abel,
       norm_neg,norm_smul,nnn hnyc.le]
     have h22:Rsq / ‖y - c‖ = ‖u - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
     rw [hwy,show Rsq*(‖y - c‖*‖w - e‖) / (‖y - c‖*(‖y - c‖*‖w‖)) = (Rsq / ‖y - c‖)*(‖w - e‖ / ‖w‖) by
      field_simp [hnyc.ne',(norm_pos_iff.mpr hw0).ne'],h22]
    rw [div_lt_iff₀ hnuc,mul_comm]; have hz2 := hz.2; rw [h42] at hz2; exact hz2
  have h11:∫ z in S_k k,(((‖z - c‖ / ‖y - c‖)^(2*s - (n:Q)) - 1) / ‖y - z‖^((n:Q)+2*s)) =
    ‖y - c‖^(-2*s)*∫ w in W_k,(‖w‖^(2*s - (n:Q)) - 1) / ‖w - e‖^((n:Q)+2*s) := by
   rw [← h31]
   have h40:∀ w ∈ W_k,HasFDerivWithinAt (fun v:W n => c+‖y - c‖ • v)
     (‖y - c‖ • ContinuousLinearMap.id Q (W n)) W_k w := fun w _ =>
    (((hasFDerivAt_id w).const_smul ‖y - c‖).const_add c).hasFDerivWithinAt
   have hinj:InjOn (fun v:W n => c+‖y - c‖ • v) W_k := fun _ _ _ _ h =>
    smul_right_injective (W n) hnyc.ne' (add_left_cancel h)
   rw [integral_image_eq_integral_abs_det_fderiv_smul V h30 h40 hinj,← icm]
   refine sIc h30 fun w _ => ?_
   have hdet : |(‖y - c‖ • ContinuousLinearMap.id Q (W n)).det| = ‖y - c‖^n := by
    change |LinearMap.det (‖y - c‖ • LinearMap.id)| = ‖y - c‖^n
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,q19,aP (pow_pos hnyc _)]
   have hwy:‖y - (c+‖y - c‖ • w)‖ = ‖y - c‖*‖w - e‖ := by
    rw [show y - (c+‖y - c‖ • w) = -(‖y - c‖ • (w - e)) by
     dsimp [e]; rw [smul_sub,smul_smul,mul_inv_cancel₀ hnyc.ne',one_smul]; abel,
     norm_neg,norm_smul,nnn hnyc.le]
   rw [smul_eq_mul,hdet,add_sub_cancel_left,norm_smul,nnn hnyc.le,
    mul_div_cancel_left₀ _ hnyc.ne',hwy,mul_rpow hnyc.le (norm_nonneg _),
    ← rpow_natCast ‖y - c‖ n]
   have hpow:‖y - c‖^(n:Q) / ‖y - c‖^((n:Q)+2*s) = ‖y - c‖^(-2*s) := by
    rw [← rpow_sub hnyc]; congr 1; ring
   have hne:‖y - c‖^((n:Q)+2*s) ≠ 0 := (rpp hnyc _).ne'
   calc
    ‖y - c‖^(n:Q)*((‖w‖^(2*s - (n:Q)) - 1) / (‖y - c‖^((n:Q)+2*s)*‖w - e‖^((n:Q)+2*s)))
     = (‖y - c‖^(n:Q) / ‖y - c‖^((n:Q)+2*s)) *
       ((‖w‖^(2*s - (n:Q)) - 1) / ‖w - e‖^((n:Q)+2*s)) := by field_simp [hne]
    _ = _ := by rw [hpow]
  rw [h11]; ring
 have h68:Tendsto (fun k:ℕ =>
   fac*h y*normalization n s*‖y - c‖^(-2*s) *
    ∫ w in {w:W n | w ≠ 0 /\ ε k / ‖u - c‖ < ‖w - ‖y - c‖⁻¹ • (y - c)‖ / ‖w‖},
     (‖w‖^(2*s - (n:Q)) - 1) / ‖w - ‖y - c‖⁻¹ • (y - c)‖^((n:Q)+2*s)) atTop (𝓝 0) := by
  have h43:‖‖y - c‖⁻¹ • (y - c)‖ = 1 := by
   rw [norm_smul,nnn (inv_nonneg.mpr hnyc.le),inv_mul_cancel₀ hnyc.ne']
  have hδ_lim:Tendsto (fun k:ℕ => ε k / ‖u - c‖) atTop (𝓝 0) := by
   simpa using hε_lim.div_const ‖u - c‖
  simpa using (q132 hn hs0 hs1 h43 (fun k => div_pos (hε0 k) hnuc) hδ_lim).const_mul
   (fac*h y*normalization n s*‖y - c‖^(-2*s))
 let η:ℕ -> Q := fun k => ε k*‖y - c‖ / ‖u - c‖
 have hη0:∀ k:ℕ,0 < η k := fun k => div_pos (mul_pos (hε0 k) hnyc) hnuc
 have hη_lim:Tendsto η atTop (𝓝 0) := by
  simpa using (hε_lim.mul_const ‖y - c‖).div_const ‖u - c‖
 have h69:Tendsto (fun k:ℕ => q102 s (η k) h y) atTop (𝓝 (fractional s h y)) := by
  obtain ⟨_,_,h_all⟩ := q108 hn hs0 hs1 zero_le_one hh hBh
  have h16 := (h_all y (by simpa [mem_closedBall] using hy1.le)).1
  unfold q102 fractional; refine Tendsto.const_mul _ ?_
  let G:W n -> Q := fun w => (h y - (h (y+w)+h (y - w)) / 2) / ‖w‖^((n:Q)+2*s)
  have hrew:(fun k:ℕ => ∫ w in (ball (0:W n) (η k))ᶜ,G w) =
    fun k => ∫ w:W n,(ball (0:W n) (η k))ᶜ.indicator G w := by
   ext k; rw [integral_indicator isOpen_ball.measurableSet.compl]
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖G w‖)
   (fun k => h16.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl) h16.norm
   (fun k => ae_of_all _ fun w => by
    by_cases hw:w ∈ (ball (0:W n) (η k))ᶜ
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]; simp) ?_
  filter_upwards [q111 hn] with w hw
  refine tendsto_const_nhds.congr' ((hη_lim.eventually (ge_mem_nhds (norm_pos_iff.mpr hw))).mono fun k hk => ?_)
  exact (indicator_of_mem (show w ∈ (ball (0:W n) (η k))ᶜ by
   simp only [mem_compl_iff,mem_ball,dist_zero_right,not_lt]; exact hk) G).symm
 have h62:Tendsto (fun k:ℕ =>
   (normalization n s*∫ z in S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) -
   q102 s (η k) h y) atTop (𝓝 0) := by
  set Csh := normalization n s*(2*(Lh*(V:Measure (W n)).real (unitBall n) *
   (1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)))
  have h73:Tendsto (fun k:ℕ => Csh*(η k)^(2 - 2*s)) atTop (𝓝 0) := by
   have hpow := (continuous_rpow_const (by linarith:0 ≤ 2 - 2*s)).continuousAt.tendsto.comp hη_lim
   rw [zero_rpow (by linarith:2 - 2*s ≠ 0)] at hpow
   simpa using hpow.const_mul Csh
  refine squeeze_zero_norm' ?_ h73
  have hev1:∀ᶠ k:ℕ in atTop,ε k / ‖u - c‖ ≤ 1 / 4 :=
   (by simpa using hε_lim.div_const ‖u - c‖:Tendsto (fun k => ε k / ‖u - c‖) atTop (𝓝 0)).eventually
    (ge_mem_nhds (by norm_num:(0:Q) < 1 / 4))
  have hev2:∀ᶠ k:ℕ in atTop,η k ≤ 1 / 2 := hη_lim.eventually (ge_mem_nhds (by norm_num:(0:Q) < 1 / 2))
  filter_upwards [hev1,hev2] with k hk1 hk2
  rw [q129 hn hs0 hs1 (hη0 k) hh.continuous hBh y,← mul_sub,
   nab,abs_mul,aP (q8 hn hs0 hs1)]
  let B_k:Set (W n) := (ball y (η k))ᶜ \ {c}
  have h12:B_k =ᵐ[V] (ball y (η k))ᶜ :=
   ae_eq_set.mpr ⟨measure_mono_null (t := ∅) (fun _ ⟨h1,h2⟩ => h2 h1.1) measure_empty,
    measure_mono_null (t := {c}) (fun z ⟨h1,h2⟩ => by by_contra hne; exact h2 ⟨h1,hne⟩)
     (by rw [← compl_compl ({c}:Set (W n)),← mem_ae_iff]; exact h37)⟩
  have h14:MeasurableSet B_k := isOpen_ball.measurableSet.compl.diff (measurableSet_singleton c)
  have h13:IntegrableOn (fun z:W n => (h y - h z) / ‖y - z‖^((n:Q)+2*s)) B_k V := by
   have hK:IntegrableOn (fun w:W n => (2*Bh)*‖w‖^(-((n:Q)+2*s))) (ball (0:W n) (η k))ᶜ V :=
    (q88 (α := -((n:Q)+2*s)) hn (by linarith) (hη0 k)).const_mul (2*Bh)
   rw [← integrable_indicator_iff isOpen_ball.measurableSet.compl] at hK
   have hK_y:IntegrableOn (fun z:W n => (2*Bh)*‖z - y‖^(-((n:Q)+2*s))) (ball y (η k))ᶜ V := by
    rw [← integrable_indicator_iff isOpen_ball.measurableSet.compl]
    have heq:(ball y (η k))ᶜ.indicator (fun z:W n => 2*Bh*‖z - y‖^(-((n:Q)+2*s))) =
      fun z => (ball (0:W n) (η k))ᶜ.indicator (fun w:W n => 2*Bh*‖w‖^(-((n:Q)+2*s))) (z - y) := by
     ext z; by_cases hz:z ∈ (ball y (η k))ᶜ
     · rw [indicator_of_mem hz,indicator_of_mem (show z - y ∈ (ball (0:W n) (η k))ᶜ by simpa [mem_ball,dist_eq_norm] using hz)]
     · rw [indicator_of_notMem hz,indicator_of_notMem (show z - y ∉ (ball (0:W n) (η k))ᶜ by simpa [mem_ball,dist_eq_norm] using hz)]
    rw [heq]; exact hK.comp_sub_right y
   refine (hK_y.mono_set sdiff_subset).mono' (Measurable.aestronglyMeasurable (by have := hh.continuous; fun_prop))
    (aem h14 fun z hz => ?_)
   have hzy:0 < ‖z - y‖ := lt_of_lt_of_le (hη0 k) (by simpa [mem_ball,dist_eq_norm] using hz.1)
   rw [nab,abs_div,norm_sub_rev y z,aP (rpp hzy _),
    div_eq_mul_inv,← rpn hzy.le]
   refine mul_le_mul_of_nonneg_right ?_ (rp0 hzy.le _)
   have h1 := abs_le.mp (hBh y); have h2 := abs_le.mp (hBh z); rw [abs_le]; constructor <;> linarith
  have h59 := setIntegral_congr_set (f := fun z:W n => (h y - h z) / ‖y - z‖^((n:Q)+2*s)) h12
  rw [show (∫ z in (ball y (η k))ᶜ,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) =
   ∫ z in B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s) from h59.symm]
  have h25:∫ z in S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s) =
    (∫ z in S_k k ∩ B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) +
    ∫ z in S_k k \ B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s) := by
   have h1:S_k k = (S_k k ∩ B_k) ∪ (S_k k \ B_k) := (inter_union_sdiff _ _).symm
   conv_lhs => rw [h1]
   exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right) ((h24 k).diff h14)
    ((h23 k).mono_set inter_subset_left) ((h23 k).mono_set sdiff_subset)
  have h15:∫ z in B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s) =
    (∫ z in S_k k ∩ B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) +
    ∫ z in B_k \ S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s) := by
   have h1:B_k = (S_k k ∩ B_k) ∪ (B_k \ S_k k) := by rw [inter_comm]; exact (inter_union_sdiff _ _).symm
   conv_lhs => rw [h1]
   exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_left) (h14.diff (h24 k))
    (h13.mono_set inter_subset_right) (h13.mono_set sdiff_subset)
  rw [h25,h15,add_sub_add_left_eq_sub]
  set δ' := ε k / ‖u - c‖
  have hδ'0:0 < δ' := div_pos (hε0 k) hnuc
  have hη_eq:η k = δ'*‖y - c‖ := by dsimp [η,δ']; ring
  set η₁ := η k*(1 - δ')
  set η₂ := η k*(1+2*δ')
  have hη1_pos:0 < η₁ := mul_pos (hη0 k) (by linarith)
  have hη12:η₁ ≤ η₂ := by dsimp [η₁,η₂]; nlinarith [hη0 k]
  have hη2_le1:η₂ ≤ 1 := by dsimp [η₂]; nlinarith
  have h63:S_k k \ B_k ⊆ {z:W n | η₁ ≤ ‖z - y‖ /\ ‖z - y‖ ≤ η₂} := fun z hz => by
   have hzc:z ≠ c := hz.1.1
   have hlt:‖z - y‖ < η k := by
    by_contra hge; exact hz.2 ⟨by simpa [mem_ball,dist_eq_norm] using hge,hzc⟩
   have h42:‖u - q30 x z‖ = ‖u - c‖*‖z - y‖ / ‖z - c‖ := by
    have h1:‖u - q30 x z‖ = Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) := by
     conv_lhs => arg 1; arg 1; rw [← h72]
     exact q35 hR hyc hzc
    have h22:Rsq / ‖y - c‖ = ‖u - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
    rw [h1,norm_sub_rev y z,show Rsq*‖z - y‖ / (‖y - c‖*‖z - c‖) = (Rsq / ‖y - c‖)*‖z - y‖ / ‖z - c‖ by ring,h22]
   have hgt:δ'*‖z - c‖ < ‖z - y‖ := by
    have h1 := hz.1.2; rw [h42] at h1
    have h81:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    have h2 := (lt_div_iff₀ h81).mp h1
    dsimp [δ']; rw [div_mul_eq_mul_div,div_lt_iff₀ hnuc]; linarith
   have h79:‖y - c‖*(1 - δ') ≤ ‖z - c‖ := by
    have := norm_sub_norm_le (y - c) (y - z); rw [sub_sub_sub_cancel_left,norm_sub_rev y z] at this
    rw [hη_eq] at hlt; nlinarith
   exact ⟨by dsimp [η₁]; rw [hη_eq]; nlinarith,by dsimp [η₂]; nlinarith [hη0 k]⟩
  have h64:B_k \ S_k k ⊆ {z:W n | η₁ ≤ ‖z - y‖ /\ ‖z - y‖ ≤ η₂} := fun z hz => by
   have hzc:z ≠ c := hz.1.2
   have hge:η k ≤ ‖z - y‖ := by simpa [mem_ball,dist_eq_norm] using hz.1.1
   have h42:‖u - q30 x z‖ = ‖u - c‖*‖z - y‖ / ‖z - c‖ := by
    have h1:‖u - q30 x z‖ = Rsq*‖y - z‖ / (‖y - c‖*‖z - c‖) := by
     conv_lhs => arg 1; arg 1; rw [← h72]
     exact q35 hR hyc hzc
    have h22:Rsq / ‖y - c‖ = ‖u - c‖ := by rw [h54,div_div_cancel₀ hR.ne']
    rw [h1,norm_sub_rev y z,show Rsq*‖z - y‖ / (‖y - c‖*‖z - c‖) = (Rsq / ‖y - c‖)*‖z - y‖ / ‖z - c‖ by ring,h22]
   have h47:‖u - q30 x z‖ ≤ ε k := by_contra fun h => hz.2 ⟨hzc,lt_of_not_ge h⟩
   have h81:0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
   have h48:‖z - y‖ ≤ δ'*‖z - c‖ := by
    rw [h42] at h47; have h1 := (div_le_iff₀ h81).mp h47
    dsimp [δ']; rw [div_mul_eq_mul_div,le_div_iff₀ hnuc]; linarith
   have h80:‖z - c‖ ≤ ‖y - c‖+‖z - y‖ := by
    have := norm_add_le (z - y) (y - c); simp only [sub_add_sub_cancel] at this; linarith
   have h34:(1 - δ')*‖z - y‖ ≤ η k := by rw [hη_eq]; nlinarith
   have h35:‖z - y‖ ≤ η₂ := by dsimp [η₂]; nlinarith [hη0 k,norm_nonneg (z - y)]
   exact ⟨by dsimp [η₁]; nlinarith [hη0 k],h35⟩
  have hbd1 := q131 hn hs0 hη1_pos hη12 hLh0 ((h24 k).diff h14) h63
   (Measurable.aestronglyMeasurable (by have := hh.continuous; fun_prop))
   (fun z hz => hLh z (by simpa [mem_closedBall,dist_eq_norm] using le_trans (h63 hz).2 hη2_le1))
  have hbd2 := q131 hn hs0 hη1_pos hη12 hLh0 (h14.diff (h24 k)) h64
   (Measurable.aestronglyMeasurable (by have := hh.continuous; fun_prop))
   (fun z hz => hLh z (by simpa [mem_closedBall,dist_eq_norm] using le_trans (h64 hz).2 hη2_le1))
  have h61:Lh*(V:Measure (W n)).real (unitBall n)*η₁^(1 - (n:Q) - 2*s)*(η₂^n - η₁^n) ≤
    Lh*(V:Measure (W n)).real (unitBall n)*(1 / 2:Q)^(1 - (n:Q) - 2*s) *
     (n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)*(η k)^(2 - 2*s) := by
   have hη1_ge:(1 / 2:Q)*η k ≤ η₁ := by dsimp [η₁]; nlinarith [hη0 k]
   have hη2_le:η₂ ≤ 2*η k := by dsimp [η₂]; nlinarith [hη0 k]
   have h55:η₁^(1 - (n:Q) - 2*s) ≤ (1 / 2:Q)^(1 - (n:Q) - 2*s)*(η k)^(1 - (n:Q) - 2*s) := by
    rw [← mul_rpow (by positivity) (hη0 k).le]
    exact rpnp (by positivity) hη1_ge (by linarith [show (1:Q) ≤ n by exact_mod_cast hn])
   have h41:η₂^n - η₁^n ≤ (n:Q)*(2*η k)^(n - 1)*(3*δ'*η k) := by
    have h1 := q130 (n := n) hη1_pos.le hη12
    have h2:η₂ - η₁ = 3*δ'*η k := by dsimp [η₁,η₂]; ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans hη1_pos.le hη12) hη2_le _) (by positivity))
     (by positivity))
   have hδ'_eq:3*δ'*η k = (3 / ‖y - c‖)*(η k)^2 := by rw [hη_eq]; field_simp [hnyc.ne']
   have h38:(η k)^(1 - (n:Q) - 2*s)*((η k)^(n - 1)*(η k)^2) = (η k)^(2 - 2*s) := by
    rw [← rpow_natCast (η k) (n - 1),Nat.cast_sub hn,Nat.cast_one,
     show (η k)^2 = (η k)^(2:Q) by norm_cast,← rpa (hη0 k),← rpa (hη0 k)]
    congr 1; ring
   have h50:η₁^(1 - (n:Q) - 2*s)*(η₂^n - η₁^n) ≤
     (1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)*(η k)^(2 - 2*s) := by
    rw [hδ'_eq,mul_pow (2:Q) (η k)] at h41
    calc
     _ ≤ ((1 / 2:Q)^(1 - (n:Q) - 2*s)*(η k)^(1 - (n:Q) - 2*s)) *
       ((n:Q)*((2:Q)^(n - 1)*(η k)^(n - 1))*((3 / ‖y - c‖)*(η k)^2)) :=
       mul_le_mul h55 h41 (sub_nonneg.mpr (pow_le_pow_left₀ hη1_pos.le hη12 n)) (by positivity)
     _ = ((1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)) *
       ((η k)^(1 - (n:Q) - 2*s)*((η k)^(n - 1)*(η k)^2)) := by ring
     _ = _ := by rw [h38]
   calc
    Lh*(V:Measure (W n)).real (unitBall n)*η₁^(1 - (n:Q) - 2*s)*(η₂^n - η₁^n)
     = (Lh*(V:Measure (W n)).real (unitBall n))*(η₁^(1 - (n:Q) - 2*s)*(η₂^n - η₁^n)) := by ring
    _ ≤ (Lh*(V:Measure (W n)).real (unitBall n)) *
       ((1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)*(η k)^(2 - 2*s)) :=
      mul_le_mul_of_nonneg_left h50 (by positivity)
    _ = _ := by ring
  have htri := abs_sub (∫ z in S_k k \ B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s))
   (∫ z in B_k \ S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s))
  have h65 : |(∫ z in S_k k \ B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) -
     ∫ z in B_k \ S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)| ≤
    2*(Lh*(V:Measure (W n)).real (unitBall n) *
     (1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)*(η k)^(2 - 2*s)) :=
   le_trans htri (le_trans (add_le_add (le_trans hbd1 h61) (le_trans hbd2 h61)) (le_of_eq (two_mul _).symm))
  calc
   normalization n s * |(∫ z in S_k k \ B_k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)) -
     ∫ z in B_k \ S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)|
    ≤ normalization n s*(2*(Lh*(V:Measure (W n)).real (unitBall n) *
      (1 / 2:Q)^(1 - (n:Q) - 2*s)*(n:Q)*(2:Q)^(n - 1)*(3 / ‖y - c‖)*(η k)^(2 - 2*s))) :=
     mul_le_mul_of_nonneg_left h65 (q8 hn hs0 hs1).le
   _ = Csh*(η k)^(2 - 2*s) := by dsimp only [Csh]; ring
 have h66:Tendsto (fun k:ℕ => fac*(normalization n s*∫ z in S_k k,(h y - h z) / ‖y - z‖^((n:Q)+2*s)))
   atTop (𝓝 (fac*fractional s h y)) := by
  have h1 := h62.add h69
  simp only [sub_add_cancel,zero_add] at h1
  exact h1.const_mul fac
 have h58:Tendsto (fun k:ℕ => q102 s (ε k) (q133 s x h) u) atTop (𝓝 (fac*fractional s h y)) := by
  have h1 := h66.add h68
  rw [add_zero] at h1
  exact h1.congr fun k => (h70 k).symm
 exact tendsto_nhds_unique h49 h58
private lemma q136 {n:ℕ} {s:Q} {x:W n}
  (hx0:x ≠ 0) (hx1:‖x‖ < 1) {u:W n} (hu1:1 < ‖u‖) (huc:u ≠ (‖x‖^2)⁻¹ • x) :
  let c := (‖x‖^2)⁻¹ • x
  let Rsq := (1 - ‖x‖^2) / ‖x‖^2
  (Rsq / ‖u - c‖^2)^n*poisson s x (q30 x u) =
   (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*poisson s (0:W n) u := by
 intro c Rsq
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]; field_simp [hnx.ne']
 have h15:0 < ‖c‖ := by rw [hnc]; exact inv_pos.mpr hnx
 have h16:Rsq = ‖c‖^2 - 1 := by rw [hnc]; dsimp [Rsq]; field_simp [hnx.ne']
 have h0c:(0:W n) ≠ c := fun h => by rw [← h,norm_zero] at h15; exact h15.ne' rfl
 have hnuc:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
 have hnu:0 < ‖u‖ := lt_trans zero_lt_one hu1
 have h1m:‖q30 x u‖^2 - 1 = Rsq*(‖u‖^2 - 1) / ‖u - c‖^2 := by
  have h := q36 h16 huc; change 1 - ‖q30 x u‖^2 = _ at h
  rw [show Rsq*(‖u‖^2 - 1) / ‖u - c‖^2 = -(Rsq*(1 - ‖u‖^2) / ‖u - c‖^2) by ring]; linarith
 have h12:‖x - q30 x u‖ = Rsq*‖u‖ / (‖c‖*‖u - c‖) := by
  conv_lhs => arg 1; arg 1; rw [← q42 hx0]
  have h := q35 hR h0c huc
  simpa [q30] using h
 have h1x:1 - ‖x‖^2 = Rsq / ‖c‖^2 := by rw [hnc]; dsimp [Rsq]; field_simp [hnx.ne']
 unfold poisson
 change (Rsq / ‖u - c‖^2)^n*(q1 n s*(1 - ‖x‖^2)^s /
   ((‖q30 x u‖^2 - 1)^s*‖x - q30 x u‖^n)) =
  (‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(q1 n s*(1 - ‖(0:W n)‖^2)^s /
   ((‖u‖^2 - 1)^s*‖(0:W n) - u‖^n))
 simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,mul_one,zero_sub,norm_neg]
 have hu2:0 < ‖u‖^2 - 1 := by nlinarith
 have h13:(Rsq / ‖u - c‖^2)^n = Rsq^n / (‖u - c‖^2)^n := div_pow _ _ _
 have h14:(Rsq*‖u‖ / (‖c‖*‖u - c‖))^n = Rsq^n*‖u‖^n / (‖c‖^n*‖u - c‖^n) := by
  rw [div_pow,mul_pow,mul_pow]
 rw [h1x,h1m,h12,h13,h14,mdr hR.le (sq_nonneg ‖c‖),
  mdr (mul_nonneg hR.le hu2.le) (sq_nonneg _),mul_rpow hR.le hu2.le,
  mdr h15.le hnuc.le]
 have hc2s:(‖c‖^2)^s = ‖c‖^(2*s) := by
  rw [show ‖c‖^2 = ‖c‖^(2:Q) by norm_cast,← rpm h15.le]
 have h17:(‖u - c‖^2)^s = ‖u - c‖^(2*s) := by
  rw [show ‖u - c‖^2 = ‖u - c‖^(2:Q) by norm_cast,← rpm hnuc.le]
 have h11:‖c‖^n / ‖c‖^(2*s) = ‖c‖^((n:Q) - 2*s) := by
  rw [← rpow_natCast ‖c‖ n,← rpow_sub h15]
 have h18:‖u - c‖^(2*s) / ‖u - c‖^n = (‖u - c‖^((n:Q) - 2*s))⁻¹ := by
  rw [← rpow_natCast ‖u - c‖ n,← rpow_sub hnuc,← rpn hnuc.le]; congr 1; ring
 rw [hc2s,h17]
 have h1:Rsq^s ≠ 0 := (rpp hR _).ne'
 have h2:Rsq^n ≠ 0 := (pow_pos hR n).ne'
 have h3:‖c‖^(2*s) ≠ 0 := (rpp h15 _).ne'
 have h4:‖u - c‖^(2*s) ≠ 0 := (rpp hnuc _).ne'
 have h5:(‖u - c‖^2)^n ≠ 0 := (pow_pos (sq_pos_of_pos hnuc) n).ne'
 have h6:‖u - c‖^n ≠ 0 := (pow_pos hnuc n).ne'
 have h7:‖c‖^n ≠ 0 := (pow_pos h15 n).ne'
 have h8:(‖u‖^2 - 1)^s ≠ 0 := (rpp hu2 _).ne'
 have h9:‖u‖^n ≠ 0 := (pow_pos hnu n).ne'
 have h10:‖u - c‖^((n:Q) - 2*s) ≠ 0 := (rpp hnuc _).ne'
 have hsqn:(‖u - c‖^2)^n = ‖u - c‖^n*‖u - c‖^n := by rw [sq,mul_pow]
 rw [hsqn]
 calc
  Rsq^n / (‖u - c‖^n*‖u - c‖^n) *
    (q1 n s*(Rsq^s / ‖c‖^(2*s)) /
     (Rsq^s*(‖u‖^2 - 1)^s / ‖u - c‖^(2*s)*(Rsq^n*‖u‖^n / (‖c‖^n*‖u - c‖^n))))
   = (‖c‖^n / ‖c‖^(2*s))*(‖u - c‖^(2*s) / ‖u - c‖^n) *
     (q1 n s / ((‖u‖^2 - 1)^s*‖u‖^n)) := by
    field_simp [h1,h2,h3,h4,h6,h7,h8,h9]
  _ = ‖c‖^((n:Q) - 2*s) / ‖u - c‖^((n:Q) - 2*s) *
     (q1 n s / ((‖u‖^2 - 1)^s*‖u‖^n)) := by
    rw [h11,h18,← div_eq_mul_inv]
private lemma q137 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {x:W n} (hx:x ∈ unitBall n):IntegrableOn (green s x) (unitBall n) V := by
 by_cases hx0:x = 0
 · subst hx0; exact q121 hn hs0 hs1
 have hx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using hx
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 set c := (‖x‖^2)⁻¹ • x
 set Rsq := (1 - ‖x‖^2) / ‖x‖^2
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]; field_simp [hnx.ne']
 have h14:1 < ‖c‖ := by rw [hnc]; exact (one_lt_inv₀ hnx).mpr hx1
 refine ⟨q69 hs0 x,?_⟩
 rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => q68 hn hs0 x y)]
 have h12:∀ u ∈ unitBall n,HasFDerivWithinAt (q30 x) (q37 c Rsq u) (unitBall n) u :=
  fun u hu => (q38 c Rsq (fun h => by
   have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
   rw [h] at hu1; linarith)).hasFDerivWithinAt
 have hinj:InjOn (q30 x) (unitBall n) := fun u1 hu1 u2 hu2 h => by
  have h1:u1 ≠ c := fun hc => by
   have hlt:‖u1‖ < 1 := by simpa [unitBall,mem_ball] using hu1
   rw [hc] at hlt; linarith
  have h2:u2 ≠ c := fun hc => by
   have hlt:‖u2‖ < 1 := by simpa [unitBall,mem_ball] using hu2
   rw [hc] at hlt; linarith
  have := congr_arg (q30 x) h; rwa [q30,q33 hR h1,q33 hR h2] at this
 conv_lhs => rw [← q41 hx0 hx1]
 rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul V (q54 n) h12 hinj]
 set Cg := (Rsq / (‖c‖ - 1)^2)^n*max ((Rsq / (‖c‖*(‖c‖ - 1)))^(2*s - (n:Q)))
  ((Rsq / (‖c‖*(‖c‖+1)))^(2*s - (n:Q)))
 have h11:0 ≤ Cg := by
  have h1:0 < ‖c‖ - 1 := sub_pos.mpr h14
  have h2:0 ≤ max ((Rsq / (‖c‖*(‖c‖ - 1)))^(2*s - (n:Q)))
    ((Rsq / (‖c‖*(‖c‖+1)))^(2*s - (n:Q))) :=
   le_trans (rp0 (by positivity) _) (le_max_left _ _)
  dsimp only [Cg]; positivity
 calc
  _ ≤ ∫⁻ u in unitBall n,ENNReal.ofReal (Cg*green s (0:W n) u) :=
    lintegral_mono_ae (aem (q54 n) fun u hu => by
     have hu1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
     have huc:u ≠ c := fun h => by rw [h] at hu1; linarith
     have hnuc:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
     have h15:0 < ‖c‖ := lt_trans zero_lt_one h14
     have h18:‖c‖ - 1 ≤ ‖u - c‖ := by have := norm_sub_norm_le c u; rw [norm_sub_rev] at this; linarith
     have h17:‖u - c‖ ≤ ‖c‖+1 := by have := norm_sub_le u c; linarith
     rw [q39 c hR huc,← ENNReal.ofReal_mul (by positivity),q71 hs0 hx0 hx hu]
     apply ENNReal.ofReal_le_ofReal
     have h13:(Rsq / ‖u - c‖^2)^n ≤ (Rsq / (‖c‖ - 1)^2)^n :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hR.le (sq_pos_of_pos (by linarith))
       (pow_le_pow_left₀ (by linarith) h18 2)) n
     have h16:(Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q)) ≤
       max ((Rsq / (‖c‖*(‖c‖ - 1)))^(2*s - (n:Q))) ((Rsq / (‖c‖*(‖c‖+1)))^(2*s - (n:Q))) := by
      rcases le_total 0 (2*s - (n:Q)) with h | h
      ·
       exact le_trans (rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hR.le (by positivity) (mul_le_mul_of_nonneg_left h18 h15.le)) h)
        (le_max_left _ _)
      ·
       exact le_trans (rpnp (by positivity)
        (div_le_div_of_nonneg_left hR.le (by positivity) (mul_le_mul_of_nonneg_left h17 h15.le)) h)
        (le_max_right _ _)
     calc
      (Rsq / ‖u - c‖^2)^n*((Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q))*green s 0 u)
       = ((Rsq / ‖u - c‖^2)^n*(Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q)))*green s 0 u := by ring
      _ ≤ Cg*green s 0 u := mul_le_mul_of_nonneg_right
        (mul_le_mul h13 h16 (rp0 (by positivity) _) (by positivity))
        (q68 hn hs0 0 u))
  _ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((q121 hn hs0 hs1).const_mul Cg)
     (ae_of_all _ fun u => mul_nonneg h11 (q68 hn hs0 0 u))]
    exact ENNReal.ofReal_lt_top
private lemma q138 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {x:W n} (hx:x ∈ unitBall n):IntegrableOn (poisson s x) {y:W n | 1 < ‖y‖} V := by
 have hx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using hx
 have hP0 := q55 (by rw [q26 hn hs0 hs1]; exact one_ne_zero)
 have h15:AEStronglyMeasurable (poisson s x) (V.restrict {y:W n | 1 < ‖y‖}) :=
  Measurable.aestronglyMeasurable (by unfold poisson; fun_prop)
 have hle:∀ y ∈ {y:W n | (1:Q) < ‖y‖},‖poisson s x y‖ ≤ ((1 - ‖x‖)⁻¹)^n*poisson s (0:W n) y := fun y hy => by
  have hy1:1 < ‖y‖ := hy
  have h16:(1 - ‖x‖)*‖y‖ ≤ ‖x - y‖ := by have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; nlinarith [norm_nonneg x]
  have h12:0 < 1 - ‖x‖ := sub_pos.mpr hx1
  have h11:0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have h18:0 < ‖y‖^2 - 1 := by nlinarith
  have hPnn:0 ≤ poisson s x y := by
   unfold poisson; have := q5 hn; have := q7 hs0 hs1; positivity
  rw [nab,aN hPnn]
  unfold poisson
  simp only [norm_zero,zero_pow (by norm_num:2 ≠ 0),sub_zero,one_rpow,zero_sub,norm_neg]
  have h1x:(1 - ‖x‖^2)^s ≤ 1 := rpow_le_one h11.le (by nlinarith [norm_nonneg x]) hs0.le
  have h17:((1 - ‖x‖)*‖y‖)^n ≤ ‖x - y‖^n := pow_le_pow_left₀ (by positivity) h16 n
  have h13:0 ≤ Gamma ((n:Q) / 2)*sin (Real.pi*s) / Real.pi^((n:Q) / 2+1) := by
   have := q5 hn; have := q7 hs0 hs1; positivity
  have h14:0 < (‖y‖^2 - 1)^s*((1 - ‖x‖)*‖y‖)^n := by
   have hny:0 < ‖y‖ := lt_trans zero_lt_one hy1; positivity
  calc
   _ ≤ (Gamma ((n:Q) / 2)*sin (Real.pi*s) / Real.pi^((n:Q) / 2+1))*1 /
      ((‖y‖^2 - 1)^s*((1 - ‖x‖)*‖y‖)^n) :=
     div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1x h13) h14
      (mul_le_mul_of_nonneg_left h17 (rp0 h18.le _))
   _ = (1 - ‖x‖)⁻¹^n*(Gamma ((n:Q) / 2)*sin (Real.pi*s) / Real.pi^((n:Q) / 2+1)*1 /
      ((‖y‖^2 - 1)^s*‖y‖^n)) := by
     rw [mul_pow,inv_pow]
     field_simp [h12.ne',(rpp h18 s).ne',(pow_pos (lt_trans zero_lt_one hy1) n).ne']
 exact (hP0.const_mul ((1 - ‖x‖)⁻¹^n)).mono' h15
  (aem (measurableSet_lt measurable_const measurable_norm) hle)
theorem q139 {n:ℕ} {s:Q} (hn:1 ≤ n) (hs0:0 < s) (hs1:s < 1)
  {x:W n} (hx:x ∈ unitBall n)
  {f:W n -> Q} (hf:ContDiff Q ∞ f) {B:Q} (hB:∀ y,|f y| ≤ B) :
  f x = (∫ y in unitBall n,green s x y*fractional s f y) +
   ∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f y := by
 by_cases hx0:x = 0
 · subst hx0; exact q128 hn hs0 hs1 hf hB
 have hx1:‖x‖ < 1 := by simpa [unitBall,mem_ball] using hx
 have hnx:0 < ‖x‖ := norm_pos_iff.mpr hx0
 set c := (‖x‖^2)⁻¹ • x
 set Rsq := (1 - ‖x‖^2) / ‖x‖^2
 have hR:0 < Rsq := div_pos (by nlinarith) (sq_pos_of_pos hnx)
 have hnc:‖c‖ = ‖x‖⁻¹ := by
  simp only [c,norm_smul,nnn (by positivity:0 ≤ (‖x‖^2)⁻¹)]; field_simp [hnx.ne']
 have h44:1 < ‖c‖ := by rw [hnc]; exact (one_lt_inv₀ hnx).mpr hx1
 set r := (1+‖c‖) / 2
 set rIn := (1+r) / 2
 have hr1:1 < r := by dsimp [r]; linarith
 have hrc:r < ‖c‖ := by dsimp [r]; linarith
 have h49:1 < rIn := by dsimp [rIn]; linarith
 have h50:rIn < r := by dsimp [rIn]; linarith
 let χ:ContDiffBump (0:W n) := ⟨rIn,r,by positivity,h50⟩
 let f1:W n -> Q := fun y => χ y*f y
 let f2:W n -> Q := fun y => (1 - χ y)*f y
 have hχ_cd:ContDiff Q ∞ (fun y:W n => χ y) := χ.contDiff (n := (⊤:ℕ∞))
 have h32:ContDiff Q ∞ f1 := hχ_cd.mul hf
 have h36:ContDiff Q ∞ f2 := (contDiff_const.sub hχ_cd).mul hf
 have hB0:0 ≤ B := le_trans (abs_nonneg (f 0)) (hB 0)
 have h31:∀ y,|f1 y| ≤ B := fun y => by
  dsimp [f1]; rw [abs_mul,aN χ.nonneg]
  calc
   χ y * |f y| ≤ 1*B := mul_le_mul χ.le_one (hB y) (abs_nonneg _) zero_le_one
   _ = B := one_mul B
 have h35:∀ y,|f2 y| ≤ B := fun y => by
  dsimp [f2]; rw [abs_mul,aN (sub_nonneg.mpr χ.le_one)]
  calc
   (1 - χ y) * |f y| ≤ 1*B := mul_le_mul (by linarith [χ.nonneg (x := y)]) (hB y) (abs_nonneg _) zero_le_one
   _ = B := one_mul B
 have h33:∀ y:W n,r ≤ ‖y‖ -> f1 y = 0 := fun y hy => by
  dsimp [f1]; rw [χ.zero_of_le_dist (by simpa [dist_zero_right] using hy),zero_mul]
 have h38:∀ y:W n,‖y‖ ≤ rIn -> f2 y = 0 := fun y hy => by
  dsimp [f2]; rw [χ.one_of_mem_closedBall (by simpa [mem_closedBall] using hy),sub_self,zero_mul]
 have h34:f1 x = f x := by
  dsimp [f1]; rw [χ.one_of_mem_closedBall (by simpa [mem_closedBall] using le_trans hx1.le h49.le),one_mul]
 have h19:IntegrableOn (green s x) (unitBall n) V := q137 hn hs0 hs1 hx
 have h25:IntegrableOn (poisson s x) {y:W n | 1 < ‖y‖} V := q138 hn hs0 hs1 hx
 have h51:f x = (∫ y in unitBall n,green s x y*fractional s f1 y) +
   ∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f1 y := by
  obtain ⟨hK_cd,BK,hBK⟩ := q134 (s := s) hx0 hx1 hr1 hrc h32 h33
  have h0 := q128 hn hs0 hs1 hK_cd hBK
  have hK0:q133 s x f1 0 = f x := by
   unfold q133; dsimp only
   have h0c:(0:W n) ≠ c := fun h => by rw [← h,norm_zero] at h44; linarith
   rw [if_neg h0c,zero_sub,norm_neg,div_self (lt_trans zero_lt_one h44).ne',
    one_rpow,one_mul,q42 hx0,h34]
  have h41:(∫ u in unitBall n,green s (0:W n) u*fractional s (q133 s x f1) u) =
    ∫ y in unitBall n,green s x y*fractional s f1 y := by
   conv_rhs => rw [← q41 hx0 hx1]
   rw [q30,q40 hR (q54 n)
    (fun hc => by
     have h1:‖c‖ < 1 := by simpa [unitBall,mem_ball] using hc
     linarith)]
   refine sIc (q54 n) fun u hu => ?_
   have huc:u ≠ c := fun h => by
    have h1:‖u‖ < 1 := by simpa [unitBall,mem_ball] using hu
    rw [h] at h1; linarith
   have hnuc:0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
   have h45:0 < ‖c‖ := lt_trans zero_lt_one h44
   rw [q135 hn hs0 hs1 hx0 hx1 hr1 hrc h32 h33 hu,
    show q28 c Rsq u = q30 x u from rfl,
    q71 hs0 hx0 hx hu]
   have h48:(‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(Rsq / ‖u - c‖^2)^(2*s) =
     (Rsq / ‖u - c‖^2)^n*(Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q)) := by
    rw [mdr h45.le hnuc.le,mdr hR.le (sq_nonneg _),
     div_pow,mdr hR.le (by positivity),mul_rpow h45.le hnuc.le,
     show (‖u - c‖^2)^(2*s) = ‖u - c‖^(4*s) by
      rw [show ‖u - c‖^2 = ‖u - c‖^(2:Q) by norm_cast,← rpm hnuc.le]; congr 1; ring,
     show (‖u - c‖^2)^n = ‖u - c‖^(2*(n:Q)) by
      rw [← rpow_natCast _ n,show ‖u - c‖^2 = ‖u - c‖^(2:Q) by norm_cast,← rpm hnuc.le],
     ← rpow_natCast Rsq n]
    have hR_p:Rsq^(n:Q)*Rsq^(2*s - (n:Q)) = Rsq^(2*s) := by
     rw [← rpa hR]; congr 1; ring
    have hc_p:‖c‖^((n:Q) - 2*s)*‖c‖^(2*s - (n:Q)) = 1 := by
     rw [← rpa h45,show (n:Q) - 2*s+(2*s - (n:Q)) = 0 by ring,rpow_zero]
    have h53:‖u - c‖^(2*(n:Q))*‖u - c‖^(2*s - (n:Q)) = ‖u - c‖^((n:Q) - 2*s)*‖u - c‖^(4*s) := by
     rw [← rpa hnuc,← rpa hnuc]; congr 1; ring
    have hne1:‖u - c‖^((n:Q) - 2*s) ≠ 0 := (rpp hnuc _).ne'
    have hne2:‖u - c‖^(4*s) ≠ 0 := (rpp hnuc _).ne'
    have hne3:‖u - c‖^(2*(n:Q)) ≠ 0 := (rpp hnuc _).ne'
    have hne4:‖c‖^(2*s - (n:Q)) ≠ 0 := (rpp h45 _).ne'
    have hne5:‖u - c‖^(2*s - (n:Q)) ≠ 0 := (rpp hnuc _).ne'
    field_simp [hne1,hne2,hne3,hne4,hne5]
    calc
     _ = (‖c‖^((n:Q) - 2*s)*‖c‖^(2*s - (n:Q)))*Rsq^(2*s) *
        (‖u - c‖^(2*(n:Q))*‖u - c‖^(2*s - (n:Q))) := by
         rw [show (n:Q)*2 = 2*(n:Q) by ring]; ring
     _ = Rsq^(2*s)*(‖u - c‖^((n:Q) - 2*s)*‖u - c‖^(4*s)) := by rw [hc_p,one_mul,h53]
     _ = _ := by rw [← hR_p,show s*4 = 4*s by ring]; ring
   calc
    green s 0 u*((‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(Rsq / ‖u - c‖^2)^(2*s)*fractional s f1 (q30 x u))
     = ((‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*(Rsq / ‖u - c‖^2)^(2*s))*(green s 0 u*fractional s f1 (q30 x u)) := by ring
    _ = ((Rsq / ‖u - c‖^2)^n*(Rsq / (‖c‖*‖u - c‖))^(2*s - (n:Q)))*(green s 0 u*fractional s f1 (q30 x u)) := by rw [h48]
    _ = _ := by ring
  have h47:(∫ u in {u:W n | 1 < ‖u‖},poisson s (0:W n) u*q133 s x f1 u) =
    ∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f1 y := by
   have h26:({c}:Set (W n))ᶜ ∈ ae (V:Measure (W n)) := by
    rw [mem_ae_iff,compl_compl]
    have:Nontrivial (W n) := ⟨⟨e0 hn,0,fun h => by have := congrArg norm h; simp [q53] at this⟩⟩
    exact measure_singleton c
   let Eset:Set (W n) := {u:W n | 1 < ‖u‖} \ {c}
   have h12:Eset =ᵐ[V] {u:W n | 1 < ‖u‖} :=
    ae_eq_set.mpr ⟨measure_mono_null (t := ∅) (fun _ ⟨h1,h2⟩ => h2 h1.1) measure_empty,
     measure_mono_null (t := {c}) (fun z ⟨h1,h2⟩ => by by_contra hne; exact h2 ⟨h1,hne⟩)
      (by rw [← compl_compl ({c}:Set (W n)),← mem_ae_iff]; exact h26)⟩
   have h14:MeasurableSet Eset := (measurableSet_lt measurable_const measurable_norm).diff (measurableSet_singleton c)
   have h46:Rsq = ‖c‖^2 - 1 := by rw [hnc]; dsimp [Rsq]; field_simp [hnx.ne']
   have h13:q30 x '' Eset = Eset := by
    have hmap:∀ u ∈ Eset,q30 x u ∈ Eset := fun u hu => by
     have h1m := q36 h46 hu.2
     have hu1:1 < ‖u‖ := hu.1
     have hgt:1 < ‖q30 x u‖ := by
      have hneg:1 - ‖q30 x u‖^2 < 0 := by
       change 1 - ‖q28 c Rsq u‖^2 < 0; rw [h1m]
       exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR (by nlinarith))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu.2)))
      nlinarith [norm_nonneg (q30 x u)]
     exact ⟨hgt,fun h => by
      have := q32 hR hu.2
      rw [show q28 c Rsq u = q30 x u from rfl,h,sub_self,norm_zero] at this
      exact (div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hu.2))).ne' this.symm⟩
    ext y; constructor
    · rintro ⟨u,hu,rfl⟩; exact hmap u hu
    · intro hy; exact ⟨q30 x y,hmap y hy,q33 hR hy.2⟩
   have hs1 := setIntegral_congr_set (f := fun u:W n => poisson s (0:W n) u*q133 s x f1 u) h12
   have hs2 := setIntegral_congr_set (f := fun y:W n => poisson s x y*f1 y) h12
   rw [show (∫ u in {u:W n | 1 < ‖u‖},poisson s (0:W n) u*q133 s x f1 u) =
     ∫ u in Eset,poisson s (0:W n) u*q133 s x f1 u from hs1.symm,
    show (∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f1 y) =
     ∫ y in Eset,poisson s x y*f1 y from hs2.symm]
   conv_rhs => rw [← h13]
   rw [q30,q40 hR h14 (fun h => h.2 rfl)]
   refine sIc h14 fun u hu => ?_
   have huc:u ≠ c := hu.2
   have hpm := q136 (s := s) hx0 hx1 hu.1 huc
   unfold q133; dsimp only; rw [if_neg huc]
   calc
    poisson s 0 u*((‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*f1 (q30 x u))
     = ((‖c‖ / ‖u - c‖)^((n:Q) - 2*s)*poisson s 0 u)*f1 (q30 x u) := by ring
    _ = ((Rsq / ‖u - c‖^2)^n*poisson s x (q30 x u))*f1 (q30 x u) := by rw [← hpm]
    _ = _ := by rw [show q30 x u = q28 c Rsq u from rfl]; ring
  rw [hK0,h41,h47] at h0; exact h0
 have h52:(0:Q) = (∫ y in unitBall n,green s x y*fractional s f2 y) +
   ∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f2 y := by
  have h40:∀ y ∈ unitBall n,
    fractional s f2 y = -(normalization n s*∫ z in {z:W n | 1 < ‖z‖},f2 z / ‖y - z‖^((n:Q)+2*s)) := by
   intro y hy
   have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
   have h37:f2 y = 0 := h38 y (le_trans hy1.le h49.le)
   have hgap:0 < rIn - 1 := sub_pos.mpr h49
   have h57:∫ w in ball (0:W n) (rIn - 1),
     (f2 y - (f2 (y+w)+f2 (y - w)) / 2) / ‖w‖^((n:Q)+2*s) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun w hw => by
     have h54:‖w‖ < rIn - 1 := by simpa [mem_ball] using hw
     have hp:‖y+w‖ ≤ rIn := by linarith [norm_add_le y w]
     have hm:‖y - w‖ ≤ rIn := by linarith [norm_sub_le y w]
     rw [h37,h38 _ hp,h38 _ hm]; simp
   obtain ⟨_,_,h_all⟩ := q108 hn hs0 hs1 zero_le_one h36 h35
   have h15 := (h_all y (by simpa [mem_closedBall] using hy1.le)).1
   have hadd := integral_add_compl (s := ball (0:W n) (rIn - 1)) isOpen_ball.measurableSet h15
   rw [h57,zero_add] at hadd
   have htf:fractional s f2 y = q102 s (rIn - 1) f2 y := by
    unfold fractional q102; rw [hadd]
   rw [htf,q129 hn hs0 hs1 hgap h36.continuous h35 y,← mul_neg]
   congr 1
   have h29:∀ z ∈ (ball y (rIn - 1))ᶜ,(f2 y - f2 z) / ‖y - z‖^((n:Q)+2*s) =
     -(f2 z / ‖y - z‖^((n:Q)+2*s)) := fun z _ => by rw [h37,zero_sub,neg_div]
   rw [sIc isOpen_ball.measurableSet.compl h29,integral_neg]
   congr 1
   rw [← integral_indicator isOpen_ball.measurableSet.compl,
    ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
   congr 1; ext z
   by_cases hz:rIn ≤ ‖z‖
   ·
    have h1:z ∈ (ball y (rIn - 1))ᶜ := by
     simp only [mem_compl_iff,mem_ball,dist_eq_norm,not_lt]
     have := norm_sub_norm_le z y; linarith
    have h2:z ∈ {z:W n | (1:Q) < ‖z‖} := lt_of_lt_of_le h49 hz
    rw [indicator_of_mem h1,indicator_of_mem h2]
   ·
    push Not at hz
    have hfz:f2 z = 0 := h38 z hz.le
    by_cases h1:z ∈ (ball y (rIn - 1))ᶜ <;> by_cases h2:z ∈ {z:W n | (1:Q) < ‖z‖} <;>
     simp [Set.indicator,h1,h2,hfz]
  let K:W n × W n -> Q := fun p => green s x p.1*f2 p.2 / ‖p.1 - p.2‖^((n:Q)+2*s)
  have h20:Integrable K ((V.restrict (unitBall n)).prod (V.restrict {z:W n | 1 < ‖z‖})) := by
   have h43:AEStronglyMeasurable K ((V.restrict (unitBall n)).prod (V.restrict {z:W n | 1 < ‖z‖})) :=
    (((q69 hs0 x).comp_fst.mul
     (h36.continuous.aestronglyMeasurable.restrict.comp_snd)).mul
     (Measurable.aestronglyMeasurable (f := fun p:W n × W n => (‖p.1 - p.2‖^((n:Q)+2*s))⁻¹)
      (by fun_prop))).congr (ae_of_all _ fun p => by simp only [K,Pi.mul_apply,div_eq_mul_inv])
   set C2 := B*max ((rIn - 1)^(-((n:Q)+2*s))*(2:Q)^((n:Q)+2*s)) ((1 / 2:Q)^(-((n:Q)+2*s)))
   have h11:0 ≤ C2 := by
    have h1:0 < rIn - 1 := sub_pos.mpr h49
    have h2:0 ≤ max ((rIn - 1)^(-((n:Q)+2*s))*(2:Q)^((n:Q)+2*s)) ((1 / 2:Q)^(-((n:Q)+2*s))) :=
     le_trans (by positivity) (le_max_right _ _)
    dsimp only [C2]; exact mul_nonneg hB0 h2
   have hdom:Integrable (fun p:W n × W n => green s x p.1*(C2*‖p.2‖^(-((n:Q)+2*s))))
     ((V.restrict (unitBall n)).prod (V.restrict {z:W n | 1 < ‖z‖})) := by
    have h27:IntegrableOn (fun z:W n => C2*‖z‖^(-((n:Q)+2*s))) (ball (0:W n) 1)ᶜ V :=
     (q88 (α := -((n:Q)+2*s)) hn (by linarith) zero_lt_one).const_mul C2
    have h28:IntegrableOn (fun z:W n => C2*‖z‖^(-((n:Q)+2*s))) {z:W n | 1 < ‖z‖} V :=
     h27.congr_set_ae (q95 hn 1)
    exact h19.mul_prod h28
   refine hdom.mono' h43 ?_
   rw [Measure.prod_restrict]
   filter_upwards [ae_restrict_mem ((q54 n).prod (measurableSet_lt measurable_const measurable_norm))] with p hp
   have hy1:‖p.1‖ < 1 := by simpa [unitBall,mem_ball] using hp.1
   have hz1:1 < ‖p.2‖ := hp.2
   have hnz:0 < ‖p.2‖ := lt_trans zero_lt_one hz1
   dsimp only [K]
   by_cases hzr:‖p.2‖ ≤ rIn
   ·
    rw [h38 p.2 hzr,mul_zero,zero_div,norm_zero]
    exact mul_nonneg (q68 hn hs0 x p.1) (mul_nonneg h11 (rp0 hnz.le _))
   ·
    push Not at hzr
    have h56:0 < ‖p.1 - p.2‖ := by have := norm_sub_norm_le p.2 p.1; rw [norm_sub_rev] at this; linarith
    rw [nab,abs_div,abs_mul,aN (q68 hn hs0 x p.1),
     aP (rpp h56 _),mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (q68 hn hs0 x p.1)
    have h42:‖p.1 - p.2‖^(-((n:Q)+2*s)) ≤
      max ((rIn - 1)^(-((n:Q)+2*s))*(2:Q)^((n:Q)+2*s)) ((1 / 2:Q)^(-((n:Q)+2*s))) *
       ‖p.2‖^(-((n:Q)+2*s)) := by
     by_cases hz2:‖p.2‖ ≤ 2
     ·
      have h55:rIn - 1 ≤ ‖p.1 - p.2‖ := by have := norm_sub_norm_le p.2 p.1; rw [norm_sub_rev] at this; linarith
      have h1:‖p.1 - p.2‖^(-((n:Q)+2*s)) ≤ (rIn - 1)^(-((n:Q)+2*s)) :=
       rpnp (sub_pos.mpr h49) h55 (neg_nonpos.mpr (by positivity))
      have h2:(1:Q) ≤ (2:Q)^((n:Q)+2*s)*‖p.2‖^(-((n:Q)+2*s)) := by
       rw [rpn hnz.le,← div_eq_mul_inv,one_le_div (rpp hnz _)]
       exact rpow_le_rpow hnz.le hz2 (by positivity)
      calc
       ‖p.1 - p.2‖^(-((n:Q)+2*s)) ≤ (rIn - 1)^(-((n:Q)+2*s))*1 := by linarith
       _ ≤ (rIn - 1)^(-((n:Q)+2*s))*((2:Q)^((n:Q)+2*s)*‖p.2‖^(-((n:Q)+2*s))) :=
         mul_le_mul_of_nonneg_left h2 (rp0 (sub_pos.mpr h49).le _)
       _ = ((rIn - 1)^(-((n:Q)+2*s))*(2:Q)^((n:Q)+2*s))*‖p.2‖^(-((n:Q)+2*s)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (rp0 hnz.le _)
     ·
      push Not at hz2
      have hrev:‖p.2‖ - ‖p.1‖ ≤ ‖p.1 - p.2‖ := by
       have := norm_sub_norm_le p.2 p.1; rwa [norm_sub_rev] at this
      have h55:(1 / 2:Q)*‖p.2‖ ≤ ‖p.1 - p.2‖ := by linarith
      have h1:‖p.1 - p.2‖^(-((n:Q)+2*s)) ≤ (1 / 2:Q)^(-((n:Q)+2*s))*‖p.2‖^(-((n:Q)+2*s)) := by
       rw [← mul_rpow (by positivity) hnz.le]
       exact rpnp (by positivity) h55 (neg_nonpos.mpr (by positivity))
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (rp0 hnz.le _))
    rw [div_eq_mul_inv,← rpn h56.le]
    calc
     |f2 p.2| * ‖p.1 - p.2‖^(-((n:Q)+2*s))
      ≤ B*(max ((rIn - 1)^(-((n:Q)+2*s))*(2:Q)^((n:Q)+2*s)) ((1 / 2:Q)^(-((n:Q)+2*s))) *
        ‖p.2‖^(-((n:Q)+2*s))) :=
       mul_le_mul (h35 p.2) h42 (rp0 h56.le _) hB0
     _ = C2*‖p.2‖^(-((n:Q)+2*s)) := by dsimp [C2]; ring
  have hfub:(∫ y in unitBall n,green s x y*fractional s f2 y) =
    -(∫ z in {z:W n | 1 < ‖z‖},poisson s x z*f2 z) := by
   have hlhs:(∫ y in unitBall n,green s x y*fractional s f2 y) =
     -(normalization n s*∫ y in unitBall n,∫ z in {z:W n | 1 < ‖z‖},K (y,z)) := by
    rw [← icm,← integral_neg]
    refine sIc (q54 n) fun y hy => ?_
    rw [h40 y hy,mul_neg,← mul_assoc,mul_comm (green s x y) (normalization n s),mul_assoc,← icm]
    congr 2; exact sIc (measurableSet_lt measurable_const measurable_norm) fun z _ => by dsimp [K]; ring
   rw [hlhs,integral_integral_swap h20,← icm,← integral_neg,← integral_neg]
   refine sIc (measurableSet_lt measurable_const measurable_norm) fun z hz => ?_
   have hnd := q72 hn hs0 hs1 hx hz
   unfold normalDerivative at hnd
   have hGz:green s x z = 0 := by
    unfold green; rw [if_neg (fun h => by
     have h1:‖z‖ < 1 := by simpa [unitBall,mem_ball] using h.2.1
     linarith [Set.mem_ofPred.mp hz])]
   have h30:∀ y ∈ unitBall n,(green s x z - green s x y) / ‖z - y‖^((n:Q)+2*s) =
     -(green s x y / ‖y - z‖^((n:Q)+2*s)) := fun y _ => by rw [hGz,zero_sub,neg_div,norm_sub_rev]
   rw [sIc (q54 n) h30,integral_neg,mul_neg] at hnd
   have h47:normalization n s*∫ y in unitBall n,green s x y / ‖y - z‖^((n:Q)+2*s) = poisson s x z := by linarith
   have hcol:∫ y in unitBall n,K (y,z) = f2 z*∫ y in unitBall n,green s x y / ‖y - z‖^((n:Q)+2*s) := by
    rw [← icm]
    exact sIc (q54 n) fun y _ => by dsimp [K]; ring
   rw [hcol,← mul_assoc,mul_comm (normalization n s) (f2 z),mul_assoc,h47]; ring
  linarith
 have h39:∀ y ∈ unitBall n,fractional s f y = fractional s f1 y+fractional s f2 y := fun y hy => by
  have hy1:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hy
  obtain ⟨_,_,h1_all⟩ := q108 hn hs0 hs1 zero_le_one h32 h31
  obtain ⟨_,_,h2_all⟩ := q108 hn hs0 hs1 zero_le_one h36 h35
  have hi1 := (h1_all y (by simpa [mem_closedBall] using hy1.le)).1
  have hi2 := (h2_all y (by simpa [mem_closedBall] using hy1.le)).1
  unfold fractional
  rw [← mul_add,← integral_add hi1 hi2]
  congr 1; exact integral_congr_ae (ae_of_all _ fun w => by dsimp [f1,f2]; ring)
 obtain ⟨C1,_,hC1⟩ := q108 hn hs0 hs1 zero_le_one h32 h31
 obtain ⟨C2,_,hC2⟩ := q108 hn hs0 hs1 zero_le_one h36 h35
 have hfm:∀ (g0:W n -> Q),ContDiff Q ∞ g0 -> (∃ B0,∀ y,|g0 y| ≤ B0) →
   AEStronglyMeasurable (fractional s g0) (V.restrict (unitBall n)) := fun g0 hg0 ⟨B0,hB0'⟩ => by
  obtain ⟨_,_,h_all⟩ := q108 hn hs0 hs1 zero_le_one hg0 hB0'
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun k => by
   unfold q102
   exact ((Measurable.aestronglyMeasurable (f := fun p:W n × W n =>
    (g0 p.1 - (g0 (p.1+p.2)+g0 (p.1 - p.2)) / 2) / ‖p.2‖^((n:Q)+2*s))
    (by have := hg0.continuous; fun_prop)).integral_prod_right').restrict.const_mul _)
   (aem (q54 n) fun y hy =>
    (h_all y (by simp only [unitBall,mem_ball,mem_closedBall,dist_zero_right] at hy ⊢; exact hy.le)).2.2.2)
 have h17:IntegrableOn (fun y:W n => green s x y*fractional s f1 y) (unitBall n) V :=
  (h19.mul_const C1).mono' ((q69 hs0 x).mul (hfm f1 h32 ⟨B,h31⟩))
   (aem (q54 n) fun y hy => by
    rw [nab,abs_mul,aN (q68 hn hs0 x y)]
    exact mul_le_mul_of_nonneg_left
     (hC1 y (by simp only [unitBall,mem_ball,mem_closedBall,dist_zero_right] at hy ⊢; exact hy.le)).2.1
     (q68 hn hs0 x y))
 have h18:IntegrableOn (fun y:W n => green s x y*fractional s f2 y) (unitBall n) V :=
  (h19.mul_const C2).mono' ((q69 hs0 x).mul (hfm f2 h36 ⟨B,h35⟩))
   (aem (q54 n) fun y hy => by
    rw [nab,abs_mul,aN (q68 hn hs0 x y)]
    exact mul_le_mul_of_nonneg_left
     (hC2 y (by simp only [unitBall,mem_ball,mem_closedBall,dist_zero_right] at hy ⊢; exact hy.le)).2.1
     (q68 hn hs0 x y))
 have h24:∀ y ∈ {y:W n | (1:Q) < ‖y‖},0 ≤ poisson s x y := fun y hy => by
  unfold poisson
  have := q5 hn; have := q7 hs0 hs1
  have h1:0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have h2:0 < ‖y‖^2 - 1 := by nlinarith [Set.mem_ofPred.mp hy]
  positivity
 have h22:IntegrableOn (fun y:W n => poisson s x y*f1 y) {y:W n | 1 < ‖y‖} V :=
  (h25.const_mul B).mono' (h25.aestronglyMeasurable.mul h32.continuous.aestronglyMeasurable.restrict)
   (aem (measurableSet_lt measurable_const measurable_norm) fun y hy => by
    rw [nab,abs_mul,aN (h24 y hy),mul_comm B]
    exact mul_le_mul_of_nonneg_left (h31 y) (h24 y hy))
 have h23:IntegrableOn (fun y:W n => poisson s x y*f2 y) {y:W n | 1 < ‖y‖} V :=
  (h25.const_mul B).mono' (h25.aestronglyMeasurable.mul h36.continuous.aestronglyMeasurable.restrict)
   (aem (measurableSet_lt measurable_const measurable_norm) fun y hy => by
    rw [nab,abs_mul,aN (h24 y hy),mul_comm B]
    exact mul_le_mul_of_nonneg_left (h35 y) (h24 y hy))
 have h16:(∫ y in unitBall n,green s x y*fractional s f y) =
   (∫ y in unitBall n,green s x y*fractional s f1 y)+∫ y in unitBall n,green s x y*fractional s f2 y := by
  rw [← integral_add h17 h18]
  exact sIc (q54 n) fun y hy => by rw [h39 y hy,mul_add]
 have h21:(∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f y) =
   (∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f1 y)+∫ y in {y:W n | 1 < ‖y‖},poisson s x y*f2 y := by
  rw [← integral_add h22 h23]
  exact sIc (measurableSet_lt measurable_const measurable_norm) fun y _ => by dsimp [f1,f2]; ring
 linarith [h51,h52,h16,h21]
theorem main_proof:type_of% @OMA.S_mo_496171.main := by
 intro n s hn hs0 hs1 x hx
 refine ⟨?_,?_,?_,?_⟩
 ·
  intro φ hφ hcomp hsupp
  obtain ⟨B,hB⟩:∃ B:Q,∀ y:W n,|φ y| ≤ B := by
   rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
   ·
    refine ⟨0,fun y => ?_⟩
    have hy:y ∉ tsupport φ := by rw [hemp]; simp
    rw [image_eq_zero_of_notMem_tsupport hy,abs_zero]
   ·
    obtain ⟨y0,_,hy0⟩ := hcomp.exists_isMaxOn hne hφ.continuous.abs.continuousOn
    refine ⟨|φ y0|,fun y => ?_⟩
    by_cases hy:y ∈ tsupport φ
    · exact hy0 hy
    · rw [image_eq_zero_of_notMem_tsupport hy,abs_zero]; exact abs_nonneg _
  have h3 := q139 hn hs0 hs1 hx hφ hB
  have h14:∫ y in {y:W n | 1 < ‖y‖},poisson s x y*φ y = 0 :=
   setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
    have hnot:y ∉ tsupport φ := fun h => by
     have:‖y‖ < 1 := by simpa [unitBall,mem_ball] using hsupp h
     linarith [Set.mem_ofPred.mp hy]
    rw [image_eq_zero_of_notMem_tsupport hnot,mul_zero]
  rw [h14,add_zero] at h3
  exact h3.symm
 ·
  intro y hy
  exact q72 hn hs0 hs1 hx hy
 ·
  intro f hf ⟨B,hB⟩
  exact q139 hn hs0 hs1 hx hf hB
 ·
  dsimp only
  have h13:∀ y:W n,fractional s (fun _:W n => (1:Q)) y = 0 := fun y => by
   unfold fractional; simp
  have hnd1:∀ y:W n,normalDerivative s (fun _:W n => (1:Q)) y = 0 := fun y => by
   unfold normalDerivative; simp
  have hlhs:(∫ y in unitBall n,green s x y*fractional s (fun _:W n => (1:Q)) y) - 1 = -1 := by
   simp [h13]
  have h11:∫ y in {y:W n | 1 < ‖y‖},poisson s x y = 1 := by
   have h3 := q139 hn hs0 hs1 hx (f := fun _:W n => (1:Q)) contDiff_const (B := 1) (fun _ => by norm_num)
   simp only [h13,mul_zero,integral_zero,zero_add,mul_one] at h3
   exact h3.symm
  have hrhs:(∫ y in (unitBall n)ᶜ,
    green s x y*normalDerivative s (fun _:W n => (1:Q)) y -
     1*normalDerivative s (green s x) y) = 1 := by
   have hset := setIntegral_congr_set
    (f := fun y:W n => green s x y*normalDerivative s (fun _:W n => (1:Q)) y -
     1*normalDerivative s (green s x) y) (q95 hn 1)
   rw [show (∫ y in (unitBall n)ᶜ,green s x y*normalDerivative s (fun _:W n => (1:Q)) y -
      1*normalDerivative s (green s x) y) =
     ∫ y in {y:W n | 1 < ‖y‖},green s x y*normalDerivative s (fun _:W n => (1:Q)) y -
      1*normalDerivative s (green s x) y from hset.symm]
   have h12:∀ y ∈ {y:W n | (1:Q) < ‖y‖},
     green s x y*normalDerivative s (fun _:W n => (1:Q)) y -
      1*normalDerivative s (green s x) y = poisson s x y := fun y hy => by
    rw [hnd1 y,mul_zero,zero_sub,one_mul,q72 hn hs0 hs1 hx hy,neg_neg]
   rw [sIc (measurableSet_lt measurable_const measurable_norm) h12,h11]
  rw [hlhs,hrhs]; norm_num
end
end MO496171
theorem OMA.solution : type_of% @OMA.S_mo_496171.main := by
  exact MO496171.main_proof
