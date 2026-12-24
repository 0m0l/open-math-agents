import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Stationary phase and the signed divisor pole for the mixed cubic moment

The sharp gamma rotation is replaced by its leading phase with a checked
lower-order error. The three inputs concern stationary phase, the additive
divisor remainder, and the leading coefficient of the signed pole density.
-/
-- Credit: @zainhash

section

/- A trapezoidal rule with an integrated second derivative remainder,
specialized to the logarithm on horizontal lines in the right half-plane. -/

namespace MixedCubicStirlingQuadrature

open Complex MeasureTheory Set
open scoped Interval

private theorem unit_trapezoid {f d e : ℝ → ℂ} {a x : ℝ} (hax : a ≤ x)
    (hf : ∀ t ≥ a, HasDerivAt f (d t) t)
    (hd : ∀ t ≥ a, HasDerivAt d (e t) t) (he : Continuous e) :
    ‖(f x+f (x+1))/2-(∫ t in x..(x+1), f t)‖ ≤
      (1/2:ℝ)*(∫ t in x..(x+1), ‖e t‖) := by
  let w (t : ℝ) := t-x-1/2
  have hxx : x ≤ x+1 := by linarith
  have hdcont : ContinuousOn d (Ici a) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f (Ici a) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hsub : [[x,x+1]] ⊆ Ici a := by
    rw [uIcc_of_le hxx]
    exact fun t ht => hax.trans ht.1
  have hdi := (hdcont.mono hsub).intervalIntegrable (μ := volume)
  have hfi := (hfcont.mono hsub).intervalIntegrable (μ := volume)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    hw.continuousOn (hfcont.mono hsub)
    (fun t _ => ((hasDerivAt_id t).sub_const x).sub_const (1/2))
    (fun t ht => hf t (hax.trans (by
      rw [min_eq_left hxx] at ht
      exact ht.1.le)))
    (intervalIntegrable_const (c := (1:ℝ))) hdi
  have hform : (∫ t in x..(x+1), w t • d t) =
      (f x+f (x+1))/2-(∫ t in x..(x+1), f t) := by
    rw [show w (x+1)=1/2 by dsimp [w]; ring, show w x= -(1/2) by dsimp [w]; ring] at hparts
    simp only [one_smul,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] at hparts
    simp only [Complex.real_smul]
    rw [hparts]
    ring
  have hwzero : (∫ t in x..(x+1), w t)=0 := by
    have prim (t : ℝ) : HasDerivAt (fun s => (w s)^2/2) (w t) t := by
      have h : HasDerivAt w 1 t := ((hasDerivAt_id t).sub_const x).sub_const (1/2)
      simpa using (h.fun_pow 2).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => prim t)
      (hw.intervalIntegrable _ _)]
    dsimp [w]
    ring
  have hcancel : (∫ t in x..(x+1), w t • (d t-d x)) =
      ∫ t in x..(x+1), w t • d t := by
    simp_rw [smul_sub]
    have hwdi : IntervalIntegrable (fun t => w t • d t) volume x (x+1) :=
      hdi.continuousOn_smul hw.continuousOn
    have hwdx : IntervalIntegrable (fun t => w t • d x) volume x (x+1) :=
      (hw.smul (continuous_const (y := d x))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hwdi hwdx]
    rw [intervalIntegral.integral_smul_const,hwzero,zero_smul,sub_zero]
  rw [← hform,← hcancel]
  apply (intervalIntegral.norm_integral_le_integral_norm hxx).trans
  have hc : IntervalIntegrable (fun t => w t • (d t-d x)) volume x (x+1) :=
    (hdi.sub intervalIntegrable_const).continuousOn_smul hw.continuousOn
  have hei := he.norm.intervalIntegrable (μ := volume) x (x+1)
  have hbound (t : ℝ) (ht : t ∈ Icc x (x+1)) :
      ‖w t • (d t-d x)‖ ≤ (1/2:ℝ)*(∫ s in x..(x+1), ‖e s‖) := by
    have hw₁ : ‖w t‖ ≤ 1/2 := by
      rw [Real.norm_eq_abs,abs_le]
      dsimp [w]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (hax.trans (by rw [uIcc_of_le ht.1] at hs; exact hs.1)))
      (he.intervalIntegrable (μ := volume) x t)
    have hn : ‖d t-d x‖ ≤ ∫ s in x..(x+1), ‖e s‖ := by
      rw [← hft]
      exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (.of_forall fun s => norm_nonneg _) hei)
    rw [norm_smul]
    exact mul_le_mul hw₁ hn (norm_nonneg _) (by norm_num)
  have h := intervalIntegral.integral_mono_on hxx hc.norm intervalIntegrable_const hbound
  simpa [intervalIntegral.integral_const] using h

/- The half-weighted endpoints remove the first derivative error. -/
theorem trapezoid {f d e : ℝ → ℂ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (d t) t)
    (hd : ∀ t ≥ a, HasDerivAt d (e t) t) (he : Continuous e) (n : ℕ) :
    ‖(∑ k ∈ Finset.range (n+1), f (a+k))-(f a+f (a+n))/2-
      (∫ t in a..(a+n), f t)‖ ≤ (1/2:ℝ)*(∫ t in a..(a+n), ‖e t‖) := by
  have hfcont : ContinuousOn f (Ici a) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hfint {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable f volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply hfcont.mono
    rw [uIcc_of_le hxy]
    exact fun t ht => hx.trans ht.1
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : a ≤ a+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hxy : a+n ≤ (a+n)+1 := by linarith
    have hstep := unit_trapezoid hx hf hd he
    rw [Nat.cast_succ,← add_assoc,Finset.sum_range_succ,Nat.cast_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfint le_rfl hx) (hfint hx hxy),
      ← intervalIntegral.integral_add_adjacent_intervals (he.norm.intervalIntegrable _ _)
        (he.norm.intervalIntegrable _ _),mul_add]
    apply (norm_add_le _ _).trans (add_le_add ih hstep) |>.trans_eq'
    congr 1
    ring

private theorem line_nonzero {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    (x:ℂ)+I*b ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp at he
  exact hb he

private theorem affine_deriv (b x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)+I*b) 1 x :=
  (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (I*b) |>.congr_deriv rfl

private theorem lineLog_deriv_on :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  let lineInv (b x : ℝ) : ℂ :=
    ((x:ℂ)+Complex.I*b)⁻¹
  ∀ {x b : ℝ} (hs : (x:ℂ)+I*b ∈ Complex.slitPlane),
  HasDerivAt (lineLog b) (lineInv b x) x := by
  intro lineLog lineInv x b hs
  have hd := (Complex.hasDerivAt_log hs).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).add_const (I*b))
  simpa [lineLog,lineInv] using! hd.comp_ofReal

theorem lineLog_deriv {x b : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Complex.log ((t:ℂ)+I*b)) (((x:ℂ)+I*b)⁻¹) x := by
  exact lineLog_deriv_on (Or.inl (by simpa using hx))

theorem lineLog_deriv_im {x b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => Complex.log ((t:ℂ)+I*b)) (((x:ℂ)+I*b)⁻¹) x := by
  exact lineLog_deriv_on (Or.inr (by simpa using hb))

theorem lineInv_deriv :
  let lineInv (b x : ℝ) : ℂ :=
    ((x:ℂ)+Complex.I*b)⁻¹
  let lineInvDeriv (b x : ℝ) : ℂ :=
    -(((x:ℂ)+Complex.I*b)^2)⁻¹
  ∀ {x b : ℝ} (hb : b ≠ 0),
  HasDerivAt (lineInv b) (lineInvDeriv b x) x := by
  intro lineInv lineInvDeriv x b hb
  have hd := (affine_deriv b x).inv (line_nonzero hb x)
  simpa [lineInv,lineInvDeriv,div_eq_mul_inv] using! hd

theorem primitiveLog_deriv :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  let lineInv (b x : ℝ) : ℂ :=
    ((x:ℂ)+Complex.I*b)⁻¹
  ∀ {x b : ℝ} (hx : 0 < x),
  HasDerivAt (fun t : ℝ => ((t:ℂ)+I*b)*lineLog b t-((t:ℂ)+I*b)) (lineLog b x) x := by
  intro lineLog lineInv x b hx
  have h := ((affine_deriv b x).fun_mul (lineLog_deriv (b := b) hx)).sub (affine_deriv b x)
  have hz : (x:ℂ)+I*b ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    exact hx.ne' he
  simpa [lineInv,hz,Pi.sub_def] using! h

theorem log_trapezoid :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  let lineInvDeriv (b x : ℝ) : ℂ :=
    -(((x:ℂ)+Complex.I*b)^2)⁻¹
  ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ),
  ‖(∑ k ∈ Finset.range (n+1), lineLog b (a+k))-
    (lineLog b a+lineLog b (a+n))/2-(∫ t in a..(a+n), lineLog b t)‖ ≤
    Real.pi/(4*b) := by
  intro lineLog lineInvDeriv a b ha hb n
  have hcont : Continuous (lineInvDeriv b) := by
    unfold lineInvDeriv
    exact (((Complex.continuous_ofReal.add continuous_const).pow 2).inv₀
      (fun x => pow_ne_zero _ (line_nonzero hb.ne' x))).neg
  have h := trapezoid (f := lineLog b) (e := lineInvDeriv b)
    (fun _ h => lineLog_deriv (ha.trans_le h))
    (fun _ _ => lineInv_deriv hb.ne') hcont n
  refine h.trans ?_
  have hn (x : ℝ) : ‖lineInvDeriv b x‖ = (x^2+b^2)⁻¹ := by
    unfold lineInvDeriv
    rw [norm_neg,norm_inv,norm_pow,Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
  simp_rw [hn]
  simp_rw [add_comm (_^2) (b^2)]
  rw [integral_inv_sq_add_sq hb.ne']
  have h1 : 0 < a/b := div_pos ha hb
  have h₀ : 0 ≤ Real.arctan (a/b) := Real.arctan_nonneg.mpr h1.le
  have h₂ := Real.arctan_lt_pi_div_two ((a+n)/b)
  rw [le_div_iff₀ (by positivity)]
  field_simp [hb.ne']
  linarith

end MixedCubicStirlingQuadrature

end

section

namespace MixedCubicGeometry

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/- A positive saddle below the activation point if the conjugated index is larger
than one of the other two indices. The two equality cases are retained. -/
theorem saddle_ge_activation {a b c : R} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    max a (max b c) ≤ a*b/c ↔ c ≤ min a b := by
  rw [le_div_iff₀ hc, le_min_iff]
  constructor
  · intro h
    have h₁ := (mul_le_mul_of_nonneg_right (le_max_left a (max b c)) hc.le).trans h
    have h₂ := (mul_le_mul_of_nonneg_right
      ((le_max_left b c).trans (le_max_right a (max b c))) hc.le).trans h
    exact ⟨(mul_le_mul_iff_right₀ hb).mp (by simpa only [mul_comm a b] using h₂),
      (mul_le_mul_iff_right₀ ha).mp h₁⟩
  · rintro ⟨hca,hcb⟩
    rcases le_total a b with h | h
    · rw [max_eq_left hcb, max_eq_right h]
      calc
        b*c ≤ b*a := mul_le_mul_of_nonneg_left hca hb.le
        _ = a*b := mul_comm ..
    · rw [max_eq_left hcb, max_eq_left h]
      exact mul_le_mul_of_nonneg_left hcb ha.le


/- The upper exterior condition already forces the conjugated index to be the
smallest. Thus there is no subtraction of an overlapping region. -/



end MixedCubicGeometry

end

section

namespace MixedCubicTimeIntegral

open Complex MeasureTheory Real Set
open scoped ComplexConjugate Interval

noncomputable section

theorem term_continuous :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  ∀ (x : (ℕ × ℕ × ℕ)),
  Continuous (term x) := by
  intro line rotation coef term x
  have hs : Continuous line := by unfold line; fun_prop
  have hγ₀ (t : ℝ) : Gammaℝ (line t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num [line])
  have hγ : Continuous (fun t => Gammaℝ (line t)) := by
    have hi := differentiable_Gammaℝ_inv.continuous.comp hs
    have h := hi.inv₀ (fun t => inv_ne_zero (hγ₀ t))
    change Continuous (fun t => ((Gammaℝ (line t))⁻¹)⁻¹) at h
    simpa only [inv_inv] using h
  have hcoef (i : ℕ) : Continuous (coef i) := by
    unfold coef
    exact continuous_const.mul (hs.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero i)))
  have hr : Continuous rotation :=
    hγ.div (continuous_conj.comp hγ) (fun t => by simpa using hγ₀ t)
  unfold term
  exact Complex.continuous_re.comp (((hr.mul (hcoef _)).mul (hcoef _)).mul
    (continuous_conj.comp (hcoef _)))

theorem entry_le_iff_mem :
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  ∀ {x : (ℕ × ℕ × ℕ)} {t : ℝ} (ht : 0 ≤ t),
  entry x ≤ t ↔ x ∈ box (cutoff t) := by
  intro cutoff box entry x t ht
  have hπ : 0 < 2*π := by positivity
  simp only [entry, cutoff, box, Finset.mem_product, Finset.mem_range]
  rw [← le_div_iff₀ hπ, ← Nat.le_floor_iff (div_nonneg ht hπ.le), Nat.succ_le_iff,
    max_lt_iff, max_lt_iff]

private theorem projected_as_box_sum :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  ∀ (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] {t U : ℝ}
    (ht : t ≤ U),
  (∑ x ∈ (box (cutoff U)).filter P, (Ici (entry x)).indicator (term x) t) = projected P t := by
  intro line rotation coef cutoff box entry term projected P localInstance1 t U ht
  let S := (box (cutoff U)).filter P
  let g (x : (ℕ × ℕ × ℕ)) := (Ici (entry x)).indicator (term x)
  unfold projected
  have hmono : (box (cutoff t)).filter P ⊆ S := by
    intro x hx
    simp only [Finset.mem_filter, S, box, Finset.mem_product, Finset.mem_range] at *
    have hcut : cutoff t ≤ cutoff U :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht (by positivity))
    exact ⟨⟨hx.1.1.trans_le hcut, hx.1.2.1.trans_le hcut, hx.1.2.2.trans_le hcut⟩, hx.2⟩
  by_cases ht₀ : 0 ≤ t
  · calc
      _ = ∑ x ∈ (box (cutoff t)).filter P, g x t := by
        symm
        apply Finset.sum_subset hmono
        intro x hx hn
        apply Set.indicator_of_notMem
        intro he
        exact hn (Finset.mem_filter.mpr ⟨(entry_le_iff_mem ht₀).mp he,
          (Finset.mem_filter.mp hx).2⟩)
      _ = _ := Finset.sum_congr rfl (fun x hx =>
        Set.indicator_of_mem ((entry_le_iff_mem ht₀).mpr (Finset.mem_filter.mp hx).1) _)
  · have hz : cutoff t = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (not_le.mp ht₀).le (by positivity))
    simp only [hz, box, Finset.range_zero, Finset.empty_product, Finset.filter_empty,
      Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro x hx
    apply Set.indicator_of_notMem
    intro hh
    have hh' : entry x ≤ t := hh
    have he : 0 ≤ entry x := by unfold entry; positivity
    exact ht₀ (he.trans hh')

theorem projected_integrable :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  ∀ (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (A B : ℝ),
  IntervalIntegrable (projected P) volume A B := by
  intro line rotation coef cutoff box entry term projected P localInstance1 A B
  let S := (box (cutoff (max A B))).filter P
  let g (x : (ℕ × ℕ × ℕ)) := (Ici (entry x)).indicator (term x)
  have hg (x : (ℕ × ℕ × ℕ)) : IntervalIntegrable (g x) volume A B := by
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp ((term_continuous x).intervalIntegrable A B))).indicator
      measurableSet_Ici
  apply (IntervalIntegrable.sum S (fun x _ => hg x)).congr
  intro t ht
  rw [Finset.sum_apply]
  exact projected_as_box_sum P ht.2

/- The sharp activation condition is exactly the interval restriction in
each original summand, including when the height is an integer multiple of 2π. -/
theorem exchange_cutoff :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ := ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  ∀ (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] {T : ℝ} (hT : 0 ≤ T),
  (∑ x ∈ (box (cutoff T)).filter P, contribution T x) =
      ∫ t in (0:ℝ)..T, projected P t := by
  intro line rotation coef cutoff box entry term contribution projected P localInstance1 T hT
  let S := (box (cutoff T)).filter P
  let g (x : (ℕ × ℕ × ℕ)) := (Ici (entry x)).indicator (term x)
  have hg (x : (ℕ × ℕ × ℕ)) : IntervalIntegrable (g x) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((term_continuous x).intervalIntegrable 0 T)).indicator measurableSet_Ici
  have heq (x : (ℕ × ℕ × ℕ)) : contribution T x = ∫ t in (0:ℝ)..T, g x t := by
    rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_indicator measurableSet_Ici]
    unfold contribution
    rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_comm]
  simp_rw [heq]
  rw [← intervalIntegral.integral_finsetSum (fun x _ => hg x)]
  apply intervalIntegral.integral_congr_Ioo_of_le hT
  intro t ht
  exact projected_as_box_sum P ht.2.le

end

end MixedCubicTimeIntegral

end

section

/- Stirling's phase for the real gamma quotient, proved with the Euler
limit for Gamma. The real constant in Stirling's formula cancels. -/

namespace MixedCubicStirlingPhase

open Complex Set Filter MeasureTheory Finset
open scoped Interval ComplexConjugate Topology
open MixedCubicStirlingQuadrature

noncomputable section

theorem unitPhase_diff :
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  ∀ (x y : ℝ),
  ‖unitPhase x-unitPhase y‖ ≤ |x-y| := by
  intro unitPhase x y
  have h : unitPhase x-unitPhase y = unitPhase y*(unitPhase (x-y)-1) := by
    unfold unitPhase
    rw [mul_sub,← Complex.exp_add,mul_one]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,show ‖unitPhase y‖=1 by unfold unitPhase; simp [Complex.norm_exp],one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)

private theorem farCorrection_tendsto :
  let farCorrection (z : ℂ) (n : ℕ) : ℂ :=
    z-(z+n+1/2)*Complex.log (1+z/(n:ℂ))
  ∀ (z : ℂ),
  Tendsto (farCorrection z) atTop (𝓝 0) := by
  intro farCorrection z
  let g (x : ℝ) := z/(x:ℂ)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,← Complex.ofReal_inv,div_eq_mul_inv,mul_zero,Complex.ofReal_zero] using
      tendsto_inv_atTop_zero.ofReal.const_mul z
  have hx : Tendsto (fun x : ℝ => (x:ℂ)*g x) atTop (𝓝 z) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    dsimp [g]
    field_simp [show (x:ℂ)≠0 by exact_mod_cast (show x≠0 by linarith)]
  have hh := Complex.tendsto_mul_log_one_add_of_tendsto hx
  have hg₁ : Tendsto (fun x : ℝ => Complex.log (1+g x)) atTop (𝓝 0) := by
    have h₀ : (1:ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h₁ : Tendsto (fun x : ℝ => 1+g x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℂ))).add hg
    simpa [Function.comp_def] using! ((Complex.hasDerivAt_log h₀).continuousAt.tendsto.comp h₁)
  have hf : Tendsto (fun x : ℝ => (z+(x:ℂ)+1/2)*Complex.log (1+g x)) atTop (𝓝 z) := by
    apply (show Tendsto (fun x : ℝ =>
      (x:ℂ)*Complex.log (1+g x)+(z+1/2)*Complex.log (1+g x)) atTop (𝓝 z) by
        simpa only [mul_zero,add_zero] using hh.add (hg₁.const_mul (z+1/2))).congr
    intro x
    ring
  have hcomp := ((tendsto_const_nhds (x := z)).sub hf).comp
    (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def,Complex.ofReal_natCast,sub_self,farCorrection,g] using! hcomp

private theorem logEuler_im_bound :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  let logEuler (z : ℂ) (n : ℕ) : ℂ :=
    z * (Real.log (n:ℝ):ℂ)-∑ k ∈ range (n+1), Complex.log (z+k)
  let stirlingLog (z : ℂ) : ℂ := (z-1/2)*Complex.log z-z
  let farCorrection (z : ℂ) (n : ℕ) : ℂ :=
    z-(z+n+1/2)*Complex.log (1+z/(n:ℂ))
  ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hn : 0 < n),
  let z : ℂ := (a:ℂ)+I*b
  |(logEuler z n).im-(stirlingLog z).im| ≤
    Real.pi/(4*b)+|(farCorrection z n).im| := by
  intro lineLog logEuler stirlingLog farCorrection a b ha hb n hn
  dsimp only
  let z : ℂ := (a:ℂ)+I*b
  let A (x : ℝ) : ℂ := ((x:ℂ)+I*b)*lineLog b x-((x:ℂ)+I*b)
  have hcont : ContinuousOn (lineLog b) (Ici a) := fun x hx =>
    (lineLog_deriv (b := b) (ha.trans_le hx)).continuousAt.continuousWithinAt
  have hh : ∀ x ∈ [[a,a+n]], a ≤ x := by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg n))]
    exact fun x hx => hx.1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => primitiveLog_deriv (b := b) (ha.trans_le (hh x hx)))
    ((hcont.mono hh).intervalIntegrable (μ := volume))
  change (∫ t in a..a+n, lineLog b t) = A (a+n)-A a at hi
  have hq := log_trapezoid ha hb n
  rw [hi] at hq
  let R := (∑ k ∈ range (n+1), lineLog b (a+k))-
    (lineLog b a+lineLog b (a+n))/2-(A (a+n)-A a)
  change ‖R‖ ≤ _ at hq
  have hz (x : ℝ) : (x:ℂ)+I*b ≠ 0 := by
    intro h
    exact hb.ne' (by simpa using congrArg Complex.im h)
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hE : Complex.log (z+n) = (Real.log (n:ℝ):ℂ)+Complex.log (1+z/(n:ℂ)) := by
    have hfac : z+(n:ℂ) = (n:ℂ)*(1+z/(n:ℂ)) := by field_simp [hnC] <;> ring
    have hne : 1+z/(n:ℂ) ≠ 0 := by
      intro he
      have hzero : z+(n:ℂ) = 0 := by rw [hfac,he,mul_zero]
      exact hz (a+n) (by simpa [z] using (show (a:ℂ)+(n:ℂ)+I*b=0 by linear_combination hzero))
    rw [hfac]
    exact Complex.log_ofReal_mul hnR hne
  have hlog (k : ℕ) : lineLog b (a+k) = Complex.log (z+k) := by
    unfold lineLog z
    push_cast
    congr 1
    ring
  have h₀ : lineLog b a = Complex.log z := rfl
  have hbalance : logEuler z n-stirlingLog z =
      farCorrection z n - (n+1/2)*(Real.log (n:ℝ):ℂ)+n - R := by
    unfold logEuler stirlingLog farCorrection R A
    simp only [hlog,h₀,Complex.ofReal_add,Complex.ofReal_natCast]
    rw [hE]
    ring
  have hr : ((n:ℂ)+1/2)*(Real.log (n:ℝ):ℂ) =
      (((n:ℝ)+1/2)*Real.log (n:ℝ):ℝ) := by push_cast <;> rfl
  rw [hr] at hbalance
  have hreal := congrArg Complex.im hbalance
  simp only [sub_im,add_im,natCast_im,ofReal_im,sub_zero,add_zero] at hreal
  change |(logEuler z n).im-(stirlingLog z).im| ≤ _
  rw [show (logEuler z n).im-(stirlingLog z).im = (farCorrection z n).im-R.im by
    linarith only [hreal] ]
  exact (abs_sub _ _).trans (by linarith [Complex.abs_im_le_norm R])

private theorem gammaSeq_phase :
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let logEuler (z : ℂ) (n : ℕ) : ℂ :=
    z * (Real.log (n:ℝ):ℂ)-∑ k ∈ range (n+1), Complex.log (z+k)
  ∀ {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 0 < n),
  GammaSeq z n / conj (GammaSeq z n) = unitPhase (2*(logEuler z n).im) := by
  intro unitPhase logEuler z hz n hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfac : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hprod : (∏ k ∈ range (n+1), (z+k)) =
      Complex.exp (∑ k ∈ range (n+1), Complex.log (z+k)) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    rw [Complex.exp_log]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hform : GammaSeq z n = (n.factorial:ℂ)*Complex.exp (logEuler z n) := by
    unfold GammaSeq logEuler
    rw [hprod,cpow_def_of_ne_zero hnC,← Complex.natCast_log, mul_comm (Complex.exp _),
      mul_div_assoc,← Complex.exp_sub,mul_comm (↑(Real.log (n:ℝ))) z]
  have he : logEuler z n - conj (logEuler z n) = I*(2*(logEuler z n).im:ℝ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hform,map_mul,conj_natCast,← Complex.exp_conj,mul_div_mul_left _ _ hfac,
    ← Complex.exp_sub,he]

theorem gamma_stirling_phase :
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let logEuler (z : ℂ) (n : ℕ) : ℂ :=
    z * (Real.log (n:ℝ):ℂ)-∑ k ∈ range (n+1), Complex.log (z+k)
  let stirlingLog (z : ℂ) : ℂ := (z-1/2)*Complex.log z-z
  let farCorrection (z : ℂ) (n : ℕ) : ℂ :=
    z-(z+n+1/2)*Complex.log (1+z/(n:ℂ))
  ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
  let z : ℂ := (a:ℂ)+I*b
  ‖Gamma z/conj (Gamma z)-unitPhase (2*(stirlingLog z).im)‖ ≤ Real.pi/(2*b) := by
  intro unitPhase logEuler stirlingLog farCorrection a b ha hb
  have rewrite_gammaSeq_phase : ∀ {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 0 < n), GammaSeq z n / conj (GammaSeq z n) = unitPhase (2*(logEuler z n).im) := MixedCubicStirlingPhase.gammaSeq_phase
  dsimp only
  let z : ℂ := (a:ℂ)+I*b
  have hz : 0 < z.re := by simpa [z] using ha
  have hγ := Gamma_ne_zero_of_re_pos hz
  have hc : Tendsto (fun n => GammaSeq z n / conj (GammaSeq z n)) atTop
      (𝓝 (Gamma z/conj (Gamma z))) :=
    (GammaSeq_tendsto_Gamma z).div
      ((continuous_conj.tendsto _).comp (GammaSeq_tendsto_Gamma z))
      (by simpa using hγ)
  have hL := (hc.sub_const (unitPhase (2*(stirlingLog z).im))).norm
  have hF := (Complex.continuous_im.tendsto _).comp (farCorrection_tendsto z)
  have hR : Tendsto (fun n => Real.pi/(2*b)+2*|(farCorrection z n).im|)
      atTop (𝓝 (Real.pi/(2*b))) := by
    have hR₀ := (hF.abs.const_mul 2).const_add (Real.pi/(2*b))
    rw [Complex.zero_im,abs_zero,mul_zero,add_zero] at hR₀
    exact hR₀
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp := logEuler_im_bound ha hb n (by omega)
  change |(logEuler z n).im-(stirlingLog z).im| ≤ _ at hp
  rw [rewrite_gammaSeq_phase hz (by omega : 0<n)]
  refine (unitPhase_diff _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  have hhalf : 2*(Real.pi/(4*b))=Real.pi/(2*b) := by ring
  linarith only [hp,hhalf]

end
end MixedCubicStirlingPhase

end

section

/- The phase of the exact real gamma rotation, with an explicit
inverse-height error. -/

namespace MixedCubicRotationAsymptotic

open Complex MeasureTheory Set
open scoped Interval ComplexConjugate
open MixedCubicStirlingPhase MixedCubicStirlingQuadrature MixedCubicTimeIntegral

noncomputable section

private theorem shift_log_norm :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  let lineInv (b x : ℝ) : ℂ :=
    ((x:ℂ)+Complex.I*b)⁻¹
  ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b),
  ‖lineLog b a-lineLog b 0‖ ≤ a/b := by
  intro lineLog lineInv a b ha hb
  have hcont : Continuous (lineInv b) :=
    (continuous_iff_continuousAt.mpr (fun t => (lineInv_deriv (x := t) hb.ne').continuousAt))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => lineLog_deriv_im (x := t) hb.ne')
    (hcont.intervalIntegrable (μ := volume) 0 a)
  rw [← hi]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans ?_
  have hnorm (t : ℝ) : ‖lineInv b t‖ ≤ b⁻¹ := by
    try simp only [lineInv]; rw [norm_inv]
    apply inv_anti₀ hb
    simpa using Complex.im_le_norm ((t:ℂ)+I*b)
  have h := intervalIntegral.integral_mono_on ha (hcont.norm.intervalIntegrable (μ := volume) _ _)
    intervalIntegrable_const (fun t _ => hnorm t)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  change (∫ t in (0:ℝ)..a, ‖lineInv b t‖) ≤ a/b
  simpa only [div_eq_mul_inv] using h

private theorem shift_arg :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b),
  |((lineLog b a).im-Real.pi/2)| ≤ a/b := by
  intro lineLog a b ha hb
  have h₀ : (lineLog b 0).im = Real.pi/2 := by
    simp only [lineLog,ofReal_zero,zero_add,Complex.log_im]
    exact Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp,by simpa using hb⟩
  rw [← h₀,← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (shift_log_norm ha hb)

private theorem shift_log_abs :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  ∀ {a b : ℝ} (hb : 0 < b),
  |(lineLog b a).re-Real.log b| ≤ a^2/(2*b^2) := by
  intro lineLog a b hb
  let z : ℂ := (a:ℂ)+I*b
  have hn : ‖z‖^2 = a^2+b^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z,pow_two]
  have ht : 0 < 1+a^2/b^2 := by positivity
  have he : (lineLog b a).re-Real.log b = Real.log (1+a^2/b^2)/2 := by
    try simp only [lineLog]; rw [Complex.log_re]
    change Real.log ‖z‖-Real.log b = _
    have hf : 1+a^2/b^2 = ‖z‖^2/(b^2) := by rw [hn]; field_simp [hb.ne']; ring
    rw [hf,Real.log_div (by
      have hnpos : 0 < ‖z‖ := by
        have := Complex.im_le_norm z
        simp [z] at this
        linarith
      positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
    ring
  rw [he,abs_of_nonneg (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num))]
  have h := Real.log_le_sub_one_of_pos ht
  calc
    _ ≤ ((1+a^2/b^2)-1)/2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

private theorem quarter_phase :
  let lineLog (b x : ℝ) : ℂ :=
    Complex.log ((x:ℂ)+Complex.I*b)
  let stirlingLog (z : ℂ) : ℂ := (z-1/2)*Complex.log z-z
  ∀ {b : ℝ} (hb : 0 < b),
  let z : ℂ := (1/4:ℝ)+I*b
  |2*(stirlingLog z).im-(2*b*Real.log b-2*b-Real.pi/4)| ≤ 3/(16*b) := by
  intro lineLog stirlingLog b hb
  dsimp only
  let z : ℂ := (1/4:ℝ)+I*b
  have h₁ := shift_arg (a := (1/4:ℝ)) (by norm_num) hb
  have h₂ := shift_log_abs (a := (1/4:ℝ)) hb
  have hf : 2*(stirlingLog z).im-(2*b*Real.log b-2*b-Real.pi/4) =
      (-(1/2):ℝ)*((lineLog b (1/4)).im-Real.pi/2)+
        2*b*((lineLog b (1/4)).re-Real.log b) := by
    simp [stirlingLog,z,lineLog,Complex.mul_im,Complex.sub_im,Complex.sub_re]
    ring
  change |2*(stirlingLog z).im-(2*b*Real.log b-2*b-Real.pi/4)| ≤ _
  rw [hf]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonpos (by norm_num : (-(1/2):ℝ) ≤ 0),
    abs_of_pos (show 0<2*b by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq ?_
  field_simp [hb.ne']
  ring

private theorem rotation_factor :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  ∀ (t : ℝ),
  rotation t =
    unitPhase (-t*Real.log Real.pi)*
      (Gamma ((1/4:ℝ)+I*(t/2:ℝ))/conj (Gamma ((1/4:ℝ)+I*(t/2:ℝ)))) := by
  intro line rotation unitPhase t
  let s := line t
  have hs : s/2 = (1/4:ℝ)+I*(t/2:ℝ) := by
    unfold s line
    push_cast
    ring
  have he (w : ℂ) :
      (((Real.pi:ℂ)^w)/conj ((Real.pi:ℂ)^w)) =
        Complex.exp (I*(2*w.im*Real.log Real.pi:ℝ)) := by
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [cpow_def_of_ne_zero hp,← Complex.exp_conj,← Complex.exp_sub,
      ← Complex.ofReal_log Real.pi_pos.le]
    congr 1
    push_cast
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re] <;> ring
  change Gammaℝ s / conj (Gammaℝ s) = _
  rw [Gammaℝ_def,map_mul,mul_div_mul_comm,he]
  have hsi : (-s/2).im = -t/2 := by
    unfold s line
    rw [show (-((1/2:ℂ)+I*t)/2) = -((1/4:ℂ)+I*(t/2:ℝ)) by push_cast; ring]
    simp <;> ring
  rw [hsi]; rw [hs]; try simp only [unitPhase]
  congr 3
  ring

/- The leading stationary phase is valid uniformly on every positive
height. The constant is deliberately rounded up to 5. -/
theorem rotation_error :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let stirlingLog (z : ℂ) : ℂ := (z-1/2)*Complex.log z-z
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  ∀ {t : ℝ} (ht : 0 < t),
  ‖rotation t-leading t‖ ≤ 5/t := by
  intro line rotation unitPhase stirlingLog leading t ht
  have rewrite_rotation_factor : ∀ (t : ℝ), rotation t =
      unitPhase (-t*Real.log Real.pi)*
        (Gamma ((1/4:ℝ)+I*(t/2:ℝ))/conj (Gamma ((1/4:ℝ)+I*(t/2:ℝ)))) := MixedCubicRotationAsymptotic.rotation_factor
  let b := t/2
  let z : ℂ := (1/4:ℝ)+I*b
  have hb : 0 < b := by positivity
  have h₁ := gamma_stirling_phase (a := (1/4:ℝ)) (by norm_num) hb
  have h₂ := quarter_phase hb
  have htri := dist_triangle (Gamma z/conj (Gamma z))
    (unitPhase (2*(stirlingLog z).im)) (unitPhase (2*b*Real.log b-2*b-Real.pi/4))
  simp only [dist_eq_norm] at htri
  have hh := htri.trans (add_le_add h₁ ((unitPhase_diff _ _).trans h₂))
  have he : unitPhase (-t*Real.log Real.pi)*unitPhase (2*b*Real.log b-2*b-Real.pi/4) =
      leading t := by
    unfold leading unitPhase
    rw [← Complex.exp_add,
      show t/(2*Real.pi)=b/Real.pi by dsimp [b]; ring,
      Real.log_div hb.ne' Real.pi_ne_zero]
    rw [show 2*b=t by dsimp [b]; ring]
    congr 1
    push_cast
    ring
  rw [rewrite_rotation_factor,← he,← mul_sub,norm_mul]
  have hn : ‖unitPhase (-t*Real.log Real.pi)‖=1 := by unfold unitPhase; simp [Complex.norm_exp]
  rw [hn,one_mul]
  change ‖Gamma z/conj (Gamma z)-unitPhase (2*b*Real.log b-2*b-Real.pi/4)‖ ≤ _
  refine hh.trans ?_
  dsimp [b]
  rw [le_div_iff₀ ht]
  field_simp [ht.ne']
  linarith [Real.pi_lt_four]

end
end MixedCubicRotationAsymptotic

end

section

namespace MixedCubicSpacing

open Real Set Finset

/- Distinct rational frequencies arising from bounded triples have a
polynomially separated logarithmic spectrum. -/
theorem logarithmic_spacing {N a b c d e f : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (haN : a ≤ N) (hbN : b ≤ N) (hcN : c ≤ N)
    (hdN : d ≤ N) (heN : e ≤ N) (hfN : f ≤ N)
    (h : (a:ℝ)*b/c < (d:ℝ)*e/f) :
    ((N:ℝ)^4)⁻¹ ≤ Real.log ((d:ℝ)*e/f)-Real.log ((a:ℝ)*b/c) := by
  let p := (a:ℝ)*b/c
  let q := (d:ℝ)*e/f
  have hN : 0 < (N:ℝ) := by exact_mod_cast ha.trans_le haN
  have hc₀ : 0 < (c:ℝ) := by exact_mod_cast hc
  have hf₀ : 0 < (f:ℝ) := by exact_mod_cast hf
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hcross : a*b*f < d*e*c := by
    have hh := (div_lt_div_iff₀ hc₀ hf₀).mp h
    exact_mod_cast hh
  have hsep : (1:ℝ) ≤ (d:ℝ)*e*c-(a:ℝ)*b*f := by
    have hh : a*b*f+1 ≤ d*e*c := hcross
    have hg : (a:ℝ)*b*f+1 ≤ (d:ℝ)*e*c := by exact_mod_cast hh
    linarith
  have heq : q-p = ((d:ℝ)*e*c-(a:ℝ)*b*f)/((c:ℝ)*f) := by
    dsimp [p,q]
    field_simp
  have hqN : q ≤ (N:ℝ)^2 := by
    have hf₁ : 1 ≤ (f:ℝ) := by exact_mod_cast hf
    have hd' : (d:ℝ) ≤ N := by exact_mod_cast hdN
    have he' : (e:ℝ) ≤ N := by exact_mod_cast heN
    apply (div_le_iff₀ hf₀).mpr
    calc
      (d:ℝ)*e ≤ N*N := mul_le_mul hd' he' (by positivity) hN.le
      _ ≤ (N:ℝ)^2*f := by rw [← sq]; exact le_mul_of_one_le_right (by positivity) hf₁
  have hcf : (c:ℝ)*f ≤ (N:ℝ)^2 := by
    have hc' : (c:ℝ) ≤ N := by exact_mod_cast hcN
    have hf' : (f:ℝ) ≤ N := by exact_mod_cast hfN
    simpa only [pow_two] using mul_le_mul hc' hf' hf₀.le hN.le
  have hgap : ((N:ℝ)^2)⁻¹ ≤ q-p := by
    rw [heq]
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) hcf).trans
      (div_le_div_of_nonneg_right hsep (by positivity))
  have hs : ((N:ℝ)^4)⁻¹ ≤ (q-p)/q := by
    calc
      _ = ((N:ℝ)^2)⁻¹ / (N:ℝ)^2 := by field_simp [hN.ne']
      _ ≤ ((N:ℝ)^2)⁻¹ / q := div_le_div_of_nonneg_left (by positivity) hq hqN
      _ ≤ _ := div_le_div_of_nonneg_right hgap hq.le
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hq hp)
  rw [inv_div,Real.log_div hq.ne' hp.ne'] at hlog
  exact hs.trans (by simpa [sub_div,div_self hq.ne'] using hlog)

/- Move a real comparison point into a gap, giving a uniform positive
margin without changing any member of the finite upper or lower sets. -/

end MixedCubicSpacing

end

section

open Complex MeasureTheory Set Filter Topology

namespace CubicGamma









end CubicGamma

end

section

namespace MixedCubicGamma

open Complex MeasureTheory Set Filter Topology
open scoped Interval ComplexConjugate

/- Reflect the quadrature grid, retaining its original endpoints. -/


/- A reverse Euler-product bound for the gamma ratio, with a uniform error
    explicit in the half width of the strip. -/


/- On the lower contour, the factor growing like the conductor to the
height of the contour has an explicit uniform remainder. -/

-- Reused from the checked CubicPerronPhase module of the pure cubic proof.

end MixedCubicGamma

end

section

namespace MixedCubicPhaseExact

open Complex Real
open scoped ComplexConjugate

noncomputable section









end

end MixedCubicPhaseExact

end

section

namespace MixedCubicWindow

open Complex MeasureTheory Set
open scoped Interval


/- Shift one truncated Gaussian window upwards. The final two terms retain
    the exact side lengths and boundary damping. -/


end MixedCubicWindow

end

section

/- Moving-cutoff logarithmic mean square reused from the pure cubic proof. -/

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace CubicCutoff

theorem integral_cutoff {f : ℝ → ℂ} (hf : Continuous f) {a b r : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, (Ici r).indicator f t) = ∫ t in max a (min b r)..b, f t := by
  rcases le_or_gt r b with hr | hr
  · rw [min_eq_right hr]
    have h₁ : a ≤ max a r := le_max_left _ _
    have h₂ : max a r ≤ b := max_le hab hr
    have hInt (u v : ℝ) (huv : u ≤ v) :
        IntervalIntegrable ((Ici r).indicator f) volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).1
        (hf.intervalIntegrable u v)).indicator measurableSet_Ici
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt a _ h₁) (hInt _ b h₂)]
    have hl : (∫ t in a..max a r, (Ici r).indicator f t) = 0 := by
      apply (intervalIntegral.integral_congr_Ioo_of_le h₁ (g := fun _ => 0) ?_).trans
        intervalIntegral.integral_zero
      intro t ht
      have hrt : t < r := by
        by_contra hn
        exact (not_lt_of_ge (max_le ht.1.le (le_of_not_gt hn))) ht.2
      exact Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr hrt) _
    have hu : (∫ t in max a r..b, (Ici r).indicator f t) = ∫ t in max a r..b, f t := by
      apply intervalIntegral.integral_congr_Ioo_of_le h₂
      intro t ht
      exact Set.indicator_of_mem (show t ∈ Ici r from (le_max_right _ _).trans ht.1.le) _
    rw [hl, zero_add, hu]
  · rw [min_eq_left hr.le, max_eq_right hab, intervalIntegral.integral_same]
    apply (intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => 0) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    exact Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr (ht.2.trans hr)) _

theorem oscillatory_integral_bound (d a b : ℝ) (hd : d ≠ 0) :
    ‖∫ t : ℝ in a..b, Complex.exp ((d * I) * t)‖ ≤ 2 / |d| := by
  have hdI : (d : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hd) I_ne_zero
  rw [integral_exp_mul_complex hdI, norm_div, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hnorm (t : ℝ) : ‖Complex.exp ((d * I) * t)‖ = 1 := by
    rw [show (d : ℂ) * I * t = (((d * t : ℝ) : ℂ) * I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simpa [hnorm, one_add_one_eq_two] using
    norm_sub_le (Complex.exp ((d * I) * b)) (Complex.exp ((d * I) * a))

theorem log_spacing {n m N : ℕ} (hn : n < N) (hm : m < N) :
    |((n : ℝ) - m)| / N ≤ |Real.log (n + 1 : ℝ) - Real.log (m + 1 : ℝ)| := by
  wlog hnm : m ≤ n generalizing m n
  · simpa only [abs_sub_comm (n : ℝ), abs_sub_comm (Real.log (n + 1 : ℝ))]
      using this hm hn (Nat.le_of_lt (Nat.lt_of_not_ge hnm))
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hnm
  have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hm1)
  rw [Real.log_div hn1.ne' hm1.ne', inv_div] at hlog
  rw [abs_of_nonneg (sub_nonneg.mpr hmn),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm1 (by linarith)))]
  calc
    ((n : ℝ) - m) / N ≤ ((n : ℝ) - m) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn1 hnN
    _ = 1 - ((m : ℝ) + 1) / ((n : ℝ) + 1) := by field_simp; ring
    _ ≤ _ := hlog

theorem moving_energy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c : ι → ℂ) (freq cut : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (K : ι → ι → ℝ) (B : ℝ) (hK₀ : ∀ i j, 0 ≤ K i j)
    (hKsymm : ∀ i j, K i j = K j i)
    (hdiag : ∀ i ∈ S, b - a ≤ K i i)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → freq i ≠ freq j ∧ 2 / |freq i - freq j| ≤ K i j)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ B) :
    (∫ t in a..b, ‖∑ i ∈ S, (Ici (cut i)).indicator
      (fun u : ℝ => c i * Complex.exp ((freq i * I) * u)) t‖ ^ 2) ≤
      B * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  let P (t : ℝ) := ∑ i ∈ S, (Ici (cut i)).indicator
    (fun u : ℝ => c i * Complex.exp ((freq i * I) * u)) t
  let E (i j : ι) (t : ℝ) := Complex.exp ((((freq i - freq j : ℝ) : ℂ) * I) * t)
  let A (i j : ι) := c i * conj (c j)
  let Q (i j : ι) (t : ℝ) := (Ici (max (cut i) (cut j))).indicator (fun u => A i j * E i j u) t
  have hpoint (t : ℝ) : ((‖P t‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, Q i j t := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
    simp only [P, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : cut i ≤ t <;> by_cases hj : cut j ≤ t
    · have hw : max (cut i) (cut j) ≤ t := max_le hi hj
      simp only [Q, A, E, Set.indicator_of_mem (show t ∈ Ici (cut i) from hi),
        Set.indicator_of_mem (show t ∈ Ici (cut j) from hj),
        Set.indicator_of_mem (show t ∈ Ici _ from hw), map_mul, ← Complex.exp_conj]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      simp only [Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hj ((le_max_right _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut j) from hj)]
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hi ((le_max_left _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut i) from hi)]
    · have hw : t ∉ Ici (max (cut i) (cut j)) := fun ht => hi ((le_max_left _ _).trans ht)
      simp [Q, hw, Set.indicator_of_notMem (show t ∉ Ici (cut i) from hi)]
  have hcont (i j : ι) : Continuous fun u : ℝ => A i j * E i j u := by
    dsimp only [E]
    fun_prop
  have hQ (i j : ι) : IntervalIntegrable (Q i j) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      ((hcont i j).intervalIntegrable a b)).indicator measurableSet_Ici
  have hp := IntervalIntegrable.sum S (fun i _ => IntervalIntegrable.sum S (fun j _ => hQ i j))
  have hp' : IntervalIntegrable (fun t => ((‖P t‖ ^ 2 : ℝ) : ℂ)) volume a b := by
    have hfun : (fun t => ((‖P t‖ ^ 2 : ℝ) : ℂ)) = ∑ i ∈ S, ∑ j ∈ S, Q i j := by
      funext t
      simpa only [Finset.sum_apply] using hpoint t
    rw [hfun]
    exact hp
  have hreal : IntervalIntegrable (fun t => ‖P t‖ ^ 2) volume a b := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖P _‖)] using hp'.norm
  have hpair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      ‖∫ t in a..b, Q i j t‖ ≤ (‖c i‖ * ‖c j‖) * K i j := by
    let u := max a (min b (max (cut i) (cut j)))
    have hu₁ : a ≤ u := le_max_left _ _
    have hu₂ : u ≤ b := max_le hab (min_le_left ..)
    change ‖∫ t in a..b, (Set.Ici (max (cut i) (cut j))).indicator
      (fun v => A i j * E i j v) t‖ ≤ _
    rw [integral_cutoff (hcont i j) hab, intervalIntegral.integral_const_mul, norm_mul]
    have hA : ‖A i j‖ = ‖c i‖ * ‖c j‖ := by simp [A]
    rw [hA]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hij : i = j
    · subst j
      have he : ∫ t in u..b, E i i t = (b - u : ℝ) := by
        simp [E, intervalIntegral.integral_const]
      change ‖∫ t in u..b, E i i t‖ ≤ _
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu₂)]
      exact (sub_le_sub_left hu₁ _).trans (hdiag i hi)
    · exact (oscillatory_integral_bound _ _ _ (sub_ne_zero.mpr (hoff i hi j hj hij).1)).trans
        (hoff i hi j hj hij).2
  change (∫ t in a..b, ‖P t‖ ^ 2) ≤ _
  have hintegral : ((∫ t in a..b, ‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ t in a..b, Q i j t := by
    change Complex.ofRealCLM (∫ t in a..b, ‖P t‖ ^ 2) = _
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hreal]
    simp only [Complex.ofRealCLM_apply, hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => intervalIntegral.integral_finsetSum (fun j _ => hQ i j))
    · intro i _
      have he : (fun t => ∑ j ∈ S, Q i j t) = ∑ j ∈ S, Q i j := by
        funext t
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum S (fun j _ => hQ i j)
  have hnon : 0 ≤ ∫ t in a..b, ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hquad (i j : ι) : ‖c i‖ * ‖c j‖ ≤ (‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
  have hsym : (∑ i ∈ S, ∑ j ∈ S, (‖c j‖ ^ 2) * K i j) =
      ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ ^ 2) * K i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hKsymm j i]
  calc
    (∫ t in a..b, ‖P t‖ ^ 2) = ‖((∫ t in a..b, ‖P t‖ ^ 2 : ℝ) : ℂ)‖ := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖∫ t in a..b, Q i j t‖ := by
      rw [hintegral]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * K i j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        (hpair i hi j hj).trans (mul_le_mul_of_nonneg_right (hquad i j) (hK₀ i j))
    _ = ∑ i ∈ S, ‖c i‖ ^ 2 * (∑ j ∈ S, K i j) := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ ((2 : ℝ)⁻¹), add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsym, ← Finset.mul_sum, ← add_mul]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)

theorem reciprocal_row {n N : ℕ} (hn : n < N) :
    (∑ j ∈ Finset.range N, |(n : ℝ) - j|⁻¹) ≤ 2 * (1 + Real.log N) := by
  let S := Finset.range N
  let L := S.filter fun j => j < n
  let R := S.filter fun j => n < j
  let A := Finset.Icc 1 N
  let g (k : ℕ) : ℝ := (k : ℝ)⁻¹
  let f (j : ℕ) : ℝ := |(n : ℝ) - j|⁻¹
  have hpart : L ∪ R = S.erase n := by
    ext j
    by_cases hj : j ∈ S
    · simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, hj, true_and, and_true]
      omega
    · simp [L, R, hj]
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun j hj hj' =>
    (Nat.not_lt_of_ge (Finset.mem_filter.mp hj').2.le) (Finset.mem_filter.mp hj).2
  have ha {F : Finset ℕ} (e : ℕ → ℕ) (he : Set.InjOn e ↑F) (heA : F.image e ⊆ A) :
      (∑ j ∈ F, g (e j)) ≤ ∑ j ∈ A, g j := by
    rw [← Finset.sum_image he]
    exact Finset.sum_le_sum_of_subset_of_nonneg heA fun _ _ _ => by dsimp [g]; positivity
  have hl : (∑ j ∈ L, f j) ≤ ∑ j ∈ A, g j := by
    have he (j : ℕ) (hj : j ∈ L) : f j = g (n - j) := by
      have hjn := (Finset.mem_filter.mp hj).2.le
      have hc : (j : ℝ) ≤ n := by exact_mod_cast hjn
      simp [f, g, Nat.cast_sub hjn, abs_of_nonneg (sub_nonneg.mpr hc)]
    rw [Finset.sum_congr rfl he]
    apply ha (fun j => n - j)
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change n - i = n - j at heq
      omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr (by omega)
  have hr : (∑ j ∈ R, f j) ≤ ∑ j ∈ A, g j := by
    have he (j : ℕ) (hj : j ∈ R) : f j = g (j - n) := by
      have hnj := (Finset.mem_filter.mp hj).2.le
      have hc : (n : ℝ) ≤ j := by exact_mod_cast hnj
      rw [show f j = |(n : ℝ) - j|⁻¹ by rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc)]
      simp [g, Nat.cast_sub hnj]
    rw [Finset.sum_congr rfl he]
    apply ha (fun j => j - n)
    · intro i hi j hj heq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change i - n = j - n at heq
      omega
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi' := Finset.mem_filter.mp hi
      have hiN := Finset.mem_range.mp hi'.1
      exact Finset.mem_Icc.mpr (by omega)
  have hsum : (∑ j ∈ S, f j) = (∑ j ∈ L, f j) + ∑ j ∈ R, f j := by
    rw [← Finset.sum_union hdis, hpart, ← Finset.sum_erase_add S f (Finset.mem_range.mpr hn)]
    simp [f]
  have hh : (∑ j ∈ A, g j) ≤ 1 + Real.log N := by
    simpa [A, g, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log N
  change (∑ j ∈ S, f j) ≤ _
  rw [hsum]
  linarith

theorem log_frequency_energy (N : ℕ) (c : ℕ → ℂ) (cut : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖∑ i ∈ Finset.range N, (Ici (cut i)).indicator
      (fun u : ℝ => c i * Complex.exp (((-Real.log (i + 1 : ℝ) : ℝ) : ℂ) * I * u)) t‖ ^ 2) ≤
      (b - a + 4 * N * (1 + Real.log N)) * ∑ i ∈ Finset.range N, ‖c i‖ ^ 2 := by
  let g (i j : ℕ) : ℝ := |(i : ℝ) - j|⁻¹
  let K (i j : ℕ) : ℝ := (if i = j then b - a else 0) + 2 * N * g i j
  refine moving_energy (Finset.range N) c (fun i => -Real.log (i + 1 : ℝ)) cut a b hab K
    (b - a + 4 * N * (1 + Real.log N)) ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h : 0 ≤ if i = j then b - a else (0 : ℝ) := by split <;> linarith
    dsimp only [K, g]
    positivity
  · intro i j
    simp [K, g, eq_comm (a := i), abs_sub_comm (i : ℝ)]
  · intro i _
    simp [K, g]
  · intro i hi j hj hij
    have hiN := Finset.mem_range.mp hi
    have hjN := Finset.mem_range.mp hj
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hiN)
    have hijr : (i : ℝ) ≠ j := by exact_mod_cast hij
    have hd : 0 < |(i : ℝ) - j| := abs_pos.mpr (sub_ne_zero.mpr hijr)
    have hlog := log_spacing hiN hjN
    have hsep : 0 < |Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)| := (div_pos hd hN).trans_le hlog
    have hne : -Real.log (i + 1 : ℝ) ≠ -Real.log (j + 1 : ℝ) := by
      intro he
      have hz : Real.log (i + 1 : ℝ) = Real.log (j + 1 : ℝ) := by linarith
      simp [hz] at hsep
    refine ⟨hne, ?_⟩
    rw [show -Real.log (i + 1 : ℝ) - -Real.log (j + 1 : ℝ) =
      -(Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)) by ring, abs_neg]
    calc
      2 / |Real.log (i + 1 : ℝ) - Real.log (j + 1 : ℝ)| ≤ 2 / (|(i : ℝ) - j| / N) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos hd hN) hlog
      _ = K i j := by simp [K, g, hij, div_eq_mul_inv, mul_assoc]
  · intro i hi
    have hiN := Finset.mem_range.mp hi
    have hh := reciprocal_row hiN
    have he : (∑ j ∈ Finset.range N, if i = j then b - a else (0 : ℝ)) = b - a := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun h => (h hi).elim
    dsimp only [K]
    rw [Finset.sum_add_distrib, he, ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2 : ℝ) * N by positivity)
    dsimp [g]
    linarith only [h]

end CubicCutoff

end

section

open ArithmeticFunction

namespace CubicDivisors

theorem prime_power_conv (p e : ℕ) (hp : p.Prime) :
    (sigma 0 (p ^ e)) ^ 2 ≤ (sigma 0 * sigma 0) (p ^ e) := by
  rw [sigma_zero_apply_prime_pow hp, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => sigma 0 a * sigma 0 b),
    Nat.sum_divisors_prime_pow hp]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (e + 1)) :
      e + 1 ≤ sigma 0 (p ^ j) * sigma 0 (p ^ e / p ^ j) := by
    have hje : j ≤ e := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpv : p ^ e / p ^ j = p ^ (e - j) := by
      have he : p ^ e = p ^ (e - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hje]
      rw [he, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    rw [hpv, sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
    have he := Nat.sub_add_cancel hje
    nlinarith [Nat.zero_le (j * (e - j))]
  calc
    (e + 1) ^ 2 = ∑ _ ∈ Finset.range (e + 1), (e + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]
      norm_cast
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm]
      exact hterm j hj

theorem divisor_square_conv (n : ℕ) :
    n.divisors.card ^ 2 ≤ (sigma 0 * sigma 0) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← sigma_zero_apply, ← ppow_apply (by decide : 0 < 2),
    IsMultiplicative.multiplicative_factorization ((sigma 0).ppow 2) isMultiplicative_sigma.ppow hn,
    IsMultiplicative.multiplicative_factorization (sigma 0 * sigma 0)
      (isMultiplicative_sigma.mul isMultiplicative_sigma) hn]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  change ((sigma 0).ppow 2) (p ^ n.factorization p) ≤ (sigma 0 * sigma 0) (p ^ n.factorization p)
  rw [ppow_apply (by decide : 0 < 2)]
  exact prime_power_conv p _ (Nat.prime_of_mem_primeFactors hp)

theorem weighted_conv_bound (f g : ArithmeticFunction ℕ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((f * g) n : ℝ) / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (f n : ℝ) / n) * (∑ n ∈ Finset.Icc 1 M, (g n : ℝ) / n) := by
  let S := Finset.Icc 1 M
  let T (n : ℕ) := n.divisorsAntidiagonal
  let b (d : ℕ × ℕ) : ℝ := ((f d.1 : ℝ) / d.1) * ((g d.2 : ℝ) / d.2)
  have ht (n : ℕ) (d : ℕ × ℕ) (hd : d ∈ T n) : d.1 * d.2 = n :=
    (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) T := by
    intro n _ m _ hnm
    exact Finset.disjoint_left.mpr fun d hd he => hnm ((ht n d hd).symm.trans (ht m d he))
  have hsub : S.biUnion T ⊆ S ×ˢ S := by
    intro d hd
    obtain ⟨n, hn, hd⟩ := Finset.mem_biUnion.mp hd
    have h1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd
    have h2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
    have hnm := (Finset.mem_Icc.mp hn).2
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h1, ?_⟩,
      Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h2, ?_⟩⟩
    · exact (Nat.le_of_dvd hn₀
        ⟨d.2, (ht n d hd).symm⟩).trans hnm
    · exact (Nat.le_of_dvd hn₀
        ⟨d.1, by rw [mul_comm]; exact (ht n d hd).symm⟩).trans hnm
  calc
    (∑ n ∈ S, ((f * g) n : ℝ) / n) = ∑ n ∈ S, ∑ d ∈ T n, b d := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [b, div_mul_div_comm, ← Nat.cast_mul, ht n d hd]
    _ = ∑ d ∈ S.biUnion T, b d := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ d ∈ S ×ˢ S, b d := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      dsimp [b]
      positivity
    _ = _ := by
      rw [Finset.sum_product]
      simp [b, ← Finset.mul_sum, ← Finset.sum_mul, S]

theorem weighted_divisor_square (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ^ 4 := by
  let S := Finset.Icc 1 M
  let s := ∑ n ∈ S, (n : ℝ)⁻¹
  let d := ∑ n ∈ S, (sigma 0 n : ℝ) / n
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => by positivity
  have hds : d ≤ s ^ 2 := by
    dsimp only [d]
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    have hz (n : ℕ) (hn : n ∈ S) : ((ArithmeticFunction.zeta n : ℕ) : ℝ) / n = (n : ℝ)⁻¹ := by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [zeta_apply_ne hn0, one_div]
    have hb := weighted_conv_bound ArithmeticFunction.zeta ArithmeticFunction.zeta M
    have he : (∑ n ∈ S, ((ArithmeticFunction.zeta n : ℕ) : ℝ) / n) = s := Finset.sum_congr rfl hz
    change (∑ n ∈ S, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) n : ℝ) / n) ≤ s ^ 2
    rw [← he, pow_two]
    exact hb
  change (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / n) ≤ s ^ 4
  calc
    (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / n) ≤ ∑ n ∈ S, ((sigma 0 * sigma 0) n : ℝ) / n :=
      Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
        (by exact_mod_cast divisor_square_conv n) (by positivity)
    _ ≤ d * d := weighted_conv_bound (sigma 0) (sigma 0) M
    _ ≤ s ^ 4 := by
      rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
      exact mul_le_mul hds hds hd (sq_nonneg s)

theorem short_divisor_interval (m h : ℕ) :
    (∑ n ∈ Finset.Ioc m (m + h), (n.divisors.card : ℝ)) ≤
      2 * ((h : ℝ) * (1 + Real.log ((m + h).sqrt : ℝ)) + (m + h).sqrt) := by
  let Q := m + h
  let R := Q.sqrt
  let S := Finset.Ioc m Q
  let A := Finset.Icc 1 R
  let pairAt (d : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun j => (d, j), fun _ _ e => congrArg Prod.snd e⟩
  let V (d : ℕ) := (Finset.Ioc (m / d) (Q / d)).map (pairAt d)
  let P := A.biUnion V
  let W := S.biUnion Nat.divisorsAntidiagonal
  let swap : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨Prod.swap, Prod.swap_injective⟩
  have hP (d j : ℕ) (hd : d ∈ A) (hm : m < d*j) (hn : d*j ≤ Q) : (d,j) ∈ P := by
    have hd₀ : 0 < d := (Finset.mem_Icc.mp hd).1
    apply Finset.mem_biUnion.mpr
    refine ⟨d, hd, Finset.mem_map.mpr ⟨j, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hd₀).mpr (by simpa [mul_comm] using hm)
    · exact (Nat.le_div_iff_mul_le hd₀).mpr (by simpa [mul_comm] using hn)
  have hsub : W ⊆ P ∪ P.map swap := by
    rintro ⟨d,j⟩ hp
    obtain ⟨n, hn, hp⟩ := Finset.mem_biUnion.mp hp
    have hn' := Finset.mem_Ioc.mp hn
    have hprod : d*j = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hd : 0 < d := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hj : 0 < j := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    by_cases h : d ≤ R
    · exact Finset.mem_union_left _ (hP d j (Finset.mem_Icc.mpr ⟨hd,h⟩)
        (by simpa only [hprod] using hn'.1) (by simpa only [hprod] using hn'.2))
    · have hjR : j ≤ R := by
        by_contra! hjR
        have h₁ : R + 1 ≤ d := by omega
        have h₂ : R + 1 ≤ j := by omega
        have hmul := Nat.mul_le_mul h₁ h₂
        have hx := Nat.lt_succ_sqrt Q
        exact (not_lt_of_ge ((hmul.trans_eq hprod).trans hn'.2)) hx
      apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨(j,d), hP j d (Finset.mem_Icc.mpr ⟨hj,hjR⟩) ?_ ?_, rfl⟩
      · simpa [Nat.mul_comm j d, hprod] using hn'.1
      · simpa [Nat.mul_comm j d, hprod] using hn'.2
  have hdisjW : Set.PairwiseDisjoint (↑S : Set ℕ) Nat.divisorsAntidiagonal := by
    intro n _ n' _ h
    exact Finset.disjoint_left.mpr fun j hj hj' => h
      ((Nat.mem_divisorsAntidiagonal.mp hj).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj').1)
  have hdisjP : Set.PairwiseDisjoint (↑A : Set ℕ) V := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hv
    obtain ⟨k', _, hk'⟩ := Finset.mem_map.mp hv'
    exact hij (congrArg Prod.fst (hk.trans hk'.symm))
  have hcW : W.card = ∑ n ∈ S, n.divisors.card := by
    rw [Finset.card_biUnion hdisjW]
    refine Finset.sum_congr rfl fun n _ => ?_
    simpa using Nat.sum_divisorsAntidiagonal' (n := n) (fun _ _ => (1 : ℕ))
  have hcP : P.card = ∑ d ∈ A, (Q / d - m / d) := by
    rw [Finset.card_biUnion hdisjP]
    simp [V, Nat.card_Ioc]
  have hcard : W.card ≤ 2 * P.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by simp; omega))
  have hgap (d : ℕ) (hd : d ∈ A) : ((Q / d - m / d : ℕ) : ℝ) ≤ h / (d : ℝ) + 1 := by
    have hd₀ : 0 < d := (Finset.mem_Icc.mp hd).1
    have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
    have hmq : m / d ≤ Q / d := Nat.div_le_div_right (Nat.le_add_right m h)
    have hq : ((Q / d : ℕ) : ℝ) ≤ Q / (d : ℝ) := Nat.cast_div_le
    have hmod : ((m % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt m hd₀
    have hdm : (d : ℝ) * ((m / d : ℕ) : ℝ) + ((m % d : ℕ) : ℝ) = m := by
      exact_mod_cast Nat.div_add_mod m d
    have hm₁ : (m : ℝ) / d ≤ ((m / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdR).2 (by nlinarith)
    rw [Nat.cast_sub hmq]
    have he : (Q : ℝ) / d = m / (d : ℝ) + h / (d : ℝ) := by simp [Q, Nat.cast_add, add_div]
    linarith only [hq, hm₁, he]
  have hsumP : (P.card : ℝ) ≤ (h : ℝ) * (1 + Real.log R) + R := by
    rw [hcP, Nat.cast_sum]
    have hb := Finset.sum_le_sum hgap
    have hharm : (∑ d ∈ A, (d : ℝ)⁻¹) ≤ 1 + Real.log R := by
      simpa [A, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log R
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one, A, Nat.card_Icc, Nat.add_sub_cancel] at hb
    have hhh := mul_le_mul_of_nonneg_left hharm (show 0 ≤ (h : ℝ) by positivity)
    linarith
  have hw : (W.card : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hcard
  rw [hcW, Nat.cast_sum] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left hsumP (by norm_num))

end CubicDivisors

end

section

/- Uniform mean square of a logarithmic polynomial with arbitrary bounded
coefficient twists and individually activated frequencies. -/

namespace MixedCubicTwistEnergy

open Complex MeasureTheory Set Finset
open scoped Interval

theorem divWeight_sq :
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ {n : ℕ} (hn : 0 < n),
  divWeight n^2 = (n.divisors.card : ℝ)^2/n := by
  intro divWeight n hn
  unfold divWeight; rw [div_pow,Real.sq_sqrt (by positivity)]

theorem divWeight_energy :
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ (N : ℕ),
  (∑ i ∈ Finset.range N, divWeight (i+1)^2) ≤ (1+Real.log N)^4 := by
  intro divWeight N
  have rewrite_divWeight_sq : ∀ {n : ℕ} (hn : 0 < n), divWeight n^2 = (n.divisors.card : ℝ)^2/n := MixedCubicTwistEnergy.divWeight_sq
  simp_rw [rewrite_divWeight_sq (Nat.succ_pos _), Finset.range_eq_Ico]
  rw [Finset.sum_Ico_add' (fun i : ℕ => (i.divisors.card : ℝ)^2/i) 0 N (c := 1),
    zero_add,Finset.Ico_add_one_right_eq_Icc]
  have hharmonic : (∑ i ∈ Finset.Icc 1 N, (i:ℝ)⁻¹) ≤ 1+Real.log N := by
    simpa [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log N
  exact (CubicDivisors.weighted_divisor_square N).trans <|
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharmonic _

theorem activated_twisted_divisor_energy :
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ (N : ℕ) (d : ℕ → ℂ) (cut : ℕ → ℝ)
    {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    (hd : ∀ i ∈ Finset.range N, ‖d i‖ ≤ M*divWeight (i+1)),
  (∫ t in a..b, ‖∑ i ∈ Finset.range N, (Ici (cut i)).indicator
    (fun u : ℝ => d i*Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*I*u)) t‖^2) ≤
    (b-a+4*N*(1+Real.log N))*M^2*(1+Real.log N)^4 := by
  intro divWeight N d cut a b M hab _hM hd
  have henergy : ∑ i ∈ Finset.range N, ‖d i‖^2 ≤ M^2*(1+Real.log N)^4 := calc
    _ ≤ ∑ i ∈ Finset.range N, (M*divWeight (i+1))^2 :=
      Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hd i hi) 2
    _ = M^2*(∑ i ∈ Finset.range N, divWeight (i+1)^2) := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (divWeight_energy N) (by positivity)
  have hpos : 0 ≤ b-a+4*N*(1+Real.log N) := by
    have hlog₁ : 0 ≤ Real.log (N:ℝ) := by
      by_cases hN : N = 0
      · simp [hN]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
    positivity [sub_nonneg.mpr hab]
  exact (CubicCutoff.log_frequency_energy N d cut hab).trans
    ((mul_le_mul_of_nonneg_left henergy hpos).trans_eq (by ring))

end MixedCubicTwistEnergy

end

section

/- Exact holomorphic extension of a fixed mixed-cubic triple sum. -/

namespace MixedCubicFrozen

open Complex Real Set Finset
open MixedCubicTimeIntegral MixedCubicPhaseExact MixedCubicTwistEnergy
open scoped ComplexConjugate Interval Classical

noncomputable section



theorem coef_exp :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ (i : ℕ) (t : ℝ),
  coef i t =
     (divWeight (i+1) : ℂ)*Complex.exp (-I*t*(Real.log (i+1:ℝ) : ℂ)) := by
  intro line coef divWeight i t
  let n : ℕ := i+1
  have hnr : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hp : (n:ℂ)^(-(1/2:ℂ)) = ((Real.sqrt (n:ℝ))⁻¹:ℝ) := by
    rw [← Complex.ofReal_natCast]
    have hh : (↑((n:ℝ)^(-(1/2:ℝ))) : ℂ) = (↑(n:ℝ):ℂ)^(-(1/2:ℂ)) := by
      simpa using Complex.ofReal_cpow hnr.le (-(1/2:ℝ))
    rw [← hh,Real.rpow_neg hnr.le,Real.sqrt_eq_rpow]
  have hl : Complex.log (n:ℂ) = (Real.log (n:ℝ):ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnr.le]
  change (n.divisors.card : ℂ) * (n:ℂ)^(-(1/2+I*t)) = _
  rw [neg_add, Complex.cpow_add _ _ hn,hp,Complex.cpow_def_of_ne_zero hn,hl]
  unfold divWeight
  simp only [← mul_assoc, Complex.ofReal_div, Complex.ofReal_inv,Complex.ofReal_natCast]
  congr 1
  congr 1
  dsimp [n]
  push_cast
  ring










end

end MixedCubicFrozen

end

section

/- Exact separation of finite product cutoffs by Fourier inversion. -/

namespace ERHProductFourier

open Finset AddChar ZMod
open scoped ZMod

noncomputable section

variable {N : ℕ} [NeZero N]

theorem dft_intervalIndicator :
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  ∀ (m : ℕ) (hm : m ≤ N) (k : ZMod N),
  ZMod.dft (intervalIndicator m) k =
    ∑ i ∈ range m, (stdAddChar (-k)) ^ i := by
  intro intervalIndicator m hm k
  simp only [ZMod.dft_apply, intervalIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ← sum_filter]
  symm
  refine sum_bij (fun i _ => (i : ZMod N)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt (hi'.trans_le hm)]⟩
  · intro i hi j hj heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hm),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hm)] using h
  · intro j hj
    exact ⟨j.val, mem_range.mpr (mem_filter.mp hj).2, ZMod.natCast_zmod_val j⟩
  · intro i _
    simpa only [nsmul_eq_mul, mul_neg] using ((stdAddChar (N := N)).map_nsmul_eq_pow i (-k)).symm

private theorem norm_char (k : ZMod N) : ‖stdAddChar k‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle k)

private theorem sin_lower {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    2 * min u (1 - u) ≤ Real.sin (Real.pi * u) := by
  by_cases h : u ≤ 1 - u
  · rw [min_eq_left h]
    have hh := Real.le_sin_mul (x := 2 * u) (by linarith) (by linarith)
    convert hh using 2
    ring
  · rw [min_eq_right (le_of_not_ge h)]
    have hh := Real.le_sin_mul (x := 2 * (1 - u)) (by linarith) (by linarith)
    convert hh using 1
    rw [show Real.pi / 2 * (2 * (1 - u)) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]

private theorem norm_char_sub_one_lower (k : ZMod N) (hk : k ≠ 0) :
    4 * min (k.val : ℝ) ((-k).val : ℝ) / (N : ℝ) ≤ ‖stdAddChar k - 1‖ := by
  let u : ℝ := (k.val : ℝ) / (N : ℝ)
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h0 : 0 ≤ u := by unfold u; positivity
  have h1 : u ≤ 1 := (div_le_one hN).2 (by exact_mod_cast (ZMod.val_lt k).le)
  have hneg : ((-k).val : ℝ) / (N : ℝ) = 1 - u := by
    rw [ZMod.neg_val, if_neg hk, Nat.cast_sub (ZMod.val_lt k).le, sub_div, div_self hN.ne']
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
    (by simpa using mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (N : ℂ) =
      Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) := by
    unfold u
    push_cast
    ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * u / 2 = Real.pi * u by ring,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) hsin), mul_div_assoc]
  have hmin : min (k.val : ℝ) ((-k).val : ℝ) / (N : ℝ) = min u (1 - u) := by
    rw [(monotone_div_right_of_nonneg hN.le).map_min, hneg]
  rw [hmin]
  linarith [sin_lower h0 h1]

theorem norm_dft_intervalIndicator_ne_zero :
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  ∀ (m : ℕ) (hm : m ≤ N) (k : ZMod N) (hk : k ≠ 0),
  ‖ZMod.dft (intervalIndicator m) k‖ ≤
    ((N : ℝ) / 2) * ((k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹) := by
  intro intervalIndicator m hm k hk
  have rewrite_dft_intervalIndicator : ∀ (m : ℕ) (hm : m ≤ N) (k : ZMod N), ZMod.dft (intervalIndicator m) k =
      ∑ i ∈ range m, (stdAddChar (-k)) ^ i := ERHProductFourier.dft_intervalIndicator
  let d : ℝ := min (k.val : ℝ) ((-k).val : ℝ)
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
  have hval : 0 < (k.val : ℝ) := by exact_mod_cast (ZMod.val_pos.mpr hk)
  have hval' : 0 < ((-k).val : ℝ) := by exact_mod_cast (ZMod.val_pos.mpr hk')
  have hd : 0 < d := lt_min hval hval'
  have hbound : (4 : ℝ) * d / (N : ℝ) ≤ ‖stdAddChar (-k) - 1‖ := by
    simpa only [d, neg_neg, min_comm ((-k).val : ℝ)] using norm_char_sub_one_lower (-k) hk'
  have hgeom : ‖ZMod.dft (intervalIndicator m) k‖ * ‖stdAddChar (-k) - 1‖ ≤ 2 := by
    rw [rewrite_dft_intervalIndicator m hm, ← norm_mul, geom_sum_mul]
    simpa only [norm_pow, norm_char, one_pow, norm_one, one_add_one_eq_two] using
      (norm_sub_le ((stdAddChar (-k)) ^ m) (1 : ℂ))
  have hrec : d⁻¹ ≤ (k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹ := by
    unfold d
    rcases le_total (k.val : ℝ) ((-k).val : ℝ) with h | h
    · rw [min_eq_left h]
      linarith [inv_nonneg.mpr hval'.le]
    · rw [min_eq_right h]
      linarith [inv_nonneg.mpr hval.le]
  calc
    _ ≤ 2 / ((4 : ℝ) * d / (N : ℝ)) := (le_div_iff₀ (by positivity)).2
      ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans hgeom)
    _ = (N : ℝ) / 2 * d⁻¹ := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)

private theorem sum_val_inv_bound :
    (∑ k : ZMod N, (k.val : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  have hs : (∑ k : ZMod N, (k.val : ℝ)⁻¹) = ∑ j ∈ range N, (j : ℝ)⁻¹ := by
    symm
    refine sum_bij (fun i _ => (i : ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro i hi j hj heq
      have h := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using h
    · intro j _
      exact ⟨j.val, mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
    · intro i hi
      rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]
  rw [hs]
  calc
    _ ≤ ∑ j ∈ range (N + 1), (j : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) (fun j _ _ => by positivity)
    _ = (harmonic N : ℝ) := by
      rw [harmonic, sum_range_succ']
      simp only [Nat.cast_zero, Rat.cast_sum, Rat.cast_inv, Nat.cast_succ, Rat.cast_add,
        Rat.cast_one, Rat.cast_natCast]
      simp
    _ ≤ _ := harmonic_le_one_add_log N

/- The normalized Fourier coefficients of an initial interval have total
absolute mass at most `2 + log N`, uniformly in the interval length. -/
theorem norm_dft_intervalIndicator_sum :
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  ∀ (m : ℕ) (hm : m ≤ N),
  (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft (intervalIndicator m) k‖ ≤
    2 + Real.log (N : ℝ) := by
  intro intervalIndicator m hm
  have rewrite_dft_intervalIndicator : ∀ (m : ℕ) (hm : m ≤ N) (k : ZMod N), ZMod.dft (intervalIndicator m) k =
      ∑ i ∈ range m, (stdAddChar (-k)) ^ i := ERHProductFourier.dft_intervalIndicator
  have hterm (k : ZMod N) :
      ‖ZMod.dft (intervalIndicator m) k‖ ≤
        (if k = 0 then (N : ℝ) else 0) +
          ((N : ℝ) / 2) * ((k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹) := by
    by_cases hk : k = 0
    · have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
      simpa [hk, rewrite_dft_intervalIndicator m hm] using hm'
    · simpa only [if_neg hk, zero_add] using norm_dft_intervalIndicator_ne_zero m hm k hk
  have hneg : (∑ k : ZMod N, ((-k).val : ℝ)⁻¹) = ∑ k : ZMod N, (k.val : ℝ)⁻¹ :=
    Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun _ => rfl)
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ k : ZMod N,
        ((if k = 0 then (N : ℝ) else 0) + ((N : ℝ) / 2) *
          ((k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => hterm k)) (by positivity)
    _ = 1 + ∑ k : ZMod N, (k.val : ℝ)⁻¹ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum, hneg]
      field_simp
      ring
    _ ≤ _ := by linarith [sum_val_inv_bound (N := N)]

end

end ERHProductFourier

end

section

/- A finite cyclic encoding of the two exterior inequalities. -/

namespace MixedCubicGrid

open Real Finset ZMod ERHProductFourier
open MixedCubicTimeIntegral MixedCubicFrozen
open scoped ZMod Classical

noncomputable section

theorem rank_le :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  ∀ {N i : ℕ} (hi : i < N),
  rank N i ≤ offset N := by
  intro logIndex scale rank offset N i hi
  have h₁ : (i:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
  have h₂ : Real.log (i+1:ℝ) ≤ N :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  apply Nat.floor_le_of_le
  change scale N * Real.log ((i+1:ℕ):ℝ) ≤ (offset N:ℝ)
  simp only [scale,offset,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 4*(N:ℝ)^4*N := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

private theorem rank_err :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  ∀ (N i : ℕ),
  (rank N i:ℝ) ≤ scale N*Real.log (i+1:ℝ) ∧
    scale N*Real.log (i+1:ℝ) < (rank N i:ℝ)+1 := by
  intro logIndex scale rank N i
  simp only [rank,logIndex,Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.floor_le (mul_nonneg (by unfold scale; positivity)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]))),Nat.lt_floor_add_one _⟩

private theorem rank_strict :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  ∀ {N i j : ℕ} (hij : i < j) (hj : j < N),
  rank N i < rank N j := by
  intro logIndex scale rank N i j hij hj
  have hi := hij.trans hj
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hq : ((i+1:ℕ):ℝ)*1/1 < ((j+1:ℕ):ℝ)*1/1 := by
    simp only [mul_one,div_one,Nat.cast_lt]
    omega
  have hlog := MixedCubicSpacing.logarithmic_spacing (N := N)
    (a := i+1) (b := 1) (c := 1) (d := j+1) (e := 1) (f := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa only [Nat.cast_one] using hq)
  simp only [Nat.cast_add,Nat.cast_one,mul_one,div_one] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ scale N by unfold scale; positivity)
  have he : scale N * ((N:ℝ)^4)⁻¹ = 4 := by unfold scale; field_simp
  rw [he,mul_sub] at hh
  exact_mod_cast (show (rank N i:ℝ) < rank N j by
    linarith [(rank_err N i).1,(rank_err N j).2])

theorem rank_le_iff :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  ∀ {N i j : ℕ} (hi : i < N) (hj : j < N),
  rank N i ≤ rank N j ↔ i ≤ j := by
  intro logIndex scale rank N i j hi hj
  constructor
  · contrapose!
    intro h
    exact rank_strict h hi
  · intro h
    rcases lt_or_eq_of_le h with h|rfl
    · exact (rank_strict h hj).le
    · rfl

private theorem upperScore_le :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let upperScore (N : ℕ) (x : (ℕ × ℕ × ℕ)) : ℕ :=
    rank N x.1+rank N x.2.1+(offset N-rank N x.2.2)
  ∀ {N : ℕ} {x : (ℕ × ℕ × ℕ)} (hx : x ∈ box N),
  upperScore N x ≤ 3*offset N := by
  intro box logIndex scale rank offset upperScore N x hx
  have rewrite_rank_le : ∀ {N i : ℕ} (hi : i < N), rank N i ≤ offset N := MixedCubicGrid.rank_le
  simp only [box,Finset.mem_product,Finset.mem_product,Finset.mem_range,Finset.mem_range,
    Finset.mem_range] at hx
  unfold upperScore
  have h₁ := rewrite_rank_le hx.1
  have h₂ := rewrite_rank_le hx.2.1
  omega

private theorem score_approx :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let upperScore (N : ℕ) (x : (ℕ × ℕ × ℕ)) : ℕ :=
    rank N x.1+rank N x.2.1+(offset N-rank N x.2.2)
  ∀ {N : ℕ} {x : (ℕ × ℕ × ℕ)} (hx : x ∈ box N),
  let z := (offset N:ℝ)+scale N*Real.log (ratio x)
  z-2 < upperScore N x ∧ (upperScore N x:ℝ) < z+1 := by
  intro box ratio logIndex scale rank offset upperScore N x hx
  have rewrite_rank_le : ∀ {N i : ℕ} (hi : i < N), rank N i ≤ offset N := MixedCubicGrid.rank_le
  simp only [box,Finset.mem_product,Finset.mem_product,Finset.mem_range,Finset.mem_range,
    Finset.mem_range] at hx
  dsimp only
  unfold upperScore ratio
  simp only [Nat.cast_add,Nat.cast_sub (rewrite_rank_le hx.2.2)]
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_sub]
  have h₁ := rank_err N x.1
  have h₂ := rank_err N x.2.1
  have h₃ := rank_err N x.2.2
  exact ⟨by linarith,by linarith⟩

private theorem score_strict :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let upperScore (N : ℕ) (x : (ℕ × ℕ × ℕ)) : ℕ :=
    rank N x.1+rank N x.2.1+(offset N-rank N x.2.2)
  ∀ {N : ℕ} {x y : (ℕ × ℕ × ℕ)} (hx : x ∈ box N) (hy : y ∈ box N)
    (hxy : ratio x < ratio y),
  upperScore N x < upperScore N y := by
  intro box ratio logIndex scale rank offset upperScore N x y hx hy hxy
  have h₁ := score_approx hx
  have h₂ := score_approx hy
  simp only [box,Finset.mem_product,Finset.mem_product,Finset.mem_range,Finset.mem_range,
    Finset.mem_range] at hx hy
  have hlog := MixedCubicSpacing.logarithmic_spacing
    (a := x.1+1) (b := x.2.1+1) (c := x.2.2+1)
    (d := y.1+1) (e := y.2.1+1) (f := y.2.2+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Nat.succ_le_of_lt hx.1) (Nat.succ_le_of_lt hx.2.1) (Nat.succ_le_of_lt hx.2.2)
    (Nat.succ_le_of_lt hy.1) (Nat.succ_le_of_lt hy.2.1) (Nat.succ_le_of_lt hy.2.2) hxy
  change ((N:ℝ)^4)⁻¹ ≤ Real.log (ratio y)-Real.log (ratio x) at hlog
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ scale N by unfold scale; positivity)
  have he : scale N * ((N:ℝ)^4)⁻¹ = 4 := by unfold scale; field_simp
  rw [he,mul_sub] at hh
  exact_mod_cast (show (upperScore N x:ℝ) < upperScore N y by linarith [h₁.2,h₂.1])

theorem upper_cut :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let upperScore (N : ℕ) (x : (ℕ × ℕ × ℕ)) : ℕ :=
    rank N x.1+rank N x.2.1+(offset N-rank N x.2.2)
  ∀ (N : ℕ) (θ : ℝ),
  ∃ m ≤ period N, ∀ x ∈ box N, upperScore N x < m ↔ ratio x ≤ θ := by
  intro box ratio logIndex scale rank offset period upperScore N θ
  have rewrite_upperScore_le : ∀ {N : ℕ} {x : (ℕ × ℕ × ℕ)} (hx : x ∈ box N), upperScore N x ≤ 3*offset N := MixedCubicGrid.upperScore_le
  classical
  let U := ((box N).filter (fun x => θ < ratio x)).image (upperScore N)
  by_cases hU : U.Nonempty
  · let m := U.min' hU
    obtain ⟨y,hy,hy_eq⟩ := Finset.mem_image.mp (U.min'_mem hU)
    have hyb := (Finset.mem_filter.mp hy).1
    have hyθ := (Finset.mem_filter.mp hy).2
    refine ⟨m,by change U.min' hU ≤ _; rw [← hy_eq]; exact (rewrite_upperScore_le hyb).trans (Nat.le_succ _),?_⟩
    intro x hx
    constructor
    · contrapose!
      intro hxθ
      exact U.min'_le _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxθ⟩,rfl⟩)
    · intro hxθ
      change upperScore N x < U.min' hU
      rw [← hy_eq]
      exact score_strict hx hyb (hxθ.trans_lt hyθ)
  · refine ⟨period N,le_rfl,fun x hx => ⟨fun _ => ?_,fun _ => ?_⟩⟩
    · by_contra! h
      exact hU ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩⟩
    · exact Nat.lt_succ_of_le (rewrite_upperScore_le hx)

private theorem low_value :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  ∀ {N i k : ℕ} (hi' : i < N) (hk : k < N),
  (gridLo N i+gridHi N k).val < offset N+1 ↔ k ≤ i := by
  intro logIndex scale rank offset period gridLo gridHi N i k hi' hk
  have rewrite_rank_le : ∀ {N i : ℕ} (hi : i < N), rank N i ≤ offset N := MixedCubicGrid.rank_le
  have rewrite_rank_le_iff : ∀ {N i j : ℕ} (hi : i < N) (hj : j < N), rank N i ≤ rank N j ↔ i ≤ j := MixedCubicGrid.rank_le_iff
  unfold gridLo gridHi
  rw [← Nat.cast_add,ZMod.val_natCast_of_lt]
  · have h := rewrite_rank_le_iff hk hi'
    have h' := rewrite_rank_le hi'
    omega
  · have h := rewrite_rank_le hk
    unfold period
    omega

private theorem high_value :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let upperScore (N : ℕ) (x : (ℕ × ℕ × ℕ)) : ℕ :=
    rank N x.1+rank N x.2.1+(offset N-rank N x.2.2)
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  ∀ {N : ℕ} {x : (ℕ × ℕ × ℕ)} (hx : x ∈ box N),
  (gridHi N x.1+gridHi N x.2.1+gridLo N x.2.2).val = upperScore N x := by
  intro box logIndex scale rank offset period upperScore gridLo gridHi N x hx
  have rewrite_upperScore_le : ∀ {N : ℕ} {x : (ℕ × ℕ × ℕ)} (hx : x ∈ box N), upperScore N x ≤ 3*offset N := MixedCubicGrid.upperScore_le
  unfold gridLo gridHi upperScore
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast_of_lt]
  have h := rewrite_upperScore_le hx
  simp only [period,upperScore] at *
  omega

theorem encode_exterior :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let upperScore (N : ℕ) (x : (ℕ × ℕ × ℕ)) : ℕ :=
    rank N x.1+rank N x.2.1+(offset N-rank N x.2.2)
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  ∀ {N : ℕ} {T : ℝ} (hT : 0 ≤ T),
  ∃ m ≤ period N, ∀ x ∈ box N, entry x ≤ T →
    (if ¬inside T x then (1:ℂ) else 0) =
      2 - intervalIndicator (offset N+1) (gridLo N x.1+gridHi N x.2.2) *
        intervalIndicator (offset N+1) (gridLo N x.2.1+gridHi N x.2.2) -
      intervalIndicator m (gridHi N x.1+gridHi N x.2.1+gridLo N x.2.2) := by
  intro box entry inside ratio logIndex intervalIndicator scale rank offset period upperScore gridLo gridHi N T hT
  have rewrite_high_value : ∀ {N : ℕ} {x : (ℕ × ℕ × ℕ)} (hx : x ∈ box N), (gridHi N x.1+gridHi N x.2.1+gridLo N x.2.2).val = upperScore N x := MixedCubicGrid.high_value
  have rewrite_low_value : ∀ {N i k : ℕ} (hi' : i < N) (hk : k < N), (gridLo N i+gridHi N k).val < offset N+1 ↔ k ≤ i := MixedCubicGrid.low_value
  have rewrite_upper_cut : ∀ (N : ℕ) (θ : ℝ), ∃ m ≤ period N, ∀ x ∈ box N, upperScore N x < m ↔ ratio x ≤ θ := MixedCubicGrid.upper_cut
  classical
  obtain ⟨m,hm,h⟩ := rewrite_upper_cut N (T/(2*Real.pi))
  refine ⟨m,hm,fun x hx hentry => ?_⟩
  have hx' := hx
  simp only [box,Finset.mem_product,Finset.mem_product,Finset.mem_range,Finset.mem_range,
    Finset.mem_range] at hx'
  have hT' : entry x/(2*Real.pi) ≤ T/(2*Real.pi) :=
    div_le_div_of_nonneg_right hentry (by positivity)
  have hp : 0 < 2*Real.pi := by positivity
  have hc : 0 < ((x.2.2+1:ℕ):ℝ) := by positivity
  have he : (ratio x ≤ T/(2*Real.pi)) ↔
    (2*Real.pi)*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ) ≤ T*((x.2.2+1:ℕ):ℝ) := by
    try simp only [ratio]; rw [div_le_div_iff₀ hc hp]
    rw [mul_comm T]
    ring_nf
  have hsmall (hbig : T/(2*Real.pi) < ratio x) : x.2.2 ≤ min x.1 x.2.1 := by
    have he' : (max ((x.1+1:ℕ):ℝ) (max ((x.2.1+1:ℕ):ℝ) ((x.2.2+1:ℕ):ℝ))) =
        entry x/(2*Real.pi) := by
      try simp only [entry]; rw [mul_div_cancel_right₀ _ hp.ne']
      push_cast
      simp only [max_add_add_right]
    have hh := MixedCubicGeometry.saddle_ge_activation hc
      (show 0 < ((x.1+1:ℕ):ℝ) by positivity) (show 0 < ((x.2.1+1:ℕ):ℝ) by positivity)
    have hh' := hh.mp (he'.trans_le (hT'.trans hbig.le))
    rw [le_min_iff] at hh' ⊢
    exact ⟨Nat.le_of_succ_le_succ (by exact_mod_cast (show ((x.2.2+1:ℕ):ℝ) ≤ ((x.1+1:ℕ):ℝ) from hh'.1)),
      Nat.le_of_succ_le_succ (by exact_mod_cast (show ((x.2.2+1:ℕ):ℝ) ≤ ((x.2.1+1:ℕ):ℝ) from hh'.2))⟩
  simp only [intervalIndicator,rewrite_low_value hx'.1 hx'.2.2,rewrite_low_value hx'.2.1 hx'.2.2,
    rewrite_high_value hx, h x hx,inside,← he,le_min_iff]
  by_cases hq : ratio x ≤ T/(2*Real.pi)
  · by_cases h₁ : x.2.2 ≤ x.1 <;> by_cases h₂ : x.2.2 ≤ x.2.1 <;> simp [hq,h₁,h₂] <;> norm_num
  · have hh := le_min_iff.mp (hsmall (lt_of_not_ge hq))
    norm_num [hq,hh.1,hh.2]

end

end MixedCubicGrid

end

section

/- Absolute coefficient mass for one or two exact interval projections. -/

namespace MixedCubicFourierKernel

open Finset AddChar ZMod ERHProductFourier
open scoped ZMod

noncomputable section

variable {P : ℕ} [NeZero P]

theorem char_norm (k : ZMod P) : ‖stdAddChar k‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle k)

theorem kernel_eq :
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let fourierCoeff {P : ℕ} [NeZero P] (m : ℕ) (k : ZMod P) : ℂ :=
    (P:ℂ)⁻¹ * ZMod.dft (intervalIndicator m) k
  ∀ (m : ℕ) (x y z : ZMod P),
  intervalIndicator m (x+y+z) =
    ∑ k, fourierCoeff m k * ((stdAddChar (k*x) : ℂ) * stdAddChar (k*y) * stdAddChar (k*z)) := by
  intro intervalIndicator fourierCoeff m x y z
  have hi : intervalIndicator m (x+y+z) =
      (ZMod.dft.symm (ZMod.dft (intervalIndicator m))) (x+y+z) :=
    (congrArg (fun f : ZMod P → ℂ => f (x+y+z))
      (LinearEquiv.symm_apply_apply _ (intervalIndicator m))).symm
  rw [hi,ZMod.invDFT_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [fourierCoeff,mul_add,AddChar.map_add_eq_mul]
  ring

theorem coeff_mass :
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let fourierCoeff {P : ℕ} [NeZero P] (m : ℕ) (k : ZMod P) : ℂ :=
    (P:ℂ)⁻¹ * ZMod.dft (intervalIndicator m) k
  ∀ {m : ℕ} (hm : m ≤ P),
  (∑ k : ZMod P, ‖fourierCoeff m k‖) ≤ 2+Real.log P := by
  intro intervalIndicator fourierCoeff m hm
  simp only [fourierCoeff,norm_mul,norm_inv,Complex.norm_natCast,← Finset.mul_sum]
  exact norm_dft_intervalIndicator_sum m hm

end

end MixedCubicFourierKernel

end

section

namespace CubicRealDivisors

theorem weighted_short {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (S : Finset ℕ)
    (hS : ∀ n ∈ S, l ≤ (n : ℝ) ∧ (n : ℝ) ≤ u) :
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      (2 / Real.sqrt l) * ((u-l+2) * (1 + Real.log (max 1 u)) + Real.sqrt u) := by
  let m := ⌊l⌋₊ - 1
  let M := ⌊u⌋₊
  let R := M.sqrt
  have hu : 0 ≤ u := hl.le.trans hlu
  have hM : (M : ℝ) ≤ u := Nat.floor_le hu
  have hmM : m ≤ M := (Nat.sub_le _ _).trans (Nat.floor_mono hlu)
  have hm : l - 2 ≤ (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one l
    by_cases h : ⌊l⌋₊ = 0
    · norm_num [m, h] at hfl ⊢
      linarith
    · have h' : 1 ≤ ⌊l⌋₊ := Nat.one_le_iff_ne_zero.mpr h
      dsimp only [m]
      rw [Nat.cast_sub h', Nat.cast_one]
      linarith
  have hsubset : S ⊆ Finset.Ioc m M := by
    intro n hn
    obtain ⟨hln, hnu⟩ := hS n hn
    have hfl : ⌊l⌋₊ ≤ n := Nat.floor_le_of_le hln
    have hn₀ : 0 < n := by exact_mod_cast hl.trans_le hln
    have hlt : m < n := by dsimp [m]; omega
    exact Finset.mem_Ioc.mpr ⟨hlt, (Nat.le_floor_iff hu).2 hnu⟩
  have hR : (R : ℝ) ≤ Real.sqrt u := by
    have hr := (Nat.sqrt_le' M)
    have hR' : (R : ℝ)^2 ≤ M := by exact_mod_cast hr
    exact (Real.le_sqrt (by positivity) hu).mpr (hR'.trans hM)
  have hRlog : Real.log R ≤ Real.log (max 1 u) := by
    by_cases hr : R = 0
    · rw [hr, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (le_max_left ..)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hr)
        ((by exact_mod_cast Nat.sqrt_le_self M : (R : ℝ) ≤ M).trans (hM.trans (le_max_right ..)))
  have hRlog₀ : 0 ≤ 1 + Real.log R := by
    by_cases hr : R = 0
    · simp [hr]
    · have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
      linarith [Real.log_nonneg hR₁]
  have hw : (M - m : ℕ) + m = M := Nat.sub_add_cancel hmM
  have hw' : ((M-m : ℕ) : ℝ) ≤ u - l + 2 := by
    rw [Nat.cast_sub hmM]
    linarith
  have hsum := CubicDivisors.short_divisor_interval m (M-m)
  rw [Nat.add_comm m (M-m), hw] at hsum
  change (∑ n ∈ Finset.Ioc m M, (n.divisors.card : ℝ)) ≤
    2 * (((M-m : ℕ) : ℝ) * (1 + Real.log R) + R) at hsum
  calc
    (∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt n) ≤
        ∑ n ∈ S, (n.divisors.card : ℝ) / Real.sqrt l := by
      refine Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos_of_pos hl) (Real.sqrt_le_sqrt (hS n hn).1)
    _ ≤ ∑ n ∈ Finset.Ioc m M, (n.divisors.card : ℝ) / Real.sqrt l :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ ≤ (2 * (((M-m : ℕ) : ℝ) * (1 + Real.log R) + R)) / Real.sqrt l := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (2 * ((u-l+2) * (1 + Real.log (max 1 u)) + Real.sqrt u)) / Real.sqrt l := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (2:ℝ))) (by positivity)
      exact add_le_add (mul_le_mul hw' (add_le_add le_rfl hRlog) hRlog₀ (by linarith)) hR
    _ = _ := by ring

end CubicRealDivisors

end

section

namespace MixedCubicCutoffError

open Complex Finset Real
open MixedCubicTwistEnergy



end MixedCubicCutoffError

end

section

/- Short-fringe and mean-square bounds for the character-twisted polynomials. -/

namespace MixedCubicWeightedPoly

open Complex Finset Set MeasureTheory
open scoped ComplexConjugate Interval Classical
open MixedCubicTimeIntegral MixedCubicTwistEnergy MixedCubicFrozen

noncomputable section

theorem coef_norm :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ (i : ℕ) (t : ℝ),
  ‖coef i t‖ = divWeight (i+1) := by
  intro line coef divWeight i t
  have rewrite_coef_exp : ∀ (i : ℕ) (t : ℝ), coef i t =
    (divWeight (i+1) : ℂ)*Complex.exp (-I*t*(Real.log (i+1:ℝ) : ℂ)) := MixedCubicFrozen.coef_exp
  rw [rewrite_coef_exp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold divWeight; positivity),norm_exp]
  have hx : ((-I)*(t:ℂ)*(Real.log (i+1:ℝ):ℂ)).re = 0 := by simp [mul_re,mul_im]
  rw [hx,Real.exp_zero,mul_one]

theorem neg_path :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  ∀ (d : ℕ → ℂ) (n : ℕ) (t : ℝ),
  conj (path (fun i => conj (d i)) n t) =
    ∑ i ∈ Finset.range n, conj (coef i t)*d i := by
  intro line coef path d n t
  simp [path,map_sum,map_mul]


private theorem activated_eq :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  let activated (N : ℕ) (d : ℕ → ℂ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range N, (Set.Ici (((i+1:ℕ):ℝ)*(2*Real.pi))).indicator
      (fun u : ℝ => ((divWeight (i+1):ℂ)*d i)*
        Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*Complex.I*u)) t
  ∀ {N : ℕ} {d : ℕ → ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hN : cutoff t ≤ N),
  activated N d t = path d (cutoff t) t := by
  intro line coef cutoff divWeight path activated N d t ht hN
  have rewrite_coef_exp : ∀ (i : ℕ) (t : ℝ), coef i t =
    (divWeight (i+1) : ℂ)*Complex.exp (-I*t*(Real.log (i+1:ℝ) : ℂ)) := MixedCubicFrozen.coef_exp
  have hcut (i : ℕ) : ((i+1:ℕ):ℝ)*(2*Real.pi) ≤ t ↔ i < cutoff t := by
    have hp : 0 < 2*Real.pi := by positivity
    unfold cutoff; rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff (div_nonneg ht hp.le),le_div_iff₀ hp]
  have he (i : ℕ) : coef i t*d i =
      ((divWeight (i+1):ℂ)*d i)*Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*I*t) := by
    rw [rewrite_coef_exp,show (-I)*(t:ℂ)*(Real.log (i+1:ℝ):ℂ) = ((-Real.log (i+1:ℝ):ℝ):ℂ)*I*t by
      push_cast; ring]
    ring
  unfold activated path
  have hs (i : ℕ) :
      (Ici (((i+1:ℕ):ℝ)*(2*Real.pi))).indicator
        (fun u : ℝ => ((divWeight (i+1):ℂ)*d i)*Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*I*u)) t =
        if i < cutoff t then coef i t*d i else 0 := by
    simp only [Set.indicator_apply,Set.mem_Ici,hcut,he]
  simp only [hs,← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.trans_le hN,h⟩⟩

theorem path_square :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  let activated (N : ℕ) (d : ℕ → ℂ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range N, (Set.Ici (((i+1:ℕ):ℝ)*(2*Real.pi))).indicator
      (fun u : ℝ => ((divWeight (i+1):ℂ)*d i)*
        Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*Complex.I*u)) t
  ∀ {N : ℕ} {d : ℕ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hN : cutoff b ≤ N) (hd : ∀ i, ‖d i‖ ≤ 1),
  IntervalIntegrable (fun t => ‖path d (cutoff t) t‖^2) volume a b ∧
    (∫ t in a..b, ‖path d (cutoff t) t‖^2) ≤
      (b-a+4*N*(1+Real.log N))*(1+Real.log N)^4 := by
  intro line coef cutoff divWeight path activated N d a b ha hab hN hd
  have hact (t : ℝ) (ht : t ∈ Icc a b) : activated N d t = path d (cutoff t) t :=
    activated_eq (ha.trans ht.1) ((Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (by positivity))).trans hN)
  have hcont (i : ℕ) : Continuous (fun u : ℝ => ((divWeight (i+1):ℂ)*d i)*
      Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*I*u)) := by fun_prop
  have hsq : IntervalIntegrable (fun t => ‖activated N d t‖^2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    let f (i : ℕ) (t : ℝ) : ℂ := (Ici (((i+1:ℕ):ℝ)*(2*Real.pi))).indicator
      (fun u : ℝ => ((divWeight (i+1):ℂ)*d i)*Complex.exp (((-Real.log (i+1:ℝ):ℝ):ℂ)*I*u)) t
    have hf : ∀ i ∈ Finset.range N, IntegrableOn (f i) (Icc a b) := by
      intro i _
      exact (hcont i).integrableOn_Icc.indicator measurableSet_Ici
    have hmeas : AEStronglyMeasurable (activated N d) (volume.restrict (Icc a b)) :=
      (integrable_finsetSum (Finset.range N) hf).aestronglyMeasurable
    apply (integrableOn_const (C := (∑ i ∈ Finset.range N,divWeight (i+1))^2)
      isCompact_Icc.measure_lt_top.ne).mono'
    · exact hmeas.norm.pow 2
    · filter_upwards with t
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      unfold activated
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      by_cases ht : t ∈ Ici (((i+1:ℕ):ℝ)*(2*Real.pi))
      · rw [Set.indicator_of_mem ht,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (by unfold divWeight; positivity),norm_exp]
        have hre : (((( -Real.log (i+1:ℝ):ℝ):ℂ)*I)*t).re = 0 := by simp [mul_re,mul_im]
        rw [hre,Real.exp_zero,mul_one]
        exact mul_le_of_le_one_right (by unfold divWeight; positivity) (hd i)
      · rw [Set.indicator_of_notMem ht,norm_zero]
        unfold divWeight
        positivity
  have hle := activated_twisted_divisor_energy N (fun i => (divWeight (i+1):ℂ)*d i)
    (fun i => ((i+1:ℕ):ℝ)*(2*Real.pi)) hab zero_le_one (by
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by unfold divWeight; positivity),one_mul]
      exact mul_le_of_le_one_right (by unfold divWeight; positivity) (hd i))
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      ‖activated N d t‖^2 = ‖path d (cutoff t) t‖^2 := by rw [hact t ht]
  refine ⟨hsq.congr (fun t ht => he t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))),?_⟩
  rw [← intervalIntegral.integral_congr (fun t ht => he t (uIcc_of_le hab ▸ ht))]
  simpa [activated] using hle

end

end MixedCubicWeightedPoly

end

section

/- Exact projections on a common cyclic group, simultaneously for all cutoffs. -/

namespace MixedCubicFourierExpansion

open Finset Complex Set MeasureTheory AddChar ZMod
open MixedCubicTimeIntegral MixedCubicFrozen MixedCubicGrid MixedCubicWeightedPoly
open MixedCubicFourierKernel
open scoped Classical ComplexConjugate ZMod

noncomputable section

theorem first_norm :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let firstPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.1*gridLo N i)))
  ∀ (N i : ℕ) (p : Mode N),
  ‖firstPhase N i p‖ = 1 := by
  intro logIndex scale rank offset period gridLo gridHi Mode firstPhase N i p
  rcases p with _|(_|_) <;> simp [firstPhase,char_norm]

theorem second_norm :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let secondPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.2*gridLo N i)))
  ∀ (N i : ℕ) (p : Mode N),
  ‖secondPhase N i p‖ = 1 := by
  intro logIndex scale rank offset period gridLo gridHi Mode secondPhase N i p
  rcases p with _|(_|_) <;> simp [secondPhase,char_norm]

theorem third_norm :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let thirdPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridLo N i))
      (fun p => ZMod.stdAddChar (p.1*gridHi N i)*ZMod.stdAddChar (p.2*gridHi N i)))
  ∀ (N i : ℕ) (p : Mode N),
  ‖thirdPhase N i p‖ = 1 := by
  intro logIndex scale rank offset period gridLo gridHi Mode thirdPhase N i p
  rcases p with _|(_|_) <;> simp [thirdPhase,char_norm]

theorem mass_bound :
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let fourierCoeff {P : ℕ} [NeZero P] (m : ℕ) (k : ZMod P) : ℂ :=
    (P:ℂ)⁻¹ * ZMod.dft (intervalIndicator m) k
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let weights (N m : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 2) (Sum.elim
      (fun k => -fourierCoeff m k)
      (fun p => -fourierCoeff (offset N+1) p.1*fourierCoeff (offset N+1) p.2))
  ∀ {N m : ℕ} (hm : m ≤ period N),
  (∑ p, ‖weights N m p‖) ≤
    2+(2+Real.log (period N))+(2+Real.log (period N))^2 := by
  intro intervalIndicator offset period fourierCoeff Mode weights N m hm
  have hs : offset N+1 ≤ period N := by unfold period; omega
  let l (m : ℕ) := ∑ k : ZMod (period N), ‖fourierCoeff m k‖
  have h₁ : l m ≤ 2+Real.log (period N) := coeff_mass hm
  have h₂ : l (offset N+1) ≤ 2+Real.log (period N) := coeff_mass hs
  have hp : 0 ≤ l (offset N+1) := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have he : (∑ p, ‖weights N m p‖) = 2+l m+(l (offset N+1))^2 := by
    change (∑ p : Unit ⊕ (ZMod (period N) ⊕ ZMod (period N) × ZMod (period N)),
      ‖weights N m p‖) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,weights,Sum.elim_inl,Sum.elim_inr,
      norm_neg,norm_mul,Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_nsmul,
      ← Finset.mul_sum,← Finset.sum_mul]
    unfold l
    norm_num [pow_two]
    ring
  rw [he]
  exact add_le_add (add_le_add_right h₁ 2) (pow_le_pow_left₀ hp h₂ 2)

private theorem expansion :
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  let fourierCoeff {P : ℕ} [NeZero P] (m : ℕ) (k : ZMod P) : ℂ :=
    (P:ℂ)⁻¹ * ZMod.dft (intervalIndicator m) k
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let weights (N m : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 2) (Sum.elim
      (fun k => -fourierCoeff m k)
      (fun p => -fourierCoeff (offset N+1) p.1*fourierCoeff (offset N+1) p.2))
  let firstPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.1*gridLo N i)))
  let secondPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.2*gridLo N i)))
  let thirdPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridLo N i))
      (fun p => ZMod.stdAddChar (p.1*gridHi N i)*ZMod.stdAddChar (p.2*gridHi N i)))
  ∀ (N m i j k : ℕ),
  (∑ p, weights N m p*(firstPhase N i p*secondPhase N j p*thirdPhase N k p)) =
    2 - intervalIndicator (offset N+1) (gridLo N i+gridHi N k) *
        intervalIndicator (offset N+1) (gridLo N j+gridHi N k) -
      intervalIndicator m (gridHi N i+gridHi N j+gridLo N k) := by
  intro logIndex intervalIndicator scale rank offset period gridLo gridHi fourierCoeff Mode weights firstPhase secondPhase thirdPhase N m i j k
  have rewrite_kernel_eq : ∀ {P : ℕ} [NeZero P] (m : ℕ) (x y z : ZMod P), intervalIndicator m (x+y+z) =
      ∑ k, fourierCoeff m k * ((stdAddChar (k*x) : ℂ) * stdAddChar (k*y) * stdAddChar (k*z)) := MixedCubicFourierKernel.kernel_eq
  let I := offset N+1
  have h₁ := rewrite_kernel_eq I (gridLo N i) 0 (gridHi N k)
  have h₂ := rewrite_kernel_eq I (gridLo N j) 0 (gridHi N k)
  have h₃ := rewrite_kernel_eq m (gridHi N i) (gridHi N j) (gridLo N k)
  simp only [add_zero,mul_zero,AddChar.map_zero_eq_one,mul_one] at h₁ h₂
  change (∑ p : Unit ⊕ (ZMod (period N) ⊕ ZMod (period N) × ZMod (period N)),
    weights N m p*(firstPhase N i p*secondPhase N j p*thirdPhase N k p)) = _
  rw [h₁,h₂,h₃]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,weights,firstPhase,secondPhase,thirdPhase,
    Sum.elim_inl,Sum.elim_inr,one_mul,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_unit,one_nsmul, neg_mul,Finset.sum_neg_distrib]
  rw [Finset.sum_mul_sum]
  have he : (∑ a : ZMod (period N), ∑ b : ZMod (period N),
      fourierCoeff I a * (stdAddChar (a*gridLo N i)*stdAddChar (a*gridHi N k)) *
      (fourierCoeff I b * (stdAddChar (b*gridLo N j)*stdAddChar (b*gridHi N k)))) =
    ∑ a : ZMod (period N), ∑ b : ZMod (period N),
      fourierCoeff I a*fourierCoeff I b*
        (stdAddChar (a*gridLo N i)*stdAddChar (b*gridLo N j)*
          (stdAddChar (a*gridHi N k)*stdAddChar (b*gridHi N k))) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [he]
  simp only [I]
  ring

theorem sample_expansion :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  let fourierCoeff {P : ℕ} [NeZero P] (m : ℕ) (k : ZMod P) : ℂ :=
    (P:ℂ)⁻¹ * ZMod.dft (intervalIndicator m) k
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let weights (N m : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 2) (Sum.elim
      (fun k => -fourierCoeff m k)
      (fun p => -fourierCoeff (offset N+1) p.1*fourierCoeff (offset N+1) p.2))
  let firstPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.1*gridLo N i)))
  let secondPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.2*gridLo N i)))
  let thirdPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridLo N i))
      (fun p => ZMod.stdAddChar (p.1*gridHi N i)*ZMod.stdAddChar (p.2*gridHi N i)))
  let firstPoly (N n : ℕ) (p : Mode N) (t : ℝ) : ℂ := path (fun i => firstPhase N i p) n t
  let secondPoly (N n : ℕ) (p : Mode N) (t : ℝ) : ℂ := path (fun i => secondPhase N i p) n t
  let thirdPoly (N n : ℕ) (p : Mode N) (t : ℝ) : ℂ :=
    (starRingEnd ℂ) (path (fun i => (starRingEnd ℂ) (thirdPhase N i p)) n t)
  let complexSum (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (fun x => ¬inside T x),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ {N : ℕ} {T : ℝ} (hT : 0 ≤ T),
  ∃ m ≤ period N, ∀ n ≤ N, ∀ t : ℝ,
    (∀ x ∈ box n, entry x ≤ T) →
    complexSum T n t = ∑ p, weights N m p*(firstPoly N n p t*secondPoly N n p t*thirdPoly N n p t) := by
  intro line coef box entry inside logIndex intervalIndicator scale rank offset period gridLo gridHi fourierCoeff path Mode weights firstPhase secondPhase thirdPhase firstPoly secondPoly thirdPoly complexSum N T hT
  have rewrite_expansion : ∀ (N m i j k : ℕ), (∑ p, weights N m p*(firstPhase N i p*secondPhase N j p*thirdPhase N k p)) =
      2 - intervalIndicator (offset N+1) (gridLo N i+gridHi N k) *
          intervalIndicator (offset N+1) (gridLo N j+gridHi N k) -
        intervalIndicator m (gridHi N i+gridHi N j+gridLo N k) := MixedCubicFourierExpansion.expansion
  have rewrite_neg_path : ∀ (d : ℕ → ℂ) (n : ℕ) (t : ℝ), conj (path (fun i => conj (d i)) n t) =
      ∑ i ∈ Finset.range n, conj (coef i t)*d i := MixedCubicWeightedPoly.neg_path
  obtain ⟨m,hm,he⟩ := encode_exterior (N := N) hT
  refine ⟨m,hm,fun n hn t ht => ?_⟩
  have hbox : box n ⊆ box N := by
    unfold box
    exact Finset.product_subset_product (Finset.range_mono hn)
      (Finset.product_subset_product (Finset.range_mono hn) (Finset.range_mono hn))
  unfold complexSum
  rw [Finset.sum_filter]
  have hp (x : (ℕ × ℕ × ℕ)) (hx : x ∈ box n) :
      (if ¬inside T x then coef x.1 t*coef x.2.1 t*conj (coef x.2.2 t) else 0) =
        ∑ p, weights N m p*((coef x.1 t*firstPhase N x.1 p)*
          (coef x.2.1 t*secondPhase N x.2.1 p)*(conj (coef x.2.2 t)*thirdPhase N x.2.2 p)) := by
    calc
      _ = (coef x.1 t*coef x.2.1 t*conj (coef x.2.2 t)) *
          (if ¬inside T x then (1:ℂ) else 0) := by split <;> simp [*]
      _ = (coef x.1 t*coef x.2.1 t*conj (coef x.2.2 t)) *
          ∑ p, weights N m p*(firstPhase N x.1 p*secondPhase N x.2.1 p*thirdPhase N x.2.2 p) := by
        rw [he x (hbox hx) (ht x hx),rewrite_expansion]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
  calc
    _ = ∑ x ∈ box n, ∑ p, weights N m p*((coef x.1 t*firstPhase N x.1 p)*
          (coef x.2.1 t*secondPhase N x.2.1 p)*(conj (coef x.2.2 t)*thirdPhase N x.2.2 p)) :=
      Finset.sum_congr rfl hp
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      try simp only [firstPoly]; try simp only [secondPoly]; try simp only [thirdPoly]; rw [rewrite_neg_path]; try simp only [path]; try simp only [path]; try simp only [box]
      let s := Finset.range n
      let f (i j k : ℕ) := (coef i t*firstPhase N i p)*(coef j t*secondPhase N j p)*
        (conj (coef k t)*thirdPhase N k p)
      change (∑ x ∈ s ×ˢ (s ×ˢ s), f x.1 x.2.1 x.2.2) = _
      simp only [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
      change (∑ i ∈ s,∑ j ∈ s,∑ k ∈ s,f i j k) =
        ∑ k ∈ s,∑ j ∈ s,∑ i ∈ s,f i j k
      calc
        _ = ∑ j ∈ s,∑ i ∈ s,∑ k ∈ s,f i j k := Finset.sum_comm
        _ = ∑ j ∈ s,∑ k ∈ s,∑ i ∈ s,f i j k :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm


end

end MixedCubicFourierExpansion

end

section

namespace MixedCubicDyadic

open Filter MeasureTheory Set
open scoped Interval Topology

/- The integrand may depend on the upper limit. Bounds are required only for
blocks contained below this limit. -/
theorem dyadic_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A C T : ℝ} {w : ℝ → ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hT : A ≤ T)
    (hw : MonotoneOn w (Ici A)) (hw₀ : 0 ≤ w A)
    (hi : ∀ a b, IntervalIntegrable f volume a b)
    (hloc : ∀ a b, A ≤ a → a ≤ b → b ≤ T → b ≤ 2*a →
      ‖∫ t in a..b, f t‖ ≤ C*a*w a) :
    ‖∫ t in A..T, f t‖ ≤ C*(2*T-A)*w T := by
  let D (n : ℕ) : ℝ := A*2^n
  have hD₀ : D 0 = A := by simp [D]
  have hDpos (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hDs (n : ℕ) : D (n+1) = 2*D n := by simp [D, pow_succ]; ring
  have hDstep (n : ℕ) : D n ≤ D (n+1) := by linarith [hDs n,hDpos n]
  have hDA (n : ℕ) : A ≤ D n := by
    induction n with
    | zero => rw [hD₀]
    | succ n ih => exact ih.trans (hDstep n)
  have hdyadic (n : ℕ) : D n ≤ T → ‖∫ t in A..D n, f t‖ ≤ C*(D n-A)*w (D n) := by
    induction n with
    | zero => simp [hD₀]
    | succ n ih =>
      intro hn
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (D n)) (hi (D n) (D (n+1)))]
      have hm := hw (show D n ∈ Ici A from hDA n) (show D (n+1) ∈ Ici A from hDA (n+1)) (hDstep n)
      calc
        _ ≤ ‖∫ t in A..D n, f t‖ + ‖∫ t in D n..D (n+1), f t‖ := norm_add_le _ _
        _ ≤ C*(D n-A)*w (D (n+1)) + C*D n*w (D (n+1)) := by
          have h₁ := ih ((hDstep n).trans hn)
          have h₂ := hloc _ _ (hDA n) (hDstep n) hn (hDs n).le
          exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hm
            (mul_nonneg hC (sub_nonneg.mpr (hDA n)))))
            (h₂.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hC (hDpos n).le)))
        _ = _ := by rw [hDs]; ring
  have hpartial (n : ℕ) : T ≤ D n → ‖∫ t in A..T, f t‖ ≤ C*(2*T-A)*w T := by
    induction n with
    | zero =>
      rw [hD₀]
      intro hn
      rw [le_antisymm hn hT, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg hC (by linarith)) hw₀
    | succ n ih =>
      intro hn
      by_cases hcase : T ≤ D n
      · exact ih hcase
      have hDT := (lt_of_not_ge hcase).le
      have hm := hw (show D n ∈ Ici A from hDA n) (show T ∈ Ici A from hT) hDT
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (D n)) (hi (D n) T)]
      calc
        _ ≤ ‖∫ t in A..D n, f t‖ + ‖∫ t in D n..T, f t‖ := norm_add_le _ _
        _ ≤ C*(D n-A)*w T+C*D n*w T :=
          add_le_add ((hdyadic n hDT).trans (mul_le_mul_of_nonneg_left hm
            (mul_nonneg hC (sub_nonneg.mpr (hDA n)))))
            ((hloc _ _ (hDA n) hDT le_rfl (hn.trans_eq (hDs n))).trans
              (mul_le_mul_of_nonneg_left hm (mul_nonneg hC (hDpos n).le)))
        _ = C*(2*D n-A)*w T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith) hC) (hw₀.trans (hw (show A ∈ Ici A from mem_Ici.mpr le_rfl)
            (show T ∈ Ici A from hT) hT))
  have hDlim : Tendsto D atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hA).mpr (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (hDlim.eventually_ge_atTop T).exists
  exact hpartial n hn

theorem normalized_parametric_integral {f : ℝ → ℝ → ℝ} {A C K : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hi : ∀ T a b, IntervalIntegrable (f T) volume a b)
    (hinit : ∀ T ≥ A, ‖∫ t in 0..A, f T t‖ ≤ K)
    (hloc : ∀ T a b, A ≤ a → a ≤ b → b ≤ T → b ≤ 2*a →
      ‖∫ t in a..b, f T t‖ ≤ C*a*(Real.log a^8*Real.sqrt (Real.log a))) :
    Tendsto (fun T : ℝ => (∫ t in 0..T, f T t)/(T*Real.log T^9)) atTop (𝓝 0) := by
  let w (x : ℝ) := Real.log x^8*Real.sqrt (Real.log x)
  have hw : MonotoneOn w (Ici A) := by
    intro x hx y hy hxy
    have hx₁ : 1 ≤ x := hA.trans hx
    have hL := Real.log_le_log (by positivity) hxy
    have hx₀ := Real.log_nonneg hx₁
    unfold w
    exact mul_le_mul (pow_le_pow_left₀ hx₀ hL 8) (Real.sqrt_le_sqrt hL)
      (Real.sqrt_nonneg _) (by positivity)
  have hw₀ : 0 ≤ w A := by unfold w; positivity
  have hev : ∀ᶠ T : ℝ in atTop,
      ‖(∫ t in 0..T, f T t)/(T*Real.log T^9)‖ ≤ (K+2*C) * (Real.sqrt (Real.log T))⁻¹ := by
    filter_upwards [eventually_ge_atTop A, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
    have hT₁ := hA.trans hT
    have hT₀ : 0 < T := by linarith
    have hLs : 1 ≤ Real.sqrt (Real.log T) := Real.one_le_sqrt.mpr hL
    have hs : 1 ≤ T*w T := by
      unfold w
      exact one_le_mul_of_one_le_of_one_le hT₁
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hLs)
    have hb := dyadic_bound (f := f T) (show 0 < A by linarith) hC hT hw hw₀ (hi T) (hloc T)
    have hnum : ‖∫ t in 0..T, f T t‖ ≤ (K+2*C)*T*w T := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi T 0 A) (hi T A T)]
      refine (norm_add_le _ _).trans (add_le_add (hinit T hT) hb) |>.trans ?_
      have hK' := mul_le_mul_of_nonneg_left hs hK
      have hC' : C*(2*T-A)*w T ≤ C*(2*T)*w T := by gcongr; linarith
      nlinarith only [hK',hC']
    have hden : 0 < T*Real.log T^9 := by positivity
    rw [norm_div, Real.norm_eq_abs (T*Real.log T^9), abs_of_pos hden]
    calc
      _ ≤ ((K+2*C)*T*w T)/(T*Real.log T^9) := div_le_div_of_nonneg_right hnum hden.le
      _ = _ := by
        dsimp [w]
        have hL₀ : 0 < Real.log T := by linarith
        have hx : (Real.sqrt (Real.log T))^2 = Real.log T := Real.sq_sqrt hL₀.le
        have hx₀ := (Real.sqrt_pos_of_pos hL₀).ne'
        calc
          _ = (K+2*C)*(Real.sqrt (Real.log T)/Real.log T) := by
            field_simp [hT₀.ne',hL₀.ne']
            <;> ring
          _ = _ := by
            congr 1
            field_simp [hx₀,hL₀.ne']
            exact hx
  apply squeeze_zero_norm' hev
  simpa using (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_mul (K+2*C)

end MixedCubicDyadic

end

section

namespace MixedCubicDivisorMass

open Finset Real
open MixedCubicTwistEnergy

theorem divisor_mass :
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ (N : ℕ),
  (∑ n ∈ Finset.Icc 1 N, divWeight n) ≤ 24*Real.sqrt (N:ℝ)*(1+Real.log N) := by
  intro divWeight N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · simp [hN]
    let M := N/4
    let S := Finset.Ico (M+1) (N+1)
    have hN₁ : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hMN : M < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN) (by norm_num)
    have hM : (M:ℝ) ≤ (N:ℝ)/4 := Nat.cast_div_le
    have hM' : (N:ℝ)/4 < (M:ℝ)+1 := by
      have h : N < (M+1)*4 := by dsimp [M]; omega
      have hh : (N:ℝ) < ((M:ℝ)+1)*4 := by exact_mod_cast h
      linarith
    have hNpos : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hN₁' : 1 ≤ (N:ℝ) := by exact_mod_cast hN₁
    let L := 1+Real.log (N:ℝ)
    have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN₁']
    have hsqrt : Real.sqrt ((N:ℝ)/4) = Real.sqrt N/2 := by
      rw [Real.sqrt_div hNpos.le, show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsM : Real.sqrt M ≤ Real.sqrt N/2 := by
      rw [← hsqrt]
      exact Real.sqrt_le_sqrt hM
    have hsmall : (∑ n ∈ Finset.Icc 1 M, divWeight n) ≤ 12*Real.sqrt N*L := by
      have hlog : 1+Real.log (M:ℝ) ≤ L := by
        by_cases hMz : M = 0
        · simpa [hMz] using hL
        · have hm₀ : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hMz
          have hmN : (M:ℝ) ≤ (N:ℝ) := by exact_mod_cast hMN.le
          exact add_le_add_right (Real.log_le_log hm₀ hmN) 1
      refine (ih M hMN).trans ?_
      calc
        _ ≤ 24*(Real.sqrt N/2)*L := mul_le_mul
          (mul_le_mul_of_nonneg_left hsM (by norm_num)) hlog
          (by
            have : 0 ≤ Real.log (M:ℝ) := by
              by_cases hMz : M=0
              · simp [hMz]
              · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hMz)
            positivity) (by positivity)
        _ = _ := by ring
    let l : ℝ := (M:ℝ)+1
    have hl₀ : 0 < l := by dsimp [l]; positivity
    have hlN : l ≤ N := by dsimp [l]; exact_mod_cast Nat.succ_le_of_lt hMN
    have hupper : (∑ n ∈ S, divWeight n) ≤
        (2/Real.sqrt l)*(((N:ℝ)-l+2)*L+Real.sqrt N) := by
      simpa only [divWeight, max_eq_right hN₁', L] using
        (CubicRealDivisors.weighted_short hl₀ hlN S (fun n hn => by
          have h := Finset.mem_Ico.mp hn
          exact ⟨by dsimp [l]; exact_mod_cast h.1,
            by exact_mod_cast Nat.lt_succ_iff.mp h.2⟩))
    have hsN : Real.sqrt N ≤ N := by
      nlinarith [Real.sq_sqrt hNpos.le,Real.one_le_sqrt.mpr hN₁']
    have hcoef : 2/Real.sqrt l ≤ 4/Real.sqrt N := by
      have hl : Real.sqrt N/2 ≤ Real.sqrt l := by
        rw [← hsqrt]
        exact Real.sqrt_le_sqrt hM'.le
      calc
        _ ≤ 2/(Real.sqrt N/2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
        _ = _ := by ring
    have hmass : ((N:ℝ)-l+2)*L+Real.sqrt N ≤ 3*N*L := by
      have hl₁ : 1 ≤ l := by dsimp [l]; linarith
      have hA := mul_le_mul_of_nonneg_right (show (N:ℝ)-l+2 ≤ 2*N by linarith) (show 0 ≤ L by linarith)
      have hB := mul_le_mul_of_nonneg_left hL hNpos.le
      nlinarith only [hA,hB,hsN]
    have hlarge : (∑ n ∈ S, divWeight n) ≤ 12*Real.sqrt N*L := by
      refine hupper.trans ((mul_le_mul hcoef hmass (by
        exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _))
        (by positivity)).trans_eq ?_)
      have hsN₀ := Real.sqrt_pos_of_pos hNpos
      field_simp [hsN₀.ne']
      nlinarith only [Real.sq_sqrt hNpos.le]
    have hsplit : (∑ n ∈ Finset.Icc 1 N, divWeight n) =
        (∑ n ∈ Finset.Icc 1 M, divWeight n) + ∑ n ∈ S, divWeight n := by
      have hdis : Disjoint (Finset.Icc 1 M) S := Finset.disjoint_left.mpr (fun n hn hs =>
        Nat.not_succ_le_self M ((Finset.mem_Ico.mp hs).1.trans (Finset.mem_Icc.mp hn).2))
      rw [← Finset.sum_union hdis]
      congr 1
      ext n
      simp only [S,Finset.mem_union,Finset.mem_Icc,Finset.mem_Ico]
      omega
    rw [hsplit]
    have h := add_le_add hsmall hlarge
    dsimp [L] at h
    nlinarith only [h]

end MixedCubicDivisorMass

end

section

/- Replacing the common gamma rotation in the inside-saddle sum.
The Fourier masks retain the exact sharp geometric conditions. -/

namespace MixedCubicRotationTransfer

open Complex Set MeasureTheory Filter Finset
open scoped Interval ComplexConjugate Topology Classical
open MixedCubicTimeIntegral MixedCubicWeightedPoly MixedCubicFourierExpansion
open MixedCubicRotationAsymptotic MixedCubicTwistEnergy MixedCubicGrid

noncomputable section

theorem inner_projected :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ (T t : ℝ),
  projected (inside T) t = (rotation t*inner T (cutoff t) t).re := by
  intro line rotation coef cutoff box inside term projected inner T t
  unfold projected inner
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold term
  congr 1
  ring

private theorem path_mass :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  ∀ {n N : ℕ} (hn : n ≤ N) {d : ℕ → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) (t : ℝ),
  ‖path d n t‖ ≤ 24*Real.sqrt (N:ℝ)*(1+Real.log N) := by
  intro line coef divWeight path n N hn d hd t
  have rewrite_coef_norm : ∀ (i : ℕ) (t : ℝ), ‖coef i t‖ = divWeight (i+1) := MixedCubicWeightedPoly.coef_norm
  unfold path
  refine (norm_sum_le _ _).trans ?_
  have hb (i : ℕ) (_ : i ∈ range n) : ‖coef i t*d i‖ ≤ divWeight (i+1) := by
    rw [norm_mul,rewrite_coef_norm,mul_comm]
    exact mul_le_of_le_one_left (by unfold divWeight; positivity) (hd i)
  refine (sum_le_sum hb).trans ?_
  rw [range_eq_Ico,Finset.sum_Ico_add' divWeight 0 n (c := 1),zero_add,
    Finset.Ico_add_one_right_eq_Icc]
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn)
    (fun i _ _ => by unfold divWeight; positivity)).trans (MixedCubicDivisorMass.divisor_mass N)

private theorem inner_eq :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  let complexSum (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (fun x => ¬inside T x),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ (T : ℝ) (n : ℕ) (t : ℝ),
  let p := path (fun _ => (1:ℂ)) n t
  inner T n t = p*p*conj p-complexSum T n t := by
  intro line coef box inside path complexSum inner T n t
  intro p
  have hsum : (∑ x ∈ box n, coef x.1 t*coef x.2.1 t*conj (coef x.2.2 t)) = p*p*conj p := by
    simp only [p,path,mul_one,map_sum,box,Finset.sum_product,Finset.mul_sum,Finset.sum_mul]
    let S := range n
    let f (i j k : ℕ) := coef i t*coef j t*conj (coef k t)
    change (∑ i ∈ S,∑ j ∈ S,∑ k ∈ S,f i j k) = ∑ k ∈ S,∑ j ∈ S,∑ i ∈ S,f i j k
    calc
      _ = ∑ j ∈ S,∑ i ∈ S,∑ k ∈ S,f i j k := sum_comm
      _ = ∑ j ∈ S,∑ k ∈ S,∑ i ∈ S,f i j k :=
        sum_congr rfl (fun j _ => sum_comm)
      _ = _ := sum_comm
  unfold inner complexSum
  rw [← hsum,← Finset.sum_filter_add_sum_filter_not (box n) (inside T)]
  ring

theorem inner_measurable :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ (T : ℝ),
  Measurable fun t => inner T (cutoff t) t := by
  intro line coef cutoff box inside inner T
  have hs : Continuous line := by unfold line; fun_prop
  have hc (i : ℕ) : Measurable (coef i) := by
    unfold coef
    exact (continuous_const.mul (hs.neg.const_cpow (Or.inl (by
      exact_mod_cast Nat.succ_ne_zero i)))).measurable
  have h (n : ℕ) : Measurable (inner T n) := by
    unfold inner
    apply Finset.measurable_sum
    intro x _
    exact ((hc x.1).mul (hc x.2.1)).mul (continuous_conj.measurable.comp (hc x.2.2))
  let u (p : ℕ×ℝ) := inner T p.1 p.2
  have hf : Measurable u := measurable_from_prod_countable_right (f := u) (fun n => h n)
  have hcut : Measurable cutoff := Nat.measurable_floor.comp (measurable_id.div_const _)
  change Measurable (u ∘ fun t => (cutoff t,t))
  exact hf.comp (hcut.prodMk measurable_id)

private theorem gamma_norm :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  ∀ (t : ℝ),
  ‖rotation t‖ = 1 := by
  intro line rotation t
  have h := Gammaℝ_ne_zero_of_re_pos (s := line t) (by norm_num [line])
  simp [rotation,norm_ne_zero_iff.mpr h]

private theorem leading_norm :
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  ∀ (t : ℝ),
  ‖leading t‖ = 1 := by
  intro unitPhase leading t
  unfold leading unitPhase
  simp [Complex.norm_exp]

private theorem inner_norm_bounded :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ {T t : ℝ} {N : ℕ} (hN : cutoff t ≤ N),
  ‖inner T (cutoff t) t‖ ≤ (∑ x ∈ box N,
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)) := by
  intro line coef cutoff box inside divWeight inner T t N hN
  have rewrite_coef_norm : ∀ (i : ℕ) (t : ℝ), ‖coef i t‖ = divWeight (i+1) := MixedCubicWeightedPoly.coef_norm
  let s := (box (cutoff t)).filter (inside T)
  have hs : s ⊆ box N :=
    (Finset.filter_subset _ _).trans (Finset.product_subset_product (range_mono hN)
      (Finset.product_subset_product (range_mono hN) (range_mono hN)))
  unfold inner
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_conj,rewrite_coef_norm]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold divWeight; positivity)

theorem difference_integrable :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let difference (T t : ℝ) : ℝ :=
    ((rotation t-leading t)*inner T (cutoff t) t).re
  ∀ (T a b : ℝ),
  IntervalIntegrable (difference T) volume a b := by
  intro line rotation coef cutoff box inside unitPhase leading divWeight inner difference T a b
  have rewrite_gamma_norm : ∀ (t : ℝ), ‖rotation t‖ = 1 := MixedCubicRotationTransfer.gamma_norm
  have rewrite_leading_norm : ∀ (t : ℝ), ‖leading t‖ = 1 := MixedCubicRotationTransfer.leading_norm
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let N := cutoff b
  let C := ∑ x ∈ box N, divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  have hr : Measurable rotation := by
    have hs : Continuous line := by unfold line; fun_prop
    have hG (t : ℝ) : Gammaℝ (line t) ≠ 0 :=
      Gammaℝ_ne_zero_of_re_pos (by norm_num [line])
    have hc : Continuous fun t => Gammaℝ (line t) := by
      have hi := (differentiable_Gammaℝ_inv.continuous.comp hs).inv₀
        (fun t => inv_ne_zero (hG t))
      change Continuous (fun t => ((Gammaℝ (line t))⁻¹)⁻¹) at hi
      simpa only [inv_inv] using hi
    exact (hc.div (continuous_conj.comp hc) (fun t => by simpa using hG t)).measurable
  have hl : Measurable leading := by unfold leading unitPhase; fun_prop
  have hmeas : Measurable (difference T) :=
    Complex.continuous_re.measurable.comp ((hr.sub hl).mul (inner_measurable T))
  apply (integrableOn_const (C := 2*C)
    (isCompact_Icc.measure_lt_top.ne)).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hN : cutoff t ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right (ht.2 : t ≤ b) (by positivity))
  calc
    ‖difference T t‖ ≤ ‖(rotation t-leading t)*inner T (cutoff t) t‖ :=
      Complex.abs_re_le_norm _
    _ ≤ 2*C := by
      rw [norm_mul]
      have h := norm_sub_le (rotation t) (leading t)
      rw [rewrite_gamma_norm,rewrite_leading_norm] at h
      exact mul_le_mul (by norm_num at h ⊢; exact h) (inner_norm_bounded hN) (norm_nonneg _) (by norm_num)

private theorem weighted_product_bound {S : Type*} [Fintype S] {a b C J E : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hE : 0 ≤ E)
    {A B D : S → ℝ → ℂ} {α : S → ℂ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hA : ∀ s, IntervalIntegrable (fun t => ‖A s t‖^2) volume a b ∧
      (∫ t in a..b, ‖A s t‖^2) ≤ J)
    (hB : ∀ s, IntervalIntegrable (fun t => ‖B s t‖^2) volume a b ∧
      (∫ t in a..b, ‖B s t‖^2) ≤ J)
    (hD : ∀ s t, t ∈ Icc a b → ‖D s t‖ ≤ C)
    (hpoint : ∀ t ∈ Icc a b, ‖f t‖ ≤ E*
      ‖∑ s, α s*(A s t*B s t*D s t)‖) :
    ‖∫ t in a..b, f t‖ ≤ E*C*J*(∑ s, ‖α s‖) := by
  let g (s : S) (t : ℝ) := (E*C*‖α s‖/2)*(‖A s t‖^2+‖B s t‖^2)
  have hg (s : S) : IntervalIntegrable (g s) volume a b :=
    ((hA s).1.add (hB s).1).const_mul _
  have hmaj (t : ℝ) (ht : t ∈ Icc a b) : ‖f t‖ ≤ ∑ s, g s t := by
    refine (hpoint t ht).trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hE) |>.trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro s _
    simp only [g,norm_mul]
    calc
      _ ≤ E*(‖α s‖*(‖A s t‖*‖B s t‖*C)) := by gcongr; exact hD s t ht
      _ = (E*C*‖α s‖)*(‖A s t‖*‖B s t‖) := by ring
      _ ≤ (E*C*‖α s‖)*((‖A s t‖^2+‖B s t‖^2)/2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [sq_nonneg (‖A s t‖-‖B s t‖)]
      _ = _ := by ring
  have hfun : (∑ s : S, g s) = (fun t => ∑ s, g s t) := by
    funext t
    rw [Finset.sum_apply]
  have hgi : IntervalIntegrable (fun t => ∑ s, g s t) volume a b := by
    rw [← hfun]
    exact IntervalIntegrable.sum (univ : Finset S) (fun s _ => hg s)
  have h := (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab hf.norm hgi hmaj)
  refine h.trans ?_
  rw [intervalIntegral.integral_finsetSum (fun s _ => hg s),Finset.mul_sum]
  apply sum_le_sum
  intro s _
  simp only [g]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hA s).1 (hB s).1]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hA s).2 (hB s).2)
    (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
private theorem block_difference :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  let logIndex (A : ℝ) (n : ℕ) : ℕ := ⌊A * Real.log (n : ℝ)⌋₊
  let intervalIndicator {N : ℕ} [NeZero N] (m : ℕ) (v : ZMod N) : ℂ := if v.val < m then 1 else 0
  let scale (N : ℕ) : ℝ := 4*(N:ℝ)^4
  let rank (N i : ℕ) : ℕ := logIndex (scale N) (i+1)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  let gridLo (N i : ℕ) : ZMod (period N) := (offset N-rank N i:ℕ)
  let gridHi (N i : ℕ) : ZMod (period N) := (rank N i:ℕ)
  let fourierCoeff {P : ℕ} [NeZero P] (m : ℕ) (k : ZMod P) : ℂ :=
    (P:ℂ)⁻¹ * ZMod.dft (intervalIndicator m) k
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  let Mode (N : ℕ) := Unit ⊕ (ZMod (period N) ⊕ (ZMod (period N) × ZMod (period N)))
  let weights (N m : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 2) (Sum.elim
      (fun k => -fourierCoeff m k)
      (fun p => -fourierCoeff (offset N+1) p.1*fourierCoeff (offset N+1) p.2))
  let firstPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.1*gridLo N i)))
  let secondPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridHi N i))
      (fun p => ZMod.stdAddChar (p.2*gridLo N i)))
  let thirdPhase (N : ℕ) (i : ℕ) : Mode N → ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim
      (fun k => ZMod.stdAddChar (k*gridLo N i))
      (fun p => ZMod.stdAddChar (p.1*gridHi N i)*ZMod.stdAddChar (p.2*gridHi N i)))
  let complexSum (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (fun x => ¬inside T x),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let difference (T t : ℝ) : ℝ :=
    ((rotation t-leading t)*inner T (cutoff t) t).re
  ∀ {T a b : ℝ} (ha : 16 ≤ a) (hL : 1 ≤ Real.log a)
    (hab : a ≤ b) (hbT : b ≤ T) (hba : b ≤ 2*a),
  ‖∫ t in a..b, difference T t‖ ≤
    (15000000:ℝ)*a*(Real.log a^8*Real.sqrt (Real.log a)) := by
  intro line rotation coef cutoff box entry inside unitPhase leading logIndex intervalIndicator scale rank offset period gridLo gridHi fourierCoeff path Mode weights firstPhase secondPhase thirdPhase complexSum inner difference T a b ha hL hab hbT hba
  have rewrite_first_norm : ∀ (N i : ℕ) (p : Mode N), ‖firstPhase N i p‖ = 1 := MixedCubicFourierExpansion.first_norm
  have rewrite_second_norm : ∀ (N i : ℕ) (p : Mode N), ‖secondPhase N i p‖ = 1 := MixedCubicFourierExpansion.second_norm
  have rewrite_third_norm : ∀ (N i : ℕ) (p : Mode N), ‖thirdPhase N i p‖ = 1 := MixedCubicFourierExpansion.third_norm
  have rewrite_inner_eq : ∀ (T : ℝ) (n : ℕ) (t : ℝ), let p := path (fun _ => (1:ℂ)) n t
    inner T n t = p*p*conj p-complexSum T n t := MixedCubicRotationTransfer.inner_eq
  have rewrite_entry_le_iff_mem : ∀ {x : (ℕ × ℕ × ℕ)} {t : ℝ} (ht : 0 ≤ t), entry x ≤ t ↔ x ∈ box (cutoff t) := MixedCubicTimeIntegral.entry_le_iff_mem
  let N := cutoff b
  let L := Real.log a
  let J := (b-a+4*N*(1+Real.log N))*(1+Real.log N)^4
  let M := 24*Real.sqrt (N:ℝ)*(1+Real.log N)
  let E := 5/a
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := ha₀.trans hab
  have hT₀ : 0 ≤ T := hb₀.trans hbT
  have hN : 1 ≤ N := by
    unfold N cutoff
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hpi := Real.pi_lt_four
    push_cast
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hNr : (N:ℝ) ≤ a := by
    exact (Nat.floor_le (show 0 ≤ b/(2*Real.pi) by positivity)).trans
      ((div_le_iff₀ (by positivity)).mpr
        (hba.trans (by nlinarith [Real.pi_gt_three])))
  have hJ : 0 ≤ J := by
    have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    unfold J
    positivity [sub_nonneg.mpr hab]
  have hM : 0 ≤ M := by
    have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    unfold M
    positivity
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨m,hm,hexp⟩ := sample_expansion (N := N) hT₀
  let S := Unit ⊕ Mode N
  let α : S → ℂ := Sum.elim (fun _ => 1) (fun p => -weights N m p)
  let d₁ : S → ℕ → ℂ := Sum.elim (fun _ _ => 1) (fun p i => firstPhase N i p)
  let d₂ : S → ℕ → ℂ := Sum.elim (fun _ _ => 1) (fun p i => secondPhase N i p)
  let d₃ : S → ℕ → ℂ := Sum.elim (fun _ _ => 1) (fun p i => conj (thirdPhase N i p))
  have hd₁ (s : S) (i : ℕ) : ‖d₁ s i‖ ≤ 1 := by
    cases s <;> simp [d₁,rewrite_first_norm]
  have hd₂ (s : S) (i : ℕ) : ‖d₂ s i‖ ≤ 1 := by
    cases s <;> simp [d₂,rewrite_second_norm]
  have hd₃ (s : S) (i : ℕ) : ‖d₃ s i‖ ≤ 1 := by
    cases s <;> simp [d₃,rewrite_third_norm]
  let F₁ (s : S) (t : ℝ) := path (d₁ s) (cutoff t) t
  let F₂ (s : S) (t : ℝ) := path (d₂ s) (cutoff t) t
  let F₃ (s : S) (t : ℝ) := conj (path (d₃ s) (cutoff t) t)
  have hcut (t : ℝ) (ht : t ∈ Icc a b) : cutoff t ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (by positivity))
  let firstPoly (n : ℕ) (p : Mode N) (t : ℝ) := path (fun i => firstPhase N i p) n t
  let secondPoly (n : ℕ) (p : Mode N) (t : ℝ) := path (fun i => secondPhase N i p) n t
  let thirdPoly (n : ℕ) (p : Mode N) (t : ℝ) := conj (path (fun i => conj (thirdPhase N i p)) n t)
  have hexp' (n : ℕ) (hn : n ≤ N) (t : ℝ) (h : ∀ x ∈ box n, entry x ≤ T) :
      complexSum T n t =
        ∑ p : Mode N, weights N m p*(firstPoly n p t*secondPoly n p t*thirdPoly n p t) :=
    hexp n hn t h
  have heq (t : ℝ) (ht : t ∈ Icc a b) :
      inner T (cutoff t) t = ∑ s : S, α s*(F₁ s t*F₂ s t*F₃ s t) := by
    rw [rewrite_inner_eq,hexp' _ (hcut t ht) t
      (fun x hx => ((rewrite_entry_le_iff_mem (ha₀.trans ht.1)).mpr hx).trans (ht.2.trans hbT))]
    conv_rhs => rw [Fintype.sum_sum_type]
    simp only [α,F₁,F₂,F₃,d₁,d₂,d₃,firstPoly,secondPoly,thirdPoly,Sum.elim_inl,Sum.elim_inr, one_mul,
      neg_mul,Finset.sum_neg_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_nsmul,
      sub_eq_add_neg]
  have hbound := weighted_product_bound (A := F₁) (B := F₂) (D := F₃)
    hab hM hE (difference_integrable T a b)
    (fun s => path_square (N := N) ha₀ hab le_rfl (hd₁ s))
    (fun s => path_square (N := N) ha₀ hab le_rfl (hd₂ s))
    (fun s t ht => by
      unfold F₃
      rw [norm_conj]
      exact path_mass (hcut t ht) (hd₃ s) t)
    (α := α)
    (fun t ht => by
      rw [← heq t ht]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((rotation_error (show 0 < t by linarith [ht.1])).trans
          (div_le_div_of_nonneg_left (by norm_num) (by linarith) ht.1)) (norm_nonneg _))
  let K := 2+(2+Real.log (period N))+(2+Real.log (period N))^2

  have hL₀ : 0 ≤ L := le_trans zero_le_one hL
  have hn₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hLog : 1+Real.log (N:ℝ) ≤ 2*L := by linarith [Real.log_le_log hn₀ hNr]
  have hLog₀ : 0 ≤ 1+Real.log (N:ℝ) := by linarith [Real.log_nonneg hn₁]
  have hp₀ : 1 ≤ (period N:ℝ) := by
    exact_mod_cast (show 1 ≤ period N by unfold period; omega)
  have hp : (period N:ℝ) ≤ 13*(N:ℝ)^5 := by
    unfold period offset
    push_cast
    nlinarith only [one_le_pow₀ hn₁ (n := 5)]
  have hlogp : 2+Real.log (period N:ℝ) ≤ 20*L := by
    have h := Real.log_le_log (by linarith : 0 < (period N:ℝ)) hp
    rw [Real.log_mul (by norm_num : (13:ℝ) ≠ 0) (by positivity : (N:ℝ)^5 ≠ 0),
      Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (show 0 < (13:ℝ) by norm_num)
    dsimp [L] at hLog hL ⊢
    norm_num at h hh
    linarith only [h,hh,hLog,hL]
  have hK : 1+K ≤ 423*L^2 := by
    have hlog₀ : 0 ≤ 2+Real.log (period N:ℝ) := by linarith [Real.log_nonneg hp₀]
    have hs := pow_le_pow_left₀ hlog₀ hlogp 2
    have hl := mul_nonneg hL₀ (sub_nonneg.mpr (show 1 ≤ L from hL))
    unfold K
    nlinarith only [hs,hlogp,hl,hL]
  have hmα : (∑ s : S, ‖α s‖) ≤ 423*L^2 := by
    apply le_trans _ hK
    rw [Fintype.sum_sum_type]
    simp only [α,Sum.elim_inl,Sum.elim_inr,norm_one,norm_neg,
      Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_nsmul]
    exact add_le_add_right (mass_bound hm) 1
  have hsqrt : Real.sqrt (N:ℝ) ≤ a :=
    (Real.sqrt_le_sqrt hNr).trans (by
      have hs := Real.sq_sqrt ha₀
      have hn := Real.one_le_sqrt.mpr (show 1 ≤ a by linarith)
      nlinarith only [hs,hn,mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hn)])
  have hEM : E*M ≤ 240*L := by
    unfold E M
    rw [show 5/a*(24*Real.sqrt N*(1+Real.log N)) =
      (5*(24*Real.sqrt N*(1+Real.log N)))/a by ring]
    apply (div_le_iff₀ (show 0<a by linarith)).mpr
    have hmul := mul_le_mul hsqrt hLog hLog₀ ha₀
    nlinarith only [hmul]
  have hJb : J ≤ 144*a*L^5 := by
    have h := mul_le_mul hNr hLog hLog₀ ha₀
    have hd : b-a+4*N*(1+Real.log N) ≤ 9*a*L := by
      linarith only [h,hba,le_mul_of_one_le_right ha₀ hL]
    unfold J
    refine (mul_le_mul hd (pow_le_pow_left₀ hLog₀ hLog 4)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have hL8 : 0 ≤ 15000000*a*L^8 := by positivity
  refine hbound.trans ((mul_le_mul (mul_le_mul hEM hJb hJ (by positivity)) hmα
    (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).trans ?_)
  have hsL : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hbnd : 240*L*(144*a*L^5)*(423*L^2) ≤ 15000000*a*L^8 := by
    rw [show 240*L*(144*a*L^5)*(423*L^2) = 14618880*a*L^8 by ring]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL₀ _)
    exact mul_le_mul_of_nonneg_right (by norm_num) ha₀
  exact hbnd.trans ((le_mul_of_one_le_right hL8 hsL).trans_eq (by dsimp [L]; ring))

set_option maxHeartbeats 800000 in
theorem difference_limit :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let difference (T t : ℝ) : ℝ :=
    ((rotation t-leading t)*inner T (cutoff t) t).re
  Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, difference T t)/(T*Real.log T^9)) atTop (𝓝 0) := by
  intro line rotation coef cutoff box inside unitPhase leading divWeight inner difference
  have rewrite_gamma_norm : ∀ (t : ℝ), ‖rotation t‖ = 1 := MixedCubicRotationTransfer.gamma_norm
  have rewrite_leading_norm : ∀ (t : ℝ), ‖leading t‖ = 1 := MixedCubicRotationTransfer.leading_norm
  let A := max (16:ℝ) (Real.exp 1)
  let N := cutoff A
  let C := ∑ x ∈ box N, divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  have hA : 16 ≤ A := le_max_left _ _
  have hA₀ : 0 ≤ A := by linarith
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by unfold divWeight; positivity)
  have hi (T : ℝ) : ‖∫ t in (0:ℝ)..A, difference T t‖ ≤ A*(2*C) := by
    have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) A) : ‖difference T t‖ ≤ 2*C := by
      have hn : cutoff t ≤ N :=
        Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (by positivity))
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      have h := norm_sub_le (rotation t) (leading t)
      rw [rewrite_gamma_norm,rewrite_leading_norm] at h
      exact mul_le_mul (show ‖rotation t-leading t‖ ≤ 2 by linarith only [h])
        (inner_norm_bounded hn) (norm_nonneg _) (by norm_num)
    have h := (intervalIntegral.norm_integral_le_integral_norm hA₀).trans
      (intervalIntegral.integral_mono_on hA₀ (difference_integrable T 0 A).norm
        intervalIntegrable_const hb)
    rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have hA₁ : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 16).trans hA
  have hK₀ : 0 ≤ A*(2*C) := mul_nonneg hA₀ (mul_nonneg (by norm_num) hC)
  have hInt (T a b : ℝ) : IntervalIntegrable (difference T) volume a b :=
    difference_integrable T a b
  refine MixedCubicDyadic.normalized_parametric_integral (f := difference)
    (A := A) (C := 15000000) (K := A*(2*C)) hA₁ (by norm_num) hK₀
    hInt (fun T _ => hi T) ?_
  intro T a b ha hab hbT hba
  have hExp : Real.exp 1 ≤ a := (le_max_right (16:ℝ) _).trans ha
  have hL : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hExp
  exact block_difference (hA.trans ha) hL hab hbT hba

end
end MixedCubicRotationTransfer

end

section

/- The exact interior target and a separation of the stationary-phase
transfer from the discrete arithmetic estimate. -/

namespace MixedCubicInteriorTarget

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate Interval Topology Classical Nat
open MixedCubicTimeIntegral MixedCubicRotationTransfer
open MixedCubicRotationAsymptotic

noncomputable section

private theorem split_integral :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let difference (T t : ℝ) : ℝ :=
    ((rotation t-leading t)*inner T (cutoff t) t).re
  let leadingIntegral (T : ℝ) : ℝ :=
    ∫ t in (0:ℝ)..T, (leading t*inner T (cutoff t) t).re
  ∀ (T : ℝ),
  (∫ t in (0:ℝ)..T, projected (inside T) t) =
    leadingIntegral T+∫ t in (0:ℝ)..T, difference T t := by
  intro line rotation coef cutoff box inside term projected unitPhase leading inner difference leadingIntegral T
  have rewrite_difference_integrable : ∀ (T a b : ℝ), IntervalIntegrable (difference T) volume a b := MixedCubicRotationTransfer.difference_integrable
  have rewrite_inner_projected : ∀ (T t : ℝ), projected (inside T) t = (rotation t*inner T (cutoff t) t).re := MixedCubicRotationTransfer.inner_projected
  have rewrite_projected_integrable : ∀ (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (A B : ℝ), IntervalIntegrable (projected P) volume A B := MixedCubicTimeIntegral.projected_integrable
  have hEq (t : ℝ) : (leading t*inner T (cutoff t) t).re =
      projected (inside T) t-difference T t := by
    rw [rewrite_inner_projected]; try simp only [difference]; rw [sub_mul]; rw [Complex.sub_re]
    ring
  unfold leadingIntegral
  simp_rw [hEq]
  rw [intervalIntegral.integral_sub (rewrite_projected_integrable _ _ _) (rewrite_difference_integrable _ _ _)]
  ring

theorem from_leading :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let difference (T t : ℝ) : ℝ :=
    ((rotation t-leading t)*inner T (cutoff t) t).re
  let momentScale (T : ℝ) : ℝ :=
    (T*Real.log T^9)*(RiemannZetaMoments.arithmeticFactor 3/9!)
  let leadingIntegral (T : ℝ) : ℝ :=
    ∫ t in (0:ℝ)..T, (leading t*inner T (cutoff t) t).re
  ∀ (h : Tendsto (fun T => leadingIntegral T/momentScale T) atTop (𝓝 7)),
  OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H1 := by
  intro line rotation coef cutoff box inside term projected unitPhase leading inner difference momentScale leadingIntegral h
  have rewrite_split_integral : ∀ (T : ℝ), (∫ t in (0:ℝ)..T, projected (inside T) t) =
      leadingIntegral T+∫ t in (0:ℝ)..T, difference T t := MixedCubicInteriorTarget.split_integral
  let k := RiemannZetaMoments.arithmeticFactor 3/(9!:ℝ)
  have hδ := difference_limit.div_const k
  rw [zero_div] at hδ
  have ht := h.add hδ
  rw [add_zero] at ht
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H1
  dsimp only
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hx := exchange_cutoff (inside T) hT
  rw [div_div]
  change leadingIntegral T/momentScale T+(∫ t in (0:ℝ)..T, difference T t)/momentScale T = _
  rw [← add_div,← rewrite_split_integral,← hx]

theorem from_stationary :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let saddle (x : (ℕ × ℕ × ℕ)) : ℝ :=
    (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) / ((x.2.2+1 : ℕ) : ℝ)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
  let leading (t : ℝ) : ℂ :=
    unitPhase (t*Real.log (t/(2*Real.pi))-t-Real.pi/4)
  let inner (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (inside T),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  let momentScale (T : ℝ) : ℝ :=
    (T*Real.log T^9)*(RiemannZetaMoments.arithmeticFactor 3/9!)
  let leadingIntegral (T : ℝ) : ℝ :=
    ∫ t in (0:ℝ)..T, (leading t*inner T (cutoff t) t).re
  let stationarySum (T : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff T)).filter (inside T),
      2*Real.pi/((x.2.2+1:ℕ):ℝ)*
        (x.1+1).divisors.card*(x.2.1+1).divisors.card*(x.2.2+1).divisors.card*
          Real.cos (saddle x)
  ∀ (hApprox : Tendsto (fun T => (leadingIntegral T-stationarySum T)/momentScale T) atTop (𝓝 0))
    (hSum : Tendsto (fun T => stationarySum T/momentScale T) atTop (𝓝 7)),
  OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H1 := by
  intro line coef cutoff box saddle inside unitPhase leading inner momentScale leadingIntegral stationarySum hApprox hSum
  apply from_leading
  have h := hApprox.add hSum
  rw [zero_add] at h
  apply h.congr
  intro T
  rw [← add_div,sub_add_cancel]

end
end MixedCubicInteriorTarget

end

open Complex Filter
open scoped Classical ComplexConjugate Interval Nat Topology

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H1_R1

noncomputable section

/- Stationary phase with the moving divisor cutoff and the upper time endpoint. -/
def H1 : Prop :=
  let scale (T : ℝ) := T * Real.log T ^ 9 * (RiemannZetaMoments.arithmeticFactor 3 / 9!)
  let cut (T : ℝ) := ⌊T / (2 * Real.pi)⌋₊
  let box (N : ℕ) := (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let inside (T : ℝ) (x : ℕ × ℕ × ℕ) :=
    x.2.2 ≤ min x.1 x.2.1 ∧
    (2 * Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let saddle (x : ℕ × ℕ × ℕ) := 2 * Real.pi *
    ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) / ((x.2.2+1 : ℕ) : ℝ)
  let stationary (T : ℝ) :=
    ∑ x ∈ (box (cut T)).filter (inside T),
      2 * Real.pi / ((x.2.2+1 : ℕ) : ℝ) *
      (x.1+1).divisors.card * (x.2.1+1).divisors.card * (x.2.2+1).divisors.card *
      Real.cos (saddle x)
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    (i+1).divisors.card * ((i+1 : ℕ) : ℂ) ^ (-((1/2 : ℂ) + Complex.I * t))
  let rot (t : ℝ) := Complex.exp (Complex.I *
    (t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ))
  let integral (T : ℝ) :=
    ∫ t in (0 : ℝ)..T, (rot t * ∑ x ∈ (box (cut t)).filter (inside T),
      coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  Tendsto (fun T => (integral T - stationary T) / scale T) atTop (𝓝 0)

/- The signed divisor sum differs from its additive-divisor pole by lower order. -/
def H2 : Prop :=
  let scale (T : ℝ) := T * Real.log T ^ 9 * (RiemannZetaMoments.arithmeticFactor 3 / 9!)
  let cut (T : ℝ) := ⌊T / (2 * Real.pi)⌋₊
  let box (N : ℕ) := (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let inside (T : ℝ) (x : ℕ × ℕ × ℕ) :=
    x.2.2 ≤ min x.1 x.2.1 ∧
    (2 * Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let saddle (x : ℕ × ℕ × ℕ) := 2 * Real.pi *
    ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) / ((x.2.2+1 : ℕ) : ℝ)
  let stationary (T : ℝ) :=
    ∑ x ∈ (box (cut T)).filter (inside T),
      2 * Real.pi / ((x.2.2+1 : ℕ) : ℝ) *
      (x.1+1).divisors.card * (x.2.1+1).divisors.card * (x.2.2+1).divisors.card *
      Real.cos (saddle x)
  let pole (T : ℝ) :=
    let N := ⌊T / (2 * Real.pi)⌋₊
    ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 b,
      let q : ℝ := (c / Nat.gcd b c : ℕ)
      2 * Real.pi * b.divisors.card * c.divisors.card / ((c : ℝ) * q) *
        (∫ a in (c : ℝ)..(T / (2 * Real.pi) * c / b), Real.log a - 2 * Real.log q)
  Tendsto (fun T => (stationary T - pole T) / scale T) atTop (𝓝 0)

/- Leading coefficient of the real pole density with the exact saddle domain. -/
def H3 : Prop :=
  let scale (T : ℝ) := T * Real.log T ^ 9 * (RiemannZetaMoments.arithmeticFactor 3 / 9!)
  let pole (T : ℝ) :=
    let N := ⌊T / (2 * Real.pi)⌋₊
    ∑ b ∈ Finset.Icc 1 N, ∑ c ∈ Finset.Icc 1 b,
      let q : ℝ := (c / Nat.gcd b c : ℕ)
      2 * Real.pi * b.divisors.card * c.divisors.card / ((c : ℝ) * q) *
        (∫ a in (c : ℝ)..(T / (2 * Real.pi) * c / b), Real.log a - 2 * Real.log q)
  Tendsto (fun T => pole T / scale T) atTop (𝓝 7)

theorem main : H1 → H2 → H3 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H1 := by
  intro h₁ h₂ h₃
  apply MixedCubicInteriorTarget.from_stationary
  · exact h₁
  · unfold H2 at h₂
    unfold H3 at h₃
    dsimp only at h₂ h₃
    have h := h₂.add h₃
    rw [zero_add] at h
    apply h.congr
    intro T
    rw [← add_div, sub_add_cancel]

end

end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H1_R1
