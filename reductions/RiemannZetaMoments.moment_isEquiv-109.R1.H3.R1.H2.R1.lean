import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mixed-cubic contribution outside the stationary range

On each dyadic block, freeze the divisor cutoff in a Gaussian window of width
proportional to `sqrt (X * log X)`. The two exterior ranges allow opposite
vertical contour shifts using the exact Gamma factor. The Gaussian truncation,
averaging over the centers, and summation of the dyadic estimates are proved here.

A finite Fourier expansion and a divisor mean square bound the cutoff change.
The remaining inputs are short absolute moments of the lower and upper exterior
sums, with the divisor cutoff fixed at the left endpoint.
-/
-- Credit: @zainhash
section

namespace MixedCubicGeometry

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A positive saddle below the activation point if the conjugated index is larger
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

omit [Field R] [IsStrictOrderedRing R] in
theorem cutoff_box {a b c M : R} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    max a (max b c) ≤ M :=
  max_le ha (max_le hb hc)

/-- The upper exterior condition already forces the conjugated index to be the
smallest. Thus there is no subtraction of an overlapping region. -/
theorem upper_exterior_implies_smallest {a b c M : R} (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hbox : max a (max b c) ≤ M)
    (h : M < a*b/c) : c ≤ min a b :=
  (saddle_ge_activation hc ha hb).mp (hbox.trans h.le)

omit [IsStrictOrderedRing R] in
theorem complement_partition {a b c M : R} :
    (¬ (c ≤ min a b ∧ a*b/c ≤ M)) ↔ min a b < c ∨ M < a*b/c := by
  rw [not_and_or, not_le, not_le]

theorem exterior_disjoint {a b c M : R} (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hbox : max a (max b c) ≤ M) :
    ¬ (min a b < c ∧ M < a*b/c) :=
  fun h => h.1.not_ge (upper_exterior_implies_smallest hc ha hb hbox h.2)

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

/-- The sharp activation condition is exactly the interval restriction in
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

namespace MixedCubicDyadic

open Filter MeasureTheory Set
open scoped Interval Topology

/-- The integrand may depend on the upper limit. Bounds are required only for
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

/- Transfer to the exact mixed-cubic reduction hypothesis. -/

namespace MixedCubicTarget

open MixedCubicTimeIntegral Filter Set MeasureTheory
open scoped Topology Interval Classical Nat

/-- Initial compact height interval, uniformly in the exterior cutoff. -/
theorem initial_bound :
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
  ∀ {A : ℝ} (hA : 0 ≤ A),
  ∃ K ≥ 0, ∀ (P : (ℕ × ℕ × ℕ) → Prop) (dec : DecidablePred P),
      ‖∫ t in 0..A, @projected P dec t‖ ≤ K := by
  intro line rotation coef cutoff box entry term contribution projected A hA
  have rewrite_exchange_cutoff : ∀ (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] {T : ℝ} (hT : 0 ≤ T), (∑ x ∈ (box (cutoff T)).filter P, contribution T x) =
      ∫ t in (0:ℝ)..T, projected P t := MixedCubicTimeIntegral.exchange_cutoff
  let S := box (cutoff A)
  let g (x : (ℕ × ℕ × ℕ)) := ∫ t in (Ici (entry x) ∩ Ioc 0 A), term x t
  let K := ∑ x ∈ S, ‖g x‖
  refine ⟨K, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun P dec => ?_⟩
  rw [← @rewrite_exchange_cutoff P dec A hA]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

set_option maxHeartbeats 1000000 in
theorem target_from_dyadic :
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
  ∀ {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hloc : ∀ T a b, A ≤ a → a ≤ b → b ≤ T → b ≤ 2*a →
      ‖∫ t in a..b, @projected (fun x => ¬inside T x) (Classical.decPred _) t‖ ≤
        C*a*(Real.log a^8*Real.sqrt (Real.log a))),
  OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2 := by
  intro line rotation coef cutoff box inside term projected A C hA hC hloc
  classical
  obtain ⟨K,hK,hInit⟩ := initial_bound (show 0 ≤ A from zero_le_one.trans hA)
  let f (T t : ℝ) := @projected (fun x => ¬inside T x) (Classical.decPred _) t
  have hi (T a b : ℝ) : IntervalIntegrable (f T) volume a b :=
    @projected_integrable (fun x => ¬inside T x) (Classical.decPred _) a b
  have htend := MixedCubicDyadic.normalized_parametric_integral hA hC hK hi
    (fun T _ => hInit (fun x => ¬inside T x) (Classical.decPred _)) hloc
  let k := RiemannZetaMoments.arithmeticFactor 3 / (9! : ℝ)
  have hc := htend.div_const k
  rw [zero_div] at hc
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2
  dsimp only
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have he := @exchange_cutoff (fun x => ¬inside T x) (Classical.decPred _) T hT
  rw [div_div]
  change (∫ t in 0..T, f T t)/(T*Real.log T^9*k) = _
  dsimp only [f]
  rw [← he]
  congr 1
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_filter]
    rfl
  · intro x hx
    rfl

end MixedCubicTarget

end

section

open Complex MeasureTheory Set Filter Topology

namespace CubicGamma

theorem unit_quadrature {g d w : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (hd : Continuous d) (hw : Continuous w) (h : ∀ x, |d x| ≤ w x) (x : ℝ) :
    g x ≤ (∫ v in x..x + 1, g v) + ∫ v in x..x + 1, w v := by
  have hxy : x ≤ x + 1 := by linarith
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hn (t : ℝ) : 0 ≤ w t := (abs_nonneg _).trans (h t)
  have hpoint (t : ℝ) (ht : t ∈ Icc x (x + 1)) :
      g x ≤ g t + ∫ v in x..x + 1, w v := by
    have hft : (∫ v in x..t, d v) = g t - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) (hd.intervalIntegrable _ _)
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1 ((hd.neg).intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) (fun v _ => (neg_le_abs _).trans (h v))
    change (∫ v in x..t, -d v) ≤ ∫ v in x..t, w v at hm
    rw [intervalIntegral.integral_neg, hft] at hm
    have hmono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall hn) (hw.intervalIntegrable (μ := volume) x (x + 1))
    linarith
  have hcmp := intervalIntegral.integral_mono_on (μ := volume) hxy intervalIntegrable_const
    (hgcont.intervalIntegrable _ _ |>.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hgcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    show x + 1 - x = 1 by ring, one_smul, one_smul] at hcmp
  exact hcmp

theorem sum_quadrature {g d w : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x)
    (hd : Continuous d) (hw : Continuous w) (h : ∀ x, |d x| ≤ w x) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, g (x + k)) ≤
      (∫ v in x..x + n, g v) + ∫ v in x..x + n, w v := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x (x + n))
        (hc.intervalIntegrable (x + n) (x + n + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable x (x + n))
        (hw.intervalIntegrable (x + n) (x + n + 1))]
    linarith only [ih, unit_quadrature hg hd hw h (x + n)]

theorem rational_log_quadrature {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (x + k) / ((x + k) ^ 2 + b ^ 2)) ≤
      (Real.log ((x + n)^2 + b^2) - Real.log (x^2 + b^2)) / 2 + Real.pi / b := by
  let g : ℝ → ℝ := fun t => t / (t ^ 2 + b ^ 2)
  let d : ℝ → ℝ := fun t => (b ^ 2 - t ^ 2) / (t ^ 2 + b ^ 2) ^ 2
  let w : ℝ → ℝ := fun t => (t ^ 2 + b ^ 2)⁻¹
  have hp (t : ℝ) : 0 < t ^ 2 + b ^ 2 := by positivity
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have ht := (hasDerivAt_id t).div
      (((hasDerivAt_id t).pow 2).add_const (b ^ 2)) (hp t).ne'
    have hv : HasDerivAt (fun v : ℝ => v / (v ^ 2 + b ^ 2))
        (((t ^ 2 + b ^ 2) - t * (2 * t)) / (t ^ 2 + b ^ 2) ^ 2) t := by
      simpa [Pi.div_def, id] using ht
    have he : t ^ 2 + b ^ 2 - t * (2 * t) = b ^ 2 - t ^ 2 := by ring
    rwa [he] at hv
  have hd : Continuous d := by
    dsimp only [d]
    exact (by fun_prop : Continuous fun t : ℝ => b ^ 2 - t ^ 2).div
      (by fun_prop) (fun t => pow_ne_zero _ (hp t).ne')
  have hw : Continuous w := (by fun_prop : Continuous fun t : ℝ => t ^ 2 + b ^ 2).inv₀
    fun t => (hp t).ne'
  have hdom (t : ℝ) : |d t| ≤ w t := by
    dsimp only [d, w]
    rw [abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + b ^ 2) ^ 2)]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      |b ^ 2 - t ^ 2| ≤ t ^ 2 + b ^ 2 := by
        have h := abs_sub (b ^ 2) (t ^ 2)
        rw [abs_of_nonneg (sq_nonneg b), abs_of_nonneg (sq_nonneg t), add_comm] at h
        exact h
      _ = (t ^ 2 + b ^ 2)⁻¹ * (t ^ 2 + b ^ 2) ^ 2 := by
        field_simp
  have hgInt : (∫ v in x..x + n, g v) =
      (Real.log ((x + n) ^ 2 + b ^ 2) - Real.log (x ^ 2 + b ^ 2)) / 2 := by
    let F : ℝ → ℝ := fun v => Real.log (v ^ 2 + b ^ 2) / 2
    have hF (v : ℝ) : HasDerivAt F (g v) v := by
      have hv := (((hasDerivAt_id v).pow 2).add_const (b ^ 2)).log (hp v).ne'
      have he : (2 * v / (v ^ 2 + b ^ 2)) / 2 = g v := by
        dsimp [g]
        ring
      rw [← he]
      simpa [F, id] using hv.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v)
      ((continuous_iff_continuousAt.mpr fun v => (hg v).continuousAt).intervalIntegrable _ _)]
    dsimp [F]
    ring
  have hwInt : (∫ v in x..x + n, w v) =
      (Real.arctan ((x + n) / b) - Real.arctan (x / b)) / b := by
    let F : ℝ → ℝ := fun v => Real.arctan (v / b) / b
    have hF (v : ℝ) : HasDerivAt F (w v) v := by
      have hv := (Real.hasDerivAt_arctan (v / b)).comp v ((hasDerivAt_id v).div_const b)
      have ht : 0 < 1 + (v / b) ^ 2 := by positivity
      have he : ((1 + (v / b) ^ 2)⁻¹ * (1 / b)) / b = w v := by
        dsimp [w]
        field_simp
        ring
      rw [← he]
      simpa [F, id, Function.comp_def, one_div] using hv.div_const b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) (hw.intervalIntegrable _ _)]
    dsimp [F]
    ring
  have hbnd : (∫ v in x..x + n, w v) ≤ Real.pi / b := by
    rw [hwInt]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [Real.arctan_lt_pi_div_two ((x + n) / b), Real.neg_pi_div_two_lt_arctan (x / b)]
  exact (sum_quadrature hg hd hw hdom x n).trans (by rw [hgInt]; gcongr)

theorem euler_log_norm {z : ℂ} {n : ℕ} (hz : z.im ≠ 0) (hn : 0 < n) :
    Real.log ‖GammaSeq z n‖ =
      z.re * Real.log n + Real.log n.factorial -
        ∑ k ∈ Finset.range (n + 1), Real.log ‖z + k‖ := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk (k : ℕ) : ‖z + k‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have hi := congrArg Complex.im he
    simpa using hz (by simpa using hi)
  have hp : (∏ k ∈ Finset.range (n + 1), ‖z + k‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hk k
  have hnP : ((n : ℝ) ^ z.re) ≠ 0 := (Real.rpow_pos_of_pos hn₀ _).ne'
  rw [GammaSeq, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn, norm_natCast, Complex.norm_prod,
    Real.log_div (mul_ne_zero hnP hfac) hp, Real.log_mul hnP hfac,
    Real.log_rpow hn₀, Real.log_prod (fun k _ => hk k)]

theorem log_norm_vertical (v b : ℝ) : Real.log ‖(⟨v, b⟩ : ℂ)‖ = Real.log (v ^ 2 + b ^ 2) / 2 := by
  have h := Real.log_pow ‖(⟨v, b⟩ : ℂ)‖ 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  change Real.log (v * v + b * b) = (2 : ℝ) * Real.log ‖(⟨v, b⟩ : ℂ)‖ at h
  simpa [pow_two] using (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith only [h] :
    Real.log ‖(⟨v, b⟩ : ℂ)‖ * 2 = Real.log (v * v + b * b))

theorem lognorm_secant {a c b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.log ‖(⟨c, b⟩ : ℂ) + k‖ - Real.log ‖(⟨a, b⟩ : ℂ) + k‖ =
      ∫ v in a..c, (v + k) / ((v + k) ^ 2 + b ^ 2) := by
  let F : ℝ → ℝ := fun v => Real.log ((v + k) ^ 2 + b ^ 2) / 2
  have hF (v : ℝ) : HasDerivAt F ((v + k) / ((v + k)^2 + b^2)) v := by
    have hl : HasDerivAt (fun t : ℝ => t + k) 1 v := by
      simpa [id] using (hasDerivAt_id v).add_const (k : ℝ)
    have hp : (v + k : ℝ) ^ 2 + b ^ 2 ≠ 0 := (by positivity : 0 < (v + k : ℝ) ^ 2 + b ^ 2).ne'
    have hl' := (((hl.pow 2).add_const (b ^ 2)).log hp).div_const 2
    have he : (2 * (v + k) / ((v + k)^2 + b^2)) / 2 = (v + k) / ((v + k)^2 + b^2) := by ring
    rw [← he]
    simpa [F] using hl'
  have hf : Continuous (fun v : ℝ => (v + k) / ((v + k)^2 + b^2)) :=
    (by fun_prop : Continuous fun v : ℝ => v + k).div (by fun_prop) (fun v => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) (hf.intervalIntegrable _ _)]
  have hm (v : ℝ) : (⟨v, b⟩ : ℂ) + k = ⟨v + k, b⟩ := by
    apply Complex.ext <;> simp
  simp_rw [hm, log_norm_vertical, F]

theorem log_gamma_ratio_bound {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    Real.log ‖Gamma (⟨a - u, b⟩ : ℂ)‖ - Real.log ‖Gamma (⟨a + u, b⟩ : ℂ)‖ ≤
      -2 * u * Real.log b + 2 * u * (Real.pi / b) := by
  let L : ℂ := ⟨a - u, b⟩
  let R : ℂ := ⟨a + u, b⟩
  let K : ℝ := 1 + |a| + u + b
  let G (n : ℕ) := Real.log ‖GammaSeq L n‖ - Real.log ‖GammaSeq R n‖
  let U (n : ℕ) := -2 * u * Real.log b + 2 * u * (Real.pi / b) + 2 * u * Real.log (((n : ℝ) + K) / n)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs₀ (z : ℂ) (hz : z.im = b) : Gamma z ≠ 0 := by
    apply Gamma_ne_zero
    intro n he
    have h := congrArg Complex.im he
    rw [hz] at h
    simp at h
    linarith
  have hseq (z : ℂ) (hz : z.im = b) :
      Tendsto (fun n => Real.log ‖GammaSeq z n‖) atTop (𝓝 (Real.log ‖Gamma z‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr (hs₀ z hz))).tendsto.comp (GammaSeq_tendsto_Gamma z).norm
  have hG : Tendsto G atTop (𝓝 (Real.log ‖Gamma L‖ - Real.log ‖Gamma R‖)) :=
    (hseq L rfl).sub (hseq R rfl)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + K) / n) atTop (𝓝 1) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hn := tendsto_inv_atTop_zero.comp hcast
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hn.const_mul K)
    apply (show Tendsto (fun n : ℕ => 1 + K * (n : ℝ)⁻¹) atTop (𝓝 1) by simpa using ht).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    field_simp
  have hU : Tendsto U atTop (𝓝 (-2 * u * Real.log b + 2 * u * (Real.pi / b))) := by
    have hh := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (2 * u)
    simpa [U] using (tendsto_const_nhds (x := -2 * u * Real.log b + 2 * u * (Real.pi / b))).add hh
  apply le_of_tendsto_of_tendsto hG hU
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : G n = -2 * u * Real.log n +
      ∑ k ∈ Finset.range (n + 1), (Real.log ‖R + k‖ - Real.log ‖L + k‖) := by
    dsimp only [G]
    rw [euler_log_norm (by simpa [L] using hb.ne') hn,
      euler_log_norm (by simpa [R] using hb.ne') hn, Finset.sum_sub_distrib]
    change _ = _
    dsimp [L, R]
    ring
  have haux : (∑ k ∈ Finset.range (n + 1), (Real.log ‖R + k‖ - Real.log ‖L + k‖)) ≤
      (2 * u) * (Real.log ((n : ℝ) + K) - Real.log b + Real.pi / b) := by
    have hab : a - u ≤ a + u := by linarith
    let f (k : ℕ) (v : ℝ) := (v + k) / ((v + k) ^ 2 + b ^ 2)
    have hf (k : ℕ) : Continuous (f k) :=
      (by fun_prop : Continuous fun v : ℝ => v + k).div
        (by fun_prop) (fun v => by positivity)
    simp_rw [L, R, lognorm_secant hb]
    change (∑ k ∈ Finset.range (n + 1), ∫ v in a - u..a + u, f k v) ≤ _
    rw [← intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable (a - u) (a + u))]
    have hi : IntervalIntegrable (fun v => ∑ k ∈ Finset.range (n + 1), f k v) volume (a-u) (a+u) := by
      have he : (fun v => ∑ k ∈ Finset.range (n + 1), f k v) = ∑ k ∈ Finset.range (n + 1), f k := by
        funext v
        rw [Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum _ (fun k _ => (hf k).intervalIntegrable _ _)
    have hh := intervalIntegral.integral_mono_on (μ := volume) hab hi
      (intervalIntegrable_const (c := Real.log ((n : ℝ) + K) - Real.log b + Real.pi / b))
      (fun v hv => by
        have hvb : |v + (n + 1 : ℕ)| ≤ (n : ℝ) + 1 + |a| + u := by
          have hv' : |v| ≤ |a| + u := by
            rw [abs_le]
            constructor <;> linarith [hv.1, hv.2, le_abs_self a, neg_abs_le a]
          exact (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ))]
            push_cast
            linarith)
        have hsq : (v + (n + 1 : ℕ)) ^ 2 + b ^ 2 ≤ ((n : ℝ) + K) ^ 2 := by
          have hcore := pow_le_pow_left₀ (abs_nonneg _) hvb 2
          rw [sq_abs] at hcore
          dsimp [K]
          nlinarith only [hcore, mul_nonneg hb.le (show 0 ≤ (n : ℝ) + 1 + |a| + u by positivity)]
        have hlog₁ := Real.log_le_log (show 0 < (v + (n + 1 : ℕ)) ^ 2 + b ^ 2 by positivity) hsq
        have hlog₂ := Real.log_le_log (sq_pos_of_pos hb) (show b ^ 2 ≤ v ^ 2 + b ^ 2 by nlinarith [sq_nonneg v])
        rw [Real.log_pow] at hlog₁ hlog₂
        norm_num only [Nat.cast_ofNat] at hlog₁ hlog₂
        have hquad := rational_log_quadrature hb v (n + 1)
        change (∑ k ∈ Finset.range (n + 1), f k v) ≤ _
        dsimp [f]
        linarith only [hquad, hlog₁, hlog₂])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    have hEq : a + u - (a - u) = 2 * u := by ring
    rw [hEq] at hh
    exact hh
  rw [hnorm]
  dsimp [U]
  rw [Real.log_div (by positivity : (n : ℝ) + K ≠ 0) hn₀.ne']
  linarith only [haux]

theorem gamma_ratio_bound {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    ‖Gamma (⟨a - u, b⟩ : ℂ) / Gamma (⟨a + u, b⟩ : ℂ)‖ ≤
      b ^ (-2 * u) * Real.exp (2 * u * (Real.pi / b)) := by
  have hnz (v : ℝ) : Gamma (⟨v, b⟩ : ℂ) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  rw [norm_div]
  apply (Real.log_le_log_iff (by positivity [norm_pos_iff.mpr (hnz (a - u)), norm_pos_iff.mpr (hnz (a + u))])
      (by positivity)).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr (hnz (a - u))) (norm_ne_zero_iff.mpr (hnz (a + u))),
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne', Real.log_rpow hb, Real.log_exp]
  exact log_gamma_ratio_bound hu hb

end CubicGamma

end

section

namespace MixedCubicGamma

open Complex MeasureTheory Set Filter Topology
open scoped Interval ComplexConjugate

/-- Reflect the quadrature grid, retaining its original endpoints. -/
theorem rational_log_quadrature_lower {b : ℝ} (hb : 0 < b) (v : ℝ) (n : ℕ) :
    (Real.log ((v+n)^2+b^2)-Real.log ((v-1)^2+b^2))/2-Real.pi/b ≤
      ∑ k ∈ Finset.range (n+1), (v+k)/((v+k)^2+b^2) := by
  let f (x : ℝ) := x/(x^2+b^2)
  have href : (∑ k ∈ Finset.range (n+1), f (-v-n+k)) =
      -(∑ k ∈ Finset.range (n+1), f (v+k)) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_range_reflect (fun k : ℕ => f (-v-n+k)) (n+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel]
    rw [Nat.cast_sub hk']
    have he : -v-(n:ℝ)+((n:ℝ)-(k:ℝ)) = -(v+k) := by ring
    rw [he]
    simp only [f, neg_sq, neg_div]
  have h := CubicGamma.rational_log_quadrature hb (-v-n) (n+1)
  change (∑ k ∈ Finset.range (n+1), f (-v-n+k)) ≤ _ at h
  rw [href, Nat.cast_succ,
    show -v-(n:ℝ)+(n+1) = -(v-1) by ring,
    show -v-(n:ℝ) = -(v+n) by ring, neg_sq, neg_sq] at h
  linarith

private theorem log_sq_add_bound {b d x : ℝ} (hb : 0 < b) (hxd : |x| ≤ d) :
    Real.log (x^2+b^2)/2 ≤ Real.log b+(d/b)^2/2 := by
  have hd : 0 ≤ d := (abs_nonneg _).trans hxd
  have hx : (x/b)^2 ≤ (d/b)^2 := by
    have habs : |x/b| ≤ d/b := by
      rw [abs_div, abs_of_pos hb]
      exact div_le_div_of_nonneg_right hxd hb.le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x/b)) habs 2
  have hbase : x^2+b^2 = b^2*(1+(x/b)^2) := by field_simp; ring
  rw [hbase, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1+(x/b)^2 by positivity)
  push_cast
  linarith

/-- A reverse Euler-product bound for the gamma ratio, with a uniform error
    explicit in the half width of the strip. -/
theorem log_gamma_ratio_reverse {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    Real.log ‖Gamma (⟨a+u,b⟩ : ℂ)‖ - Real.log ‖Gamma (⟨a-u,b⟩ : ℂ)‖ ≤
      2*u*(Real.log b+Real.pi/b+((|a-1|+u)/b)^2/2) := by
  let L : ℂ := ⟨a-u,b⟩
  let R : ℂ := ⟨a+u,b⟩
  let K : ℝ := |a|+u+1
  let C : ℝ := Real.log b+Real.pi/b+((|a-1|+u)/b)^2/2
  let G (n : ℕ) := Real.log ‖GammaSeq R n‖ - Real.log ‖GammaSeq L n‖
  let U (n : ℕ) := 2*u*(C-Real.log (1-K/(n:ℝ)))
  have hK : 0 < K := by dsimp [K]; positivity
  have hseq (z : ℂ) (hz : z.im = b) :
      Tendsto (fun n => Real.log ‖GammaSeq z n‖) atTop (𝓝 (Real.log ‖Gamma z‖)) := by
    have hz₀ : Gamma z ≠ 0 := by
      apply Gamma_ne_zero
      intro n hn
      have hi := congrArg Complex.im hn
      rw [hz] at hi
      simp at hi
      linarith
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hz₀)).tendsto.comp
      (GammaSeq_tendsto_Gamma z).norm
  have hG : Tendsto G atTop (𝓝 (Real.log ‖Gamma R‖ - Real.log ‖Gamma L‖)) :=
    (hseq R rfl).sub (hseq L rfl)
  have hratio : Tendsto (fun n : ℕ => 1-K/(n:ℝ)) atTop (𝓝 1) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (h.const_mul K)
  have hU : Tendsto U atTop (𝓝 (2*u*C)) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa [U] using ((tendsto_const_nhds (x := C)).sub h).const_mul (2*u)
  apply le_of_tendsto_of_tendsto hG hU
  obtain ⟨m, hm⟩ := exists_nat_gt K
  filter_upwards [eventually_ge_atTop m] with n hn
  have hnK : K < (n : ℝ) := hm.trans_le (by exact_mod_cast hn)
  have hnR : 0 < (n:ℝ) := hK.trans hnK
  have hn₀ : 0 < n := by exact_mod_cast hnR
  have hnorm : G n = 2*u*Real.log n -
      ∑ k ∈ Finset.range (n+1), (Real.log ‖R+k‖ - Real.log ‖L+k‖) := by
    dsimp only [G]
    rw [CubicGamma.euler_log_norm (by simpa [R] using hb.ne') hn₀,
      CubicGamma.euler_log_norm (by simpa [L] using hb.ne') hn₀,
      Finset.sum_sub_distrib]
    dsimp [L,R]
    ring
  let f (k : ℕ) (v : ℝ) : ℝ := (v+k)/((v+k)^2+b^2)
  have hf (k : ℕ) : Continuous (f k) := by
    unfold f
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro v
    positivity
  have hs : ∀ v ∈ Icc (a-u) (a+u), Real.log ((n:ℝ)-K)-C ≤
      ∑ k ∈ Finset.range (n+1), f k v := by
    intro v hv
    have hlo : 0 < (n:ℝ)-K := sub_pos.mpr hnK
    have hnv : (n:ℝ)-K ≤ v+n := by dsimp [K] at *; linarith [hv.1, neg_abs_le a]
    have hsquare : ((n:ℝ)-K)^2 ≤ (v+n)^2+b^2 :=
      (pow_le_pow_left₀ hlo.le hnv 2).trans (le_add_of_nonneg_right (sq_nonneg b))
    have hlog := Real.log_le_log (sq_pos_of_pos hlo) hsquare
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hv' : |v-1| ≤ |a-1|+u := by
      rw [abs_le]
      have hs := abs_le.mp (le_refl |a-1|)
      exact ⟨by linarith [hv.1,hs.1], by linarith [hv.2,hs.2]⟩
    have hsmall := log_sq_add_bound hb hv'
    have hquad := rational_log_quadrature_lower hb v n
    dsimp [C, f]
    linarith
  have hint : 2*u*(Real.log ((n:ℝ)-K)-C) ≤
      ∑ k ∈ Finset.range (n+1), (Real.log ‖R+k‖ - Real.log ‖L+k‖) := by
    simp_rw [L,R,CubicGamma.lognorm_secant hb]
    rw [← intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable (a-u) (a+u))]
    have hi : IntervalIntegrable (fun v => ∑ k ∈ Finset.range (n+1), f k v) volume (a-u) (a+u) :=
      by
        have heq : (fun v => ∑ k ∈ Finset.range (n+1), f k v) =
            (∑ k ∈ Finset.range (n+1), f k) := by
          funext v
          exact (Finset.sum_apply v (Finset.range (n+1)) f).symm
        rw [heq]
        exact IntervalIntegrable.sum _ (fun k _ => (hf k).intervalIntegrable _ _)
    have hh := intervalIntegral.integral_mono_on (μ := volume) (show a-u ≤ a+u by linarith)
      (intervalIntegrable_const (c := Real.log ((n:ℝ)-K)-C)) hi hs
    rwa [intervalIntegral.integral_const, smul_eq_mul, show a+u-(a-u) = 2*u by ring] at hh
  rw [hnorm]
  dsimp [U]
  have he : 1-K/(n:ℝ) = ((n:ℝ)-K)/(n:ℝ) := by field_simp
  rw [he, Real.log_div (ne_of_gt (sub_pos.mpr hnK)) hnR.ne']
  linarith


theorem gamma_ratio_reverse {a u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    ‖Gamma (⟨a+u,b⟩ : ℂ) / Gamma (⟨a-u,b⟩ : ℂ)‖ ≤
      b^(2*u)*Real.exp (2*u*(Real.pi/b+((|a-1|+u)/b)^2/2)) := by
  have hnz (v : ℝ) : Gamma (⟨v,b⟩ : ℂ) ≠ 0 := by
    apply Gamma_ne_zero
    intro n hn
    have hi := congrArg Complex.im hn
    simp at hi
    linarith
  rw [norm_div]
  apply (Real.log_le_log_iff (div_pos (norm_pos_iff.mpr (hnz (a+u)))
    (norm_pos_iff.mpr (hnz (a-u)))) (by positivity)).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr (hnz (a+u))) (norm_ne_zero_iff.mpr (hnz (a-u))),
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne', Real.log_rpow hb, Real.log_exp]
  have h := log_gamma_ratio_reverse (a := a) hu hb
  linarith only [h]

/-- On the lower contour, the factor growing like the conductor to the
height of the contour has an explicit uniform remainder. -/
theorem gammaR_ratio_down {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ‖Gammaℝ (⟨1/2+y,t⟩ : ℂ) / Gammaℝ (1-(⟨1/2+y,t⟩ : ℂ))‖ ≤
      (t/(2*Real.pi))^y * Real.exp (y*(2*Real.pi/t+((3/2+y)/t)^2/2)) := by
  let s : ℂ := ⟨1/2+y,t⟩
  let L : ℂ := ⟨1/4-y/2,t/2⟩
  let R : ℂ := ⟨1/4+y/2,t/2⟩
  let a : ℝ := -(1/2+y)/2
  let b : ℝ := -(1/2-y)/2
  have hR : s/2 = R := by apply Complex.ext <;> simp [s,R] <;> ring
  have hL : (1-s)/2 = conj L := by apply Complex.ext <;> simp [s,L] <;> ring
  have ha : (-s/2).re = a := by simp [a,s]
  have hb : (-(1-s)/2).re = b := by simp [b,s]; ring
  have hp : a-b = -y := by dsimp [a,b]; ring
  have hΓ := gamma_ratio_reverse (a := 1/4) (u := y/2) (b := t/2)
    (by positivity) (by positivity)
  have he : ((|(1/4:ℝ)-1|+y/2)/(t/2)) = (3/2+y)/t := by
    rw [show (|(1/4:ℝ)-1|) = 3/4 by norm_num]
    field_simp <;> ring
  rw [norm_div, show 2*(y/2)=y by ring, he,
    show Real.pi/(t/2)=2*Real.pi/t by ring] at hΓ
  change ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤ _
  simp only [Gammaℝ, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    ha,hb,hR,hL,Complex.Gamma_conj,Complex.norm_conj]
  rw [← div_mul_div_comm, ← Real.rpow_sub Real.pi_pos, hp]
  calc
    _ ≤ Real.pi^(-y)*((t/2)^y*Real.exp (y*(2*Real.pi/t+((3/2+y)/t)^2/2))) :=
      mul_le_mul_of_nonneg_left hΓ (by positivity)
    _ = _ := by
      rw [show t/(2*Real.pi) = (t/2)/Real.pi by ring,
        Real.div_rpow (by positivity : 0 ≤ t/2) Real.pi_pos.le,
        Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv]
      ring

-- Reused from the checked CubicPerronPhase module of the pure cubic proof.
theorem gammaR_ratio_up {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    let s : ℂ := ⟨1 / 2 - y, t⟩
    ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤
      (t / (2 * Real.pi)) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
  let s : ℂ := ⟨1 / 2 - y, t⟩
  let L : ℂ := ⟨1 / 4 - y / 2, t / 2⟩
  let R : ℂ := ⟨1 / 4 + y / 2, t / 2⟩
  let a : ℝ := -(1 / 2 - y) / 2
  let b : ℝ := -(1 / 2 + y) / 2
  have hL : s / 2 = L := by
    apply Complex.ext <;> simp [s, L] <;> ring
  have hR : (1-s) / 2 = conj R := by
    apply Complex.ext <;> simp [s, R] <;> ring
  have ha : (-s / 2).re = a := by simp [a, s]
  have hb : (-(1-s) / 2).re = b := by simp [b, s] <;> ring
  have hp : a - b = y := by dsimp [a, b]; ring
  have hΓ : ‖Gamma L‖ / ‖Gamma R‖ ≤ (t / 2) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
    have h := CubicGamma.gamma_ratio_bound (a := 1 / 4) (u := y / 2) (b := t / 2)
      (by positivity) (by positivity)
    have h1 : -2 * (y / 2) = -y := by ring
    have h2 : 2 * (y / 2) * (Real.pi / (t / 2)) = 2 * Real.pi * y / t := by ring
    rw [norm_div, h1, h2] at h
    exact h
  have hx : (Real.pi : ℝ) > 0 := Real.pi_pos
  change ‖Gammaℝ s / Gammaℝ (1-s)‖ ≤ _
  simp only [Gammaℝ, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    ha, hb, hL, hR, Complex.Gamma_conj, Complex.norm_conj]
  calc
    Real.pi ^ a * ‖Gamma L‖ / (Real.pi ^ b * ‖Gamma R‖) =
        (Real.pi ^ a / Real.pi ^ b) * (‖Gamma L‖ / ‖Gamma R‖) := by rw [div_mul_div_comm]
    _ = Real.pi ^ y * (‖Gamma L‖ / ‖Gamma R‖) := by rw [← Real.rpow_sub hx, hp]
    _ ≤ Real.pi ^ y * ((t / 2) ^ (-y) * Real.exp (2 * Real.pi * y / t)) := by gcongr
    _ = (t / (2 * Real.pi)) ^ (-y) * Real.exp (2 * Real.pi * y / t) := by
      rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
        Real.div_rpow (by positivity : 0 ≤ t / 2) hx.le,
        Real.rpow_neg hx.le, div_inv_eq_mul]
      ring

end MixedCubicGamma

end

section

namespace MixedCubicPhaseExact

open Complex Real
open scoped ComplexConjugate

noncomputable section

theorem gammaR_nonreal {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  rw [ne_eq, Gammaℝ_eq_zero_iff]
  rintro ⟨n,hn⟩
  exact hz (by simpa [mul_im] using congrArg Complex.im hn)

theorem gammaR_conjugate (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def,Gammaℝ_def,map_mul]
  have ha : ((Real.pi:ℂ).arg) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  rw [show (conj s)/2 = conj (s/2) by simp only [map_div₀,map_ofNat],
    show -(conj s)/2 = conj (-s/2) by simp only [map_div₀,map_neg,map_ofNat],
    Complex.Gamma_conj, Complex.cpow_conj _ _ ha, Complex.conj_ofReal]

theorem rotate_real :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  ∀ (t : ℝ),
  rotate t = rotation t := by
  intro line rotation spectral rotate t
  have hs : 1-spectral (t:ℂ) = conj (spectral (t:ℂ)) := by
    apply Complex.ext <;> simp [spectral,mul_re,mul_im] <;> norm_num
  simp only [rotate]; rw [hs]; rw [gammaR_conjugate]

theorem rotate_differentiableAt :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  ∀ {z : ℂ} (hz : z.re ≠ 0),
  DifferentiableAt ℂ rotate z := by
  intro spectral rotate z hz
  have hi : (spectral z).im = z.re := by simp [spectral,mul_im]
  have h₁ : Gammaℝ (spectral z) ≠ 0 := gammaR_nonreal (hi ▸ hz)
  have h₂ : Gammaℝ (1-spectral z) ≠ 0 := gammaR_nonreal (by simpa [hi] using hz)
  have hΓ (w : ℂ) (hw : Gammaℝ w ≠ 0) : DifferentiableAt ℂ Gammaℝ w := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv w).inv (inv_ne_zero hw)
  have hs : DifferentiableAt ℂ spectral z := by unfold spectral; fun_prop
  have hcs : DifferentiableAt ℂ (fun z => 1-spectral z) z := by unfold spectral; fun_prop
  have htop : DifferentiableAt ℂ (fun w => Gammaℝ (spectral w)) z :=
    (hΓ (spectral z) h₁).comp z hs
  have hbot : DifferentiableAt ℂ (fun w => Gammaℝ (1-spectral w)) z :=
    DifferentiableAt.comp (f := fun w : ℂ => 1-spectral w) z (hΓ (1-spectral z) h₂) hcs
  exact htop.div hbot h₂

theorem mode_differentiableAt :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  ∀ {p : ℝ} {z : ℂ} (hz : z.re ≠ 0),
  DifferentiableAt ℂ (mode p) z := by
  intro spectral rotate mode p z hz
  apply (rotate_differentiableAt hz).mul
  fun_prop

theorem mode_norm_formula :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  ∀ (p t y : ℝ),
  ‖mode p (t+y*I)‖ = ‖rotate (t+y*I)‖*Real.exp (y*Real.log p) := by
  intro spectral rotate mode p t y
  simp only [mode]; rw [norm_mul]; rw [norm_exp]
  congr 2
  simp [mul_re,mul_im]

theorem mode_norm_down :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  ∀ {p t y : ℝ} (hp : 0 < p) (ht : 0 < t) (hy : 0 ≤ y),
  ‖mode p (t-y*I)‖ ≤ Real.exp
      (-y*Real.log ((2*Real.pi*p)/t) + y*(2*Real.pi/t+((3/2+y)/t)^2/2)) := by
  intro spectral rotate mode p t y hp ht hy
  have rewrite_mode_norm_formula : ∀ (p t y : ℝ), ‖mode p (t+y*I)‖ = ‖rotate (t+y*I)‖*Real.exp (y*Real.log p) := MixedCubicPhaseExact.mode_norm_formula
  have hcoord : spectral ((t:ℂ)-y*I) = ⟨1/2+y,t⟩ := by
    apply Complex.ext <;> simp [spectral,mul_re,mul_im]
  have h' : ‖rotate ((t:ℂ)-y*I)‖ ≤
      (t/(2*Real.pi))^y*Real.exp (y*(2*Real.pi/t+((3/2+y)/t)^2/2)) := by
    simpa only [rotate,hcoord] using MixedCubicGamma.gammaR_ratio_down ht hy
  rw [show (t:ℂ)-y*I = t+(-y:ℝ)*I by push_cast; ring, rewrite_mode_norm_formula]
  have hb : 0 < t/(2*Real.pi) := by positivity
  calc
    _ ≤ (t/(2*Real.pi))^y*Real.exp (y*(2*Real.pi/t+((3/2+y)/t)^2/2)) *
        Real.exp (-y*Real.log p) := by
      exact mul_le_mul_of_nonneg_right (by simpa [sub_eq_add_neg] using h') (Real.exp_pos _).le
    _ = _ := by
      rw [Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add,
        Real.log_div (by positivity) ht.ne',
        Real.log_mul (by positivity) hp.ne',
        Real.log_div ht.ne' (by positivity)]
      congr 1
      ring

theorem mode_norm_up :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  ∀ {p t y : ℝ} (hp : 0 < p) (ht : 0 < t) (hy : 0 ≤ y),
  ‖mode p (t+y*I)‖ ≤ Real.exp
      (-y*Real.log (t/(2*Real.pi*p)) + 2*Real.pi*y/t) := by
  intro spectral rotate mode p t y hp ht hy
  have rewrite_mode_norm_formula : ∀ (p t y : ℝ), ‖mode p (t+y*I)‖ = ‖rotate (t+y*I)‖*Real.exp (y*Real.log p) := MixedCubicPhaseExact.mode_norm_formula
  have hcoord : spectral ((t:ℂ)+y*I) = ⟨1/2-y,t⟩ := by
    apply Complex.ext <;> simp [spectral,mul_re,mul_im,sub_eq_add_neg]
  have h' : ‖rotate ((t:ℂ)+y*I)‖ ≤
      (t/(2*Real.pi))^(-y)*Real.exp (2*Real.pi*y/t) := by
    simpa only [rotate,hcoord] using MixedCubicGamma.gammaR_ratio_up ht hy
  rw [rewrite_mode_norm_formula]
  have hb : 0 < t/(2*Real.pi) := by positivity
  calc
    _ ≤ (t/(2*Real.pi))^(-y)*Real.exp (2*Real.pi*y/t)*Real.exp (y*Real.log p) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = _ := by
      have hlog : Real.log (t/(2*Real.pi*p)) = Real.log (t/(2*Real.pi))-Real.log p := by
        rw [show t/(2*Real.pi*p) = (t/(2*Real.pi))/p by rw [div_div]]
        exact Real.log_div hb.ne' hp.ne'
      rw [Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, hlog]
      congr 1
      ring

end

end MixedCubicPhaseExact

end

section

namespace MixedCubicWindow

open Complex MeasureTheory Set
open scoped Interval

theorem window_norm :
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  ∀ {X x t y : ℝ},
  ‖window X x (t+y*I)‖ = Real.exp ((y^2-(t-x)^2)/X) := by
  intro window X x t y
  simp only [window]; rw [Complex.norm_exp]
  congr 1
  rw [div_ofReal_re]
  simp [pow_two, mul_re, mul_im, sub_re, sub_im]

/-- Shift one truncated Gaussian window upwards. The final two terms retain
    the exact side lengths and boundary damping. -/
theorem upper_window_bound :
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  ∀ {F : ℂ → ℂ} {X x r Y D M : ℝ}
    (hX : 0 < X) (hr : 0 ≤ r) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (Icc (x-r) (x+r) ×ℂ Icc 0 Y))
    (henv : ∀ t ∈ Icc (x-r) (x+r), ∀ y ∈ Icc 0 Y,
      ‖F (t+y*I)‖ ≤ M*Real.exp (-D*y)),
  ‖∫ t : ℝ in (x-r)..(x+r), window X x t * F t‖ ≤
      M*(2*r*Real.exp (Y^2/X-D*Y)+2*Y*Real.exp ((Y^2-r^2)/X)) := by
  intro window F X x r Y D M hX hr hY hD hM hF henv
  have rewrite_window_norm : ∀ {X x t y : ℝ}, ‖window X x (t+y*I)‖ = Real.exp ((y^2-(t-x)^2)/X) := MixedCubicWindow.window_norm
  let G (z : ℂ) := window X x z * F z
  let z₀ : ℂ := ⟨x-r,0⟩
  let z₁ : ℂ := ⟨x+r,Y⟩
  have hxy : x-r ≤ x+r := by linarith
  have hG : DifferentiableOn ℂ G (Icc (x-r) (x+r) ×ℂ Icc 0 Y) :=
    (show Differentiable ℂ (window X x) by unfold window; fun_prop).differentiableOn.mul hF
  have hG' : DifferentiableOn ℂ G (uIcc z₀.re z₁.re ×ℂ uIcc z₀.im z₁.im) := by
    simpa [z₀,z₁,uIcc_of_le hxy,uIcc_of_le hY] using hG
  have hbal := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₀ z₁ hG'
  let B := ∫ t : ℝ in (x-r)..(x+r), G t
  let U := ∫ t : ℝ in (x-r)..(x+r), G (t+Y*I)
  let L := ∫ y : ℝ in (0:ℝ)..Y, G ((x-r : ℝ)+y*I)
  let R := ∫ y : ℝ in (0:ℝ)..Y, G ((x+r : ℝ)+y*I)
  have hb : B - U + I • R - I • L = 0 := by simpa [z₀,z₁,B,U,R,L] using hbal
  have hsplit : B = U + I • L - I • R := by linear_combination hb
  have he (t y : ℝ) (ht : t ∈ Icc (x-r) (x+r)) (hy : y ∈ Icc 0 Y) :
      ‖G (t+y*I)‖ ≤ M*Real.exp ((y^2-(t-x)^2)/X-D*y) := by
    dsimp only [G]
    rw [norm_mul, rewrite_window_norm]
    let A := (y^2-(t-x)^2)/X
    calc
      _ ≤ Real.exp A*(M*Real.exp (-D*y)) :=
        mul_le_mul_of_nonneg_left (henv t ht y hy) (Real.exp_pos A).le
      _ = M*Real.exp (A-D*y) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hi1 : ‖U‖ ≤ (2*r)*(M*Real.exp (Y^2/X-D*Y)) := by
    apply (intervalIntegral.norm_integral_le_integral_norm hxy).trans
    have hcont : ContinuousOn (fun t : ℝ => ‖G (t+Y*I)‖) (Icc (x-r) (x+r)) :=
      (hG.continuousOn.comp (by fun_prop : Continuous (fun t : ℝ => (t:ℂ)+Y*I)).continuousOn
        (fun t ht => ⟨by simpa using ht,by simpa using hY⟩)).norm
    have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hxy] using hcont))
      (intervalIntegrable_const (c := M*Real.exp (Y^2/X-D*Y)))
      (fun t ht => (he t Y ht ⟨hY,le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [sub_div]
          exact sub_le_sub_right (sub_le_self _ (by positivity)) _)) hM))
    rwa [intervalIntegral.integral_const, smul_eq_mul, show x+r-(x-r) = 2*r by ring] at h
  have he2 (t : ℝ) (ht : t ∈ Icc (x-r) (x+r)) (hd : (t-x)^2 = r^2) :
      ‖∫ y : ℝ in (0:ℝ)..Y, G (t+y*I)‖ ≤ Y*(M*Real.exp ((Y^2-r^2)/X)) := by
    apply (intervalIntegral.norm_integral_le_integral_norm hY).trans
    have hcont : ContinuousOn (fun y : ℝ => ‖G (t+y*I)‖) (Icc 0 Y) :=
      (hG.continuousOn.comp (by fun_prop : Continuous (fun y : ℝ => (t:ℂ)+y*I)).continuousOn
        (fun y hy => ⟨by simpa using ht,by simpa using hy⟩)).norm
    have h := intervalIntegral.integral_mono_on (μ := volume) hY
      (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hY] using hcont))
      (intervalIntegrable_const (c := M*Real.exp ((Y^2-r^2)/X)))
      (fun y hy => (he t y ht hy).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [hd]
          have hsq := pow_le_pow_left₀ hy.1 hy.2 2
          have hp := div_le_div_of_nonneg_right (sub_le_sub_right hsq (r^2)) hX.le
          linarith [mul_nonneg hD hy.1])) hM))
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have hL : ‖L‖ ≤ Y*(M*Real.exp ((Y^2-r^2)/X)) := by
    unfold L
    exact he2 (x-r) ⟨le_rfl,hxy⟩ (by ring)
  have hR : ‖R‖ ≤ Y*(M*Real.exp ((Y^2-r^2)/X)) := by
    unfold R
    exact he2 (x+r) ⟨hxy,le_rfl⟩ (by ring)
  change ‖B‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ (‖U‖+‖I • L‖)+‖I • R‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2*r)*(M*Real.exp (Y^2/X-D*Y)) +
        Y*(M*Real.exp ((Y^2-r^2)/X)) + Y*(M*Real.exp ((Y^2-r^2)/X)) := by
      simpa only [norm_smul,norm_I,one_mul] using add_le_add (add_le_add hi1 hL) hR
    _ = _ := by ring

theorem lower_window_bound :
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  ∀ {F : ℂ → ℂ} {X x r Y D M : ℝ}
    (hX : 0 < X) (hr : 0 ≤ r) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (Icc (x-r) (x+r) ×ℂ Icc (-Y) 0))
    (henv : ∀ t ∈ Icc (x-r) (x+r), ∀ y ∈ Icc 0 Y,
      ‖F (t-y*I)‖ ≤ M*Real.exp (-D*y)),
  ‖∫ t : ℝ in (x-r)..(x+r), window X x t * F t‖ ≤
      M*(2*r*Real.exp (Y^2/X-D*Y)+2*Y*Real.exp ((Y^2-r^2)/X)) := by
  intro window F X x r Y D M hX hr hY hD hM hF henv
  let G (z : ℂ) := F (-z)
  have hG : DifferentiableOn ℂ G (Icc (-x-r) (-x+r) ×ℂ Icc 0 Y) := by
    apply hF.comp (show Differentiable ℂ (fun z : ℂ => -z) by fun_prop).differentiableOn
    intro z hz
    have hre := hz.1
    have him := hz.2
    exact ⟨⟨by simp only [neg_re]; linarith [hre.2],by simp only [neg_re]; linarith [hre.1]⟩,
      ⟨by simp only [neg_im]; linarith [him.2],by simp only [neg_im]; linarith [him.1]⟩⟩
  have henv' (t : ℝ) (ht : t ∈ Icc (-x-r) (-x+r)) (y : ℝ) (hy : y ∈ Icc 0 Y) :
      ‖G (t+y*I)‖ ≤ M*Real.exp (-D*y) := by
    have ht' : -t ∈ Icc (x-r) (x+r) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa only [G,neg_add_rev,sub_eq_add_neg,ofReal_neg,add_comm] using henv (-t) ht' y hy
  have h : ‖∫ t : ℝ in (-x-r)..(-x+r), window X (-x) t*G t‖ ≤
      M*(2*r*Real.exp (Y^2/X-D*Y)+2*Y*Real.exp ((Y^2-r^2)/X)) :=
    upper_window_bound (F := G) (x := -x) hX hr hY hD hM hG henv'
  have hw (t : ℝ) : window X (-x) t = window X x (-t : ℝ) := by
    unfold window
    push_cast
    congr 1
    ring
  simp only [G, ← Complex.ofReal_neg] at h
  simp_rw [hw] at h
  rw [intervalIntegral.integral_comp_neg (f := fun t : ℝ => window X x t * F t)] at h
  rw [show -(-x+r) = x-r by ring, show -(-x-r) = x+r by ring] at h
  exact h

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

theorem ratio_pos :
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  ∀ (x : (ℕ × ℕ × ℕ)),
  0 < ratio x := by
  intro ratio x
  unfold ratio; positivity

theorem mass_nonneg :
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  ∀ (x : (ℕ × ℕ × ℕ)),
  0 ≤ mass x := by
  intro divWeight mass x
  unfold mass divWeight; positivity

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

theorem term_eq :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  ∀ (x : (ℕ × ℕ × ℕ)) (t : ℝ),
  term x t = ((mass x : ℂ)*mode (ratio x) t).re := by
  intro line rotation coef term spectral rotate mode divWeight ratio mass x t
  have rewrite_coef_exp : ∀ (i : ℕ) (t : ℝ), coef i t =
    (divWeight (i+1) : ℂ)*Complex.exp (-I*t*(Real.log (i+1:ℝ) : ℂ)) := MixedCubicFrozen.coef_exp
  have rewrite_rotate_real : ∀ (t : ℝ), rotate t = rotation t := MixedCubicPhaseExact.rotate_real
  unfold term mode
  simp_rw [rewrite_coef_exp]
  rw [rewrite_rotate_real]
  unfold ratio; rw [ Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [map_mul, ← Complex.exp_conj,Complex.conj_ofReal, map_neg,Complex.conj_I,
    Complex.ofReal_sub,Complex.ofReal_add,mass,Complex.ofReal_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  simp only [mul_sub,mul_add,Complex.exp_sub,Complex.exp_add]
  rw [show -(-I)*t*(↑(Real.log (↑x.2.2+1))) =
    -((-I)*t*(↑(Real.log (↑x.2.2+1)))) by ring]
  simp only [div_eq_mul_inv,Complex.exp_neg]
  ring

theorem frozen_re :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ (s : Finset (ℕ × ℕ × ℕ)) (t : ℝ),
  (frozen s t).re = ∑ x ∈ s, term x t := by
  intro line rotation coef term spectral rotate mode divWeight ratio mass frozen s t
  have rewrite_term_eq : ∀ (x : (ℕ × ℕ × ℕ)) (t : ℝ), term x t = ((mass x : ℂ)*mode (ratio x) t).re := MixedCubicFrozen.term_eq
  simp only [frozen,Complex.re_sum,rewrite_term_eq]

theorem frozen_differentiableOn :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {S : Set ℂ} (hS : ∀ z ∈ S, z.re ≠ 0) (s : Finset (ℕ × ℕ × ℕ)),
  DifferentiableOn ℂ (frozen s) S := by
  intro spectral rotate mode divWeight ratio mass frozen S hS s
  unfold frozen
  apply DifferentiableOn.fun_sum
  intro x hx z hz
  exact ((mode_differentiableAt (hS z hz)).const_mul _).differentiableWithinAt

theorem frozen_up_env :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {s : Finset (ℕ × ℕ × ℕ)} {t y D e : ℝ}
    (ht : 0 < t) (hy : 0 ≤ y) (he : 2*Real.pi*y/t ≤ e)
    (hgap : ∀ x ∈ s, D ≤ Real.log (t/(2*Real.pi*ratio x))),
  ‖frozen s (t+y*I)‖ ≤ (Real.exp e*∑ x ∈ s, mass x)*Real.exp (-D*y) := by
  intro spectral rotate mode divWeight ratio mass frozen s t y D e ht hy he hgap
  have rewrite_mass_nonneg : ∀ (x : (ℕ × ℕ × ℕ)), 0 ≤ mass x := MixedCubicFrozen.mass_nonneg
  unfold frozen
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm (Real.exp e),mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rewrite_mass_nonneg x),
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (rewrite_mass_nonneg x)
  refine (mode_norm_up (ratio_pos x) ht hy).trans (Real.exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left (hgap x hx) hy
  linarith

theorem frozen_down_env :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {s : Finset (ℕ × ℕ × ℕ)} {t y D e : ℝ}
    (ht : 0 < t) (hy : 0 ≤ y)
    (he : y*(2*Real.pi/t+((3/2+y)/t)^2/2) ≤ e)
    (hgap : ∀ x ∈ s, D ≤ Real.log ((2*Real.pi*ratio x)/t)),
  ‖frozen s (t-y*I)‖ ≤ (Real.exp e*∑ x ∈ s, mass x)*Real.exp (-D*y) := by
  intro spectral rotate mode divWeight ratio mass frozen s t y D e ht hy he hgap
  have rewrite_mass_nonneg : ∀ (x : (ℕ × ℕ × ℕ)), 0 ≤ mass x := MixedCubicFrozen.mass_nonneg
  unfold frozen
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm (Real.exp e),mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rewrite_mass_nonneg x),
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (rewrite_mass_nonneg x)
  refine (mode_norm_down (ratio_pos x) ht hy).trans (Real.exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left (hgap x hx) hy
  linarith

theorem saddle_eq :
  let saddle (x : (ℕ × ℕ × ℕ)) : ℝ :=
    (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) / ((x.2.2+1 : ℕ) : ℝ)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  ∀ (x : (ℕ × ℕ × ℕ)),
  saddle x = 2*Real.pi*ratio x := by
  intro saddle ratio x
  unfold saddle ratio
  ring

theorem inside_iff_saddle :
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  ∀ (T : ℝ) (x : (ℕ × ℕ × ℕ)),
  inside T x ↔ entry x ≤ 2*Real.pi*ratio x ∧ 2*Real.pi*ratio x ≤ T := by
  intro entry inside ratio T x
  let a := ((x.1+1:ℕ):ℝ)
  let b := ((x.2.1+1:ℕ):ℝ)
  let c := ((x.2.2+1:ℕ):ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hπ : 0 < 2*Real.pi := by positivity
  have he : entry x = (2*Real.pi)*max a (max b c) := by
    unfold entry a b c
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_max,Nat.cast_max]
    simp only [max_add_add_right, Nat.cast_add, Nat.cast_one]
    ring
  have hm : x.2.2 ≤ min x.1 x.2.1 ↔ c ≤ min a b := by
    rw [le_min_iff,le_min_iff]
    dsimp [a,b,c]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by exact_mod_cast Nat.succ_le_succ h₁,by exact_mod_cast Nat.succ_le_succ h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨Nat.le_of_succ_le_succ (by exact_mod_cast h₁),
        Nat.le_of_succ_le_succ (by exact_mod_cast h₂)⟩
  unfold inside
  rw [he,hm]
  change _ ∧ (2*Real.pi)*a*b ≤ T*c ↔ _ ∧ (2*Real.pi)*(a*b/c) ≤ T
  rw [mul_le_mul_iff_right₀ hπ]
  change _ ↔ max a (max b c) ≤ a*b/c ∧ _
  rw [MixedCubicGeometry.saddle_ge_activation hc ha hb]
  rw [← mul_div_assoc, ← mul_assoc, div_le_iff₀ hc]

theorem exterior_partition :
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  ∀ {S : Finset (ℕ × ℕ × ℕ)} {T : ℝ} (_hT : ∀ x ∈ S, entry x ≤ T),
  (S.filter (fun x => ¬inside T x)) =
      (S.filter (fun x => 2*Real.pi*ratio x < entry x)) ∪
        (S.filter (fun x => T < 2*Real.pi*ratio x)) := by
  intro entry inside ratio S T _hT
  have rewrite_inside_iff_saddle : ∀ (T : ℝ) (x : (ℕ × ℕ × ℕ)), inside T x ↔ entry x ≤ 2*Real.pi*ratio x ∧ 2*Real.pi*ratio x ≤ T := MixedCubicFrozen.inside_iff_saddle
  classical
  ext x
  simp only [Finset.mem_filter,Finset.mem_union,rewrite_inside_iff_saddle,not_and_or,not_le]
  tauto

theorem exterior_disjoint :
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  ∀ {S : Finset (ℕ × ℕ × ℕ)} {T : ℝ} (hT : ∀ x ∈ S, entry x ≤ T),
  Disjoint (S.filter (fun x => 2*Real.pi*ratio x < entry x))
      (S.filter (fun x => T < 2*Real.pi*ratio x)) := by
  intro entry ratio S T hT
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have h₁ := Finset.mem_filter.mp hx
  have h₂ := Finset.mem_filter.mp hx'
  exact h₂.2.not_ge (h₁.2.le.trans (hT _ h₁.1))

end

end MixedCubicFrozen

end

section

/- Exponential suppression of frozen exterior modes in an interior time window. -/

namespace MixedCubicInterior

open Complex Real Set Finset
open MixedCubicFrozen MixedCubicWindow MixedCubicTimeIntegral
open scoped Interval

theorem gap_below {X Y u t v : ℝ} (hX : 0 < X)
    (hY : 0 ≤ Y) (ht : t ∈ Icc (u-30*Y) (u+30*Y)) (ht₀ : 0 < t)
    (htX : t ≤ 2*X) (hv : 0 < v) (hvu : v ≤ u-120*Y) :
    10*Y/X ≤ Real.log (t/v) := by
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos ht₀ hv)
  rw [inv_div] at hl
  have hd : 10*Y/X ≤ 1-v/t := by
    have hgap : 90*Y ≤ t-v := by linarith [ht.1]
    rw [← div_self ht₀.ne' (a := t), ← sub_div]
    calc
      10*Y/X = 20*Y/(2*X) := by field_simp <;> ring
      _ ≤ 20*Y/t := div_le_div_of_nonneg_left (by positivity) ht₀ htX
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) ht₀.le
  exact hd.trans hl

theorem gap_above {X Y u t v B : ℝ} (hX : 0 < X)
    (hY : 0 ≤ Y) (ht : t ∈ Icc (u-30*Y) (u+30*Y)) (ht₀ : 0 < t)
    (hBu : u+60*Y ≤ B) (hBX : B ≤ 2*X) (hvB : B ≤ v) :
    10*Y/X ≤ Real.log (v/t) := by
  have hcut : 0 < u+60*Y := by linarith [ht.2]
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hcut ht₀)
  rw [inv_div] at hl
  have hlog := Real.log_le_log (div_pos hcut ht₀)
    (div_le_div_of_nonneg_right (hBu.trans hvB) ht₀.le)
  refine (show 10*Y/X ≤ 1-t/(u+60*Y) from ?_).trans (hl.trans hlog)
  have hgap : 30*Y ≤ u+60*Y-t := by linarith [ht.2]
  have hcutX := hBu.trans hBX
  rw [← div_self hcut.ne' (a := u+60*Y),← sub_div]
  calc
    10*Y/X = 20*Y/(2*X) := by field_simp <;> ring
    _ ≤ 20*Y/(u+60*Y) := div_le_div_of_nonneg_left (by positivity) hcut hcutX
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hcut.le

theorem deformation_error {X t Y y : ℝ} (hX : 0 < X) (ht : X ≤ t)
    (hY₁ : 2 ≤ Y) (hYX : Y ≤ X/120) (hYsq : Y^2 = X*Real.log X) (hL : 1 ≤ Real.log X)
    (hy : y ∈ Icc 0 Y) :
    y*(2*Real.pi/t+((3/2+y)/t)^2/2) ≤ Real.log X := by
  have hY : 0 ≤ Y := by linarith
  have hyX : y ≤ X/120 := hy.2.trans hYX
  have ht₀ := hX.trans_le ht
  have h₁ : y*(2*Real.pi/t) ≤ 1/15 := by
    calc
      _ ≤ (X/120)*(8/X) := mul_le_mul hyX
        ((div_le_div_of_nonneg_left (show 0 ≤ 2*Real.pi by positivity) hX ht).trans
          (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hX.le))
        (by positivity) (by positivity)
      _ = _ := by field_simp <;> ring
  have h₂ : (3/2+y)/t ≤ (2*Y)/X :=
    (div_le_div_of_nonneg_right (by linarith [hy.2]) ht₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) hX ht)
  have h₂₀ : 0 ≤ (3/2+y)/t := div_nonneg (by linarith [hy.1]) ht₀.le
  have h₃ : y*(((3/2+y)/t)^2/2) ≤ Real.log X/60 := by
    calc
      _ ≤ (X/120)*(((2*Y)/X)^2/2) :=
        mul_le_mul hyX (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₂₀ h₂ 2) (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by
        field_simp
        nlinarith only [hYsq]
  rw [mul_add]
  linarith

private theorem window_numerics {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X/120) (hYsq : Y^2 = X*Real.log X) (hL : 0 ≤ Real.log X):
    Real.exp (Real.log X) * (2*(30*Y)*Real.exp (Y^2/X-(10*Y/X)*Y) +
      2*Y*Real.exp ((Y^2-(30*Y)^2)/X)) ≤ 2/X^7 := by
  have he₁ : Y^2/X-(10*Y/X)*Y = -9*Real.log X := by
    field_simp
    nlinarith [hYsq]
  have he₂ : (Y^2-(30*Y)^2)/X = -899*Real.log X := by
    field_simp
    nlinarith [hYsq]
  have his : Real.exp (-899*Real.log X) ≤ Real.exp (-9*Real.log X) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [he₁,he₂,Real.exp_log hX]
  have hY₁ : 2*(30*Y) ≤ X := by linarith
  have hY₂ : 2*Y ≤ X := by linarith
  calc
    _ ≤ X*(X*Real.exp (-9*Real.log X)+X*Real.exp (-9*Real.log X)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hY₁ (Real.exp_pos _).le)
          (mul_le_mul hY₂ his (Real.exp_pos _).le hX.le)) hX.le
    _ = _ := by
      rw [show -9*Real.log X = -(Real.log (X^9)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_neg,Real.exp_log (by positivity)]
      field_simp
      ring

set_option maxHeartbeats 600000 in
theorem lower_saddle_window :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {s : Finset (ℕ × ℕ × ℕ)} {X Y u : ℝ}
    (hX : 0 < X) (hY₁ : 2 ≤ Y) (hYX : Y ≤ X/120)
    (hYsq : Y^2 = X*Real.log X) (hL : 1 ≤ Real.log X)
    (hu₁ : X ≤ u-30*Y) (hu₂ : u+30*Y ≤ 2*X)
    (hv : ∀ x ∈ s, 2*Real.pi*ratio x ≤ u-120*Y),
  ‖∫ t : ℝ in (u-30*Y)..(u+30*Y), window X u t*frozen s t‖ ≤
      (2/X^7)*(∑ x ∈ s,mass x) := by
  intro spectral rotate mode window divWeight ratio mass frozen s X Y u hX hY₁ hYX hYsq hL hu₁ hu₂ hv
  have hY : 0 ≤ Y := by linarith
  have hS : 0 ≤ ∑ x ∈ s, mass x := Finset.sum_nonneg (fun x _ => mass_nonneg x)
  have hd : DifferentiableOn ℂ (frozen s) (Icc (u-30*Y) (u+30*Y) ×ℂ Icc 0 Y) :=
    frozen_differentiableOn (fun z hz => (hX.trans_le (hu₁.trans hz.1.1)).ne') s
  have henv (t : ℝ) (ht : t ∈ Icc (u-30*Y) (u+30*Y)) (y : ℝ) (hy : y ∈ Icc 0 Y) :
      ‖frozen s (t+y*I)‖ ≤
        (Real.exp (Real.log X)*∑ x ∈ s,mass x)*Real.exp (-(10*Y/X)*y) := by
    have hXt := hu₁.trans ht.1
    have ht₀ := hX.trans_le hXt
    apply frozen_up_env ht₀ hy.1 ?_ (fun x hx =>
      gap_below hX hY ht ht₀ (ht.2.trans hu₂) (mul_pos (by positivity) (ratio_pos x)) (hv x hx))
    have h := deformation_error hX hXt hY₁ hYX hYsq hL hy
    rw [mul_add, show y*(2*Real.pi/t) = 2*Real.pi*y/t by ring] at h
    have hp : 0 ≤ y*(((3/2+y)/t)^2/2) := mul_nonneg hy.1 (by positivity)
    linarith only [h,hp]
  have h := upper_window_bound (F := frozen s) (X := X) (x := u)
    (r := 30*Y) (Y := Y) (D := 10*Y/X) (M := Real.exp (Real.log X)*∑ x ∈ s,mass x) hX (show 0 ≤ 30*Y by positivity) hY
    (show 0 ≤ 10*Y/X from div_nonneg (mul_nonneg (by norm_num) hY) hX.le)
    (mul_nonneg (Real.exp_nonneg _) hS) hd henv
  refine h.trans ?_
  let A := 2*(30*Y)*Real.exp (Y^2/X-(10*Y/X)*Y)+2*Y*Real.exp ((Y^2-(30*Y)^2)/X)
  have he : (Real.exp (Real.log X)*(∑ x ∈ s,mass x))*A =
      (Real.exp (Real.log X)*A)*(∑ x ∈ s,mass x) := by ring
  change (Real.exp (Real.log X)*(∑ x ∈ s,mass x))*A ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_right (window_numerics hX hY hYX hYsq (by linarith)) hS

set_option maxHeartbeats 600000 in
theorem upper_saddle_window :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {s : Finset (ℕ × ℕ × ℕ)} {X Y u B : ℝ}
    (hX : 0 < X) (hY₁ : 2 ≤ Y) (hYX : Y ≤ X/120)
    (hYsq : Y^2 = X*Real.log X) (hL : 1 ≤ Real.log X)
    (hu₁ : X ≤ u-30*Y) (hu₂ : u+60*Y ≤ B) (hB : B ≤ 2*X)
    (hv : ∀ x ∈ s, B ≤ 2*Real.pi*ratio x),
  ‖∫ t : ℝ in (u-30*Y)..(u+30*Y), window X u t*frozen s t‖ ≤
      (2/X^7)*(∑ x ∈ s,mass x) := by
  intro spectral rotate mode window divWeight ratio mass frozen s X Y u B hX hY₁ hYX hYsq hL hu₁ hu₂ hB hv
  have hY : 0 ≤ Y := by linarith
  have hS : 0 ≤ ∑ x ∈ s, mass x := Finset.sum_nonneg (fun x _ => mass_nonneg x)
  have hd : DifferentiableOn ℂ (frozen s) (Icc (u-30*Y) (u+30*Y) ×ℂ Icc (-Y) 0) :=
    frozen_differentiableOn (fun z hz => (hX.trans_le (hu₁.trans hz.1.1)).ne') s
  have henv (t : ℝ) (ht : t ∈ Icc (u-30*Y) (u+30*Y)) (y : ℝ) (hy : y ∈ Icc 0 Y) :
      ‖frozen s (t-y*I)‖ ≤
        (Real.exp (Real.log X)*∑ x ∈ s,mass x)*Real.exp (-(10*Y/X)*y) := by
    have hXt := hu₁.trans ht.1
    have ht₀ := hX.trans_le hXt
    exact frozen_down_env ht₀ hy.1 (deformation_error hX hXt hY₁ hYX hYsq hL hy)
      (fun x hx => gap_above hX hY ht ht₀ hu₂ hB (hv x hx))
  have h := lower_window_bound (F := frozen s) (X := X) (x := u)
    (r := 30*Y) (Y := Y) (D := 10*Y/X) (M := Real.exp (Real.log X)*∑ x ∈ s,mass x) hX (show 0 ≤ 30*Y by positivity) hY
    (show 0 ≤ 10*Y/X from div_nonneg (mul_nonneg (by norm_num) hY) hX.le)
    (mul_nonneg (Real.exp_nonneg _) hS) hd henv
  refine h.trans ?_
  let A := 2*(30*Y)*Real.exp (Y^2/X-(10*Y/X)*Y)+2*Y*Real.exp ((Y^2-(30*Y)^2)/X)
  have he : (Real.exp (Real.log X)*(∑ x ∈ s,mass x))*A =
      (Real.exp (Real.log X)*A)*(∑ x ∈ s,mass x) := by ring
  change (Real.exp (Real.log X)*(∑ x ∈ s,mass x))*A ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_right (window_numerics hX hY hYX hYsq (by linarith)) hS

end MixedCubicInterior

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

/- Applying the two Gaussian shifts to the exact frozen exterior triple set. -/

namespace MixedCubicFrozenBlock

open Complex Real Set Finset MeasureTheory
open MixedCubicFrozen MixedCubicWindow MixedCubicTimeIntegral MixedCubicTwistEnergy
open scoped Interval Classical

theorem box_mass :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  ∀ (N : ℕ),
  (∑ x ∈ box N, mass x) = (∑ i ∈ Finset.range N, divWeight (i+1))^3 := by
  intro box divWeight mass N
  unfold box mass
  simp only [Finset.sum_product,Finset.mul_sum,Finset.sum_mul,pow_succ,pow_zero,one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem box_mass_bound :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  ∀ (N : ℕ),
  (∑ x ∈ box N, mass x) ≤ (24*Real.sqrt N*(1+Real.log N))^3 := by
  intro box divWeight mass N
  have rewrite_box_mass : ∀ (N : ℕ), (∑ x ∈ box N, mass x) = (∑ i ∈ Finset.range N, divWeight (i+1))^3 := MixedCubicFrozenBlock.box_mass
  rw [rewrite_box_mass]
  refine pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by try unfold divWeight; positivity)) ?_ 3
  rw [Finset.range_eq_Ico,Finset.sum_Ico_add' divWeight 0 N (c := 1),zero_add,
    Finset.Ico_add_one_right_eq_Icc]
  exact MixedCubicDivisorMass.divisor_mass N

private theorem segment_integrable :
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {s : Finset (ℕ × ℕ × ℕ)} {X u l h : ℝ} (hl : 0 < l) (hlh : l ≤ h),
  IntervalIntegrable (fun t : ℝ => window X u t*frozen s t) volume l h := by
  intro spectral rotate mode window divWeight ratio mass frozen s X u l h hl hlh
  have hf : ContinuousOn (frozen s) {z : ℂ | 0 < z.re} :=
    (frozen_differentiableOn (fun z hz => (show 0 < z.re from hz).ne') s).continuousOn
  have hfr : ContinuousOn (fun t : ℝ => frozen s t) (Icc l h) := by
    apply hf.comp Complex.continuous_ofReal.continuousOn
    intro t ht
    exact hl.trans_le ht.1
  apply ContinuousOn.intervalIntegrable_of_Icc hlh
  exact (show Continuous (fun t : ℝ => window X u t) by unfold window; fun_prop).continuousOn.mul hfr

theorem frozen_exterior_window :
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  ∀ {N : ℕ} {X Y u T : ℝ} (hX : 0 < X)
    (hY₁ : 2 ≤ Y) (hYX : Y ≤ X/120) (hYsq : Y^2 = X*Real.log X)
    (hL : 1 ≤ Real.log X) (hu₁ : X+60*Y ≤ u) (hu₂ : u+60*Y ≤ T)
    (huX : u+60*Y ≤ 2*X)
    (hN : ∀ x ∈ box N, entry x ≤ u-120*Y),
  ‖∫ t : ℝ in (u-30*Y)..(u+30*Y),
       window X u t*frozen ((box N).filter (fun x => ¬inside T x)) t‖ ≤
       (2/X^7)*(∑ x ∈ box N, mass x) := by
  intro box entry inside spectral rotate mode window divWeight ratio mass frozen N X Y u T hX hY₁ hYX hYsq hL hu₁ hu₂ huX hN
  have rewrite_segment_integrable : ∀ {s : Finset (ℕ × ℕ × ℕ)} {X u l h : ℝ} (hl : 0 < l) (hlh : l ≤ h), IntervalIntegrable (fun t : ℝ => window X u t*frozen s t) volume l h := MixedCubicFrozenBlock.segment_integrable
  let L := (box N).filter (fun x => 2*Real.pi*ratio x < entry x)
  let R := (box N).filter (fun x => T < 2*Real.pi*ratio x)
  have hN' (x : (ℕ × ℕ × ℕ)) (hx : x ∈ box N) : entry x ≤ T :=
    (hN x hx).trans (by linarith)
  have hd := exterior_disjoint hN'
  have hp := exterior_partition hN'
  have hl (t : ℝ) : frozen ((box N).filter (fun x => ¬inside T x)) t =
      frozen L t+frozen R t := by
    rw [hp]
    exact Finset.sum_union hd
  have hab : u-30*Y ≤ u+30*Y := by linarith
  have h₀ : 0 < u-30*Y := by linarith
  have hL' := MixedCubicInterior.lower_saddle_window (s := L) hX hY₁ hYX hYsq hL
    (show X ≤ u-30*Y by linarith) (show u+30*Y ≤ 2*X by linarith)
    (fun x hx => let hh := Finset.mem_filter.mp hx; hh.2.le.trans (hN x hh.1))
  have hR' := MixedCubicInterior.upper_saddle_window (s := R) (B := u+60*Y) hX hY₁ hYX hYsq hL
    (show X ≤ u-30*Y by linarith) le_rfl huX
    (fun x hx => hu₂.trans (Finset.mem_filter.mp hx).2.le)
  simp_rw [hl,mul_add]
  rw [intervalIntegral.integral_add (rewrite_segment_integrable h₀ hab) (rewrite_segment_integrable h₀ hab)]
  refine (norm_add_le _ _).trans ((add_le_add hL' hR').trans ?_)
  rw [← mul_add, ← Finset.sum_union hd, ← hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => mass_nonneg _)

end MixedCubicFrozenBlock

end

section

/- A truncated Gaussian partition in the time variable. -/

namespace MixedCubicTimeSmoothing

open MeasureTheory Set Real
open scoped Interval

noncomputable section

theorem density_integrable :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  ∀ {X : ℝ} (hX : 0 < X),
  Integrable (density X) := by
  intro density X hX
  have he : density X =
      fun v => Real.exp (-(X⁻¹)*v^2)*(Real.sqrt (Real.pi*X))⁻¹ := by
    funext v
    unfold density
    rw [div_eq_mul_inv]
    congr 2
    ring
  rw [he]
  exact (integrable_exp_neg_mul_sq (b := X⁻¹) (inv_pos.mpr hX)).mul_const _

theorem density_mass :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  ∀ {X : ℝ} (hX : 0 < X),
  (∫ v, density X v) = 1 := by
  intro density X hX
  have h := integral_gaussian (X⁻¹)
  unfold density
  rw [MeasureTheory.integral_div]
  have he : (∫ v : ℝ, Real.exp (-(v^2)/X)) = Real.sqrt (Real.pi*X) := by
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  rw [he,div_self (by positivity)]

theorem density_nonneg :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  ∀ (X v : ℝ),
  0 ≤ density X v := by
  intro density X v
  unfold density; positivity

theorem density_tail :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  ∀ {X r : ℝ} (hX : 0 < X) (hr : 0 ≤ r),
  (∫ v in (Icc (-r) r)ᶜ, density X v) ≤
      Real.sqrt 2*Real.exp (-(r^2)/(2*X)) := by
  intro density X r hX hr
  have rewrite_density_mass : ∀ {X : ℝ} (hX : 0 < X), (∫ v, density X v) = 1 := MixedCubicTimeSmoothing.density_mass
  let K := Real.sqrt 2*Real.exp (-(r^2)/(2*X))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp (v : ℝ) (hv : v ∈ (Icc (-r) r)ᶜ) : density X v ≤ K*density (2*X) v := by
    have hv' : r ≤ |v| := by
      have hnot : ¬ |v| ≤ r := fun hh => hv (abs_le.mp hh)
      exact (lt_of_not_ge hnot).le
    have hsq := pow_le_pow_left₀ hr hv' 2
    rw [sq_abs] at hsq
    have hE : -(v^2)/X ≤ -(r^2)/(2*X)+-(v^2)/(2*X) := by
      rw [← add_div, show -(v^2)/X = (-2*(v^2))/(2*X) by field_simp <;> ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hc : Real.sqrt (Real.pi*(2*X)) = Real.sqrt 2*Real.sqrt (Real.pi*X) := by
      rw [show Real.pi*(2*X) = 2*(Real.pi*X) by ring,Real.sqrt_mul (by norm_num)]
    unfold density
    rw [hc]
    dsimp only [K]
    have hs : Real.sqrt (Real.pi*X) ≠ 0 := by positivity
    have hs2 : Real.sqrt (2:ℝ) ≠ 0 := by positivity
    calc
      _ ≤ Real.exp (-(r^2)/(2*X)+-(v^2)/(2*X))/Real.sqrt (Real.pi*X) :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) (by positivity)
      _ = _ := by rw [Real.exp_add]; field_simp
  have hi := (density_integrable hX).integrableOn (s := (Icc (-r) r)ᶜ)
  have hJ := ((density_integrable (by positivity : 0 < 2*X)).const_mul K).integrableOn
    (s := (Icc (-r) r)ᶜ)
  have hle : (∫ v in (Icc (-r) r)ᶜ, density X v) ≤
      ∫ v in (Icc (-r) r)ᶜ, K*density (2*X) v :=
    setIntegral_mono_on hi hJ measurableSet_Icc.compl hp
  refine hle.trans ?_
  have hmono : (∫ v in (Icc (-r) r)ᶜ, K*density (2*X) v) ≤
      ∫ v, K*density (2*X) v :=
    setIntegral_le_integral (s := (Icc (-r) r)ᶜ) ((density_integrable (by positivity : 0 < 2*X)).const_mul K)
    (ae_of_all volume fun v => mul_nonneg hK (density_nonneg _ _))
  simp only [MeasureTheory.integral_const_mul,rewrite_density_mass (by positivity : 0 < 2*X),mul_one] at hmono
  rw [MeasureTheory.integral_const_mul]
  exact hmono

theorem timeWeight_range :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let timeWeight (X r a b t : ℝ) : ℝ := ∫ u in Icc a b, cutDensity X r t u
  ∀ {X r a b t : ℝ} (hX : 0 < X),
  0 ≤ timeWeight X r a b t ∧ timeWeight X r a b t ≤ 1 := by
  intro density cutDensity timeWeight X r a b t hX
  have rewrite_density_mass : ∀ {X : ℝ} (hX : 0 < X), (∫ v, density X v) = 1 := MixedCubicTimeSmoothing.density_mass
  let f (u : ℝ) := density X (u-t)
  have hf : Integrable f := (density_integrable hX).comp_sub_right t
  have hg : Integrable (cutDensity X r t) := by
    change Integrable (fun u : ℝ => (Icc (-r) r).indicator (density X) (u-t))
    exact ((density_integrable hX).indicator measurableSet_Icc).comp_sub_right t
  have hnon (u : ℝ) : 0 ≤ cutDensity X r t u :=
    Set.indicator_nonneg (fun _ _ => density_nonneg _ _) _
  refine ⟨MeasureTheory.integral_nonneg hnon, ?_⟩
  calc
    _ ≤ ∫ u in Icc a b, f u :=
      setIntegral_mono_on hg.integrableOn hf.integrableOn measurableSet_Icc
        (fun u _ => Set.indicator_le_self' (fun v _ => density_nonneg _ _) _)
    _ ≤ ∫ u, f u := setIntegral_le_integral hf (ae_of_all volume fun u => density_nonneg _ _)
    _ = _ := by
      change (∫ u, density X (u-t)) = _
      rw [MeasureTheory.integral_sub_right_eq_self,rewrite_density_mass hX]

theorem cutDensity_as_indicator :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  ∀ (X r t : ℝ),
  cutDensity X r t = (Icc (t-r) (t+r)).indicator (fun u => density X (u-t)) := by
  intro density cutDensity X r t
  funext u
  unfold cutDensity
  have he : u-t ∈ Icc (-r) r ↔ u ∈ Icc (t-r) (t+r) := ⟨
    fun h => ⟨by linarith [h.1],by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  simp only [Set.indicator_apply, he]

theorem timeWeight_centre :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let timeWeight (X r a b t : ℝ) : ℝ := ∫ u in Icc a b, cutDensity X r t u
  ∀ {X r a b t : ℝ} (hX : 0 < X) (hr : 0 ≤ r)
    (ha : a ≤ t-r) (hb : t+r ≤ b),
  1-timeWeight X r a b t ≤ Real.sqrt 2*Real.exp (-(r^2)/(2*X)) := by
  intro density cutDensity timeWeight X r a b t hX hr ha hb
  have rewrite_cutDensity_as_indicator : ∀ (X r t : ℝ), cutDensity X r t = (Icc (t-r) (t+r)).indicator (fun u => density X (u-t)) := MixedCubicTimeSmoothing.cutDensity_as_indicator
  have rewrite_density_mass : ∀ {X : ℝ} (hX : 0 < X), (∫ v, density X v) = 1 := MixedCubicTimeSmoothing.density_mass
  unfold timeWeight
  rw [rewrite_cutDensity_as_indicator, MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Icc_subset_Icc ha hb), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show t-r ≤ t+r by linarith),
    intervalIntegral.integral_comp_sub_right,
    show t-r-t = -r by ring, show t+r-t = r by ring,
    intervalIntegral.integral_of_le (show -r ≤ r by linarith), ← integral_Icc_eq_integral_Ioc]
  have h := integral_add_compl (s := Icc (-r) r) measurableSet_Icc (density_integrable hX)
  rw [rewrite_density_mass hX] at h
  have he : 1-(∫ v in Icc (-r) r, density X v) = ∫ v in (Icc (-r) r)ᶜ, density X v := by
    linarith
  rw [he]
  exact density_tail hX hr

theorem cutDensity_symm :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  ∀ (X r t u : ℝ),
  cutDensity X r t u = cutDensity X r u t := by
  intro density cutDensity X r t u
  unfold cutDensity
  have h : u-t ∈ Icc (-r) r ↔ t-u ∈ Icc (-r) r := ⟨
    fun h => ⟨by linarith [h.2],by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2],by linarith [h.1]⟩⟩
  simp only [Set.indicator_apply,h]
  split_ifs
  · unfold density
    rw [show (u-t)^2 = (t-u)^2 by ring]
  · rfl

theorem smoothing_prod_integrable :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {X r a b l u : ℝ} (hX : 0 < X) (hF : IntegrableOn F (Icc a b)),
  Integrable (Function.uncurry (fun t v => cutDensity X r t v • F t))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc l u))) := by
  intro density cutDensity E localInstance1 localInstance2 F X r a b l u hX hF
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc l u)
  let G (t v : ℝ) := cutDensity X r t v • F t
  letI : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hbound (t v : ℝ) : ‖G t v‖ ≤ (Real.sqrt (Real.pi*X))⁻¹*‖F t‖ := by
    have hn : 0 ≤ cutDensity X r t v :=
      Set.indicator_nonneg (fun _ _ => density_nonneg _ _) _
    dsimp only [G]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold cutDensity
    refine (Set.indicator_le_self' (fun v _ => density_nonneg _ _) _).trans ?_
    try unfold density
    rw [← one_div]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hX.le))
      (by positivity)
  have hK : Measurable (Function.uncurry (cutDensity X r)) := by
    have hw : Measurable ((Icc (-r) r).indicator (density X)) := by
      apply Measurable.indicator _ measurableSet_Icc
      try unfold density
      fun_prop
    exact hw.comp (by fun_prop : Measurable (fun p : ℝ×ℝ => p.2-p.1))
  change Integrable (Function.uncurry G) (μ.prod ν)
  apply (((hF.norm).comp_fst ν).const_mul (Real.sqrt (Real.pi*X))⁻¹).mono'
  · have hFs := hF.aestronglyMeasurable.comp_fst (ν := ν)
    change AEStronglyMeasurable
        ((Function.uncurry (cutDensity X r)) • (fun z : ℝ×ℝ => F z.1)) _
    exact hK.aestronglyMeasurable.smul hFs
  · exact ae_of_all _ (fun (t,v) => hbound t v)

theorem smoothing_inner_eq :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {X r a b v : ℝ} (hr : 0 ≤ r) (hl : a ≤ v-r) (hu : v+r ≤ b),
  (∫ t in Icc a b, cutDensity X r t v • F t) =
      ∫ t in (v-r)..(v+r), density X (t-v) • F t := by
  intro density cutDensity E localInstance1 localInstance2 F X r a b v hr hl hu
  have rewrite_cutDensity_as_indicator : ∀ (X r t : ℝ), cutDensity X r t = (Icc (t-r) (t+r)).indicator (fun u => density X (u-t)) := MixedCubicTimeSmoothing.cutDensity_as_indicator
  have rewrite_cutDensity_symm : ∀ (X r t u : ℝ), cutDensity X r t u = cutDensity X r u t := MixedCubicTimeSmoothing.cutDensity_symm
  have hsub : Icc (v-r) (v+r) ⊆ Icc a b := Icc_subset_Icc hl hu
  have hf (t : ℝ) : cutDensity X r t v • F t =
      (Icc (v-r) (v+r)).indicator (fun t => density X (t-v) • F t) t := by
    rw [rewrite_cutDensity_symm,congrFun (rewrite_cutDensity_as_indicator X r v) t]
    exact (congrFun (Set.indicator_smul_left (Icc (v-r) (v+r))
      (fun t => density X (t-v)) F) t).symm
  simp_rw [hf]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr hsub,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show v-r ≤ v+r by linarith)]

theorem smoothing_exchange :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let timeWeight (X r a b t : ℝ) : ℝ := ∫ u in Icc a b, cutDensity X r t u
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} {X r a b l u : ℝ} (hX : 0 < X) (hr : 0 ≤ r)
    (hl : a ≤ l-r) (hu : u+r ≤ b) (hF : IntegrableOn F (Icc a b)),
  (∫ t in Icc a b, timeWeight X r l u t • F t) =
      ∫ v in Icc l u, ∫ t in (v-r)..(v+r), density X (t-v) • F t := by
  intro density cutDensity timeWeight E localInstance1 localInstance2 localInstance3 F X r a b l u hX hr hl hu hF
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc l u)
  let G (t v : ℝ) := cutDensity X r t v • F t
  have hFG : Integrable (Function.uncurry G) (μ.prod ν) := smoothing_prod_integrable hX hF
  have heq (t : ℝ) : (∫ v, G t v ∂ν) = timeWeight X r l u t • F t := by
    dsimp only [G,ν,timeWeight]
    rw [integral_smul_const]
  simp_rw [← heq]
  have hswap := integral_integral_swap hFG
  change (∫ t, ∫ v, G t v ∂ν ∂μ) = _
  rw [hswap]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  exact smoothing_inner_eq hr (by linarith [hv.1]) (by linarith [hv.2])

end

end MixedCubicTimeSmoothing

end

section

/- Quantitative transfer from frozen windows and the two boundary strips. -/

namespace MixedCubicSmoothingBound

open MeasureTheory Set Real
open MixedCubicTimeSmoothing
open scoped Interval

/-- The time smoothing error in the interior is bounded using the Gaussian
tail. On the boundary strips it is bounded by the absolute integral. -/
theorem weighted_endpoint_error :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let timeWeight (X r a b t : ℝ) : ℝ := ∫ u in Icc a b, cutDensity X r t u
  ∀ {F : ℝ → ℝ} {X r a b l u M : ℝ}
    (hX : 0 < X) (hr : 0 ≤ r) (ha : a ≤ l-r) (hb : u+r ≤ b)
    (hmid : l+r ≤ u-r)
    (hF : IntegrableOn F (Icc a b)) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc a b, |F t| ≤ M),
  ‖∫ t in Icc a b, (1-timeWeight X r l u t)*F t‖ ≤
      (∫ t in Icc a (l+r), |F t|)+(∫ t in Icc (u-r) b, |F t|)+
      (b-a)*M*(Real.sqrt 2*Real.exp (-(r^2)/(2*X))) := by
  intro density cutDensity timeWeight F X r a b l u M hX hr ha hb hmid hF hM hbound
  let W := timeWeight X r l u
  let δ := Real.sqrt 2*Real.exp (-(r^2)/(2*X))
  have hl : a ≤ l+r := by linarith
  have hu : u-r ≤ b := by linarith
  have hab : a ≤ b := hl.trans (hmid.trans hu)
  have hWi : AEStronglyMeasurable W (volume.restrict (Icc a b)) := by
    change AEStronglyMeasurable (fun t => ∫ u, Function.uncurry (cutDensity X r) (t,u)
      ∂(volume.restrict (Icc l u))) (volume.restrict (Icc a b))
    apply AEStronglyMeasurable.integral_prod_right'
    have hmeas : Measurable ((Icc (-r) r).indicator (density X)) := by
      apply Measurable.indicator _ measurableSet_Icc
      unfold density
      fun_prop
    exact (hmeas.comp (by fun_prop : Measurable (fun p : ℝ×ℝ => p.2-p.1))).aestronglyMeasurable
  have hErrI : IntegrableOn (fun t => (1-W t)*F t) (Icc a b) := by
    apply hF.norm.mono'
    · exact (aestronglyMeasurable_const.sub hWi).mul hF.aestronglyMeasurable
    · filter_upwards [] with t
      have h := timeWeight_range (r := r) (a := l) (b := u) (t := t) hX
      rw [norm_mul,Real.norm_eq_abs (1-W t),abs_of_nonneg (sub_nonneg.mpr h.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h.1)
  let G (t : ℝ) := ‖(1-W t)*F t‖
  have hG : IntegrableOn G (Icc a b) := hErrI.norm
  have hGi {p q : ℝ} (hpq : p ≤ q) (hsub : Icc p q ⊆ Icc a b) : IntervalIntegrable G volume p q :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr (hG.mono_set hsub)
  have hG1 := hGi hl (Icc_subset_Icc le_rfl (hmid.trans hu))
  have hG2 := hGi hmid (Icc_subset_Icc hl hu)
  have hG3 := hGi hu (Icc_subset_Icc (hl.trans hmid) le_rfl)
  have hFn : IntegrableOn (fun t => |F t|) (Icc a b) := hF.norm
  have hg (t : ℝ) : G t ≤ |F t| := by
    dsimp [G,W]
    obtain ⟨h₀,h₁⟩ := timeWeight_range (r := r) (a := l) (b := u) (t := t) hX
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hleft : (∫ t in a..(l+r), G t) ≤ ∫ t in Icc a (l+r), |F t| := by
    rw [intervalIntegral.integral_of_le hl,integral_Icc_eq_integral_Ioc]
    have hf' := hFn.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (hmid.trans hu)))
    exact setIntegral_mono hG1.1 hf' hg
  have hright : (∫ t in (u-r)..b, G t) ≤ ∫ t in Icc (u-r) b, |F t| := by
    rw [intervalIntegral.integral_of_le hu,integral_Icc_eq_integral_Ioc]
    have hf' := hFn.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (hl.trans hmid) le_rfl))
    exact setIntegral_mono hG3.1 hf' hg
  have hcentre : (∫ t in (l+r)..(u-r), G t) ≤ (b-a)*M*δ := by
    have hpt (t : ℝ) (ht : t ∈ Icc (l+r) (u-r)) : G t ≤ M*δ := by
      have h0 := timeWeight_range (r := r) (a := l) (b := u) (t := t) hX
      have h1 := timeWeight_centre hX hr (show l ≤ t-r by linarith [ht.1])
        (show t+r ≤ u by linarith [ht.2])
      have h2 := hbound t ((Icc_subset_Icc hl hu) ht)
      dsimp only [G,W,δ]
      change |(1-timeWeight X r l u t)*F t| ≤ _
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h0.2),mul_comm M]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    refine (intervalIntegral.integral_mono_on hmid hG2 intervalIntegrable_const hpt).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hG1 (hG2.trans hG3)
  have hsum' := intervalIntegral.integral_add_adjacent_intervals hG2 hG3
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ t in Icc a b, G t) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, ← hsum, ← hsum']
  linarith only [hleft,hright,hcentre]

/-- After exchanging the two integrals, the averaged freezing error is bounded
by its single time majorant. -/
theorem weighted_interior_bound :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let timeWeight (X r a b t : ℝ) : ℝ := ∫ u in Icc a b, cutDensity X r t u
  ∀ {F G : ℝ → ℝ} {X r a b l u J : ℝ}
    (hX : 0 < X) (hlu : l ≤ u)
    (hF : IntegrableOn F (Icc a b)) (hG : IntegrableOn G (Icc a b))
    (hG₀ : ∀ t, 0 ≤ G t)
    (hInner : ∀ v ∈ Icc l u,
      ‖∫ t in Icc a b, cutDensity X r t v*F t‖ ≤
        J+∫ t in Icc a b, cutDensity X r t v*G t),
  ‖∫ t in Icc a b, timeWeight X r l u t*F t‖ ≤
      (u-l)*J+∫ t in Icc a b, G t := by
  intro density cutDensity timeWeight F G X r a b l u J hX hlu hF hG hG₀ hInner
  let W (t : ℝ) := timeWeight X r l u t
  let FF (t v : ℝ) := cutDensity X r t v*F t
  let GG (t v : ℝ) := cutDensity X r t v*G t
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc l u)
  have hIF : Integrable (Function.uncurry FF) (μ.prod ν) := smoothing_prod_integrable hX hF
  have hIG : Integrable (Function.uncurry GG) (μ.prod ν) := smoothing_prod_integrable hX hG
  have hfe (t : ℝ) : (∫ v, FF t v ∂ν) = W t*F t := by
    dsimp only [FF,ν,W,timeWeight]
    exact MeasureTheory.integral_mul_const _ _
  have hge (t : ℝ) : (∫ v, GG t v ∂ν) = W t*G t := by
    dsimp only [GG,ν,W,timeWeight]
    exact MeasureTheory.integral_mul_const _ _
  have hGF : Integrable (fun t => W t*G t) μ := by
    simp_rw [← hge]
    exact hIG.integral_prod_left
  have hF' : IntegrableOn (fun v => ∫ t in Icc a b, FF t v) (Icc l u) :=
    hIF.swap.integral_prod_left
  have hG' : IntegrableOn (fun v => ∫ t in Icc a b, GG t v) (Icc l u) :=
    hIG.swap.integral_prod_left
  have hC : IntegrableOn (fun _ : ℝ => J) (Icc l u) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  change ‖∫ t, W t*F t ∂μ‖ ≤ _
  simp_rw [← hfe]
  rw [integral_integral_swap hIF]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := setIntegral_mono_on hF'.norm (hC.add hG') measurableSet_Icc hInner
  simp only [Pi.add_apply] at hm
  rw [integral_add hC hG',setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hlu,
    ← integral_integral_swap hIG] at hm
  simp_rw [hge] at hm
  refine hm.trans (add_le_add_right ?_ _)
  apply integral_mono hGF hG
  intro t
  exact mul_le_of_le_one_left (hG₀ t) (timeWeight_range hX).2

theorem raw_dyadic_bound :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let timeWeight (X r a b t : ℝ) : ℝ := ∫ u in Icc a b, cutDensity X r t u
  ∀ {F G : ℝ → ℝ} {X r a b l u M J : ℝ}
    (hX : 0 < X) (hr : 0 ≤ r) (ha : a ≤ l-r) (hb : u+r ≤ b)
    (hmid : l+r ≤ u-r) (hF : IntegrableOn F (Icc a b))
    (hG : IntegrableOn G (Icc a b)) (hG₀ : ∀ t, 0 ≤ G t) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc a b, |F t| ≤ M)
    (hInner : ∀ v ∈ Icc l u,
      ‖∫ t in Icc a b, cutDensity X r t v*F t‖ ≤
        J+∫ t in Icc a b, cutDensity X r t v*G t),
  ‖∫ t in a..b, F t‖ ≤
      (∫ t in Icc a (l+r), |F t|)+(∫ t in Icc (u-r) b, |F t|)+
      (b-a)*M*(Real.sqrt 2*Real.exp (-(r^2)/(2*X)))+(u-l)*J+∫ t in Icc a b, G t := by
  intro density cutDensity timeWeight F G X r a b l u M J hX hr ha hb hmid hF hG hG₀ hM hbound hInner
  have hab : a ≤ b := by linarith
  have hlu : l ≤ u := by linarith
  let W := timeWeight X r l u
  have hIF := smoothing_prod_integrable (F := F) (r := r) (l := l) (u := u) hX hF
  have he (t : ℝ) : (∫ v in Icc l u, cutDensity X r t v*F t) = W t*F t := by
    unfold W timeWeight
    exact MeasureTheory.integral_mul_const _ _
  have hi : IntegrableOn (fun t => W t*F t) (Icc a b) := by
    simp_rw [← he]
    exact hIF.integral_prod_left
  have hf' : IntegrableOn (fun t => (1-W t)*F t) (Icc a b) := by
    simp only [sub_mul,one_mul]
    exact hF.sub hi
  have heq : (∫ t in a..b, F t) =
      (∫ t in Icc a b, (1-W t)*F t)+(∫ t in Icc a b, W t*F t) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← integral_add hf' hi]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have hb₁ := weighted_endpoint_error hX hr ha hb hmid hF hM hbound
  have hb₂ := weighted_interior_bound hX hlu hF hG hG₀ hInner
  dsimp only [W]
  linarith only [hb₁,hb₂]

end MixedCubicSmoothingBound

end

section

/- The two remaining estimates after the frozen-window contour deformation. -/

namespace MixedCubicBlockTransfer

open Complex Real MeasureTheory Set Finset Filter
open MixedCubicTimeIntegral MixedCubicFrozen MixedCubicWindow
open MixedCubicTimeSmoothing MixedCubicSmoothingBound
open scoped Interval Classical Topology


noncomputable section

theorem cutoff_le_X :
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  ∀ {X t : ℝ} (hX : 0 ≤ X)
    (ht : 0 ≤ t) (htX : t ≤ 2*X),
  (cutoff t : ℝ) ≤ X := by
  intro cutoff X t hX ht htX
  have hp : 0 < 2*Real.pi := by positivity
  refine (Nat.floor_le (div_nonneg ht hp.le)).trans ?_
  apply (div_le_iff₀ hp).mpr
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [mul_nonneg hX (sub_nonneg.mpr hπ)]

theorem rotate_norm_real :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  ∀ (t : ℝ),
  ‖rotation t‖ = 1 := by
  intro line rotation t
  have hγ : Gammaℝ (line t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num [line])
  unfold rotation; rw [norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hγ)]

theorem abs_exterior_le :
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
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  ∀ {X T t : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (ht : t ∈ Icc X (2*X)),
  |exterior T t| ≤ (48*X*Real.log X)^3 := by
  intro line rotation coef cutoff box inside term projected spectral rotate mode divWeight ratio mass exterior X T t hX hL ht
  have rewrite_rotate_norm_real : ∀ (t : ℝ), ‖rotation t‖ = 1 := MixedCubicBlockTransfer.rotate_norm_real
  have rewrite_mass_nonneg : ∀ (x : (ℕ × ℕ × ℕ)), 0 ≤ mass x := MixedCubicFrozen.mass_nonneg
  have rewrite_term_eq : ∀ (x : (ℕ × ℕ × ℕ)) (t : ℝ), term x t = ((mass x : ℂ)*mode (ratio x) t).re := MixedCubicFrozen.term_eq
  have rewrite_rotate_real : ∀ (t : ℝ), rotate t = rotation t := MixedCubicPhaseExact.rotate_real
  let N := cutoff t
  have hnX : (N:ℝ) ≤ X := cutoff_le_X (by linarith) (by linarith [ht.1]) ht.2
  have hlN : 1+Real.log N ≤ 2*Real.log X := by
    by_cases hn : N=0
    · simp [hn]; linarith
    · have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith [Real.log_le_log hp hnX]
  have hsX : Real.sqrt N ≤ X := by
    refine (Real.sqrt_le_sqrt hnX).trans ?_
    nlinarith [Real.sq_sqrt (show 0 ≤ X by linarith), Real.one_le_sqrt.mpr hX]
  have hb : (∑ x ∈ box N,mass x) ≤ (48*X*Real.log X)^3 := by
    refine (MixedCubicFrozenBlock.box_mass_bound N).trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    calc
      _ ≤ 24*X*(2*Real.log X) := mul_le_mul (mul_le_mul_of_nonneg_left hsX (by norm_num))
        hlN (by
          have : 0 ≤ Real.log (N:ℝ) := by
            by_cases hn : N=0
            · simp [hn]
            · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
          positivity) (by positivity)
      _ = _ := by ring
  let S := @Finset.filter (ℕ × ℕ × ℕ) (fun x => ¬inside T x) (Classical.decPred _) (box N)
  change |∑ x ∈ S, term x t| ≤ _
  have hterm (x : (ℕ × ℕ × ℕ)) : |term x t| ≤ mass x := by
    rw [rewrite_term_eq]
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul]; unfold mode; rw [
      rewrite_rotate_real,norm_mul,rewrite_rotate_norm_real,norm_exp]
    have hre : ((-I)*(t:ℂ)*(Real.log (ratio x):ℂ)).re = 0 := by simp [mul_re,mul_im]
    rw [hre,Real.exp_zero,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rewrite_mass_nonneg x)]
  calc
    _ ≤ ∑ x ∈ S, |term x t| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun x => term x t)
    _ ≤ ∑ x ∈ box N,mass x :=
      (Finset.sum_le_sum (fun x _ => hterm x)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (@Finset.filter_subset (ℕ × ℕ × ℕ) (fun x => ¬inside T x) (Classical.decPred _) (box N))
          (fun x _ _ => rewrite_mass_nonneg x))
    _ ≤ _ := hb

theorem frozen_abs_window :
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
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let window (X x : ℝ) (z : ℂ) : ℂ :=
    Complex.exp (-(z-x)^2/X)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let frozenExterior (T X u t : ℝ) : ℝ :=
    let N := cutoff (u-120*Real.sqrt (X*Real.log X))
    ∑ x ∈ (box N).filter (fun x => ¬inside T x), term x t
  ∀ {T X B u Y : ℝ}
    (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) (hY₁ : 2 ≤ Y) (hYX : Y ≤ X/120)
    (hY : Y = Real.sqrt (X*Real.log X)) (hXu : X+60*Y ≤ u) (huB : u+60*Y ≤ B)
    (hBX : B ≤ 2*X) (hBT : B ≤ T),
  ‖∫ t in (u-30*Y)..(u+30*Y), density X (t-u)*frozenExterior T X u t‖ ≤
      (2/X^7)*(48*X*Real.log X)^3 := by
  intro line rotation coef cutoff box entry inside term spectral rotate mode window divWeight ratio mass frozen density frozenExterior T X B u Y hX hL hY₁ hYX hY hXu huB hBX hBT
  have rewrite_frozen_re : ∀ (s : Finset (ℕ × ℕ × ℕ)) (t : ℝ), (frozen s t).re = ∑ x ∈ s, term x t := MixedCubicFrozen.frozen_re
  let N := cutoff (u-120*Y)
  let S := (box N).filter (fun x => ¬inside T x)
  have hX₀ : 0 < X := by linarith
  have hYsq : Y^2 = X*Real.log X := by rw [hY,Real.sq_sqrt (by positivity)]
  have hNu : 0 ≤ u-120*Y := by linarith
  have hnX : (N:ℝ) ≤ X := cutoff_le_X hX₀.le hNu (by linarith)
  have hN (x : (ℕ × ℕ × ℕ)) (hx : x ∈ box N) : entry x ≤ u-120*Y :=
    (entry_le_iff_mem hNu).mpr hx
  have hf := MixedCubicFrozenBlock.frozen_exterior_window
    hX₀ hY₁ hYX hYsq hL (by linarith) (huB.trans hBT) (huB.trans hBX) hN
  have hfr (t : ℝ) : frozenExterior T X u t = (frozen S t).re := by rw [rewrite_frozen_re]; simp [frozenExterior,S,N,hY]
  have hden : 1 ≤ Real.sqrt (Real.pi*X) := Real.one_le_sqrt.mpr
    (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hX)
  have hcont : ContinuousOn (fun t : ℝ => window X u t*frozen S t) (Icc (u-30*Y) (u+30*Y)) := by
    have hf₀ : ContinuousOn (frozen S) {z : ℂ | 0 < z.re} :=
      (frozen_differentiableOn (fun z hz => (show 0 < z.re from hz).ne') S).continuousOn
    have htS : Set.MapsTo (fun t : ℝ => (t:ℂ)) (Icc (u-30*Y) (u+30*Y))
        {z : ℂ | 0 < z.re} := by
      intro t ht
      change 0 < t
      linarith only [ht.1,hX,hXu,hY₁]
    have hf' := hf₀.comp Complex.continuous_ofReal.continuousOn htS
    exact (show Continuous (fun t : ℝ => window X u t) by unfold window; fun_prop).continuousOn.mul hf'
  have hInt : IntervalIntegrable (fun t : ℝ => window X u t*frozen S t) volume
      (u-30*Y) (u+30*Y) :=
    hcont.intervalIntegrable_of_Icc (show u-30*Y ≤ u+30*Y by linarith)
  have hR := Complex.reCLM.intervalIntegral_comp_comm hInt
  change (∫ t : ℝ in (u-30*Y)..(u+30*Y), (window X u t*frozen S t).re) =
    (∫ t : ℝ in (u-30*Y)..(u+30*Y), window X u t*frozen S t).re at hR
  have he (t : ℝ) : density X (t-u)*frozenExterior T X u t =
      (Real.sqrt (Real.pi*X))⁻¹ * (window X u t*frozen S t).re := by
    rw [hfr]
    have hw : window X u t = (Real.exp (-(t-u)^2/X):ℂ) := by
      unfold window
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hw,Complex.re_ofReal_mul]
    unfold density
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, hR, norm_mul, Real.norm_eq_abs ((Real.sqrt (Real.pi*X))⁻¹),
    abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hden)).trans ?_
  refine (Complex.abs_re_le_norm _).trans (hf.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (MixedCubicFrozenBlock.box_mass_bound N).trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  have hlog : 1+Real.log N ≤ 2*Real.log X := by
    by_cases hn : N=0
    · simp [hn]; linarith
    · have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith [Real.log_le_log hp hnX]
  have hsX : Real.sqrt N ≤ X := by
    refine (Real.sqrt_le_sqrt hnX).trans ?_
    nlinarith [Real.sq_sqrt hX₀.le,Real.one_le_sqrt.mpr hX]
  calc
    _ ≤ 24*X*(2*Real.log X) := mul_le_mul (mul_le_mul_of_nonneg_left hsX (by norm_num))
      hlog (by
        have : 0 ≤ Real.log (N:ℝ) := by
          by_cases hn : N=0
          · simp [hn]
          · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
        positivity) (by positivity)
    _ = _ := by ring

theorem weighted_slice :
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  ∀ {F : ℝ → ℝ} {X v a b : ℝ} (hX : 0 < X) (hab : a ≤ b)
    (hF : IntegrableOn F (Icc a b)),
  IntervalIntegrable (fun t => density X (t-v)*F t) volume a b := by
  intro density F X v a b hX hab hF
  have rewrite_density_nonneg : ∀ (X v : ℝ), 0 ≤ density X v := MixedCubicTimeSmoothing.density_nonneg
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hD : Continuous (fun t => density X (t-v)) := by try unfold density; fun_prop
  apply Integrable.bdd_mul (c := 1/Real.sqrt (Real.pi*X)) hF hD.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (rewrite_density_nonneg _ _)]
  try unfold density
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hX.le)) (by positivity)

theorem eventual_window :
    ∃ A ≥ 1, ∀ X ≥ A, 1 ≤ Real.log X ∧
      2 ≤ Real.sqrt (X*Real.log X) ∧ Real.sqrt (X*Real.log X) ≤ X/120 := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < (1:ℝ)/14400 by norm_num)
  have hev : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X ∧
      2 ≤ Real.sqrt (X*Real.log X) ∧ Real.sqrt (X*Real.log X) ≤ X/120 := by
    filter_upwards [eventually_ge_atTop (4:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,h]
      with X hX hL hb
    have hn : 0 ≤ X := by linarith
    have hlog : 0 ≤ Real.log X := by linarith
    simp only [Real.norm_eq_abs,id,abs_of_nonneg hlog,abs_of_nonneg hn] at hb
    refine ⟨hL,?_,?_⟩
    · apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hL hn,hX]
    · apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      have hp := mul_le_mul_of_nonneg_left hb hn
      nlinarith only [hp]
  obtain ⟨A,hA⟩ := eventually_atTop.mp hev
  exact ⟨max 1 A,le_max_left ..,fun X hX => hA X ((le_max_right ..).trans hX)⟩

theorem power_budget {X L Y : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L)
    (hlog : L = Real.log X) (hY : Y^2 = X*L) :
    X*(48*X*L)^3*(Real.sqrt 2*Real.exp (-((30*Y)^2)/(2*X))) +
      X*((2/X^7)*(48*X*L)^3) ≤ 4*(48:ℝ)^3*(X*L^8*Real.sqrt L) := by
  have hX₀ : 0 < X := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hroot : Real.sqrt (2:ℝ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have he : -(30*Y)^2/(2*X) = -450*L := by field_simp; nlinarith only [hY]
  have ht : Real.exp (-(30*Y)^2/(2*X)) ≤ Real.exp (-3*L) :=
    Real.exp_le_exp.mpr (by rw [he]; linarith)
  have hl : L^3 ≤ L^8*Real.sqrt L := by
    have hs := Real.one_le_sqrt.mpr hL
    exact (pow_le_pow_right₀ hL (by norm_num : 3 ≤ 8)).trans
      (le_mul_of_one_le_right (by positivity) hs)
  have hExp : Real.exp (-3*L) = (X^3)⁻¹ := by
    rw [hlog,show -3*Real.log X = -(Real.log (X^3)) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg,Real.exp_log (by positivity)]
  rw [hExp] at ht
  have h1 : X*(48*X*L)^3*(Real.sqrt 2*Real.exp (-((30*Y)^2)/(2*X))) ≤
      2*(48:ℝ)^3*X*L^3 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hroot ht (by positivity) (by norm_num))
      (by positivity : 0 ≤ X*(48*X*L)^3)).trans_eq ?_
    field_simp
  have h2 : X*((2/X^7)*(48*X*L)^3) ≤ 2*(48:ℝ)^3*X*L^3 := by
    calc
      _ = (2*(48:ℝ)^3*X*L^3)/X^4 := by field_simp
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hX)
  have h3 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(48:ℝ)^3*X by positivity)
  nlinarith only [h1,h2,h3]


end

end MixedCubicBlockTransfer

end

section

namespace MixedCubicBlockTransfer

open Complex Real MeasureTheory Set Finset Filter
open MixedCubicTimeIntegral MixedCubicFrozen MixedCubicWindow
open MixedCubicTimeSmoothing MixedCubicSmoothingBound
open scoped Interval Classical Topology


noncomputable section

set_option maxHeartbeats 600000 in
theorem from_boundary_and_cutoff :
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
  let density (X v : ℝ) : ℝ := Real.exp (-(v^2)/X)/Real.sqrt (Real.pi*X)
  let cutDensity (X r t u : ℝ) : ℝ := (Icc (-r) r).indicator (density X) (u-t)
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  let frozenExterior (T X u t : ℝ) : ℝ :=
    let N := cutoff (u-120*Real.sqrt (X*Real.log X))
    ∑ x ∈ (box N).filter (fun x => ¬inside T x), term x t
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let BoundaryEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ X T a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X → b ≤ T →
        b-a ≤ 180*Real.sqrt (X*Real.log X) →
        (∫ t in Icc a b, |exterior T t|) ≤ C*envelope X
  let CutoffEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ X B T : ℝ, A ≤ X → X ≤ B → B ≤ 2*X → B ≤ T →
        let Y := Real.sqrt (X*Real.log X)
        ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t) ∧ IntegrableOn G (Icc X B) ∧
          (∫ t in Icc X B, G t) ≤ C*envelope X ∧
          ∀ u ∈ Icc (X+60*Y) (B-60*Y), ∀ t ∈ Icc (u-30*Y) (u+30*Y),
            |exterior T t-frozenExterior T X u t| ≤ G t
  ∀ (hBoundary : BoundaryEstimate) (hCutoff : CutoffEstimate),
  OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2 := by
  intro line rotation coef cutoff box inside term projected density cutDensity exterior frozenExterior envelope BoundaryEstimate CutoffEstimate hBoundary hCutoff
  have rewrite_density_nonneg : ∀ (X v : ℝ), 0 ≤ density X v := MixedCubicTimeSmoothing.density_nonneg
  obtain ⟨A₁,C₁,hA₁,hC₁,hbdy⟩ := hBoundary
  obtain ⟨A₂,C₂,hA₂,hC₂,hcut⟩ := hCutoff
  obtain ⟨A₃,hA₃,hwindow⟩ := eventual_window
  let A := max A₁ (max A₂ A₃)
  let C := 2*C₁+C₂+4*(48:ℝ)^3
  apply MixedCubicTarget.target_from_dyadic (show 1 ≤ A from hA₁.trans (le_max_left ..))
    (show 0 ≤ C by dsimp [C]; positivity)
  intro T X B hAX hXB hBT hBX
  let L := Real.log X
  let Y := Real.sqrt (X*L)
  let M := (48*X*L)^3
  let J := (2/X^7)*M
  have hX : 1 ≤ X := hA₁.trans ((le_max_left ..).trans hAX)
  have hX₀ : 0 < X := by linarith
  have hA₁X : A₁ ≤ X := (le_max_left ..).trans hAX
  have hA₂X : A₂ ≤ X := ((le_max_left A₂ A₃).trans (le_max_right A₁ _)).trans hAX
  have hA₃X : A₃ ≤ X := ((le_max_right A₂ A₃).trans (le_max_right A₁ _)).trans hAX
  obtain ⟨hL,hY₁,hYX⟩ := hwindow X hA₃X
  have hY₀ : 0 ≤ Y := Real.sqrt_nonneg _
  have hYsq : Y^2 = X*L := Real.sq_sqrt (by dsimp [L]; positivity)
  have hF : IntegrableOn (exterior T) (Icc X B) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hXB).mp
      (@projected_integrable (fun x => ¬inside T x) (Classical.decPred _) X B)
  have henv : 0 ≤ envelope X := by unfold envelope; positivity
  change ‖∫ t in X..B, exterior T t‖ ≤ C*X*(L^8*Real.sqrt L)
  rw [show C*X*(L^8*Real.sqrt L) = C*envelope X by dsimp [L,envelope]; ring]
  by_cases hBshort : B-X ≤ 180*Y
  · rw [intervalIntegral.integral_of_le hXB,← integral_Icc_eq_integral_Ioc]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact (hbdy X T X B hA₁X le_rfl hXB hBX hBT hBshort).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) henv)
  let l := X+60*Y
  let u := B-60*Y
  let r := 30*Y
  have hl : X ≤ l-r := by dsimp [l,r]; linarith
  have hu : u+r ≤ B := by dsimp [u,r]; linarith
  have hmid : l+r ≤ u-r := by dsimp [l,u,r]; linarith
  obtain ⟨G,hG₀,hG,hGm,herr⟩ := hcut X B T hA₂X hXB hBX hBT
  have hinner (v : ℝ) (hv : v ∈ Icc l u) :
      ‖∫ t in Icc X B, cutDensity X r t v*exterior T t‖ ≤
        J+∫ t in Icc X B, cutDensity X r t v*G t := by
    have hv₀ : X ≤ v-r := hl.trans (sub_le_sub_right hv.1 _)
    have hv₁ : v+r ≤ B := (add_le_add_left hv.2 r).trans hu
    have hab : v-r ≤ v+r := by dsimp [r]; linarith
    have hmr : (Icc (v-r) (v+r)) ⊆ Icc X B := Icc_subset_Icc hv₀ hv₁
    have hfcont : Continuous (frozenExterior T X v) := by
      unfold frozenExterior
      exact continuous_finsetSum _ (fun x _ => term_continuous x)
    have hif := weighted_slice (v := v) hX₀ hab (hF.mono_set hmr)
    have hig := weighted_slice (v := v) hX₀ hab (hG.mono_set hmr)
    have hifroz := weighted_slice (v := v) hX₀ hab hfcont.integrableOn_Icc
    have hdiff : IntervalIntegrable
        (fun t => density X (t-v)*exterior T t-density X (t-v)*frozenExterior T X v t)
        volume (v-r) (v+r) := by simpa only [Pi.sub_apply] using hif.sub hifroz
    have hbound : ‖∫ t in (v-r)..(v+r), density X (t-v)*exterior T t-
        density X (t-v)*frozenExterior T X v t‖ ≤ ∫ t in (v-r)..(v+r), density X (t-v)*G t := by
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      apply intervalIntegral.integral_mono_on hab hdiff.norm hig
      intro t ht
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (rewrite_density_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (herr v hv t ht) (rewrite_density_nonneg _ _)
    have hfro := frozen_abs_window hX hL hY₁ hYX rfl hv.1
      (by dsimp [u] at hv; linarith [hv.2]) hBX hBT
    have hs₁ := smoothing_inner_eq (F := exterior T) (X := X) (by dsimp [r]; linarith) hv₀ hv₁
    have hs₂ := smoothing_inner_eq (F := G) (X := X) (by dsimp [r]; linarith) hv₀ hv₁
    simp only [smul_eq_mul] at hs₁ hs₂
    rw [hs₁,hs₂]
    rw [intervalIntegral.integral_sub hif hifroz] at hbound
    let P := ∫ t in (v-r)..(v+r), density X (t-v)*exterior T t
    let Q := ∫ t in (v-r)..(v+r), density X (t-v)*frozenExterior T X v t
    change ‖P‖ ≤ _
    rw [show P = Q+(P-Q) by ring]
    exact (norm_add_le _ _).trans (add_le_add hfro hbound)
  have hraw := raw_dyadic_bound (F := exterior T) (G := G) (X := X)
    hX₀ (by dsimp [r]; linarith) hl hu hmid hF hG hG₀ (show 0 ≤ M by dsimp [M]; positivity)
    (fun t ht => abs_exterior_le hX hL ((Icc_subset_Icc le_rfl hBX) ht)) hinner
  have hleft := hbdy X T X (l+r) hA₁X le_rfl (by linarith)
    (hmid.trans ((show u-r ≤ B by linarith).trans hBX))
    (hmid.trans ((show u-r ≤ B by linarith).trans hBT)) (by dsimp [l,r]; linarith)
  have hright := hbdy X T (u-r) B hA₁X (by linarith)
    (by linarith) hBX hBT (by dsimp [u,r]; linarith)
  have hf₀ : (B-X)*M*(Real.sqrt 2*Real.exp (-(r^2)/(2*X))) +
      (u-l)*J ≤ 4*(48:ℝ)^3*envelope X := by
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : B-X ≤ X) (by dsimp [M]; positivity)) (by positivity))
      (mul_le_mul_of_nonneg_right (show u-l ≤ X by dsimp [l,u]; linarith only [hBX,hY₀])
        (by dsimp [J,M]; positivity))).trans ?_
    exact power_budget hX hL rfl hYsq
  dsimp only [C]
  nlinarith only [hraw,hleft,hright,hGm,hf₀]

end

end MixedCubicBlockTransfer

end

section

namespace MixedCubicSpacing

open Real Set Finset

/-- Distinct rational frequencies arising from bounded triples have a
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

/-- Move a real comparison point into a gap, giving a uniform positive
margin without changing any member of the finite upper or lower sets. -/
theorem comparison_in_gap (S : Finset ℝ) {δ u : ℝ} (_hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y-x) :
    ∃ a, (∀ x ∈ S, x ≤ u → x ≤ a-δ/2) ∧ (∀ x ∈ S, u < x → a+δ/2 ≤ x) := by
  classical
  let R := S.filter (fun x => u < x)
  by_cases hR : R.Nonempty
  · let b := R.min' hR
    have hb := Finset.mem_filter.mp (R.min'_mem hR)
    refine ⟨b-δ/2, ?_, ?_⟩
    · intro x hx hxu
      have hh := hsep x hx b hb.1 (hxu.trans_lt hb.2)
      linarith
    · intro x hx hux
      have hh := R.min'_le x (Finset.mem_filter.mpr ⟨hx,hux⟩)
      dsimp only [b]
      linarith
  · refine ⟨u+δ/2, ?_, ?_⟩
    · intro x hx hxu
      linarith
    · intro x hx hux
      exact False.elim (hR ⟨x,Finset.mem_filter.mpr ⟨hx,hux⟩⟩)

end MixedCubicSpacing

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

/-- The normalized Fourier coefficients of an initial interval have total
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

namespace MixedCubicCutoffError

open Complex Finset Real
open MixedCubicTwistEnergy

theorem product_cutoff_error {a b c A B C : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ‖a-A‖ ≤ δ) (hb : ‖b-B‖ ≤ δ) (hc : ‖c-C‖ ≤ δ) :
    ‖a*b*c-A*B*C‖ ≤ 3*δ*(‖a‖^2+‖b‖^2+‖c‖^2+δ^2) := by
  have hA : ‖A‖ ≤ ‖a‖+δ := calc
    ‖A‖ = ‖a-(a-A)‖ := by ring_nf
    _ ≤ ‖a‖+‖a-A‖ := norm_sub_le _ _
    _ ≤ _ := by gcongr
  have hB : ‖B‖ ≤ ‖b‖+δ := calc
    ‖B‖ = ‖b-(b-B)‖ := by ring_nf
    _ ≤ ‖b‖+‖b-B‖ := norm_sub_le _ _
    _ ≤ _ := by gcongr
  have hprod : ‖b‖*‖c‖+(‖a‖+δ)*‖c‖+(‖a‖+δ)*(‖b‖+δ) ≤
      3*(‖a‖^2+‖b‖^2+‖c‖^2+δ^2) := by
    nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖),
      sq_nonneg (‖a‖-δ),sq_nonneg (‖b‖-δ),sq_nonneg (‖c‖-δ),
      sq_nonneg ‖a‖,sq_nonneg ‖b‖,sq_nonneg ‖c‖,sq_nonneg δ]
  calc
    _ = ‖(a-A)*b*c + A*(b-B)*c + A*B*(c-C)‖ := by ring_nf
    _ ≤ ‖(a-A)*b*c‖+‖A*(b-B)*c‖+‖A*B*(c-C)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ δ*‖b‖*‖c‖ + (‖a‖+δ)*δ*‖c‖ + (‖a‖+δ)*(‖b‖+δ)*δ := by
      simp only [norm_mul]
      gcongr
    _ = δ*(‖b‖*‖c‖+(‖a‖+δ)*‖c‖+(‖a‖+δ)*(‖b‖+δ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hprod hδ).trans_eq (by ring)

theorem weighted_fringes :
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  ∀ {S : Finset ℕ} {a b M : ℝ} {c : ℕ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hS : ∀ n ∈ S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b)
    (hc : ∀ n ∈ S, ‖c n‖ ≤ M*divWeight n),
  ‖∑ n ∈ S, c n‖ ≤
    M*((2/Real.sqrt a)*((b-a+2)*(1+Real.log (max 1 b))+Real.sqrt b)) := by
  intro divWeight S a b M c ha hab hM hS hc
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, M*divWeight n := Finset.sum_le_sum hc
    _ = M*∑ n ∈ S, divWeight n := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (CubicRealDivisors.weighted_short ha hab S hS) hM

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

theorem prefix_bound :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  ∀ {d : ℕ → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) {m n : ℕ} (hmn : m ≤ n)
    {l u t : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hlm : l ≤ (m:ℝ)+1) (hnu : (n:ℝ) ≤ u),
  ‖path d n t-path d m t‖ ≤ (2/Real.sqrt l)*((u-l+2)*(1+Real.log (max 1 u))+Real.sqrt u) := by
  intro line coef divWeight path d hd m n hmn l u t hl hlu hlm hnu
  have rewrite_coef_norm : ∀ (i : ℕ) (t : ℝ), ‖coef i t‖ = divWeight (i+1) := MixedCubicWeightedPoly.coef_norm
  let a (i : ℕ) := coef i t*d i
  have he : path d n t-path d m t = ∑ i ∈ Finset.Ico m n, a i := by
    unfold path
    change (∑ i ∈ Finset.range n,a i)-(∑ i ∈ Finset.range m,a i) = _
    simpa only [Finset.range_eq_Ico] using (Finset.sum_Ico_eq_sub a hmn).symm
  rw [he]
  conv_lhs =>
    congr
    congr
    · skip
    · ext i; rw [show a i = a (i+1-1) by simp]
  rw [Finset.sum_Ico_add' (fun j => a (j-1)) m n (c := 1)]
  rw [Finset.Ico_add_one_right_eq_Icc]
  refine (MixedCubicCutoffError.weighted_fringes hl hlu (M := 1) zero_le_one ?_ ?_).trans_eq (one_mul _)
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨hlm.trans (by exact_mod_cast hj₁), (by exact_mod_cast hj₂ : (j:ℝ) ≤ n).trans hnu⟩
  · intro j hj
    have hj₁ := (Finset.mem_Icc.mp hj).1
    unfold a
    rw [norm_mul,rewrite_coef_norm,show j-1+1 = j by omega,one_mul]
    exact mul_le_of_le_one_right (by unfold divWeight; positivity) (hd (j-1))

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

theorem projected_eq :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*Real.pi) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let complexSum (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (fun x => ¬inside T x),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ {n : ℕ} {t T : ℝ},
  (∑ x ∈ (box n).filter (fun x => ¬inside T x), term x t) =
    (rotation t*complexSum T n t).re := by
  intro line rotation coef box inside term complexSum n t T
  unfold complexSum
  rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold term
  congr 1
  ring

end

end MixedCubicFourierExpansion

end

section

namespace MixedCubicGenericProfile

open MeasureTheory Set Finset
open scoped Interval

noncomputable section

theorem profile_nonnegative :
  let profile {ι : Type} [Fintype ι] (d : ℝ) (w : ι → ℂ)
      (P Q R : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
    3*d*∑ i, ‖w i‖*(‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2)
  ∀ {ι : Type} [Fintype ι] {d : ℝ} (hd : 0 ≤ d)
    (w : ι → ℂ) (P Q R : ι → ℝ → ℂ) (t : ℝ),
  0 ≤ profile d w P Q R t := by
  intro profile ι localInstance1 d hd w P Q R t
  unfold profile
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

theorem profile_integral :
  let profile {ι : Type} [Fintype ι] (d : ℝ) (w : ι → ℂ)
      (P Q R : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
    3*d*∑ i, ‖w i‖*(‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2)
  ∀ {ι : Type} [Fintype ι] {a b d J M : ℝ}
    (hab : a ≤ b) (hd : 0 ≤ d) (hJ : 0 ≤ J)
    (w : ι → ℂ) (P Q R : ι → ℝ → ℂ)
    (hw : (∑ i, ‖w i‖) ≤ M)
    (hp : ∀ i, IntervalIntegrable (fun t => ‖P i t‖^2) volume a b ∧ (∫ t in a..b, ‖P i t‖^2) ≤ J)
    (hq : ∀ i, IntervalIntegrable (fun t => ‖Q i t‖^2) volume a b ∧ (∫ t in a..b, ‖Q i t‖^2) ≤ J)
    (hr : ∀ i, IntervalIntegrable (fun t => ‖R i t‖^2) volume a b ∧ (∫ t in a..b, ‖R i t‖^2) ≤ J),
  IntegrableOn (profile d w P Q R) (Icc a b) ∧
    (∫ t in Icc a b, profile d w P Q R t) ≤ 3*d*M*(3*J+(b-a)*d^2) := by
  intro profile ι localInstance1 a b d J M hab hd hJ w P Q R hw hp hq hr
  let E (i : ι) (t : ℝ) := ‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2
  have hE (i : ι) : IntervalIntegrable (E i) volume a b :=
    (((hp i).1.add (hq i).1).add (hr i).1).add intervalIntegrable_const
  have hG : IntervalIntegrable (profile d w P Q R) volume a b := by
    have h := (IntervalIntegrable.sum Finset.univ
      (fun i _ => (hE i).const_mul ‖w i‖)).const_mul (3*d)
    change IntervalIntegrable (fun t => 3*d*(∑ i, ‖w i‖*E i t)) volume a b
    simpa only [Finset.sum_apply] using h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hG,?_⟩
  have hE' (i : ι) : (∫ t in a..b, E i t) ≤ 3*J+(b-a)*d^2 := by
    unfold E
    rw [intervalIntegral.integral_add (((hp i).1.add (hq i).1).add (hr i).1)
      intervalIntegrable_const,intervalIntegral.integral_add ((hp i).1.add (hq i).1)
      (hr i).1,intervalIntegral.integral_add (hp i).1 (hq i).1,intervalIntegral.integral_const,
      smul_eq_mul]
    linarith only [(hp i).2,(hq i).2,(hr i).2]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  unfold profile
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => (hE i).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  change 3*d*(∑ i, ‖w i‖*(∫ t in a..b, E i t)) ≤ _
  rw [mul_assoc (3*d) M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hC : 0 ≤ 3*J+(b-a)*d^2 := by positivity [sub_nonneg.mpr hab]
  calc
    _ ≤ ∑ i, ‖w i‖*(3*J+(b-a)*d^2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hE' i) (norm_nonneg _))
    _ = (∑ i, ‖w i‖)*(3*J+(b-a)*d^2) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw hC

theorem profile_difference :
  let profile {ι : Type} [Fintype ι] (d : ℝ) (w : ι → ℂ)
      (P Q R : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
    3*d*∑ i, ‖w i‖*(‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2)
  ∀ {ι : Type} [Fintype ι] {d t : ℝ} (hd : 0 ≤ d)
    (w : ι → ℂ) (P Q R : ι → ℝ → ℂ) (p q r : ι → ℂ)
    (hp : ∀ i, ‖P i t-p i‖ ≤ d) (hq : ∀ i, ‖Q i t-q i‖ ≤ d)
    (hr : ∀ i, ‖R i t-r i‖ ≤ d),
  ‖(∑ i, w i*(P i t*Q i t*R i t))-(∑ i, w i*(p i*q i*r i))‖ ≤
    profile d w P Q R t := by
  intro profile ι localInstance1 d t hd w P Q R p q r hp hq hr
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  unfold profile
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub,norm_mul]
  have ht := MixedCubicCutoffError.product_cutoff_error hd (hp i) (hq i) (hr i)
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg (w i))).trans_eq (by ring)

end

end MixedCubicGenericProfile

end

section

/- Uniformly bounded fringe error for a masked cubic polynomial. -/

namespace MixedCubicFourierFringe

open Finset Complex Set MeasureTheory Real
open MixedCubicTimeIntegral MixedCubicFrozen MixedCubicWeightedPoly MixedCubicGrid
open MixedCubicFourierExpansion MixedCubicBlockTransfer MixedCubicGenericProfile
open scoped Classical ComplexConjugate Interval

noncomputable section

private theorem exterior_eq_complex :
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
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  let complexSum (T : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ x ∈ (box n).filter (fun x => ¬inside T x),
      coef x.1 t*coef x.2.1 t*(starRingEnd ℂ) (coef x.2.2 t)
  ∀ (T t : ℝ),
  exterior T t =
     (rotation t*complexSum T (cutoff t) t).re := by
  intro line rotation coef cutoff box inside term projected exterior complexSum T t
  have rewrite_projected_eq : ∀ {n : ℕ} {t T : ℝ}, (∑ x ∈ (box n).filter (fun x => ¬inside T x), term x t) =
      (rotation t*complexSum T n t).re := MixedCubicFourierExpansion.projected_eq
  rw [← rewrite_projected_eq]
  unfold exterior projected
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter]

private theorem cutoff_mono : Monotone (fun t : ℝ => ⌊t/(2*Real.pi)⌋₊) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right h (by positivity))

private theorem prefix_lt_T :
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ((max x.1 (max x.2.1 x.2.2) + 1 : ℕ) : ℝ) * (2*Real.pi)
  ∀ {n : ℕ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hn : n ≤ cutoff t) (x : (ℕ × ℕ × ℕ)) (hx : x ∈ box n),
  entry x ≤ T := by
  intro cutoff box entry n t T ht htT hn x hx
  refine ((entry_le_iff_mem ht).mpr ?_).trans htT
  exact Finset.product_subset_product (Finset.range_mono hn)
    (Finset.product_subset_product (Finset.range_mono hn) (Finset.range_mono hn)) hx

theorem movingProfile_integral :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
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
  let profile {ι : Type} [Fintype ι] (d : ℝ) (w : ι → ℂ)
      (P Q R : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
    3*d*∑ i, ‖w i‖*(‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2)
  let movingProfile (N m : ℕ) (D : ℝ) : ℝ → ℝ :=
    profile D (weights N m) (fun p t => firstPoly N (cutoff t) p t)
      (fun p t => secondPoly N (cutoff t) p t) (fun p t => thirdPoly N (cutoff t) p t)
  ∀ {N m : ℕ} {a b D : ℝ}
    (hm : m ≤ period N) (ha : 0 ≤ a) (hab : a ≤ b) (hN : cutoff b ≤ N) (hD : 0 ≤ D),
  IntegrableOn (movingProfile N m D) (Icc a b) ∧
    (∫ t in Icc a b,movingProfile N m D t) ≤
      3*D*(2+(2+Real.log (period N))+(2+Real.log (period N))^2)*
        (3*((b-a+4*N*(1+Real.log N))*(1+Real.log N)^4)+(b-a)*D^2) := by
  intro line coef cutoff logIndex intervalIndicator scale rank offset period gridLo gridHi fourierCoeff path Mode weights firstPhase secondPhase thirdPhase firstPoly secondPoly thirdPoly profile movingProfile N m a b D hm ha hab hN hD
  have rewrite_third_norm : ∀ (N i : ℕ) (p : Mode N), ‖thirdPhase N i p‖ = 1 := MixedCubicFourierExpansion.third_norm
  have hL : 0 ≤ Real.log (N:ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl|h
    · simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hJ : 0 ≤ (b-a+4*N*(1+Real.log N))*(1+Real.log N)^4 := by
    positivity [sub_nonneg.mpr hab]
  unfold movingProfile
  apply profile_integral hab hD hJ _ _ _ _ (mass_bound hm)
  · intro p
    exact path_square (d := fun i => firstPhase N i p) ha hab hN (fun i => (first_norm N i p).le)
  · intro p
    exact path_square (d := fun i => secondPhase N i p) ha hab hN (fun i => (second_norm N i p).le)
  · intro p
    simpa only [thirdPoly,norm_conj] using path_square
      (d := fun i => conj (thirdPhase N i p)) ha hab hN (fun i => by rw [norm_conj,rewrite_third_norm])

theorem movingProfile_difference :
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
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let projected (P : (ℕ × ℕ × ℕ) → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff t)).filter P, term x t
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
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
  let profile {ι : Type} [Fintype ι] (d : ℝ) (w : ι → ℂ)
      (P Q R : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
    3*d*∑ i, ‖w i‖*(‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2)
  let movingProfile (N m : ℕ) (D : ℝ) : ℝ → ℝ :=
    profile D (weights N m) (fun p t => firstPoly N (cutoff t) p t)
      (fun p t => secondPoly N (cutoff t) p t) (fun p t => thirdPoly N (cutoff t) p t)
  ∀ {N m n : ℕ} {t T D : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hN : cutoff t ≤ N)
    (hn : n ≤ cutoff t) (hD : 0 ≤ D)
    (hexp : ∀ j ≤ N, ∀ u : ℝ, (∀ x ∈ box j, entry x ≤ T) →
      complexSum T j u = ∑ p, weights N m p*(firstPoly N j p u*secondPoly N j p u*thirdPoly N j p u))
    (hdiff : ∀ d : ℕ → ℂ, (∀ i, ‖d i‖ ≤ 1) → ‖path d (cutoff t) t-path d n t‖ ≤ D),
  |exterior T t-(frozen ((box n).filter (fun x => ¬inside T x)) t).re| ≤ movingProfile N m D t := by
  intro line rotation coef cutoff box entry inside term projected spectral rotate mode divWeight ratio mass frozen exterior logIndex intervalIndicator scale rank offset period gridLo gridHi fourierCoeff path Mode weights firstPhase secondPhase thirdPhase firstPoly secondPoly thirdPoly complexSum profile movingProfile N m n t T D ht htT hN hn hD hexp hdiff
  have rewrite_rotate_norm_real : ∀ (t : ℝ), ‖rotation t‖ = 1 := MixedCubicBlockTransfer.rotate_norm_real
  have rewrite_projected_eq : ∀ {n : ℕ} {t T : ℝ}, (∑ x ∈ (box n).filter (fun x => ¬inside T x), term x t) =
      (rotation t*complexSum T n t).re := MixedCubicFourierExpansion.projected_eq
  have rewrite_third_norm : ∀ (N i : ℕ) (p : Mode N), ‖thirdPhase N i p‖ = 1 := MixedCubicFourierExpansion.third_norm
  have rewrite_exterior_eq_complex : ∀ (T t : ℝ), exterior T t =
    (rotation t*complexSum T (cutoff t) t).re := MixedCubicFourierFringe.exterior_eq_complex
  have rewrite_frozen_re : ∀ (s : Finset (ℕ × ℕ × ℕ)) (t : ℝ), (frozen s t).re = ∑ x ∈ s, term x t := MixedCubicFrozen.frozen_re
  have h₁ := hexp (cutoff t) hN t (prefix_lt_T ht htT le_rfl)
  have h₂ := hexp n (hn.trans hN) t (prefix_lt_T ht htT hn)
  rw [rewrite_exterior_eq_complex,rewrite_frozen_re,rewrite_projected_eq,← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,rewrite_rotate_norm_real,one_mul,h₁,h₂]
  unfold movingProfile
  have hp (p : Mode N) : ‖firstPoly N (cutoff t) p t-firstPoly N n p t‖ ≤ D :=
    hdiff _ (fun i => (first_norm N i p).le)
  have hq (p : Mode N) : ‖secondPoly N (cutoff t) p t-secondPoly N n p t‖ ≤ D :=
    hdiff _ (fun i => (second_norm N i p).le)
  have hr (p : Mode N) : ‖thirdPoly N (cutoff t) p t-thirdPoly N n p t‖ ≤ D := by
    unfold thirdPoly
    rw [← map_sub,norm_conj]
    exact hdiff _ (fun i => by rw [norm_conj,rewrite_third_norm])
  exact profile_difference hD (weights N m) (fun p t => firstPoly N (cutoff t) p t)
    (fun p t => secondPoly N (cutoff t) p t) (fun p t => thirdPoly N (cutoff t) p t)
    (fun p => firstPoly N n p t) (fun p => secondPoly N n p t) (fun p => thirdPoly N n p t) hp hq hr

/-- One majorant in time controls every frozen prefix at that time. -/
theorem common_error :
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
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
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
  let profile {ι : Type} [Fintype ι] (d : ℝ) (w : ι → ℂ)
      (P Q R : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
    3*d*∑ i, ‖w i‖*(‖P i t‖^2+‖Q i t‖^2+‖R i t‖^2+d^2)
  let movingProfile (N m : ℕ) (D : ℝ) : ℝ → ℝ :=
    profile D (weights N m) (fun p t => firstPoly N (cutoff t) p t)
      (fun p t => secondPoly N (cutoff t) p t) (fun p t => thirdPoly N (cutoff t) p t)
  ∀ {N : ℕ} {a b T D : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hN : cutoff b ≤ N) (hD : 0 ≤ D),
  ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t) ∧ IntegrableOn G (Icc a b) ∧
    (∫ t in Icc a b,G t) ≤
      3*D*(2+(2+Real.log (period N))+(2+Real.log (period N))^2)*
        (3*((b-a+4*N*(1+Real.log N))*(1+Real.log N)^4)+(b-a)*D^2) ∧
    ∀ t ∈ Icc a b, ∀ n ≤ cutoff t,
      (∀ d : ℕ → ℂ, (∀ i, ‖d i‖ ≤ 1) → ‖path d (cutoff t) t-path d n t‖ ≤ D) →
      |exterior T t-(frozen ((box n).filter (fun x => ¬inside T x)) t).re| ≤ G t := by
  intro line rotation coef cutoff box inside term projected spectral rotate mode divWeight ratio mass frozen exterior logIndex intervalIndicator scale rank offset period gridLo gridHi fourierCoeff path Mode weights firstPhase secondPhase thirdPhase firstPoly secondPoly thirdPoly profile movingProfile N a b T D ha hab hb hN hD
  obtain ⟨m,hm,hexp⟩ := sample_expansion (N := N) (ha.trans (hab.trans hb))
  obtain ⟨hI,hM⟩ := movingProfile_integral hm ha hab hN hD
  refine ⟨movingProfile N m D,fun t => profile_nonnegative hD _ _ _ _ t,hI,hM,?_⟩
  intro t ht n hn hdiff
  exact movingProfile_difference (ha.trans ht.1) (ht.2.trans hb)
    ((cutoff_mono ht.2).trans hN) hn hD hexp hdiff

end

end MixedCubicFourierFringe

end

section

/- Quantitative costs of the common fringe bound. -/

namespace MixedCubicFringeBudget

open Finset Complex Set MeasureTheory Filter
open MixedCubicTimeIntegral MixedCubicWeightedPoly MixedCubicGrid MixedCubicFrozen
open MixedCubicBlockTransfer MixedCubicFourierFringe
open scoped Interval Classical

noncomputable section

theorem eventual_large :
    ∃ A ≥ 16, ∀ X ≥ A, 1 ≤ Real.log X ∧
      1 ≤ Real.sqrt (X*Real.log X) ∧ Real.sqrt (X*Real.log X) ≤ X/300 := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < (1:ℝ)/90000 by norm_num)
  have hev : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X ∧
      1 ≤ Real.sqrt (X*Real.log X) ∧ Real.sqrt (X*Real.log X) ≤ X/300 := by
    filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,h]
      with X hX hL hb
    have hn : 0 ≤ X := by linarith
    have hlog : 0 ≤ Real.log X := by linarith
    simp only [Real.norm_eq_abs,id,abs_of_nonneg hlog,abs_of_nonneg hn] at hb
    refine ⟨hL,Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hX hL),?_⟩
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have hp := mul_le_mul_of_nonneg_left hb hn
    nlinarith only [hp]
  obtain ⟨A,hA⟩ := eventually_atTop.mp hev
  exact ⟨max 16 A,le_max_left ..,fun X hX => hA X ((le_max_right ..).trans hX)⟩

theorem short_cutoff :
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let path (d : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n, coef i t*d i
  ∀ {X t s : ℝ} (hX : 16 ≤ X) (hL : 1 ≤ Real.log X)
    (hY₁ : 1 ≤ Real.sqrt (X*Real.log X)) (hY₂ : Real.sqrt (X*Real.log X) ≤ X/300)
    (ht : t ∈ Icc X (2*X)) (hs : s ≤ t) (hst : t-s ≤ 150*Real.sqrt (X*Real.log X))
    {d : ℕ → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1),
  ‖path d (cutoff t) t-path d (cutoff s) t‖ ≤
    3000*Real.log X*Real.sqrt (Real.log X) := by
  intro line coef cutoff path X t s hX hL hY₁ hY₂ ht hs hst d hd
  let L := Real.log X
  let Y := Real.sqrt (X*L)
  let p := 2*Real.pi
  let l := s/p
  let u := t/p
  have hX₀ : 0 < X := by linarith
  have hL₀ : 0 < L := by linarith
  have hp₁ : 1 ≤ p := by dsimp [p]; linarith [Real.pi_gt_three]
  have hp₀ : 0 < p := by linarith
  have hp₂ : p ≤ 8 := by dsimp [p]; linarith [Real.pi_lt_four]
  have hs₁ : X/2 ≤ s := by linarith only [ht.1,hst,hY₂]
  have hlu : l ≤ u := div_le_div_of_nonneg_right hs hp₀.le
  have hl₀ : X/16 ≤ l := by
    apply (le_div_iff₀ hp₀).2
    exact (mul_le_mul_of_nonneg_left hp₂ (by positivity : 0 ≤ X/16)).trans
      (by linarith only [hs₁])
  have hl : 0 < l := (show 0 < X/16 by positivity).trans_le hl₀
  have hu₁ : u ≤ X := by
    apply (div_le_iff₀ hp₀).2
    refine ht.2.trans ?_
    have hpl : 2 ≤ p := by dsimp [p]; linarith [Real.pi_gt_three]
    nlinarith only [mul_le_mul_of_nonneg_left hpl hX₀.le]
  have hwidth : u-l ≤ 150*Y := by
    dsimp [l,u]
    rw [← sub_div]
    exact (div_le_self (sub_nonneg.mpr hs) hp₁).trans hst
  have hfr := prefix_bound (t := t) hd (Nat.floor_mono hlu) hl hlu
    (Nat.lt_floor_add_one l).le (Nat.floor_le (hl.le.trans hlu))
  refine hfr.trans ?_
  have hLog : 1+Real.log (max 1 u) ≤ 2*L := by
    have hm : max 1 u ≤ X := max_le (by linarith) hu₁
    have h := Real.log_le_log (show 0 < max (1:ℝ) u from zero_lt_one.trans_le (le_max_left ..)) hm
    linarith only [h,hL]
  have hS₁ := Real.sqrt_le_sqrt hl₀
  have h16 : Real.sqrt (16:ℝ) = 4 := by
    convert Real.sqrt_sq (show (0:ℝ) ≤ 4 by norm_num) using 1 <;> norm_num
  rw [Real.sqrt_div hX₀.le,h16] at hS₁
  have hS₂ := Real.sqrt_le_sqrt hu₁
  have hwidth' : u-l+2 ≤ 152*Y := by linarith
  have hY : Y = Real.sqrt X*Real.sqrt L := Real.sqrt_mul hX₀.le L
  have hSL : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hP : 1 ≤ L*Real.sqrt L := one_le_mul_of_one_le_of_one_le hL hSL
  have hprod : (u-l+2)*(1+Real.log (max 1 u)) ≤ (152*Y)*(2*L) :=
    mul_le_mul hwidth' hLog (by
      have h := Real.log_nonneg (le_max_left (1:ℝ) u)
      linarith) (by positivity)
  have hF : 2/Real.sqrt l ≤ 8/Real.sqrt X := by
    calc
      _ ≤ 2/(Real.sqrt X/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hS₁
      _ = _ := by ring
  calc
    _ ≤ (8/Real.sqrt X)*(152*Y*(2*L)+Real.sqrt X) := by
      apply mul_le_mul hF (add_le_add hprod hS₂) _ (by positivity)
      have h := Real.log_nonneg (le_max_left (1:ℝ) u)
      positivity [sub_nonneg.mpr hlu]
    _ = 2432*(L*Real.sqrt L)+8 := by rw [hY]; field_simp; ring
    _ ≤ _ := by linarith only [hP]

theorem quantitative_budget :
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let offset (N : ℕ) : ℕ := 4*N^5
  let period (N : ℕ) : ℕ := 3*offset N+1
  ∀ {N : ℕ} {a b X L : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L)
    (hlog : L = Real.log X) (hN : 1 ≤ N) (hNX : (N:ℝ) ≤ X)
    (hab : a ≤ b) (hwidth : b-a ≤ X),
  let D := 3000*L*Real.sqrt L
  3*D*(2+(2+Real.log (period N))+(2+Real.log (period N))^2)*
    (3*((b-a+4*N*(1+Real.log N))*(1+Real.log N)^4)+(b-a)*D^2) ≤
    (35000000000000:ℝ)*envelope X := by
  intro envelope offset period N a b X L hX hL hlog hN hNX hab hwidth
  dsimp only
  let D := 3000*L*Real.sqrt L
  let K := 2+Real.log (period N)
  let J := (b-a+4*N*(1+Real.log N))*(1+Real.log N)^4
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNlog₀ : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hN₁
  have hNlog : 1+Real.log (N:ℝ) ≤ 2*L := by
    linarith [Real.log_le_log hN₀ hNX, hlog, hL]
  have hP : (period N:ℝ) ≤ 13*(N:ℝ)^5 := by
    unfold period offset
    push_cast
    nlinarith only [one_le_pow₀ hN₁ (n := 5)]
  have hK : K ≤ 20*L := by
    have h := Real.log_le_log (show 0 < (period N:ℝ) by exact_mod_cast
      (show 0 < period N by unfold period; omega)) hP
    rw [Real.log_mul (by norm_num : (13:ℝ) ≠ 0) (by positivity : (N:ℝ)^5 ≠ 0),
      Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (show 0 < (13:ℝ) by norm_num)
    dsimp [K]
    norm_num at *
    linarith only [h,hh,hNlog,hL]
  have hK₀ : 0 ≤ K := by
    have h := Real.log_nonneg (show 1 ≤ (period N:ℝ) by exact_mod_cast
      (show 1 ≤ period N by unfold period; omega))
    dsimp [K]
    linarith
  have hL₀ : 0 ≤ L := by linarith
  have hL2 : L ≤ L^2 := by nlinarith only [hL,mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hmass : 2+K+K^2 ≤ 422*L^2 := by
    have hh := pow_le_pow_left₀ hK₀ hK 2
    nlinarith only [hh,hK,hL2,hL]
  have hJ : J ≤ 144*X*L^5 := by
    have hw : b-a+4*N*(1+Real.log (N:ℝ)) ≤ 9*X*L := by
      have hh := mul_le_mul hNX hNlog (by positivity) (by linarith)
      have hh' := le_mul_of_one_le_right (show 0 ≤ X by linarith) hL
      linarith only [hwidth,hh,hh']
    have hv := pow_le_pow_left₀ (show 0 ≤ 1+Real.log N by positivity) hNlog 4
    exact (mul_le_mul hw hv (by positivity) (by positivity)).trans_eq (by ring)
  have hD : D^2 = 9000000*L^3 := by
    dsimp [D]
    rw [mul_pow,mul_pow,Real.sq_sqrt hL₀]
    ring
  have hdl : (b-a)*D^2 ≤ 9000000*X*L^5 := by
    rw [hD]
    refine (mul_le_mul hwidth (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by norm_num : 3 ≤ 5)) (by norm_num)) (by positivity)
      (by linarith)).trans_eq ?_
    ring
  have hprod : 3*J+(b-a)*D^2 ≤ 9000432*X*L^5 := by linarith only [hJ,hdl]
  have hprod₀ : 0 ≤ 3*J+(b-a)*D^2 := by dsimp [J]; positivity [sub_nonneg.mpr hab]
  change 3*D*(2+K+K^2)*(3*J+(b-a)*D^2) ≤ _
  rw [mul_assoc (3*D)]
  have hD₀ : 0 ≤ 3*D := by dsimp [D]; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hmass hprod hprod₀ (by positivity))
    hD₀).trans ?_
  rw [show 3*D*(422*L^2*(9000432*X*L^5)) = 34183640736000*(X*L^8*Real.sqrt L) by
    dsimp [D]; ring]
  try simp only [envelope]; rw [← hlog]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem cutoff_estimate :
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
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  let frozenExterior (T X u t : ℝ) : ℝ :=
    let N := cutoff (u-120*Real.sqrt (X*Real.log X))
    ∑ x ∈ (box N).filter (fun x => ¬inside T x), term x t
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let CutoffEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ X B T : ℝ, A ≤ X → X ≤ B → B ≤ 2*X → B ≤ T →
        let Y := Real.sqrt (X*Real.log X)
        ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t) ∧ IntegrableOn G (Set.Icc X B) ∧
          (∫ t in Set.Icc X B, G t) ≤ C*envelope X ∧
          ∀ u ∈ Set.Icc (X+60*Y) (B-60*Y), ∀ t ∈ Set.Icc (u-30*Y) (u+30*Y),
            |exterior T t-frozenExterior T X u t| ≤ G t
  CutoffEstimate := by
  intro line rotation coef cutoff box inside term projected spectral rotate mode divWeight ratio mass frozen exterior frozenExterior envelope CutoffEstimate
  have rewrite_frozen_re : ∀ (s : Finset (ℕ × ℕ × ℕ)) (t : ℝ), (frozen s t).re = ∑ x ∈ s, term x t := MixedCubicFrozen.frozen_re
  obtain ⟨A,hA,he⟩ := eventual_large
  refine ⟨A,35000000000000,by linarith,by norm_num,?_⟩
  intro X B T hAX hXB hBX hBT
  dsimp only
  let Y := Real.sqrt (X*Real.log X)
  let L := Real.log X
  let D := 3000*L*Real.sqrt L
  let N := ⌊X⌋₊
  have hX : 16 ≤ X := hA.trans hAX
  have hX₀ : 0 ≤ X := by linarith
  have hN : 1 ≤ N := (Nat.le_floor_iff hX₀).mpr (by norm_num; linarith)
  have hNX : (N:ℝ) ≤ X := Nat.floor_le hX₀
  obtain ⟨hL,hY,hY'⟩ := he X hAX
  have hNB : cutoff B ≤ N := (Nat.le_floor_iff hX₀).mpr
    (cutoff_le_X hX₀ (hX₀.trans hXB) hBX)
  obtain ⟨G,hG₀,hG,hGm,hErr⟩ := common_error (D := D) hX₀ hXB hBT hNB
    (by dsimp [D,L]; positivity)
  refine ⟨G,hG₀,hG,hGm.trans (quantitative_budget (N := N)
    (show 1 ≤ X by linarith) hL rfl hN hNX hXB (by linarith)),?_⟩
  intro u hu t ht
  let s := u-120*Y
  unfold frozenExterior
  rw [← rewrite_frozen_re]
  change |exterior T t-(frozen ((box (cutoff s)).filter (fun x => ¬inside T x)) t).re| ≤ G t
  have hY₀ : 0 ≤ Y := by dsimp [Y]; positivity
  have htXB : t ∈ Icc X B := ⟨by linarith [hu.1,ht.1],by linarith [hu.2,ht.2]⟩
  have hst : s ≤ t := by dsimp [s]; linarith [ht.1]
  have hwidth : t-s ≤ 150*Y := by dsimp [s]; linarith [ht.2]
  apply hErr t htXB (cutoff s) (Nat.floor_mono (div_le_div_of_nonneg_right hst (by positivity)))
  intro d hd
  exact short_cutoff hX hL hY hY' ⟨htXB.1,htXB.2.trans hBX⟩ hst hwidth hd

end

end MixedCubicFringeBudget

end

section

/- Reduction of the endpoint error to two absolute moments of fixed-cutoff
polynomials. -/

namespace MixedCubicBoundarySplit

open Complex Real Finset Set MeasureTheory Filter
open MixedCubicTimeIntegral MixedCubicFrozen MixedCubicBlockTransfer
open MixedCubicFourierFringe MixedCubicFringeBudget
open scoped Classical Interval

noncomputable section

private theorem split_fixed :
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
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  let lowBoundary (a t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x => min x.1 x.2.1 < x.2.2), term x t
  let highBoundary (a T t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x =>
      T*((x.2.2+1:ℕ):ℝ) < (2*Real.pi)*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ)), term x t
  ∀ {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (t : ℝ),
  (frozen ((box (cutoff a)).filter (fun x => ¬inside T x)) t).re =
    lowBoundary a t+highBoundary a T t := by
  intro line rotation coef cutoff box entry inside term spectral rotate mode divWeight ratio mass frozen lowBoundary highBoundary a T ha haT t
  have rewrite_exterior_disjoint : ∀ {S : Finset (ℕ × ℕ × ℕ)} {T : ℝ} (hT : ∀ x ∈ S, entry x ≤ T), Disjoint (S.filter (fun x => 2*Real.pi*ratio x < entry x))
      (S.filter (fun x => T < 2*Real.pi*ratio x)) := MixedCubicFrozen.exterior_disjoint
  have rewrite_frozen_re : ∀ (s : Finset (ℕ × ℕ × ℕ)) (t : ℝ), (frozen s t).re = ∑ x ∈ s, term x t := MixedCubicFrozen.frozen_re
  have rewrite_inside_iff_saddle : ∀ (T : ℝ) (x : (ℕ × ℕ × ℕ)), inside T x ↔ entry x ≤ 2*Real.pi*ratio x ∧ 2*Real.pi*ratio x ≤ T := MixedCubicFrozen.inside_iff_saddle
  let S := box (cutoff a)
  let L := S.filter (fun x => 2*Real.pi*ratio x < entry x)
  let U := S.filter (fun x => T < 2*Real.pi*ratio x)
  have hS (x : (ℕ × ℕ × ℕ)) (hx : x ∈ S) : entry x ≤ T :=
    ((entry_le_iff_mem ha).mpr hx).trans haT
  have hL : L = S.filter (fun x => min x.1 x.2.1 < x.2.2) := by
    ext x
    have hh := rewrite_inside_iff_saddle (2*Real.pi*ratio x) x
    have hlast : 2*Real.pi*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ) ≤
        2*Real.pi*ratio x*((x.2.2+1:ℕ):ℝ) := by
      try simp only [ratio]
      field_simp <;> norm_num
    simp only [inside,hlast,and_true,le_refl] at hh
    have he : 2*Real.pi*ratio x < entry x ↔ min x.1 x.2.1 < x.2.2 := by
      rw [← not_le,← hh,not_le]
    simp [L,he]
  have hU : U = S.filter (fun x => T*((x.2.2+1:ℕ):ℝ) <
          (2*Real.pi)*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ)) := by
    ext x
    unfold U
    simp only [Finset.mem_filter,and_congr_right_iff]
    intro _
    unfold ratio; rw [ ← mul_div_assoc, lt_div_iff₀ (show 0 < ((x.2.2+1:ℕ):ℝ) by positivity)]
    ring_nf
  have hd : Disjoint L U := rewrite_exterior_disjoint hS
  have hp : (S.filter (fun x => ¬inside T x)) = L ∪ U := by
    ext x
    simp only [L,U,Finset.mem_filter,Finset.mem_union,rewrite_inside_iff_saddle,not_and_or,not_le]
    tauto
  rw [rewrite_frozen_re]
  change (∑ x ∈ S.filter (fun x => ¬inside T x), term x t) = _
  rw [hp,Finset.sum_union hd]
  change (∑ x ∈ L, term x t)+(∑ x ∈ U, term x t) = _
  rw [hL,hU]

private theorem half_windows :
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
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  ∀ {X a b T M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hfun : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      v-u ≤ 90*Real.sqrt (X*Real.log X) →
        (∫ t in Icc u v, |exterior T t|) ≤ M)
    (hw : b-a ≤ 180*Real.sqrt (X*Real.log X)),
  (∫ t in Icc a b, |exterior T t|) ≤ 2*M := by
  intro line rotation coef cutoff box inside term projected exterior X a b T M hab hM hfun hw
  let m := (a+b)/2
  have h₁ : a ≤ m := by dsimp [m]; linarith
  have h₂ : m ≤ b := by dsimp [m]; linarith
  have h₃ := hfun a m le_rfl h₁ h₂ (by dsimp [m]; linarith only [hw])
  have h₄ := hfun m b h₁ h₂ le_rfl (by dsimp [m]; linarith only [hw])
  have hi (u v : ℝ) : IntervalIntegrable (fun t => |exterior T t|) volume u v := by
    exact (@projected_integrable (fun x => ¬inside T x) (Classical.decPred _) u v).abs
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals (hi a m) (hi m b),
    intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le h₂,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  linarith only [h₃,h₄]

theorem boundary_from_fixed :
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
  let spectral (z : ℂ) : ℂ := 1/2+Complex.I*z
  let rotate (z : ℂ) : ℂ := Complex.Gammaℝ (spectral z)/Complex.Gammaℝ (1-spectral z)
  let mode (p : ℝ) (z : ℂ) : ℂ :=
    rotate z * Complex.exp ((-Complex.I)*z*(Real.log p : ℂ))
  let divWeight (n : ℕ) : ℝ :=
    (n.divisors.card : ℝ)/Real.sqrt n
  let ratio (x : (ℕ × ℕ × ℕ)) : ℝ := ((x.1+1 : ℕ):ℝ)*((x.2.1+1 : ℕ):ℝ)/((x.2.2+1 : ℕ):ℝ)
  let mass (x : (ℕ × ℕ × ℕ)) : ℝ :=
    divWeight (x.1+1)*divWeight (x.2.1+1)*divWeight (x.2.2+1)
  let frozen (s : Finset (ℕ × ℕ × ℕ)) (z : ℂ) : ℂ :=
    ∑ x ∈ s, (mass x : ℂ)*mode (ratio x) z
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let BoundaryEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ X T a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X → b ≤ T →
        b-a ≤ 180*Real.sqrt (X*Real.log X) →
        (∫ t in Set.Icc a b, |exterior T t|) ≤ C*envelope X
  let lowBoundary (a t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x => min x.1 x.2.1 < x.2.2), term x t
  let highBoundary (a T t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x =>
      T*((x.2.2+1:ℕ):ℝ) < (2*Real.pi)*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ)), term x t
  let FixedLowerEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
      b-a ≤ 90*Real.sqrt (X*Real.log X) →
      (∫ t in Set.Icc a b, |lowBoundary a t|) ≤ C*envelope X
  let FixedUpperEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b T : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
      b ≤ T → b-a ≤ 90*Real.sqrt (X*Real.log X) →
      (∫ t in Set.Icc a b, |highBoundary a T t|) ≤ C*envelope X
  ∀ (hlo : FixedLowerEstimate) (hhi : FixedUpperEstimate),
  BoundaryEstimate := by
  intro line rotation coef cutoff box inside term projected spectral rotate mode divWeight ratio mass frozen exterior envelope BoundaryEstimate lowBoundary highBoundary FixedLowerEstimate FixedUpperEstimate hlo hhi
  have rewrite_split_fixed : ∀ {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (t : ℝ), (frozen ((box (cutoff a)).filter (fun x => ¬inside T x)) t).re =
      lowBoundary a t+highBoundary a T t := MixedCubicBoundarySplit.split_fixed
  obtain ⟨A₁,C₁,hA₁,hC₁,h₁⟩ := hlo
  obtain ⟨A₂,C₂,hA₂,hC₂,h₂⟩ := hhi
  obtain ⟨A₃,hA₃,hwin⟩ := eventual_large
  let A := max A₁ (max A₂ A₃)
  let C := C₁+C₂+35000000000000
  refine ⟨A,2*C,hA₁.trans (le_max_left ..),by dsimp [C]; positivity,?_⟩
  intro X T a b hAX hXa hab hbX hbT hw
  have hA₁X : A₁ ≤ X := (le_max_left ..).trans hAX
  have hA₂X : A₂ ≤ X := ((le_max_left A₂ A₃).trans (le_max_right A₁ _)).trans hAX
  have hA₃X : A₃ ≤ X := ((le_max_right A₂ A₃).trans (le_max_right A₁ _)).trans hAX
  have hX := hA₃.trans hA₃X
  have hX₀ : 0 ≤ X := by linarith
  obtain ⟨hL,hY,hY'⟩ := hwin X hA₃X
  rw [mul_assoc]
  apply half_windows hab (show 0 ≤ C*envelope X by unfold envelope C; positivity) _ hw
  intro u v hau huv hvb hw'
  have hXu : X ≤ u := hXa.trans hau
  have hvX : v ≤ 2*X := hvb.trans hbX
  have hvT : v ≤ T := hvb.trans hbT
  have hu₀ : 0 ≤ u := hX₀.trans hXu
  let N := ⌊X⌋₊
  let D := 3000*Real.log X*Real.sqrt (Real.log X)
  have hN : 1 ≤ N := (Nat.le_floor_iff hX₀).mpr (by norm_num; linarith)
  have hNX : (N:ℝ) ≤ X := Nat.floor_le hX₀
  have hvN : cutoff v ≤ N := (Nat.le_floor_iff hX₀).mpr
    (cutoff_le_X hX₀ (hu₀.trans huv) hvX)
  obtain ⟨G,hG₀,hG,hGm,herr⟩ := common_error (D := D) hu₀ huv hvT hvN
      (by dsimp [D]; positivity)
  have hG' := hGm.trans (quantitative_budget (N := N) (show 1 ≤ X by linarith)
    hL rfl hN hNX huv (by linarith))
  have hpt (t : ℝ) (ht : t ∈ Icc u v) :
      |exterior T t| ≤ |lowBoundary u t|+|highBoundary u T t|+G t := by
    have h := herr t ht (cutoff u)
      (Nat.floor_mono (div_le_div_of_nonneg_right ht.1 (by positivity))) (fun d hd =>
        short_cutoff hX hL hY hY' ⟨hXu.trans ht.1,ht.2.trans hvX⟩ ht.1
          (by linarith [ht.2,Real.sqrt_nonneg (X*Real.log X)]) hd)
    rw [rewrite_split_fixed hu₀ (huv.trans hvT)] at h
    have ha := abs_add_le (lowBoundary u t) (highBoundary u T t)
    have hb := abs_add_le (lowBoundary u t+highBoundary u T t)
      (exterior T t-(lowBoundary u t+highBoundary u T t))
    rw [show lowBoundary u t+highBoundary u T t+(exterior T t-(lowBoundary u t+highBoundary u T t)) =
      exterior T t by ring] at hb
    linarith only [h,ha,hb]
  have hL' : IntegrableOn (fun t => |lowBoundary u t|) (Icc u v) := by
    apply Continuous.integrableOn_Icc
    apply Continuous.abs
    exact continuous_finsetSum _ (fun x _ => term_continuous x)
  have hU' : IntegrableOn (fun t => |highBoundary u T t|) (Icc u v) := by
    apply Continuous.integrableOn_Icc
    apply Continuous.abs
    exact continuous_finsetSum _ (fun x _ => term_continuous x)
  have hF' : IntegrableOn (fun t => |exterior T t|) (Icc u v) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp
      (@projected_integrable (fun x => ¬inside T x) (Classical.decPred _) u v)).abs
  have h := setIntegral_mono_on hF' ((hL'.add hU').add hG) measurableSet_Icc hpt
  simp only [Pi.add_apply] at h
  have hadd := integral_add (hL'.add hU') hG
  simp only [Pi.add_apply] at hadd
  rw [hadd,integral_add hL' hU'] at h
  have hl := h₁ X u v hA₁X hXu huv hvX hw'
  have hu := h₂ X u v T hA₂X hXu huv hvX hvT hw'
  dsimp [C]
  nlinarith only [h,hl,hu,hG']

end

end MixedCubicBoundarySplit

end

section

namespace MixedCubicBoundarySplit

open Complex Real Set MeasureTheory
open scoped Classical ComplexConjugate Interval
open MixedCubicBlockTransfer MixedCubicFringeBudget

theorem from_two_fixed_boundaries :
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
  let exterior (T t : ℝ) : ℝ :=
    @projected (fun x => ¬inside T x) (Classical.decPred _) t
  let frozenExterior (T X u t : ℝ) : ℝ :=
    let N := cutoff (u-120*Real.sqrt (X*Real.log X))
    ∑ x ∈ (box N).filter (fun x => ¬inside T x), term x t
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let CutoffEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ X B T : ℝ, A ≤ X → X ≤ B → B ≤ 2*X → B ≤ T →
        let Y := Real.sqrt (X*Real.log X)
        ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t) ∧ IntegrableOn G (Set.Icc X B) ∧
          (∫ t in Set.Icc X B, G t) ≤ C*envelope X ∧
          ∀ u ∈ Set.Icc (X+60*Y) (B-60*Y), ∀ t ∈ Set.Icc (u-30*Y) (u+30*Y),
            |exterior T t-frozenExterior T X u t| ≤ G t
  let lowBoundary (a t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x => min x.1 x.2.1 < x.2.2), term x t
  let highBoundary (a T t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x =>
      T*((x.2.2+1:ℕ):ℝ) < (2*Real.pi)*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ)), term x t
  let FixedLowerEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
      b-a ≤ 90*Real.sqrt (X*Real.log X) →
      (∫ t in Set.Icc a b, |lowBoundary a t|) ≤ C*envelope X
  let FixedUpperEstimate : Prop :=
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b T : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
      b ≤ T → b-a ≤ 90*Real.sqrt (X*Real.log X) →
      (∫ t in Set.Icc a b, |highBoundary a T t|) ≤ C*envelope X
  ∀ (hlo : FixedLowerEstimate) (hhi : FixedUpperEstimate),
  OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2 := by
  intro line rotation coef cutoff box inside term projected exterior frozenExterior envelope CutoffEstimate lowBoundary highBoundary FixedLowerEstimate FixedUpperEstimate hlo hhi
  apply from_boundary_and_cutoff (boundary_from_fixed hlo hhi)
  change CutoffEstimate
  exact cutoff_estimate

end MixedCubicBoundarySplit

end

open Complex Real MeasureTheory Set
open scoped Classical Interval ComplexConjugate Nat Topology

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1

noncomputable section

def H1 : Prop :=
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let lowBoundary (a t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x => min x.1 x.2.1 < x.2.2), term x t
  ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
    b-a ≤ 90*Real.sqrt (X*Real.log X) →
    (∫ t in Icc a b, |lowBoundary a t|) ≤ C*envelope X

def H2 : Prop :=
  let line (t : ℝ) : ℂ := 1/2+Complex.I*t
  let rotation (t : ℝ) : ℂ := Complex.Gammaℝ (line t) / (starRingEnd ℂ) (Complex.Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cutoff (t : ℝ) : ℕ := ⌊t/(2*Real.pi)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rotation t * coef x.1 t * coef x.2.1 t * (starRingEnd ℂ) (coef x.2.2 t)).re
  let envelope (X : ℝ) : ℝ := X*Real.log X^8*Real.sqrt (Real.log X)
  let highBoundary (a T t : ℝ) : ℝ :=
    ∑ x ∈ (box (cutoff a)).filter (fun x =>
      T*((x.2.2+1:ℕ):ℝ) < (2*Real.pi)*((x.1+1:ℕ):ℝ)*((x.2.1+1:ℕ):ℝ)), term x t
  ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ X a b T : ℝ, A ≤ X → X ≤ a → a ≤ b → b ≤ 2*X →
    b ≤ T → b-a ≤ 90*Real.sqrt (X*Real.log X) →
    (∫ t in Icc a b, |highBoundary a T t|) ≤ C*envelope X

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1.H2 := by
  exact MixedCubicBoundarySplit.from_two_fixed_boundaries

end

end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1_H2_R1
