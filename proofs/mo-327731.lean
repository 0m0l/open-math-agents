import OMAStatements.S_mo_327731
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

-- Credit: @menelikbaye-digitalmethod

open MeasureTheory Set Filter OMA.S_mo_327731
open scoped Topology

private lemma square_le (n : ℕ) (x : ℝ) : x ^ 2 ≤ birkhoff n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change x ^ 2 ≤ x ^ 2 + birkhoff n (doubling x)
    linarith [ih (doubling x), sq_nonneg (doubling x)]

private lemma first_branch (n : ℕ) : ∃ r a : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ a ∧
    ∀ x : ℝ, 0 ≤ x → x < r → birkhoff n x = a * x ^ 2 := by
  induction n with
  | zero => exact ⟨1, 1, by norm_num, le_rfl, le_rfl, fun x _ _ => (one_mul _).symm⟩
  | succ n ih =>
    obtain ⟨r, a, hr, hr1, ha, h⟩ := ih
    refine ⟨r / 2, 1 + 4*a, by linarith, by linarith, by linarith, ?_⟩
    intro x hx hxr
    simp only [birkhoff, doubling, if_pos (show x < 1/2 by linarith)]
    rw [h _ (by linarith) (by linarith)]
    ring

private lemma lower_tail (n : ℕ) {r a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ha : 1 ≤ a)
    (branch : ∀ x : ℝ, 0 ≤ x → x < r → birkhoff n x = a * x ^ 2)
    {t : ℝ} (ht : t ∈ Ioo 0 (r ^ 2)) :
    cdf n t = (1 / Real.sqrt a) * Real.sqrt t := by
  have ha0 : 0 < a := by linarith
  have hdiv : t / a ≤ t := (div_le_iff₀ ha0).2 (by nlinarith [ht.1, mul_nonneg ht.1.le (sub_nonneg.mpr ha)])
  have hroot := Real.sq_sqrt (div_nonneg ht.1.le ha0.le)
  have hn := Real.sqrt_nonneg (t / a)
  have hs : Real.sqrt (t / a) < r := by nlinarith [ht.2]
  have hset : Ico (0 : ℝ) 1 ∩ {x | birkhoff n x ≤ t} = Icc 0 (Real.sqrt (t/a)) := by
    ext x
    constructor
    · rintro ⟨⟨hx, _⟩, hxt⟩
      change birkhoff n x ≤ t at hxt
      have hxr : x < r := by nlinarith [square_le n x, ht.2]
      rw [branch x hx hxr] at hxt
      have hsq : x ^ 2 ≤ t / a := (le_div_iff₀ ha0).2 (by linarith)
      exact ⟨hx, by nlinarith⟩
    · rintro ⟨hx, hu⟩
      have hxr := lt_of_le_of_lt hu hs
      refine ⟨⟨hx, hxr.trans_le hr1⟩, ?_⟩
      change birkhoff n x ≤ t
      rw [branch x hx hxr, mul_comm]
      apply (le_div_iff₀ ha0).1
      nlinarith [sq_le_sq' (by linarith : -Real.sqrt (t/a) ≤ x) hu]
  rw [cdf, hset, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hn, Real.sqrt_div ht.1.le]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_327731.main := by
  intro n
  obtain ⟨r, a, hr, hr1, ha, branch⟩ := first_branch n
  let c := 1 / Real.sqrt a
  have hc : 0 < c := by dsimp [c]; positivity
  have tail : ∀ t ∈ Ioo 0 (r ^ 2), cdf n t = c * Real.sqrt t :=
    fun _ ht => lower_tail n hr hr1 ha branch ht
  have pdf : ∀ t ∈ Ioo 0 (r ^ 2), density n t = c / (2 * Real.sqrt t) := by
    intro t ht
    have he : cdf n =ᶠ[𝓝 t] fun x => c * Real.sqrt x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using tail x hx
    rw [density, he.deriv_eq, ((Real.hasDerivAt_sqrt ht.1.ne').const_mul c).deriv]
    ring
  refine ⟨r ^ 2, c, by positivity, hc, fun t ht => ⟨tail t ht, pdf t ht⟩, ?_⟩
  intro hfinite
  have hbad : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 (r ^ 2)) := by
    apply (hfinite.const_mul (8 / c)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hp := ht.1
    have hs := Real.sqrt_pos.2 hp
    have he : (fun x => Real.log (density n x)) =ᶠ[𝓝 t]
        fun x => Real.log (c / (2 * Real.sqrt x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using congrArg Real.log (pdf x hx)
    have hder := ((hasDerivAt_const t c).div
      ((Real.hasDerivAt_sqrt hp.ne').const_mul 2) (by positivity)).log
      (show c / (2 * Real.sqrt t) ≠ 0 by positivity)
    simp only [Pi.div_apply] at hder
    have score : deriv (fun x => Real.log (density n x)) t = -(1 / (2*t)) := by
      rw [he.deriv_eq, hder.deriv]
      conv_rhs => rw [← Real.sq_sqrt hp.le]
      field_simp [hc.ne', hs.ne']
      ring
    change ‖t⁻¹‖ ≤ (8 / c) * (deriv (fun x => Real.log (density n x)) t ^ 2 * density n t)
    rw [score, pdf t ht, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    have ht1 : t ≤ 1 := by nlinarith [ht.2, sq_nonneg (1-r), mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    have hs1 : Real.sqrt t ≤ 1 := by nlinarith [Real.sq_sqrt hp.le]
    calc
      t⁻¹ ≤ t⁻¹ ^ 2 := by nlinarith [(one_le_inv₀ hp).2 ht1, sq_nonneg (t⁻¹ - 1)]
      _ ≤ t⁻¹ ^ 2 / Real.sqrt t := (le_div_iff₀ hs).2 (mul_le_of_le_one_right (sq_nonneg _) hs1)
      _ = _ := by field_simp; ring
  have hi : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 (r ^ 2)) := by
    simpa only [Real.rpow_neg_one] using hbad
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (show 0 < r ^ 2 by positivity)).1 hi
  linarith
