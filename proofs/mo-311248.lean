import OMAStatements.S_mo_311248
import Mathlib

/-!
Compare both densities through the reference value 1. A common rescaling
shows that the single-density score sends products to sums. Composing it with
exp therefore gives a continuous additive map on the real line. Its value
at 1 fixes its slope. Absolute continuity makes the likelihood ratio finite
and strictly positive almost everywhere under the first law.
-/

open OMA.S_mo_311248 Real MeasureTheory Set
open scoped ENNReal

private theorem character (s : ℝ → ℝ → ℝ) :
    Axioms s ↔ ∀ a b : ℝ, 0 < a → 0 < b → s a b = log a - log b := by
  constructor
  · rintro ⟨hc, hn, scale, chain⟩
    have add (x y : ℝ) : s (exp (x+y)) 1 = s (exp x) 1 + s (exp y) 1 := by
      rw [exp_add, mul_comm (exp x)]
      calc
        _ = s (exp y * exp x) (exp y) + s (exp y) 1 :=
          chain _ _ _ (by positivity) (exp_pos _) zero_lt_one
        _ = _ := by rw [show s (exp y*exp x) (exp y) = s (exp x) 1 by
                          simpa only [mul_one] using scale (exp x) 1 (exp y) (exp_pos _) zero_lt_one (exp_pos _)]
    let f : ℝ →+ ℝ := {
      toFun := fun x => s (exp x) 1
      map_add' := add
      map_zero' := by have he := add 0 0; simp only [add_zero] at he; linarith }
    have hcont : Continuous f :=
      hc.comp_continuous continuous_exp fun x => exp_pos x
    have vals (x : ℝ) : s (exp x) 1 = x := by
      have h := map_real_smul f hcont x (1 : ℝ)
      simpa only [smul_eq_mul, mul_one, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hn] using h
    intro a b ha hb
    have aa := vals (log a)
    have bb := vals (log b)
    rw [exp_log ha] at aa
    rw [exp_log hb] at bb
    linarith [chain a b 1 ha hb zero_lt_one]
  · intro score
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlog : ContinuousOn log (Ioi 0) := continuousOn_log.mono fun x hx =>
        ne_of_gt (show 0 < x from hx)
      apply hlog.congr
      intro x hx
      simpa using score x 1 hx zero_lt_one
    · simpa using score (exp 1) 1 (exp_pos _) zero_lt_one
    · intro a b r ha hb hr
      rw [score _ _ (mul_pos hr ha) (mul_pos hr hb), score _ _ ha hb,
        log_mul hr.ne' ha.ne', log_mul hr.ne' hb.ne']
      ring
    · intro a b c ha hb hc
      rw [score _ _ ha hc, score _ _ ha hb, score _ _ hb hc]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_311248.main := by
  intro s
  refine ⟨character s, ?_⟩
  intro hs Ω _ μ ν _ _
  classical
  by_cases ac : μ ≪ ν
  · have eqinfo : (fun x => s (μ.rnDeriv ν x).toReal 1) =ᵐ[μ] llr μ ν := by
      filter_upwards [Measure.rnDeriv_pos ac, ac.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hp hf
      have hpos := ENNReal.toReal_pos hp.ne' hf.ne
      simpa only [llr, log_one, sub_zero] using (character s).mp hs _ 1 hpos zero_lt_one
    simp only [divergence, InformationTheory.klDiv_def, integrable_congr eqinfo, ac, true_and,
      integral_congr_ae eqinfo]
    simp [Measure.real]
  · simp [divergence, ac]
