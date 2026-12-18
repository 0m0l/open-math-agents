import OMAStatements.S_mo_443048
import Mathlib
open Real OMA.S_mo_443048 Filter
open scoped Topology
private noncomputable def v (c x : ℝ) := log 2 - 2 * log (cosh (x-c))
private lemma dv (c : ℝ) : deriv (v c) = fun x => -2 * sinh (x-c) / cosh (x-c) := by
  funext x
  have h' := (hasDerivAt_log (cosh_pos (x-c)).ne').comp x
    ((hasDerivAt_cosh (x-c)).comp x ((hasDerivAt_id x).sub_const c))
  have hh := ((h'.const_mul 2).const_sub (log 2)).deriv
  change deriv (v c) x = _ at hh
  rw [hh]
  simp only [div_eq_mul_inv]
  ring
private lemma eqn (c x : ℝ) : deriv (deriv (v c)) x + exp (v c x) = 0 := by
  rw [dv]
  have hs := (hasDerivAt_sinh (x-c)).comp x ((hasDerivAt_id x).sub_const c)
  have hc := (hasDerivAt_cosh (x-c)).comp x ((hasDerivAt_id x).sub_const c)
  have h := ((hs.const_mul (-2)).div hc (cosh_pos (x-c)).ne').deriv
  simp only [Function.comp_def, id_eq, mul_one, Pi.div_def] at h
  rw [h, v, exp_sub, exp_log (by norm_num), two_mul (log _), exp_add, exp_log (cosh_pos _)]
  field_simp [(cosh_pos (x-c)).ne']
  nlinarith [cosh_sq_sub_sinh_sq (x-c)]

theorem OMA.solution : type_of% @OMA.S_mo_443048.main := by
  intro f u hu
  let w (c a : ℝ) : ℝ × ℝ → ℝ := if a = 0 then fun p => v c p.1 else u a
  have m (c a : ℝ) (ha : a ≠ 0) : w c a = u a := by simp [w,ha]
  have s (c a : ℝ) : Solves f a (w c a) := by
    by_cases ha : a = 0
    · subst a
      simp only [w, if_true]
      constructor
      · unfold v
        exact contDiff_const.sub (contDiff_const.mul ((contDiff_cosh.comp (contDiff_fst.sub contDiff_const)).log (fun p => (cosh_pos _).ne')))
      · intro p
        simpa [lap] using eqn c p.1
    · rw [m c a ha]
      exact hu a ha
  have l (c : ℝ) (h : ContinuousAt (fun a => w c a (0,0)) 0) : Tendsto (fun a => u a (0,0)) (𝓝[>] 0) (𝓝 (v c 0)) := by
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) h.tendsto
    simp only [w, if_true] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp [ne_of_gt (show 0 < a from ha)]
  by_cases h₀ : ContinuousAt (fun a => w 0 a (0,0)) 0
  · refine ⟨w 1, m 1, s 1, ?_⟩
    intro h₁
    have he := tendsto_nhds_unique (l 0 h₀) (l 1 h₁)
    simp [v] at he
    linarith [log_pos (one_lt_cosh.mpr (one_ne_zero : (1:ℝ) ≠ 0))]
  · exact ⟨w 0, m 0, s 0, h₀⟩

