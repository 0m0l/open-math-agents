import OMAStatements.S_mo_369888
import Mathlib

-- Problem: mo-369888
-- Upstream: https://mathoverflow.net/questions/369888
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter
open scoped Topology BigOperators
open OMA.S_mo_369888

namespace OMA.Aux_mo_369888

def J : DifferentialIdeal where
  mem x f := AnalyticAt ℂ f x ∧ (x = 0 → f =ᶠ[𝓝 x] fun _ => 0)
  analytic h := h.1
  congr h e := ⟨h.1.congr e, fun hx => e.symm.trans (h.2 hx)⟩
  local_mem := by
    intro x f h
    by_cases hx : x = 0
    · filter_upwards [h.1.eventually_analyticAt] with y hy
      refine ⟨hy, fun e => ?_⟩
      rw [show y = x from e.trans hx.symm]
      exact h.2 hx
    · filter_upwards [h.1.eventually_analyticAt, eventually_ne_nhds hx] with y hy hne
      exact ⟨hy, fun e => False.elim (hne e)⟩
  zero_mem _ := ⟨analyticAt_const, fun _ => EventuallyEq.rfl⟩
  sub_mem := by
    intro x f g h k
    refine ⟨h.1.sub k.1, fun hx => ?_⟩
    filter_upwards [h.2 hx, k.2 hx] with z hz kz
    exact sub_eq_zero.mpr (hz.trans kz.symm)
  mul_mem := by
    intro x f g h k
    refine ⟨h.mul k.1, fun hx => ?_⟩
    filter_upwards [k.2 hx] with z hz
    exact (congrArg (f z * ·) hz).trans (mul_zero _)
  deriv_mem := by
    intro x f h
    refine ⟨h.1.deriv, fun hx => ?_⟩
    simpa using (h.2 hx).deriv

end OMA.Aux_mo_369888

open OMA.Aux_mo_369888

theorem OMA.solution : type_of% @OMA.S_mo_369888.main := by
  refine ⟨J, fun h => ?_⟩
  obtain ⟨U, hu, h0, n, b, hb, basis⟩ := h 0
  cases n with
  | zero =>
    obtain ⟨c, _, hc, _⟩ := basis 0 h0 (fun _ => 1) analyticAt_const
    have he := (hc.2 rfl).eq_of_nhds
    simp at he
  | succ n =>
    have hu' : U ∈ 𝓝[≠] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds (hu.mem_nhds h0)
    obtain ⟨y, hy, hne⟩ := ((eventually_mem_set.mpr hu').and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    obtain ⟨c, _, _, uniq⟩ := basis y hy (fun _ => 0) analyticAt_const
    have allc (a : ℂ) : c 0 y = a := by
      apply EventuallyEq.eq_of_nhds (f := c 0) (g := fun _ => a)
      apply uniq (fun _ _ => a) (fun _ => analyticAt_const) _ 0
      refine ⟨analyticAt_const.sub ?_, fun e => False.elim (hne e)⟩
      refine AnalyticAt.congr (Finset.analyticAt_sum Finset.univ
        (f := fun i z => a * b i z) (fun i _ => analyticAt_const.mul (hb i y hy)))
        ?_
      exact Eventually.of_forall (fun z => Finset.sum_apply z _ _)
    exact zero_ne_one ((allc 0).symm.trans (allc 1))
