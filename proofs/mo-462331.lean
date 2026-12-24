import OMAStatements.S_mo_462331
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_462331.main := by
  intro T _ f fs _ _ lam _ hU hL t ht
  refine ⟨fun n => lam n t, ?_, ?_⟩
  · have h1 := hL.tendsto_at t
    exact tendsto_subtype_rng.mpr h1
  · by_contra hc
    rw [Filter.not_eventually] at hc
    apply ht
    apply continuousAt_of_locally_uniform_approx_of_continuousAt
    intro u hu
    obtain ⟨n, hn1, hn2⟩ := (hc.and_eventually (hU u hu)).exists
    refine ⟨Set.univ, Filter.univ_mem, fun s => fs n (lam n s), ?_, fun y _ => hn2 y⟩
    exact ContinuousAt.comp (f := lam n) (not_not.mp hn1) (lam n).continuous.continuousAt
