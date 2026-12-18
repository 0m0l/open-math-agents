import OMAStatements.S_mo_177214
import Mathlib

-- Problem: mo-177214
-- Upstream: https://mathoverflow.net/questions/177214
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_177214.main := by
  intro U hU hc E _ _ chart hemb
  have := hemb.locallyConnectedSpace
  let p : U := ⟨_, hc⟩
  have hcomp : connectedComponent p = {p} := by
    ext q
    constructor
    · intro hq
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      have hcont : Continuous (fun r : U => (r : C(ℕ × ℝ, Bool)) x) :=
        (continuous_eval_const x).comp continuous_subtype_val
      have hs := ((isPreconnected_connectedComponent (x := p)).image _ hcont.continuousOn).subsingleton
      exact hs ⟨q, hq, rfl⟩ ⟨p, mem_connectedComponent, rfl⟩
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      rw [hq]; exact mem_connectedComponent
  have hp : IsOpen ({p} : Set U) := hcomp ▸ isOpen_connectedComponent
  have hc' : IsOpen ({ContinuousMap.const (ℕ × ℝ) false} : Set C(ℕ × ℝ, Bool)) := by
    have := hU.isOpenMap_subtype_val _ hp
    simpa [p] using this
  let f : ℕ → C(ℕ × ℝ, Bool) := fun n =>
    ⟨fun x => decide (x.1 = n), (continuous_of_discreteTopology (f := fun m : ℕ => decide (m = n))).comp continuous_fst⟩
  have ht : Filter.Tendsto f Filter.atTop (nhds (ContinuousMap.const (ℕ × ℝ) false)) := by
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK V _ hg
    have hfin := (hK.image continuous_fst).finite_of_discrete
    obtain ⟨N, hN⟩ := hfin.bddAbove
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun n hn x hx => ?_⟩
    have h1 : x.1 ≤ N := hN ⟨x, hx, rfl⟩
    have h2 : (f n) x = false := by
      simp only [f, ContinuousMap.coe_mk, decide_eq_false_iff_not]
      omega
    rw [h2]
    exact hg hx
  have hev := ht.eventually (hc'.mem_nhds rfl)
  obtain ⟨n, hn⟩ := hev.exists
  have := congrArg (fun g : C(ℕ × ℝ, Bool) => g (n, 0)) hn
  simp [f] at this
