import OMAStatements.S_mo_383304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have key : ∀ a : ℕ → ℕ → G, Filter.Tendsto a Filter.atTop (nhds 0) ↔
      ∀ m, ∃ N, ∀ n, N ≤ n → a n m = 0 := by
    intro a
    rw [tendsto_pi_nhds]
    refine forall_congr' fun m => ?_
    rw [Pi.zero_apply, nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
  classical
  refine ⟨
    { toFun := fun a m => Finsupp.onFinset (Finset.range (Classical.choose ((key a.1).1 a.2 m)))
        (fun n => a.1 n m) (by
          intro n hn
          rw [Finset.mem_range]
          by_contra h
          exact hn (Classical.choose_spec ((key a.1).1 a.2 m) n (not_lt.1 h)))
      invFun := fun f => ⟨fun n m => f m n, (key _).2 (fun m => by
          refine ⟨(f m).support.sup id + 1, fun n hn => ?_⟩
          by_contra h
          have : n ∈ (f m).support := Finsupp.mem_support_iff.2 h
          have := Finset.le_sup (f := id) this
          simp at this; omega)⟩
      left_inv := fun a => by ext n m; simp
      right_inv := fun f => by ext m n; simp
      map_add' := fun a b => by ext m n; simp }⟩
