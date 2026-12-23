import OMAStatements.S_mo_439282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ hδ N a b
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_choose_succ_nsmul (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b) n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : n + 1 - i = n - i + 1 := by have := Finset.mem_range.1 hi; omega
    rw [map_nsmul, hδ, smul_add, hi', Function.iterate_succ_apply', Function.iterate_succ_apply']
    abel
