import OMAStatements.S_mo_38952
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_38952.main := by
  refine ⟨(1, 0), by simp, fun p hp => ?_, ?_⟩
  · haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨Submodule.span (ZMod p) {(((1 : ℤ) : ZMod p), ((0 : ℤ) : ZMod p))}, ?_,
      Submodule.mem_span_singleton_self _⟩
    apply finrank_span_singleton
    simp
  · have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have htop : Tendsto (fun i => (Nat.nth Nat.Prime i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
    exact (tendsto_inv_atTop_zero.comp htop).cesaro
