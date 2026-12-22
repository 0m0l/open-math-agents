-- Upstream: statements/mo-169066.lean (declaration OMA.S_mo_169066.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_169066
import Mathlib

open OMA.S_mo_169066

theorem OMA.solution : type_of% @OMA.S_mo_169066.main := by
  unfold mathiasLe
  refine ⟨fun p => ⟨subset_rfl, subset_rfl, fun x hx hn => (hn hx).elim⟩, ?_, ?_, ?_⟩
  · rintro p q r ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨k1.trans h1, h2.trans k2, fun x hx hr => ?_⟩
    by_cases hq : x ∈ q.1.1
    · exact k3 x hq hr
    · exact k2 (h3 x hx hq)
  · rintro p q ⟨h1, h2, -⟩ ⟨k1, k2, -⟩
    exact Subtype.ext (Prod.ext (Finset.Subset.antisymm k1 h1) (Set.Subset.antisymm h2 k2))
  · intro U hU p q hs hp hq
    have hI : p.1.2 ∩ q.1.2 ∈ U := by
      have := Filter.inter_mem (f := (U : Filter ℕ)) hp hq
      exact this
    have hinf : (p.1.2 ∩ q.1.2).Infinite := by
      intro hfin
      obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hI
      exact hU x (by rw [hx]; exact Ultrafilter.mem_pure.2 (Set.mem_singleton x))
    refine ⟨⟨(p.1.1, p.1.2 ∩ q.1.2), hinf, fun x hx y hy => p.2.2 x hx y hy.1⟩, hI,
      ⟨subset_rfl, Set.inter_subset_left, fun x hx hn => (hn hx).elim⟩,
      ⟨fun x hx => ?_, Set.inter_subset_right, fun x hx hn => (hn ?_).elim⟩⟩
    · show x ∈ p.1.1
      rw [hs]; exact hx
    · rw [← hs]; exact hx
