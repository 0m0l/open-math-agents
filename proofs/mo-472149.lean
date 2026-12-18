import OMAStatements.S_mo_472149
import Mathlib

-- Problem: Number of spheres in complexes constructed from a Steiner Triple System
-- Upstream: formal-conjectures statements/mo-472149.lean:0 (declaration OMA.S_mo_472149.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have huniq : ∀ a b c, (M.map π.toEmbedding).Adj a b → (M.map π.toEmbedding).Adj a c → b = c := by
    intro a b c hb hc
    rw [SimpleGraph.map_adj] at hb hc
    obtain ⟨u, v, huv, rfl, rfl⟩ := hb
    obtain ⟨u', v', huv', hu', rfl⟩ := hc
    have : u' = u := π.toEmbedding.injective hu'
    subst this
    obtain ⟨w, -, hw⟩ := hM u'
    rw [hw v huv, hw v' huv']
  intro v p hp
  exact hp.snd_ne_penultimate (huniq v _ _ (p.adj_snd hp.not_nil) (p.adj_penultimate hp.not_nil).symm)

