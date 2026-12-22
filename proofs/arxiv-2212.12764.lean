import OMAStatements.S_arxiv_2212_12764
import Mathlib

-- Problem arxiv-2212.12764: the Banach fixed point theorem.  A contraction of a non-empty complete
-- metric space has a unique fixed point, and every orbit converges to it.
-- Upstream: https://arxiv.org/abs/2212.12764
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.  The hypothesis says that f is Lipschitz with a constant k < 1, i.e.
-- `ContractingWith k f`; Mathlib's Banach fixed point theorem then gives the fixed point, its
-- uniqueness and the convergence of the iterates.

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12764.main := by
  intro X _ _ _ f ⟨k, hk0, hk1, hk⟩
  have hc : ContractingWith ⟨k, hk0⟩ f := ⟨by exact_mod_cast hk1, .of_dist_le_mul hk⟩
  exact ⟨_, hc.fixedPoint_isFixedPt, fun _ => hc.fixedPoint_unique, hc.tendsto_iterate_fixedPoint⟩
