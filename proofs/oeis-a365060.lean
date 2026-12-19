import OMAStatements.S_oeis_a365060

-- Problem: A365060 disproof: the next-term set omits positivity, so a(2) = 0
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a365060.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: 0 lies in the defining set of a 2, so 2 <= a 2 <= 0, which no case of Nat.le can match.

open OMA.S_oeis_a365060

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365060.main) := fun h =>
  nomatch (h.1 (Nat.le_succ 1)).trans (Nat.sInf_le (m := 0) (by norm_num [terms, sopf]))
