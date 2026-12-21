import OMAStatements.S_mo_258021
open OMA.S_mo_258021
-- Excluded middle x or not x is globally valid (fixed sieves are constant, by definitional unfolding of shift)
-- but fails internally at the sieve of positive naturals.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258021.main) := fun h => by
  refine Or.elim ((congrArg (·.holds 0) ((h 1 (.or (.var 0) (.not (.var 0)))).1 fun v hv => ?_)).mpr trivial 0 fun _ => ⟨(0 < ·), by omega⟩) (Nat.lt_irrefl 0) (· 1 Nat.one_pos)
  have e k : (v 0).holds k = _ := congrArg (·.holds 0) (hv 0 k)
  simp [eval, join, neg, imp, topSieve, e, em]
