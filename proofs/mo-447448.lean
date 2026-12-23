import OMAStatements.S_mo_447448
-- Problem: Bockstein phase vs triple self-intersection mod 2 (MathOverflow 447448)
-- Upstream: lefttosolve statements/mo-447448.lean (declaration OMA.S_mo_447448.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Idea: Sq¹a = a² at cochain level (Albanese, Goodwillie in the MO comments): under δa = 0, bockstein a = cup a a
-- pointwise; with x = a(12), y = a(02), z = a(01), x + y + z = 0 mod 2 gives ((x - y + z) mod 4)/2 = z·x.
open OMA.S_mo_447448
theorem OMA.solution : type_of% @OMA.S_mo_447448.main := by
  intro _ _ _ _ _ _ _ _ a h
  congr
  ext s
  have := congrFun h.1 s
  have : front 1 1 s = face s 2 ∧ back 1 1 s = face s 0 := by
    unfold front back; and_intros <;> congr 1 <;> decide
  simp [coboundary, bockstein, cup, Fin.sum_univ_succ, *] at *
  generalize a (face s 0) = x, a (face s 1) = y, a (face s 2) = z at *
  decide +revert
