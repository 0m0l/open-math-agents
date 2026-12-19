import OMAStatements.S_mo_335360

-- Problem: the H = 1 case of the divisibility theorem for finite cyclic groups
-- Upstream: formal-conjectures statements/mo-335360.lean (declaration OMA.S_mo_335360.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hn
  have h := IsCyclic.card_powMonoidHom_ker (G := G) n
  rw [Nat.gcd_eq_right hn] at h
  exact h
