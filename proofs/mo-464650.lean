import OMAStatements.S_mo_464650

open OMA.S_mo_464650

theorem OMA.solution : type_of% @OMA.S_mo_464650.main := by
  intro A _ a
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h n
    have hn : (QuotientAddGroup.mk a : A ⧸ nMulSubgroup A n) = 0 := congrFun h n
    exact (QuotientAddGroup.eq_zero_iff a).mp hn
  · intro h
    funext n
    exact (QuotientAddGroup.eq_zero_iff a).mpr (h n)
