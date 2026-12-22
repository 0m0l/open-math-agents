import OMAStatements.S_mo_434375

open OMA.S_mo_434375

namespace OMA.P_mo_434375

def actA : OMA.S_mo_434375.Action V V where
  act g x := g + x
  zero_act x := zero_add x
  add_act g h x := add_assoc g h x

def actB : OMA.S_mo_434375.Action V V where
  act g x := (g.1 + g.2, g.1 + g.2) + x
  zero_act := by decide
  add_act := by decide

def e1 : V ≃ V where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.1 + p.2)
  left_inv := by intro p; revert p; decide
  right_inv := by intro p; revert p; decide

def e2 : V ≃ V where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv := by intro p; revert p; decide
  right_inv := by intro p; revert p; decide

lemma cardA : Fintype.card ↥(basis (G := V) (X := V) actA) = 1 := by
  rw [Fintype.card_coe]
  decide

lemma cardB : Fintype.card ↥(basis (G := V) (X := V) actB) = 4 := by
  rw [Fintype.card_coe]
  decide

lemma rankA : Module.finrank ℤ (K0 actA) = 1 := by
  rw [Module.finrank_fintype_fun_eq_card, cardA]

lemma rankB : Module.finrank ℤ (K0 actB) = 4 := by
  rw [Module.finrank_fintype_fun_eq_card, cardB]

end OMA.P_mo_434375

open OMA.P_mo_434375 in
theorem OMA.solution : type_of% @OMA.S_mo_434375.main := by
  refine ⟨actA, actB, ⟨e1, by decide⟩, ⟨e2, by decide⟩, rankA, rankB, ?_⟩
  rintro ⟨f⟩
  have h := f.toIntLinearEquiv.finrank_eq
  rw [rankA, rankB] at h
  omega
