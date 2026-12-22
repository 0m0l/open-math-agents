import OMAStatements.S_mo_106501
open OMA.S_mo_106501
theorem OMA.solution : type_of% @OMA.S_mo_106501.main := fun ⟨s, p, q⟩ => by
  have h := p ![0, 1]
  have h' := q ![0, 1] ![0, 1]
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h' 2
  have d := congrFun h' 4
  simp [fibreCup, cup, restrict, ← Matrix.zero_empty] at a b c d
  simp only [a, b] at c d
  nlinarith
