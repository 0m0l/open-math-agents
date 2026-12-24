import OMAStatements.S_mo_432854

open OMA.S_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' h
    funext i
    fin_cases i <;> first
      | exact congrFun h (0 : Fin 6)
      | exact congrFun h (1 : Fin 6)
      | exact congrFun h (2 : Fin 6)
  · intro b b' h
    funext i
    fin_cases i <;> first
      | exact congrFun h (3 : Fin 6)
      | exact congrFun h (4 : Fin 6)
  · intro a b h
    constructor
    · funext i
      fin_cases i <;> first
        | exact congrFun h (0 : Fin 6)
        | exact congrFun h (1 : Fin 6)
        | exact congrFun h (2 : Fin 6)
    · funext i
      fin_cases i <;> first
        | exact (congrFun h (3 : Fin 6)).symm
        | exact (congrFun h (4 : Fin 6)).symm
