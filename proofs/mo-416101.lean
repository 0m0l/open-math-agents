import OMAStatements.S_mo_416101

open OMA.S_mo_416101 in
theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  grind [weightDenominator, uCoefficient]
