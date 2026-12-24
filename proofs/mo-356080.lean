import OMAStatements.S_mo_356080

/-!
Source: https://mathoverflow.net/questions/356080
Credit: @Kay0k1

Two-point discrete X and integral coefficients: compute the separability splitting on the four coordinates of the tensor square of the function ring. It splits multiplication as a bimodule map, the algebraic Hochschild calculation input, not a computation of spectral THH.
-/

open OMA.S_mo_356080

theorem OMA.solution : type_of% @OMA.S_mo_356080.main := by
  refine ⟨fun f i j => if i = j then f i else 0, ?_, ?_, ?_, ?_⟩
  · simp
  · intro f g
    funext i j
    by_cases h : i = j <;> simp [h]
  · intro a f b i j
    by_cases h : i = j <;> simp [h]
  · intro f i j h
    simp [h]
