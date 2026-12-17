import OMAStatements.S_mo_370483

-- Problem: product decompositions and maps from Z x Z (MathOverflow 370483)
-- Credit: @yhay81
-- Proof: A = M_2(Z) with f(a, b) = diag(a, b). If e : A = B x C sent f(a, b) to (a, b), then
-- e(f(1, 0)) = (1, 0) would be central, so diag(1, 0) would commute with E12, which it does not.

namespace OMA.P370483

open OMA.S_mo_370483

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- `(a, b) ↦ diag(a, b)`. -/
def fdiag : ℤ × ℤ →+* M2 :=
  (Matrix.diagonalRingHom (Fin 2) ℤ).comp (Pi.ringHom ![RingHom.fst ℤ ℤ, RingHom.snd ℤ ℤ])

theorem fdiag_10 : fdiag (1, 0) = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fdiag] <;> rfl

end OMA.P370483

open OMA.S_mo_370483 OMA.P370483 in
theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  refine ⟨RingCat.of M2, fdiag, ?_⟩
  rintro ⟨B, C, e, he⟩
  have h1 : e (fdiag (1, 0)) = (1, 0) := by
    rw [he (1, 0)]; simp
  let a : M2 := !![0, 1; 0, 0]
  have hcomm : e (fdiag (1, 0) * a) = e (a * fdiag (1, 0)) := by
    rw [map_mul, map_mul, h1]
    ext <;> simp
  have := e.injective hcomm
  rw [fdiag_10] at this
  have h2 := congrFun (congrFun this 0) 1
  simp [a] at h2
