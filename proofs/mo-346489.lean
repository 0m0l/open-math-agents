import OMAStatements.S_mo_346489

namespace OMA.Mo346489

open Matrix

private def graph (edges : Finset (Fin 6 × Fin 6)) : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ edges ∨ (j, i) ∈ edges)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance graphDec (edges : Finset (Fin 6 × Fin 6)) :
    DecidableRel (graph edges).Adj := fun i j => by
  change Decidable (i ≠ j ∧ ((i, j) ∈ edges ∨ (j, i) ∈ edges))
  infer_instance

private abbrev G := graph {(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3)}
private abbrev H := graph {(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3)}

private def Q : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 1/2,  1/2, -1/2,  1/2, 0, 0;
      1/2,  1/2,  1/2, -1/2, 0, 0;
     -1/2,  1/2,  1/2,  1/2, 0, 0;
      1/2, -1/2,  1/2,  1/2, 0, 0;
        0,    0,    0,    0, 1, 0;
        0,    0,    0,    0, 0, 1]

private theorem involution : Q * Q = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem intertwine : G.lapMatrix ℚ * Q = Q * H.lapMatrix ℚ := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem cospectral : (G.lapMatrix ℚ).charpoly = (H.lapMatrix ℚ).charpoly := by
  calc
    (G.lapMatrix ℚ).charpoly = ((G.lapMatrix ℚ * Q) * Q).charpoly := by
      rw [mul_assoc, involution, mul_one]
    _ = (Q * (G.lapMatrix ℚ * Q)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (H.lapMatrix ℚ).charpoly := by
      rw [intertwine, ← mul_assoc, involution, one_mul]

private theorem noniso : IsEmpty (G ≃g H) := by
  have hG : G.degree 0 = 4 := by decide +kernel
  have hH (v : Fin 6) : H.degree v ≠ 4 := by
    fin_cases v <;> decide +kernel
  exact ⟨fun f => hH (f 0) ((f.degree_eq 0).trans hG)⟩

end OMA.Mo346489

open OMA.Mo346489 in
theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  exact ⟨G, H, graphDec _, graphDec _, cospectral, noniso⟩
