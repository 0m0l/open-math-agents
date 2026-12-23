import OMAStatements.S_mo_246789

open OMA.S_mo_246789 Finset

-- hv: any symmetric matrix with zero diagonal and off-diagonal values in {1, 2} is valid; Q = univ gives unitW.
-- If neither (a,b) nor (b,a) is queried, the matrix with value 2 off Q passes the certificate but has diameter 2.
theorem OMA.solution : type_of% @OMA.S_mo_246789.main := fun n _ =>
  have hv (Q : Finset (Fin n × Fin n)) : Valid fun i j => if i = j then 0 else if (i, j) ∈ Q ∨ (j, i) ∈ Q then 1 else 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> dsimp only <;> split_ifs <;> simp_all [eq_comm, or_comm]
  ⟨fun w hw s => ⟨le_sup (mem_univ s), Finset.sup_le fun i _ => Finset.sup_le fun j _ => (hw.2.2 i s j).trans (two_mul (row w s) ▸ hw.1 i s ▸ add_le_add (le_sup (mem_univ i)) (le_sup (mem_univ j)))⟩,
   by convert hv univ; simp [unitW], fun Q hc a b hab => by
    by_contra h
    have := hc _ (hv Q) (fun p hp => by simp [unitW, hp]) ▸ (by simp [diam, row, unitW, ite_le_one] : diam unitW ≤ 1)
    simp_all [diam, row]
    simpa [hab, h] using this a b⟩
