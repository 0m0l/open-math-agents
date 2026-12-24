import OMAStatements.S_mo_142069

open OMA.S_mo_142069

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142069.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Pi.basisFun ℂ (Fin 4)
  have hb : (fun i : Fin 4 => LinearMap.single ℂ (fun _ : Fin 4 => ℂ) i (1 : ℂ)) = b := by
    funext i
    simp [b, Pi.basisFun_apply]
  let D : SiegelOldData 2 (Fin 4 → ℂ) ℂ :=
    { f := 1
      f_ne_zero := one_ne_zero
      π := fun i => LinearMap.single ℂ (fun _ : Fin 4 => ℂ) i
      basis_independent := hb.symm ▸ b.linearIndependent
      basis_span := hb.symm ▸ b.span_eq
      finrank_eq := by simp
      T := 0
      a_p := 0
      eigen := by simp
      U := 0
      spinPoly := 0 }
  obtain ⟨M, -, hchar⟩ := h D
  exact (Matrix.charpoly_monic M).ne_zero hchar
