import OMAStatements.S_mo_424416

open OMA.S_mo_424416

theorem OMA.solution : type_of% @OMA.S_mo_424416.main := by
  intro L _ _ K P hKK hKP hPP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    apply Prod.ext <;> simp [cBracket, add_lie] <;> abel
  · intro a b c
    apply Prod.ext <;> simp [cBracket, lie_add] <;> abel
  · intro r a b
    apply Prod.ext <;> simp [cBracket, smul_lie, smul_sub, smul_add]
  · intro r a b
    apply Prod.ext <;> simp [cBracket, lie_smul, smul_sub, smul_add]
  · intro a
    apply Prod.ext
    · simp [cBracket]
    · change ⁅a.1, a.2⁆ + ⁅a.2, a.1⁆ = 0
      rw [← lie_skew a.1 a.2, neg_add_cancel]
  · intro a b c
    let J (x y z : L) : L := ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆
    have hJ (x y z : L) : J x y z = 0 := lie_jacobi x y z
    apply Prod.ext
    · simp only [cBracket, Prod.fst_add, Prod.fst_zero, lie_sub, lie_add]
      calc
        _ = J a.1 b.1 c.1 - J a.1 b.2 c.2 - J a.2 b.1 c.2 - J a.2 b.2 c.1 := by
          dsimp [J]
          abel
        _ = 0 := by simp [hJ]
    · simp only [cBracket, Prod.snd_add, Prod.snd_zero, lie_sub, lie_add]
      calc
        _ = J a.1 b.1 c.2 + J a.1 b.2 c.1 + J a.2 b.1 c.1 - J a.2 b.2 c.2 := by
          dsimp [J]
          abel
        _ = 0 := by simp [hJ]
  · intro a b haK haP hbK hbP
    refine ⟨K.sub_mem (hKK _ haK _ hbK) (hPP _ haP _ hbP), P.add_mem (hKP _ haK _ hbP) ?_⟩
    rw [← lie_skew a.2 b.1]
    exact P.neg_mem (hKP _ hbK _ haP)
