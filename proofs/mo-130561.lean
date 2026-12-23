import OMAStatements.S_mo_130561

/-
Extension classes and Galois cohomology (MathOverflow 130561, Miyako Nara).
Apache-2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Statement and original argument by CydeWeys (#142290, #142310).
Based on Interne52105110 (#236055) and the local actions and extensions
of csjune (#209619). Shorter proof by @science-prince.
-/

open OMA.S_mo_130561

theorem OMA.solution : type_of% @OMA.S_mo_130561.main := by
  intro K _
  let tr (M : Type) [AddCommGroup M] : DistribMulAction (Field.absoluteGaloisGroup K) M :=
    { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl,
      smul_zero _ := rfl, smul_add _ _ _ := rfl }
  let tc (M : Type) [AddCommGroup M] :
      @ContinuousSMul (Field.absoluteGaloisGroup K) M (tr M).toSMul _ ⊥ :=
    @ContinuousSMul.mk _ _ (tr M).toSMul _ ⊥ (@continuous_snd _ M _ ⊥)
  let _ := tr ℤ
  let _ := tr (ZMod 2)
  refine ⟨ℤ, ZMod 2, inferInstance, inferInstance, tr _, tr _, tc _, tc _, ?_⟩
  rintro ⟨e⟩
  -- The same vanishing rules out both nonzero coefficients and a section of reduction mod 2.
  have vanish (f : ZMod 2 →+ ℤ) (c) : f c = 0 := by
    have h := congrArg f (show c + c = 0 by revert c; decide)
    rw [map_add, map_zero] at h
    omega
  have sub : Subsingleton (H1Cont K (HomCont K (ZMod 2) ℤ)) :=
    ⟨Quotient.ind₂ fun a b => congrArg Quotient.mk'' <| by
      cases a; cases b; congr; funext g; ext c
      exact (vanish _ c).trans (vanish _ c).symm⟩
  let split : Ext K ℤ (ZMod 2) :=
    ⟨ℤ × ZMod 2, inferInstance, tr _, tc _, .inl _ _, .snd _ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => (Prod.mk.inj h).1,
      fun c => ⟨(0, c), rfl⟩,
      fun b => ⟨fun h => ⟨b.1, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩⟩
  let red : Ext K ℤ (ZMod 2) :=
    ⟨ℤ, inferInstance, tr _, tc _, .mulLeft 2, Int.castAddHom _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => by dsimp at h; omega,
      fun c => ⟨c.val, by simp⟩, fun b =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).trans (exists_congr fun _ => eq_comm)⟩
  -- Transport the split section along the putative equivalence of extensions.
  obtain ⟨φ, _, _, hp⟩ := Quotient.exact (e.injective (sub.elim (e ⟦split⟧) (e ⟦red⟧)))
  have z : φ (0, 1) = (0 : ℤ) := vanish (φ.toAddMonoidHom.comp (.inr ℤ _)) 1
  exact one_ne_zero (show (1 : ZMod 2) = 0 from (hp (0, 1)).symm.trans
    ((congrArg red.p z).trans (map_zero red.p)))
