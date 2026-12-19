import OMAStatements.S_mo_286423

open NumberField OMA.S_mo_286423

-- red is built from AddMonoidHom.compLeft of the Int cast; the kernel step writes x as m times a preimage; ideal closure by summing the basis expansion.
theorem OMA.solution : type_of% @OMA.S_mo_286423.main := by
  intro K _ _ _ a b c d B h₀ h₁ h₂ m hm
  let : NeZero m := ⟨hm.ne'⟩
  let red := (AddMonoidHom.compLeft (Int.castAddHom (ZMod m)) _).comp B.equivFun.toLinearMap.toAddMonoidHom
  have sur : Function.Surjective red := ZMod.intCast_surjective.comp_left.comp B.equivFun.surjective
  have rw₁ x : red (B 1*x) = mulOmega (a : ZMod m) b c d (red x) := by
    ext i; fin_cases i <;> simp [red, h₁, mulOmega]
  have rw₂ x : red (B 2*x) = mulTheta (a : ZMod m) b c d (red x) := by
    ext i; fin_cases i <;> simp [red, h₂, mulTheta]
  change _ ↔ 0 < Nat.card _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨I, hI⟩
    have hker : red.ker ≤ I.toAddSubgroup := fun x hx => by
      choose w hw using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx i)
      rw [show x = B.equivFun.symm (m • w) from B.equivFun.injective (by rw [B.equivFun.apply_symm_apply]; ext i; simpa using hw i), map_nsmul, ← hI]
      exact I.toAddSubgroup.nsmul_index_mem _
    refine ⟨⟨I.toAddSubgroup.map red, (I.toAddSubgroup.index_map_eq sur hker).trans hI, ?_⟩,
      inferInstance⟩
    rintro v ⟨x, hx, rfl⟩
    exact ⟨⟨B 1*x, I.mul_mem_left _ hx, rw₁ x⟩, ⟨B 2*x, I.mul_mem_left _ hx, rw₂ x⟩⟩
  · rintro ⟨⟨H, hidx, hstab⟩, _⟩
    let P := H.comap red
    have hB i x (hx : x ∈ P) : B i*x ∈ P := by
      fin_cases i <;> simpa [P, h₀, rw₁, rw₂, hstab _ hx] using hx
    let I : Ideal (𝓞 K) := { P with smul_mem' := fun r x hx => by rw [← B.sum_repr r, Finset.sum_smul]; exact P.sum_mem fun i _ => by simpa only [smul_eq_mul, smul_mul_assoc] using P.zsmul_mem (hB i x hx) (B.repr r i) }
    exact ⟨I, (H.index_comap_of_surjective sur).trans hidx⟩
