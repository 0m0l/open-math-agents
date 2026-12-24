import OMAStatements.S_mo_490102

open OMA.S_mo_490102

theorem OMA.solution : type_of% @OMA.S_mo_490102.main := by
  intro r B _ θ R _ hker
  let F := FreeGroup (Fin r)
  let S : Set (F × F) :=
    Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
      (fun w : F => ((1 : F), w)) '' R
  change fiberProd θ = Subgroup.closure S
  let H := Subgroup.closure S
  change fiberProd θ = H
  have hgen (i : Fin r) : (FreeGroup.of i, FreeGroup.of i) ∈ H :=
    Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  have hrel (w : F) (hw : w ∈ R) : (1, w) ∈ H :=
    Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)
  have hdiag (w : F) : (w, w) ∈ H :=
    FreeGroup.induction_on (C := fun x => (x, x) ∈ H) w
      H.one_mem hgen (fun _ hx => H.inv_mem hx) (fun _ _ hx hy => H.mul_mem hx hy)
  let ι : F →* F × F :=
    { toFun := fun w => (1, w)
      map_one' := rfl
      map_mul' := fun x y => by
        change ((1 : F), x * y) = (1 * 1, x * y)
        rw [one_mul] }
  let N := H.comap ι
  letI : N.Normal := ⟨by
    intro n hn g
    change (1, n) ∈ H at hn
    change (1, g * n * g⁻¹) ∈ H
    have hc := H.mul_mem (H.mul_mem (hdiag g) hn) (H.inv_mem (hdiag g))
    change (g * 1 * g⁻¹, g * n * g⁻¹) ∈ H at hc
    simpa only [mul_one, mul_inv_cancel] using hc⟩
  have hnormal : Subgroup.normalClosure R ≤ N :=
    Subgroup.normalClosure_le_normal (fun w hw => hrel w hw)
  apply le_antisymm
  · rintro ⟨u, v⟩ hp
    change θ u = θ v at hp
    have hk : u⁻¹ * v ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hp, inv_mul_cancel]
    rw [hker] at hk
    have hh : (1, u⁻¹ * v) ∈ H := hnormal hk
    have hm := H.mul_mem (hdiag u) hh
    change (u * 1, u * (u⁻¹ * v)) ∈ H at hm
    simpa only [mul_one, mul_assoc, mul_inv_cancel_left] using hm
  · apply (Subgroup.closure_le (fiberProd θ)).mpr
    intro p hp
    rcases hp with (⟨i, rfl⟩ | ⟨w, hw, rfl⟩)
    · rfl
    · have hk : w ∈ θ.ker := by
        rw [hker]
        exact Subgroup.subset_normalClosure hw
      change θ 1 = θ w
      rw [map_one, MonoidHom.mem_ker.mp hk]
