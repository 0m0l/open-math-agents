import OMAStatements.S_mo_449459

open CategoryTheory MonoidalCategory
noncomputable section

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_449459.main := by
  classical
  intro k G K _ _ _ _ H p hp V hscalar
  let D := (Rep.ihom V).obj V
  have hker : p.ker ≤ D.ρ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    obtain ⟨c,hc⟩ := hscalar g hg
    apply LinearMap.ext
    intro x
    let f : V →ₗ[k] V := x
    change V.ρ g ∘ₗ f ∘ₗ V.ρ g⁻¹ = f
    ext v
    change V.ρ g (f (V.ρ g⁻¹ v)) = f v
    calc
      _ = c • f (V.ρ g⁻¹ v) := hc _
      _ = f (c • V.ρ g⁻¹ v) := (f.map_smul c _).symm
      _ = f (V.ρ g (V.ρ g⁻¹ v)) := congrArg f (hc _).symm
      _ = f v := congrArg f (V.ρ.self_inv_apply g v)
  have hku : p.ker ≤ D.ρ.toHomUnits.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact MonoidHom.mem_ker.mp (hker hg)
  let units : H →* (Module.End k D.V)ˣ :=
    p.liftOfSurjective (G₃ := (Module.End k D.V)ˣ) hp ⟨D.ρ.toHomUnits,hku⟩
  let represent : H →* Module.End k D.V := (Units.coeHom _).comp units
  let E : Rep k H := Rep.of represent
  have hρ : represent.comp p = D.ρ := by
    apply MonoidHom.ext
    intro g
    have hh : units (p g) = D.ρ.toHomUnits g :=
      p.liftOfRightInverse_comp_apply (Function.surjInv hp) (Function.rightInverse_surjInv hp) ⟨D.ρ.toHomUnits,hku⟩ g
    exact congrArg Units.val hh
  have hE : Rep.res p E = D := by
    change Rep.of (represent.comp p) = D
    rw [hρ]
  refine ⟨E, ⟨eqToIso hE⟩, ?_⟩
  intro X
  let B : Rep k H := Rep.res H.subtype X
  let X' : Rep k K := Rep.res (H.subtype.comp p) X
  have hx : Rep.res p B = X' := rfl
  let er : (B ⟶ E) ≃ (Rep.res p B ⟶ Rep.res p E) :=
    Equiv.ofBijective (Rep.resMap p)
      ⟨(Rep.resFunctor p).map_injective, (Rep.full_res p hp).map_surjective⟩
  let ei : (Rep.res p B ⟶ Rep.res p E) ≃ (X' ⟶ D) :=
    Equiv.cast (congrArg₂ (fun A B : Rep k K => A ⟶ B) hx hE)
  let et : (X' ⟶ D) ≃ (V ⊗ X' ⟶ V) := (Rep.tensorHomEquiv V X' V).symm
  let eb : (V ⊗ X' ⟶ V) ≃ (X' ⊗ V ⟶ V) :=
    { toFun := fun f => (β_ X' V).hom ≫ f
      invFun := fun f => (β_ X' V).inv ≫ f
      left_inv := by intro f; simp
      right_inv := by intro f; simp }
  exact ⟨((Rep.resIndAdjunction k H).homEquiv X E).symm.trans (er.trans (ei.trans (et.trans eb)))⟩
