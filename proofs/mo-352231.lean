import OMAStatements.S_mo_352231

open TopologicalSpace Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let e1 : (Σ P : Opens Y → Opens X, ∀ x, OMA.S_mo_352231.profileFiber P x) ≃
      Σ P : Opens Y → Opens X, {g : X → Y // ∀ x, ∀ U : Opens Y, g x ∈ U ↔ x ∈ P U} :=
    Equiv.sigmaCongrRight fun P => (Equiv.subtypePiEquivPi).symm
  let e2 : C(X, Y) ≃
      Σ P : Opens Y → Opens X, {g : X → Y // ∀ x, ∀ U : Opens Y, g x ∈ U ↔ x ∈ P U} :=
    { toFun := fun f => ⟨fun U => ⟨f ⁻¹' U, U.isOpen.preimage f.continuous⟩,
        ⟨f, fun _ _ => Iff.rfl⟩⟩
      invFun := fun p => ⟨p.2.1, continuous_def.2 fun s hs => by
        have h : p.2.1 ⁻¹' s = (p.1 ⟨s, hs⟩ : Set X) :=
          Set.ext fun x => p.2.2 x ⟨s, hs⟩
        rw [h]
        exact (p.1 _).isOpen⟩
      left_inv := fun f => rfl
      right_inv := fun p => Sigma.subtype_ext
        (funext fun U => Opens.ext (Set.ext fun x => p.2.2 x U)) rfl }
  rw [Cardinal.mk_congr (e2.trans e1.symm), Cardinal.mk_sigma]
  congr 1
  ext P
  rw [Cardinal.mk_pi]
