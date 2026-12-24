import OMAStatements.S_mo_487379

open OMA.S_mo_487379

theorem OMA.solution : type_of% @OMA.S_mo_487379.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ k hlt hk
    omega
  · intro K inst
    dsimp only
    let D : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
      { carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
        add_mem' := fun {A B} hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c {A} hA ↦ ⟨by simp [hA.1], by simp [hA.2]⟩ }
    change Module.finrank K D = 2
    let e : D ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun M j => M.val j j
        invFun := fun f => ⟨Matrix.diagonal f, by
          change Matrix.diagonal f 0 1 = 0 ∧ Matrix.diagonal f 1 0 = 0
          constructor <;> apply Matrix.diagonal_apply_ne <;> decide
        ⟩
        left_inv := by
          intro M
          apply Subtype.ext
          have h : M.val 0 1 = 0 ∧ M.val 1 0 = 0 := M.property
          change Matrix.diagonal (fun j => M.val j j) = M.val
          ext j k
          fin_cases j <;> fin_cases k <;> simp [Matrix.diagonal_apply, h.1, h.2]
        right_inv := by
          intro f
          funext j
          simp
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    rw [e.finrank_eq]
    simp
  · intro K V L1 L2 _ _ _ _ _ _ _ i p hi hp hex hn
    exfalso
    apply hn
    exact Module.projective_lifting_property p LinearMap.id hp
  · intro g hg
    dsimp only
    omega
