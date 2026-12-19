import OMAStatements.S_mo_220132

open OMA.S_mo_220132

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun n σ => by simp [Matrix.det_permutation], fun n hn => ⟨?_, ?_⟩⟩
  · refine ⟨Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩, ?_⟩
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap]
    · simp
    · intro h
      have := congrArg Fin.val h
      simp at this
  · intro K _ _
    let f : G n × (Fin n → K) → (Fin n → K) := fun p => p.2 ∘ p.1
    have hf : ∀ a b, Rel n K a b → f a = f b := by
      rintro ⟨σ, v⟩ ⟨τ, w⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      funext x
      simp [f, Equiv.Perm.mul_apply]
    have hfc : Continuous f := by
      refine continuous_pi fun x => ?_
      show Continuous fun p : G n × (Fin n → K) => p.2 (p.1 x)
      exact continuous_prod_of_discrete_left.mpr (fun σ => continuous_apply (σ x))
    refine ⟨{ toFun := Quot.lift f hf
              invFun := fun v => Quot.mk _ ((1 : G n), v)
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := continuous_quot_lift hf hfc
              continuous_invFun :=
                continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }, ?_⟩
    · intro q
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨σ, v⟩ := p
        apply Quot.sound
        refine ⟨σ, ?_, ?_⟩
        · simp
        · funext x
          simp [f]
    · intro v
      rfl
    · intro g
      refine ⟨LinearEquiv.funCongrLeft K K g, fun v => ?_⟩
      rfl
