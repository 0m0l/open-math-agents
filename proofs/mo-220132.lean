import OMAStatements.S_mo_220132

open OMA.S_mo_220132 in
theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun n σ => ?_, fun n hn => ⟨?_, fun K _ _ => ?_⟩⟩
  · rw [Matrix.det_permutation]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ⟨Equiv.swap 0 1, ?_⟩
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by simp)]
    simp
  · have hwd : ∀ p q : G n × (Fin n → K), Rel n K p q → p.2 ∘ p.1 = q.2 ∘ q.1 := by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      funext x
      simp
    have hcont : Continuous (fun p : G n × (Fin n → K) => p.2 ∘ p.1) := by
      refine continuous_pi fun i => ?_
      rw [continuous_prod_of_discrete_left]
      intro g
      exact continuous_apply (g i)
    refine ⟨{ toFun := Quot.lift (fun p : G n × (Fin n → K) => p.2 ∘ p.1) hwd
              invFun := fun v => Quot.mk _ (1, v)
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun g => ⟨LinearEquiv.funCongrLeft K K g, fun v => ?_⟩⟩
    · rintro ⟨g, v⟩
      refine (Quot.sound ⟨g⁻¹, ?_, ?_⟩ : Quot.mk (Rel n K) (g, v) = Quot.mk _ (1, v ∘ g)).symm
      · simp
      · rfl
    · intro v
      rfl
    · exact continuous_quot_lift _ hcont
    · exact continuous_quot_mk.comp (by fun_prop)
    · rfl
