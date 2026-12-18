import OMAStatements.S_mo_51982

theorem OMA.mo_51982_aux (k : Type) (A : Type) [CommRing k] [CommRing A] [Algebra k A]
    (I : Ideal A) (n : ℕ) : ∀ x ∈ I ^ (n + 1),
      KaehlerDifferential.D k A x ∈ (I ^ n) • (⊤ : Submodule A (Ω[A⁄k])) := by
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine add_mem ?_ ?_
      · exact Submodule.smul_mem_smul ha Submodule.mem_top
      · have h := Submodule.smul_mem_smul hb (ih a ha)
        rw [← mul_smul, ← pow_succ'] at h
        exact h
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

theorem OMA.solution : type_of% @OMA.S_mo_51982.main := by
  intro k A _ _ _ _ n x hx
  exact OMA.mo_51982_aux k A _ n x hx
