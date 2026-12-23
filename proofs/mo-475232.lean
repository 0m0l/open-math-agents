import OMAStatements.S_mo_475232

open OMA.S_mo_475232

private lemma commutator_le_ker {N A : Type*} [Group N] [CommGroup A] (χ : N →* A) :
    commutator N ≤ χ.ker := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def]
  simp only [map_mul, map_inv]
  simp [mul_left_comm]

theorem OMA.solution : type_of% @OMA.S_mo_475232.main := by
  intro N _
  refine ⟨fun A _ χ => commutator_le_ker χ, fun x =>
    ⟨fun hx A _ χ => commutator_le_ker χ hx, fun hall => ?_⟩⟩
  have h1 : Abelianization.of x = 1 := hall (Abelianization N) Abelianization.of
  exact (QuotientGroup.eq_one_iff x).mp h1
