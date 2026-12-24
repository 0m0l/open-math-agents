import OMAStatements.S_mo_206747

theorem OMA.solution : type_of% @OMA.S_mo_206747.main := by
  constructor
  · intro N ν hν H
    have hu : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    let F : H × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
      { toFun := fun p => p.1.val + p.2 • ν
        map_add' := by
          intro p q
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
          abel
        map_smul' := by
          intro r p
          simp [smul_add, smul_smul] }
    let g : EuclideanSpace ℝ (Fin (N + 1)) → H × ℝ := fun x =>
      (⟨x - inner ℝ x ν • ν, by
        apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        rw [inner_sub_left, real_inner_smul_left, hu, mul_one, sub_self]⟩, inner ℝ x ν)
    have hl : Function.LeftInverse g F := by
      rintro ⟨v, t⟩
      have hv : inner ℝ v.val ν = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
      have ht : inner ℝ (v.val + t • ν) ν = t := by
        rw [inner_add_left, hv, real_inner_smul_left, hu, mul_one, zero_add]
      apply Prod.ext
      · apply Subtype.ext
        change v.val + t • ν - inner ℝ (v.val + t • ν) ν • ν = v.val
        rw [ht, add_sub_cancel_right]
      · exact ht
    have hr : Function.RightInverse g F := by
      intro x
      exact sub_add_cancel x (inner ℝ x ν • ν)
    exact ⟨{ F with invFun := g, left_inv := hl, right_inv := hr },
      fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro B G P _ _ _ ι i₁ i₂ h univ
    have he : i₁ = i₂ := by
      ext x
      obtain ⟨b, rfl⟩ := ι.surjective x
      exact DFunLike.congr_fun h b
    subst i₂
    obtain ⟨f, hf, _⟩ := univ G (MonoidHom.id G) (MonoidHom.id G) rfl
    have hi : i₁.comp f = MonoidHom.id P := by
      apply (univ P i₁ i₁ rfl).unique
      · have hc : (i₁.comp f).comp i₁ = i₁ := by
          rw [MonoidHom.comp_assoc, hf.1, MonoidHom.comp_id]
        exact ⟨hc, hc⟩
      · exact ⟨rfl, rfl⟩
    exact ⟨rfl, { f with invFun := i₁,
                         left_inv := fun p => DFunLike.congr_fun hi p,
                         right_inv := fun x => DFunLike.congr_fun hf.1 x }, rfl⟩
