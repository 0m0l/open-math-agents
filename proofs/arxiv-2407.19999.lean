import OMAStatements.S_arxiv_2407_19999

open OMA.S_arxiv_2407_19999 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, hab⟩
    refine ⟨⟨n, a ∘ₗ LinearMap.inl R M N, LinearMap.fst R M N ∘ₗ b, fun x => ?_⟩,
      ⟨n, a ∘ₗ LinearMap.inr R M N, LinearMap.snd R M N ∘ₗ b, fun y => ?_⟩⟩
    · simp [hab]
    · simp [hab]
  · rintro ⟨⟨n, a, b, hab⟩, ⟨m, c, d, hcd⟩⟩
    let e : ((Fin n → R) × (Fin m → R)) ≃ₗ[R] (Fin (n + m) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    refine ⟨n + m, e.toLinearMap ∘ₗ LinearMap.prodMap a c,
      LinearMap.prodMap b d ∘ₗ e.symm.toLinearMap, fun x => ?_⟩
    simp [hab, hcd]
    rfl
