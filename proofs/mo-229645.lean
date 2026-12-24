import OMAStatements.S_mo_229645

theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  intro S _ _ B H E hanti hadj
  have skew (φ ψ : S) : B (H (E φ)) ψ = -B φ (H (E ψ)) := by
    have ha : H (E ψ) = -E (H ψ) := LinearMap.congr_fun hanti ψ
    rw [ha, map_neg, neg_neg]
    rcases hadj with ⟨hH, hE⟩ | ⟨hH, hE⟩
    · rw [hH, hE]
    · rw [hH, hE, neg_neg]
  constructor
  · intro φ ψ
    rw [skew, neg_add_cancel]
  · intro D Dbar d hD hd φ ψ
    rw [hd, hD φ, hD ψ, map_sub, LinearMap.sub_apply, B.map_smulₛₗ,
      LinearMap.smul_apply, map_sub, map_smul, skew]
    simp only [map_div₀, map_one, map_ofNat, smul_eq_mul]
    ring
