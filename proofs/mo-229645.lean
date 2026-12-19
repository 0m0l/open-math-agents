import OMAStatements.S_mo_229645

open OMA.S_mo_229645

theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  intro S _ _ B H E hanti hadj
  have hEH (x : S) : E (H x) = -H (E x) := by
    have hx := DFunLike.congr_fun hanti x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hx
    rw [hx, neg_neg]
  have hskew (x y : S) : B (H (E x)) y = -B x (H (E y)) := by
    rcases hadj with ⟨hH, hE⟩ | ⟨hH, hE⟩
    · rw [hH, hE, hEH, map_neg]
    · rw [hH, hE, neg_neg, hEH, map_neg]
  refine ⟨fun x y => ?_, ?_⟩
  · rw [hskew, neg_add_cancel]
  · intro D Dbar d hD hd x y
    have hhalf : (starRingEnd ℂ) (1 / 2) = (1 / 2 : ℂ) := by
      rw [map_div₀, map_one, Complex.conj_ofNat]
    rw [hd, hD x, hD y]
    simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ,
      LinearMap.smul_apply, RingHom.id_apply, hhalf, smul_eq_mul]
    rw [hskew]
    ring
