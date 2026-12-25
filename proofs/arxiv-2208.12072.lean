import OMAStatements.S_arxiv_2208_12072

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12072.main := by
  intro K L V _ _ _ _ _ _ _ _ _ _ _ σ hσ B herm sep
  obtain ⟨t, ht⟩ : ∃ t : L, σ t + t ≠ 0 := by
    by_contra! h
    apply hσ
    ext z
    have h1 := h 1
    rw [map_one] at h1
    change σ z = z
    exact add_right_cancel ((h z).trans (show z + z = 0 by
      simpa [add_mul] using congrArg (fun a : L => a * z) h1).symm)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K ht
  have sm (a : K) (x y : V) : B (a • x) y = a • B x y := by
    rw [← IsScalarTower.algebraMap_smul L a x, map_smul, LinearMap.smul_apply,
      IsScalarTower.algebraMap_smul]
  let C : LinearMap.BilinMap K V K := LinearMap.mk₂ K (fun x y => f (B x y))
    (by intros; rw [map_add, LinearMap.add_apply, map_add])
    (by intros; rw [sm, map_smul])
    (by intros; rw [map_add, map_add])
    (by
      intro a x y
      rw [← herm (a • y) x, sm, map_smul, herm, map_smul])
  have hs : C.toQuadraticMap.polarBilin.SeparatingLeft := by
    rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
    intro x hx
    apply sep x
    intro y
    by_contra h
    have hy : B y x ≠ 0 := by rw [← herm]; exact (map_ne_zero_iff σ σ.injective).mpr h
    let w := (t / B y x) • y
    have hw : B w x = t := by
      unfold w
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy]
    have hp := hx w
    change f (B x w) + f (B w x) = 0 at hp
    rw [← herm w x, hw, ← map_add] at hp
    exact hf hp
  refine ⟨C.toQuadraticMap, hs, ?_, ?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact hs x fun y => LinearMap.congr_fun hx.2 y
  · intro g hg hd
    refine ⟨fun x => congrArg f (hg x x), ?_⟩
    rw [LinearMap.det_restrictScalars, hd, map_one]
