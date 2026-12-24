import OMAStatements.S_mo_354110

open OMA.S_mo_354110

private noncomputable def scaleHom {A : Type} [Ring A] [Algebra ℚ A]
    (𝒜 : ℤ → Submodule ℚ A) [DirectSum.Decomposition 𝒜] (c : ℚ) : A →ₗ[ℚ] A :=
  (DirectSum.toModule ℚ ℤ A (fun n => (c ^ n) • (𝒜 n).subtype)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private lemma scaleHom_apply_mem {A : Type} [Ring A] [Algebra ℚ A]
    (𝒜 : ℤ → Submodule ℚ A) [DirectSum.Decomposition 𝒜] (c : ℚ) (n : ℤ) {x : A}
    (hx : x ∈ 𝒜 n) :
    scaleHom 𝒜 c x = (c ^ n) • x := by
  simp only [scaleHom, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hx]
  erw [DirectSum.toModule_lof]
  rfl

private lemma linearMap_eq_of_eq_on_graded {A : Type} [Ring A] [Algebra ℚ A]
    (𝒜 : ℤ → Submodule ℚ A) [DirectSum.Decomposition 𝒜]
    {f g : A →ₗ[ℚ] A} (h : ∀ n x, x ∈ 𝒜 n → f x = g x) : f = g := by
  ext x
  open Classical in
  have hx := DirectSum.sum_support_decompose 𝒜 x
  rw [← hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact h n _ (DirectSum.decompose 𝒜 x n).2

theorem OMA.solution : type_of% @OMA.S_mo_354110.main := by
  intro A _ _ 𝒜 _ d hd hne
  rcases hd with ⟨hdeg, hsq, hleib⟩
  have hmem : ∀ c : ℚ, c ≠ 0 →
      c • d ∈ { d' : A →ₗ[ℚ] A | IsDifferential 𝒜 d' ∧ IsChainHomotopyEquiv 𝒜 d d' } := by
    intro c hc
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro n x hx
      exact (𝒜 (n + 1)).smul_mem c (hdeg n x hx)
    · intro x
      simp [LinearMap.smul_apply, map_smul, hsq x]
    · intro n x y hx
      simp only [LinearMap.smul_apply, hleib n x y hx, smul_add, smul_mul_assoc,
        mul_smul_comm, smul_comm c ((-1 : ℚ) ^ n)]
    · refine ⟨scaleHom 𝒜 c, scaleHom 𝒜 c⁻¹, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro n x hx
        rw [scaleHom_apply_mem 𝒜 c n hx]
        exact (𝒜 n).smul_mem (c ^ n) hx
      · intro n x hx
        rw [scaleHom_apply_mem 𝒜 c⁻¹ n hx]
        exact (𝒜 n).smul_mem (c⁻¹ ^ n) hx
      · intro n x _
        exact (𝒜 (n - 1)).zero_mem
      · intro n x _
        exact (𝒜 (n - 1)).zero_mem
      · have heq : (scaleHom 𝒜 c).comp d = (c • d).comp (scaleHom 𝒜 c) := by
          apply linearMap_eq_of_eq_on_graded 𝒜
          intro n x hx
          simp only [LinearMap.comp_apply, LinearMap.smul_apply]
          rw [scaleHom_apply_mem 𝒜 c (n + 1) (hdeg n x hx), scaleHom_apply_mem 𝒜 c n hx,
            map_smul, zpow_add_one₀ hc, mul_comm, mul_smul]
        intro x
        exact LinearMap.congr_fun heq x
      · have heq : (scaleHom 𝒜 c⁻¹).comp (c • d) = d.comp (scaleHom 𝒜 c⁻¹) := by
          apply linearMap_eq_of_eq_on_graded 𝒜
          intro n x hx
          simp only [LinearMap.comp_apply, LinearMap.smul_apply]
          rw [map_smul, scaleHom_apply_mem 𝒜 c⁻¹ (n + 1) (hdeg n x hx),
            scaleHom_apply_mem 𝒜 c⁻¹ n hx, map_smul, zpow_add_one₀ (inv_ne_zero hc),
            smul_smul]
          congr 1
          field_simp
        intro x
        exact LinearMap.congr_fun heq x
      · have heq : (scaleHom 𝒜 c⁻¹).comp (scaleHom 𝒜 c) = LinearMap.id := by
          apply linearMap_eq_of_eq_on_graded 𝒜
          intro n x hx
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          rw [scaleHom_apply_mem 𝒜 c n hx, map_smul, scaleHom_apply_mem 𝒜 c⁻¹ n hx,
            smul_smul, ← mul_zpow, mul_inv_cancel₀ hc, one_zpow, one_smul]
        intro x
        have hx : scaleHom 𝒜 c⁻¹ (scaleHom 𝒜 c x) = x := LinearMap.congr_fun heq x
        simp [hx]
      · have heq : (scaleHom 𝒜 c).comp (scaleHom 𝒜 c⁻¹) = LinearMap.id := by
          apply linearMap_eq_of_eq_on_graded 𝒜
          intro n x hx
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          rw [scaleHom_apply_mem 𝒜 c⁻¹ n hx, map_smul, scaleHom_apply_mem 𝒜 c n hx,
            smul_smul, ← mul_zpow, inv_mul_cancel₀ hc, one_zpow, one_smul]
        intro x
        have hx : scaleHom 𝒜 c (scaleHom 𝒜 c⁻¹ x) = x := LinearMap.congr_fun heq x
        simp [hx]
  have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℚ) • d)) := by
    intro m n hmn
    dsimp only at hmn
    have hsub : (((m + 1 : ℚ) - (n + 1 : ℚ)) • d) = 0 := by
      ext x
      have hx := LinearMap.congr_fun hmn x
      simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hx ⊢
      rw [sub_smul, hx, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hd0
    · have : (m : ℚ) = (n : ℚ) := by linarith
      exact Nat.cast_injective this
    · exact absurd hd0 hne
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  exact hmem (n + 1 : ℚ) (by positivity)
