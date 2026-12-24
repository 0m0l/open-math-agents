import OMAStatements.S_mo_354488
/-- Since push∘pull = 2 and 2 is invertible, w ↦ (pull w).1 mod D is a surjection W → V/D with kernel exactly E; it is Galois-equivariant, so W/E ≅ V/D (dimension 2, hence dim E = 20) and the weight-three structure transfers. -/
theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hV hW hD hpp hpp' hE1 hE2 hab ht hs hwt
  have two : (2 : K) ≠ 0 := two_ne_zero
  let φ : W →ₗ[K] V ⧸ D := D.mkQ ∘ₗ LinearMap.fst K V U ∘ₗ pull
  have hφ : ∀ w, φ w = D.mkQ (pull w).1 := fun w => rfl
  have φs : Function.Surjective φ := by
    intro y
    obtain ⟨v, rfl⟩ := D.mkQ_surjective y
    refine ⟨(2 : K)⁻¹ • push (v, 0), ?_⟩
    rw [hφ, map_smul, hpp', smul_smul, inv_mul_cancel₀ two, one_smul]
  have hker : E = LinearMap.ker φ := by
    ext w
    rw [LinearMap.mem_ker, hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · exact hE1 w
    · intro h
      have h2 := hE2 (pull w) h
      rw [hpp] at h2
      have := E.smul_mem (2 : K)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ two, one_smul] at this
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) :=
    (Submodule.quotEquivOfEq E (LinearMap.ker φ) hker).trans (φ.quotKerEquivOfSurjective φs)
  have hi : ∀ w, i (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hequiv : ∀ g x, i (s g x) = t g (i x) := by
    intro g x
    obtain ⟨w, rfl⟩ := E.mkQ_surjective x
    rw [hs, hi, hi, hab, ht]
  have hVD : Module.finrank K (V ⧸ D) = 2 := by
    have := Submodule.finrank_quotient_add_finrank D
    omega
  have hWE : Module.finrank K (W ⧸ E) = 2 := by
    rw [i.finrank_eq, hVD]
  have hE : Module.finrank K E = 20 := by
    have := Submodule.finrank_quotient_add_finrank E
    omega
  refine ⟨hE, hVD, ⟨i, hi, hequiv⟩, ?_⟩
  obtain ⟨N, f, ρ, hN, hf, hat, e, he⟩ := hwt hE
  refine ⟨N, f, ρ, hN, hf, hat, e.trans i, fun g x => ?_⟩
  simp only [LinearEquiv.trans_apply, he, hequiv]
