import OMAStatements.S_mo_487379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487379.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. HN degree sum, instability, and widening gap
    intro d₁ d₂ k h12 hk
    exact ⟨by ring, by omega, by omega⟩
  · -- 2. Diagonal endomorphism algebra of L_1 ⊕ L_2 has dim 2
    intro K _ D
    let e : D ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun M j ↦ M.1 j j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨Matrix.diagonal f,
          ⟨Matrix.diagonal_apply_ne f (by decide), Matrix.diagonal_apply_ne f (by decide)⟩⟩
        left_inv := fun ⟨M, h01, h10⟩ ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10]
        right_inv := fun f ↦ by funext j; simp [Matrix.diagonal] }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · -- 3. Non-split extension with Hom(L1,L2)=Hom(L2,L1)=0 has End(V) = K*id
    intro K V L1 L2 _ _ _ _ _ _ _ i p hi hp hex hnsplit h12 h21 φ a d hφ1 hφ2
    set ψ : V →ₗ[K] V := φ - a • LinearMap.id
    have hψ_i : ∀ x : L1, ψ (i x) = 0 := fun x ↦ by
      simp [ψ, hφ1 x]
    have hψ_p : ∀ v : V, p (ψ v) = (d - a) • p v := fun v ↦ by
      simp [ψ, map_sub, map_smul, hφ2 v, sub_smul]
    have hd_eq : a = d := by
      by_contra hne
      have hda : d - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      let f : L2 →ₗ[K] V :=
        { toFun := fun y ↦ (d - a)⁻¹ • ψ (Classical.choose (hp y))
          map_add' := fun y₁ y₂ ↦ by
            have hdiff : p (Classical.choose (hp (y₁ + y₂)) -
                (Classical.choose (hp y₁) + Classical.choose (hp y₂))) = 0 := by
              rw [map_sub, map_add, Classical.choose_spec (hp (y₁ + y₂)),
                Classical.choose_spec (hp y₁), Classical.choose_spec (hp y₂), sub_self]
            obtain ⟨x, hx⟩ := (hex _).mp hdiff
            have h0 : ψ (Classical.choose (hp (y₁ + y₂))) =
                ψ (Classical.choose (hp y₁)) + ψ (Classical.choose (hp y₂)) := by
              have : ψ (Classical.choose (hp (y₁ + y₂)) -
                  (Classical.choose (hp y₁) + Classical.choose (hp y₂))) = 0 := by
                rw [← hx, hψ_i x]
              rw [map_sub, map_add, sub_eq_zero] at this
              exact this
            rw [h0, smul_add]
          map_smul' := fun c y ↦ by
            have hdiff : p (Classical.choose (hp (c • y)) - c • Classical.choose (hp y)) = 0 := by
              rw [map_sub, map_smul, Classical.choose_spec (hp (c • y)),
                Classical.choose_spec (hp y), sub_self]
            obtain ⟨x, hx⟩ := (hex _).mp hdiff
            have h0 : ψ (Classical.choose (hp (c • y))) = c • ψ (Classical.choose (hp y)) := by
              have : ψ (Classical.choose (hp (c • y)) - c • Classical.choose (hp y)) = 0 := by
                rw [← hx, hψ_i x]
              rw [map_sub, map_smul, sub_eq_zero] at this
              exact this
            exact (show (d - a)⁻¹ • ψ (Classical.choose (hp (c • y))) =
                c • ((d - a)⁻¹ • ψ (Classical.choose (hp y))) by
              rw [h0, smul_comm]) }
      apply hnsplit
      refine ⟨f, ?_⟩
      ext y
      change p ((d - a)⁻¹ • ψ (Classical.choose (hp y))) = y
      rw [map_smul, hψ_p, Classical.choose_spec (hp y), smul_smul, inv_mul_cancel₀ hda, one_smul]
    have hψ_ker : ∀ v : V, p (ψ v) = 0 := fun v ↦ by
      rw [hψ_p v, hd_eq, sub_self, zero_smul]
    have hη_fn : ∀ v : V, ∃ x : L1, i x = ψ v := fun v ↦ (hex (ψ v)).mp (hψ_ker v)
    let η : L2 →ₗ[K] L1 :=
      { toFun := fun y ↦ Classical.choose (hη_fn (Classical.choose (hp y)))
        map_add' := fun y₁ y₂ ↦ by
          apply hi
          rw [map_add, Classical.choose_spec (hη_fn _), Classical.choose_spec (hη_fn _),
            Classical.choose_spec (hη_fn _)]
          have hdiff : p (Classical.choose (hp (y₁ + y₂)) -
              (Classical.choose (hp y₁) + Classical.choose (hp y₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hp (y₁ + y₂)),
              Classical.choose_spec (hp y₁), Classical.choose_spec (hp y₂), sub_self]
          obtain ⟨x, hx⟩ := (hex _).mp hdiff
          have : ψ (Classical.choose (hp (y₁ + y₂)) -
              (Classical.choose (hp y₁) + Classical.choose (hp y₂))) = 0 := by
            rw [← hx, hψ_i x]
          rw [map_sub, map_add, sub_eq_zero] at this
          exact this
        map_smul' := fun c y ↦ by
          apply hi
          rw [map_smul, Classical.choose_spec (hη_fn _), Classical.choose_spec (hη_fn _)]
          have hdiff : p (Classical.choose (hp (c • y)) - c • Classical.choose (hp y)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hp (c • y)),
              Classical.choose_spec (hp y), sub_self]
          obtain ⟨x, hx⟩ := (hex _).mp hdiff
          have : ψ (Classical.choose (hp (c • y)) - c • Classical.choose (hp y)) = 0 := by
            rw [← hx, hψ_i x]
          rw [map_sub, map_smul, sub_eq_zero] at this
          exact this }
    have hη0 : η = 0 := h21 η
    ext v
    have hpv : p (Classical.choose (hp (p v)) - v) = 0 := by
      rw [map_sub, Classical.choose_spec (hp (p v)), sub_self]
    obtain ⟨x, hx⟩ := (hex _).mp hpv
    have hψv : ψ v = ψ (Classical.choose (hp (p v))) := by
      have : ψ (Classical.choose (hp (p v)) - v) = 0 := by rw [← hx, hψ_i x]
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    have h0 : ψ v = 0 := by
      rw [hψv, ← Classical.choose_spec (hη_fn (Classical.choose (hp (p v))))]
      change i (η (p v)) = 0
      rw [hη0]; simp
    exact sub_eq_zero.mp h0
  · -- 4. RR lower bound h^1(L1' ⊗ L2'∨) >= g - 4 >= 1 for g >= 5
    intro g hg χ
    exact ⟨by simp [χ]; omega, by simp [χ]; omega⟩
