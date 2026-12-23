import OMAStatements.S_mo_139686
import Mathlib.RingTheory.Ideal.Quotient.Operations

theorem OMA.solution : type_of% @OMA.S_mo_139686.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ F hF I
    have hI2 : I ^ 2 = Ideal.span {F ^ 2} := by
      dsimp only [I]
      rw [sq, Ideal.span_singleton_mul_span_singleton, ← sq]
    constructor
    · intro a ha x
      induction x using Submodule.Quotient.induction_on with
      | _ y =>
        change Submodule.Quotient.mk (a • y) = 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          Submodule.coe_smul, smul_eq_mul, sq]
        exact Ideal.mul_mem_mul ha y.2
    · let φ : R →ₗ[R] (I ⧸ Submodule.comap I.subtype (I ^ 2)) :=
        { toFun := fun r =>
            Submodule.Quotient.mk ⟨r * F, Ideal.mem_span_singleton.mpr ⟨r, mul_comm r F⟩⟩
          map_add' := fun r₁ r₂ => by
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_add]
            congr 1
            ext
            exact add_mul r₁ r₂ F
          map_smul' := fun r₁ r₂ => by
            change Submodule.Quotient.mk _ = r₁ • Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_smul]
            congr 1
            ext
            exact mul_assoc r₁ r₂ F }
      have hker : LinearMap.ker φ = I := by
        ext r
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk _ = 0 ↔ r ∈ I
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          hI2]
        dsimp only [I]
        rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q, ?_⟩
          apply mul_right_cancel₀ hF
          calc r * F = F ^ 2 * q := hq
            _ = (F * q) * F := by rw [sq]; ring
        · rintro ⟨q, rfl⟩
          exact ⟨q, by rw [sq]; ring⟩
      have hsurj : Function.Surjective φ := by
        intro x
        induction x using Submodule.Quotient.induction_on with
        | _ y =>
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp y.2
          refine ⟨r, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
          congr 1
          ext
          exact (mul_comm F r).symm.trans hr.symm
      let ψ : (R ⧸ I) →ₗ[R] (I ⧸ Submodule.comap I.subtype (I ^ 2)) :=
        Submodule.liftQ I φ (le_of_eq hker.symm)
      have hψ_inj : Function.Injective ψ := by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker]
        exact Submodule.mkQ_map_self I
      have hψ_surj : Function.Surjective ψ := by
        intro x
        obtain ⟨r, rfl⟩ := hsurj x
        exact ⟨Submodule.Quotient.mk r, rfl⟩
      exact ⟨LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩
  · intro R _ _ f F_i F_j u g_i g_j k hFj hFi h1 h2
    have hFjk : F_j ^ k ≠ 0 := pow_ne_zero k hFj
    apply mul_left_cancel₀ hFjk
    calc F_j ^ k * g_j = f := h2.symm
      _ = F_i ^ k * g_i := h1
      _ = (u * F_j) ^ k * g_i := by rw [hFi]
      _ = F_j ^ k * (u ^ k * g_i) := by rw [mul_pow]; ring
  · intro k c hk hpos
    have : 0 < (k : ℤ) := by omega
    by_contra h
    push Not at h
    have : 0 ≤ (k : ℤ) * c := mul_nonneg (le_of_lt this) h
    rw [neg_mul] at hpos
    omega
