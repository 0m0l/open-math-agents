import OMAStatements.S_mo_405605

open OMA.S_mo_405605

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_405605.main := by
  intro p _ G hG R
  refine ⟨fun _ x n => ?_, fun hp => ?_⟩
  · have hnil : IsNilpotent ((p : ℕ) : (CommRingCat.of (R ⧸ Ideal.span {(p : R)} ^ n))) := by
      refine ⟨n, ?_⟩
      change ((p : ℕ) : R ⧸ Ideal.span {(p : R)} ^ n) ^ n = 0
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)} ^ n)), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
    obtain ⟨L, -, hkill, hcov⟩ := hG _ hnil
    obtain ⟨k, hk⟩ := hcov (reduction p G R n x)
    rw [Filter.eventually_atTop]
    refine ⟨k, fun m hm => ?_⟩
    have h1 : reduction p G R n (p ^ m • x) = p ^ m • reduction p G R n x := map_nsmul _ _ _
    rw [h1, show m = (m - k) + k by omega, pow_add, mul_smul, hkill k _ hk, smul_zero]
  · obtain ⟨L, -, hkill, hcov⟩ := hG R hp
    have hmem : ∀ y : cover p (G.obj R), ∀ n, p • y.1 (n + 1) = y.1 n := fun y => y.2
    have hunit : IsUnit (algebraMap ℤ (Module.End ℤ (cover p (G.obj R))) (p : ℤ)) := by
      rw [Module.End.isUnit_iff]
      constructor
      · intro y z h
        rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h
        apply Subtype.ext
        funext n
        have h2 := congrArg (fun w : cover p (G.obj R) => w.1 (n + 1)) h
        simp only [SetLike.val_smul, Pi.smul_apply, natCast_zsmul] at h2
        rw [← hmem y n, ← hmem z n]
        exact h2
      · intro y
        refine ⟨⟨fun n => y.1 (n + 1), fun n => hmem y (n + 1)⟩, ?_⟩
        rw [Module.algebraMap_end_apply]
        apply Subtype.ext
        funext n
        simp only [SetLike.val_smul, Pi.smul_apply, natCast_zsmul]
        exact hmem y n
    constructor
    · rintro ⟨s, k, rfl⟩
      rw [map_pow]
      exact hunit.pow k
    · intro y
      obtain ⟨k, hk⟩ := hcov (y.1 0)
      refine ⟨⟨⟨(p : ℤ) ^ k • y, ?_⟩, ⟨(p : ℤ) ^ k, k, rfl⟩⟩, rfl⟩
      rw [tate, LinearMap.mem_ker]
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.coe_proj, Function.eval, SetLike.val_smul, Pi.smul_apply]
      rw [← Int.natCast_pow, natCast_zsmul]
      exact hkill k _ hk
    · intro x1 x2 h
      exact ⟨1, by rw [Subtype.ext h]⟩
