import OMAStatements.S_mo_134578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  intro k _ G _ _ M _ _ ρ R
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN : ∀ m, N m = ∑ g : G, ρ g m := fun m => by simp [N, LinearMap.sum_apply]
  have hNinv : ∀ m, N m ∈ ρ.invariants := by
    intro m g
    rw [hN, map_sum]
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
  have hRN : R ≤ LinearMap.ker N := by
    apply Submodule.span_le.mpr
    rintro x ⟨g, m, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hN]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
  let N' : M →ₗ[k] ρ.invariants := LinearMap.codRestrict _ N hNinv
  have hRN' : R ≤ LinearMap.ker N' := by
    rw [LinearMap.ker_codRestrict]; exact hRN
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := R.liftQ N' hRN'
  refine ⟨N, D, hN, hRN, fun m => rfl, ?_⟩
  let φ : LinearMap.ker N →ₗ[k] LinearMap.ker D :=
    LinearMap.codRestrict _ (R.mkQ ∘ₗ (LinearMap.ker N).subtype) (fun m => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
      apply Subtype.ext
      simp only [D, Submodule.mkQ_apply, Submodule.liftQ_apply, ZeroMemClass.coe_zero]
      exact m.2)
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := R.mkQ_surjective y
    have hm : m ∈ LinearMap.ker N := by
      rw [LinearMap.mem_ker] at hy ⊢
      have := congrArg Subtype.val hy
      simpa [D, N'] using this
    exact ⟨⟨m, hm⟩, rfl⟩
  have hker : LinearMap.ker φ = R.comap (LinearMap.ker N).subtype := by
    ext m
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h
      have := congrArg Subtype.val h
      simpa [φ, Submodule.Quotient.mk_eq_zero] using this
    · intro h
      apply Subtype.ext
      simpa [φ, Submodule.Quotient.mk_eq_zero] using h
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩
