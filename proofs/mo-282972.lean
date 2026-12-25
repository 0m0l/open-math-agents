import OMAStatements.S_mo_282972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ p F V hFV hVF n
    induction n with
    | zero => simp
    | succ k ih =>
      constructor
      · calc F ^ (k + 1) * V ^ (k + 1)
            = F ^ k * (F * V) * V ^ k := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
          _ = F ^ k * (p • 1) * V ^ k := by rw [hFV]
          _ = p • (F ^ k * V ^ k) := by rw [mul_smul_comm, smul_mul_assoc, mul_one]
          _ = p • ((p ^ k) • 1) := by rw [ih.1]
          _ = (p ^ (k + 1)) • 1 := by rw [smul_smul, pow_succ']
      · calc V ^ (k + 1) * F ^ (k + 1)
            = V ^ k * (V * F) * F ^ k := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
          _ = V ^ k * (p • 1) * F ^ k := by rw [hVF]
          _ = p • (V ^ k * F ^ k) := by rw [mul_smul_comm, smul_mul_assoc, mul_one]
          _ = p • ((p ^ k) • 1) := by rw [ih.2]
          _ = (p ^ (k + 1)) • 1 := by rw [smul_smul, pow_succ']
  · intro R M _ _ _ p F V hFV hVF htf
    have hF_inj : Function.Injective F := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply htf
      have h := congrArg V hxy
      have h1 : V (F x) = p • x := congrArg (fun f : Module.End R M ↦ f x) hVF
      have h2 : V (F y) = p • y := congrArg (fun f : Module.End R M ↦ f y) hVF
      rw [h1, h2] at h
      rw [smul_sub, h, sub_self]
    have hV_inj : Function.Injective V := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply htf
      have h := congrArg F hxy
      have h1 : F (V x) = p • x := congrArg (fun f : Module.End R M ↦ f x) hFV
      have h2 : F (V y) = p • y := congrArg (fun f : Module.End R M ↦ f y) hFV
      rw [h1, h2] at h
      rw [smul_sub, h, sub_self]
    refine ⟨hF_inj, hV_inj, fun x ↦ ⟨⟨V x, ?_⟩, ⟨F x, ?_⟩⟩⟩
    · exact congrArg (fun f : Module.End R M ↦ f x) hFV
    · exact congrArg (fun f : Module.End R M ↦ f x) hVF
  · intro R M _ _ _ p F V hFV hVF
    dsimp only
    intro x
    have h1 : F (V x) = p • x := congrArg (fun f : Module.End R M ↦ f x) hFV
    have h2 : V (F x) = p • x := congrArg (fun f : Module.End R M ↦ f x) hVF
    have hmem : p • x ∈ LinearMap.range (p • (LinearMap.id : M →ₗ[R] M)) := ⟨x, rfl⟩
    rw [h1, h2]
    exact ⟨(Submodule.Quotient.mk_eq_zero _).mpr hmem, (Submodule.Quotient.mk_eq_zero _).mpr hmem⟩
