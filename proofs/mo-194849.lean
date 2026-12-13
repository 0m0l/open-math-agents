import OMAStatements.S_mo_194849
import Mathlib

namespace OMA.P_mo_194849

open OMA.S_mo_194849

private lemma mem_invariants_iff (v : V) :
    v ∈ invariants rho ↔ v 1 = 0 ∧ v 2 = 0 := by
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h
    have h1 := congrFun (h (Multiplicative.ofAdd (1, 0))) 0
    have h2 := congrFun (h (Multiplicative.ofAdd (0, 1))) 0
    simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, rhoFun, toAdd_ofAdd,
      Matrix.cons_val_zero, one_mul, zero_mul, add_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv1, hv2⟩ g
    ext i
    fin_cases i <;> simp [rho, rhoFun, hv1, hv2]

private lemma mem_dualInvariants_iff (φ : Module.Dual ℝ V) :
    φ ∈ dualInvariants rho ↔ φ (Pi.single 0 1) = 0 := by
  simp only [dualInvariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, dualMap, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h
    have h1 := congrArg (fun f : Module.Dual ℝ V => f (Pi.single 1 1))
      (h (Multiplicative.ofAdd (-1, 0)))
    have hv : rho (Multiplicative.ofAdd (-1, 0))⁻¹ (Pi.single 1 1) =
        Pi.single 0 (1 : ℝ) + Pi.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [rho, rhoFun, Pi.single_apply]
    rw [LinearMap.comp_apply, hv, map_add] at h1
    linarith
  · intro h0 g
    refine LinearMap.ext fun v => ?_
    have hv : rho g⁻¹ v = ((Multiplicative.toAdd g⁻¹).1 * v 1) • Pi.single 0 1 +
        ((Multiplicative.toAdd g⁻¹).2 * v 2) • Pi.single 0 1 + v := by
      ext i
      fin_cases i <;> simp [rho, rhoFun, Pi.single_apply] <;> ring
    rw [LinearMap.comp_apply, hv, map_add, map_add, map_smul, map_smul, h0, smul_zero,
      smul_zero, zero_add, zero_add]

private noncomputable def invEquiv : invariants rho ≃ₗ[ℝ] ℝ where
  toFun v := v.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨![r, 0, 0], (mem_invariants_iff _).2 ⟨rfl, rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    have hv := (mem_invariants_iff v.1).1 v.2
    ext i
    fin_cases i
    · rfl
    · exact hv.1.symm
    · exact hv.2.symm
  right_inv _ := rfl

private noncomputable def dualInvEquiv : dualInvariants rho ≃ₗ[ℝ] ℝ × ℝ where
  toFun φ := (φ.1 (Pi.single 1 1), φ.1 (Pi.single 2 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨p.1 • LinearMap.proj 1 + p.2 • LinearMap.proj 2, by
      rw [mem_dualInvariants_iff]
      simp [Pi.single_apply]⟩
  left_inv φ := by
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    have h0 := (mem_dualInvariants_iff φ.1).1 φ.2
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp [Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      map_add, map_smul, h0, mul_zero, zero_add]
    ring
  right_inv p := by
    ext <;> simp [Pi.single_apply]

end OMA.P_mo_194849

theorem OMA.solution : type_of% @OMA.S_mo_194849.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    ext v i
    fin_cases i <;> simp [OMA.S_mo_194849.rho, OMA.S_mo_194849.rhoFun] <;> ring
  · ext v i
    fin_cases i <;> simp [OMA.S_mo_194849.rho, OMA.S_mo_194849.rhoFun]
  · rw [OMA.P_mo_194849.invEquiv.finrank_eq, OMA.P_mo_194849.dualInvEquiv.finrank_eq]
    simp
