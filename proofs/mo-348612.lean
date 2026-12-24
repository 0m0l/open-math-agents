import OMAStatements.S_mo_348612
import Mathlib

open OMA.S_mo_348612 in
theorem OMA.S_mo_348612.perms : ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = σ ∨ g = σ * σ ∨
    g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨ g = Equiv.swap 2 0 := by decide

open OMA.S_mo_348612 in
theorem OMA.S_mo_348612.comm_iff (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    e σ * f = f * e σ ↔ ∀ g, f.coeff (σ⁻¹ * g) = f.coeff (g * σ⁻¹) := by
  constructor
  · intro h g
    have := congrArg (fun F => F.coeff g) h
    simpa [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply] using this
  · intro h
    ext g
    simpa [e, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply] using h g

open OMA.S_mo_348612 in
theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨fun f => ?_, ?_⟩
  · rw [OMA.S_mo_348612.comm_iff]
    constructor
    · intro h
      have h' : ∀ x, f.coeff x = f.coeff (σ * x * σ⁻¹) := fun x => by
        have := h (σ * x); simpa [mul_assoc] using this
      have s1 := h' (Equiv.swap 0 1)
      have s2 := h' (Equiv.swap 1 2)
      have s3 := h' (Equiv.swap 2 0)
      have q1 : σ * Equiv.swap 0 1 * σ⁻¹ = Equiv.swap 1 2 := by decide
      have q2 : σ * Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 2 0 := by decide
      have q3 : σ * Equiv.swap 2 0 * σ⁻¹ = Equiv.swap 0 1 := by decide
      rw [q1] at s1; rw [q2] at s2; rw [q3] at s3
      have hmem : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) + f.coeff (Equiv.swap 0 1) • t := by
        ext g
        rcases OMA.S_mo_348612.perms g with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp +decide [t, e, Finsupp.single_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul_apply, s1.symm, s3]
      rw [hmem]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
    · intro hf
      have hsub : Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ≤
          LinearMap.ker (LinearMap.mulLeft ℂ (e σ) - LinearMap.mulRight ℂ (e σ)) := by
        rw [Submodule.span_le]
        intro x hx
        have hx' : x = e 1 ∨ x = e σ ∨ x = e (σ * σ) ∨ x = t := by simpa using hx
        have hc : e σ * x = x * e σ := by
          rw [OMA.S_mo_348612.comm_iff]
          intro g
          rcases hx' with rfl | rfl | rfl | rfl <;>
          rcases OMA.S_mo_348612.perms g with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp +decide [e, t, Finsupp.single_apply]
        simpa [LinearMap.mem_ker, sub_eq_zero] using hc
      have := hsub hf
      have hh : e σ * f = f * e σ := by simpa [LinearMap.mem_ker, sub_eq_zero] using this
      rw [OMA.S_mo_348612.comm_iff] at hh
      exact hh
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have k1 := congrArg (fun F => F.coeff 1) hc
    have k2 := congrArg (fun F => F.coeff σ) hc
    have k3 := congrArg (fun F => F.coeff (σ * σ)) hc
    have k4 := congrArg (fun F => F.coeff (Equiv.swap 0 1)) hc
    simp +decide [Fin.sum_univ_four, e, t, Finsupp.single_apply] at k1 k2 k3 k4
    intro i
    fin_cases i <;> simpa using ‹_›
