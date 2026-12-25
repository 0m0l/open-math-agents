import OMAStatements.S_mo_330494
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.NatInt

open OMA.S_mo_330494
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  classical
  intro Γ _ _ V _ _ ρ Δ hcomm
  have havg (v : V) :
      groupAverage ρ v = (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, ρ g v := by
    rw [groupAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  have hmem (v : V) : groupAverage ρ v ∈ invariantSubspace ρ := by
    change ∀ g : Γ, ρ g (groupAverage ρ v) = groupAverage ρ v
    intro g
    rw [havg, map_smul, map_sum]
    congr 1
    calc
      (∑ x : Γ, ρ g (ρ x v)) = ∑ x : Γ, ρ (g * x) v := by
        simp only [map_mul, Module.End.mul_apply]
      _ = ∑ x : Γ, ρ x v := Equiv.sum_comp (Equiv.mulLeft g) (fun x => ρ x v)
  have hfix (v : V) (hv : v ∈ invariantSubspace ρ) : groupAverage ρ v = v := by
    change ∀ g : Γ, ρ g v = v at hv
    have hcard : (Fintype.card Γ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [havg]
    simp_rw [hv]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ hcard v
  have hcommAvg (v : V) : Δ (groupAverage ρ v) = groupAverage ρ (Δ v) := by
    rw [havg, havg, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    exact congrArg (fun f : V →ₗ[ℝ] V => f v) (hcomm g)
  refine ⟨hmem, hfix, hcommAvg, ?_, ?_⟩
  · intro lam
    constructor
    · rintro ⟨h, hh, hn, he⟩
      exact ⟨h, he, by rwa [hfix h hh]⟩
    · rintro ⟨h, he, hn⟩
      refine ⟨groupAverage ρ h, hmem h, hn, ?_⟩
      calc
        Δ (groupAverage ρ h) + lam • groupAverage ρ h =
            groupAverage ρ (Δ h + lam • h) := by
              rw [hcommAvg, map_add, map_smul]
        _ = 0 := by rw [he, map_zero]
  · rintro hall lam ⟨h, _, hn, he⟩
    exact hall lam ⟨h, hn, he⟩
