import OMAStatements.S_mo_145621
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Credit: @bigdegenenergy.

The linear case is a rigidity statement: even a linear map taking the unit quadric
into itself must preserve the form. The open step is confined to biholomorphisms
that are not induced by any complex-linear map.
-/

namespace OMA.R_mo_145621_R2

open OMA.S_mo_145621 (Space Quadric quadratic IsBiholomorphic Extends)
open scoped BigOperators

/-- Linear maps carrying the unit quadric into itself preserve the form everywhere. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : Space n →ₗ[ℂ] Space n,
    (∀ x : Quadric n, quadratic (A x.val) = 1) →
    ∀ z : Space n, quadratic (A z) = quadratic z

/-- The extension problem for biholomorphisms not induced by ambient linear maps. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : Quadric n ≃ Quadric n, IsBiholomorphic g →
    (¬ ∃ A : Space n →ₗ[ℂ] Space n, Extends (⇑A) g) →
    ∃ F : Space n → Space n, Differentiable ℂ F ∧ Extends F g ∧
      ∀ z : Space n, quadratic (F z) = quadratic z

private theorem quadratic_smul {n : ℕ} (t : ℂ) (z : Space n) :
    quadratic (t • z) = t ^ 2 * quadratic z := by
  unfold quadratic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (t * z i) ^ 2 = t ^ 2 * z i ^ 2
  exact mul_pow _ _ _

private theorem quadratic_line {n : ℕ} (z e : Space n) (t : ℂ) :
    quadratic (z + t • e) =
      quadratic z + t * (∑ i, 2 * z i * e i) + t ^ 2 * quadratic e := by
  unfold quadratic
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (z i + t * e i) ^ 2 = z i ^ 2 + t * (2 * z i * e i) + t ^ 2 * e i ^ 2
  ring

/-- Scale nonisotropic vectors onto the unit quadric. For an isotropic vector,
use two opposite shifts of a unit coordinate vector and add the resulting identities. -/
theorem linear_case : H1 := by
  intro n hn A hA
  have hnonzero (z : Space n) (hz : quadratic z ≠ 0) :
      quadratic (A z) = quadratic z := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (quadratic z)⁻¹ (by decide : 0 < 2)
    have htz : quadratic (t • z) = 1 := by
      rw [quadratic_smul, ht, inv_mul_cancel₀ hz]
    have h := hA ⟨t • z, htz⟩
    change quadratic (A (t • z)) = 1 at h
    rw [map_smul, quadratic_smul, ht] at h
    calc
      quadratic (A z) = quadratic z * ((quadratic z)⁻¹ * quadratic (A z)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      _ = quadratic z := by rw [h, mul_one]
  intro z
  by_cases hz : quadratic z = 0
  · let i : Fin n := ⟨0, hn⟩
    let e : Space n := Pi.single i (1 : ℂ)
    have he : quadratic e = 1 := by
      unfold quadratic
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · simp
    have hAe := hA ⟨e, he⟩
    change quadratic (A e) = 1 at hAe
    let b : ℂ := ∑ j, 2 * z j * e j
    have hform (t : ℂ) : quadratic (z + t • e) = t * b + t ^ 2 := by
      rw [quadratic_line, hz, he, zero_add, mul_one]
    -- At t = 1 both shifts work except for b = ±1; then use t = 2.
    obtain ⟨t, hp, hm⟩ : ∃ t : ℂ,
        quadratic (z + t • e) ≠ 0 ∧ quadratic (z + (-t) • e) ≠ 0 := by
      by_cases hb : b = 1 ∨ b = -1
      · refine ⟨2, ?_, ?_⟩ <;> rw [hform] <;>
          rcases hb with hb | hb <;> rw [hb] <;> norm_num
      · refine ⟨1, ?_, ?_⟩ <;> rw [hform] <;> intro h <;> apply hb
        · right
          linear_combination h
        · left
          linear_combination -h
    have hplus := hnonzero _ hp
    have hminus := hnonzero _ hm
    rw [map_add, map_smul, quadratic_line, quadratic_line, hAe, he] at hplus hminus
    linear_combination (1 / 2 : ℂ) * hplus + (1 / 2 : ℂ) * hminus
  · exact hnonzero z hz

theorem main : H1 → H2 → type_of% @OMA.S_mo_145621.main := by
  intro h₁ h₂ n hn g hg
  by_cases hlin : ∃ A : Space n →ₗ[ℂ] Space n, Extends (⇑A) g
  · obtain ⟨A, hA⟩ := hlin
    have hs (x : Quadric n) : quadratic (A x.val) = 1 := by
      rw [hA x]
      exact (g x).property
    exact ⟨A, A.toContinuousLinearMap.differentiable, hA, h₁ n hn A hs⟩
  · exact h₂ n hn g hg hlin

end OMA.R_mo_145621_R2
