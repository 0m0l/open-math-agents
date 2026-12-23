import OMAStatements.S_mo_93179
import Mathlib

/- Reduction and small-case argument credited to @bigdegenenergy. -/
namespace OMA.R_mo_93179_R1

open OMA.S_mo_93179 (SU U)
open scoped BigOperators

/-- For at most four translations, a standard column in the defining representation
already gives a squared norm of at least `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 4 → ∃ g : Fin n → SU,
    ∀ (k : ℕ) (s : Fin k) (A : Fin n → U k), ∃ b : Fin 2,
      (n : ℝ) ≤ ∑ j : Fin k × Fin 2,
        ‖∑ i : Fin n, (A i).val j.1 s * (g i).val j.2 b‖ ^ 2

/-- The remaining uniform bound, only for `n ≥ 5`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, 5 ≤ n →
    ∃ g : Fin n → SU, ∀ k : ℕ, 0 < k → ∀ A : Fin n → U k,
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ π : SU →* U d, Continuous π ∧
      ∃ v : Fin k × Fin d → ℂ, (∑ j, ‖v j‖ ^ 2) = 1 ∧
        c * n - ε < Real.sqrt (∑ j : Fin k × Fin d,
          ‖∑ i : Fin n, ∑ h : Fin k × Fin d,
            (A i).val j.1 h.1 * (π (g i)).val j.2 h.2 * v h‖ ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_93179.main := by
  classical
  intro small large
  obtain ⟨c, hc, hc1, hlarge⟩ := large
  refine ⟨min (1 / 2) c, lt_min (by norm_num) hc, (min_le_right _ _).trans hc1, ?_⟩
  intro n hn
  by_cases h4 : n ≤ 4
  · obtain ⟨g, hg⟩ := small n hn h4
    refine ⟨g, ?_⟩
    intro k hk A ε hε
    let s : Fin k := ⟨0, hk⟩
    obtain ⟨b, hb⟩ := hg k s A
    let π : SU →* U 2 := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
    have hπ : Continuous π := Continuous.subtype_mk continuous_subtype_val _
    let v : Fin k × Fin 2 → ℂ := fun j => if j = (s, b) then 1 else 0
    have hv : (∑ j, ‖v j‖ ^ 2) = 1 := by
      simp only [v, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_one, one_pow, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine ⟨2, by decide, π, hπ, v, hv, ?_⟩
    have heval (j : Fin k × Fin 2) (i : Fin n) :
        (∑ h : Fin k × Fin 2, (A i).val j.1 h.1 * (π (g i)).val j.2 h.2 * v h) =
          (A i).val j.1 s * (g i).val j.2 b := by
      simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      rfl
    simp only [heval]
    have hnR : (0 : ℝ) ≤ n := by positivity
    have h4R : (n : ℝ) ≤ 4 := by exact_mod_cast h4
    have hsqrt : (1 / 2 : ℝ) * n ≤ Real.sqrt n := by
      have hprod := mul_nonneg hnR (sub_nonneg.mpr h4R)
      have hsq := Real.sq_sqrt hnR
      have hnon := Real.sqrt_nonneg (n : ℝ)
      nlinarith
    calc
      min (1 / 2) c * n - ε < min (1 / 2) c * n := sub_lt_self _ hε
      _ ≤ (1 / 2 : ℝ) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hnR
      _ ≤ Real.sqrt n := hsqrt
      _ ≤ _ := Real.sqrt_le_sqrt hb
  · obtain ⟨g, hg⟩ := hlarge n (by omega)
    refine ⟨g, ?_⟩
    intro k hk A ε hε
    obtain ⟨d, hd, π, hπ, v, hv, hb⟩ := hg k hk A ε hε
    refine ⟨d, hd, π, hπ, v, hv, lt_of_le_of_lt ?_ hb⟩
    have hmul : min (1 / 2) c * (n : ℝ) ≤ c * n := by
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith

end OMA.R_mo_93179_R1
