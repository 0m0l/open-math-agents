import OMAStatements.S_mo_393704
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis

namespace OMA.S_mo_393704

open TensorProduct

private noncomputable def row (f : MvPowerSeries (Fin 2) ℚ) (i : ℕ) (j : ℕ) : ℚ :=
  MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f

private theorem finiteRowSpan (t : PowerSeries ℚ ⊗[ℚ] PowerSeries ℚ) :
    ∃ S : Finset (ℕ → ℚ), ∀ i, row (prodSeriesMap ℚ t) i ∈ Submodule.span ℚ (↑S : Set _) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, fun i => ?_⟩
    rw [map_zero]
    have h : row 0 i = 0 := by
      funext j
      simp [row]
    rw [h]
    exact Submodule.zero_mem _
  | tmul f g =>
    let v : ℕ → ℚ := fun j => PowerSeries.coeff j g
    refine ⟨{v}, fun i => ?_⟩
    have h : row (prodSeriesMap ℚ (f ⊗ₜ[ℚ] g)) i = PowerSeries.coeff i f • v := by
      funext j
      rw [row, prodSeriesMap, TensorProduct.lift.tmul, MvPowerSeries.coeff_apply]
      change
        PowerSeries.coeff ((Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) f *
          PowerSeries.coeff ((Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1) g =
        PowerSeries.coeff i f * PowerSeries.coeff j g
      simp
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add a b ha hb =>
    obtain ⟨S, hS⟩ := ha
    obtain ⟨T, hT⟩ := hb
    refine ⟨S ∪ T, fun i => ?_⟩
    have h : row (prodSeriesMap ℚ (a + b)) i =
        row (prodSeriesMap ℚ a) i + row (prodSeriesMap ℚ b) i := by
      funext j
      simp [row]
    rw [h]
    exact Submodule.add_mem _
      (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) (hS i))
      (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hT i))

end OMA.S_mo_393704

open OMA.S_mo_393704 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393704.main) := by
  intro h
  let d : MvPowerSeries (Fin 2) ℚ := fun s => if s 0 = s 1 then 1 else 0
  obtain ⟨t, ht⟩ := h ℚ d
  obtain ⟨S, hS⟩ := finiteRowSpan t
  rw [ht] at hS
  have hd (i : ℕ) : row d i = Pi.single i (1 : ℚ) := by
    funext j
    rw [row, MvPowerSeries.coeff_apply]
    change (if (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 =
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 then 1 else 0) =
      (Pi.single i 1 : ℕ → ℚ) j
    simp [Pi.single_apply, eq_comm]
  have : Finite ℕ :=
    (Pi.linearIndependent_single_one ℕ ℚ).finite_of_le_span_finite _ S
      (by
        rintro _ ⟨i, rfl⟩
        change (Pi.single i 1 : ℕ → ℚ) ∈ Submodule.span ℚ (↑S : Set _)
        rw [← hd]
        exact hS i)
  exact not_finite ℕ
