import OMAReductions.R_wp_spectral_gap_conjecture_R2
open Set MeasureTheory
open scoped Matrix
noncomputable section
open OMA.S_wp_spectral_gap_conjecture
local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩
local instance : IsTopologicalGroup SU2 where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : SU2 × SU2 =>
      (p.1.val : Matrix (Fin 2) (Fin 2) ℂ) * p.2.val)
    fun_prop
  continuous_inv := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : SU2 => star (x.val : Matrix (Fin 2) (Fin 2) ℂ))
    fun_prop

private theorem compactSU : CompactSpace SU2 := by
  have hc : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hu : IsClosed (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
      isClosed_unitary
    have hd : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact hu.inter hd
  have hb : IsCompact {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖A i j‖ ≤ 1} := by
    change IsCompact {A : Fin 2 → Fin 2 → ℂ | ∀ i j, ‖A i j‖ ≤ 1}
    have h := isCompact_pi_infinite (fun _ : Fin 2 =>
      isCompact_pi_infinite (fun _ : Fin 2 => isCompact_closedBall (0 : ℂ) 1))
    convert h using 1
    ext A
    simp only [mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  apply isCompact_iff_compactSpace.mp
  exact hb.of_isClosed_subset hc (fun A h i j =>
    entry_norm_bound_of_unitary ((Matrix.mem_specialUnitaryGroup_iff.mp h).1) i j)

private theorem haarSU : CompactSpace SU2 ∧
    ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  letI : CompactSpace SU2 := compactSU
  let K : TopologicalSpace.PositiveCompacts SU2 := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  have h : μ univ = 1 := Measure.haarMeasure_self (K₀ := K)
  exact ⟨inferInstance, μ, inferInstance, ⟨h⟩⟩

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R2.H1 := by
  exact haarSU
