import OMAStatements.S_mo_429948
import Mathlib

open MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq
  dsimp only
  set U : ℕ → Set ℝ := fun n => ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1))) with hU
  change IsGδ (⋂ n, U n) ∧ volume (⋂ n, U n) = 0 ∧ Dense ((⋂ n, U n) \ Set.range ((↑) : ℚ → ℝ))
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_iUnion (fun i => isOpen_Ioo)
  have hGδ : IsGδ (⋂ n, U n) := IsGδ.iInter_of_isOpen hUo
  have hQ : Set.range ((↑) : ℚ → ℝ) ⊆ ⋂ n, U n := by
    rintro x ⟨r, rfl⟩
    obtain ⟨i, hi⟩ := hq r
    refine Set.mem_iInter.2 (fun n => Set.mem_iUnion.2 ⟨i, ?_⟩)
    have : (0:ℝ) < 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by positivity
    rw [hi]
    constructor <;> linarith
  refine ⟨hGδ, ?_, ?_⟩
  · have hb : ∀ n : ℕ, volume (⋂ n, U n) ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
      intro n
      calc volume (⋂ n, U n) ≤ volume (U n) := measure_mono (Set.iInter_subset _ n)
        _ ≤ ∑' i : ℕ, volume (Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
              ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) := measure_iUnion_le _
        _ = ∑' i : ℕ, ENNReal.ofReal ((1 / (2 * ((n:ℝ) + 1))) * (1 / 2) ^ i) := by
            congr 1
            ext i
            rw [Real.volume_Ioo, one_div_pow]
            congr 1
            field_simp
            ring
        _ = ENNReal.ofReal (∑' i : ℕ, (1 / (2 * ((n:ℝ) + 1))) * (1 / 2) ^ i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
              (summable_geometric_two.mul_left _)).symm
        _ = ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
            rw [tsum_mul_left, tsum_geometric_two]
            congr 1
            field_simp
            try ring
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (ge_of_tendsto' ht hb) bot_le
  · have hD : Dense (⋂ n, U n) := (Rat.denseRange_cast).mono hQ
    rw [Set.diff_eq]
    have hI : (Set.range ((↑) : ℚ → ℝ))ᶜ = {x : ℝ | Irrational x} := by
      ext x; simp [Irrational]
    rw [hI]
    exact hD.inter_of_Gδ hGδ IsGδ.setOfPred_irrational dense_irrational
