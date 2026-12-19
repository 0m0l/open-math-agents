import OMAStatements.S_mo_203075

open Set MeasureTheory OMA.S_mo_203075
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hvol
  have hspan : affineSpan ℝ V = ⊤ := by
    by_contra hproper
    exact hvol.ne' (measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) V)
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ V) hproper))
  refine ⟨AffineBasis.exists_affine_subbasis hspan, ?_⟩
  intro ι _ b hb
  let : Nonempty ι := b.nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let L (i : ι) := LinearMap.toContinuousLinearMap (b.coord i).linear
  let M : ℝ := 1 + ∑ j, ‖L j‖
  have hM : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => norm_nonneg (L j))
  have hr : 0 < simplexRadius b := inv_pos.mpr (mul_pos hcard hM)
  have hscaled : M * simplexRadius b = (Fintype.card ι : ℝ)⁻¹ := by
    change M * ((Fintype.card ι : ℝ) * M)⁻¹ = (Fintype.card ι : ℝ)⁻¹
    field_simp [hM.ne', hcard.ne']
  refine ⟨hr, ?_⟩
  intro x hx
  apply convexHull_mono (𝕜 := ℝ) hb
  rw [b.convexHull_eq_nonneg_coord]
  change ∀ i, 0 ≤ b.coord i x
  intro i
  let c := Finset.univ.centroid ℝ b
  have hdist : ‖x - c‖ ≤ simplexRadius b := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hcoord : b.coord i c = (Fintype.card ι : ℝ)⁻¹ := by
    simpa only [Finset.card_univ] using b.coord_apply_centroid (Finset.mem_univ i)
  have hLi : ‖L i‖ ≤ M := calc
    ‖L i‖ ≤ ∑ j, ‖L j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (L j)) (Finset.mem_univ i)
    _ ≤ M := le_add_of_nonneg_left zero_le_one
  have hdiff : L i (x - c) = b.coord i x - b.coord i c := by
    simpa only [L, LinearMap.coe_toContinuousLinearMap', vsub_eq_sub] using
      (b.coord i).linearMap_vsub x c
  have hdev : ‖b.coord i x - b.coord i c‖ ≤ (Fintype.card ι : ℝ)⁻¹ := calc
    _ = ‖L i (x - c)‖ := congrArg norm hdiff.symm
    _ ≤ ‖L i‖ * ‖x - c‖ := (L i).le_opNorm _
    _ ≤ M * simplexRadius b := mul_le_mul hLi hdist (norm_nonneg _) hM.le
    _ = _ := hscaled
  rw [Real.norm_eq_abs, hcoord] at hdev
  linarith [(abs_le.mp hdev).1]
