import OMAStatements.S_mo_353560

/-!
Proof for MathOverflow 353560: `k(x, y) = (x + α, y)` on `AddCircle 1 × AddCircle 1` is
measure-preserving (product of right translation and identity) and not ergodic (witnessed
by `Set.univ ×ˢ Metric.closedBall 0 (1 / 4)`, which is `k`-invariant and has measure `1 / 2`).
Credit: @yhay81
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_353560.main := by
  intro α
  let k : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun p => (p.1 + α, p.2)
  have hmp1 : MeasurePreserving (fun x : AddCircle (1 : ℝ) => x + α) volume volume :=
    measurePreserving_add_right volume α
  have hmp2 : MeasurePreserving (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) volume volume :=
    MeasurePreserving.id volume
  constructor
  · refine ⟨hmp1.measurable.prodMap hmp2.measurable, ?_⟩
    change (volume.prod volume).map (Prod.map (fun x => x + α) id) = volume.prod volume
    rw [← Measure.map_prod_map volume volume hmp1.measurable hmp2.measurable,
      hmp1.map_eq, hmp2.map_eq]
  · intro herg
    let B : Set (AddCircle (1 : ℝ)) := Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4)
    let A : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := Set.univ ×ˢ B
    have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hAm : MeasurableSet A := MeasurableSet.univ.prod hBm
    have hinv : k ⁻¹' A = A := by
      ext ⟨x, y⟩
      simp [A, k]
    have hvolB : volume B = ENNReal.ofReal (1 / 2) := by
      rw [show B = Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4) from rfl,
        AddCircle.volume_closedBall]
      congr 1
      norm_num
    have huniv : volume (Set.univ : Set (AddCircle (1 : ℝ))) = ENNReal.ofReal 1 := by
      exact AddCircle.measure_univ 1
    have hvolBc : volume Bᶜ = ENNReal.ofReal (1 / 2) := by
      rw [measure_compl hBm (measure_ne_top volume B), huniv, hvolB]
      rw [← ENNReal.ofReal_sub 1 (by norm_num)]
      norm_num
    have hA_ne : volume A ≠ 0 := by
      rw [show volume A = volume (Set.univ : Set (AddCircle (1 : ℝ))) * volume B from
        Measure.prod_prod Set.univ B]
      rw [huniv, hvolB]
      simp
    have hAc : Aᶜ = Set.univ ×ˢ Bᶜ := by
      ext ⟨x, y⟩
      simp [A]
    have hAc_ne : volume Aᶜ ≠ 0 := by
      rw [hAc, show volume (Set.univ ×ˢ Bᶜ) =
        volume (Set.univ : Set (AddCircle (1 : ℝ))) * volume Bᶜ from Measure.prod_prod Set.univ Bᶜ]
      rw [huniv, hvolBc]
      simp
    rcases herg.measure_self_or_compl_eq_zero hAm hinv with h0 | h0
    · exact hA_ne h0
    · exact hAc_ne h0
