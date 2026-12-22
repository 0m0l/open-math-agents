import OMAStatements.S_mo_442056

open MeasureTheory Set OMA.S_mo_442056
open scoped BigOperators ENNReal RealInnerProductSpace

private lemma coneMeasure_three_univ_eq :
    coneMeasure 3 univ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let f : ({0}ᶜ : Set E) → UnitSphere 3 := fun y => (homeomorphUnitSphereProd E y).1
  have hf : Measurable f := (continuous_fst.comp (homeomorphUnitSphereProd E).continuous).measurable
  have hopen : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hme : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe hopen.measurableSet
  have hball : MeasurableSet (Subtype.val ⁻¹' Metric.ball (0 : E) 1 : Set ({0}ᶜ : Set E)) :=
    Metric.isOpen_ball.measurableSet.preimage continuous_subtype_val.measurable
  change Measure.map f (((volume : Measure E).comap Subtype.val).restrict
      (Subtype.val ⁻¹' Metric.ball (0 : E) 1)) univ = _
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => hme.measurableSet_image.mpr hs) volume hball,
    Subtype.image_preimage_coe, Set.inter_comm]
  change volume (Metric.ball (0 : E) 1 \ {0}) = _
  exact measure_sdiff_null (measure_singleton (0 : E))

private lemma sphereProbability_three_univ :
    sphereProbability 3 univ = 1 := by
  rw [sphereProbability, Measure.smul_apply, smul_eq_mul, coneMeasure_three_univ_eq]
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤ :=
    measure_ball_lt_top
  exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442056.main) := by
  intro hmain
  let E := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → E := fun _ => 0
  let x : E := WithLp.toLp 2 (fun i : Fin 3 => (i : ℝ))
  let α : Fin 3 → ℝ := fun _ => (1 / 2 : ℝ)
  have he : ∀ i j : Fin 3, i ≠ j → ⟪e i, e j⟫ = 0 := fun _ _ _ => by simp [e]
  have hx_not_sphere : x ∉ Metric.sphere (0 : E) 1 := by
    intro hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hle : ‖x.ofLp (2 : Fin 3)‖ ≤ ‖x‖ := PiLp.norm_apply_le x (2 : Fin 3)
    rw [hx] at hle
    have hx2 : ‖x.ofLp (2 : Fin 3)‖ = 2 := by
      change ‖((2 : Fin 3) : ℝ)‖ = 2
      norm_num
    linarith
  have hx_inj : Function.Injective (WithLp.ofLp x) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  have hα : ∀ j : Fin 3, 0 < α j ∧ α j < 1 := fun _ => by norm_num [α]
  have hα_sum : (∑ j : Fin 3, α j) < (3 : ℝ) - 1 := by
    simp [α]
    norm_num
  rcases hmain 3 le_rfl e x α he hx_not_sphere hx_inj hα hα_sum with
    ⟨p, hp1, _hp2, C, _hC, hfin, _hineq⟩
  have hfin0 : (∫⁻ θ, factor (e 0) (x.ofLp 0) (p * α 0) θ ∂sphereProbability 3) < ⊤ := hfin 0
  have hneg : -(p * α 0) < 0 := by
    dsimp [α]
    linarith
  have hfac : ∀ θ : UnitSphere 3, factor (e 0) (x.ofLp 0) (p * α 0) θ = ⊤ := by
    intro θ
    simp only [factor, e, inner_zero_right]
    have hx0 : x.ofLp (0 : Fin 3) = 0 := by
      change ((0 : Fin 3) : ℝ) = 0
      norm_num
    rw [hx0, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact ENNReal.zero_rpow_of_neg hneg
  simp_rw [hfac] at hfin0
  rw [lintegral_const, sphereProbability_three_univ, mul_one] at hfin0
  exact lt_irrefl ⊤ hfin0
