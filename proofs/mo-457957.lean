import OMAStatements.S_mo_457957

open OMA.S_mo_457957
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_457957.main := by
  classical
  let F : {f : ℕ → Bool // Computable f} → {f : ℕ → ℕ // Computable f} :=
    fun f => ⟨fun n => Encodable.encode (f.val n), Computable.encode_iff.mpr f.property⟩
  have hF : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext n
    apply Encodable.encode_injective
    exact congrFun (congrArg Subtype.val h) n
  have hc : Countable {f : ℕ → Bool // Computable f} := hF.countable
  have hs : Set.Countable {f : ℕ → Bool | Computable f} := Set.countable_coe_iff.mp hc
  have hm (b : Bool) : (PMF.uniformOfFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
  have hr : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
  haveI : NullSingletonClass coin := ⟨fun f => by
    unfold coin
    rw [Measure.infinitePi_singleton]
    simp_rw [hm]
    rw [ENNReal.tprod_eq_iInf_prod (fun _ => hr.le)]
    apply le_antisymm _ bot_le
    refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (fun n => ?_)
    calc
      _ ≤ ∏ i ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ := iInf_le _ (Finset.range n)
      _ = _ := by simp
    ⟩
  exact hs.measure_zero coin
