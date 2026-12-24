import OMAStatements.S_mo_460936
import Mathlib

namespace OMA.P_mo_460936

open OMA.S_mo_460936 Filter Set
open scoped Topology

lemma rem_const (ε : ℂ) (n : ℕ) (z : ℂ) :
    remainder (fun _ => ε) (PowerSeries.C ε) n z = if n = 0 then ε else 0 := by
  rcases n with _ | m
  · simp [remainder]
  · simp [remainder, PowerSeries.trunc_C]

/-- The constant function `ε` with its expansion `ε`, as a stage of radius `1`. -/
noncomputable def cst (a b : ℝ) (ε : ℂ) : Stage a b 1 where
  f := fun _ => ε
  series := PowerSeries.C ε
  holo := differentiableOn_const ε
  asymptotic := fun n _ => ⟨‖ε‖, fun z _ => by
    rw [rem_const]
    split_ifs <;> simp⟩

lemma cst_continuous (a b : ℝ) :
    @Continuous ℂ (Stage a b 1) _ (stageTopology a b 1) (cst a b) := by
  unfold stageTopology
  refine continuous_iInf_rng.2 fun n => continuous_iInf_rng.2 fun w => continuous_induced_rng.2 ?_
  have hfun : (fun ε : ℂ => UniformFun.ofFun
      (fun z : w.points => remainder (cst a b ε).f (cst a b ε).series n z)) =
      fun ε : ℂ => UniformFun.ofFun (fun _ : w.points => if n = 0 then ε else 0) := by
    funext ε
    congr 1
    funext z
    exact rem_const ε n z
  change Continuous (fun ε : ℂ => UniformFun.ofFun
      (fun z : w.points => remainder (cst a b ε).f (cst a b ε).series n z))
  rw [hfun, continuous_iff_continuousAt]
  intro ε0
  unfold ContinuousAt
  rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro e he
  filter_upwards [Metric.ball_mem_nhds ε0 he] with ε hε z
  simp only [Function.comp_apply, UniformFun.toFun_ofFun]
  split_ifs
  · rw [dist_comm]; exact hε
  · simpa using he

end OMA.P_mo_460936

open OMA.S_mo_460936 OMA.P_mo_460936 Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_460936.main := by
  intro a b _ _ hcont
  set I : Ideal (PowerSeries ℂ) := Ideal.span {(PowerSeries.X : PowerSeries ℂ)}
  have hG : @Continuous _ _ (stageTopology a b 1) (germTopology a b) (toGerm one_pos) := by
    rw [continuous_iff_coinduced_le]
    exact le_iSup₂ (f := fun (r : ℝ) (hr : 0 < r) =>
      TopologicalSpace.coinduced (toGerm hr) (stageTopology a b r)) 1 one_pos
  have hc : @Continuous ℂ _ _ I.adicTopology (fun ε : ℂ => PowerSeries.C ε) := by
    have := @Continuous.comp _ _ _ _ (stageTopology a b 1) I.adicTopology _ _
      (@Continuous.comp _ _ _ (stageTopology a b 1) (germTopology a b) I.adicTopology _ _ hcont hG)
      (cst_continuous a b)
    exact this
  have ht := @Continuous.tendsto _ _ _ I.adicTopology _ hc 0
  simp only [map_zero] at ht
  have hmem : ((I ^ 1 : Ideal (PowerSeries ℂ)) : Set (PowerSeries ℂ)) ∈
      @nhds _ I.adicTopology (0 : PowerSeries ℂ) :=
    (Ideal.hasBasis_nhds_zero_adic I).mem_of_mem trivial
  have hev := ht hmem
  rw [Filter.mem_map, Metric.mem_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hin : ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have h1 := hball hin
  simp only [Set.mem_preimage, pow_one, SetLike.mem_coe, I, Ideal.mem_span_singleton,
    PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C] at h1
  have : (δ / 2 : ℝ) = 0 := by exact_mod_cast h1
  linarith
