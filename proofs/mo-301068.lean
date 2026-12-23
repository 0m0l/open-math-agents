import OMAStatements.S_mo_301068
import Mathlib

-- Problem: mo-301068
-- Upstream: https://mathoverflow.net/questions/301068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


namespace OMA.Aux_mo_301068
open OMA.S_mo_301068 Filter Topology

theorem graph_zero {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ)
    (p : Lp ℂ 2 μ × Lp ℂ 2 μ) :
    p ∈ mulGraph μ f ↔ Metric.infDist p (mulGraph μ f) = 0 := by
  have hn : (mulGraph μ f).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    change ∀ᵐ x ∂μ, (0 : Lp ℂ 2 μ) x = f x * (0 : Lp ℂ 2 μ) x
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx]
    simp
  refine ⟨Metric.infDist_zero_of_mem, fun h => ?_⟩
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp
    ((Metric.mem_closure_iff_infDist_zero hn).mpr h)
  obtain ⟨a, ha, hu⟩ := (tendstoInMeasure_of_tendsto_Lp ht.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨b, hb, hv⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ht.snd_nhds.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂μ, ∀ n, (z n).2 x = f x * (z n).1 x := ae_all_iff.mpr hz
  change ∀ᵐ x ∂μ, p.2 x = f x * p.1 x
  filter_upwards [hu, hv, he] with x hx hy hxy
  exact tendsto_nhds_unique_of_eventuallyEq hy
    (tendsto_const_nhds.mul (hx.comp hb.tendsto_atTop))
    (Eventually.of_forall fun n => hxy (a (b n)))

end OMA.Aux_mo_301068

open OMA.S_mo_301068 OMA.Aux_mo_301068 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_301068.main := by
  classical
  intro X Y _ _ μ ν f g _ _
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
    let b : HilbertBasis ι ℂ (Lp ℂ 2 ν) := .ofRepr (U.symm.trans e.repr)
    have eb (i : ι) : U (e i) = b i := by
      apply b.repr.injective
      rw [b.repr_self]
      change e.repr (U.symm (U (e i))) = _
      rw [U.symm_apply_apply, e.repr_self]
    let F := Prod.map U U
    have hi : Isometry F := by
      apply Isometry.of_dist_eq
      intro x y
      simp [F, Prod.dist_eq]
    have him : F '' mulGraph μ f = mulGraph ν g := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨x, y⟩, h, heq⟩
        rw [← heq]
        exact (hU x y).mp h
      · intro h
        refine ⟨(U.symm u, U.symm v), (hU _ _).mpr ?_, ?_⟩
        · simpa using h
        · simp [F]
    refine ⟨ι, e, b, fun s a c => ?_⟩
    rw [← Metric.infDist_image hi, him]
    simp [F, map_sum, eb]
  · rintro ⟨ι, e, b, h⟩
    let U := e.repr.trans b.repr.symm
    refine ⟨U, fun u v => ?_⟩
    rw [graph_zero, graph_zero ν]
    have ht (x : Lp ℂ 2 μ) : HasSum (fun i => e.repr x i • b i) (U x) :=
      b.hasSum_repr_symm (e.repr x)
    have h₁ := ((Metric.continuous_infDist_pt (mulGraph μ f)).tendsto (u, v)).comp
      ((e.hasSum_repr u).prodMk_nhds (e.hasSum_repr v))
    have h₂ := ((Metric.continuous_infDist_pt (mulGraph ν g)).tendsto (U u, U v)).comp
      ((ht u).prodMk_nhds (ht v))
    exact iff_of_eq (congrArg (· = 0) (tendsto_nhds_unique_of_eventuallyEq h₁ h₂
      (Eventually.of_forall fun s => h s (e.repr u) (e.repr v))))
