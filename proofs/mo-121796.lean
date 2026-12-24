import OMAStatements.S_mo_121796

open OMA.S_mo_121796
open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_121796.main := by
  intro E G V _ _ _ _ _ _ _ _ _ ρ σ D hD ha hp
  have agree : ∀ v ∈ D, ∀ g : G, ρ g v = σ g v := by
    intro v hv
    let S : Set G := {x | ∀ᶠ y in 𝓝 x, ρ y v = σ y v}
    have hsOpen : IsOpen S := isOpen_setOfPred_eventually_nhds
    have hsOne : (1 : G) ∈ S := by
      obtain ⟨p, hρ, hσ⟩ := hp v hv
      apply ((chartAt E (1 : G)).eventually_nhds'
        (fun y => ρ y v = σ y v) (mem_chart_source E (1 : G))).mp
      filter_upwards [hρ.eventually_hasSum_sub, hσ.eventually_hasSum_sub] with z hzρ hzσ
      exact hzρ.unique hzσ
    have hsClosed : IsClosed S := by
      apply closure_subset_iff_isClosed.mp
      intro x hx
      let e := chartAt E x
      have hxSource : x ∈ e.source := mem_chart_source E x
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds E x)
      let U := e.source ∩ e ⁻¹' Metric.ball (e x) r
      have hU : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
      have hxU : x ∈ U := ⟨hxSource, Metric.mem_ball_self hr⟩
      obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp hx U (hU.mem_nhds hxU)
      have hySource : y ∈ e.source := hyU.1
      have hyBall : e y ∈ Metric.ball (e x) r := hyU.2
      have hlocal : (fun z => ρ (e.symm z) v) =ᶠ[𝓝 (e y)]
          (fun z => σ (e.symm z) v) :=
        (e.eventually_nhds' (fun g => ρ g v = σ g v) hySource).mpr hyS
      have hEq := ((ha v hv x).1.mono hball).eqOn_of_preconnected_of_eventuallyEq
        ((ha v hv x).2.mono hball) (convex_ball (e x) r).isPreconnected hyBall hlocal
      change ∀ᶠ y in 𝓝 x, ρ y v = σ y v
      filter_upwards [hU.mem_nhds hxU] with z hz
      have hzSource : z ∈ e.source := hz.1
      have hzBall : e z ∈ Metric.ball (e x) r := hz.2
      have hzEq : ρ (e.symm (e z)) v = σ (e.symm (e z)) v := hEq hzBall
      rwa [e.left_inv hzSource] at hzEq
    have hsAll : S = univ := IsClopen.eq_univ ⟨hsClosed, hsOpen⟩ ⟨1, hsOne⟩
    intro g
    have hg : g ∈ S := hsAll ▸ mem_univ g
    exact Filter.Eventually.self_of_nhds (p := fun y : G => ρ y v = σ y v) hg
  apply MonoidHom.ext
  intro g
  apply ContinuousLinearEquiv.ext
  exact hD.denseRange_val.equalizer (ρ g).continuous (σ g).continuous
    (funext fun v : D => agree v v.property g)
