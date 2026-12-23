import OMAStatements.S_mo_360952

open OMA.S_mo_360952
open Set Filter Topology Diffeology

theorem OMA.solution : type_of% @OMA.S_mo_360952.main := by
  intro G X _ _ _ hf hs
  constructor
  · intro hc n p q hp hq z he
    obtain ⟨U, hU, hz, chart, hchart, _, hlocal⟩ := hc n p hp z
    have hqOn : PlotOn U q := fun w hw => ⟨q, hq, .rfl⟩
    obtain ⟨k, hk⟩ := hlocal q hqOn z hz he
    obtain ⟨g, hg⟩ := he.self_of_nhds
    let r : Dom n → X := fun w => g • p w
    have hr : IsPlot r := hp.dSmooth_comp' (hs g)
    have hrOn : PlotOn U r := fun w hw => ⟨r, hr, .rfl⟩
    have hro : ∀ᶠ w in 𝓝 z, r w ∈ orbit (G := G) (p w) :=
      Filter.Eventually.of_forall (fun w => ⟨g, rfl⟩)
    obtain ⟨j, hj⟩ := hlocal r hrOn z hz hro
    have hkj : k = j := (hchart z hz).1
      (hk.self_of_nhds.symm.trans (hg.symm.trans hj.self_of_nhds))
    subst j
    exact ⟨g, hj.trans hk.symm⟩
  · intro hc n p hp z
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ z, fun g w => g • p w,
      ?_, ?_, ?_⟩
    · intro w hw
      exact ⟨hf (p w), rfl⟩
    · intro g w hw
      exact ⟨_, hp.dSmooth_comp' (hs g), .rfl⟩
    · intro q hq w hw he
      obtain ⟨r, hr, hqr⟩ := hq w hw
      have hre : ∀ᶠ v in 𝓝 w, r v ∈ orbit (G := G) (p v) := by
        filter_upwards [he, hqr] with v hv hv'
        exact hv' ▸ hv
      obtain ⟨g, hg⟩ := hc n p r hp hr w hre
      have hg' : (fun v => g • p v) =ᶠ[𝓝 w] r := hg
      exact ⟨g, hqr.trans hg'.symm⟩
