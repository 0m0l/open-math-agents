import OMAStatements.S_mo_216313
open Filter MeasureTheory Topology
theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  classical
  intro Ω E _ μ _ _ _ _ _ u Sol hm hcompact hid hunique
  let U (w : Ω) : E := if h : ∃ z, Sol w z then h.choose else Classical.arbitrary E
  have hae : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [hcompact,hid,hunique] with w hsub hsol huniq
    obtain ⟨s,hs,z,hz⟩ := hsub id strictMono_id
    have hex : ∃ z, Sol w z := ⟨z,hsol s z hs hz⟩
    have hU : Sol w (U w) := by simpa only [U,dif_pos hex] using hex.choose_spec
    refine ⟨hU,tendsto_of_subseq_tendsto fun f hf => ?_⟩
    obtain ⟨g,_,hfg⟩ := strictMono_subseq_of_tendsto_atTop hf
    obtain ⟨s,hs,z,hz⟩ := hsub (f ∘ g) hfg
    have hzu := huniq z (U w) (hsol ((f ∘ g) ∘ s) z (hfg.comp hs) hz) hU
    exact ⟨g ∘ s,hzu ▸ hz⟩
  exact ⟨U,aemeasurable_of_tendsto_metrizable_ae' (fun n => (hm n).aemeasurable)
    (hae.mono fun _ h => h.2),hae⟩
