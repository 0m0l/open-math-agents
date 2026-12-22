import OMAStatements.S_mo_349482
import Mathlib
open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_349482.main := by
  intro X _ F a q T hT hzero hsemi hLip hcurve hq
  obtain ⟨K, hK⟩ := hLip
  have interior : ∀ t ∈ Ioo 0 T, a t = F t q := by
    intro t ht
    have heq : (fun s => F s (a t)) =ᶠ[𝓝[>] (0 : ℝ)] (fun s => F t (a s)) := by
      have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < T - t :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [ht.2] : (0 : ℝ) < T - t))
      have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
      filter_upwards [hsmall, hpos] with s hs hp
      rw [← hcurve t s ht.1 hp (by linarith), ← hcurve s t hp ht.1 (by linarith)]
      rw [add_comm]
    exact tendsto_nhds_unique (hzero (a t))
      (((hK t ht).continuous.tendsto q).comp hq |>.congr' heq.symm)
  intro t ht
  by_cases hlt : t < T
  · exact interior t ⟨ht.1, hlt⟩
  · have htT : t = T := le_antisymm ht.2 (le_of_not_gt hlt)
    subst t
    have hh : 0 < T / 2 := half_pos hT
    have hi : T / 2 ∈ Ioo 0 T := ⟨hh, by linarith⟩
    have hadd : T / 2 + T / 2 = T := by ring
    calc
      a T = F (T / 2) (a (T / 2)) := by
        simpa only [hadd] using hcurve (T / 2) (T / 2) hh hh (by linarith)
      _ = F (T / 2) (F (T / 2) q) := by rw [interior (T / 2) hi]
      _ = F T q := by rw [← hsemi (T / 2) (T / 2) hh hh, hadd]
