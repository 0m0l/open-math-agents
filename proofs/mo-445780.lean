import OMAStatements.S_mo_445780
import Mathlib
open OMA.S_mo_445780 Filter
 theorem OMA.solution : type_of% @OMA.S_mo_445780.main := by
  intro p hp
  let F := nhdsWithin (0 : ℚ_[p]) ({0}ᶜ)
  refine ⟨Ultrafilter.of F, ?_, ?_, ?_⟩
  · intro r hr
    apply Ultrafilter.of_le F
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℚ_[p]) hr)] with x hx hb
    exact ⟨hx, by simpa [Metric.mem_ball, dist_zero_right] using hb⟩
  · intro a
    apply Ultrafilter.of_le F
    by_cases ha : a = 0
    · subst a
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm ha))
  · intro M inst e f hf k g hg hc
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem (f := (Ultrafilter.of F).toFilter) hf
    obtain ⟨i, hi⟩ := hc (e a) ha
    obtain ⟨s, hs, he, hn⟩ := hg i
    apply hn
    refine ⟨e a, fun j => (he j a (g i).phi).mp ?_⟩
    rw [hs]
    exact hi
