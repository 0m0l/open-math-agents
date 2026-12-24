import OMAStatements.S_mo_436367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436367.main := by
  intro V r L D num d tr good U hd h2 h3 h4
  have hdU : d ∉ U := by
    rintro ⟨n, hn, hx⟩
    obtain ⟨k, hk, he⟩ := h3 n d hn hx
    have a : num k ∈ D k ↔ r (num k) d := he (num k)
    have b := h2 k
    by_cases c : num k ∈ D k
    · exact (b.1 (a.1 c)).2 c
    · exact c (a.2 (b.2 ⟨hk, c⟩))
  have hUL : U ⊆ L := by
    rintro x ⟨n, hn, hx⟩
    exact hn.1 hx
  refine ⟨hdU, ⟨hUL, fun h => hdU (h hd)⟩, ?_⟩
  intro n he
  have hg : good n := by
    refine ⟨he ▸ hUL, ?_⟩
    intro x hx y hy
    rw [← he] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, hm, hm.2 x hxm y hy⟩
  obtain ⟨x, _, hxn, k, hk, hxk⟩ := h4 n hg
  apply hxn
  rw [← he]
  exact ⟨k, hk, hxk⟩
