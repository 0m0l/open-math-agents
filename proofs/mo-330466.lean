import OMAStatements.S_mo_330466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C hd hc
  constructor
  · intro h i j u v hu hv huv
    by_cases hij : i = j
    · subst hij
      exact ⟨fun _ => rfl, fun _ => hc i hu hv huv⟩
    · exact ⟨fun ha => absurd ha (h i j hij u hu v hv), fun e => absurd e hij⟩
  · intro h i j hij u hu v hv ha
    have huv : u ≠ v := G.ne_of_adj ha
    exact hij ((h i j u v hu hv huv).1 ha)
