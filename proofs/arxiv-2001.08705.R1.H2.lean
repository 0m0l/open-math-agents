import OMAReductions.R_arxiv_2001_08705_R1
import Mathlib
open OMA.S_arxiv_2001_08705

theorem OMA.solution : OMA.R_arxiv_2001_08705_R1.H2 := by
  intro n k G
  constructor
  · rintro ⟨W,start,alice,bob⟩
    refine ⟨{q | (q,true) ∈ W},start,?_⟩
    intro q hq
    obtain ⟨x,c,hx,hc,rest⟩ := alice q hq
    exact ⟨x,c,hx,hc,bob _ rest⟩
  · rintro ⟨I,init,rule⟩
    let B : Set (Position n k) := {q | ∀ y, y ∉ q.moved →
      (∃ d, LegalColor G q y d) ∧ ∀ d, LegalColor G q y d →
        OMA.S_arxiv_2001_08705.next q y d ∈ I}
    let W : Set (Position n k × Bool) := {s | if s.2 then s.1 ∈ I else s.1 ∈ B}
    refine ⟨W,init,?_,?_⟩
    · intro p h
      obtain ⟨x,c,hx,hc,hb⟩ := rule p h
      exact ⟨x,c,hx,hc,hb⟩
    · intro p h v hv
      have hb : p ∈ B := h
      exact hb v hv
