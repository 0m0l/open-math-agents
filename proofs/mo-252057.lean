import OMAStatements.S_mo_252057

/-!
Source: https://mathoverflow.net/questions/252057
Credit: @Kay0k1

Finite discrete reduced analytic spaces over a point. Subsets of X times T are represented by the power set of X, naturally under arbitrary changes of finite discrete test space. No infinitesimal tests or Picard assertion.
-/

open OMA.S_mo_252057

theorem OMA.solution : type_of% @OMA.S_mo_252057.main := by
  intro X T _ _
  refine ⟨⟨fun Z t => {x | (x,t) ∈ Z}, fun g => {p | p.1 ∈ g p.2}, ?_, ?_⟩, ?_⟩
  · intro Z
    rfl
  · intro g
    rfl
  · intros
    rfl
