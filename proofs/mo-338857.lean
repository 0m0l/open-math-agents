import OMAStatements.S_mo_338857

/-!
Source: https://mathoverflow.net/questions/338857
Credit: @Kay0k1

A group-only invariant recoverable from continuous representations: nontrivial continuous binary characters are determined by their kernels. Thus a parametrization counts distinct quadratic kernels without duplication. No historical claim about local Langlands.
-/

theorem OMA.solution : type_of% @OMA.S_mo_338857.main := by
  intro G _ _ f g _ _ _ _ h
  funext x
  have e : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact e _ _ (h x)
