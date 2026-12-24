import OMAStatements.S_mo_47416

/-!
Source: https://mathoverflow.net/questions/47416
Credit: @Kay0k1

Discrete coarse sheaf moduli, for example isolated reduced points. Every based path loop equals the constant path already before taking homotopy classes. No stack automorphisms or positive dimensional moduli.
-/

open OMA.S_mo_47416

theorem OMA.solution : type_of% @OMA.S_mo_47416.main := by
  intro M _ _ x p
  have h : IsClopen (p ⁻¹' ({x} : Set M)) :=
    ⟨(isClosed_discrete _).preimage p.continuous, (isOpen_discrete _).preimage p.continuous⟩
  have hu := h.eq_univ ⟨0, p.source⟩
  ext t
  have ht : t ∈ p ⁻¹' ({x} : Set M) := by rw [hu]; trivial
  exact ht
