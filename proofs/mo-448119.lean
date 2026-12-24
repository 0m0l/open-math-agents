import OMAStatements.S_mo_448119

/-!
Source: https://mathoverflow.net/questions/448119
Credit: @Kay0k1

Concrete benefit of the representation interpretation: on the degree
one rectangular GL(I) x GL(J) space the two actions recover each other
as full commutants. We prove both centralizer identities in coordinates
for arbitrary nonempty finite index sets. The first equations say a
four-index operator commutes with each left matrix unit E_ab; the
second use right matrix units. These are infinitesimal GL actions.
Thus the invariant endomorphisms need just the opposite matrix algebra,
with unique coefficients. This is not the full polynomial FFT.
-/

open OMA.S_mo_448119


theorem OMA.solution : type_of% @OMA.S_mo_448119.main := by
  have comm : ∀ {I J : Type} [Nonempty I] [DecidableEq I]
      (T : I → J → I → J → ℂ), Central T ↔ OppositeAction T := by
    intro I J ne _ T
    obtain ⟨r⟩ := ne
    constructor
    · intro h
      refine ⟨fun j l => T r j r l, ?_, ?_⟩
      · intro i j k l
        simpa [eq_comm] using h r i r j k l
      · intro B hb
        funext j l
        simpa using (hb r j r l).symm
    · rintro ⟨B,hB,_⟩ a b i j k l
      rw [hB, hB]
      by_cases hk : k = b
      · subst k
        simp
      · simp [hk, Ne.symm hk]
  intro I J _ _ _ _ _ _ T
  exact ⟨comm T, comm _⟩
