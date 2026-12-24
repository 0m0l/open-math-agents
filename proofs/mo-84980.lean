import OMAStatements.S_mo_84980

/-!
Source: https://mathoverflow.net/questions/84980
Credit: @Kay0k1

Split Levi case: exact existence criterion and uniqueness for radical-trivial extensions.
Once a Levi representation extending K is fixed, inflate along the
parabolic projection. For a prescribed Levi action this is the unique
extension killing the radical. No differential compatibility with the
given Lie algebra action or comparison of categories is claimed.
-/

open OMA.S_mo_84980

theorem OMA.solution : type_of% @OMA.S_mo_84980.main := by
  intro K L P A _ _ _ _ j s q ρ splitQ
  constructor
  · constructor
    · rintro ⟨r,h⟩
      exact ⟨r.comp s,h⟩
    · rintro ⟨τ,h⟩
      exact ⟨τ.comp q,fun k => by simp [splitQ,h]⟩
  intro τ h
  refine ⟨τ.comp q, ⟨?_,?_,?_⟩,?_⟩
  · intro p e
    simp [e]
  · intro l
    simp [splitQ]
  · intro k
    simp [splitQ,h]
  · rintro r ⟨hr,hl,-⟩
    apply MonoidHom.ext
    intro p
    have e := hr (p * (s (q p))⁻¹) (by simp [splitQ])
    rw [map_mul,map_inv,hl] at e
    exact mul_inv_eq_one.mp e
