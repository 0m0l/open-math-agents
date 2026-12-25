import OMAStatements.S_mo_127667

/-!
Source: https://mathoverflow.net/questions/127667
Credit: @Kay0k1

Genus-four banana graph specialization only. On two rational components meeting at five nodes, classify degree-three multidegrees of graph rank at least one modulo component twists. Each is the hyperelliptic pair plus one vertex. This does not lift sections or construct a smoothing.
-/

open OMA.S_mo_127667

theorem OMA.solution : type_of% @OMA.S_mo_127667.main := by
  intro a
  constructor
  · rintro ⟨⟨k,h,j⟩,⟨l,u,v⟩⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k,h⟩
    exact ⟨⟨k,by omega,by omega⟩,⟨k,by omega,by omega⟩⟩
