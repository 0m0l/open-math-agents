import OMAStatements.S_mo_496087

/-!
Source: https://mathoverflow.net/questions/496087
Credit: @Kay0k1

Periodic de Rham model for the K-theory part: a three-term complex folded modulo two has even cohomology H0 plus H2, expressed by explicit cycle representatives and a complete boundary criterion in a split model. No elliptic comparison.
-/

open OMA.S_mo_496087

theorem OMA.solution : type_of% @OMA.S_mo_496087.main := by
  intro A B C D E ia ib ic idd ie de do₁ x hx
  rcases x with ⟨⟨a,b⟩,d,e⟩
  have hb : b = 0 := congrArg Prod.fst hx
  subst b
  refine ⟨(a,e), ⟨(0,0,d), ?_⟩, ?_⟩
  · simp [do₁]
  · rintro ⟨u,v⟩ ⟨y,hy⟩
    simp [do₁] at hy
    exact Prod.ext hy.1.symm hy.2.2.symm
