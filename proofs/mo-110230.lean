import OMAStatements.S_mo_110230

/-!
Source: https://mathoverflow.net/questions/110230
Credit: @Kay0k1

Split multiplicative p-torsion on algebra-valued points: the coordinate t = u - 1 identifies roots of unity with the kernel of the formal multiplicative p-series, respecting its group law. No general integral classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_110230.main := by
  intro R _ p _
  refine ⟨⟨?_, ?_, ?_⟩, fun u v => by ring⟩
  · intro u hu
    change u^p = 1 at hu
    change (1+(u-1))^p-1 = 0
    rw [show 1+(u-1) = u by ring, hu, sub_self]
  · intro u _ v _ h
    change u-1 = v-1 at h
    linear_combination h
  · intro t ht
    change (1+t)^p-1 = 0 at ht
    exact ⟨1+t, sub_eq_zero.mp ht, by ring⟩
