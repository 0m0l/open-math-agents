import OMAStatements.S_mo_387400

/-!
Source: https://mathoverflow.net/questions/387400
Credit: @Kay0k1

Homotopy obstruction for any inclusion with a detecting projection, applicable to mapping cylinders. If restriction of a continuous projection is homotopic to a non-null map, the inclusion cannot contract. Does not construct the nonzero sphere class or a simplicial model.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387400.main := by
  rintro X Y Z _ _ _ i p f hp ⟨H,hH,h0,h1⟩ hn ⟨y,G,hG,g0,g1⟩
  apply hn
  let a : unitInterval → unitInterval := fun t => ⟨min (2*t.val) 1, by constructor <;> have := t.property.1 <;> grind⟩
  let b : unitInterval → unitInterval := fun t => ⟨max (2*t.val-1) 0, by constructor <;> have := t.property.2 <;> grind⟩
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  refine ⟨p y, fun q => if 2*q.1.val ≤ 1 then H (a q.1,q.2) else p (G (b q.1,q.2)), ?_, ?_, ?_⟩
  · apply Continuous.if_le <;> try fun_prop
    intro q h
    have ea : a q.1 = 1 := Subtype.ext (by simp [a,h])
    have eb : b q.1 = 0 := Subtype.ext (by simp [b,h])
    simp [ea,eb,h1,g0]
  · intro x
    have e : a 0 = 0 := Subtype.ext (by norm_num [a])
    norm_num [e,h0]
  · intro x
    have e : b 1 = 1 := Subtype.ext (by norm_num [b])
    norm_num [e,g1]
