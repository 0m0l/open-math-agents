import OMAStatements.S_mo_30027

-- y bounds a and contains the power set p of a, which contains a; a member t of y disjoint from y
-- (regularity) differs from p, so replacement on y sending t to a and the rest to b gives the pair.
theorem OMA.solution : type_of% @OMA.S_mo_30027.main := fun V _ E A R r a b =>
  let ⟨y, h, _⟩ := A a
  let ⟨t, _⟩ := r y ⟨a, h⟩
  let ⟨c, _⟩ := R y t a b
  ⟨c, by grind [S_mo_30027.Sub]⟩
