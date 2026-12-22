import OMAStatements.S_mo_272869

open OMA.S_mo_272869

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272869.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D : IwasawaData 2 Unit :=
    { valuesZp := fun _ => True
      measureClass := fun _ => True
      transform := fun _ => 0
      rationalSeries := fun _ => False }
  exact (h D () trivial).mp trivial
