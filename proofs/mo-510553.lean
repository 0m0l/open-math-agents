import OMAStatements.S_mo_510553
open OMA.S_mo_510553

-- Forward: x is the 0/1 indicator of b and y the product of the first two factors;
-- backward: b i is x i = 1. grind unfolds holds and val and does all case analysis.
theorem OMA.solution : type_of% @OMA.S_mo_510553.main := fun _ _ _ =>
  ⟨fun ⟨b, _⟩ => ⟨(if b · then 1 else 0), _, by grind, fun _ => ⟨rfl, by grind [holds, val]⟩⟩,
   fun ⟨x, _⟩ => ⟨(x · = 1), by grind [holds, val]⟩⟩
