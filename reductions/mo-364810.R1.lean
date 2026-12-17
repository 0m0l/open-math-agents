import OMAStatements.S_mo_364810

-- Reduction mo-364810.R1 of Image of function contains identity elements
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_364810_R1

open OMA.S_mo_364810

/-- Every value of `f` is contained in its diagonal image. -/
def H1 : Prop :=
  ∀ f : U × U → U, Good f → ∀ C ∈ Set.range f, C.1 ⊆ (f (C, C)).1

/-- The diagonal image of a value of `f` is contained in that value. -/
def H2 : Prop :=
  ∀ f : U × U → U, Good f → ∀ C ∈ Set.range f, (f (C, C)).1 ⊆ C.1

theorem main : H1 → H2 → type_of% @OMA.S_mo_364810.main := by
  intro h1 h2 f hf
  ext C
  constructor
  · intro hC
    exact Subtype.ext (Set.Subset.antisymm (h2 f hf C hC) (h1 f hf C hC))
  · intro hC
    exact ⟨(C, C), hC⟩

end OMA.R_mo_364810_R1
